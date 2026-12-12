import PathTSP.Equality
open Finset
open scoped Classical
noncomputable section
namespace PathTSP.Net

variable {V E : Type} [Fintype V] [Fintype E]
    {G : Net V E} {a b : V} {w : E → ℝ} {r D : ℝ} {p q : Law (Finset E)}
    {A B S : Finset V} {K L J C : Finset E} {f : E}

variable {v z : V} {d : E → ℝ} {i j : E} {T : Finset (Finset V)}

def middle (A B : Finset V) (v z : V) : Prop :=
  v ≠ z ∧ v ∉ A ∧ z ∉ A ∧ B = insert v (insert z A)

theorem middle.symm (m : middle A B v z) : middle A B z v :=
  ⟨Ne.symm m.1,m.2.2.1,m.2.1,m.2.2.2.trans (insert_comm ..)⟩

theorem middle.xor (m : middle A B v z) : flip A {v} = flip B {z} := by
  obtain ⟨ne,nv,nz,rfl⟩ := m
  ext i
  by_cases x : i = v
  · simp [flip,x,nv,ne]
  · by_cases y : i = z
    · simp [flip,y,nz,Ne.symm ne]
    · simp [flip,x,y]

theorem middle.strict (m : middle A B v z) (c : G.Chain a b w r T)
    (h : G.Valid a b w r) (ha : A ∈ T) (hb : B ∈ T)
    (next : ∀ C ∈ T, C = A ∨ B ⊆ C) :
    G.val w A < G.val w (flip A {v}) := by
  obtain ⟨ne,nv,nz,eq⟩ := m
  have ma := c.tight A ha
  have mb := c.tight B hb
  have hin : a ∈ flip A {v} :=
    mem_union_left _ (mem_sdiff.mpr ⟨ma.1,by simp [show a ≠ v by rintro e; exact nv (e ▸ ma.1)]⟩)
  have sub : flip A {v} ⊆ B := by
    intro i hi
    rw [eq]
    rcases mem_union.mp hi with l|u
    · exact mem_insert_of_mem (mem_insert_of_mem (mem_sdiff.mp l).1)
    · exact mem_insert.mpr (Or.inl (mem_singleton.mp (mem_sdiff.mp u).1))
  have out : b ∉ flip A {v} := fun e => mb.2.1 (sub e)
  rw [ma.2.2]
  refine (h.term _ (fun e => out (e.mp hin))).lt_of_ne ?_
  intro e
  have inc : flip A {v} ∈ T := by
    apply c.max _ ⟨hin,out,e.symm⟩
    intro C hc
    rcases next _ hc with rfl|j
    · right
      intro i hi
      have k : i ≠ v := fun he => nv (he ▸ hi)
      simp [flip,k,hi]
    · exact Or.inl (sub.trans j)
  rcases next _ inc with k|k
  · have x : v ∈ flip A {v} := by simp [flip,nv]
    exact nv (k ▸ x)
  · have x : z ∈ flip A {v} := k (by simp [eq])
    simp [flip,nz,Ne.symm ne] at x

/-- At a cubic vertex whose singleton row is tight, increasing a cut
by toggling the vertex leaves at most one positive edge on the old side. -/
theorem EqualCase.port (h : G.EqualCase a b w r T)
    (inc : G.val w A < G.val w (flip A {v})) (hi : G.Half w v i) :
    i ∉ G.δ A ∧ (positive w (G.δ A ∩ G.δ {v})).card ≤ 1 := by
  let C := G.δ A ∩ G.δ {v}
  have less : mass w C < w i := by
    unfold C
    linarith [G.step_eq A v w,hi.2.2]
  have no : i ∉ G.δ A := fun e => (not_le_of_gt less)
    (single_le_sum (fun j _ => h.h.1.ok.nn j) (mem_inter.mpr ⟨e,hi.1⟩))
  refine ⟨no,?_⟩
  have ni : i ∉ positive w C := by simp [C,no]
  have sub : insert i (positive w C) ⊆ positive w (G.δ {v}) := by
    apply insert_subset (mem_positive.mpr ⟨hi.1,hi.2.1⟩)
    intro j hj
    have e := mem_positive.mp hj
    exact mem_positive.mpr ⟨(mem_inter.mp e.1).2,e.2⟩
  change (positive w C).card ≤ 1
  by_contra! n
  have card : (positive w (G.δ {v})).card = 3 := h.cubic v
  have eq := eq_of_subset_of_card_le sub (by rw [card,card_insert_of_not_mem ni];omega)
  have hv := hi.2.2
  rw [val,mass_pos_set h.h.1.ok.nn,← eq] at hv
  have k : mass w (insert i (positive w C)) = w i + mass w (positive w C) := sum_insert ni
  rw [k,← mass_pos_set h.h.1.ok.nn] at hv
  linarith

structure Gap (G : Net V E) (w : E → ℝ) (A B : Finset V) (v z : V) : Prop where
  mid : middle A B v z
  equal : G.val w A = G.val w B
  left : G.val w A < G.val w (flip A {v})
  right : G.val w A < G.val w (flip A {z})

theorem Gap.symm (s : G.Gap w A B v z) : G.Gap w A B z v :=
  ⟨s.mid.symm,s.equal,s.right,s.left⟩

theorem Gap.exit (s : G.Gap w A B v z) : G.val w B < G.val w (flip B {z}) := by
  rw [← s.mid.xor,← s.equal]; exact s.left

theorem Gap.internal (s : G.Gap w A B v z) (h : G.EqualCase a b w r T)
    (hi : G.Half w v i) : i ∈ G.δ {z} := by
  have l := (h.port s.left hi).1
  have r := (h.port s.symm.exit hi).1
  have hm : i ∈ G.δ (flip A {v}) := by
    rw [cut_xor]
    exact mem_union_right _ (mem_sdiff.mpr ⟨hi.1,l⟩)
  rw [s.mid.xor,cut_xor] at hm
  rcases mem_union.mp hm with a|b
  · exact False.elim (r (mem_sdiff.mp a).1)
  · exact (mem_sdiff.mp b).1

theorem Gap.both (s : G.Gap w A B v z) (h : G.EqualCase a b w r T) :
    ∃ i, G.Half w v i ∧ G.Half w z i := by
  obtain ⟨i,hi⟩ := h.allhalf v
  obtain ⟨j,hj⟩ := h.allhalf z
  have hz := s.internal h hi
  have hv := s.symm.internal h hj
  refine ⟨i,hi,hz,hi.2.1,?_⟩
  linarith [h.h.1.ok.cone _ _ hv,h.h.1.ok.cone _ _ hz,hi.2.2,hj.2.2]

theorem Gap.swap (s : G.Gap w A B v z) (d : E → ℝ) (s₁ : G.val d A = G.val d B)
    (s₂ : G.val d {v} = G.val d {z}) :
    mass d (G.δ A ∩ G.δ {v}) = mass d (G.δ B ∩ G.δ {z}) := by
  have e := G.step_eq A v d
  rw [s.mid.xor] at e
  linarith [G.step_eq B z d]

end PathTSP.Net
