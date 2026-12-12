import PathTSP.Extreme
open Finset
open scoped Classical
noncomputable section
namespace PathTSP.Net

variable {V E : Type} [Fintype V] [Fintype E]
    {G : Net V E} {a b : V} {w : E → ℝ} {r D : ℝ} {p q : Law (Finset E)}
    {A B S : Finset V} {K L J C : Finset E} {f : E}

variable {d : E → ℝ}

def unc (G : Net V E) (A B : Finset V) (e : E) : ℝ :=
  wt 1 (G.δ A) e + wt 1 (G.δ B) e - wt 1 (G.δ (A ∩ B)) e - wt 1 (G.δ (A ∪ B)) e

theorem unc_nonneg (G : Net V E) (A B : Finset V) (e : E) : 0 ≤ G.unc A B e := by
  simp only [unc,wt,mem_δ,mem_inter,mem_union,Pi.one_apply]
  by_cases h₁ : G.src e ∈ A <;> by_cases h₂ : G.dst e ∈ A <;>
    by_cases h₃ : G.src e ∈ B <;> by_cases h₄ : G.dst e ∈ B <;>
      norm_num [h₁,h₂,h₃,h₄]

theorem unc_sum (G : Net V E) (A B : Finset V) (x : E → ℝ) :
    ∑ e, G.unc A B e * x e =
      G.val x A + G.val x B - G.val x (A ∩ B) - G.val x (A ∪ B) := by
  simp only [val,mass_univ,← sum_add_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro e _
  simp only [unc,sub_mul,add_mul,wt,ite_mul,Pi.one_apply,one_mul,zero_mul]

theorem Tight.sep (h : G.Tight a b w r S) : separates a b S :=
  fun v => h.2.1 (v.mp h.1)

theorem Valid.uncross (h : G.Valid a b w r)
    (u : G.Tight a b w r A) (v : G.Tight a b w r B) (sd : Supported (supp w) d) :
    G.Tight a b w r (A ∩ B) ∧ G.Tight a b w r (A ∪ B) ∧
    G.val d A + G.val d B = G.val d (A ∩ B) + G.val d (A ∪ B) := by
  have ai := mem_inter.mpr ⟨u.1,v.1⟩
  have au : a ∈ A ∪ B := mem_union_left _ u.1
  have bi : b ∉ A ∩ B := fun z => u.2.1 (mem_inter.mp z).1
  have bu : b ∉ A ∪ B := by simp [u.2.1,v.2.1]
  have i := h.term (A ∩ B) (fun e => bi (e.mp ai))
  have j := h.term (A ∪ B) (fun e => bu (e.mp au))
  have nn (e : E) (he : e ∈ univ) := mul_nonneg (G.unc_nonneg A B e) (h.nn e)
  have low := sum_nonneg nn
  rw [unc_sum] at low
  have z (e : E) : G.unc A B e * w e = 0 := by
    apply le_antisymm _ (nn e (mem_univ _))
    refine (single_le_sum nn (mem_univ e)).trans ?_
    rw [unc_sum]
    linarith [u.2.2,v.2.2]
  refine ⟨⟨ai,bi,by linarith [u.2.2,v.2.2]⟩,⟨au,bu,by linarith [u.2.2,v.2.2]⟩,?_⟩
  have tot : ∑ e, G.unc A B e * d e = 0 := by
    apply sum_eq_zero
    intro e _
    rcases mul_eq_zero.mp (z e) with l|r
    · simp [l]
    · simp [sd e (by simp [r])]
  rw [unc_sum] at tot
  linarith

def cmp (A B : Finset V) : Prop := A ⊆ B ∨ B ⊆ A

structure Chain (G : Net V E) (a b : V) (w : E → ℝ) (r : ℝ) (C : Finset (Finset V)) : Prop where
  tight : ∀ S ∈ C, G.Tight a b w r S
  sorted : ∀ A ∈ C, ∀ B ∈ C, cmp A B
  max : ∀ A, G.Tight a b w r A → (∀ B ∈ C, cmp A B) → A ∈ C

theorem chain_exists (G : Net V E) (a b : V) (w : E → ℝ) (r : ℝ) :
    ∃ C, G.Chain a b w r C := by
  let L := univ.filter (fun C : Finset (Finset V) =>
    (∀ S ∈ C, G.Tight a b w r S) ∧ (∀ U ∈ C, ∀ T ∈ C, cmp U T))
  have ne : L.Nonempty := ⟨∅,by simp [L]⟩
  obtain ⟨C,hc,maxi⟩ := exists_max_image L Finset.card ne
  obtain ⟨ht,hs⟩ := (mem_filter.mp hc).2
  refine ⟨C,ht,hs,fun A t inc => ?_⟩
  by_contra no
  have h : insert A C ∈ L := by
    refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
    · intro S hS
      rcases mem_insert.mp hS with rfl|k
      · exact t
      · exact ht _ k
    · intro S hS T hT
      rcases mem_insert.mp hS with rfl|k <;> rcases mem_insert.mp hT with rfl|l
      · exact Or.inl (Subset.refl _)
      · exact inc _ l
      · exact (inc _ k).symm
      · exact hs _ k _ l
  have hh := maxi _ h
  rw [card_insert_of_not_mem no] at hh
  omega

theorem cmp.both (i : cmp A S) (j : cmp B S) :
    cmp (A ∩ B) S ∧ cmp (A ∪ B) S := by
  constructor
  · rcases i with h|h
    · exact Or.inl (inter_subset_left.trans h)
    rcases j with k|k
    · exact Or.inl (inter_subset_right.trans k)
    · exact Or.inr (subset_inter h k)
  · rcases i with h|h
    · rcases j with k|k
      · exact Or.inl (union_subset h k)
      · exact Or.inr (k.trans subset_union_right)
    · exact Or.inr (h.trans subset_union_left)

theorem Chain.spans {T : Finset (Finset V)} (c : G.Chain a b w r T)
    (h : G.Valid a b w r) (sd : Supported (supp w) d)
    (ht : ∀ S ∈ T, G.val d S = 0) (S : Finset V) (hs : G.Tight a b w r S) :
    G.val d S = 0 := by
  by_contra bad
  let M := univ.filter fun A => G.Tight a b w r A ∧ G.val d A ≠ 0
  let N := fun A => T.filter (fun B => ¬ cmp A B)
  have ne : M.Nonempty := ⟨S,mem_filter.mpr ⟨mem_univ _,hs,bad⟩⟩
  obtain ⟨A,hA,mini⟩ := exists_min_image M (fun A => (N A).card) ne
  obtain ⟨ha,nz⟩ := (mem_filter.mp hA).2
  have ex : ∃ B ∈ T, ¬ cmp A B := by
    by_contra! no
    exact nz (ht A (c.max _ ha no))
  obtain ⟨B,hb,inc⟩ := ex
  obtain ⟨ui,uu,eq⟩ := h.uncross ha (c.tight _ hb) sd
  have reduce (U : Finset V) (tu : G.Tight a b w r U) (ub : cmp U B)
      (sm : ∀ W ∈ T, cmp A W → cmp U W) : G.val d U = 0 := by
    by_contra n
    have strict : N U ⊂ N A := by
      constructor
      · intro W hw
        obtain ⟨hw,hw'⟩ := mem_filter.mp hw
        exact mem_filter.mpr ⟨hw,fun e => hw' (sm W hw e)⟩
      · intro sub
        exact (mem_filter.mp (sub (mem_filter.mpr ⟨hb,inc⟩))).2 ub
    exact (not_lt_of_ge (mini U (mem_filter.mpr ⟨mem_univ _,tu,n⟩))) (card_lt_card strict)
  have i := reduce _ ui (Or.inl inter_subset_right)
    (fun W hw m => (m.both (c.sorted _ hb _ hw)).1)
  have u := reduce _ uu (Or.inr subset_union_right)
    (fun W hw m => (m.both (c.sorted _ hb _ hw)).2)
  exact nz (by linarith [ht B hb])

end PathTSP.Net
