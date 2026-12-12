import PathTSP.MinOracle
open Finset
open scoped Classical
noncomputable section
namespace PathTSP.Opt
open DP
variable {V E : Type} [Fintype V] [Fintype E] {g : Graph V E}
    {s t : V} {x u c : E → ℝ} {F T J : Finset E} {M : Finset (Finset V)}
    {A B L : Finset V}

variable {p : E → ℕ} {v z : V}

variable {R U S : Finset V} {α β γ K W : Finset E} {h : ℝ}


variable {Q Z : Finset V} {C H : Finset E}

def ChainOf (D : Finset V → Prop) := ∀ A, D A → ∀ B, D B → A ⊆ B ∨ B ⊆ A

variable {D : Finset V → Prop} {a b : V}

theorem mark_in (c : ChainOf D) (n : S.Nonempty) :
    ∃ a ∈ S, ∀ A, D A → A ⊂ S → a ∉ A := by
  let N := univ.filter fun A => D A ∧ A ⊂ S
  by_cases h : N.Nonempty
  · obtain ⟨B,k,m⟩ := exists_max_image N Finset.card h
    obtain ⟨j,v⟩ := (mem_filter.mp k).2
    obtain ⟨a,s,r⟩ := not_subset.mp v.2
    refine ⟨a,s,fun A i l u => ?_⟩
    rcases c A i B j with t|t
    · exact r (t u)
    · have eq := eq_of_subset_of_card_le t (m A (mem_filter.mpr ⟨mem_univ _,i,l⟩))
      exact r (eq.symm ▸ u)
  obtain ⟨a,k⟩ := n
  exact ⟨a,k,fun A i l _ => h ⟨A,mem_filter.mpr ⟨mem_univ _,i,l⟩⟩⟩

theorem mark_out (c : ChainOf D) (n : (univ \ S).Nonempty) :
    ∃ b ∉ S, ∀ A, D A → S ⊂ A → b ∈ A := by
  have k : ChainOf (fun A => D (univ \ A)) := by
    intro A i B j
    rcases c _ i _ j with t|t
    · right
      simpa only [compl_twice] using sdiff_subset_sdiff (Subset.refl (univ : Finset V)) t
    left
    simpa only [compl_twice] using sdiff_subset_sdiff (Subset.refl (univ : Finset V)) t
  obtain ⟨b,m,h⟩ := mark_in k n
  refine ⟨b,(mem_sdiff.mp m).2,fun A i l => ?_⟩
  have lt : univ \ A ⊂ univ \ S := by
    refine ⟨sdiff_subset_sdiff (Subset.refl _) l.1,fun z => l.2 ?_⟩
    simpa only [compl_twice] using sdiff_subset_sdiff (Subset.refl (univ : Finset V)) z
  exact of_not_not fun z => h _ (by simp only [compl_twice];exact i) lt (mem_sdiff.mpr ⟨mem_univ _,z⟩)

theorem marks (c : ChainOf D) (m : D S) (n : S.Nonempty) (z : (univ \ S).Nonempty) :
    ∃ a ∈ S, ∃ b ∉ S, ∀ A, D A → a ∈ A → b ∉ A → A = S := by
  obtain ⟨a,i,l⟩ := mark_in c n
  obtain ⟨b,j,r⟩ := mark_out c z
  refine ⟨a,i,b,j,fun A v u w => ?_⟩
  rcases c _ m _ v with t|t
  · exact Subset.antisymm (of_not_not fun k => w (r A v ⟨t,k⟩)) t
  exact Subset.antisymm t (of_not_not fun k => l A v ⟨t,k⟩ u)

variable (o : MinCut g x)

def separateMarks (o : MinCut g x) (s t : V) (z : V × V) :=
  o.val {(s,z.1),(t,z.2)} s t

def narrowList (o : MinCut g x) (s t : V) :=
  (univ.image (separateMarks o s t)).filter (Narrow g s t x)

theorem list_narrow (h : HK g s t x) : S ∈ narrowList o s t ↔ Narrow g s t x S := by
  refine ⟨fun k => (mem_filter.mp k).2,fun k => mem_filter.mpr ⟨?_,k⟩⟩
  have c : ChainOf (Narrow g s t x) := fun _ a _ b => h.narrow_chain a b
  obtain ⟨a,i,b,j,m⟩ := marks c k ⟨s,k.1⟩ ⟨t,mem_sdiff.mpr ⟨mem_univ _,k.2.1⟩⟩
  have p : Shore {(s,a),(t,b)} s t S := by
    refine ⟨?_,k.1,k.2.1⟩
    simp [Tied,i,j,k.1,k.2.1]
  have l := o.ok _ _ _ ⟨S,p⟩
  have n : Narrow g s t x (separateMarks o s t (a,b)) :=
    ⟨l.valid.left,l.valid.right,lt_of_le_of_lt (l.le _ p) k.2.2⟩
  refine mem_image.mpr ⟨(a,b),mem_univ _,m _ n ?_ ?_⟩
  · exact (l.valid.tied (s,a) (by simp)).mp l.valid.left
  exact mt (l.valid.tied (t,b) (by simp)).mpr l.valid.right

theorem list_bound (h : HK g s t x) :
    (narrowList o s t).card + 1 ≤ Fintype.card V := by
  let n := Fintype.card V
  let f := fun S : Finset V => S.card
  let N := narrowList o s t
  have inj : Set.InjOn f N := by
    intro A m B k eq
    rcases h.narrow_chain ((list_narrow o h).mp m) ((list_narrow o h).mp k) with l|l
    · exact eq_of_subset_of_card_le l (le_of_eq eq.symm)
    exact (eq_of_subset_of_card_le l (le_of_eq eq)).symm
  have sub : N.image f ⊆ (range n).erase 0 := by
    intro i hi
    obtain ⟨S,k,rfl⟩ := mem_image.mp hi
    have p := (list_narrow o h).mp k
    have r : S ⊂ univ := ⟨subset_univ _,fun a => p.2.1 (a (mem_univ _))⟩
    exact mem_erase.mpr ⟨ne_of_gt (card_pos.mpr ⟨s,p.1⟩),mem_range.mpr
      ((card_lt_card r).trans_eq card_univ)⟩
  have le := card_le_card sub
  have nz : 0 ∈ range n := mem_range.mpr (Fintype.card_pos_iff.mpr ⟨s⟩)
  rw [card_image_iff.mpr inj,card_erase_of_mem nz,card_range] at le
  exact (Nat.add_le_add_right le 1).trans (Nat.sub_add_cancel (mem_range.mp nz)).le

theorem boundary_list (h : HK g s t x) (u : E → ℝ) :
    ListOf g s t x u ((narrowList o s t).filter fun A => cap g (x+u) A = 2) := by
  intro A
  rw [mem_filter,list_narrow o h]
  rfl

end PathTSP.Opt
