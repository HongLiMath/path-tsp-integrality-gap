import PathTSP.Greedy
open Finset
open scoped Classical
noncomputable section
namespace PathTSP
variable {V E : Type} [Fintype V] [Fintype E] {g : Graph V E} {s t : V}
    {x u : E → ℝ} {p : E → ℕ}

theorem cut_of_shrink {S W : Finset V} {e : E} (hs : S ⊆ W)
    (he : e ∈ cut g W) (hin : g.src e ∈ S ∨ g.dst e ∈ S) :
    e ∈ cut g S := by
  rw [mem_cut] at he ⊢
  intro h
  rcases hin with hi | hi
  · exact he (iff_of_true (hs hi) (hs (h.mp hi)))
  · exact he (iff_of_true (hs (h.mpr hi)) (hs hi))

theorem Witnessed.endcap (hw : Witnessed g s t x u p) (hk : HK g s t x)
    {a : V} (ha : a = s ∨ a = t) : cap g (x+u) {a} = 2 := by
  have deg := hk.deg a
  rw [if_pos ha] at deg
  let B := cut g {a}
  have pb : proper ({a} : Finset V) := by
    rcases ha with rfl | rfl
    · exact proper_of_in_out (mem_singleton_self _) (by simpa using hk.distinct.symm)
    · exact proper_of_in_out (mem_singleton_self _) (by simpa using hk.distinct)
  have low := hw.2.1 _ pb
  have m : 1 ≤ mass u B := by
    unfold cap at low deg
    rw [mass_add] at low
    unfold B
    linarith
  have all : ∀ i ∈ B, 0 < u i → ∃ S, a ∈ S ∧ i ∈ cut g S ∧
      cap g (x+u) S = 2 ∧ 1 ≤ cap g x S ∧
      (∃ U, Narrow g s t x U ∧ S = if a = s then U else univ \ U) := by
    intro i _ hi
    obtain ⟨S,hs,hcut,hcap,_⟩ := hw.2.2 i hi
    have aux := hk.cuts _ (proper_of_in_out hs.1 hs.2.1)
    have lower : 1 ≤ cap g x S := by split at aux <;> linarith
    by_cases he : a = s
    · exact ⟨S,he.symm ▸ hs.1,hcut,hcap,lower,S,hs,by rw [if_pos he]⟩
    · have hat : a = t := ha.resolve_left he
      exact ⟨univ \ S,by simp [hat,hs.2.1],by rw [cut_complement]; exact hcut,
        by simpa [cap,cut_complement] using hcap,
        by simpa [cap,cut_complement] using lower,S,hs,by rw [if_neg he]⟩
  let A := B.filter (fun i => 0 < u i)
  have ane : A.Nonempty := by
    by_contra h
    have hzero : mass u B ≤ 0 := by
      apply sum_nonpos
      intro i hi
      exact le_of_not_gt fun he => h ⟨i, mem_filter.mpr ⟨hi,he⟩⟩
    linarith
  have asubs : ∀ i ∈ A, ∃ S, a ∈ S ∧ i ∈ cut g S ∧
      cap g (x+u) S = 2 ∧ 1 ≤ cap g x S ∧
      (∃ U, Narrow g s t x U ∧ S = if a = s then U else univ \ U) :=
    fun i hi => all i (mem_filter.mp hi).1 (mem_filter.mp hi).2
  choose! S hs using asubs
  obtain ⟨i,hi,hmin⟩ := exists_min_image A (fun e => (S e).card) ane
  have sub : A ⊆ cut g (S i) := by
    intro j hj
    have chain : S i ⊆ S j ∨ S j ⊆ S i := by
      obtain ⟨U,hU,hUi⟩ := (hs i hi).2.2.2.2
      obtain ⟨W,hW,hWj⟩ := (hs j hj).2.2.2.2
      rw [hUi,hWj]
      rcases hk.narrow_chain hU hW with h | h
      · split
        · exact Or.inl h
        · exact Or.inr (sdiff_subset_sdiff (Subset.refl _) h)
      · split
        · exact Or.inr h
        · exact Or.inl (sdiff_subset_sdiff (Subset.refl _) h)
    have inc : S i ⊆ S j := chain.elim id fun h =>
      by rw [eq_of_subset_of_card_le h (hmin j hj)]
    apply cut_of_shrink inc (hs j hj).2.1
    have hjB := (mem_filter.mp hj).1
    simp only [B,mem_cut,mem_singleton] at hjB
    by_cases eq : g.src j = a
    · left; rw [eq]; exact (hs i hi).1
    · have eq' : g.dst j = a := by
        by_contra hn
        exact hjB (iff_of_false eq hn)
      right; rw [eq']; exact (hs i hi).1
  have le : mass u B ≤ cap g u (S i) := by
    have eq : mass u B = mass u A := by
      unfold mass
      symm
      apply sum_subset (filter_subset _ _)
      intro e he hne
      exact le_antisymm (le_of_not_gt fun h => hne (mem_filter.mpr ⟨he,h⟩)) (hw.1 e).1
    rw [eq]
    exact sum_le_sum_of_subset_of_nonneg sub fun j _ _ => (hw.1 j).1
  have hit := (hs i hi).2.2.1
  have lo := (hs i hi).2.2.2.1
  change mass u (cut g {a}) ≤ _ at le
  unfold cap at *
  rw [mass_add] at hit low ⊢
  linarith

end PathTSP
