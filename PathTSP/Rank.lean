import PathTSP.Basic
open Finset
open scoped Classical
noncomputable section
namespace PathTSP
variable {A D G : Type} [Fintype A] [Fintype D] [Fintype G]

/-- Option.none is the artificial vertex. Nonempty classes all have a
representative with no outgoing arc, or contain the artificial vertex. -/
theorem directed_rank (π : Option A → D) (surj : Function.Surjective π)
    (depth : A → ℕ) (chosen : Finset A)
    (go : ∀ i ∈ chosen, π (some i) = π none ∨
      ∃ j, depth j < depth i ∧ π (some i) = π (some j)) :
    chosen.card + Fintype.card D ≤ Fintype.card A + 1 := by
  let rem := univ \ chosen
  let dst : A → D := fun i => π (some i)
  have cover : (univ : Finset D) ⊆ insert (π none) (rem.image dst) := by
    intro d _
    by_cases h : d = π none
    · exact mem_insert.mpr (Or.inl h)
    let fibre := univ.filter fun i => dst i = d
    have ex : fibre.Nonempty := by
      obtain ⟨i,hi⟩ := surj d
      cases i with
      | none => exact False.elim (h hi.symm)
      | some i => exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
    obtain ⟨i,hi,hmin⟩ := exists_min_image fibre depth ex
    have hd := (mem_filter.mp hi).2
    have hn : i ∉ chosen := by
      intro his
      rcases go i his with ht | ⟨j,hj,heq⟩
      · exact h (hd.symm.trans ht)
      · exact (not_le.mpr hj) (hmin j (mem_filter.mpr ⟨mem_univ _,heq.symm.trans hd⟩))
    exact mem_insert.mpr (Or.inr (mem_image.mpr
      ⟨i,mem_sdiff.mpr ⟨mem_univ _,hn⟩,hd⟩))
  have a := card_le_card cover
  have b := card_insert_le (π none) (rem.image dst)
  have c : (rem.image dst).card ≤ rem.card := card_image_le
  have d : rem.card = Fintype.card A - chosen.card := by
    rw [show rem = univ \ chosen from rfl,card_sdiff (subset_univ chosen),card_univ]
  rw [card_univ] at a
  have := card_le_univ chosen
  omega

/-- Root visits count once per group, including when there are two roots. -/
theorem rank_count (π : Option A → D) (surj : Function.Surjective π)
    (depth : A → ℕ) (group : A → G) (roots hit : Finset A) (vis : Finset G)
    (nonroot : ∀ i ∈ hit, i ∉ roots ∧ (π (some i) = π none ∨
      ∃ j, depth j < depth i ∧ π (some i) = π (some j)))
    (visit : ∀ b ∈ vis, ∃ i ∈ roots, group i = b ∧ π (some i) = π none) :
    hit.card + vis.card + Fintype.card D ≤ Fintype.card A + 1 := by
  let R := roots.filter (fun i => π (some i) = π none)
  have inc : vis ⊆ R.image group := by
    intro b hb
    obtain ⟨i,hi,hb',hc⟩ := visit b hb
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,hc⟩,hb'⟩
  have hle : vis.card ≤ R.card := (card_le_card inc).trans card_image_le
  have dis : Disjoint hit R :=
    disjoint_left.mpr fun i hi hr => (nonroot i hi).1 (mem_filter.mp hr).1
  have dr := directed_rank π surj depth (hit ∪ R) (by
    intro i hi
    rcases mem_union.mp hi with h | h
    · exact (nonroot i h).2
    · exact Or.inl (mem_filter.mp h).2)
  rw [card_union_of_disjoint dis] at dr
  omega

/-- Number of roots is bounded from above by the number of available
forest components in the selected blocks, with no independence assumption. -/
theorem roots_bound (roots : Finset A) (group : A → G) (k : G → ℕ)
    (hk : ∀ b, (roots.filter fun i => group i = b).card ≤ k b) :
    roots.card ≤ ∑ b, k b := by
  have tr := sum_le_sum (s := univ) (fun b _ => hk b)
  rw [← card_eq_sum_card_fiberwise (s := roots) (t := univ) (f := group)
    (fun _ _ => mem_univ _)] at tr
  exact tr

end PathTSP
