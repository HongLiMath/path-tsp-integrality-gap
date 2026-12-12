import PathTSP.Select
open Finset
open scoped Classical
noncomputable section
namespace PathTSP.Scan
variable {I : Type} [Fintype I] {S : Finset I}

def ends (h : S.card = 2) : I × I :=
  let a := label (show S.Nonempty from card_pos.mp (by omega))
  have m : a ∈ S := label_mem _
  let T := S.erase a
  have ne : T.Nonempty := card_pos.mp (by unfold T;have := card_erase_add_one m;omega)
  (a,label ne)

theorem ends_ok (h : S.card = 2) :
    (ends h).1 ≠ (ends h).2 ∧ S = {(ends h).1,(ends h).2} := by
  let a := (ends h).1
  let b := (ends h).2
  have k : a ∈ S := label_mem (show S.Nonempty from card_pos.mp (by omega))
  have l : b ∈ S.erase a := label_mem (show (S.erase a).Nonempty from
    card_pos.mp (by have := card_erase_add_one k;omega))
  have p : a ≠ b := Ne.symm (mem_erase.mp l).1
  refine ⟨p,Eq.symm (eq_of_subset_of_card_le ?_ ?_)⟩
  · exact insert_subset k (singleton_subset_iff.mpr (mem_erase.mp l).2)
  · change S.card ≤ ({a,b}:Finset I).card
    simp [h,p]
end PathTSP.Scan
