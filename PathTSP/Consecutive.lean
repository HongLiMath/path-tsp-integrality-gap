import PathTSP.RingCode
import PathTSP.Simple
open Finset
open scoped Classical
noncomputable section
namespace PathTSP.RingMetric
variable {n : ℕ}


theorem split_front (f : Fin (n+1) → ℝ) :
    ∑ i, f i = f 0 + ∑ i : Fin n, f i.succ := by
  rw [← add_sum_erase _ f (mem_univ (0 : Fin (n+1)))]
  congr 1
  symm
  apply sum_bij (fun i _ => i.succ)
  · intro i _
    exact mem_erase.mpr ⟨Fin.succ_ne_zero _,mem_univ _⟩
  · intro i _ j _ e
    exact Fin.succ_injective n e
  · intro j hj
    have n0 := (mem_erase.mp hj).1
    have gt : 0 < j.val := Nat.pos_of_ne_zero fun h => n0 (Fin.ext h)
    exact ⟨⟨j.val-1,by omega⟩,mem_univ _,Fin.ext (by simp;omega)⟩
  · intros; rfl

theorem split_back (f : Fin (n+1) → ℝ) :
    ∑ i, f i = f (Fin.last n) + ∑ i : Fin n, f i.castSucc := by
  rw [← add_sum_erase _ f (mem_univ (Fin.last n))]
  congr 1
  symm
  apply sum_bij (fun i _ => i.castSucc)
  · intro i _
    exact mem_erase.mpr ⟨fun e => i.isLt.ne (congrArg Fin.val e),mem_univ _⟩
  · intro i _ j _ e
    exact Fin.ext (congrArg (@Fin.val (n+1)) e)
  · intro j hj
    have h : j.val ≠ n := fun e => (mem_erase.mp hj).1 (Fin.ext e)
    exact ⟨⟨j.val,by omega⟩,mem_univ _,Fin.ext rfl⟩
  · intros;rfl

def switches {V : Type} (S : Finset V) (p : Fin (n+1) → V) :=
  ∑ i : Fin n, crossing S (p i.castSucc) (p i.succ)

theorem triangle_cross {V : Type} (S : Finset V) (a b c : V) :
    crossing S a c ≤ crossing S a b + crossing S b c := by
  by_cases i : a ∈ S <;> by_cases j : b ∈ S <;> by_cases k : c ∈ S <;>
    norm_num [crossing,separates,i,j,k]

theorem switches_lower {V : Type} (S : Finset V) (p : Fin (n+1) → V)
    (i : Fin (n+1)) :
    crossing S (p 0) (p i) + crossing S (p i) (p (Fin.last n)) ≤ switches S p := by
  induction n with
  | zero =>
    have e : i = 0 := Fin.ext (show i.val = 0 by omega) 
    simp [e,switches,crossing,separates,show Fin.last 0 = 0 from rfl]
  | succ n ih =>
    let q : Fin (n+1) → V := fun i => p i.succ
    have split : switches S p = crossing S (p 0) (q 0) + switches S q := by
      unfold switches
      rw [split_front]
      rfl
    rw [split]
    have lastq : p (Fin.last (n+1)) = q (Fin.last n) := rfl
    rw [lastq]
    refine Fin.cases ?_ (fun j => ?_) i
    · have e := ih q 0
      have z (a : V) : crossing S a a = 0 := by simp [crossing,separates]
      rw [z] at e ⊢
      linarith [triangle_cross S (p 0) (q 0) (q (Fin.last n))]
    · change crossing S (p 0) (q j) + crossing S (q j) (q (Fin.last n)) ≤ _
      linarith [ih q j,triangle_cross S (p 0) (q 0) (q j)]

end PathTSP.RingMetric
