import PathTSP.Iteration
import PathTSP.ScaleInput
open Finset Matrix
open scoped Classical
noncomputable section
namespace PathTSP.LP
open Ell

variable {I : Type} [Fintype I] [DecidableEq I] {B H n : ℕ}
    {x y z d c : I → ℝ} {r : Row I} {R U T : Finset (Row I)}


open Opt

def upper (A : Finset I) (j : ℤ) : Row I := ⟨fun i => if i ∈ A then 1 else 0,j⟩
def Row.rev (r : Row I) : Row I := ⟨fun i => -r.a i,-r.b⟩
def lower (A : Finset I) (j : ℤ) := (upper A j).rev
def equality (A : Finset I) (j : ℤ) : Finset (Row I) := {upper A j,lower A j}

theorem rev_score (r : Row I) (x : I → ℝ) : r.rev.score x = -r.score x := by
  have e : r.rev.normal = -r.normal := by funext i;simp [Row.normal,Row.rev]
  rw [Row.score,e,neg_dotProduct,Row.score]
  simp [Row.rev];ring

theorem up_score (A : Finset I) (j : ℤ) (x : I → ℝ) :
    (upper A j).score x = mass x A - (j:ℝ) := by
  simp [upper,Row.score,dotProduct,mass,Row.normal,ite_mul,← sum_filter]
theorem low_score (A : Finset I) (j : ℤ) (x : I → ℝ) :
    (lower A j).score x = (j:ℝ) - mass x A := by
  rw [lower,rev_score,up_score,neg_sub]
theorem eq_score (A : Finset I) (j : ℤ) (x : I → ℝ) :
    (∀ r ∈ equality A j, r.score x ≤ 0) ↔ mass x A = j := by
  simp [equality,up_score,low_score,sub_nonpos]
  exact le_antisymm_iff.symm

theorem Row.small.rev (h : r.small B) : r.rev.small B := by
  simpa [Row.rev,Row.small,Row.normal] using h

theorem up_small (A : Finset I) {j : ℤ} (h : |(j:ℝ)| ≤ 2^B) : (upper A j).small B := by
  refine ⟨h,fun i => ?_⟩
  have k : (1:ℝ) ≤ 2^B := one_le_pow₀ (by norm_num)
  by_cases m : i ∈ A <;> simp [Row.normal,upper,m] <;> linarith

theorem eq_small (A : Finset I) {j : ℤ} (h : |(j:ℝ)| ≤ 2^B) : Bounds (equality A j) B := by
  intro r t
  simp only [equality,mem_insert,mem_singleton] at t
  rcases t with rfl|rfl
  · exact up_small A h
  exact (up_small A h).rev

def arc (z : I × I) : Row I := ⟨fun i => coordinate z.1 i - coordinate z.2 i,0⟩

theorem arc_score (z : I × I) (x : I → ℝ) : (arc z).score x = x z.1 - x z.2 := by
  have e : (arc z).normal = coeff (coordinate z.1) - coeff (coordinate z.2) := by
    funext i;simp [arc,Row.normal,coeff]
  rw [Row.score,e,sub_dotProduct,coordinate_dot,coordinate_dot];simp [arc]

def orderRows (M : Finset (I × I)) (A C : Finset I) :=
  (M.image arc ∪ A.image (fun i => lower {i} 1)) ∪ C.image (fun i => upper {i} 0)

theorem order_bound (M : Finset (I × I)) (A C : Finset I) :
    Bounds (orderRows M A C) 0 := by
  intro r m
  simp only [orderRows,mem_union,mem_image] at m
  rcases m with (⟨z,_,rfl⟩|⟨i,_,rfl⟩)|⟨i,_,rfl⟩
  · refine ⟨by simp [arc],fun i => ?_⟩
    by_cases a : i = z.1 <;> by_cases b : i = z.2 <;>
      norm_num [Row.normal,arc,coordinate,Pi.single_apply,a,b] <;> simp_all
  · exact (up_small _ (by norm_num : |((1:ℤ):ℝ)| ≤ 2^0)).rev
  exact up_small _ (by simp)

theorem order_eq (M : Finset (I × I)) (A C : Finset I) :
    Feas (orderRows M A C) = OrderLP M A C := by
  funext x
  apply propext
  simp only [Feas,orderRows,forall_mem_union,forall_mem_image,arc_score,
    low_score,up_score,Int.cast_one,Int.cast_zero,sub_nonpos]
  simp only [mass,sum_singleton]
  constructor
  · rintro ⟨b,⟨j,l⟩,r⟩
    exact ⟨b,fun i m => le_antisymm (b i).2 (l m),fun i m => le_antisymm (r m) (b i).1,j⟩
  intro k
  exact ⟨k.box,⟨k.arcs,fun i m => (k.pins i m).ge⟩,fun i m => (k.zeros i m).le⟩

def closure (I : Type) [Fintype I] [DecidableEq I] : ClosureSolver I where
  run M A C c := ideal (orderRows M A C) c
  ok M A C c := by rw [← order_eq];exact ideal_ok ..

end PathTSP.LP
