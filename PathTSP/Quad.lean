import PathTSP.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Determinant.Misc
import Mathlib.Data.Rat.Floor
open Finset Matrix
open scoped Classical
noncomputable section
namespace PathTSP.Ell
variable {I : Type} [Fintype I] [DecidableEq I]
    {P M : Matrix I I ℝ} {r c q x y z : I → ℝ} {a b d L : ℝ}


def form (P : Matrix I I ℝ) (x : I → ℝ) := x ⬝ᵥ P *ᵥ x

def Sym (P : Matrix I I ℝ) := ∀ x y, x ⬝ᵥ P *ᵥ y = y ⬝ᵥ P *ᵥ x

structure Proper (P : Matrix I I ℝ) : Prop where
  sym : Sym P
  nn : ∀ x, 0 ≤ form P x
  pos : 0 < P.det

def solve (P : Matrix I I ℝ) (r : I → ℝ) := P⁻¹ *ᵥ r
def beta (P : Matrix I I ℝ) (q : I → ℝ) := q ⬝ᵥ solve P q

theorem Proper.sol (h : Proper P) (r : I → ℝ) : P *ᵥ solve P r = r := by
  rw [solve,mulVec_mulVec,mul_nonsing_inv _ (IsUnit.mk0 _ h.pos.ne'),one_mulVec]

theorem form_scale (P : Matrix I I ℝ) (x : I → ℝ) (b : ℝ) :
    form P (b • x) = b^2 * form P x := by
  rw [form,mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,form];ring

theorem Sym.add (h : Sym P) (x y : I → ℝ) :
    form P (x + y) = form P x + 2 * x ⬝ᵥ P *ᵥ y + form P y := by
  simp only [form,mulVec_add,add_dotProduct,dotProduct_add,h y x];ring
theorem Sym.sub (h : Sym P) (x y : I → ℝ) :
    form P (x - y) = form P x - 2 * x ⬝ᵥ P *ᵥ y + form P y := by
  simp only [form,mulVec_sub,sub_dotProduct,dotProduct_sub,h y x];ring

theorem Proper.shift (h : Proper P) (q x : I → ℝ) (t : ℝ) :
    0 ≤ form P x + 2*t*(q ⬝ᵥ x) + t^2 * beta P q := by
  have n := h.nn (x + t • solve P q)
  rw [h.sym.add,form_scale,mulVec_smul,h.sol,dotProduct_smul,smul_eq_mul,dotProduct_comm x] at n
  have eq : form P (solve P q) = beta P q := by rw [form,h.sol,dotProduct_comm];rfl
  rw [eq] at n
  linarith

theorem dotpos (q : I → ℝ) : 0 ≤ q ⬝ᵥ q := sum_nonneg fun _ _ => mul_self_nonneg _

theorem Proper.beta_pos (h : Proper P) (m : q ≠ 0) : 0 < beta P q := by
  have p : 0 < q ⬝ᵥ q := lt_of_le_of_ne (dotpos q) (Ne.symm (mt dotProduct_self_eq_zero.mp m))
  have e := h.shift q q (-(form P q + 1)/(q ⬝ᵥ q))
  have t : 2*(-(form P q + 1)/(q ⬝ᵥ q))*(q ⬝ᵥ q) = -2*(form P q + 1) := by
    field_simp;ring
  rw [t] at e
  by_contra! no
  linarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (-(form P q + 1)/(q ⬝ᵥ q))) no,h.nn q]

theorem Proper.cauchy (h : Proper P) (m : q ≠ 0) (x : I → ℝ) :
    (q ⬝ᵥ x)^2 ≤ beta P q * form P x := by
  have p := h.beta_pos m
  have e := mul_nonneg p.le (h.shift q x (-(q ⬝ᵥ x)/beta P q))
  apply sub_nonneg.mp
  convert e using 1
  field_simp
  ring

end PathTSP.Ell
