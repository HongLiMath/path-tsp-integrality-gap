import PathTSP.Quad
open Finset Matrix
open scoped Classical
noncomputable section
namespace PathTSP.Ell
variable {I : Type} [Fintype I] [DecidableEq I]
    {P M : Matrix I I ℝ} {r c q x y z : I → ℝ} {a b d L : ℝ}

def outer (x y : I → ℝ) : Matrix I I ℝ := Matrix.of fun i j => x i * y j

@[simp] theorem outer_apply (x y : I → ℝ) (i j : I) : outer x y i j = x i * y j := rfl

theorem act_scale (a : ℝ) (P : Matrix I I ℝ) (x : I → ℝ) :
    (a • P) *ᵥ x = a • P *ᵥ x := by
  funext i
  simp [mulVec,dotProduct,smul_apply,mul_sum,mul_assoc]

theorem act_outer (x y z : I → ℝ) :
    (outer x y) *ᵥ z = (y ⬝ᵥ z) • x := by
  funext i
  simp [mulVec,dotProduct,outer,mul_sum,sum_mul]
  apply sum_congr rfl
  intro j _
  ring

theorem mult_outer (P : Matrix I I ℝ) (x y : I → ℝ) :
    P * outer x y = outer (P *ᵥ x) y := by
  ext i j
  simp [mul_apply,mulVec,dotProduct,sum_mul,mul_assoc]

theorem det_outer (x y : I → ℝ) : (1 + outer x y).det = 1 + y ⬝ᵥ x := by
  have e : outer x y = replicateCol Unit x * replicateRow Unit y := by
    ext i j
    simp [mul_apply]
  rw [e,det_one_add_replicateCol_mul_replicateRow]

def bump (P : Matrix I I ℝ) (q : I → ℝ) (a b : ℝ) := a • P + b • outer q q

theorem Proper.bump_det (h : Proper P) (q : I → ℝ) (pa : 0 < a) (b : ℝ) :
    (bump P q a b).det =
      a ^ Fintype.card I * P.det * (1 + (b/a) * beta P q) := by
  have e : bump P q a b = a • (P * (1 + outer ((b/a) • solve P q) q)) := by
    rw [mul_add,mul_one,mult_outer,mulVec_smul,h.sol]
    ext i j
    simp [bump,smul_apply]
    field_simp;ring
  rw [e,det_smul,det_mul,det_outer,dotProduct_smul,smul_eq_mul,beta]
  ring

theorem bump_form (P : Matrix I I ℝ) (q x : I → ℝ) (a b : ℝ) :
    form (bump P q a b) x = a * form P x + b * (q ⬝ᵥ x)^2 := by
  rw [form,bump,add_mulVec,act_scale,act_scale,act_outer,dotProduct_add,
    dotProduct_smul,dotProduct_smul,dotProduct_smul,form,dotProduct_comm x q]
  simp only [smul_eq_mul];ring

theorem Proper.bump (h : Proper P) (m : q ≠ 0) (pa : 0 < a) (nb : 0 ≤ b) :
    Proper (bump P q a b) := by
  constructor
  · intro x y
    simp only [PathTSP.Ell.bump,add_mulVec,act_scale,act_outer,dotProduct_add,dotProduct_smul,
      smul_eq_mul,h.sym x y,dotProduct_comm x q,dotProduct_comm y q]
    ring
  · intro x
    rw [bump_form]
    exact add_nonneg (mul_nonneg pa.le (h.nn x)) (mul_nonneg nb (sq_nonneg _))
  rw [h.bump_det q pa]
  exact mul_pos (mul_pos (pow_pos pa _) h.pos) (add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg (div_nonneg nb pa.le) (h.beta_pos m).le))

end PathTSP.Ell
