import PathTSP.Corner
open Finset Matrix
open scoped Classical
noncomputable section
namespace PathTSP.LP
open Ell

variable {I : Type} [Fintype I] [DecidableEq I] {B H n : ℕ}
    {x y z d c : I → ℝ} {r : Row I} {R U T : Finset (Row I)}


def GridAt (B : ℕ) (x : I → ℝ) := ∃ v : ℝ, Integral v ∧ 1 ≤ v ∧ v ≤ 2^B ∧
    ∀ i, Integral (v * x i)

theorem int_mul {a b : ℝ} (h : Integral a) (k : Integral b) : Integral (a*b) := by
  obtain ⟨i,rfl⟩ := h;obtain ⟨j,rfl⟩ := k;exact ⟨i*j,by simp⟩

theorem int_sum {J : Type} [Fintype J] (f : J → ℝ) (h : ∀ i, Integral (f i)) :
    Integral (∑ i, f i) := integral_sum univ (fun j _ => h j)

theorem int_det {M : Matrix I I ℝ} (k : ∀ i j, Integral (M i j)) : Integral M.det := by
  choose z hz using k
  let N : Matrix I I ℤ := Matrix.of z
  refine ⟨N.det,?_⟩
  rw [Int.cast_det]
  congr 1
  ext i j
  exact hz i j

theorem int_nonzero {a : ℝ} (h : Integral a) (n : a ≠ 0) : 1 ≤ |a| := by
  obtain ⟨k,rfl⟩ := h
  have : k ≠ 0 := by exact_mod_cast n
  exact_mod_cast (show (1:ℤ) ≤ |k| from by have := abs_pos.mpr this;omega)

theorem solve_product {M : Matrix I I ℝ} (m : M *ᵥ x = y) (i : I) :
    M.det * x i = (M.updateCol i y).det := by
  rw [← cramer_apply,cramer_eq_adjugate_mulVec,← m,mulVec_mulVec,adjugate_mul,
    act_scale,one_mulVec,Pi.smul_apply,smul_eq_mul]

theorem grid_solution {M : Matrix I I ℝ} (k : ∀ i j, Integral (M i j))
    (u : ∀ i, Integral (y i)) (m : M *ᵥ x = y) (inv : M.det ≠ 0)
    (bd : ∀ i j, |M i j| ≤ 2^B) : GridAt (detBits (Fintype.card I) B) x := by
  have z := int_det k
  refine ⟨|M.det|,?_,int_nonzero z inv,det_bound bd,?_⟩
  · obtain ⟨w,h⟩ := z
    exact ⟨|w|,by rw [h,Int.cast_abs]⟩
  intro i
  have h : Integral (M.det*x i) := by
    rw [solve_product m]
    apply int_det
    intro a b
    rw [updateCol_apply];split
    · exact u _
    · exact k _ _
  rcases le_total 0 M.det with t|t
  · rwa [abs_of_nonneg t]
  rw [abs_of_nonpos t,neg_mul]
  simpa using (show Integral (0:ℝ) from ⟨0,by simp⟩).sub h

def gram (U : Finset (Row I)) : Matrix I I ℝ :=
  Matrix.of fun i j => ∑ r ∈ U, r.normal i * r.normal j

def rhs (U : Finset (Row I)) (i : I) :=
  ∑ r ∈ U, r.normal i * (r.b:ℝ)

theorem gram_mul (U : Finset (Row I)) (x : I → ℝ) (i : I) :
    (gram U *ᵥ x) i = ∑ r ∈ U, r.normal i * (r.normal ⬝ᵥ x) := by
  simp only [gram,mulVec,dotProduct,of_apply,mul_sum,sum_mul,mul_assoc]
  rw [sum_comm]

theorem gram_form (U : Finset (Row I)) (x : I → ℝ) :
    form (gram U) x = ∑ r ∈ U, (r.normal ⬝ᵥ x)^2 := by
  rw [form,dotProduct]
  simp only [gram_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro r _
  simp only [← mul_assoc,← sum_mul]
  rw [← dotProduct,dotProduct_comm x,sq]

def tightAt (R : Finset (Row I)) (x : I → ℝ) := (allRows R).filter fun r => r.score x = 0

theorem Corner.det (h : Corner R x) : (gram (tightAt R x)).det ≠ 0 := by
  intro n
  obtain ⟨d,ne,z⟩ := exists_mulVec_eq_zero_iff.mpr n
  have e := gram_form (tightAt R x) d
  rw [form,z,dotProduct_zero] at e
  apply ne
  apply h
  intro r m v
  have a : (r.normal ⬝ᵥ d)^2 ≤ 0 := (single_le_sum
    (f := fun j : Row I => (j.normal ⬝ᵥ d)^2) (fun _ _ => sq_nonneg _)
    (show r ∈ tightAt R x from mem_filter.mpr ⟨m,v⟩)).trans_eq e.symm
  nlinarith

theorem tight_mul (R : Finset (Row I)) (x : I → ℝ) :
    gram (tightAt R x) *ᵥ x = rhs (tightAt R x) := by
  funext i
  rw [gram_mul,rhs]
  apply sum_congr rfl
  intro r m
  rw [sub_eq_zero.mp (show r.normal ⬝ᵥ x - (r.b:ℝ) = 0 from (mem_filter.mp m).2)]

end PathTSP.LP
