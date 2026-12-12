import PathTSP.Shift
open Finset Matrix
open scoped Classical
noncomputable section
namespace PathTSP.Ell
variable {I : Type} [Fintype I] [DecidableEq I]
    {P M : Matrix I I ℝ} {r c q x y z : I → ℝ} {a b d L : ℝ}

def rate (n : ℕ) : ℝ := 1 / (64*n)
def retain (n : ℕ) : ℝ := 1 - 8 * (rate n)^2

variable {n : ℕ}
theorem params (hn : 0 < n) :
    0 < rate n ∧ rate n ≤ 1/64 ∧ 1/2 ≤ retain n ∧ retain n ≤ 1 ∧
    1 + rate n/2 ≤ retain n ^ n * (1 + rate n) := by
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  have p : 0 < (64:ℝ)*n := by positivity
  have r : 0 < rate n := by rw [rate];positivity
  have l : rate n ≤ 1/64 := by rw [rate,div_le_div_iff₀ p (by norm_num)];linarith
  have a : 1/2 ≤ retain n := by unfold retain;nlinarith
  have u : retain n ≤ 1 := by unfold retain;nlinarith [sq_nonneg (rate n)]
  have e : (n:ℝ)*rate n = 1/64 := by rw [rate];field_simp;ring
  have k : 1 - rate n/8 ≤ retain n ^ n := by
    have w := one_add_mul_le_pow (show -2 ≤ -(8*(rate n)^2) by unfold retain at a;linarith) n
    rw [retain,sub_eq_add_neg]
    exact le_trans (by linarith [congrArg (fun v => v * rate n) e]) w
  refine ⟨r,l,a,u,?_⟩
  exact le_trans (by nlinarith) (mul_le_mul_of_nonneg_right k (by positivity : 0 ≤ 1 + rate n))

structure Shape (I : Type) where
  P : Matrix I I ℝ
  r : I → ℝ

namespace Shape

def center (m : Shape I) := solve m.P m.r
def inside (m : Shape I) (x : I → ℝ) := energy m.P m.r x ≤ 1
def update (m : Shape I) (q : I → ℝ) (d L : ℝ) : Shape I :=
  let n := Fintype.card I
  ⟨bump m.P q (retain n) (rate n/L^2), adjust m.r q d (retain n) (rate n) L⟩

variable {m : Shape I}

structure Step (m : Shape I) (q : I → ℝ) (d L : ℝ) : Prop where
  proper : Proper m.P
  ne : q ≠ 0
  pos : 0 < L
  lower : L^2 ≤ beta m.P q
  upper : beta m.P q ≤ 4 * L^2
  separates : d ≤ q ⬝ᵥ m.center

namespace Step
variable (h : Step m q d L)
include h

theorem dim : 0 < Fintype.card I := by
  by_contra! no
  letI : IsEmpty I := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_le_zero no)
  exact h.ne (funext fun i => isEmptyElim i)

theorem ok : Proper (m.update q d L).P := by
  obtain ⟨r,_,a,_⟩ := params h.dim
  exact h.proper.bump h.ne (by linarith) (div_nonneg r.le (sq_nonneg L))

theorem contains (v : m.inside x) (survive : q ⬝ᵥ x ≤ d) : (m.update q d L).inside x := by
  obtain ⟨r,_,a,_⟩ := params h.dim
  have pos : 0 < retain (Fintype.card I) := by linarith
  have hi := h.proper.gain_upper h.ne pos r.le h.pos h.upper h.separates survive v
  have lo := h.proper.gain_lower a r.le h.pos h.upper h.separates (m.update q d L).center
  have eq := h.proper.identity m.r h.ne d pos r.le h.pos x
  change energy (m.update q d L).P (m.update q d L).r x = _ -
    gain m.P m.r q d (retain (Fintype.card I)) (rate (Fintype.card I)) L (m.update q d L).center at eq
  unfold inside
  rw [eq]
  unfold retain at *
  linarith only [lo,hi]

theorem grows :
    (1 + rate (Fintype.card I)/2) * m.P.det ≤ (m.update q d L).P.det := by
  let n := Fintype.card I
  obtain ⟨r,_,a,u,w⟩ := params h.dim
  have pa : 0 < retain n := by unfold n;linarith
  have pL := h.pos
  have v : rate n ≤ rate n / L^2 / retain n * beta m.P q := by
    have lo : rate n / L^2 ≤ rate n / L^2 / retain n :=
      le_div_self (by unfold n;positivity) pa u
    exact le_trans (le_of_eq (div_mul_cancel₀ (rate n) (by positivity : L^2 ≠ 0)).symm)
      (mul_le_mul lo h.lower (sq_nonneg _) (by unfold n;positivity))
  simp only [update]
  rw [h.proper.bump_det q pa]
  have e := mul_le_mul_of_nonneg_right
    (w.trans (mul_le_mul_of_nonneg_left (add_le_add (le_refl (1:ℝ)) v) (pow_nonneg pa.le _)))
    h.proper.pos.le
  unfold n at *
  linarith only [e]

theorem stretch (x : I → ℝ) :
    form m.P x / 2 ≤ form (m.update q d L).P x ∧
      form (m.update q d L).P x ≤ 2 * form m.P x := by
  let b := rate (Fintype.card I)
  obtain ⟨r,l,a,u,_⟩ := params h.dim
  have pL := h.pos
  have nn := h.proper.nn x
  have k : 0 ≤ b / L^2 := div_nonneg r.le (sq_nonneg _)
  have v := (h.proper.cauchy h.ne x).trans (mul_le_mul_of_nonneg_right h.upper nn)
  have t : b / L^2 * (q ⬝ᵥ x)^2 ≤ 4 * b * form m.P x :=
    (mul_le_mul_of_nonneg_left v k).trans_eq (by field_simp;ring)
  simp only [update,bump_form]
  unfold b at *
  constructor
  · linarith [mul_le_mul_of_nonneg_right a nn,mul_nonneg k (sq_nonneg (q ⬝ᵥ x))]
  · linarith [mul_le_mul_of_nonneg_right l nn,mul_le_mul_of_nonneg_right u nn]

end Step
end Shape

end PathTSP.Ell
