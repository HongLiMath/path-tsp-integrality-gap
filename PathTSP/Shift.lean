import PathTSP.Bump
open Finset Matrix
open scoped Classical
noncomputable section
namespace PathTSP.Ell
variable {I : Type} [Fintype I] [DecidableEq I]
    {P M : Matrix I I ℝ} {r c q x y z : I → ℝ} {a b d L : ℝ}

def energy (P : Matrix I I ℝ) (r x : I → ℝ) := form P (x - solve P r)

theorem Proper.expand (h : Proper P) (r x : I → ℝ) :
    energy P r x = form P x - 2 * x ⬝ᵥ r + form P (solve P r) := by
  rw [energy,h.sym.sub,h.sol]

def gain (P : Matrix I I ℝ) (r q : I → ℝ) (d a b L : ℝ) (x : I → ℝ) :=
  a * energy P r x + b * ((q ⬝ᵥ x - d) / L)^2 + 2 * b * ((q ⬝ᵥ x - d) / L)

def adjust (r q : I → ℝ) (d a b L : ℝ) :=
  a • r + (b*d/L^2 - b/L) • q

theorem Proper.identity (h : Proper P) (r : I → ℝ) (m : q ≠ 0) (d : ℝ)
    (pa : 0 < a) (nb : 0 ≤ b) (pL : 0 < L) (x : I → ℝ) :
    let M := PathTSP.Ell.bump P q a (b/L^2)
    let u := adjust r q d a b L
    energy M u x = gain P r q d a b L x - gain P r q d a b L (solve M u) := by
  let M := PathTSP.Ell.bump P q a (b/L^2)
  let u := adjust r q d a b L
  have ok : Proper M := h.bump m pa (div_nonneg nb (sq_nonneg _))
  have k (z : I → ℝ) : gain P r q d a b L z = energy M u z +
      (a * form P (solve P r) + b * (d/L)^2 - 2*b*d/L - form M (solve M u)) := by
    rw [gain,h.expand,ok.expand]
    simp only [M,u,adjust,bump_form,dotProduct_add,dotProduct_smul,smul_eq_mul,dotProduct_comm z q]
    ring
  change energy M u x = _ - gain _ _ _ _ _ _ _ (solve M u)
  rw [k x,k (solve M u),show energy M u (solve M u) = 0 from by simp [energy,form]]
  ring

theorem gain_low_arith {v w t z : ℝ} (pa : 1/2 ≤ a) (nb : 0 ≤ b) (pL : 0 < L)
    (bw : w ≤ 4 * L^2) (side : t ≤ z)
    (nn : 0 ≤ v + 2*(b/(a*L))*t + (b/(a*L))^2 * w) :
    -(8*b^2) ≤ a*v + b*(z/L)^2 + 2*b*(z/L) := by
  have a0 : 0 < a := by linarith
  have e : a * (v + 2*(b/(a*L))*t + (b/(a*L))^2*w) =
      a*v + 2*b*(t/L) + b^2*w/(a*L^2) := by field_simp;ring
  have l := mul_nonneg a0.le nn
  rw [e] at l
  have k : b^2*w/(a*L^2) ≤ 8*b^2 := by
    apply (div_le_iff₀ (by positivity : 0 < a*L^2)).mpr
    calc
      _ ≤ b^2 * (4*L^2) := mul_le_mul_of_nonneg_left bw (sq_nonneg _)
      _ ≤ _ := by
        nlinarith only [mul_le_mul_of_nonneg_right pa (show 0 ≤ 8*b^2*L^2 by positivity)]
  have s := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right side pL.le)
    (show 0 ≤ 2*b by positivity)
  linarith [mul_nonneg nb (sq_nonneg (z/L))]

theorem Proper.gain_lower (h : Proper P) (pa : 1/2 ≤ a) (nb : 0 ≤ b) (pL : 0 < L)
    (bw : beta P q ≤ 4 * L^2) (side : d ≤ q ⬝ᵥ solve P r) (x : I → ℝ) :
    -(8*b^2) ≤ gain P r q d a b L x := by
  apply gain_low_arith pa nb pL bw _ (h.shift q (x - solve P r) (b/(a*L)))
  rw [dotProduct_sub]
  linarith

theorem Proper.gain_upper (h : Proper P) (m : q ≠ 0) (pa : 0 < a) (nb : 0 ≤ b)
    (pL : 0 < L) (bw : beta P q ≤ 4 * L^2) (side : d ≤ q ⬝ᵥ solve P r)
    (survives : q ⬝ᵥ x ≤ d) (old : energy P r x ≤ 1) :
    gain P r q d a b L x ≤ a := by
  have s := (h.cauchy m (x - solve P r)).trans (mul_le_mul_of_nonneg_left old (h.beta_pos m).le)
  rw [dotProduct_sub,mul_one] at s
  have lo : -2 ≤ (q ⬝ᵥ x - d)/L := by
    apply (le_div_iff₀ pL).mpr
    have k : -(2*L) ≤ q ⬝ᵥ x - q ⬝ᵥ solve P r := by
      nlinarith only [s,bw,pL]
    linarith
  have hi := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr survives) pL.le
  have v := mul_nonpos_of_nonpos_of_nonneg hi (sub_nonneg.mpr lo)
  unfold gain
  linarith [mul_nonpos_of_nonneg_of_nonpos nb v,mul_le_mul_of_nonneg_left old pa.le]

end PathTSP.Ell
