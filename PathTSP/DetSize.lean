import PathTSP.Update
open Finset Matrix
open scoped Classical
noncomputable section
namespace PathTSP.Ell
variable {I : Type} [Fintype I] [DecidableEq I]
    {P M : Matrix I I ℝ} {r c q x y z : I → ℝ} {a b d L : ℝ}

def detBits (n B : ℕ) := (n + B)*n

theorem power_bound (n : ℕ) : (n:ℝ) ≤ 2^n := by
  exact_mod_cast (Nat.lt_two_pow_self (n:=n)).le

theorem det_bound {B : ℕ} (h : ∀ i j, |P i j| ≤ 2^B) :
    |P.det| ≤ 2 ^ detBits (Fintype.card I) B := by
  let n := Fintype.card I
  have k (σ : Equiv.Perm I) :
      |((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, P (σ i) i| ≤ (2^B:ℝ)^n := by
    have z : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e|e <;> simp [e]
    rw [abs_mul,z,one_mul,abs_prod]
    exact (prod_le_prod (fun _ _ => abs_nonneg _) (fun i _ => h (σ i) i)).trans_eq
      (by simp [n])
  have le : (n.factorial:ℝ) ≤ (2^n:ℝ)^n := by
    exact le_trans (show (n.factorial:ℝ) ≤ (n:ℝ)^n by exact_mod_cast Nat.factorial_le_pow n)
      (pow_le_pow_left₀ (by positivity) (power_bound n) n)
  rw [Matrix.det_apply']
  apply (abs_sum_le_sum_abs ..).trans
  apply (sum_le_sum (s := univ) (fun i _ => k i)).trans
  rw [sum_const,card_univ,Fintype.card_perm,nsmul_eq_mul,detBits,pow_mul,pow_add,mul_pow]
  exact mul_le_mul_of_nonneg_right le (by positivity)

def unit (i : I) : I → ℝ := Pi.single i 1
theorem u_entry (P : Matrix I I ℝ) (i j : I) : unit i ⬝ᵥ P *ᵥ unit j = P i j := by
  rw [unit,unit,mulVec_single_one,single_dotProduct,one_mul,transpose_apply]

theorem diag (P : Matrix I I ℝ) (i : I) : form P (unit i) = P i i := u_entry .. 

theorem Proper.entries (h : Proper P) (u : ∀ i, P i i ≤ a) (i j : I) : |P i j| ≤ a := by
  have l := h.nn (unit i + unit j)
  have r := h.nn (unit i - unit j)
  rw [h.sym.add,diag,diag,u_entry] at l
  rw [h.sym.sub,diag,diag,u_entry] at r
  exact abs_le.mpr ⟨by linarith [u i,u j],by linarith [u i,u j]⟩

def radius (B : ℕ) : ℝ := 1 / 2^B
def Around (x : I → ℝ) (B : ℕ) (z : I → ℝ) :=
  ∃ i, z = x + radius B • unit i ∨ z = x - radius B • unit i

theorem Shape.bound {m : Shape I} {B : ℕ} (h : Proper m.P)
    (fits : ∀ z, Around x B z → m.inside z) :
    m.P.det ≤ 2 ^ detBits (Fintype.card I) (2*B) := by
  apply le_trans (le_abs_self _)
  apply det_bound
  apply h.entries
  intro i
  let v := radius B • unit i
  have l : form m.P (x + v - m.center) ≤ 1 := fits _ ⟨i,Or.inl rfl⟩
  have r : form m.P (x - v - m.center) ≤ 1 := fits _ ⟨i,Or.inr rfl⟩
  rw [add_sub_right_comm,h.sym.add] at l
  rw [sub_right_comm,h.sym.sub] at r
  have y : form m.P v ≤ 1 := by linarith [h.nn (x - m.center)]
  rw [form_scale,diag,radius,div_pow,one_pow,one_div,inv_mul_le_iff₀ (by positivity),mul_one] at y
  rw [Nat.mul_comm 2 B,pow_mul]
  exact y

end PathTSP.Ell
