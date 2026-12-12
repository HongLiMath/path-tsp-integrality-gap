import PathTSP.StateSize
open Finset Matrix
open scoped Classical
noncomputable section
namespace PathTSP.LP
open Ell

variable {I : Type} [Fintype I] [DecidableEq I] {B H n : ℕ}
    {x y z d c : I → ℝ} {r : Row I} {R U T : Finset (Row I)}


variable {l u v : ℝ} {a b k i j : ℕ}

theorem inv_frac (h : Size B v) (p : (k:ℝ) < v) (t : v < (k:ℝ) + 1) :
    Size B (1 / (v-k)) := by
  obtain ⟨d,z,n,u,e,_⟩ := h
  have q := sub_pos.mpr p
  have j : Integral (d*(v-k)) := by
    rw [mul_sub];exact e.sub (int_mul z ⟨(k:ℤ),by simp⟩)
  refine ⟨_,j,mul_ne_zero n q.ne',?_,?_⟩
  · rw [abs_mul,abs_of_pos q]
    exact (mul_le_of_le_one_right (abs_nonneg _) (by linarith : v-(k:ℝ) ≤ 1)).trans u
  rw [mul_assoc,mul_one_div,div_self q.ne',mul_one]
  exact ⟨z,u⟩

inductive Visits : ℕ → ℝ → ℝ → ℝ → ℝ → Prop where
  | root (n : ℕ) (l u : ℝ) : Visits n l u l u
  | tail {n : ℕ} {l u y z : ℝ} : u < (⌈l⌉₊:ℝ) →
      Visits n (1/(u-⌊l⌋₊)) (1/(l-⌊l⌋₊)) y z → Visits (n+1) l u y z

theorem visits_small {s t : ℝ} (h : Visits n l u s t) (p : 1 ≤ l) (m : l ≤ u)
    (a : Size B l) (b : Size B u) : 1 ≤ s ∧ s ≤ t ∧ Size B s ∧ Size B t := by
  induction h with
  | root => exact ⟨p,m,a,b⟩
  | @tail n l u y z e _ ih =>
    obtain ⟨_,j,k⟩ := reciprocal p e m
    have v := j.trans_le m
    exact ih ((le_div_iff₀ (sub_pos.mpr v)).mpr (by linarith))
      (one_div_le_one_div_of_le (sub_pos.mpr j) (sub_le_sub_right m _))
      (inv_frac b v k) (inv_frac a j (m.trans_lt k))

theorem bisect_limits (check : ℕ → Bool) (n k : ℕ) :
    k ≤ bisect check n k ∧ bisect check n k + 1 ≤ k+2^n := by
  induction n generalizing k with
  | zero => simp [bisect]
  | succ n ih =>
    rw [bisect,pow_succ]
    split
    · have := ih k;omega
    have := ih (k + 2^n);omega

def reconBits (H B : ℕ) := stages H B + 1 + precisionBits B

theorem recon_bound (check : ℕ → Bool) (H B : ℕ) {s t : ℝ} :
    let n := stages H B
    let d := factor B
    let j := bisect check n d
    Visits n (j/(d:ℝ)) (((j:ℝ)+1)/d) s t →
      1 ≤ s ∧ s ≤ t ∧ Size (reconBits H B) s ∧ Size (reconBits H B) t := by
  intro n d j h
  obtain ⟨m,k⟩ := bisect_limits check n d
  have p := factor_pos B
  have l : (j:ℝ)+1 ≤ 2^(n+1) := by simpa using index_size H B k
  have q : Size (precisionBits B) (d:ℝ) := Size.natCast (by simp [d,factor])
  exact visits_small h ((le_div_iff₀ p).mpr (by rw [one_mul];exact_mod_cast m))
    (div_le_div_of_nonneg_right (by linarith) p.le)
    ((Size.natCast (show (j:ℝ) ≤ 2^(n+1) by linarith)).div q)
    ((Size.ofInt ⟨(j:ℤ)+1,by simp⟩ (by rw [abs_of_nonneg (by positivity)];exact l)).div q)

end PathTSP.LP
