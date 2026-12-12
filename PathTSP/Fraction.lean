import PathTSP.Total
open Finset Matrix
open scoped Classical
noncomputable section
namespace PathTSP.LP
open Ell

variable {I : Type} [Fintype I] [DecidableEq I] {B H n : ℕ}
    {x y z d c : I → ℝ} {r : Row I} {R U T : Finset (Row I)}


/-- Canonical storage of a rational scalar. The fallback is unreachable
under a size invariant. -/
def stored (a : ℝ) : ℚ :=
  if h : ∃ q : ℚ, (q:ℝ) = a then h.choose else 0

@[simp] theorem stored_cast (q : ℚ) : stored (q:ℝ) = q := by
  have m : ∃ u : ℚ, (u:ℝ) = q := ⟨q,rfl⟩
  rw [stored,dif_pos m]
  exact Rat.cast_injective (α := ℝ) m.choose_spec

theorem Size.frac {a : ℝ} (h : Size B a) : (stored a:ℝ) = a ∧
    ((stored a).den:ℝ) ≤ 2^B ∧ |((stored a).num:ℝ)| ≤ 2^B := by
  obtain ⟨v,⟨d,rfl⟩,p,t,⟨n,e⟩,m⟩ := h
  let z := Rat.divInt n d
  have k : (z:ℝ) = a := by
    rw [Rat.cast_mk,div_eq_iff p,← e,mul_comm]
  have l : ((z.den:ℤ):ℝ) ≤ |(d:ℝ)| := by
    have l : z.den ≤ d.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr (by exact_mod_cast p)) (by
      simpa using (Int.natAbs_dvd_natAbs.mpr (Rat.den_dvd n d)))
    have u := Int.ofNat_le.mpr l
    rw [Int.natCast_natAbs] at u
    exact_mod_cast u
  rw [Int.cast_natCast] at l
  have prod : (z.num:ℝ) = z.den * a := by
    have r : (z.den:ℝ) ≠ 0 := by exact_mod_cast z.den_ne_zero
    rw [Rat.cast_def,div_eq_iff r] at k
    exact k.trans (mul_comm _ _)
  have j : stored a = z := by rw [← k,stored_cast]
  rw [j]
  refine ⟨k,l.trans t,?_⟩
  rw [prod,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  rw [abs_mul] at m
  exact (mul_le_mul_of_nonneg_right l (abs_nonneg _)).trans m

def denominators (c : I → ℝ) := fun i => ((stored (c i)).den:ℝ)

theorem inputOK.denoms (s : inputOK B c) : Denoms B c (denominators c) := by
  intro i
  let q := stored (c i)
  obtain ⟨k,t,u⟩ := (s i).frac
  have p : (q.den:ℝ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  have m : denominators c i * c i = q.num := by
    rw [Rat.cast_def,div_eq_iff p] at k
    exact (mul_comm _ _).trans k.symm
  exact ⟨⟨(q.den:ℤ),by simp [denominators,q]⟩,p,
    by rwa [abs_of_nonneg (Nat.cast_nonneg _)],⟨q.num,m⟩,m.symm ▸ u⟩

theorem rat_size {q : ℚ} (a : q.den ≤ 2^B) (b : q.num.natAbs ≤ 2^B) : Size B (q:ℝ) := by
  have p : (q.den:ℝ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  have z : (q.den:ℝ) * (q:ℝ) = q.num := by rw [Rat.cast_def,mul_div_cancel₀ _ p]
  refine ⟨q.den,⟨(q.den:ℤ),by simp⟩,p,?_,⟨q.num,z⟩,?_⟩
  · rw [abs_of_nonneg (Nat.cast_nonneg _)];exact_mod_cast a
  rw [z]
  have u := Int.ofNat_le.mpr b
  rw [Int.natCast_natAbs] at u
  exact_mod_cast u


end PathTSP.LP
