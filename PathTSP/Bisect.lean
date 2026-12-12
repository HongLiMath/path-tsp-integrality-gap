import PathTSP.Recover
open Finset Matrix
open scoped Classical
noncomputable section
namespace PathTSP.LP
open Ell

variable {I : Type} [Fintype I] [DecidableEq I] {B H n : ℕ}
    {x y z d c : I → ℝ} {r : Row I} {R U T : Finset (Row I)}


variable {l u v : ℝ} {a b k i j : ℕ}

theorem cross_bound (h : Located l u a b) (w : Located l u i j) {D : ℕ}
    (small : u-l < radius (D+D)) (b1 : (b:ℝ) ≤ 2^D) (b2 : (j:ℝ) ≤ 2^D) :
    a*j ≤ i*b := by
  have t := mul_le_mul b1 b2 (Nat.cast_nonneg _) (by positivity)
  have s : (u-l) * b * j < 1 := by
    have p := h.pos
    have q := w.pos
    rw [mul_assoc]
    have n : (0:ℝ) < (b:ℝ) * j := by positivity
    refine (mul_lt_mul_of_pos_right small n).trans_le ?_
    apply (mul_le_mul_of_nonneg_left t (rad_pos _).le).trans_eq
    rw [radius,pow_add];field_simp
  have e : (a:ℝ)*j < i*b + 1 := by
    linarith [mul_le_mul_of_nonneg_right h.right (Nat.cast_nonneg j),
      mul_le_mul_of_nonneg_right w.left (Nat.cast_nonneg b)]
  exact Nat.le_of_lt_succ (by exact_mod_cast e : a*j < i*b+1)

theorem recover_exact (h : Located l u a b) (p : 1 ≤ l) (depth : a*b < 2^n)
    (small : u-l < radius (B+B)) (q : (b:ℝ) ≤ 2^B) :
    let r := recover n l u
    r.1 * b = a * r.2 ∧ 0 < r.2 ∧ r.1 ≤ a ∧ r.2 ≤ b := by
  obtain ⟨m,i,j⟩ := recover_small h p depth
  have b' := (Nat.cast_le.mpr j).trans q
  exact ⟨le_antisymm (cross_bound m h small b' q) (cross_bound h m small q b'),m.pos,i,j⟩

def bisect (check : ℕ → Bool) : ℕ → ℕ → ℕ
  | 0, start => start
  | k+1, start =>
    let mid := start + 2^k
    if check mid then bisect check k start else bisect check k mid

theorem bisect_ok {check : ℕ → Bool} {N : ℕ} (ok : ∀ i ≤ N, check i = true ↔ v ≤ i)
    (range : k + 2^n ≤ N) (left : k ≤ v) (right : v ≤ k + (2:ℝ)^n) :
    let s := bisect check n k
    k ≤ s ∧ (s:ℝ) ≤ v ∧ v ≤ s+1 := by
  induction n generalizing k with
  | zero => simpa [bisect] using And.intro left right
  | succ n ih =>
    rw [pow_succ] at range right
    have e : k + 2^n ≤ N := by omega
    rw [bisect]
    split
    · rename_i h
      exact ih e left (by simpa using (ok _ e).mp h)
    · rename_i h
      have r : (↑(k+2^n : ℕ):ℝ) ≤ v := (lt_of_not_ge (mt (ok _ e).mpr h)).le
      obtain ⟨a,b⟩ := ih (by omega : k+2^n + 2^n ≤ N) r (by push_cast;linarith)
      exact ⟨le_trans (Nat.le_add_right _ _) a,b⟩

def precisionBits (B : ℕ) := B+B+1
def factor (B : ℕ) : ℕ := 2^precisionBits B
def stages (H B : ℕ) := H + precisionBits B
def bound (H B : ℕ) := factor B + (2:ℕ)^stages H B

def findRat (H B : ℕ) (check : ℕ → Bool) : ℕ × ℕ :=
  let m := bisect check (stages H B) (factor B)
  recover (stages H B) (m/(factor B:ℝ)) (((m:ℝ)+1)/factor B)

theorem factor_pos (B : ℕ) : 0 < (factor B:ℝ) := by unfold factor;positivity
theorem width (B : ℕ) : 1 / (factor B:ℝ) < radius (B+B) := by
  simp only [factor,precisionBits,Nat.cast_pow,Nat.cast_ofNat]
  change radius (B+B+1) < _
  rw [rad_succ]
  linarith [rad_pos (B+B)]

theorem findRat_ok {check : ℕ → Bool} (p : 1 ≤ v) (z : v ≤ 2^H) (m : 0 < b)
    (q : (b:ℝ) ≤ 2^B) (e : v*b = a)
    (ok : ∀ i ≤ bound H B, check i = true ↔ v * (factor B:ℝ) ≤ i) :
    let r := findRat H B check
    r.1 * b = a * r.2 ∧ 0 < r.2 ∧ r.1 ≤ a ∧ r.2 ≤ b := by
  have w := factor_pos B
  have b' : (0:ℝ) < b := by positivity
  have t : v * (factor B:ℝ) ≤ (factor B:ℝ) + 2 ^ stages H B := by
    rw [stages,pow_add]
    have k := mul_le_mul_of_nonneg_right z w.le
    simp only [factor,Nat.cast_pow,Nat.cast_ofNat] at k w ⊢
    linarith
  obtain ⟨i,u,j⟩ := bisect_ok (n := stages H B) (k := factor B) ok (le_refl _)
    (le_mul_of_one_le_left w.le p) t
  let k := bisect check (stages H B) (factor B)
  have h : Located (k/(factor B:ℝ)) (((k:ℝ)+1)/factor B) a b := by
    refine ⟨m,?_,?_⟩
    · rw [← e];exact mul_le_mul_of_nonneg_right ((div_le_iff₀ w).mpr u) b'.le
    rw [← e];exact mul_le_mul_of_nonneg_right ((le_div_iff₀ w).mpr j) b'.le
  have dep : a*b < 2^stages H B := by
    have u1 : (a:ℝ)*b ≤ 2^(H+(B+B)) := by
      rw [← e,mul_assoc,pow_add,pow_add]
      exact mul_le_mul z (mul_le_mul q q b'.le (by positivity)) (by positivity) (by positivity)
    have s : H+(B+B) < stages H B := by unfold stages precisionBits;omega
    exact_mod_cast u1.trans_lt (pow_lt_pow_right₀ (by norm_num : (1:ℝ)<2) s)
  apply recover_exact h ((le_div_iff₀ w).mpr (by rw [one_mul];exact_mod_cast i)) dep _ q
  rw [← sub_div,add_sub_cancel_left]
  exact width B

end PathTSP.LP
