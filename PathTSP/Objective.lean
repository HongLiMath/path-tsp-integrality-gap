import PathTSP.AppendRows
open Finset Matrix
open scoped Classical
noncomputable section
namespace PathTSP.LP
open Ell

variable {I : Type} [Fintype I] [DecidableEq I] {B H n : ℕ}
    {x y z d c : I → ℝ} {r : Row I} {R U T : Finset (Row I)}


variable {w : I → ℤ} {a b : ℕ}

def coeff (w : I → ℤ) := fun i => (w i : ℝ)
def Fits (w : I → ℤ) (H : ℕ) := ∀ i, |coeff w i| ≤ 2 ^ H
def offset (n H : ℕ) : ℕ := 2^(n+H) + 1
def digits (n H : ℕ) := n+H+2
def value (H : ℕ) (w : I → ℤ) (x : I → ℝ) :=
  coeff w ⬝ᵥ x + offset (Fintype.card I) H

theorem offset_bound (n H : ℕ) : (offset n H:ℝ) ≤ 2^digits n H := by
  simp only [offset,Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat,digits]
  rw [pow_add _ _ 2]
  linarith [one_le_pow₀ (n:=n+H) (by norm_num : (1:ℝ) ≤ 2)]

theorem value_bound (f : Fits w H) (box : Box x) :
    1 ≤ value H w x ∧ value H w x ≤ 2 ^ digits (Fintype.card I) H := by
  have u : |coeff w ⬝ᵥ x| ≤ (2:ℝ) ^ (Fintype.card I + H) := by
    rw [dotProduct]
    apply (abs_sum_le_sum_abs ..).trans
    refine (sum_le_sum (g := fun _ => (2:ℝ)^H) fun i _ => ?_).trans ?_
    · rw [abs_mul,abs_of_nonneg (box i).1]
      exact (mul_le_of_le_one_right (abs_nonneg _) (box i).2).trans (f i)
    rw [sum_const,nsmul_eq_mul,card_univ,pow_add]
    exact mul_le_mul_of_nonneg_right (power_bound _) (by positivity)
  obtain ⟨l,r⟩ := abs_le.mp u
  simp only [value,offset,Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat,digits]
  rw [pow_add _ _ 2]
  constructor <;> linarith [one_le_pow₀ (n:=Fintype.card I+H) (by norm_num : (1:ℝ) ≤ 2)]

theorem value_grid (q : GridAt B x) (f : Fits w H) (box : Box x) :
    ∃ a b : ℕ, 0 < b ∧ (b:ℝ) ≤ 2^B ∧ value H w x * b = a := by
  obtain ⟨v,⟨d,rfl⟩,l,u,m⟩ := q
  have k : Integral (value H w x * (d:ℝ)) := by
    rw [value,add_mul,dotProduct,sum_mul]
    apply Integral.add
    · apply int_sum
      intro i
      rw [mul_assoc,mul_comm (x i)]
      exact int_mul ⟨w i,rfl⟩ (m i)
    exact int_mul ⟨↑(offset (Fintype.card I) H),by simp⟩ ⟨d,rfl⟩
  obtain ⟨a,h⟩ := k
  have p : 0 ≤ (a:ℝ) := h ▸ mul_nonneg (zero_le_one.trans (value_bound f box).1) (zero_le_one.trans l)
  have dn : (1:ℤ) ≤ d := by exact_mod_cast l
  have an : 0 ≤ a := by exact_mod_cast p
  have e : (d.toNat:ℝ) = d := by exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ d)
  have j : (a.toNat:ℝ) = a := by exact_mod_cast Int.toNat_of_nonneg an
  exact ⟨a.toNat,d.toNat,by omega,by rw [e];exact u,by rw [e,j,h]⟩

def over (H : ℕ) (w : I → ℤ) (a b : ℕ) : Row I :=
  ⟨fun i => b*w i,a - (b:ℤ)*offset (Fintype.card I) H⟩

theorem over_score (H : ℕ) (w : I → ℤ) (a b : ℕ) (x : I → ℝ) :
    (over H w a b).score x ≤ 0 ↔ value H w x * b ≤ a := by
  have eq : (over H w a b).normal = (b:ℝ) • coeff w := by
    funext i; simp [Row.normal,over,coeff]
  rw [Row.score,eq,smul_dotProduct,smul_eq_mul,value]
  simp only [over,Int.cast_sub,Int.cast_mul,Int.cast_natCast]
  constructor <;> intro h <;> linarith

def extra (n B H : ℕ) := stages (digits n H) B + 2

theorem over_fits (f : Fits w H)
    (l : (a:ℝ) ≤ 2^(stages (digits (Fintype.card I) H) B + 1))
    (u : (b:ℝ) ≤ 2^precisionBits B) :
    (over H w a b).small (extra (Fintype.card I) B H) := by
  let n := Fintype.card I
  have k := mul_le_mul (offset_bound n H) u (Nat.cast_nonneg _) (by positivity)
  rw [← pow_add] at k
  have m : (b:ℝ) * offset n H ≤ 2^stages (digits n H) B := by rw [mul_comm];exact k
  constructor
  · simp only [over,Int.cast_sub,Int.cast_mul,Int.cast_natCast,extra]
    rw [pow_add _ _ 2,abs_le]
    rw [pow_succ] at l
    unfold n at *
    constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) a,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) b) (Nat.cast_nonneg (α:=ℝ) (offset (Fintype.card I) H))]
  · intro i
    simp only [over,Row.normal,Int.cast_mul,Int.cast_natCast,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) b)]
    apply (mul_le_mul u (f i) (abs_nonneg _) (by positivity)).trans
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by unfold extra stages digits;omega)

end PathTSP.LP
