import PathTSP.DetSize
open Finset Matrix
open scoped Classical
noncomputable section
namespace PathTSP.Ell
variable {I : Type} [Fintype I] [DecidableEq I]
    {P M : Matrix I I ℝ} {r c q x y z : I → ℝ} {a b d L : ℝ}

def startBits (n : ℕ) := (n+2)*n
def budget (n B : ℕ) := (128*n)*(detBits n (2*B) + startBits n + 1)
def growth (n : ℕ) := 1 + rate n/2

theorem growth_big {n : ℕ} (p : 0 < n) : (2:ℝ) ≤ growth n ^ (128*n) := by
  have u := (params p).1
  have w := one_add_mul_le_pow (show -2 ≤ rate n/2 by linarith) (128*n)
  apply le_trans _ w
  push_cast
  have k : (128:ℝ)*n*(rate n/2) = 1 := by rw [rate];field_simp;ring
  linarith

theorem enough {n : ℕ} (p : 0 < n) (B : ℕ) :
    2 ^ detBits n (2*B) < growth n ^ budget n B / 2 ^ startBits n := by
  rw [lt_div_iff₀ (by positivity),← pow_add,budget,pow_mul]
  exact lt_of_lt_of_le (pow_lt_pow_right₀ (by norm_num : (1:ℝ) < 2) (Nat.lt_succ_self _))
    (pow_le_pow_left₀ (by norm_num) (growth_big p) _)

namespace Shape

def start (I : Type) [Fintype I] [DecidableEq I] : Shape I :=
  ⟨radius (Fintype.card I + 2) • (1 : Matrix I I ℝ), 0⟩

theorem seed (x : I → ℝ) :
    form (start I).P x = x ⬝ᵥ x / 2^(Fintype.card I + 2) := by
  simp only [form,start,act_scale,one_mulVec,dotProduct_smul,smul_eq_mul,radius]
  ring

theorem start_det (I : Type) [Fintype I] [DecidableEq I] :
    (start I).P.det = 1 / 2^startBits (Fintype.card I) := by
  simp [start,radius,det_smul,startBits,pow_mul,div_pow]

theorem start_ok (I : Type) [Fintype I] [DecidableEq I] : Proper (start I).P := by
  constructor
  · intro x y
    simp only [start,act_scale,one_mulVec,dotProduct_smul,dotProduct_comm x y]
  · intro x;rw [seed];exact div_nonneg (dotpos _) (by positivity)
  rw [start_det];positivity

theorem start_inside (k : ∀ i, |x i| ≤ 2) : (start I).inside x := by
  have bound : x ⬝ᵥ x ≤ ∑ _ : I, (4:ℝ) := by
    apply sum_le_sum
    intro i _
    obtain ⟨l,r⟩ := abs_le.mp (k i)
    nlinarith
  simp only [sum_const,card_univ,nsmul_eq_mul] at bound
  have z : solve (start I).P (start I).r = 0 := by simp [solve,start]
  rw [inside,energy,z,sub_zero,seed,div_le_iff₀ (by positivity),pow_add]
  linarith [power_bound (Fintype.card I)]

theorem start_all {B : ℕ} (k : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (p : Around x B z) :
    (start I).inside z := by
  have lo : 0 < radius B := by unfold radius;positivity
  have hi : radius B ≤ 1 := by rw [radius,div_le_iff₀ (by positivity),one_mul];exact one_le_pow₀ (by norm_num)
  apply start_inside
  intro i
  obtain ⟨l,r⟩ := k i
  obtain ⟨j,rfl|rfl⟩ := p <;> by_cases m : i = j <;>
    simp [unit,Pi.single_apply,m,abs_le] <;> constructor <;> linarith [(k j).1,(k j).2]

structure Progress (m : Shape I) (k : ℕ) : Prop where
  proper : Proper m.P
  increasing : growth (Fintype.card I)^k / 2^startBits (Fintype.card I) ≤ m.P.det
  lower : ∀ z, z ⬝ᵥ z / 2^(Fintype.card I+2+k) ≤ form m.P z
  upper : ∀ z, form m.P z ≤ 2^k * z ⬝ᵥ z

theorem init (I : Type) [Fintype I] [DecidableEq I] : Progress (start I) 0 := by
  refine ⟨start_ok I,by rw [start_det,pow_zero],fun z => (seed z).ge,?_⟩
  intro z
  rw [seed,pow_zero,one_mul]
  exact div_le_self (dotpos _) (one_le_pow₀ (by norm_num))

variable {k B : ℕ} {m : Shape I}

theorem Progress.advance (p : Progress m k) (s : Step m q d L) :
    Progress (m.update q d L) (k+1) := by
  refine ⟨s.ok,?_,?_,?_⟩
  · have pos : 0 < growth (Fintype.card I) :=
      add_pos zero_lt_one (half_pos (params s.dim).1)
    rw [pow_succ',mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left p.increasing pos.le).trans s.grows
  · intro z
    rw [← Nat.add_assoc,pow_succ,← div_div]
    exact (div_le_div_of_nonneg_right (p.lower z) (by norm_num)).trans (s.stretch z).1
  · intro z
    rw [pow_succ',mul_assoc]
    exact (s.stretch z).2.trans (mul_le_mul_of_nonneg_left (p.upper z) (by norm_num))

theorem Progress.limit (p : Progress m (budget (Fintype.card I) B)) (dim : 0 < Fintype.card I)
    (fits : ∀ z, Around x B z → m.inside z) : False :=
  not_lt_of_ge (p.increasing.trans (bound p.proper fits)) (enough dim B)
end Shape

end PathTSP.Ell
