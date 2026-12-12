import PathTSP.Progress
open Finset Matrix
open scoped Classical
noncomputable section
namespace PathTSP.Ell
variable {I : Type} [Fintype I] [DecidableEq I]
    {P M : Matrix I I ℝ} {r c q x y z : I → ℝ} {a b d L : ℝ}

variable {n B k : ℕ} {m : Shape I}

def height (n B k : ℕ) := n + 2 + k + (n + B*2)

def sqBounds (q : I → ℝ) (B : ℕ) := 1 ≤ q ⬝ᵥ q ∧ q ⬝ᵥ q ≤ 2^(Fintype.card I + B*2)

theorem square_box (h : ∀ i, |q i| ≤ (2:ℝ)^B) :
    q ⬝ᵥ q ≤ 2^(Fintype.card I + B*2) := by
  calc
    _ ≤ ∑ _ : I, ((2:ℝ)^B)^2 := by
      apply sum_le_sum
      intro i _
      rw [← sq,← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (h i) _
    _ ≤ _ := by
      rw [sum_const,card_univ,nsmul_eq_mul,pow_add,pow_mul]
      exact mul_le_mul_of_nonneg_right (power_bound _) (by positivity)

theorem sqBounds.ne (s : sqBounds q B) : q ≠ 0 := by
  intro e
  have := s.1;norm_num [e] at this

theorem Shape.Progress.lower_beta (h : Progress m k) (s : sqBounds q B) :
    radius k ≤ beta m.P q := by
  have n := h.proper.beta_pos s.ne
  have v := (h.proper.cauchy s.ne q).trans (mul_le_mul_of_nonneg_left (h.upper q) n.le)
  rw [sq,← mul_assoc] at v
  have r := le_of_mul_le_mul_right v (zero_lt_one.trans_le s.1)
  exact (div_le_iff₀ (by positivity : 0 < (2:ℝ)^k)).mpr (s.1.trans r)

theorem ordinary_cauchy (q z : I → ℝ) (n : q ≠ 0) : (q ⬝ᵥ z)^2 ≤ q ⬝ᵥ q * z ⬝ᵥ z := by
  have pr : Proper (1 : Matrix I I ℝ) :=
    ⟨fun x y => by rw [one_mulVec,one_mulVec,dotProduct_comm],fun x =>
      by rw [form,one_mulVec];exact dotpos _,by simp⟩
  simpa [beta,solve,form] using pr.cauchy n z

theorem Shape.Progress.upper_beta (h : Progress m k) (s : sqBounds q B) :
    beta m.P q ≤ 2^height (Fintype.card I) B k := by
  let z := solve m.P q
  have e : form m.P z = beta m.P q := by
    rw [form,show m.P *ᵥ z = q from h.proper.sol q,dotProduct_comm];rfl
  have u := h.lower z
  rw [e,div_le_iff₀ (by positivity)] at u
  have j : (beta m.P q)^2 ≤ 2^(Fintype.card I + B*2) *
      (beta m.P q * 2^(Fintype.card I+2+k)) :=
    (ordinary_cauchy q z s.ne).trans (mul_le_mul s.2 u (dotpos _) (by positivity))
  rw [height,pow_add]
  apply le_of_mul_le_mul_right _ (h.proper.beta_pos s.ne)
  linarith only [j]

def scales (N : ℕ) (v : ℝ) :=
  (range (2*N+1)).filter fun j => (2^j / 2^N : ℝ)^2 ≤ v
def index (N : ℕ) (v : ℝ) :=
  if h : (scales N v).Nonempty then (scales N v).max' h else 0
def scale (N : ℕ) (v : ℝ) := (2:ℝ)^index N v / 2^N

theorem index_le (n : ℕ) (v : ℝ) : index n v ≤ 2*n := by
  unfold index
  split
  · rename_i h
    exact Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp (max'_mem _ h)).1)
  exact Nat.zero_le _

theorem scale_ok {v : ℝ} (l : radius n ≤ v) (u : v ≤ 2^n) :
    0 < scale n v ∧ (scale n v)^2 ≤ v ∧ v ≤ 4 * (scale n v)^2 := by
  have p : (1:ℝ) ≤ 2^n := one_le_pow₀ (by norm_num)
  have k : 0 < radius n := by rw [radius];positivity
  have lo : radius n ≤ 1 := div_le_self (by norm_num) p
  have nz : (scales n v).Nonempty := by
    refine ⟨0,mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩⟩
    rw [pow_zero]
    exact (show (radius n)^2 ≤ radius n by nlinarith).trans l
  let i := index n v
  have m : i ∈ scales n v := by unfold i index;rw [dif_pos nz];exact max'_mem ..
  refine ⟨by unfold scale;positivity,(mem_filter.mp m).2,?_⟩
  by_cases h : i = 2*n
  · have e : scale n v = 2^n := by
      change (2:ℝ)^i / 2^n = _
      rw [h,two_mul,pow_add];field_simp
    rw [e];nlinarith
  have b : i ≤ 2*n := index_le ..
  by_contra! no
  have bigger : i+1 ∈ scales n v := by
    refine mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩
    rw [pow_succ]
    exact (le_of_eq (by unfold scale i;ring : ((2:ℝ)^i * 2 / 2^n)^2 = 4 * (scale n v)^2)).trans no.le
  have bad : i+1 ≤ i := by
    apply le_trans (le_max' _ _ bigger)
    have e : i = (scales n v).max' nz := by unfold i index;rw [dif_pos nz]
    exact le_of_eq e.symm
  omega

def axis (m : Shape I) (q : I → ℝ) (B k : ℕ) :=
  scale (height (Fintype.card I) B k) (beta m.P q)

theorem Shape.Progress.step (h : Progress m k) (s : sqBounds q B)
    (side : d ≤ q ⬝ᵥ m.center) : Step m q d (axis m q B k) := by
  have z : k ≤ height (Fintype.card I) B k := by unfold height;omega
  have a : radius (height (Fintype.card I) B k) ≤ radius k :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) z)
  obtain ⟨p,l,u⟩ := scale_ok (a.trans (h.lower_beta s)) (h.upper_beta s)
  exact ⟨h.proper,s.ne,p,l,u,side⟩

end PathTSP.Ell
