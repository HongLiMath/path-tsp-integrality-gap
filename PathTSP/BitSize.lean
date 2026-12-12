import PathTSP.Partial
open Finset Matrix
open scoped Classical
noncomputable section
namespace PathTSP.LP
open Ell

variable {I : Type} [Fintype I] [DecidableEq I] {B H n : ℕ}
    {x y z d c : I → ℝ} {r : Row I} {R U T : Finset (Row I)}


variable {a b t : ℝ} {j k : ℕ}

/-- Both numerator and nonzero denominator fit in signed magnitude with
at most B+1 magnitude bits. A reduced fraction is not required. -/
def Size (B : ℕ) (x : ℝ) :=
  ∃ v : ℝ, Integral v ∧ v ≠ 0 ∧ |v| ≤ 2^B ∧ Integral (v*x) ∧ |v*x| ≤ 2^B

theorem int_one : Integral 1 := ⟨1,by simp⟩
theorem int_zero : Integral 0 := ⟨0,by simp⟩

theorem prodBound (ha : |a| ≤ 2^j) (hb : |b| ≤ 2^k) : |a*b| ≤ 2^(j+k) := by
  rw [abs_mul,pow_add];exact mul_le_mul ha hb (abs_nonneg _) (by positivity)

theorem sumBound (ha : |a| ≤ 2^j) (hb : |b| ≤ 2^j) : |a+b| ≤ 2^(j+1) := by
  rw [pow_succ];linarith [abs_add_le a b]

theorem Size.ofInt (h : Integral a) (le : |a| ≤ 2^B) : Size B a :=
  ⟨1,int_one,one_ne_zero,by simpa using (one_le_pow₀ (n:=B) (by norm_num : (1:ℝ) ≤ 2)),
    by simpa using h,by simpa using le⟩
theorem Size.natCast {i : ℕ} (e : (i:ℝ) ≤ 2^B) : Size B (i:ℝ) :=
  Size.ofInt ⟨(i:ℤ),by simp⟩ (by rwa [abs_of_nonneg (Nat.cast_nonneg _)])
theorem Size.zero (B : ℕ) : Size B 0 := Size.ofInt int_zero (by rw [abs_zero];positivity)
theorem Size.one (B : ℕ) : Size B 1 := Size.ofInt int_one (by rw [abs_one];exact one_le_pow₀ (by norm_num))
theorem Size.pow (k : ℕ) : Size k (2^k) := by
  apply Size.ofInt ⟨(2:ℤ)^k,by simp⟩
  rw [abs_of_pos (by positivity : 0 < (2:ℝ)^k)]
theorem Size.mono (h : Size B a) (m : B ≤ H) : Size H a := by
  obtain ⟨v,k,n,s,e,t⟩ := h
  have u := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) m
  exact ⟨v,k,n,s.trans u,e,t.trans u⟩

theorem Size.abs (h : Size B a) : |a| ≤ 2^B := by
  obtain ⟨v,k,n,_,_,t⟩ := h
  rw [abs_mul] at t
  exact (le_mul_of_one_le_left (abs_nonneg _) (int_nonzero k n)).trans t

theorem Size.neg (h : Size B a) : Size B (-a) := by
  obtain ⟨v,k,n,s,e,t⟩ := h
  exact ⟨v,k,n,s,by simpa using int_zero.sub e,by simpa using t⟩

theorem Size.inv (h : Size B a) : Size B a⁻¹ := by
  by_cases m : a = 0
  · rw [m,_root_.inv_zero];exact Size.zero _
  obtain ⟨v,k,n,s,e,t⟩ := h
  refine ⟨v*a,e,mul_ne_zero n m,t,?_⟩
  rw [mul_inv_cancel_right₀ m]
  exact ⟨k,s⟩

theorem Size.mul (h : Size j a) (g : Size k b) : Size (j+k) (a*b) := by
  obtain ⟨v,r,n,s,e,t⟩ := h
  obtain ⟨w,l,m,u,f,z⟩ := g
  refine ⟨v*w,int_mul r l,mul_ne_zero n m,prodBound s u,?_⟩
  rw [show v*w*(a*b) = (v*a)*(w*b) from by ring]
  exact ⟨int_mul e f,prodBound t z⟩

theorem Size.div (h : Size j a) (g : Size k b) : Size (j+k) (a/b) := by
  rw [div_eq_mul_inv];exact h.mul g.inv

theorem Size.add (h : Size j a) (g : Size k b) : Size (j+k+1) (a+b) := by
  obtain ⟨v,r,n,s,e,t⟩ := h
  obtain ⟨w,l,m,u,f,z⟩ := g
  refine ⟨v*w,int_mul r l,mul_ne_zero n m,
    (prodBound s u).trans (pow_le_pow_right₀ (by norm_num) (Nat.le_succ _)),?_⟩
  rw [show v*w*(a+b) = (v*a)*w+v*(w*b) from by ring]
  exact ⟨(int_mul e l).add (int_mul r f),sumBound (prodBound t u) (prodBound s z)⟩

theorem Size.sub (h : Size j a) (g : Size k b) : Size (j+k+1) (a-b) := by
  rw [sub_eq_add_neg];exact h.add g.neg

theorem Size.sq (h : Size j a) : Size (j+j) (a^2) := by rw [_root_.sq];exact h.mul h

theorem sum_size {J : Type} {S : Finset J} {f : J → ℝ} (k : ∀ i ∈ S, Size B (f i)) :
    Size (S.card * (B+1)) (∑ i ∈ S, f i) := by
  induction S using Finset.induction_on with
  | empty => rw [sum_empty];exact Size.zero _
  | @insert i S h ih =>
    rw [sum_insert h,card_insert_of_not_mem h,add_mul,one_mul]
    exact ((k i (mem_insert_self ..)).add (ih fun j m => k j (mem_insert_of_mem m))).mono (by omega)

theorem size_dot (a : ∀ i, Size B (x i)) (b : ∀ i, Size H (y i)) :
    Size (Fintype.card I * (B+H+1)) (x ⬝ᵥ y) := by
  rw [← card_univ]
  exact sum_size (f := fun i => x i*y i) fun i _ => (a i).mul (b i)

end PathTSP.LP
