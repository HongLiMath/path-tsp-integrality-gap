import PathTSP.Cramer
open Finset Matrix
open scoped Classical
noncomputable section
namespace PathTSP.LP
open Ell

variable {I : Type} [Fintype I] [DecidableEq I] {B H n : ℕ}
    {x y z d c : I → ℝ} {r : Row I} {R U T : Finset (Row I)}


def code (B : ℕ) (z : ℤ) (h : |(z:ℝ)| ≤ 2^B) : Fin (2^(B+2)) := by
  have p : (0:ℤ) < 2^B := by positivity
  have t : |z| ≤ (2:ℤ)^B := by exact_mod_cast h
  refine ⟨(z + 2^B).toNat,?_⟩
  obtain ⟨l,u⟩ := abs_le.mp t
  rw [Int.toNat_lt (by omega),Nat.cast_pow,Nat.cast_ofNat,pow_add]
  norm_num;omega

theorem code_inj {a b : ℤ} {h : |(a:ℝ)| ≤ 2^B} {k : |(b:ℝ)| ≤ 2^B}
    (e : code B a h = code B b k) : a = b := by
  have l : |a| ≤ (2:ℤ)^B := by exact_mod_cast h
  have r : |b| ≤ (2:ℤ)^B := by exact_mod_cast k
  have z : (a + 2^B).toNat = (b + 2^B).toNat := by
    have m := congrArg Fin.val e;simpa [code] using m
  have := (abs_le.mp l).1
  have := (abs_le.mp r).1
  omega

def rowBits (n B : ℕ) := (B+2)*(n+1)
def matrixBits (n B : ℕ) := rowBits n B + (B+B)
def vertexBits (n B : ℕ) := detBits n (matrixBits n B)

theorem Bounds.card (h : Bounds R B) : (R.card : ℝ) ≤ 2 ^ rowBits (Fintype.card I) B := by
  let f : ↥R → Option I → Fin (2^(B+2)) := fun r i =>
    match i with
    | none => code B r.val.b (h r.val r.property).1
    | some j => code B (r.val.a j) ((h r.val r.property).2 j)
  have inj : Function.Injective f := by
    intro r s e
    have k : r.val.b = s.val.b := code_inj (congrFun e none)
    have a : r.val.a = s.val.a := funext fun i => code_inj (congrFun e (some i))
    apply Subtype.ext
    exact (by cases r;cases s;rename_i r _ s _;cases r;cases s;simp_all)
  have u := Fintype.card_le_of_injective f inj
  rw [Fintype.card_fun,Fintype.card_option,Fintype.card_fin,Fintype.card_coe,← pow_mul] at u
  unfold rowBits
  exact_mod_cast u

theorem Bounds.gram (h : Bounds R B) (i j : I) :
    |PathTSP.LP.gram R i j| ≤ 2 ^ matrixBits (Fintype.card I) B := by
  rw [PathTSP.LP.gram,of_apply]
  apply (abs_sum_le_sum_abs ..).trans
  refine (sum_le_sum (g := fun _ => (2:ℝ)^B * 2^B) fun r m => ?_).trans ?_
  · rw [abs_mul];exact mul_le_mul ((h _ m).2 i) ((h _ m).2 j) (abs_nonneg _) (by positivity)
  rw [sum_const,nsmul_eq_mul,matrixBits,pow_add,pow_add]
  exact mul_le_mul_of_nonneg_right h.card (by positivity)

theorem sum_int {J : Type} (U : Finset J) {f : J → ℝ} (h : ∀ i ∈ U, Integral (f i)) :
    Integral (∑ i ∈ U, f i) := by
  induction U using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert i U m ih =>
    rw [sum_insert m]
    exact (h i (mem_insert_self ..)).add (ih (fun j k => h j (mem_insert_of_mem k)))

theorem Corner.grid (h : Corner R x) (bd : Bounds R B) :
    GridAt (vertexBits (Fintype.card I) B) x := by
  have sm : Bounds (tightAt R x) B := fun _ k => bd.all _ (mem_filter.mp k).1
  apply grid_solution _ _ (tight_mul R x) h.det sm.gram
  · intro i j
    apply sum_int
    intro r _
    exact int_mul ⟨r.a i,rfl⟩ ⟨r.a j,rfl⟩
  · intro i
    apply sum_int
    intro r _
    exact int_mul ⟨r.a i,rfl⟩ ⟨r.b,rfl⟩

theorem GridAt.gap (k : GridAt B x) (i : I) (p : 0 < x i) : radius B ≤ x i := by
  obtain ⟨w,_,l,u,f⟩ := k
  have z : 0 < w * x i := mul_pos (zero_lt_one.trans_le l) p
  have h := int_nonzero (f i) z.ne'
  rw [abs_of_pos z] at h
  rw [radius,div_le_iff₀ (by positivity),mul_comm]
  exact h.trans (mul_le_mul_of_nonneg_right u p.le)

end PathTSP.LP
