import PathTSP.Violation
open Finset Matrix
open scoped Classical
noncomputable section
namespace PathTSP.LP
open Ell

variable {I : Type} [Fintype I] [DecidableEq I] {B H n : ℕ}
    {x y z d c : I → ℝ} {r : Row I} {R U T : Finset (Row I)}


def clip (x : I → ℝ) := fun i => min (max (x i) 0) 1
theorem clip_box (x : I → ℝ) : Box (clip x) := fun i =>
  ⟨le_min (le_max_right ..) zero_le_one,min_le_right ..⟩

def border (I : Type) [Fintype I] [DecidableEq I] :=
  (univ.image (hi : I → Row I)) ∪ univ.image lo

def tolerance (n B : ℕ) := precision n B + 1 + (n + B)
def padding (n B : ℕ) := tolerance n B + B

theorem box_dev {t : ℝ} (p : 0 ≤ t) (s : ∀ r ∈ border I, r.score x ≤ t) (i : I) :
    |clip x i - x i| ≤ t := by
  have h := s _ (mem_union_left _ (mem_image_of_mem hi (mem_univ i)))
  have k := s _ (mem_union_right _ (mem_image_of_mem lo (mem_univ i)))
  rw [Row.score,hi_dot] at h
  rw [Row.score,lo_dot] at k
  simp only [hi,lo,Int.cast_one,Int.cast_zero] at h k
  unfold clip
  rcases le_total 0 (x i) with l|l
  · rw [max_eq_left l]
    rcases le_total (x i) 1 with u|u
    · simpa [min_eq_left u]
    rw [min_eq_right u,abs_le]
    constructor <;> linarith
  rw [max_eq_right l,min_eq_left zero_le_one,abs_le]
  constructor <;> linarith

theorem row_dev {t : ℝ} (k : r.small B) (p : 0 ≤ t) (s : ∀ i, |y i - x i| ≤ t) :
    r.score y - r.score x ≤ 2^(Fintype.card I + B) * t := by
  rw [Row.score,Row.score,sub_sub_sub_cancel_right,← dotProduct_sub]
  apply le_trans (le_abs_self _)
  rw [dotProduct]
  apply (abs_sum_le_sum_abs ..).trans
  refine (sum_le_sum (g := fun _ => (2:ℝ)^B * t) fun i _ => ?_).trans ?_
  · rw [abs_mul]
    exact mul_le_mul (k.2 i) (s i) (abs_nonneg _) (by positivity)
  rw [sum_const,nsmul_eq_mul,card_univ,pow_add,mul_assoc]
  exact mul_le_mul_of_nonneg_right (power_bound _) (by positivity)

theorem clipped_cut (k : r.small B)
    (s : ∀ j ∈ border I, j.score x ≤ radius (tolerance (Fintype.card I) B))
    (v : radius (precision (Fintype.card I) B) < r.score (clip x)) :
    radius (tolerance (Fintype.card I) B) ≤ r.score x := by
  let n := Fintype.card I
  have e : (2:ℝ)^(n+B) * radius (tolerance n B) = radius (precision n B)/2 := by
    rw [tolerance,radius,pow_add _ (precision n B+1) (n+B),← rad_succ,radius]
    field_simp <;> ring
  have t := row_dev k (rad_pos _).le (box_dev (rad_pos _).le s)
  have z := rad_mono (show precision n B + 1 ≤ tolerance n B from Nat.le_add_right ..)
  rw [rad_succ] at z
  unfold n at *
  linarith

theorem padded (k : r.small B) {t : ℕ} (u : r.score y ≤ 0) (a : Around y (t+B) z) :
    r.normal ⬝ᵥ z ≤ (r.b:ℝ) + radius t := by
  have b (i) : |radius (t+B) * r.normal i| ≤ radius t := by
    rw [abs_mul,abs_of_pos (rad_pos _)]
    apply (mul_le_mul_of_nonneg_left (k.2 i) (rad_pos _).le).trans_eq
    rw [radius,radius,pow_add];field_simp;ring
  unfold Row.score at u
  obtain ⟨i,e|e⟩ := a
  · rw [e,dotProduct_add,dotProduct_smul,smul_eq_mul,Ell.unit,dotProduct_single,mul_one]
    linarith [(abs_le.mp (b i)).2]
  rw [e,dotProduct_sub,dotProduct_smul,smul_eq_mul,Ell.unit,dotProduct_single,mul_one]
  linarith [(abs_le.mp (b i)).1]

theorem normal_bounds (k : r.small B) (ne : r.normal ≠ 0) : sqBounds r.normal B := by
  refine ⟨?_,square_box k.2⟩
  have ex : ∃ i, r.normal i ≠ 0 := by by_contra! n;exact ne (funext n)
  obtain ⟨i,m⟩ := ex
  have p := int_nonzero (show Integral (r.normal i) from ⟨_,rfl⟩) m
  apply le_trans _ (single_le_sum (f := fun j => r.normal j * r.normal j)
    (fun _ _ => mul_self_nonneg _) (mem_univ i))
  dsimp only
  rw [← sq,← sq_abs];nlinarith

def respond (t : ℕ) (r : Row I) : Response I :=
  if r.normal = 0 then .no else .plane r.normal (r.b + radius t)

theorem response_ok {t : ℕ} (k : r.small B) (m : r ∈ allRows R) (v : radius t ≤ r.score x) :
    Correct (Feas R) B (t+B) x (respond t r) := by
  rw [respond]
  split
  · rename_i n
    rintro ⟨y,h⟩
    have z := feasible.mp h _ m
    rw [Row.score,n,zero_dotProduct] at z v
    linarith [rad_pos t]
  · rename_i n
    exact ⟨normal_bounds k n,by unfold Row.score at v;linarith,
      fun y w _ a => padded k (feasible.mp w _ m) a⟩

end PathTSP.LP
