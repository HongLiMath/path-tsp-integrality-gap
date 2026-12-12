import PathTSP.Denominator
open Finset Matrix
open scoped Classical
noncomputable section
namespace PathTSP.LP
open Ell

variable {I : Type} [Fintype I] [DecidableEq I] {B H n : ℕ}
    {x y z d c : I → ℝ} {r : Row I} {R U T : Finset (Row I)}


def extend (r : Row I) : Row (Option I) :=
  ⟨fun i => match i with | none => -1 | some j => r.a j, r.b⟩

def relaxed (R : Finset (Row I)) := R.image extend

def pack (x : I → ℝ) (t : ℝ) : Option I → ℝ
  | none => t
  | some i => x i

def tail (z : Option I → ℝ) := fun i => z (some i)

theorem extend_val (r : Row I) (z : Option I → ℝ) :
    (extend r).score z = r.score (tail z) - z none := by
  have eq : (univ : Finset (Option I)) = insert none (univ.image some) := by
    ext i;cases i <;> simp
  simp only [Row.score,dotProduct]
  rw [eq,sum_insert (by simp),sum_image (fun _ _ _ _ h => Option.some.inj h)]
  simp [extend,tail,Row.normal]
  ring

theorem relaxed_eq {z : Option I → ℝ} :
    Feas (relaxed R) z ↔ Box z ∧ ∀ r ∈ R, r.score (tail z) ≤ z none := by
  simp [Feas,relaxed,extend_val,sub_nonpos]

theorem Bounds.relax (h : Bounds R B) : Bounds (relaxed R) B := by
  intro i m
  obtain ⟨r,k,rfl⟩ := mem_image.mp m
  refine ⟨(h r k).1,?_⟩
  rintro (_|j)
  · simpa [Row.normal,extend] using (one_le_pow₀ (n:=B) (show (1:ℝ) ≤ 2 by norm_num))
  exact (h r k).2 _

def precision (n B : ℕ) := vertexBits (n+1) B + 1
theorem rad_pos (B : ℕ) : 0 < radius B := by rw [radius];positivity
theorem rad_le (B : ℕ) : radius B ≤ 1 := div_le_self (by norm_num) (one_le_pow₀ (by norm_num))
theorem rad_succ (B : ℕ) : radius (B+1) = radius B / 2 := by
  rw [radius,radius,pow_succ,div_div]
theorem rad_mono {n k : ℕ} (h : n ≤ k) : radius k ≤ radius n :=
  one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) h)

theorem exact_feasible (h : Bounds R B) (box : Box x)
    (close : ∀ r ∈ R, r.score x ≤ radius (precision (Fintype.card I) B)) : ∃ y, Feas R y := by
  let t := radius (precision (Fintype.card I) B)
  have v : Feas (relaxed R) (pack x t) := by
    refine relaxed_eq.mpr ⟨?_,close⟩
    rintro (_|i)
    · exact ⟨(rad_pos _).le,rad_le _⟩
    exact box i
  obtain ⟨y,k,m⟩ := (whole (relaxed R)).optimal ⟨_,v⟩ (Ell.unit none)
  have u : y none ≤ t := by simpa [Ell.unit,single_dotProduct,pack] using k.le _ v
  obtain ⟨p,q⟩ := relaxed_eq.mp k.valid
  have a : y none ≤ 0 := by
    by_contra! j
    have z := (m.grid h.relax).gap none j
    rw [Fintype.card_option] at z
    unfold t precision at u
    rw [rad_succ] at u
    linarith [rad_pos (vertexBits (Fintype.card I+1) B)]
  exact ⟨tail y,fun i => p (some i),fun r s => (q _ s).trans a⟩

end PathTSP.LP
