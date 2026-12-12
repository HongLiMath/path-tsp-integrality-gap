import PathTSP.Engine
import PathTSP.Segment
import PathTSP.Assembly
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.FunProp
open Finset Matrix
open scoped Classical
noncomputable section
namespace PathTSP.LP
open Ell

structure Row (I : Type) where
  a : I → ℤ
  b : ℤ

variable {I : Type} [Fintype I] [DecidableEq I] {B H n : ℕ}
    {x y z d c : I → ℝ} {r : Row I} {R U T : Finset (Row I)}


def Row.normal (r : Row I) : I → ℝ := fun i => r.a i
def Row.score (r : Row I) (x : I → ℝ) := r.normal ⬝ᵥ x - r.b
def Row.small (r : Row I) (B : ℕ) :=
  |(r.b:ℝ)| ≤ 2^B ∧ ∀ i, |r.normal i| ≤ 2^B

def Bounds (R : Finset (Row I)) (B : ℕ) := ∀ r ∈ R, r.small B
def Box (x : I → ℝ) := ∀ i, 0 ≤ x i ∧ x i ≤ 1
def Feas (R : Finset (Row I)) (x : I → ℝ) := Box x ∧ ∀ r ∈ R, r.score x ≤ 0

def hi (i : I) : Row I := ⟨Pi.single i 1,1⟩
def lo (i : I) : Row I := ⟨Pi.single i (-1),0⟩
def allRows (R : Finset (Row I)) := R ∪ univ.image hi ∪ univ.image lo

theorem hi_dot (i : I) (x : I → ℝ) : (hi i).normal ⬝ᵥ x = x i := by
  have e : (hi i).normal = Pi.single i 1 := by
    funext j;by_cases m : j = i <;> simp [Row.normal,hi,Pi.single_apply,m]
  rw [e,single_dotProduct,one_mul]
theorem lo_dot (i : I) (x : I → ℝ) : (lo i).normal ⬝ᵥ x = -x i := by
  have e : (lo i).normal = Pi.single i (-1) := by
    funext j;by_cases m : j = i <;> simp [Row.normal,lo,Pi.single_apply,m]
  rw [e,single_dotProduct,neg_one_mul]

theorem hi_in (R : Finset (Row I)) (i : I) : hi i ∈ allRows R :=
  mem_union_left _ (mem_union_right _ (mem_image_of_mem _ (mem_univ _)))
theorem lo_in (R : Finset (Row I)) (i : I) : lo i ∈ allRows R :=
  mem_union_right _ (mem_image_of_mem _ (mem_univ _))

theorem Bounds.all (h : Bounds R B) : Bounds (allRows R) B := by
  intro r m
  have e : (1:ℝ) ≤ 2^B := one_le_pow₀ (by norm_num)
  simp only [allRows,mem_union,mem_image,mem_univ,true_and] at m
  rcases m with (s|⟨i,rfl⟩)|⟨i,rfl⟩
  · exact h r s
  · refine ⟨by simpa [hi] using e,fun j => ?_⟩
    by_cases m : j = i <;> simp [Row.normal,hi,Pi.single_apply,m] <;> linarith
  · refine ⟨by simp [lo],fun j => ?_⟩
    by_cases m : j = i <;> simp [Row.normal,lo,Pi.single_apply,m] <;> linarith

theorem feasible : Feas R x ↔ ∀ r ∈ allRows R, r.score x ≤ 0 := by
  constructor
  · rintro ⟨k,j⟩ r m
    simp only [allRows,mem_union,mem_image,mem_univ,true_and] at m
    rcases m with (s|⟨i,rfl⟩)|⟨i,rfl⟩
    · exact j _ s
    · rw [Row.score,hi_dot];simpa [hi] using sub_nonpos.mpr (k i).2
    · rw [Row.score,lo_dot];simpa [lo] using (k i).1
  · intro h
    refine ⟨fun i => ?_,fun r m => h r (mem_union_left _ (mem_union_left _ m))⟩
    have u := h _ (hi_in R i)
    have l := h _ (lo_in R i)
    rw [Row.score,hi_dot] at u
    rw [Row.score,lo_dot] at l
    simp only [hi,lo,Int.cast_zero,Int.cast_one] at u l
    constructor <;> linarith

theorem compact (R : Finset (Row I)) : IsCompact {x | Feas R x} := by
  have eq : {x | Feas R x} = {x | ∀ r ∈ allRows R, r.score x ≤ 0} := by ext;exact feasible
  have closed : IsClosed {x | Feas R x} := by
    rw [eq]
    simp only [Set.setOf_forall]
    refine isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_le ?_ continuous_const
    unfold Row.score dotProduct
    fun_prop
  exact (isCompact_Icc (a := (0:I → ℝ)) (b := (1:I → ℝ))).of_isClosed_subset closed
    fun _ h => ⟨fun i => (h.1 i).1,fun i => (h.1 i).2⟩

def Corner (R : Finset (Row I)) (x : I → ℝ) :=
  ∀ d, (∀ r ∈ allRows R, r.score x = 0 → r.normal ⬝ᵥ d = 0) → d = 0

structure Face (R : Finset (Row I)) (P : (I → ℝ) → Prop) : Prop where
  sub : ∀ x, P x → Feas R x
  compact : IsCompact {x | P x}
  ends : ∀ x, P x → ∀ d : I → ℝ, ∀ l r : ℝ, l < 0 → 0 < r →
    Feas R (x + l • d) → Feas R (x + r • d) → P (x + l • d) ∧ P (x + r • d)

theorem whole (R : Finset (Row I)) : Face R (Feas R) :=
  ⟨fun _ j => j,compact R,fun _ _ _ _ _ _ _ a b => ⟨a,b⟩⟩

end PathTSP.LP
