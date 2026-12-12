import PathTSP.QMatrix
open Finset Matrix
open scoped Classical
noncomputable section
namespace PathTSP.Exact
open LP Ell

variable {I : Type} [Fintype I] [DecidableEq I] {B D L k : ℕ}


structure State (I : Type) where
  p : Matrix I I ℚ
  r : I → ℚ

def castState (m : State I) : Shape I := ⟨matrix m.p,vector m.r⟩
def init (I : Type) [Fintype I] [DecidableEq I] : State I :=
  ⟨Matrix.of fun i j => if i = j then 1 / 2^(Fintype.card I+2) else 0,0⟩

theorem init_eq (I : Type) [Fintype I] [DecidableEq I] :
    castState (init I) = Shape.start I := by
  simp only [init,castState,Shape.start,Shape.mk.injEq]
  constructor
  · ext i j
    by_cases k : i = j <;> simp [matrix,k,radius,one_apply]
  funext i;simp [vector]

def diagonal (n : ℕ) (q : ℚ) :=
  let S := (range (2*n+1)).filter fun i => (2^i / 2^n : ℚ)^2 ≤ q
  let i := if h : S.Nonempty then S.max' h else 0
  (2:ℚ)^i / 2^n

theorem diagonal_eq (n : ℕ) (q : ℚ) : (diagonal n q:ℝ) = scale n q := by
  have e : ((range (2*n+1)).filter fun i => (2^i / 2^n : ℚ)^2 ≤ q) = scales n q := by
    ext i
    simp only [scales,mem_filter]
    exact and_congr_right fun _ => by
      rw [← Rat.cast_le (K:=ℝ)]
      push_cast
      rfl
  dsimp only [diagonal]
  rw [e]
  unfold scale index
  push_cast
  rfl

def linear (m : State I) (q : I → ℚ) := access (array m.p q univ.toList) none

theorem linear_eq (m : State I) (q : I → ℚ) :
    vector (linear m q) = gauss (castState m) (vector q) := array_eq .. 

def update (B k : ℕ) (m : State I) (q : I → ℚ) (d : ℚ) : State I :=
  let n := Fintype.card I
  let b : ℚ := 1/(64*n)
  let a := 1-8*b^2
  let y := linear m q
  let l := diagonal (height n B k) (∑ i, q i*y i)
  ⟨Matrix.of fun i j => a * m.p i j + b/l^2 * (q i * q j),
    fun i => a * m.r i + (b*d/l^2 - b/l) * q i⟩

theorem update_eq (B k : ℕ) (m : State I) (q : I → ℚ) (d : ℚ) :
    castState (update B k m q d) = nextShape B k (castState m) (vector q) d := by
  have eq : ((∑ i, q i*linear m q i:ℚ):ℝ) = vector q ⬝ᵥ gauss (castState m) (vector q) := by
    rw [← linear_eq]
    simp [dotProduct,vector]
  simp only [update,castState,Shape.mk.injEq,nextShape,Shape.update] at *
  constructor
  · ext i j
    simp only [matrix,of_apply,Rat.cast_add,Rat.cast_mul,Rat.cast_sub,Rat.cast_pow,Rat.cast_div,
      Rat.cast_one,Rat.cast_natCast,diagonal_eq,eq,Ell.bump,Matrix.add_apply,smul_apply,smul_eq_mul,
      outer_apply,retain,rate,vector]
    norm_num
  funext i
  simp only [Rat.cast_add,Rat.cast_mul,Rat.cast_sub,Rat.cast_pow,Rat.cast_div,Rat.cast_one,
    Rat.cast_natCast,diagonal_eq,eq,adjust,Pi.add_apply,Pi.smul_apply,smul_eq_mul,retain,rate,vector]
  norm_num

def clamp (x : I → ℚ) := fun i => min (max (x i) 0) 1

theorem clamp_eq (x : I → ℚ) : vector (clamp x) = clip (vector x) := by
  funext i
  simp [vector,clamp,clip]

def violated (A : Finset (LP.Row I)) (x : I → ℚ) (n : ℕ) :=
  A.filter fun r => 1/2^n < (∑ i, r.a i * x i) - r.b

theorem violated_eq (A : Finset (LP.Row I)) (x : I → ℚ) (n : ℕ) :
    violated A x n = fails A (vector x) n := by
  ext r
  simp only [violated,fails,mem_filter,LP.Row.score,LP.Row.normal,vector,radius,dotProduct]
  exact and_congr_right fun _ => by
      rw [← Rat.cast_lt (K:=ℝ)]
      push_cast
      rfl

end PathTSP.Exact
