import PathTSP.General
open Finset Matrix
open scoped Classical
noncomputable section
namespace PathTSP.Exact
open LP Ell

variable {I : Type} [Fintype I] [DecidableEq I] {B D L k : ℕ}


def vector (q : I → ℚ) (i : I) : ℝ := q i
def matrix (P : Matrix I I ℚ) : Matrix I I ℝ := Matrix.of fun i j => P i j

def access (A : Finset ((Option I × I) × ℚ)) (j : Option I) (i : I) :=
  ∑ z ∈ A, if z.1 = (j,i) then z.2 else 0

theorem access_eq (f : Option I × I → ℚ) (j : Option I) (i : I) :
    access (Tables.store univ f) j i = f (j,i) := by
  rw [access,Tables.store,sum_image (Tables.distinct _ _)]
  simp

def right (P : Matrix I I ℚ) (d : I → ℚ) : Option I → I → ℚ
  | none => d
  | some j => fun i => P i j

def extend (P : Matrix I I ℚ) (i : I) (z d x : I → ℚ) (a : I) : ℚ :=
  let v := fun k => (if k = i then 1 else 0) - z k
  x a + (d i - ∑ k, P i k*x k) / (∑ k, P i k*v k) * v a

def array (P : Matrix I I ℚ) (d : I → ℚ) :
    List I → Finset ((Option I × I) × ℚ)
  | [] => Tables.store univ (fun _ => 0)
  | i::l =>
    let old := access (array P d l)
    Tables.store univ (fun z => extend P i (old (some i)) (right P d z.1) (old z.1) z.2)

theorem right_eq (P : Matrix I I ℚ) (d : I → ℚ) (j : Option I) :
    vector (right P d j) = LP.column (matrix P) (vector d) j := by
  cases j with
  | none => rfl
  | some y =>
    funext i
    rw [LP.column,LP.col,Ell.unit,mulVec_single_one,transpose_apply];rfl

theorem extend_eq (P : Matrix I I ℚ) (i : I) (z d x : I → ℚ) :
    vector (extend P i z d x) = LP.eliminate (matrix P) i (vector z) (vector d) (vector x) := by
  funext a
  simp [vector,extend,LP.eliminate,LP.direction,Ell.unit,Pi.single_apply,mulVec,dotProduct,matrix,
    apply_ite Rat.cast]

theorem array_eq (P : Matrix I I ℚ) (d : I → ℚ) (l : List I) (j : Option I) :
    vector (access (array P d l) j) = systems (matrix P) (vector d) l j := by
  induction l generalizing j with
  | nil => funext i;simp [array,vector,access_eq,systems]
  | cons i l ih =>
    simp only [array,show ∀ (f : Option I × I → ℚ) j, access (Tables.store univ f) j =
      fun k => f (j,k) from fun f j => funext (access_eq f j),systems]
    rw [extend_eq,right_eq,ih,ih]

theorem array_card (P : Matrix I I ℚ) (d : I → ℚ) (l : List I) :
    (array P d l).card = (Fintype.card I+1)*Fintype.card I := by
  cases l <;> simp [array,Tables.entries]

def fit (B : ℕ) (q : ℚ) := q.den ≤ 2^B ∧ q.num.natAbs ≤ 2^B

theorem fit_of_size {q : ℚ} (h : Size B (q:ℝ)) : fit B q := by
  obtain ⟨_,p,r⟩ := h.frac
  rw [stored_cast] at p r
  constructor
  · exact_mod_cast p
  have k : |q.num| ≤ (2:ℤ)^B := by exact_mod_cast r
  have u := k
  rw [← Int.natCast_natAbs] at u
  exact_mod_cast u

theorem array_fit (P : Matrix I I ℚ) (d : I → ℚ) (l : List I) (a : l.Nodup)
    (p : Proper (matrix P)) (h : ∀ i j, Size B (matrix P i j)) (t : inputOK B (vector d)) :
    ∀ z ∈ array P d l, fit (solutionBits (Fintype.card I) B) z.2 := by
  have y (j i) : fit (solutionBits (Fintype.card I) B) (access (array P d l) j i) := by
    have r := systems_small p h t a j i
    rw [← array_eq] at r
    exact fit_of_size r
  have x (f : Option I × I → ℚ) (h' : array P d l = Tables.store univ f) :
      ∀ z ∈ array P d l, fit (solutionBits (Fintype.card I) B) z.2 := by
    rw [h'] at y ⊢
    rintro z hz
    obtain ⟨⟨j,i⟩,_,rfl⟩ := mem_image.mp hz
    simpa [access_eq] using y j i
  cases l <;> exact x _ rfl

end PathTSP.Exact
