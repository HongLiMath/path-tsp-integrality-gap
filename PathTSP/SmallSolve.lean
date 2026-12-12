import PathTSP.BitSize
open Finset Matrix
open scoped Classical
noncomputable section
namespace PathTSP.LP
open Ell

variable {I : Type} [Fintype I] [DecidableEq I] {B H n : ℕ}
    {x y z d c : I → ℝ} {r : Row I} {R U T : Finset (Row I)}


variable {S : Finset I} {P : Matrix I I ℝ} {i : I} {w : I → ℝ}

theorem common {J : Type} (S : Finset J) (f : J → ℝ) (h : ∀ i ∈ S, Size B (f i)) :
    ∃ v : ℝ, Integral v ∧ v ≠ 0 ∧ |v| ≤ 2^(S.card*B) ∧ ∀ i ∈ S, Integral (v*f i) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1,int_one,one_ne_zero,by simp,by simp⟩
  | @insert i S m ih =>
    obtain ⟨v,z,n,l,k⟩ := ih fun i s => h i (mem_insert_of_mem s)
    obtain ⟨w,t,q,r,e,_⟩ := h i (mem_insert_self ..)
    rw [card_insert_of_not_mem m,add_mul,one_mul]
    refine ⟨v*w,int_mul z t,mul_ne_zero n q,prodBound l r,?_⟩
    intro j s
    rcases mem_insert.mp s with rfl|s
    · rw [mul_assoc];exact int_mul z e
    rw [mul_right_comm];exact int_mul (k j s) t

def clearBits (n B : ℕ) := n * (n+1) * B + B
def solutionBits (n B : ℕ) := detBits n (clearBits n B)
theorem scaled {M : Matrix I I ℝ} (p : ∀ i j, Size B (M i j)) (r : ∀ i, Size B (y i)) :
    ∃ v : ℝ, v ≠ 0 ∧
      (∀ i j, Integral ((v • M) i j) ∧ |(v • M) i j| ≤ 2^clearBits (Fintype.card I) B) ∧
      (∀ i, Integral ((v • y) i) ∧ |(v • y) i| ≤ 2^clearBits (Fintype.card I) B) := by
  let f := fun z : I × Option I => match z.2 with
    | none => y z.1
    | some j => M z.1 j
  have t (i) : Size B (f i) := by
    rcases i with ⟨i,_|j⟩
    · exact r i
    · exact p i j
  obtain ⟨v,_,n,m,k⟩ := common univ f (fun i _ => t i)
  rw [card_univ,Fintype.card_prod,Fintype.card_option] at m
  exact ⟨v,n,fun i j => ⟨k (i,some j) (mem_univ _),prodBound m (p i j).abs⟩,
    fun i => ⟨k (i,none) (mem_univ _),prodBound m (r i).abs⟩⟩

theorem small_linear {M : Matrix I I ℝ} (p : ∀ i j, Size B (M i j)) (r : ∀ i, Size B (y i))
    (h : M.det ≠ 0) (e : M *ᵥ x = y) (i : I) :
    Size (solutionBits (Fintype.card I) B) (x i) := by
  obtain ⟨v,n,s,t⟩ := scaled p r
  have eq : (v • M) *ᵥ x = v • y := by rw [act_scale,e]
  refine ⟨(v • M).det,int_det (fun a b => (s a b).1),
    by rw [det_smul];exact mul_ne_zero (pow_ne_zero _ n) h,det_bound (fun a b => (s a b).2),?_⟩
  rw [solve_product eq]
  constructor
  · apply int_det
    intro a b
    rw [updateCol_apply];split
    · exact (t a).1
    exact (s a b).1
  · apply det_bound
    intro a b
    rw [updateCol_apply];split
    · exact (t a).2
    exact (s a b).2

def masked (P : Matrix I I ℝ) (S : Finset I) :=
  Matrix.of fun i j => if i ∈ S then P i j else (1 : Matrix I I ℝ) i j
def mask (d : I → ℝ) (S : Finset I) := fun i => if i ∈ S then d i else 0

theorem masked_eq : masked P S *ᵥ x = mask d S ↔ Partial P S d x := by
  have f (i) : (masked P S *ᵥ x) i = if i ∈ S then (P *ᵥ x) i else x i := by
    by_cases a : i ∈ S
    · simp [masked,mulVec,dotProduct,a]
    · have k : (masked P S *ᵥ x) i = ((1 : Matrix I I ℝ) *ᵥ x) i := by
        simp [masked,mulVec,dotProduct,a]
      rw [k,one_mulVec,if_neg a]
  rw [funext_iff]
  simp only [f,mask,Partial]
  constructor
  · intro h
    exact ⟨fun i t => by simpa [t] using h i,fun i t => by simpa [t] using h i⟩
  rintro ⟨a,b⟩ i
  split
  · exact a i ‹_›
  exact b i ‹_›

theorem Partial.small (p : Proper P) (s : ∀ i j, Size B (P i j)) (t : ∀ i, Size B (d i))
    (h : Partial P S d x) (i : I) : Size (solutionBits (Fintype.card I) B) (x i) := by
  have n : (masked P S).det ≠ 0 := by
    intro z
    obtain ⟨x,ne,k⟩ := exists_mulVec_eq_zero_iff.mpr z
    have e : mask (0:I → ℝ) S = 0 := by ext j;simp [mask]
    exact ne (zero_partial p (masked_eq.mp (k.trans e.symm)))
  apply small_linear _ _ n (masked_eq.mpr h)
  · intro a b
    simp only [masked,of_apply,one_apply]
    split
    · exact s _ _
    split
    · exact Size.one _
    exact Size.zero _
  intro a;unfold mask;split
  · exact t a
  exact Size.zero _

theorem column_size (s : ∀ i j, Size B (P i j)) (t : ∀ i, Size B (d i)) (j : Option I) (i : I) :
    Size B (column P d j i) := by
  cases j with
  | none => exact t _
  | some z =>
    rw [column,col,Ell.unit,mulVec_single_one,transpose_apply]
    exact s i z

theorem systems_small (p : Proper P) (s : ∀ i j, Size B (P i j)) (t : ∀ i, Size B (d i))
    {l : List I} (k : l.Nodup) (j : Option I) (i : I) :
    Size (solutionBits (Fintype.card I) B) (systems P d l j i) :=
  Partial.small p s (column_size s t j) (systems_ok p d k j) i

theorem solve_small (p : Proper P) (s : ∀ i j, Size B (P i j)) (t : ∀ i, Size B (d i))
    (i : I) : Size (solutionBits (Fintype.card I) B) (solve P d i) := by
  rw [solve_eq p];exact systems_small p s t (nodup_toList _) none _

end PathTSP.LP
