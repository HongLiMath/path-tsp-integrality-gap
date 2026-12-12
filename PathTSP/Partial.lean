import PathTSP.Optimize
open Finset Matrix
open scoped Classical
noncomputable section
namespace PathTSP.LP
open Ell

variable {I : Type} [Fintype I] [DecidableEq I] {B H n : ℕ}
    {x y z d c : I → ℝ} {r : Row I} {R U T : Finset (Row I)}


variable {S : Finset I} {P : Matrix I I ℝ} {i : I} {w : I → ℝ}

/-- A partial solution sets all unprocessed coordinates to zero. -/
def Partial (P : Matrix I I ℝ) (S : Finset I) (d x : I → ℝ) :=
  (∀ i ∈ S, (P *ᵥ x) i = d i) ∧ (∀ i ∉ S, x i = 0)

theorem strict_form (p : Proper P) (z : x ≠ 0) : 0 < form P x := by
  have k : 0 < x ⬝ᵥ x := lt_of_le_of_ne (dotpos x) (Ne.symm (mt dotProduct_self_eq_zero.mp z))
  have v := p.cauchy z x
  exact lt_of_not_ge fun e => (not_le.mpr (pow_pos k 2))
    (v.trans (mul_nonpos_of_nonneg_of_nonpos (p.beta_pos z).le e))

theorem zero_partial (p : Proper P) (h : Partial P S 0 x) : x = 0 := by
  by_contra z
  have eq : form P x = 0 := by
    apply sum_eq_zero
    intro j _
    by_cases m : j ∈ S
    · simp [h.1 _ m]
    · simp [h.2 _ m]
  exact (strict_form p z).ne' eq

def col (P : Matrix I I ℝ) (i : I) := P *ᵥ Ell.unit i
def direction (i : I) (z : I → ℝ) := Ell.unit i - z

theorem frees (h : Partial P S (col P i) z) (ne : i ∉ S) :
    (∀ j ∈ S, (P *ᵥ direction i z) j = 0) ∧ direction i z i = 1 ∧
    ∀ j ∉ insert i S, direction i z j = 0 := by
  refine ⟨fun j m => ?_,?_,?_⟩
  · rw [direction,mulVec_sub,Pi.sub_apply,h.1 j m,col,sub_self]
  · simp [direction,Ell.unit,h.2 _ ne]
  intro j m
  simp only [mem_insert,not_or] at m
  simp [direction,Ell.unit,h.2 _ m.2,m.1]

theorem pivot (p : Proper P) (h : Partial P S (col P i) z) (ne : i ∉ S) :
    (P *ᵥ direction i z) i ≠ 0 := by
  intro t
  obtain ⟨u,e,b⟩ := frees h ne
  have k : Partial P (insert i S) 0 (direction i z) := by
    refine ⟨fun j m => ?_,b⟩
    rcases mem_insert.mp m with rfl|m
    · exact t
    exact u j m
  rw [zero_partial p k,Pi.zero_apply] at e;norm_num at e

def eliminate (P : Matrix I I ℝ) (i : I) (z d x : I → ℝ) :=
  let v := direction i z
  x + ((d i - (P *ᵥ x) i) / (P *ᵥ v) i) • v

theorem extend_solution (p : Proper P) (h : Partial P S (col P i) z) (ne : i ∉ S)
    (u : Partial P S d x) : Partial P (insert i S) d (eliminate P i z d x) := by
  obtain ⟨v,_,out⟩ := frees h ne
  constructor
  · intro j m
    simp only [eliminate,mulVec_add,mulVec_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    rcases mem_insert.mp m with rfl|m
    · rw [div_mul_cancel₀ _ (pivot p h ne)];ring
    rw [u.1 j m,v j m,mul_zero,add_zero]
  intro j m
  simp [eliminate,out j m,u.2 j (fun t => m (mem_insert_of_mem t))]

def column (P : Matrix I I ℝ) (d : I → ℝ) : Option I → I → ℝ
  | none => d
  | some i => col P i

def systems (P : Matrix I I ℝ) (d : I → ℝ) : List I → Option I → I → ℝ
  | [] => fun _ => 0
  | i::l =>
    let table := systems P d l
    fun j => eliminate P i (table (some i)) (column P d j) (table j)

theorem systems_ok (p : Proper P) (d : I → ℝ) {l : List I} (k : l.Nodup) :
    ∀ j, Partial P l.toFinset (column P d j) (systems P d l j) := by
  induction l with
  | nil => simp [Partial,systems]
  | cons i l ih =>
    obtain ⟨m,t⟩ := List.nodup_cons.mp k
    rw [List.toFinset_cons]
    exact fun j => extend_solution p (ih t (some i)) (by simpa) (ih t j)

theorem solve_eq (p : Proper P) (d : I → ℝ) :
    solve P d = systems P d univ.toList none := by
  have k := systems_ok p d (nodup_toList (univ : Finset I)) none
  have eq : P *ᵥ systems P d univ.toList none = d := funext fun i => k.1 i (by simp)
  unfold solve
  exact (congrArg (fun y => P⁻¹ *ᵥ y) eq).symm.trans (by
    rw [mulVec_mulVec,nonsing_inv_mul _ (IsUnit.mk0 _ p.pos.ne'),one_mulVec])

end PathTSP.LP
