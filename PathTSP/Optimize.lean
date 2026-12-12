import PathTSP.Pin
import PathTSP.Lex
open Finset Matrix
open scoped Classical
noncomputable section
namespace PathTSP.LP
open Ell

variable {I : Type} [Fintype I] [DecidableEq I] {B H n : ℕ}
    {x y z d c : I → ℝ} {r : Row I} {R U T : Finset (Row I)}


variable {w : I → ℤ} {a b : ℕ}

def coordinate (i : I) : I → ℤ := Pi.single i 1

theorem coordinate_fit (i : I) (B : ℕ) : Fits (coordinate i) B := by
  intro j
  have t : (1:ℝ) ≤ 2^B := one_le_pow₀ (by norm_num)
  by_cases k : j = i <;> simp [coeff,coordinate,k,Pi.single_apply] <;> linarith

theorem coordinate_dot (i : I) (x : I → ℝ) : coeff (coordinate i) ⬝ᵥ x = x i := hi_dot i x

variable (o : Probe R)

def fill (o : Probe R) (B : ℕ) : List I → Finset (Row I) → I → ℝ
  | [], _ => 0
  | i :: l, U =>
    let w := coordinate i
    let z := selectRat o B U w
    let t := fill o B l (pinned B U w z)
    Function.update t i (scalar (Fintype.card I) B z)

structure Filled (R : Finset (Row I)) (l : List I) (x : I → ℝ) : Prop where
  extendsTo : ∃ z, Feas R z ∧ ∀ i ∈ l, x i = z i
  first : ∃ p : I → ℕ, ∀ i ∈ l, ∀ y, Feas R y →
    (∀ j ∈ l, p j < p i → y j = x j) → x i ≤ y i

theorem fill_ok (h : Stage R U B) (l : List I) (no : l.Nodup) :
    Filled (R ∪ U) l (fill o B l U) := by
  induction l generalizing U with
  | nil =>
    obtain ⟨z,e⟩ := h.existsPoint
    exact ⟨⟨z,e,by simp⟩,fun _ => 0,by simp⟩
  | cons i l ih =>
    obtain ⟨ne,no⟩ := List.nodup_cons.mp no
    let w := coordinate i
    let z := selectRat o B U w
    let v := scalar (Fintype.card I) B z
    let V := pinned B U w z
    let t := fill o B l V
    let f := Function.update t i v
    have eq : fill o B (i::l) U = f := rfl
    have ei : f i = v := Function.update_self ..
    have other (j) (m : j ∈ l) : j ≠ i := fun e => ne (e ▸ m)
    have ef (j) (m : j ∈ l) : f j = t j := Function.update_of_ne (other j m) _ _
    have a : Stage R V B ∧ (∀ y, Feas (R ∪ V) y ↔ Feas (R ∪ U) y ∧ y i = v) ∧
        ∀ y, Feas (R ∪ U) y → v ≤ y i := by
      simpa only [coordinate_dot] using pin_face o h (coordinate_fit i B)
    obtain ⟨⟨y,k,e⟩,p,g⟩ := ih a.1 no
    obtain ⟨m,b⟩ := (a.2.1 y).mp k
    rw [eq]
    let r := fun j => if j = i then 0 else p j + 1
    refine ⟨⟨y,m,?_⟩,r,?_⟩
    · intro j hj
      rcases List.mem_cons.mp hj with rfl|c
      · exact ei.trans b.symm
      exact (ef _ c).trans (e j c)
    intro j hj u hu before
    rcases List.mem_cons.mp hj with q|c
    · rw [q,ei];exact a.2.2 _ hu
    have lt : r i < r j := by simp [r,other _ c]
    have same := (before i (List.mem_cons_self ..) lt).trans ei
    rw [ef _ c]
    apply g j c u ((a.2.1 u).mpr ⟨hu,same⟩)
    intro k hk lkj
    have lt : r k < r j := by simp [r,other _ c,other _ hk,lkj]
    exact (before _ (List.mem_cons_of_mem _ hk) lt).trans (ef _ hk)

def optimize (o : Probe R) (B : ℕ) (w : I → ℤ) :=
  if (askFeas o B).1 then
    let z := selectRat o B ∅ w
    some (fill o B univ.toList (pinned B ∅ w z))
  else none

theorem optimize_ok (h : Bounds R B) (f : Fits w B) :
    Opt.Answer (Feas R) (coeff w) (optimize o B w) := by
  unfold optimize
  split
  · rename_i a
    have ex := (ask_ok o h).1.mp a
    let z := selectRat o B ∅ w
    let V := pinned B ∅ w z
    let v := scalar (Fintype.card I) B z
    let x := fill o B (univ.toList : List I) V
    have p : Stage R V B ∧ (∀ y, Feas (R ∪ V) y ↔ Feas R y ∧ coeff w ⬝ᵥ y = v) ∧
        ∀ y, Feas R y → v ≤ coeff w ⬝ᵥ y := by
      simpa only [union_empty] using pin_face o (Stage.start h ex) f
    obtain ⟨⟨y,m,k⟩,t,j⟩ := fill_ok o p.1 univ.toList (nodup_toList _)
    have e : x = y := funext fun i => k i (by simp)
    have r := (p.2.1 x).mp (e.symm ▸ m)
    change Opt.LexMin (Feas R) (coeff w) x
    refine ⟨⟨r.1,fun u hu => r.2.le.trans (p.2.2 u hu)⟩,t,fun i u hu q before => ?_⟩
    exact j i (by simp) u ((p.2.1 u).mpr ⟨hu,q.trans r.2⟩) fun l _ lt => before l lt
  · rename_i n
    exact mt (ask_ok o h).1.mpr n

end PathTSP.LP
