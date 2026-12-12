import PathTSP.Assembly
open Finset
open scoped Classical
noncomputable section
namespace PathTSP
variable {V E : Type} [Fintype V] [Fintype E] {g : Graph V E}
    {s t : V} {x u c : E → ℝ} {F T J : Finset E} {M : Finset (Finset V)}
    {A B L : Finset V}

variable {p : E → ℕ} {v z : V}


/-- We allow distinct cities at distance zero. A path lists only the
intermediate vertices. The endpoints are supplied separately. -/
structure Distances (d : V → V → ℝ) : Prop where
  self : ∀ v, d v v = 0
  symm : ∀ v w, d v w = d w v
  tri : ∀ v w z, d v z ≤ d v w + d w z
  nn : ∀ v w, 0 ≤ d v w

def lengthOf (d : V → V → ℝ) (s t : V) : List V → ℝ
  | [] => d s t
  | v :: l => d s v + lengthOf d v t l

def Hamilton (s t : V) (l : List V) : Prop :=
  s ≠ t ∧ l.Nodup ∧ ∀ v, v ∈ l ↔ v ≠ s ∧ v ≠ t

def OnWalk (s t : V) (l : List V) (v : V) := v = s ∨ v = t ∨ v ∈ l

theorem length_append (d : V → V → ℝ) (s t : V) (l : List V) (v : V) (r : List V) :
    lengthOf d s t (l ++ v :: r) = lengthOf d s v l + lengthOf d v t r := by
  induction l generalizing s with
  | nil => simp [lengthOf]
  | cons w l ih => simp [lengthOf,ih,add_assoc]

theorem skipped {d : V → V → ℝ} (h : Distances d) (s v t : V) (l : List V) :
    lengthOf d s t l ≤ d s v + lengthOf d v t l := by
  cases l with
  | nil => exact h.tri s v t
  | cons u l =>
    simp only [lengthOf]
    linarith [h.tri s v u]

theorem prune {d : V → V → ℝ} (h : Distances d) (s t : V) (l : List V)
    (P : V → Prop) :
    ∃ r : List V, r.Nodup ∧ (∀ v, v ∈ r ↔ v ∈ l ∧ P v) ∧
      lengthOf d s t r ≤ lengthOf d s t l := by
  induction l generalizing s P with
  | nil => exact ⟨[],by simp⟩
  | cons a l ih =>
    by_cases k : P a
    · obtain ⟨r,n,f,c⟩ := ih a (fun v => P v ∧ v ≠ a)
      refine ⟨a :: r,List.nodup_cons.mpr ⟨by simp [f],n⟩,?_,?_⟩
      · intro v
        by_cases e : v = a <;> simp [e,k,f]
      · exact add_le_add le_rfl c
    · obtain ⟨r,n,f,c⟩ := ih a P
      refine ⟨r,n,?_,?_⟩
      · intro v
        by_cases e : v = a <;> simp [e,k,f]
      · exact (skipped h s a t r).trans (add_le_add le_rfl c)

theorem shortcut {d : V → V → ℝ} (h : Distances d) (ne : s ≠ t)
    (l : List V) (cover : ∀ v, OnWalk s t l v) :
    ∃ r, Hamilton s t r ∧ lengthOf d s t r ≤ lengthOf d s t l := by
  obtain ⟨r,n,f,c⟩ := prune h s t l (fun v => v ≠ s ∧ v ≠ t)
  refine ⟨r,⟨ne,n,fun v => ?_⟩,c⟩
  rw [f]
  exact and_iff_right_of_imp (fun k => ((cover v).resolve_left k.1).resolve_left k.2)

end PathTSP
