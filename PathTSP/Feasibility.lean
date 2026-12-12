import PathTSP.Select
import PathTSP.Clipping
open Finset Matrix
open scoped Classical
noncomputable section
namespace PathTSP.LP
open Ell

variable {I : Type} [Fintype I] [DecidableEq I] {B H n : ℕ}
    {x y z d c : I → ℝ} {r : Row I} {R U T : Finset (Row I)}


/-- A finite local list contains a row at least as violated as each
positive row. It is not necessary to list all constraints. -/
structure Probe (R : Finset (Row I)) where
  localRows : (I → ℝ) → Finset (Row I)
  sound : ∀ x, Box x → localRows x ⊆ R
  detect : ∀ x, Box x → ∀ r ∈ R, 0 < r.score x → ∃ j ∈ localRows x, r.score x ≤ j.score x

def fails (U : Finset (Row I)) (x : I → ℝ) (t : ℕ) :=
  U.filter fun r => radius t < r.score x

theorem passed {j : ℕ} (h : ¬ (fails U x j).Nonempty) :
    ∀ r ∈ U, r.score x ≤ radius j :=
  fun _ m => le_of_not_gt fun k => h ⟨_,mem_filter.mpr ⟨m,k⟩⟩

variable (o : Probe R)

def signature (r : Row I) : Option I → ℤ
  | none => r.b
  | some i => r.a i

theorem signature_inj : Function.Injective (signature (I:=I)) := by
  rintro ⟨a,b⟩ ⟨u,v⟩ k
  have x : a = u := funext fun i => congrFun k (some i)
  have y : b = v := congrFun k none
  rw [x,y]

def selectRow {U : Finset (Row I)} (m : U.Nonempty) := Scan.lex signature m
theorem selectRow_mem {U : Finset (Row I)} (m : U.Nonempty) : selectRow m ∈ U :=
  Scan.lex_mem _ _

def query (o : Probe R) (B : ℕ) (x : I → ℝ) : Response I :=
  let t := tolerance (Fintype.card I) B
  if h : (fails (border I) x t).Nonempty then respond t (selectRow h)
  else if k : (fails (o.localRows (clip x)) (clip x) (precision (Fintype.card I) B)).Nonempty then
    respond t (selectRow k)
  else .yes

theorem query_ok (h : Bounds R B) (x : I → ℝ) :
    Correct (Feas R) B (padding (Fintype.card I) B) x (query o B x) := by
  dsimp only [query]
  split
  · rename_i e
    obtain ⟨m,k⟩ := mem_filter.mp (selectRow_mem e)
    have a : (selectRow e) ∈ allRows R := by
      rcases mem_union.mp m with l|l
      · exact mem_union_left _ (mem_union_right _ l)
      exact mem_union_right _ l
    exact response_ok (h.all _ a) a k.le
  · rename_i e
    split
    · rename_i p
      obtain ⟨m,k⟩ := mem_filter.mp (selectRow_mem p)
      have a := o.sound _ (clip_box x) m
      exact response_ok (h _ a) (mem_union_left _ (mem_union_left _ a))
        (clipped_cut (h _ a) (passed e) k)
    · rename_i p
      apply exact_feasible h (clip_box x)
      intro r m
      by_cases a : 0 < r.score (clip x)
      · obtain ⟨j,u,v⟩ := o.detect _ (clip_box x) _ m a
        exact v.trans (passed p j u)
      exact (le_of_not_gt a).trans (rad_pos _).le

def sep (h : Bounds R B) : Separator (Feas R) B (padding (Fintype.card I) B) :=
  ⟨query o B,query_ok o h,fun _ w => w.1⟩

def decision (h : Bounds R B) := decideLP (sep o h)
def iterations (n B : ℕ) := Ell.budget n (padding n B) + 1

theorem feasibility (h : Bounds R B) : ((decision o h).1 = true ↔ ∃ x, Feas R x) ∧
    (decision o h).2 ≤ iterations (Fintype.card I) B := engine _

def explicitRows (R : Finset (Row I)) : Probe R :=
  ⟨fun _ => R,fun _ _ => Subset.refl _,fun _ _ r m _ => ⟨r,m,le_rfl⟩⟩

end PathTSP.LP
