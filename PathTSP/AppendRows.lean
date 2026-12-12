import PathTSP.Bisect
open Finset Matrix
open scoped Classical
noncomputable section
namespace PathTSP.LP
open Ell

variable {I : Type} [Fintype I] [DecidableEq I] {B H n : ℕ}
    {x y z d c : I → ℝ} {r : Row I} {R U T : Finset (Row I)}


/-- Program with the mathematical certificate erased. -/
def runCuts (ask : (I → ℝ) → Response I) (C : ℕ) : ℕ → ℕ → Shape I → Bool × ℕ
  | 0, _, _ => (false,0)
  | t+1, k, m =>
    match ask m.center with
    | .yes => (true,1)
    | .no => (false,1)
    | .plane q d =>
      let v := runCuts ask C t (k+1) (move C k m q d)
      (v.1,v.2+1)

theorem runCuts_eq {W : (I → ℝ) → Prop} (s : Separator W B H) (n k : ℕ) (m : Shape I) :
    runCuts s.ask B n k m = loop s n k m := by
  induction n generalizing k m with
  | zero => rfl
  | succ n ih => cases h : s.ask m.center <;> simp only [runCuts,loop,ih,h]

def askFeas (o : Probe R) (B : ℕ) :=
  runCuts (query o B) B (iterations (Fintype.card I) B) 0 (Shape.start I)

theorem ask_ok (o : Probe R) (h : Bounds R B) :
    ((askFeas o B).1 = true ↔ ∃ x, Feas R x) ∧
    (askFeas o B).2 ≤ iterations (Fintype.card I) B := by
  have e : askFeas o B = decision o h := runCuts_eq (sep o h) _ _ _
  rw [e]
  exact feasibility o h

def Probe.add (o : Probe R) (U : Finset (Row I)) : Probe (R ∪ U) where
  localRows x := o.localRows x ∪ U
  sound x k := union_subset_union (o.sound x k) (Subset.refl _)
  detect x k r m p := by
    rcases mem_union.mp m with l|l
    · obtain ⟨j,a,b⟩ := o.detect x k r l p
      exact ⟨j,mem_union_left _ a,b⟩
    exact ⟨r,mem_union_right _ l,le_rfl⟩

theorem Bounds.mono (h : Bounds R B) (k : B ≤ H) : Bounds R H := by
  have l := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) k
  exact fun r m => ⟨(h r m).1.trans l,fun i => ((h r m).2 i).trans l⟩

theorem Bounds.join (h : Bounds R B) (k : Bounds U B) : Bounds (R ∪ U) B :=
  fun r m => (mem_union.mp m).elim (h r) (k r)

theorem Bounds.append (h : Bounds U B) (k : r.small B) : Bounds (insert r U) B := by
  intro j m
  rcases mem_insert.mp m with rfl|a
  · exact k
  exact h _ a

theorem append_iff : Feas (R ∪ insert r U) x ↔ Feas (R ∪ U) x ∧ r.score x ≤ 0 := by
  simp only [Feas,mem_union,mem_insert]
  constructor
  · rintro ⟨m,h⟩
    exact ⟨⟨m,fun j t => h j (t.imp_right Or.inr)⟩,h _ (Or.inr (Or.inl rfl))⟩
  · rintro ⟨⟨m,h⟩,k⟩
    refine ⟨m,fun j t => ?_⟩
    rcases t with a|rfl|b
    · exact h j (Or.inl a)
    · exact k
    exact h j (Or.inr b)

end PathTSP.LP
