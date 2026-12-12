import PathTSP.Generate
open Finset
open scoped Classical
noncomputable section
namespace PathTSP.Alg
open Opt DP LP

variable {E V : Type} [Fintype V] [Fintype E] {g : Graph V E}
    {s t : V} {x c u : E → ℝ} {Q A S : Finset V} {M : Finset (Finset V)}
    {B H n : ℕ} {K J U F T : Finset E} {p : E → ℕ}


def evaluateGraph (g : Graph V E) (gen : ℕ → Generator E) (H B : ℕ) (c : E → ℝ) :=
  let n := Fintype.card V
  let m := Fintype.card E
  let D := inputSize m H B
  numeric (gen (peak m D)) H B (graphLimit n m) (probeWork n m D) c

theorem graph_eval {R : Finset (LP.Row E)} {o : Probe R} {Y : (E → ℝ) → Prop}
    {gen : ℕ → Generator E} (p : GraphAccount g o H B c Y)
    (z : ∀ D, Agrees o D (gen (peak (Fintype.card E) D))) :
    evaluateGraph g gen H B c = (ideal R c,graphBill g o H B c (denominators c)) :=
  numeric_eq p (z _)

def hkEval (g : Graph V E) (s t : V) (B : ℕ) (c : E → ℝ) :=
  let u := evaluateGraph g (genHK g s t) 1 B c
  (u.1.getD 0,u.2)

theorem hk_eval {d : V → V → ℝ} (s t : V) (z : inputOK B (priced (completeGraph V) d)) :
    let g := completeGraph V
    let c := priced g d
    hkEval g s t B c = (vector s t d,graphBill g (hkProbe g s t) 1 B c (denominators c)) := by
  dsimp only [hkEval]
  rw [graph_eval (hk_time _ s t z) (hk_gen _ s t)];rfl

def joinEval (g : Graph V E) (B : ℕ) (c : E → ℝ) (j : Finset E × Finset V) :=
  let u := evaluateGraph g (genJoin g j.1 j.2) (Fintype.card E) B c
  (decode u.1,u.2)

theorem join_eval (a : V) (k : UnitCover g u) (z : inputOK B c) (j : Finset E × Finset V) :
    joinEval g B c j =
    ((joinAlgorithm a k c).solve j.1 j.2,residualBill g B c (denominators c) j) := by
  rw [joinEval,graph_eval (join_time g z j.1 j.2) (join_gen _ _ _)];rfl

def treeEval (g : Graph V E) (M : Finset (Finset V)) (B : ℕ) (w : E → ℝ) :=
  let n := Fintype.card V
  let m := Fintype.card E
  let v := evaluateGraph g (genTree g M) (n+1) (treeBits n m B) w
  (takeOne (decode v.1),v.2)

def treeBill (D : Setup g s t x u c p) (B : ℕ) :=
  graphBill g (treeProbe g (blocks g s t x u)) (Fintype.card V+1)
    (treeBits (Fintype.card V) (Fintype.card E) B) (wTree D) (denominators (wTree D))

theorem tree_eval (D : Setup g s t x u c p) (z : inputOK B c) :
    treeEval g (blocks g s t x u) B (wTree D) = (tree D,treeBill D B) := by
  dsimp only [treeEval,wTree]
  rw [graph_eval (tree_time D z) (tree_gen _ _)];rfl

def generateNarrow (g : Graph V E) (s t : V) (x : E → ℝ) (H : ℕ) :=
  (univ.image fun z : V × V =>
    minCutAt g H x {(s,z.1),(t,z.2)} s t).filter (Narrow g s t x)

theorem gen_narrow (h : HK g s t x) (k : inputOK H x) :
    generateNarrow g s t x H = narrowList (findCut g x h.nn) s t := by
  unfold generateNarrow
  rw [minCutAt_eq _ (k.up (Nat.le_succ _)) h.nn];rfl

end PathTSP.Alg
