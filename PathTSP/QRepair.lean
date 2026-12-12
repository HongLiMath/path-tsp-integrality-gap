import PathTSP.QGraph
open Finset
open scoped Classical
noncomputable section
namespace PathTSP.Exact
open LP Opt DP
variable {E V : Type} [Fintype V] [Fintype E] {g : Graph V E}
    {s t : V} {x c u : E → ℚ} {Q A S : Finset V} {M : Finset (Finset V)}
    {B H n : ℕ} {K J U F T : Finset E} {p : E → ℕ}


theorem minima_eq {I : Type} (S : Finset I) (f : I → ℚ) :
    Scan.minima S f = Scan.minima S (vector f) := by
  ext i
  simp [Scan.minima,vector]

theorem best_eq {S : Finset E} (h : S.Nonempty) (f : E → ℚ) :
    Scan.best h f = Scan.best h (vector f) := by
  unfold Scan.best
  have k : ∀ (T U : Finset E), T = U → ∀ a : T.Nonempty, ∀ b : U.Nonempty,
      Scan.label a = Scan.label b := by rintro T _ rfl _ _;rfl
  exact k _ _ (minima_eq S f) _ _

theorem bestSet_eq {N : Finset (Finset E)} (h : N.Nonempty) (f : Finset E → ℚ) :
    Scan.bestSet h f = Scan.bestSet h (vector f) := by
  unfold Scan.bestSet
  have k : ∀ (T U : Finset (Finset E)), T = U → ∀ a : T.Nonempty, ∀ b : U.Nonempty,
      Scan.pickSet a = Scan.pickSet b := by rintro T _ rfl _ _;rfl
  exact k _ _ (minima_eq N f) _ _

def scanQ (N : Finset (Finset E)) (f : Finset E → ℚ) :=
  if h : N.Nonempty then {Scan.bestSet h f} else (∅ : Finset (Finset E))

theorem scan_eq (N : Finset (Finset E)) (f : Finset E → ℚ) :
    scanQ N f = DP.scan N (vector f) := by
  unfold scanQ DP.scan
  split
  · rw [bestSet_eq]
  rfl

def costs (f : Finset V → Finset E → ℚ) (S : Finset V) := vector (f S)

def leafQ (g : Graph V E) (B : ℕ) (c : E → ℚ) (Q L R : Finset V)
    (pay : Finset V → Finset E → ℚ) (w : Finset E × Finset E) :=
  let a := Tables.collectOnce (requests g L R w) (fun W => parity g B c (Alg.residual g Q L R w W))
  let all := a.1.biUnion fun z => z.2.image (fun K => w.1 ∪ w.2 ∪ z.1 ∪ K)
  (scanQ all (pay (R \ L)),a.2)

theorem leaf_eq (g : Graph V E) (B : ℕ) (c : E → ℚ) (Q L R : Finset V)
    (pay : Finset V → Finset E → ℚ) :
    leafQ g B c Q L R pay = Alg.leafEval g B (vector c) Q L R (costs pay) := by
  funext w
  simp only [leafQ,Tables.single_pass,parity_eq,scan_eq,Alg.leafEval,costs]

def tableQ (g : Graph V E) (B : ℕ) (c : E → ℚ) (Q : Finset V)
    (pay : Finset V → Finset E → ℚ) : Plan V → Finset V → Finset V → Cache E × ℕ
  | .leaf, L, R => Tables.collectOnce (keys E) (leafQ g B c Q L R pay)
  | .node A l r, L, R =>
    let left := tableQ g B c Q pay l L A
    let right := tableQ g B c Q pay r A R
    let vals := fun i j => scanQ (branches g A (lookup left.1) (lookup right.1) i j) (pay (R \ L))
    (save vals,left.2+right.2)

theorem table_eq (g : Graph V E) (B : ℕ) (c : E → ℚ) (Q : Finset V)
    (pay : Finset V → Finset E → ℚ) (l : Plan V) (L R : Finset V) :
    tableQ g B c Q pay l L R = Alg.tableEval g B (vector c) Q (costs pay) l L R := by
  induction l generalizing L R with
  | leaf => simp only [tableQ,Tables.single_pass,leaf_eq,Alg.tableEval]
  | node A l r hl hr => simp only [tableQ,hl,hr,scan_eq,Alg.tableEval];rfl

def repairQ (g : Graph V E) (s t : V) (B : ℕ) (c : E → ℚ) (F : Finset E)
    (M : Finset (Finset V)) (pay : Finset V → Finset E → ℚ) :=
  let n := Fintype.card V
  let m := Fintype.card E
  let l := fullPlan M
  let v := tableQ g B c (target g s t F) pay l ∅ univ
  let work := l.size + l.size * (keys E).card * ((pairs E).card+1) + steps g l ∅ univ * Alg.scanPrice n m
  (Alg.takeOne (lookup v.1 ∅ ∅),work+v.2)

theorem repair_eq (g : Graph V E) (s t : V) (B : ℕ) (c : E → ℚ) (F : Finset E)
    (M : Finset (Finset V)) (pay : Finset V → Finset E → ℚ) :
    repairQ g s t B c F M pay = Alg.repairEval g s t B (vector c) F M (costs pay) := by
  simp only [repairQ,table_eq,Alg.repairEval]

end PathTSP.Exact
