import PathTSP.QCut
open Finset
open scoped Classical
noncomputable section
namespace PathTSP.Exact
open LP Opt DP
variable {E V : Type} [Fintype V] [Fintype E] {g : Graph V E}
    {s t : V} {x c u : E → ℚ} {Q A S : Finset V} {M : Finset (Finset V)}
    {B H n : ℕ} {K J U F T : Finset E} {p : E → ℕ}


def loss (x : E → ℚ) := fun i => if i ∈ roundedSet x then 1-x i else x i

theorem loss_eq (x : E → ℚ) : vector (loss x) = Opt.dist (vector x) := by
  funext i
  simp only [loss,rounded_eq,Opt.dist,deviation,vector]
  split <;> simp [vector]

def edgeTests (g : Graph V E) (x : E → ℚ) (Q : Finset V) (o : CutFn V) :=
  let f := fun e =>
    let A := o ∅ (g.src e) (g.dst e)
    (A, if Wrong g Q A (roundedSet x) then roundedSet x else flip (roundedSet x) {e})
  ((oddBy o (flip Q (odds g (roundedSet x)))).sets.image fun A => (A,roundedSet x)) ∪ univ.image f

def joinRowsQ (g : Graph V E) (U : Finset E) (Q : Finset V) (B : ℕ) : Gen E :=
  fun x => ((edgeTests g x Q (minimumCut g B (loss x))).image
    fun z => parityRow g z.1 z.2) ∪ banned U

def hkRowsQ (g : Graph V E) (s t : V) (B : ℕ) : Gen E := fun x =>
  let f := minimumCut g B x
  let A := insert (f ∅ s t) (univ.image fun i : V × V => f {(s,t)} i.1 i.2)
  ((A.filter proper).image (hkRow g s t)) ∪ degRows g s t

def treeRowsQ (g : Graph V E) (M : Finset (Finset V)) (B : ℕ) : Gen E := fun x =>
  let f := fun v => shore g B (fun _ => 1) x ∅ {v} ∅
  ((univ.image f).filter Finset.Nonempty).image (forestRow g) ∪ treeExtras g M

theorem generate_join (g : Graph V E) (U : Finset E) (Q : Finset V) (B : ℕ) (x : E → ℚ) :
    joinRowsQ g U Q B x = genJoin g U Q B (vector x) := by
  simp only [joinRowsQ,minimum_eq,loss_eq,edgeTests,genJoin,testBy,rounded_eq]

theorem generate_hk (g : Graph V E) (s t : V) (B : ℕ) (x : E → ℚ) :
    hkRowsQ g s t B x = genHK g s t B (vector x) := by
  simp only [hkRowsQ,minimum_eq,genHK]

theorem generate_tree (g : Graph V E) (M : Finset (Finset V)) (B : ℕ) (x : E → ℚ) :
    treeRowsQ g M B x = genTree g M B (vector x) := by
  have h : vector (fun _ : V => 1) = (fun _ => 1) := by funext i;simp [vector]
  simp only [treeRowsQ,shore_cast,h,genTree]

def graphQ (g : Graph V E) (f : ℕ → Gen E) (H B : ℕ) (c : E → ℚ) :=
  let n := Fintype.card V
  let m := Fintype.card E
  let D := inputSize m H B
  solveQ (f (peak m D)) H B (graphLimit n m) (probeWork n m D) c

theorem graph_eq (g : Graph V E) {f : ℕ → Gen E} {k : ℕ → Generator E}
    (e : ∀ n x, f n x = k n (vector x)) (H B : ℕ) (c : E → ℚ) :
    liftPair (graphQ g f H B c) = Alg.evaluateGraph g k H B (vector c) :=
  solveQ_eq (e _) .. 

def first (g : Graph V E) (s t : V) (B : ℕ) (c : E → ℚ) :=
  let u := graphQ g (hkRowsQ g s t) 1 B c
  (u.1.getD 0,u.2)

theorem first_eq (g : Graph V E) (s t : V) (B : ℕ) (c : E → ℚ) :
    Alg.hkEval g s t B (vector c) = (vector (first g s t B c).1,(first g s t B c).2) := by
  simp only [Alg.hkEval,← graph_eq g (generate_hk g s t),liftPair,first]
  cases (graphQ g (hkRowsQ g s t) 1 B c).1 with
  | none => simp [vector,funext_iff]
  | some => rfl

def parity (g : Graph V E) (B : ℕ) (c : E → ℚ) (j : Finset E × Finset V) :=
  let u := graphQ g (joinRowsQ g j.1 j.2) (Fintype.card E) B c
  (decodeQ u.1,u.2)

theorem parity_eq (g : Graph V E) (B : ℕ) (c : E → ℚ) (j : Finset E × Finset V) :
    parity g B c j = Alg.joinEval g B (vector c) j := by
  simp only [parity,Alg.joinEval,← graph_eq g (generate_join g j.1 j.2),liftPair,decode_eq]

def treeQ (g : Graph V E) (M : Finset (Finset V)) (B : ℕ) (w : E → ℚ) :=
  let n := Fintype.card V
  let m := Fintype.card E
  let v := graphQ g (treeRowsQ g M) (n+1) (Alg.treeBits n m B) w
  (Alg.takeOne (decodeQ v.1),v.2)

theorem tree_eq (g : Graph V E) (M : Finset (Finset V)) (B : ℕ) (w : E → ℚ) :
    treeQ g M B w = Alg.treeEval g M B (vector w) := by
  simp only [treeQ,Alg.treeEval,← graph_eq g (generate_tree g M),liftPair,decode_eq]

end PathTSP.Exact
