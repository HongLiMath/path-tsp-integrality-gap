import PathTSP.Numeric
open Finset
open scoped Classical
noncomputable section
namespace PathTSP.LP
open Ell Opt DP

variable {E V : Type} [Fintype V] [Fintype E] {g : Graph V E}
    {s t : V} {x c u : E → ℝ} {Q A S : Finset V} {M : Finset (Finset V)}
    {B H n : ℕ} {K J U F T : Finset E} {p : E → ℕ}


abbrev CutFn (V : Type) := Finset (V × V) → V → V → Finset V

def buildShore (g : Graph V E) (B : ℕ) (d : V → ℝ) (x : E → ℝ) (I : Finset (V × V))
    (A C : Finset V) :=
  let z := orderEval (subBits (Fintype.card E) B) (arcs g I) (pins E A) (pins E C) (cweight d x)
  nodes (firstSet z.1)

theorem shore_eq {d : V → ℝ} (p : Nested g B d x) (I : Finset (V × V)) (A C : Finset V) :
    buildShore g B d x I A C = solveSet (closure (V ⊕ E)) g I A C d x := by
  have h := (order_eval (p I A C).1 (arcs g I) (pins E A) (pins E C)).1
  dsimp only [buildShore,solveSet]
  rw [h]

def minCutAt (g : Graph V E) (B : ℕ) (x : E → ℝ) : CutFn V :=
  fun I a b => buildShore g B (degrees g x) (twice x) I {a} {b}

theorem minCutAt_eq (g : Graph V E) (h : inputOK (B+1) x) (b : ∀ i, 0 ≤ x i) :
    minCutAt g B x = (findCut g x b).val :=
  funext fun _ => funext fun _ => funext fun _ => shore_eq (cuts_run g h) _ _ _

def searchBy (o : CutFn V) : ℕ → Finset (V × V) → Finset V → Reply V
  | 0, _, _ => emptyReply V
  | k+1, I, Q =>
    if h : Q.Nonempty then
      let a := Scan.label h
      if z : (Q.erase a).Nonempty then
        let b := Scan.label z
        let A := o I a b
        if OddSet Q A then
          prepend A (searchBy o k (insert (a,b) I) (dropPair Q a b))
        else
          Opt.combine (searchBy o k (freeze I A) (Q ∩ A))
            (searchBy o k (freeze I (univ \ A)) (Q ∩ (univ \ A)))
      else emptyReply V
    else emptyReply V


theorem searchBy_eq (o : MinCut g x) (k : ℕ) (I : Finset (V × V)) (Q : Finset V) :
    searchBy o.val k I Q = search o k I Q := by
  induction k generalizing I Q with
  | zero => rfl
  | succ k ih =>
    simp only [searchBy,search,ih]

def oddBy (o : CutFn V) (Q : Finset V) : Reply V :=
  if Q.card % 2 = 0 then searchBy o (Fintype.card V) ∅ Q else ⟨{univ},0⟩

def testBy (g : Graph V E) (x : E → ℝ) (Q : Finset V) (o : CutFn V) :=
  let f := fun e =>
    let A := o ∅ (g.src e) (g.dst e)
    (A, if Wrong g Q A (near x) then near x else flip (near x) {e})
  ((oddBy o (flip Q (odds g (near x)))).sets.image fun A => (A,near x)) ∪ univ.image f

theorem testBy_eq (Q : Finset V) (o : MinCut g (Opt.dist x)) :
    testBy g x Q o.val = tests o Q := by
  simp only [testBy,oddBy,tests,oddCuts,searchBy_eq,edgeTest]
  rfl

def genJoin (g : Graph V E) (U : Finset E) (Q : Finset V) (B : ℕ) : Generator E :=
  fun x => ((testBy g x Q (minCutAt g B (Opt.dist x))).image
    fun z => parityRow g z.1 z.2) ∪ banned U

def genHK (g : Graph V E) (s t : V) (B : ℕ) : Generator E := fun x =>
  let f := minCutAt g B x
  let A := insert (f ∅ s t) (univ.image fun i : V × V => f {(s,t)} i.1 i.2)
  ((A.filter proper).image (hkRow g s t)) ∪ degRows g s t

def genTree (g : Graph V E) (M : Finset (Finset V)) (B : ℕ) : Generator E := fun x =>
  let f := fun v => buildShore g B (fun _ => 1) x ∅ {v} ∅
  ((univ.image f).filter Finset.Nonempty).image (forestRow g) ∪ treeExtras g M

theorem join_gen (g : Graph V E) (U : Finset E) (Q : Finset V) (D : ℕ) :
    Agrees (joinProbe g U Q) D (genJoin g U Q (peak (Fintype.card E) D)) := by
  intro x b h
  change _ = parityCheck g Q x ∪ banned U
  rw [genJoin,minCutAt_eq g h.deviation (dist_nonneg b),testBy_eq,parityCheck,dif_pos b]

theorem hk_gen (g : Graph V E) (s t : V) (D : ℕ) :
    Agrees (hkProbe g s t) D (genHK g s t (peak (Fintype.card E) D)) := by
  intro x b h
  change _ = hkCheck g s t x ∪ degRows g s t
  rw [genHK,minCutAt_eq g (h.up (Nat.le_succ _)) (fun i => (b i).1),hkCheck,dif_pos b];rfl

theorem tree_gen (g : Graph V E) (M : Finset (Finset V)) (D : ℕ) :
    Agrees (treeProbe g M) D (genTree g M (peak (Fintype.card E) D)) := by
  intro x b h
  simp only [genTree,shore_eq (dense_run g h)]
  rfl

end PathTSP.LP
