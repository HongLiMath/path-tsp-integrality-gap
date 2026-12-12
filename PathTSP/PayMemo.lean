import PathTSP.GraphEval
open Finset
open scoped Classical
noncomputable section
namespace PathTSP.Alg
open Opt DP LP

variable {E V : Type} [Fintype V] [Fintype E] {g : Graph V E}
    {s t : V} {x c u : E → ℝ} {Q A S : Finset V} {M : Finset (Finset V)}
    {B H n : ℕ} {K J U F T : Finset E} {p : E → ℕ}


variable {P : ∀ h, Anchors g s t x u c h}
    (d : Grid E c) (Y : ∀ h, Directions (P h) F) {R L : Finset V}

theorem collect_union {I J K : Type} [DecidableEq J] [DecidableEq K] (S : Finset I)
    (f : I → J) (t : J → Finset K) :
    (S.image f).biUnion t = S.biUnion (fun i => t (f i)) := by
  ext x
  simp only [mem_biUnion,mem_image]
  constructor
  · rintro ⟨j,⟨i,h,rfl⟩,m⟩;exact ⟨_,h,m⟩
  rintro ⟨i,h,m⟩;exact ⟨_,⟨_,h,rfl⟩,m⟩

/-- f is evaluated once for each key, retaining both results and charges. -/
def collect {I J : Type} [DecidableEq I] [DecidableEq J] (S : Finset I) (f : I → J × ℕ) :=
  ((S.image (fun i => (i,(f i).1))),∑ i ∈ S, (f i).2)

def leafEval (g : Graph V E) (B : ℕ) (c : E → ℝ) (Q L R : Finset V)
    (pay : Finset V → Finset E → ℝ) (w : Finset E × Finset E) :=
  let a := collect (requests g L R w) (fun W => joinEval g B c (residual g Q L R w W))
  let all := a.1.biUnion fun z => z.2.image (fun K => w.1 ∪ w.2 ∪ z.1 ∪ K)
  (scan all (pay (R \ L)),a.2)

theorem leaf_eval {v : E → ℝ} (a : V) (k : UnitCover g v) (z : inputOK B c)
    (Q L R : Finset V) (w : Finset E × Finset E) :
    leafEval g B c Q L R (regionCost d Y) w =
      (leafTable d Y (joinAlgorithm a k c) Q L R w.1 w.2,
        ∑ W ∈ requests g L R w, residualBill g B c (denominators c) (residual g Q L R w W)) := by
  simp only [leafEval,collect,join_eval a k z,leafTable,enumerate_leaf _ _ _ _ w,collect_union]

def tableEval (g : Graph V E) (B : ℕ) (c : E → ℝ) (Q : Finset V)
    (pay : Finset V → Finset E → ℝ) : Plan V → Finset V → Finset V → Cache E × ℕ
  | .leaf, L, R => collect (keys E) (leafEval g B c Q L R pay)
  | .node A l r, L, R =>
    let left := tableEval g B c Q pay l L A
    let right := tableEval g B c Q pay r A R
    let vals := fun i j => scan (branches g A (lookup left.1) (lookup right.1) i j) (pay (R \ L))
    (save vals,left.2+right.2)

theorem table_eval {v : E → ℝ} (a : V) (k : UnitCover g v) (z : inputOK B c) (Q : Finset V)
    (l : Plan V) (L R : Finset V) :
    tableEval g B c Q (regionCost d Y) l L R =
      (memo d Y (joinAlgorithm a k c) Q l L R,invoice g Q (residualBill g B c (denominators c)) l L R) := by
  induction l generalizing L R with
  | leaf =>
    simp only [tableEval,collect,leaf_eval d Y a k z,memo,invoice,save]
  | node A l r hl hr =>
    simp only [tableEval,hl,hr,memo,invoice,branchTable];rfl

def repairEval (g : Graph V E) (s t : V) (B : ℕ) (c : E → ℝ) (F : Finset E)
    (M : Finset (Finset V)) (pay : Finset V → Finset E → ℝ) :=
  let n := Fintype.card V
  let m := Fintype.card E
  let l := fullPlan M
  let v := tableEval g B c (target g s t F) pay l ∅ univ
  let work := l.size + l.size * (keys E).card * ((pairs E).card+1) + steps g l ∅ univ * scanPrice n m
  (takeOne (lookup v.1 ∅ ∅),work+v.2)

theorem repair_eval (D : Setup g s t x u c p) (z : inputOK B c) :
    repairEval g s t B c (trimmed D) (boundaries D)
      (regionCost (buildGrid c D.nn) (dirs D)) =
    (augmentParity D,tableBill g (target g s t (trimmed D)) (boundaries D) B c (denominators c)) := by
  dsimp only [repairEval]
  rw [table_eval (buildGrid c D.nn) (dirs D) s D.unit z];rfl

end PathTSP.Alg
