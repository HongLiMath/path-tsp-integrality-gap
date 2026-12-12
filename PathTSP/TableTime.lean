import PathTSP.GraphTime
open Finset
open scoped Classical
noncomputable section
namespace PathTSP.Alg
open Opt DP LP

variable {E V : Type} [Fintype V] [Fintype E] {g : Graph V E}
    {s t : V} {x c u : E → ℝ} {Q A S : Finset V} {M : Finset (Finset V)}
    {B H n : ℕ} {K J U F T : Finset E} {p : E → ℕ}


variable {R L : Finset V} {α β W : Finset E} {v : E → ℝ}

def residual (g : Graph V E) (Q L R : Finset V) (w : Finset E × Finset E) (W : Finset E) :=
  (inside g (R \ L) \ W,localQ g (R \ L) Q (w.1 ∪ w.2 ∪ W))

/-- Exact leaf evaluation on the request set used by the counter. -/
theorem enumerate_leaf (o : JoinSolver g c) (Q L R : Finset V) (w : Finset E × Finset E) :
    leaves o Q L R w.1 w.2 = (requests g L R w).biUnion fun W =>
      let u := residual g Q L R w W
      (o.solve u.1 u.2).image (fun K => w.1 ∪ w.2 ∪ W ∪ K) := by
  by_cases k : Compat g L R w.1 w.2
  · rw [leaves,requests,if_pos k,if_pos k];rfl
  simp [leaves,requests,k]

def invoice (g : Graph V E) (Q : Finset V) (f : Finset E × Finset V → ℕ) :
    Plan V → Finset V → Finset V → ℕ
  | .leaf, L, R =>
    ∑ w ∈ keys E, ∑ W ∈ requests g L R w, f (residual g Q L R w W)
  | .node A l r, L, R => invoice g Q f l L A + invoice g Q f r A R

theorem invoice_le (g : Graph V E) (Q : Finset V) (f : Finset E × Finset V → ℕ)
    (h : ∀ j, f j ≤ B) (a : Plan V) (L R : Finset V) :
    invoice g Q f a L R ≤ calls g a L R * B := by
  induction a generalizing L R with
  | leaf =>
    rw [invoice,calls,sum_mul]
    apply sum_le_sum
    intro w m
    exact (sum_le_sum (g := fun _ => B) (fun j _ => h _)).trans_eq (by simp)
  | node A l r ih il =>
    rw [invoice,calls,add_mul];exact Nat.add_le_add (ih ..) (il ..)

def graphBill (g : Graph V E) {R : Finset (LP.Row E)} (o : Probe R) (H B : ℕ) (c v : E → ℝ) :=
  let n := Fintype.card V
  let m := Fintype.card E
  let D := inputSize m H B
  billed o D (graphLimit n m) (probeWork n m D) (encode c v)

theorem graphBill_le {R : Finset (LP.Row E)} {o : Probe R} {Y : (E → ℝ) → Prop}
    (a : GraphAccount g o H B c Y) (e : Denoms B c v) :
    graphBill g o H B c v ≤ programWork (Fintype.card V) (Fintype.card E)
      (inputSize (Fintype.card E) H B) := (a.2.1 v e).2.1

def residualBill (g : Graph V E) (B : ℕ) (c v : E → ℝ) (j : Finset E × Finset V) :=
  graphBill g (joinProbe g j.1 j.2) (Fintype.card E) B c v

theorem residualBill_le (a : JoinTime g B c) (e : Denoms B c v) (j) :
    residualBill g B c v j ≤ joinWork (Fintype.card V) (Fintype.card E) B :=
  graphBill_le (a _ _) e

def entries (n m : ℕ) := 2*n*(m+1)^2
theorem poly_entries : Poly₂ entries :=
  fun a b => (Poly.mul (Poly.mul (Poly.num 2) a) (Poly.pow (Poly.add b (Poly.num 1)) 2))

def repairs (n m : ℕ) := n*(m+1)^4
theorem poly_repairs : Poly₂ repairs :=
  fun a b => (Poly.mul a (Poly.pow (Poly.add b (Poly.num 1)) 4))

def moves (n m : ℕ) := repairs n m + n*(m+1)^3
theorem poly_moves : Poly₂ moves :=
  fun a b => (Poly.add (poly_repairs a b) (Poly.mul a (Poly.pow (Poly.add b (Poly.num 1)) 3)))

def scanPrice (n m : ℕ) := (m+1)^2 + (n+1)*(m+1) + 1
theorem poly_scanPrice : Poly₂ scanPrice :=
  fun a b => (Poly.add (Poly.add (Poly.pow (Poly.add b (Poly.num 1)) 2) (Poly.mul (Poly.add a (Poly.num 1)) (Poly.add b (Poly.num 1)))) (Poly.num 1))

def dpWork (n m b : ℕ) := 2*n + entries n m*((m+1)^2+1) + moves n m * scanPrice n m + repairs n m * joinWork n m b
theorem poly_dpWork : Poly₃ dpWork :=
  fun a b c => (Poly.add (Poly.add (Poly.add (Poly.mul (Poly.num 2) a) (Poly.mul (poly_entries a b) (Poly.add (Poly.pow (Poly.add b (Poly.num 1)) 2) (Poly.num 1)))) (Poly.mul (poly_moves a b) (poly_scanPrice a b))) (Poly.mul (poly_repairs a b) (poly_joinWork a b c)))

def tableBill (g : Graph V E) (Q : Finset V) (M : Finset (Finset V)) (B : ℕ) (c v : E → ℝ) :=
  let a := fullPlan M
  let n := Fintype.card V
  let m := Fintype.card E
  a.size + a.size * (keys E).card * ((pairs E).card+1) +
    steps g a ∅ univ * scanPrice n m + invoice g Q (residualBill g B c v) a ∅ univ

theorem tableBill_le (list : ListOf g s t x u M) (Q : Finset V)
    (a : JoinTime g B c) (e : Denoms B c v) :
    tableBill g Q M B c v ≤ dpWork (Fintype.card V) (Fintype.card E) B := by
  obtain ⟨i,j,k⟩ := complexity list
  have n := list.size.2
  have r := (invoice_le g Q _ (residualBill_le a e) (fullPlan M) ∅ univ).trans
    (Nat.mul_le_mul_right _ j)
  have m := k.trans (Nat.add_le_add le_rfl (Nat.mul_le_mul_right _ (Nat.sub_le _ _)))
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ((Nat.le_succ _).trans n)
    (Nat.mul_le_mul (i.trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _)))
      (Nat.add_le_add_right (pair_size _) _))) (Nat.mul_le_mul_right _ m)) r

end PathTSP.Alg
