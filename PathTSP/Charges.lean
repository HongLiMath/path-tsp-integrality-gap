import PathTSP.PriceBits
open Finset Matrix
open scoped Classical
noncomputable section
namespace PathTSP.LP
open Ell

variable {I : Type} [Fintype I] [DecidableEq I] {B H n : ℕ}
    {x y z d c : I → ℝ} {r : Row I} {R U T : Finset (Row I)}


/-- Enumeration of the ellipsoid calls made by a single feasibility test.
The enumeration is for accounting, and includes the last probe. -/
def track (o : Probe R) (B : ℕ) : ℕ → ℕ → Shape I → List (ℕ × Shape I)
  | 0, _, _ => []
  | t+1, k, m =>
    (k,m) :: match query o B m.center with
    | .plane q d => track o B t (k+1) (move B k m q d)
    | _ => []

variable {o : Probe R} {k t D L C : ℕ} {m : Shape I}
  {Z : (I → ℝ) → Prop} {w : I → ℤ} {r' : Option (I → ℝ)}

theorem track_ok (e : Reached o B k m) (b : t+k ≤ iterations (Fintype.card I) B) :
    (track o B t k m).length = (runCuts (query o B) B t k m).2 ∧
    ∀ a ∈ track o B t k m, Reached o B a.1 a.2 := by
  induction t generalizing k m with
  | zero => simp [track,runCuts]
  | succ t ih =>
    rw [track,runCuts]
    cases a : query o B m.center with
    | yes | no => simp [e]
    | plane q d =>
      have u := ih (.next e (by omega) a) (by omega)
      refine ⟨congrArg Nat.succ u.1,fun z l => ?_⟩
      rcases List.mem_cons.mp l with rfl | l
      · exact e
      exact u.2 _ l

def tour (o : Probe R) (j : Ticket I) :=
  track (o.add j.rows) j.bits (iterations (Fintype.card I) j.bits) 0 (Shape.start I)

theorem tour_count (o : Probe R) (j : Ticket I) :
    (tour o j).length = (fire o j).2 ∧
    ∀ a ∈ tour o j, Reached (o.add j.rows) j.bits a.1 a.2 :=
  track_ok .initial (by simp)

theorem sum_bound {A : Type} (l : List A) {f : A → ℕ} {a : ℕ} (h : ∀ j ∈ l, f j ≤ a) :
    (l.map f).sum ≤ l.length * a := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.length_cons,add_mul,one_mul,add_comm]
    exact Nat.add_le_add (h _ (List.mem_cons_self ..))
      (ih fun j m => h _ (List.mem_cons_of_mem _ m))

/-- In the finite array model, dot products are evaluated by a scan.
Each of the two solves starts at the all-zero table and uses n extension
steps, with n+1 right hand sides. We reserve both even on the last query. -/
def linCells (n : ℕ) := (n+1)*(n+1)*n
theorem poly_linCells : Poly linCells :=
  ((fun a : Poly (fun i => i) => (Poly.mul (Poly.mul (Poly.add a (Poly.num 1)) (Poly.add a (Poly.num 1))) a)) Poly.id)

def linWork (n : ℕ) := linCells n * (2*n+4)
theorem poly_linWork : Poly linWork :=
  ((fun a : Poly (fun i => i) => (Poly.mul (poly_linCells.comp a) (Poly.add (Poly.mul (Poly.num 2) a) (Poly.num 4)))) Poly.id)

def stepWork (n : ℕ) := 2*linWork n + n*n + n + 1
theorem poly_stepWork : Poly stepWork :=
  ((fun a : Poly (fun i => i) => (Poly.add (Poly.add (Poly.add (Poly.mul (Poly.num 2) (poly_linWork.comp a)) (Poly.mul a a)) a) (Poly.num 1))) Poly.id)

def localWork (n D L : ℕ) := stepWork n + scaleCount n D + (n+1)*rowCount n L
theorem poly_localWork : Poly₃ localWork :=
  fun a b c => (Poly.add (Poly.add (poly_stepWork.comp a) (poly_scaleCount a b)) (Poly.mul (Poly.add a (Poly.num 1)) (poly_rowCount a c)))

def recoveryWork (n D : ℕ) := (n+1)*(bisections n D+1)
theorem poly_recoveryWork : Poly₂ recoveryWork :=
  fun a b => (Poly.mul (Poly.add a (Poly.num 1)) (Poly.add (poly_bisections a b) (Poly.num 1)))

def storeSize (n D L : ℕ) := n + D + L + reconBits (digits n D) (vertexBits n D) + queryBits n D + peak n D + solveLevels n D + tableBits n D + scoreBits n D + scaleCount n D + tolerance n (queryBits n D) + 1
theorem poly_storeSize : Poly₃ storeSize :=
  fun a b c => (Poly.add (Poly.add (Poly.add (Poly.add (Poly.add (Poly.add (Poly.add (Poly.add (Poly.add (Poly.add (Poly.add a b) c) (poly_reconBits (poly_digits a b) (poly_vertexBits a b))) (poly_queryBits a b)) (poly_peak a b)) (poly_solveLevels a b)) (poly_tableBits a b)) (poly_scoreBits a b)) (poly_scaleCount a b)) (poly_tolerance a (poly_queryBits a b))) (Poly.num 1))

def solveWork (n D L C : ℕ) := storeSize n D L + recoveryWork n D + (n+1)*tickets n D + callsBound n D*(localWork n D L+C)
theorem poly_solveWork : Poly₄ solveWork :=
  fun a b c d => (Poly.add (Poly.add (Poly.add (poly_storeSize a b c) (poly_recoveryWork a b)) (Poly.mul (Poly.add a (Poly.num 1)) (poly_tickets a b))) (Poly.mul (poly_callsBound a b) (Poly.add (poly_localWork a b c) d)))

/-- A local generator may itself invoke other programs. Its entire
recursive allocation at x is additional to the linear algebra and row scan. -/
def cutWork (o : Probe R) (j : Ticket I) (C : ℕ) (a : ℕ × Shape I) :=
  let n := Fintype.card I
  stepWork n + (2 * height n j.bits a.1 + 1) +
    (n+1) * (tested (o.add j.rows) a.2.center).card + C

def chargeTest (o : Probe R) (C : ℕ) (j : Ticket I) :=
  ((tour o j).map (cutWork o j C)).sum

def billed (o : Probe R) (D L C : ℕ) (w : I → ℤ) :=
  let n := Fintype.card I
  let l := (record o D w).2
  storeSize n D L + recoveryWork n D + (n+1) * l.length + (l.map (chargeTest o C)).sum

theorem Run.line (u : Run o D L Z w r') (C : ℕ)
    (j) (a : j ∈ (record o D w).2) :
    chargeTest o C j ≤ (fire o j).2 * (localWork (Fintype.card I) D L + C) := by
  rw [← (tour_count o j).1]
  apply sum_bound
  intro m k
  have b := (u.individual _ a).2 _ _ ((tour_count o j).2 m k)
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_left b.scale _)
    (Nat.mul_le_mul_left _ b.localSize)) _

theorem Run.bill (u : Run o D L Z w r') (C : ℕ) :
    billed o D L C w ≤ solveWork (Fintype.card I) D L C := by
  have go (l : List (Ticket I)) (h : ∀ j ∈ l, j ∈ (record o D w).2) :
      (l.map (chargeTest o C)).sum ≤ queries o l * (localWork (Fintype.card I) D L+C) := by
    induction l with
    | nil => simp [queries]
    | cons j l ih =>
      simp only [queries,List.map_cons,List.sum_cons,add_mul]
      exact Nat.add_le_add (u.line C _ (h _ (List.mem_cons_self ..)))
        (ih fun _ k => h _ (List.mem_cons_of_mem _ k))
  exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _ u.tests) _)
    ((go _ (fun _ k => k)).trans (Nat.mul_le_mul_right _ u.probes))

end PathTSP.LP
