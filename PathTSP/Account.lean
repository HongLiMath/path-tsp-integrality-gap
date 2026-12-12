import PathTSP.Charges
open Finset Matrix
open scoped Classical
noncomputable section
namespace PathTSP.LP
open Ell

variable {I : Type} [Fintype I] [DecidableEq I] {B H n : ℕ}
    {x y z d c : I → ℝ} {r : Row I} {R U T : Finset (Row I)}


variable {o : Probe R} {r' : Option (I → ℝ)} {Z Y : (I → ℝ) → Prop} {L : ℕ}

/-- The charge includes a reservation C at every call of the local
generator. Subcalls must meet Y at the actual query, even if the solver
would return early after checking the box. -/
def Account (o : Probe R) (H B L C T : ℕ) (c : I → ℝ)
    (r : Option (I → ℝ)) (Y : (I → ℝ) → Prop) :=
  inputOK B c ∧ (∀ d, Denoms B c d →
    let D := inputSize (Fintype.card I) H B
    let w := encode c d
    Run o D L Y w r ∧ billed o D L C w ≤ T ∧
      ∀ j ∈ (record o D w).2, ∀ a ∈ tour o j, Y (clip a.2.center)) ∧
  (∀ x, r = some x → inputOK (vertexBits (Fintype.card I) H) x)

theorem transport {D k : ℕ} {m : Shape I} {j : Ticket I} (h : ∀ x, Z x → Y x)
    (a : Frame o D L Z j k m) : Frame o D L Y j k m :=
  ⟨a.state,a.solves,a.direction,a.scale,a.value,a.clipped,a.localSize,a.costs,h _ a.deeper⟩

theorem Certified.account (p : Certified o H B L Z c r') (C : ℕ)
    (h : ∀ x, Z x → Y x) :
    Account o H B L C (solveWork (Fintype.card I) (inputSize (Fintype.card I) H B) L C) c r' Y := by
  refine ⟨p.1,fun d m => ?_,p.2.2⟩
  have r := p.2.1 d m
  refine ⟨⟨r.result,r.integerInput,r.tests,r.probes,fun j k =>
    ⟨(r.individual j k).1,fun i z b => transport h ((r.individual j k).2 i z b)⟩⟩,r.bill C,?_⟩
  exact fun j a i b => h _ ((r.individual j a).2 _ _ ((tour_count _ _).2 i b)).deeper

theorem Account.run {C T : ℕ} (a : Account o H B L C T c r' Y) :
    let D := inputSize (Fintype.card I) H B
    ∃ d, Denoms B c d ∧ (record o D (encode c d)).1 = r' ∧ billed o D L C (encode c d) ≤ T := by
  obtain ⟨d,g⟩ := denoms_iff.mp a.1
  exact ⟨_,g,(a.2.1 _ g).1.result,(a.2.1 _ g).2.1⟩

def orderWork (n b : ℕ) := solveWork n (inputSize n 0 b) (explicitLimit n) 0
theorem poly_orderWork : Poly₂ orderWork :=
  fun a b => (poly_solveWork a (poly_inputSize a (Poly.num 0) b) (poly_explicitLimit.comp a) (Poly.num 0))

def childWork (n m b : ℕ) := orderWork (n+m) (subBits m b)
theorem poly_childWork : Poly₃ childWork :=
  fun a b c => (poly_orderWork (Poly.add a b) (poly_subBits b c))

def probeWork (n m D : ℕ) := graphLimit n m*(1+childWork n m (peak m D))
theorem poly_probeWork : Poly₃ probeWork :=
  fun a b c => (Poly.mul (poly_graphLimit a b) (Poly.add (Poly.num 1) (poly_childWork a b (poly_peak b c))))

def programWork (n m D : ℕ) := solveWork m D (graphLimit n m) (probeWork n m D)
theorem poly_programWork : Poly₃ programWork :=
  fun a b c => (poly_solveWork b c (poly_graphLimit a b) (poly_probeWork a b c))

def hkWork (n m b : ℕ) := programWork n m (inputSize m 1 b)
theorem poly_hkWork : Poly₃ hkWork :=
  fun a b c => (poly_programWork a b (poly_inputSize b (Poly.num 1) c))

def joinWork (n m b : ℕ) := programWork n m (inputSize m m b)
theorem poly_joinWork : Poly₃ joinWork :=
  fun a b c => (poly_programWork a b (poly_inputSize b b c))

open PathTSP.Alg in
def treeWork (n m b : ℕ) := programWork n m (inputSize m (n+1) (treeBits n m b))
open PathTSP.Alg in
theorem poly_treeWork : Poly₃ treeWork :=
  fun a b c => (poly_programWork a b (poly_inputSize b (Poly.add a (Poly.num 1)) (poly_treeBits a b c)))

end PathTSP.LP
