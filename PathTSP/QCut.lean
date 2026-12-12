import PathTSP.QOptimize
open Finset
open scoped Classical
noncomputable section
namespace PathTSP.Exact
open LP Opt DP
variable {E V : Type} [Fintype V] [Fintype E] {g : Graph V E}
    {s t : V} {x c u : E → ℚ} {Q A S : Finset V} {M : Finset (Finset V)}
    {B H n : ℕ} {K J U F T : Finset E} {p : E → ℕ}


section
variable [DecidableEq E]

def close (B : ℕ) (M : Finset (E × E)) (A C : Finset E) (c : E → ℚ) :=
  solveQ (fun _ => orderRows M A C) 0 B (explicitLimit (Fintype.card E)) 0 c

theorem close_eq (B : ℕ) (M : Finset (E × E)) (A C : Finset E) (c : E → ℚ) :
    liftPair (close B M A C c) = orderEval B M A C (vector c) :=
  solveQ_eq (g:=fun _ => orderRows M A C) (f:=fun _ => orderRows M A C) (fun _ => rfl) .. 

end

def roundedSet (x : E → ℚ) := univ.filter (fun i => 1-x i ≤ x i)

theorem rounded_eq (x : E → ℚ) : roundedSet x = near (vector x) := by
  ext i
  simp only [roundedSet,near,mem_filter,vector]
  exact and_congr_right fun _ => by rw [← Rat.cast_le (K:=ℝ)];push_cast;rfl

def getSet : Option (E → ℚ) → Finset E
  | none => ∅
  | some x => roundedSet x

theorem set_eq (v : Option (E → ℚ)) : getSet v = firstSet (v.map vector) := by
  cases v with
  | none => rfl
  | some x => exact rounded_eq x

def decodeQ : Option (E → ℚ) → Finset (Finset E)
  | none => ∅
  | some x => {roundedSet x}

theorem decode_eq (v : Option (E → ℚ)) : decodeQ v = decode (v.map vector) := by
  cases v with
  | none => rfl
  | some x => simp [decodeQ,decode,rounded_eq]

def shore (g : Graph V E) (B : ℕ) (d : V → ℚ) (x : E → ℚ) (I : Finset (V × V))
    (A C : Finset V) :=
  let c := Sum.elim d (fun i => -x i)
  let z := close (subBits (Fintype.card E) B) (arcs g I) (pins E A) (pins E C) c
  nodes (getSet z.1)

theorem shore_cast (g : Graph V E) (B : ℕ) (d : V → ℚ) (x : E → ℚ) (I : Finset (V × V))
    (A C : Finset V) :
    shore g B d x I A C = buildShore g B (vector d) (vector x) I A C := by
  have eq : cweight (vector d) (vector x) = vector (Sum.elim d (fun i => -x i)) := by
    funext i;cases i <;> simp [cweight,vector]
  rw [buildShore,eq,← close_eq,shore,set_eq]
  rfl

def flow (g : Graph V E) (x : E → ℚ) (A : Finset V) := ∑ i ∈ cut g A, x i

theorem flow_cast (g : Graph V E) (x : E → ℚ) (A : Finset V) :
    (flow g x A:ℝ) = cap g (vector x) A := by simp [flow,cap,mass,vector]

def minimumCut (g : Graph V E) (B : ℕ) (x : E → ℚ) : CutFn V :=
  fun I a b => shore g B (fun v => flow g x {v}) (fun i => 2*x i) I {a} {b}

theorem minimum_eq (g : Graph V E) (B : ℕ) (x : E → ℚ) :
    minimumCut g B x = minCutAt g B (vector x) := by
  have e : vector (fun v => flow g x {v}) = degrees g (vector x) :=
    funext fun _ => flow_cast ..
  have z : vector (fun i => 2*x i) = twice (vector x) := by funext i;simp [twice,vector]
  funext I a b
  rw [minimumCut,shore_cast,e,z];rfl

def list (g : Graph V E) (s t : V) (x : E → ℚ) (H : ℕ) :=
  (univ.image fun z : V × V => minimumCut g H x {(s,z.1),(t,z.2)} s t).filter
    fun A => s ∈ A ∧ t ∉ A ∧ flow g x A < 2

theorem list_eq (g : Graph V E) (s t : V) (x : E → ℚ) (H : ℕ) :
    list g s t x H = Alg.generateNarrow g s t (vector x) H := by
  rw [list,minimum_eq,Alg.generateNarrow]
  apply filter_congr
  intro A _
  have e : (flow g x A:ℝ) < (2:ℝ) ↔ flow g x A < 2 := by exact_mod_cast Iff.rfl
  rw [← e,flow_cast];rfl

end PathTSP.Exact
