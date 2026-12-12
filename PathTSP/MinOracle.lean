import PathTSP.Profit
open Finset
open scoped Classical
noncomputable section
namespace PathTSP.Opt
open DP
variable {V E : Type} [Fintype V] [Fintype E] {g : Graph V E}
    {s t : V} {x u c : E → ℝ} {F T J : Finset E} {M : Finset (Finset V)}
    {A B L : Finset V}

variable {p : E → ℕ} {v z : V}

variable {R U S : Finset V} {α β γ K W : Finset E} {h : ℝ}


variable {Q Z : Finset V} {C H : Finset E}

variable {I : Finset (V × V)} {a b : V} {H' : Finset (V ⊕ E)} {d : V → ℝ}

structure ClosureSolver (E : Type) [Fintype E] where
  run : Finset (E × E) → Finset E → Finset E → (E → ℝ) → Option (E → ℝ)
  ok : ∀ I A B c, Answer (OrderLP I A B) c (run I A B c)

def firstSet {E : Type} (r : Option (E → ℝ)) [Fintype E] :=
  match r with
  | none => ∅
  | some x => near x

theorem first_mem {r : Option (E → ℝ)} (h : J ∈ decode r) : firstSet r = J := by
  cases r with
  | none => simp [decode] at h
  | some x => exact (mem_singleton.mp h).symm

variable (o : ClosureSolver (V ⊕ E))
def solveSet (o : ClosureSolver (V ⊕ E)) (g : Graph V E) (I : Finset (V × V))
    (A B : Finset V) (d : V → ℝ) (x : E → ℝ) :=
  nodes (firstSet (o.run (arcs g I) (pins E A) (pins E B) (cweight d x)))

theorem solveSet_ok (nn : ∀ i, 0 ≤ x i) (n : A.Nonempty) (ex : ∃ S, Admits I A B S) :
    Minimum (Admits I A B) (profit g d x) (solveSet o g I A B d x) := by
  have p : (pins E A).Nonempty := n.image _
  have best := decoded (closure_formulation (arcs g I) _ (pins E B) p)
    (o.ok _ _ _ (cweight d x))
  obtain ⟨S,m⟩ := ex
  obtain ⟨H,k,j⟩ := best.chosen ⟨_,build_valid g m⟩
  rw [solveSet,first_mem k]
  exact profit_min nn j

theorem pinned (I : Finset (V × V)) (a b : V) (S : Finset V) :
    Admits I {a} {b} S ↔ Shore I a b S := by
  simp only [Admits,singleton_subset_iff,disjoint_singleton_left]
  exact ⟨fun z => ⟨z.2.2,z.1,z.2.1⟩,fun z => ⟨z.left,z.right,z.tied⟩⟩

def degrees (g : Graph V E) (x : E → ℝ) (v : V) := cap g x {v}
def twice (x : E → ℝ) (e : E) := 2 * x e

theorem profit_cap (g : Graph V E) (x : E → ℝ) :
    profit g (degrees g x) (twice x) = cap g x := by
  funext S
  simp only [profit,mass,degrees,twice,← mul_sum]
  have t := degree_sum g x S
  unfold mass at t
  linarith

def cutOracle (g : Graph V E) (x : E → ℝ) (nn : ∀ i, 0 ≤ x i) : MinCut g x where
  val I a b := solveSet o g I {a} {b} (degrees g x) (twice x)
  ok I a b e := by
    have h : Admits I {a} {b} = Shore I a b := funext fun S => propext (pinned ..)
    have ex : ∃ S, Admits I {a} {b} S := by rw [h];exact e
    have v := solveSet_ok (g := g) (d := degrees g x) o (x := twice x)
      (fun i => mul_nonneg (by norm_num) (nn i)) (singleton_nonempty a) ex
    rw [h,profit_cap] at v
    exact v

def densest (o : ClosureSolver (V ⊕ E)) (g : Graph V E) (x : E → ℝ) (v : V) :=
  solveSet o g ∅ {v} ∅ (fun _ => 1) x

theorem density_test (nn : ∀ i, 0 ≤ x i) (S : Finset V) (a : S.Nonempty) :
    ∃ A ∈ univ.image (densest o g x), A.Nonempty ∧
      (A.card : ℝ) - mass x (inside g A) ≤ (S.card : ℝ) - mass x (inside g S) := by
  obtain ⟨v,m⟩ := a
  have h : Admits ∅ {v} ∅ S := by simp [Admits,Tied,m]
  have k := solveSet_ok (g := g) (d := fun _ => 1) o nn (singleton_nonempty v) ⟨_,h⟩
  exact ⟨_,mem_image_of_mem _ (mem_univ v),⟨v,k.valid.1 (mem_singleton_self _)⟩,
    by simpa [profit,mass,densest] using k.le S h⟩

end PathTSP.Opt
