import PathTSP.Machine
open Finset
open scoped Classical
noncomputable section
namespace PathTSP.LP
open Ell Opt DP

variable {E V : Type} [Fintype V] [Fintype E] {g : Graph V E}
    {s t : V} {x c u : E → ℝ} {Q A S : Finset V} {M : Finset (Finset V)}
    {B H n : ℕ} {K J U F T : Finset E} {p : E → ℕ}


def explicitLimit (n : ℕ) := n*n+n+n
theorem poly_explicitLimit : Poly explicitLimit :=
  ((fun a : Poly (fun i => i) => (Poly.add (Poly.add (Poly.mul a a) a) a)) Poly.id)

def subBits (m b : ℕ) := m*(b+2)+(b+2)
theorem poly_subBits : Poly₂ subBits :=
  fun a b => (Poly.add (Poly.mul a (Poly.add b (Poly.num 2))) (Poly.add b (Poly.num 2)))

def graphLimit (n m : ℕ) := n*n+1+n+n+m+m+2
theorem poly_graphLimit : Poly₂ graphLimit :=
  fun a b => (Poly.add (Poly.add (Poly.add (Poly.add (Poly.add (Poly.add (Poly.mul a a) (Poly.num 1)) a) a) b) b) (Poly.num 2))

theorem image_bound {I J : Type} [Fintype I] [DecidableEq J] (A : Finset I) (f : I → J) :
    (A.image f).card ≤ Fintype.card I := card_image_le.trans (card_le_univ A)

theorem order_count {I : Type} [Fintype I] [DecidableEq I] (M : Finset (I × I)) (A C : Finset I) :
    (orderRows M A C).card ≤ explicitLimit (Fintype.card I) := by
  have z := image_bound M arc
  rw [Fintype.card_prod] at z
  unfold orderRows
  exact (card_union_le ..).trans (Nat.add_le_add
    ((card_union_le ..).trans (Nat.add_le_add z (image_bound ..))) (image_bound ..))

def Ordinary {I : Type} [Fintype I] [DecidableEq I] (B : ℕ)
    (M : Finset (I × I)) (A C : Finset I) (w : I → ℝ) :=
  Certified (explicitRows (orderRows M A C)) 0 B (explicitLimit (Fintype.card I))
    (fun _ => True) w ((closure I).run M A C w)

theorem ordinary_run {I : Type} [Fintype I] [DecidableEq I] {w : I → ℝ}
    (h : inputOK B w) (M : Finset (I × I)) (A C : Finset I) : Ordinary B M A C w :=
  certified (order_bound M A C) h (fun _ _ _ => ⟨order_count ..,trivial⟩)

def Nested (g : Graph V E) (B : ℕ) (d : V → ℝ) (x : E → ℝ) :=
  ∀ (I : Finset (V × V)) (A C : Finset V),
    Ordinary (subBits (Fintype.card E) B) (arcs g I) (pins E A) (pins E C) (cweight d x)

theorem Size.two : Size 1 2 := by simpa using Size.pow 1

theorem inputOK.sum (h : inputOK B x) (F : Finset E) :
    Size (Fintype.card E * (B+1)) (mass x F) :=
  (sum_size (fun i (_ : i ∈ F) => h i)).mono (Nat.mul_le_mul_right _ (card_le_univ _))

theorem inputOK.up (h : inputOK B x) (z : B ≤ H) : inputOK H x :=
  fun i => (h i).mono z

theorem inputOK.deviation (h : inputOK B x) : inputOK (B+1) (Opt.dist x) := by
  intro i
  unfold Opt.dist Opt.deviation
  split
  · exact ((Size.one 0).sub (h i)).mono (by omega)
  exact (h i).mono (Nat.le_succ _)

theorem cuts_run (g : Graph V E) (h : inputOK (B+1) x) :
    Nested g B (degrees g x) (twice x) := by
  have k : inputOK (subBits (Fintype.card E) B) (cweight (degrees g x) (twice x)) := by
    rintro (v|i)
    · exact (h.sum (cut g {v})).mono (Nat.le_add_right ..)
    exact (Size.two.mul (h i)).neg.mono (by unfold subBits;omega)
  exact fun _ _ _ => ordinary_run k _ _ _

theorem dense_run (g : Graph V E) (h : inputOK B x) : Nested g B (fun _ => 1) x := by
  have k : inputOK (subBits (Fintype.card E) B) (cweight (fun _ : V => 1) x) := by
    rintro (v|i)
    · exact Size.one _
    exact (h i).neg.mono (by unfold subBits;omega)
  exact fun _ _ _ => ordinary_run k _ _ _

def JoinSub (g : Graph V E) (Q : Finset V) (B : ℕ) (x : E → ℝ) :=
  Nested g B (degrees g (Opt.dist x)) (twice (Opt.dist x)) ∧
  ∀ k : Box x, (oddCuts (findCut g (Opt.dist x) (dist_nonneg k)) (flip Q (odds g (near x)))).calls
    + Fintype.card E ≤ Fintype.card V + Fintype.card E

theorem local_join (g : Graph V E) (U : Finset E) (Q : Finset V) (D : ℕ) :
    Local (joinProbe g U Q) D (graphLimit (Fintype.card V) (Fintype.card E))
      (JoinSub g Q (peak (Fintype.card E) D)) := by
  intro x b h
  have a := tests_size (findCut g _ (dist_nonneg b)) b Q
  refine ⟨?_,cuts_run g h.deviation,fun _ => a.2⟩
  change (parityCheck g Q x ∪ banned U).card ≤ _
  rw [parityCheck,dif_pos b]
  have s : (banned U).card ≤ Fintype.card E := image_bound .. 
  exact (card_union_le ..).trans ((Nat.add_le_add (card_image_le.trans a.1) s).trans
    (by unfold graphLimit;omega))

theorem deg_count (g : Graph V E) (s t : V) :
    (degRows g s t).card ≤ Fintype.card V * 2 := by
  unfold degRows
  apply card_biUnion_le.trans
  refine (sum_le_sum (g := fun _ => 2) (fun v _ => ?_)).trans (by simp)
  unfold equality
  exact (card_insert_le ..).trans (by simp)

theorem local_hk (g : Graph V E) (s t : V) (D : ℕ) :
    Local (hkProbe g s t) D (graphLimit (Fintype.card V) (Fintype.card E))
      (fun x => Nested g (peak (Fintype.card E) D) (degrees g x) (twice x)) := by
  intro x b h
  refine ⟨?_,cuts_run g (h.up (Nat.le_succ _))⟩
  change (hkCheck g s t x ∪ degRows g s t).card ≤ _
  rw [hkCheck,dif_pos b]
  have k : (hkTests (findCut g x (fun i => (b i).1)) s t).card ≤ Fintype.card V * Fintype.card V+1 := by
    unfold hkTests
    apply (card_insert_le ..).trans
    rw [← Fintype.card_prod]
    exact Nat.add_le_add_right (image_bound ..) _
  exact (card_union_le ..).trans ((Nat.add_le_add (card_image_le.trans
    ((card_filter_le ..).trans k)) (deg_count ..)).trans (by unfold graphLimit;omega))

theorem local_tree (g : Graph V E) (s t : V) (x u : E → ℝ) (D : ℕ) :
    Local (treeProbe g (blocks g s t x u)) D (graphLimit (Fintype.card V) (Fintype.card E))
      (fun y => Nested g (peak (Fintype.card E) D) (fun _ => 1) y) := by
  intro y b h
  refine ⟨?_,dense_run _ h⟩
  have m : (treeExtras g (blocks g s t x u)).card ≤ Fintype.card V + 2 := by
    unfold treeExtras
    exact (card_union_le ..).trans (Nat.add_le_add (card_image_le.trans (image_bound ..))
      ((card_insert_le ..).trans (by simp)))
  change (((univ.image (densest (closure (V ⊕ E)) g y)).filter Finset.Nonempty).image
    (forestRow g) ∪ treeExtras g (blocks g s t x u)).card ≤ _
  exact (card_union_le ..).trans ((Nat.add_le_add (card_image_le.trans
    ((card_filter_le ..).trans (image_bound ..))) m).trans (by unfold graphLimit;omega))

def JoinRun (g : Graph V E) (B : ℕ) (c : E → ℝ) :=
  let n := Fintype.card V
  let m := Fintype.card E
  ∀ U Q, Certified (joinProbe g U Q) m B (graphLimit n m)
    (JoinSub g Q (peak m (inputSize m m B))) c (ideal (joinRows g U Q) c)

def HKRun (g : Graph V E) (s t : V) (B : ℕ) (c : E → ℝ) :=
  let n := Fintype.card V
  let m := Fintype.card E
  Certified (hkProbe g s t) 1 B (graphLimit n m)
    (fun y => Nested g (peak m (inputSize m 1 B)) (degrees g y) (twice y))
    c (ideal (hkRows g s t) c)

def TreeRun (g : Graph V E) (s t : V) (x u : E → ℝ) (B : ℕ) (c : E → ℝ) :=
  let n := Fintype.card V
  let m := Fintype.card E
  let A := blocks g s t x u
  Certified (treeProbe g A) (n+1) B (graphLimit n m)
    (fun y => Nested g (peak m (inputSize m (n+1) B)) (fun _ => 1) y)
    c (ideal (treeRows g A) c)

theorem join_run (g : Graph V E) (h : inputOK B c) : JoinRun g B c :=
  fun U Q => certified (join_bound g U Q) h (local_join g U Q _)

theorem hk_run (g : Graph V E) (s t : V) (h : inputOK B c) : HKRun g s t B c :=
  certified (hk_bound g s t) h (local_hk g s t _)

theorem tree_run (g : Graph V E) (s t : V) (x u : E → ℝ) (h : inputOK B c) :
    TreeRun g s t x u B c :=
  certified (tree_bound g _) h (local_tree g s t x u _)

end PathTSP.LP
