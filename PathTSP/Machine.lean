import PathTSP.Transcript
open Finset Matrix
open scoped Classical
noncomputable section
namespace PathTSP.LP
open Ell

variable {I : Type} [Fintype I] [DecidableEq I] {B H n : ℕ}
    {x y z d c : I → ℝ} {r : Row I} {R U T : Finset (Row I)}


def inputSize (n H B : ℕ) := H + encBits n B
theorem poly_inputSize : Poly₃ inputSize :=
  fun a b c => (Poly.add b (poly_encBits a c))

def peak (n D : ℕ) := querySize n (queryBits n D)
theorem poly_peak : Poly₂ peak :=
  fun a b => (poly_querySize a (poly_queryBits a b))

def solveLevels (n D : ℕ) := engineBits n (queryBits n D) + queryBits n D
theorem poly_solveLevels : Poly₂ solveLevels :=
  fun a b => (Poly.add (poly_engineBits a (poly_queryBits a b)) (poly_queryBits a b))

def tableBits (n D : ℕ) := solutionBits n (solveLevels n D)
theorem poly_tableBits : Poly₂ tableBits :=
  fun a b => (poly_solutionBits a (poly_solveLevels a b))

def rowCount (n L : ℕ) := n+n+L+(n+1)
theorem poly_rowCount : Poly₂ rowCount :=
  fun a b => (Poly.add (Poly.add (Poly.add a a) b) (Poly.add a (Poly.num 1)))

def scaleCount (n D : ℕ) := 2*height n (queryBits n D) (iterations n (queryBits n D))+1
theorem poly_scaleCount : Poly₂ scaleCount :=
  fun a b => (Poly.add (Poly.mul (Poly.num 2) (poly_height a (poly_queryBits a b) (poly_iterations a (poly_queryBits a b)))) (Poly.num 1))

def scoreBits (n D : ℕ) := n*(queryBits n D + peak n D + 1)+queryBits n D+1
theorem poly_scoreBits : Poly₂ scoreBits :=
  fun a b => (Poly.add (Poly.add (Poly.mul a (Poly.add (Poly.add (poly_queryBits a b) (poly_peak a b)) (Poly.num 1))) (poly_queryBits a b)) (Poly.num 1))

variable {D L k : ℕ} {o : Probe R} {j : Ticket I} {m : Shape I} {Z : (I → ℝ) → Prop}

def inputOK (q : ℕ) (x : I → ℝ) := ∀ i, Size q (x i)

def Local (o : Probe R) (D L : ℕ) (Z : (I → ℝ) → Prop) :=
  ∀ x, Box x → inputOK (peak (Fintype.card I) D) x →
    (o.localRows x).card ≤ L ∧ Z x

def tested (o : Probe R) (x : I → ℝ) := border I ∪ o.localRows (clip x)

theorem border_count (I : Type) [Fintype I] [DecidableEq I] :
    (border I).card ≤ Fintype.card I + Fintype.card I := by
  unfold border
  exact (card_union_le ..).trans (Nat.add_le_add (card_image_le.trans card_univ.le)
    (card_image_le.trans card_univ.le))

theorem small_tested (o : Probe R) (h : Bounds R B) (x : I → ℝ) :
    Bounds (tested o x) B := by
  intro r m
  rcases mem_union.mp m with a|a
  · apply h.all
    rcases mem_union.mp a with b|b
    · exact mem_union_left _ (mem_union_right _ b)
    exact mem_union_right _ b
  exact h r (o.sound _ (clip_box _) a)

theorem row_eval (a : r.small (queryBits (Fintype.card I) D))
    (h : inputOK (peak (Fintype.card I) D) x) :
    Size (scoreBits (Fintype.card I) D) (r.score x) :=
  (size_dot (fun i => Size.ofInt ⟨r.a i,rfl⟩ (a.2 i)) h).sub (Size.ofInt ⟨r.b,rfl⟩ a.1)

/-- The local list and every partial table for the two systems in a cut.
The postcondition Z refers to any subroutine used by the generator. -/
structure Frame (o : Probe R) (D L : ℕ) (Z : (I → ℝ) → Prop) (j : Ticket I)
    (k : ℕ) (m : Shape I) : Prop where
  state : stateSize m (solveLevels (Fintype.card I) D)
  solves : ∀ q, inputOK (solveLevels (Fintype.card I) D) q →
    solve m.P q = systems m.P q univ.toList none ∧
    ∀ l : List I, l.Nodup → ∀ y i, Size (tableBits (Fintype.card I) D) (systems m.P q l y i)
  direction : ∀ q b, query (o.add j.rows) j.bits m.center = .plane q b →
    inputOK (solveLevels (Fintype.card I) D) q ∧
      Size (queryBits (Fintype.card I) D + tolerance (Fintype.card I)
        (queryBits (Fintype.card I) D) + 1) b
  scale : 2*height (Fintype.card I) j.bits k + 1 ≤ scaleCount (Fintype.card I) D
  value : inputOK (peak (Fintype.card I) D) m.center
  clipped : inputOK (peak (Fintype.card I) D) (clip m.center)
  localSize : (tested (o.add j.rows) m.center).card ≤ rowCount (Fintype.card I) L
  costs : ∀ r ∈ tested (o.add j.rows) m.center,
    Size (scoreBits (Fintype.card I) D) (r.score m.center) ∧
    Size (scoreBits (Fintype.card I) D) (r.score (clip m.center))
  deeper : Z (clip m.center)

theorem frame (l : Local o D L Z) (h : GoodTicket R D j)
    (e : Reached (o.add j.rows) j.bits k m) : Frame o D L Z j k m := by
  let n := Fintype.card I
  have a := e.uniform h.2.2
  have b : engineBits n j.bits ≤ solveLevels n D :=
    (poly_engineBits.mono le_rfl h.1).trans (Nat.le_add_right ..)
  have p : stateSize m (solveLevels n D) :=
    ⟨fun i t => (a.1 i t).mono b,fun i => (a.2 i).mono b⟩
  have f := e.sized h.2.2
  have lim := poly_querySize.mono (le_refl n) h.1
  have v : inputOK (peak n D) m.center := fun i => (e.center h.2.2 i).mono lim
  have c : inputOK (peak n D) (clip m.center) := fun i => (e.clip h.2.2 i).mono lim
  obtain ⟨r,u⟩ := l _ (clip_box _) c
  refine ⟨p,fun q w => ⟨solve_eq f.1.proper _,fun _ no => systems_small f.1.proper p.1 w no⟩,
    ?_,?_,v,c,?_,?_,u⟩
  · intro q t eq
    have y := query_size (o.add j.rows) h.2.2 m.center
    rw [eq,sizedResponse] at y
    exact ⟨fun i => (y.1 i).mono (h.1.trans (Nat.le_add_left ..)),y.2.mono
      (Nat.add_le_add_right (Nat.add_le_add h.1 (poly_tolerance.mono le_rfl h.1)) _)⟩
  · exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (poly_height.mono le_rfl h.1
      (f.2.1.trans (poly_iterations.mono le_rfl h.1)))) _
  · have s := (card_union_le (o.localRows (clip m.center)) j.rows).trans
      (Nat.add_le_add r h.2.1)
    rw [rowCount,Nat.add_assoc (Fintype.card I + Fintype.card I)]
    exact (card_union_le ..).trans (Nat.add_le_add (border_count _) s)
  intro r m'
  have y := (small_tested _ h.2.2 _ r m').up h.1
  exact ⟨row_eval y v,row_eval y c⟩

/-- Bounds for a run with arbitrary valid input denominators. -/
structure Run (o : Probe R) (D L : ℕ) (Z : (I → ℝ) → Prop) (w : I → ℤ)
    (r : Option (I → ℝ)) : Prop where
  result : (record o D w).1 = r
  integerInput : Fits w D
  tests : (record o D w).2.length ≤ tickets (Fintype.card I) D
  probes : queries o (record o D w).2 ≤ callsBound (Fintype.card I) D
  individual : ∀ j ∈ (record o D w).2, GoodTicket R D j ∧
    ∀ k m, Reached (o.add j.rows) j.bits k m → Frame o D L Z j k m

def Certified (o : Probe R) (H B L : ℕ) (Z : (I → ℝ) → Prop) (c : I → ℝ)
    (r : Option (I → ℝ)) :=
  inputOK B c ∧ (∀ d, Denoms B c d →
    Run o (inputSize (Fintype.card I) H B) L Z (encode c d) r) ∧
  (∀ x, r = some x → inputOK (vertexBits (Fintype.card I) H) x)

theorem certified (h : Bounds R H) (s : inputOK B c)
    (l : Local o (inputSize (Fintype.card I) H B) L Z) :
    Certified o H B L Z c (ideal R c) := by
  refine ⟨s,fun d v => ?_,fun x e => output_size h e⟩
  let a := inputSize (Fintype.card I) H B
  have f : Fits (encode c d) a := fun i => (v.valid.1 i).trans
    (pow_le_pow_right₀ (by norm_num) (Nat.le_add_left ..))
  have b : Bounds R a := h.mono (Nat.le_add_right ..)
  obtain ⟨e,t,k⟩ := record_ok o b f
  refine ⟨e.trans (implement o h v).symm,f,t,(query_time o k).trans (Nat.mul_le_mul_right _ t),?_⟩
  exact fun j m => ⟨k j m,fun _ _ r => frame l (k j m) r⟩

theorem Certified.exists_run {r : Option (I → ℝ)} (h : Certified o H B L Z c r) :
    ∃ d, Denoms B c d ∧ Run o (inputSize (Fintype.card I) H B) L Z (encode c d) r := by
  obtain ⟨d,a⟩ := denoms_iff.mp h.1
  exact ⟨_,a,h.2.1 _ a⟩

end PathTSP.LP
