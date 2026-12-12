import PathTSP.TableTime
open Finset
open scoped Classical
noncomputable section
namespace PathTSP.Alg
open Opt DP LP

variable {E V : Type} [Fintype V] [Fintype E] {g : Graph V E}
    {s t : V} {x c u : E → ℝ} {Q A S : Finset V} {M : Finset (Finset V)}
    {B H n : ℕ} {K J U F T : Finset E} {p : E → ℕ}


def waveWork (n : ℕ) := (n+1)*(n+1)*(n+1)
theorem poly_waveWork : Poly waveWork :=
  ((fun a : Poly (fun i => i) => (Poly.mul (Poly.mul (Poly.add a (Poly.num 1)) (Poly.add a (Poly.num 1))) (Poly.add a (Poly.num 1)))) Poly.id)

def componentWork (n m : ℕ) := n * waveWork n + n*n*(m+1)
theorem poly_componentWork : Poly₂ componentWork :=
  fun a b => (Poly.add (Poly.mul a (poly_waveWork.comp a)) (Poly.mul (Poly.mul a a) (Poly.add b (Poly.num 1))))

def levelWork (n m : ℕ) := 2*componentWork n m + n*n*(n+1)^2 + waveWork n + n*(m+1) + m*(n+1)
theorem poly_levelWork : Poly₂ levelWork :=
  fun a b => (Poly.add (Poly.add (Poly.add (Poly.add (Poly.mul (Poly.num 2) (poly_componentWork a b)) (Poly.mul (Poly.mul a a) (Poly.pow (Poly.add a (Poly.num 1)) 2))) (poly_waveWork.comp a)) (Poly.mul a (Poly.add b (Poly.num 1)))) (Poly.mul b (Poly.add a (Poly.num 1))))

def preWork (n m h : ℕ) := 2*n*n*(1+childWork n m h) + m*(m+1) + m*m*(n+1)*(m+1) + n*n*(n+1)
theorem poly_preWork : Poly₃ preWork :=
  fun a b c => (Poly.add (Poly.add (Poly.add (Poly.mul (Poly.mul (Poly.mul (Poly.num 2) a) a) (Poly.add (Poly.num 1) (poly_childWork a b c))) (Poly.mul b (Poly.add b (Poly.num 1)))) (Poly.mul (Poly.mul (Poly.mul b b) (Poly.add a (Poly.num 1))) (Poly.add b (Poly.num 1)))) (Poly.mul (Poly.mul a a) (Poly.add a (Poly.num 1))))

def postWork (n m : ℕ) := (n+1)*(componentWork n m + m+1) + (8*m+1)*(8*m+1) + 8*m+1
theorem poly_postWork : Poly₂ postWork :=
  fun a b => (Poly.add (Poly.add (Poly.add (Poly.mul (Poly.add a (Poly.num 1)) (Poly.add (Poly.add (poly_componentWork a b) b) (Poly.num 1))) (Poly.mul (Poly.add (Poly.mul (Poly.num 8) b) (Poly.num 1)) (Poly.add (Poly.mul (Poly.num 8) b) (Poly.num 1)))) (Poly.mul (Poly.num 8) b)) (Poly.num 1))

def dataWidth (n m b h : ℕ) := n + m + b + h + anchorBits n m h + treeBits n m b + costBits n m b + 1
theorem poly_dataWidth : Poly₄ dataWidth :=
  fun a b c d => (Poly.add (Poly.add (Poly.add (Poly.add (Poly.add (Poly.add (Poly.add a b) c) d) (poly_anchorBits a b d)) (poly_treeBits a b c)) (poly_costBits a b c)) (Poly.num 1))

def otherWork (n m b h : ℕ) := dataWidth n m b h + preWork n m h + m * levelWork n m + postWork n m
theorem poly_otherWork : Poly₄ otherWork :=
  fun a b c d => (Poly.add (Poly.add (Poly.add (poly_dataWidth a b c d) (poly_preWork a b d)) (Poly.mul b (poly_levelWork a b))) (poly_postWork a b))

def floodTests {I : Type} [Fintype I] (R : Finset I) (rel : I → I → Prop) :=
  ∑ k ∈ range (Fintype.card I), Fintype.card I * (flood R rel k).card

theorem flood_tests {I : Type} [Fintype I] (R : Finset I) (rel : I → I → Prop) (m : Fintype.card I ≤ n) :
    floodTests R rel ≤ waveWork n := by
  have l := m.trans (Nat.le_succ _)
  refine (sum_le_sum (g := fun _ => (n+1)*(n+1))
    (fun k _ => Nat.mul_le_mul l ((card_le_univ _).trans l))).trans ?_
  rw [sum_const,card_range,smul_eq_mul,waveWork,mul_assoc]
  exact Nat.mul_le_mul_right _ l

def preBill (D : Setup g s t x u c p) (H : ℕ) :=
  let n := Fintype.card V
  let m := Fintype.card E
  let z := (narrowList (findCut g x D.hk.nn) s t).card
  2*n*n*(1+childWork n m H) + m*(m+1) + m*m*(z+1)*(m+1) + n*n*((boundaries D).card+1)

theorem boundary_count (D : Setup g s t x u c p) :
    (boundaries D).card ≤ (narrowList (findCut g x D.hk.nn) s t).card ∧
    (narrowList (findCut g x D.hk.nn) s t).card < Fintype.card V :=
  ⟨card_filter_le ..,list_bound _ D.hk⟩

theorem pre_le (D : Setup g s t x u c p) (H : ℕ) :
    preBill D H ≤ preWork (Fintype.card V) (Fintype.card E) H := by
  obtain ⟨a,b⟩ := boundary_count D
  exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right b.le 1))) _)
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right (a.trans b.le) 1))

def pathLog (D : Setup g s t x u c p) :=
  let A := layers (trimmed D) (augmentParity D) (bridge D)
  visit (copies (copies g)) A.card A s

theorem path_count (D : Setup g s t x u c p) :
    (pathLog D).calls ≤ 8*Fintype.card E + 1 ∧ (pathLog D).walk.length ≤ 8*Fintype.card E := by
  have hd : Distances (fun _ _ : V => (0:ℝ)) := ⟨by simp,by simp,by simp,by simp⟩
  let A := layers (trimmed D) (augmentParity D) (bridge D)
  have k : A.card ≤ 4 * Fintype.card E := by
    unfold A layers
    rw [combine_card,combine_card,combine_card]
    have := card_le_univ (trimmed D)
    have := card_le_univ (augmentParity D)
    have := card_le_univ (bridge D)
    omega
  have z := visit_spec hd (layers_route (B:=bridge D) (combined D).1) le_rfl
  have h : (pathLog D).calls + 2*(pathLog D).rest.card = 2*A.card + 1 := z.2.1
  have e : (pathLog D).walk.length + 2*(pathLog D).rest.card = 2*A.card := z.2.2
  omega

def otherBill (D : Setup g s t x u c p) (B H : ℕ) :=
  let n := Fintype.card V
  let m := Fintype.card E
  let z := pathLog D
  let post := (n+1)*(componentWork n m + m+1) + z.calls*(8*m+1) + z.walk.length+1
  dataWidth n m B H + preBill D H + (buildGrid c D.nn).levels.card * levelWork n m + post

theorem other_le (D : Setup g s t x u c p) (B H : ℕ) :
    otherBill D B H ≤ otherWork (Fintype.card V) (Fintype.card E) B H := by
  obtain ⟨a,b⟩ := path_count D
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left (pre_le D H) _)
    (Nat.mul_le_mul_right _ (number_levels _)))
    (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_right _ a) _) b) _)

end PathTSP.Alg
