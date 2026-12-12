import PathTSP.Memo
open Finset
open scoped Classical
noncomputable section
namespace PathTSP.DP
variable {V E : Type} [Fintype V] [Fintype E] {g : Graph V E}
    {s t : V} {x u c : E → ℝ} {F T J : Finset E} {M : Finset (Finset V)}
    {A B L : Finset V}

variable {p : E → ℕ} {v z : V}

variable {R U S : Finset V} {α β γ K W : Finset E} {h : ℝ}


/-- Charging each candidate once, even when different witnesses have the same answer. -/
def requests (g : Graph V E) (L R : Finset V) (w : Finset E × Finset E) :=
  if Compat g L R w.1 w.2 then (pairs E).filter fun W => W ⊆ inside g (R \ L) else ∅

def calls (g : Graph V E) : Plan V → Finset V → Finset V → ℕ
  | .leaf, L, R => ∑ w ∈ keys E, (requests g L R w).card
  | .node A l r, L, R => calls g l L A + calls g r A R

def steps (g : Graph V E) : Plan V → Finset V → Finset V → ℕ
  | .leaf, L, R => ∑ w ∈ keys E, (requests g L R w).card
  | .node A l r, L, R =>
    steps g l L A + steps g r A R + ∑ _w ∈ keys E, (cut g A).card

theorem count_calls (g : Graph V E) (a : Plan V) (L R : Finset V) :
    calls g a L R ≤ a.tips * (Fintype.card E + 1)^4 := by
  induction a generalizing L R with
  | leaf =>
    rw [calls,Plan.tips,one_mul,show 4=2+2 from rfl,pow_add]
    refine (sum_le_sum (g := fun _ => (Fintype.card E + 1)^2) fun w _ => ?_).trans ?_
    · rw [requests]
      split
      · exact (card_filter_le ..).trans (pair_size E)
      · simp
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (keys_size E)
  | node A l r il ir =>
    rw [calls,Plan.tips,add_mul]
    exact Nat.add_le_add (il ..) (ir ..)

theorem count_steps (g : Graph V E) (a : Plan V) (L R : Finset V) :
    steps g a L R ≤ calls g a L R + (a.tips - 1) * (Fintype.card E + 1)^3 := by
  induction a generalizing L R with
  | leaf => simp [steps,calls,Plan.tips]
  | node A l r il ir =>
    have z : (∑ _w ∈ keys E, (cut g A).card) ≤ (Fintype.card E + 1)^3 := by
      rw [sum_const,smul_eq_mul,pow_succ]
      exact Nat.mul_le_mul (keys_size E) ((card_le_univ _).trans (Nat.le_succ _))
    have hl := l.count
    have hr := r.count
    have eq : l.tips + r.tips - 1 = (l.tips - 1) + (r.tips - 1) + 1 := by omega
    rw [steps,calls,Plan.tips,eq,add_mul,add_mul,one_mul]
    have i := il L A
    have j := ir A R
    omega

theorem complexity {N : Finset (Finset V)} (list : ListOf g s t x u N) :
    let n := Fintype.card V
    let m := Fintype.card E
    let a := fullPlan N
    a.size * (keys E).card ≤ (2 * n - 1) * (m + 1)^2 ∧
    calls g a ∅ univ ≤ n * (m + 1)^4 ∧
    steps g a ∅ univ ≤ n * (m + 1)^4 + (n - 1) * (m + 1)^3 := by
  obtain ⟨l,r⟩ := list.size
  have k := (count_calls g (fullPlan N) ∅ univ).trans
    (Nat.mul_le_mul_right ((Fintype.card E + 1)^4) l)
  exact ⟨Nat.mul_le_mul (by omega) (keys_size E),k,(count_steps ..).trans
    (Nat.add_le_add k (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right l _)))⟩

end PathTSP.DP
