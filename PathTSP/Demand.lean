import PathTSP.Terminal
import PathTSP.Blocks
open Finset
open scoped Classical
noncomputable section
namespace PathTSP
variable {V E : Type} [Fintype V] [Fintype E] {g : Graph V E}
    {s t : V} {x u c : E → ℝ} {F T J : Finset E} {M : Finset (Finset V)}
    {A B L : Finset V}

variable {p : E → ℕ} {v z : V}


theorem restrict_law {Ω : Type} [Fintype Ω] (l : Law Ω) (P : Ω → Prop)
    (h : ∀ i, 0 < l.w i → P i) :
    ∃ f : Ω → Ω, (∀ i, P (f i)) ∧ (∀ i, 0 < l.w i → f i = i) ∧
      (∀ Q : Ω → Prop, l.pr (fun i => Q (f i)) = l.pr Q) := by
  have ex : ∃ i, 0 < l.w i := by
    by_contra! n
    have lo := sum_nonpos (s := univ) (fun i _ => n i)
    rw [l.one] at lo;norm_num at lo
  obtain ⟨i,hi⟩ := ex
  let f := fun j => if 0 < l.w j then j else i
  have eq (j) (hj : 0 < l.w j) : f j = j := by simp [f,hj]
  refine ⟨f,?_,eq,fun Q => l.pr_eq (fun j hj => by rw [eq j hj])⟩
  intro j
  unfold f;split
  · exact h j ‹_›
  · exact h _ hi

theorem pair_parity {a b : V} (ne : a ≠ b) (S : Finset V) :
    (({a,b} : Finset V) ∩ S).card % 2 = if separates a b S then 1 else 0 := by
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;>
    simp [separates,ha,hb,insert_inter_of_mem,insert_inter_of_not_mem,ne,
      show ({b} : Finset V) ∩ S = (if b ∈ S then {b} else ∅) from by
        by_cases h : b ∈ S <;> ext i <;> by_cases k : i = b <;> simp [h,k]]

theorem IsJoin.xor {Q R : Finset V} (h : IsJoin g Q J) (k : IsJoin g R F) :
    IsJoin g (flip Q R) (flip J F) := by
  intro S
  have a := h S
  have b := k S
  have x := flip_count J F (cut g S)
  have y := flip_count Q R S
  omega

theorem induced (g : Graph V E) (F : Finset E) : ∃ Q, IsJoin g Q F := by
  induction F using Finset.induction_on with
  | empty => exact ⟨∅,fun S => by simp⟩
  | @insert e F he ih =>
    obtain ⟨Q,hq⟩ := ih
    have h : IsJoin g {g.src e,g.dst e} {e} := by
      intro S
      rw [pair_parity (g.ne e)];exact route_edge g e S
    rw [show insert e F = flip {e} F by
      ext i; by_cases eq : i = e <;> simp [flip,eq,he]]
    exact ⟨_,h.xor hq⟩

theorem demand (g : Graph V E) (ne : s ≠ t) (F : Finset E) :
    ∃ Q : Finset V, Q.card % 2 = 0 ∧ ∀ J, Corrects g s t F J ↔ IsJoin g Q J := by
  obtain ⟨R,hr⟩ := induced g F
  let Q := flip R {s,t}
  have val (S : Finset V) : (Q ∩ S).card % 2 =
      ((F ∩ cut g S).card + (if separates s t S then 1 else 0)) % 2 := by
    have eq := flip_count R {s,t} S
    have par := pair_parity ne S
    have f := hr S
    unfold Q
    omega
  refine ⟨Q,?_,?_⟩
  · have z := val univ
    simpa [show cut g univ = ∅ by ext; simp,separates] using z
  · intro J
    constructor
    · intro k S
      rw [val]
      have h := k S
      omega
    · intro k S
      have h := k S
      rw [val] at h
      split <;> rename_i e <;> simp [e] at h <;> omega

end PathTSP
