import PathTSP.Walk
open Finset
open scoped Classical
noncomputable section
namespace PathTSP
variable {V E : Type} [Fintype V] [Fintype E] {g : Graph V E}
    {s t : V} {x u c : E → ℝ} {F T J : Finset E} {M : Finset (Finset V)}
    {A B L : Finset V}

variable {p : E → ℕ} {v z : V}


def combine (F J : Finset E) : Finset (E × Bool) :=
  (F.image (fun e => (e,true))) ∪ (J.image (fun e => (e,false)))

@[simp] theorem mem_combine {e : E} {b : Bool} :
    (e,b) ∈ combine F J ↔ if b then e ∈ F else e ∈ J := by cases b <;> simp [combine]

theorem combine_card (F J : Finset E) :
    (combine F J).card = F.card + J.card := by
  unfold combine
  rw [card_union_of_disjoint (by
      apply disjoint_left.mpr
      rintro ⟨i,b⟩ a k
      cases b <;> simp at a k),
    card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),
    card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]

theorem combine_cost (c : E → ℝ) (F J : Finset E) :
    mass (prices c) (combine F J) = mass c F + mass c J := by
  unfold combine mass
  rw [sum_union (by
      apply disjoint_left.mpr
      rintro ⟨i,b⟩ a k
      cases b <;> simp at a k),
    sum_image (fun _ _ _ _ h => (Prod.mk.inj h).1),
    sum_image (fun _ _ _ _ h => (Prod.mk.inj h).1)]
  rfl

def numEdges (g : Graph V E) (F : Finset E) (S : Finset V) := (F ∩ cut g S).card

theorem combine_cut (g : Graph V E) (F J : Finset E) (S : Finset V) :
    numEdges (copies g) (combine F J) S = numEdges g F S + numEdges g J S := by
  unfold numEdges
  rw [← combine_card]
  congr 1
  ext ⟨i,b⟩
  cases b <;> simp [copies]

theorem combine_closed (g : Graph V E) (F J : Finset E) (S : Finset V) :
    (copies g).Closed (combine F J) S ↔ g.Closed F S ∧ g.Closed J S := by
  constructor
  · intro h
    exact ⟨fun i hi => h (i,true) (by simp [hi]),fun i hi => h (i,false) (by simp [hi])⟩
  · rintro ⟨h,k⟩ ⟨i,b⟩ hit
    cases b
    · exact k _ (by simpa using hit)
    · exact h _ (by simpa using hit)

def layers (F J B : Finset E) := combine (combine F J) (combine B B)

theorem layers_route {B : Finset E} (h : Corrects g s t F J) :
    Route (copies (copies g)) (layers F J B) s t := by
  intro S
  have p := h S
  change numEdges (copies (copies g)) (layers F J B) S % 2 = _
  simp only [layers,combine_cut]
  unfold numEdges
  omega

theorem layers_conn {B : Finset E} (h : Connected g F J B) (v z : V) :
    (copies (copies g)).Linked (layers F J B) v z := by
  intro S hs
  simp only [layers,combine_closed] at hs
  apply Graph.linked_of_one h v z S
  intro e he
  rcases mem_union.mp he with a|a
  · exact (mem_union.mp a).elim (hs.1.1 _) (hs.1.2 _)
  · exact hs.2.1 _ a

theorem layers_cost (c : E → ℝ) (F J B : Finset E) :
    mass (prices (prices c)) (layers F J B) = mass c F + mass c J + 2 * mass c B := by
  simp only [layers,combine_cost,two_mul]

end PathTSP
