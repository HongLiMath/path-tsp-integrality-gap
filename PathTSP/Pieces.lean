import PathTSP.Trees
import PathTSP.Score
open Finset
open scoped Classical
noncomputable section
namespace PathTSP
variable {V E : Type} [Fintype V] [Fintype E] {g : Graph V E}
    {s t : V} {x u c : E → ℝ} {F T J : Finset E} {M : Finset (Finset V)}
    {A B L : Finset V}


theorem image_le_of_rel {A B C : Type} [DecidableEq B] [DecidableEq C] (S : Finset A) (f : A → B) (p : A → C)
    (h : ∀ a b, f a = f b → p a = p b) : (S.image p).card ≤ (S.image f).card := by
  by_cases n : S.Nonempty
  · obtain ⟨i,hi⟩ := n
    let v := fun b => if hx : ∃ a, f a = b then hx.choose else i
    have eq : S.image p = (S.image f).image (fun b => p (v b)) := by
      rw [image_image]
      refine image_congr fun a _ => h _ _ ?_
      have e : ∃ c, f c = f a := ⟨a,rfl⟩
      unfold v
      rw [dif_pos e]
      exact e.choose_spec.symm
    rw [eq];exact card_image_le
  · simp [not_nonempty_iff_eq_empty.mp n]

namespace Graph

def touches (g : Graph V E) (F : Finset E) (A : Finset V) := A.image (g.part F)

theorem touches_mono (g : Graph V E) (A : Finset V) (sub : F ⊆ T) :
    (g.touches T A).card ≤ (g.touches F A).card :=
  image_le_of_rel A (g.part F) (g.part T) fun a b h => part_eq.mpr ((part_eq.mp h).mono sub)

theorem touches_lower (g : Graph V E) (A : Finset V) (sub : F ⊆ inside g A) :
    (g.touches F A).card + (Fintype.card V - A.card) ≤ g.count F := by
  have alone (v : V) (hv : v ∉ A) (b : V) (link : g.Linked F v b) : b = v := by
    have hh : g.Closed F {v} := by
      intro i hi
      obtain ⟨p,q⟩ := mem_inside.mp (sub hi)
      have x : g.src i ≠ v := fun k => hv (k ▸ p)
      have y : g.dst i ≠ v := fun k => hv (k ▸ q)
      simp [x,y]
    exact mem_singleton.mp ((link _ hh).mp (mem_singleton_self _))
  let D := univ \ A
  have eq : (D.image (g.part F)).card = Fintype.card V - A.card := by
    rw [card_image_iff.mpr (fun i hi j _ k => (alone i (mem_sdiff.mp hi).2 j (part_eq.mp k)).symm)]
    rw [card_sdiff (subset_univ _),card_univ]
  have dis : Disjoint (g.touches F A) (D.image (g.part F)) := by
    apply disjoint_left.mpr
    intro C hc hd
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hc
    obtain ⟨j,hj,e⟩ := mem_image.mp hd
    have o := (mem_sdiff.mp hj).2
    exact o ((alone j o i (part_eq.mp e)) ▸ hi)
  rw [← eq,← card_union_of_disjoint dis]
  exact card_le_card (union_subset (image_mono (g.part F) (subset_univ _)) (image_mono (g.part F) (subset_univ _)))

theorem touches_pigeon (small : (g.touches F A).card ≤ 2)
    {x y z : V} (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ A)
    (ne : ¬ g.Linked F x y) (n : ¬ g.Linked F x z) : g.Linked F y z := by
  by_contra hn
  have x₁ := mt part_eq.mp ne
  have x₂ := mt part_eq.mp n
  have x₃ := mt part_eq.mp hn
  have sub : ({g.part F x,g.part F y,g.part F z} : Finset (Finset V)) ⊆ g.touches F A :=
    insert_subset (mem_image_of_mem _ hx) (insert_subset (mem_image_of_mem _ hy)
      (singleton_subset_iff.mpr (mem_image_of_mem _ hz)))
  have lt := (card_le_card sub).trans small
  simp [x₁,x₂,x₃] at lt

end Graph

theorem Candidate.touches (h : Candidate g M T) (A : Finset V) (inc : T ∩ inside g A ⊆ F) :
    (g.touches F A).card + (T ∩ inside g A).card ≤ A.card := by
  let K := T ∩ inside g A
  have sub : K ⊆ T := inter_subset_left
  have c := g.count_extend K (T \ K)
  rw [union_sdiff_of_subset sub,h.conn,card_sdiff sub,h.size] at c
  have k := g.touches_lower A (show K ⊆ inside g A from inter_subset_right)
  have e := g.touches_mono A inc
  have l := card_le_card sub
  rw [h.size] at l
  have n := card_le_univ A
  have p : 0 < Fintype.card V := by
    have b := g.count_le T; rw [h.conn] at b;exact b
  change (g.touches F A).card + K.card ≤ A.card
  change (g.touches F A).card ≤ (g.touches K A).card at e
  omega

theorem Candidate.at_most_two (h : Candidate g M T) (ha : A ∈ M)
    (inc : T ∩ inside g A ⊆ F) : (g.touches F A).card ≤ 2 := by
  have u := h.touches A inc
  have l := h.pieces A ha
  omega

theorem Candidate.k_bound (h : Candidate g M T) (A : Finset V) (inc : T ∩ inside g A ⊆ F) :
    ((g.touches F A).card:ℝ) ≤ k g T A := by
  unfold k
  rw [le_sub_iff_add_le]
  exact_mod_cast h.touches A inc
end PathTSP
