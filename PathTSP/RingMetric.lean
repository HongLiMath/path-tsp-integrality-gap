import PathTSP.Walk
open Finset
open scoped Classical
noncomputable section
namespace PathTSP.RingMetric
variable {V E : Type} [Fintype E] {a b c : V} {A B C L R S : Finset E}

/-- In a cycle the two choices of a segment are complementary. -/
def Segment (A B L : Finset E) := L = flip A B ∨ L = univ \ flip A B

def dist (f : V → Finset E) (a b : V) :=
  min ((flip (f a) (f b)).card : ℝ) ((univ \ flip (f a) (f b)).card : ℝ)

theorem realize (f : V → Finset E) (a b : V) :
    ∃ L, Segment (f a) (f b) L ∧ dist f a b = L.card := by
  unfold dist
  rcases le_total ((flip (f a) (f b)).card : ℝ) ((univ \ flip (f a) (f b)).card : ℝ) with k|k
  · exact ⟨_,Or.inl rfl,min_eq_left k⟩
  · exact ⟨_,Or.inr rfl,min_eq_right k⟩

theorem segment_le (f : V → Finset E) (h : Segment (f a) (f b) L) : dist f a b ≤ L.card := by
  rcases h with rfl|rfl
  · exact min_le_left _ _
  · exact min_le_right _ _

theorem Segment.trans (l : Segment A B L) (r : Segment B C R) :
    Segment A C (flip L R) := by
  rcases l with rfl|rfl <;> rcases r with rfl|rfl
  · left;ext; simp only [flip,mem_union,mem_sdiff];tauto
  · right;ext; simp only [flip,mem_union,mem_sdiff,mem_univ,true_and];tauto
  · right;ext; simp only [flip,mem_union,mem_sdiff,mem_univ,true_and];tauto
  · left;ext; simp only [flip,mem_union,mem_sdiff,mem_univ,true_and];tauto

theorem Segment.avoid (l : Segment A B L) {i j : E} (ni : i ∉ L) (nj : j ∉ L) :
    (i ∈ A ↔ j ∈ A) ↔ (i ∈ B ↔ j ∈ B) := by
  rcases l with rfl|rfl <;>
    simp only [flip,mem_union,mem_sdiff,mem_univ,true_and] at ni nj <;> tauto

theorem xor_card (A B : Finset E) :
    (flip A B).card + 2 * (A ∩ B).card = A.card + B.card := by
  simpa using flip_count A B univ

theorem metric (f : V → Finset E) : Distances (dist f) := by
  constructor
  · intro v
    simp [dist,flip]
  · intro v w
    have eq : flip (f v) (f w) = flip (f w) (f v) := union_comm _ _
    simp only [dist,eq]
  · intro v w z
    obtain ⟨A,ha,ea⟩ := realize f v w
    obtain ⟨B,hb,eb⟩ := realize f w z
    rw [ea,eb]
    refine (segment_le f (ha.trans hb)).trans ?_
    have k := xor_card A B
    exact_mod_cast (show (flip A B).card ≤ A.card + B.card by omega)
  · intro v w;unfold dist; positivity

theorem sweep {O U X : Finset E} (h : O ⊆ U) :
    2*((X ∪ U).card:ℝ) + O.card ≤ 2*(U.card:ℝ) + X.card + (flip X O).card := by
  have incl : X ∩ O ⊆ X ∩ U := inter_subset_inter (Subset.refl _) h
  have k := card_le_card incl
  have n := xor_card X O
  have i := card_union_add_card_inter X U
  exact_mod_cast (show 2*(X ∪ U).card + O.card ≤ 2*U.card + X.card + (flip X O).card by omega)

theorem trace (f : V → Finset E) (a b : V) (l : List V) :
    ∃ U O, Segment (f a) (f b) O ∧ O ⊆ U ∧
      2 * (U.card:ℝ) ≤ lengthOf (dist f) a b l + O.card ∧
      ∀ i ∉ U, ∀ j ∉ U, ∀ v, OnWalk a b l v → ((i ∈ f a ↔ j ∈ f a) ↔ (i ∈ f v ↔ j ∈ f v)) := by
  induction l generalizing a with
  | nil =>
    obtain ⟨L,h,e⟩ := realize f a b
    refine ⟨L,L,h,Subset.refl _,by rw [lengthOf,e,two_mul],?_⟩
    rintro i ni j nj v (rfl|rfl|bad)
    · rfl
    · exact h.avoid ni nj
    · simp at bad
  | cons c l ih =>
    obtain ⟨X,h,e⟩ := realize f a c
    obtain ⟨U,O,seg,sub,le,vis⟩ := ih c
    refine ⟨X ∪ U,flip X O,h.trans seg,
      union_subset (sdiff_subset.trans subset_union_left) (sdiff_subset.trans (sub.trans subset_union_right)),
      ?_,?_⟩
    · rw [lengthOf,e]
      linarith [sweep (X := X) sub]
    · intro i ni j nj v hv
      by_cases n : v = a
      · rw [n]
      have k : OnWalk c b l v := by simp only [OnWalk,List.mem_cons] at hv ⊢;tauto
      obtain ⟨ix,iu⟩ := not_or.mp (mt mem_union.mpr ni)
      obtain ⟨jx,ju⟩ := not_or.mp (mt mem_union.mpr nj)
      exact (h.avoid ix jx).trans (vis i iu j ju v k)

end PathTSP.RingMetric
