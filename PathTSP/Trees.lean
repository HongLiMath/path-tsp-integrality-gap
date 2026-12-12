import PathTSP.Graphic
open Finset
open scoped Classical
noncomputable section
namespace PathTSP
variable {V E : Type} [Fintype V] [Fintype E] {g : Graph V E}
    {s t : V} {x u c : E → ℝ} {F T J : Finset E} {M : Finset (Finset V)}
    {A B L : Finset V}


def floorTerm (g : Graph V E) (A : Finset V) (S : Finset E) : ℝ :=
  if inside g A ⊆ S then ((A.card - 2 : ℕ) : ℝ) else 0

theorem term_nonneg (g : Graph V E) (A : Finset V) (S : Finset E) : 0 ≤ floorTerm g A S := by
  unfold floorTerm; split <;> positivity

theorem floor_super (g : Graph V E) (A : Finset V) (S T : Finset E) :
    floorTerm g A S + floorTerm g A T ≤ floorTerm g A (S ∩ T) + floorTerm g A (S ∪ T) := by
  by_cases i : inside g A ⊆ S
  · have iu : inside g A ⊆ S ∪ T := i.trans subset_union_left
    by_cases j : inside g A ⊆ T
    · simp [floorTerm,i,j,iu,subset_inter i j]
    · have nn := term_nonneg g A (S ∩ T)
      simp only [floorTerm,i,j,iu,if_true,if_false] at nn ⊢
      linarith
  · by_cases j : inside g A ⊆ T
    · have ju : inside g A ⊆ S ∪ T := j.trans subset_union_right
      have nn := term_nonneg g A (S ∩ T)
      simp only [floorTerm,i,j,ju,if_true,if_false] at nn ⊢
      linarith
    · rw [floorTerm,floorTerm,if_neg i,if_neg j]
      exact add_le_add (term_nonneg _ _ _) (term_nonneg _ _ _)

def quotaRule (g : Graph V E) (M : Finset (Finset V)) : FloorRule E where
  val S := ∑ A ∈ M, floorTerm g A S
  int S := by
    apply integral_sum M
    intro A _
    unfold floorTerm
    split
    · exact ⟨(↑(A.card - 2 : ℕ) : ℤ),by simp⟩
    · exact ⟨0,by simp⟩
  super S T := by
    rw [← sum_add_distrib,← sum_add_distrib]
    exact sum_le_sum fun A _ => floor_super g A S T

theorem quota_ok (hn : ∀ e, 0 ≤ x e)
    (dis : (↑M : Set (Finset V)).PairwiseDisjoint (fun A => A))
    (floor : ∀ A ∈ M, (A.card:ℝ) - 2 ≤ mass x (inside g A)) (S : Finset E) :
    (quotaRule g M).val S ≤ mass x S := by
  let R := M.filter fun A => inside g A ⊆ S
  have ds : (↑R : Set (Finset V)).PairwiseDisjoint (fun A => A) :=
    fun _ ha _ hb ne => dis (mem_filter.mp ha).1 (mem_filter.mp hb).1 ne
  have sub : R.biUnion (inside g) ⊆ S := by
    intro i hi
    obtain ⟨A,ha,e⟩ := mem_biUnion.mp hi
    exact (mem_filter.mp ha).2 e
  calc
    _ = ∑ A ∈ R, ((A.card - 2 : ℕ) : ℝ) := by simp only [quotaRule,floorTerm,R,sum_filter]
    _ ≤ ∑ A ∈ R, mass x (inside g A) := by
      apply sum_le_sum
      intro A ha
      by_cases b : 2 ≤ A.card
      · rw [Nat.cast_sub b,Nat.cast_ofNat];exact floor A (mem_filter.mp ha).1
      · rw [Nat.sub_eq_zero_of_le (le_of_not_ge b),Nat.cast_zero];exact mass_nonneg hn _
    _ = mass x (R.biUnion (inside g)) := (sum_biUnion (inside_disj g ds)).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (fun e _ _ => hn e)

structure Candidate (g : Graph V E) (M : Finset (Finset V)) (T : Finset E) : Prop where
  conn : g.count T = 1
  size : T.card = Fintype.card V - 1
  pieces : ∀ A ∈ M, A.card ≤ (T ∩ inside g A).card + 2

theorem feasible_tree [Nonempty V]
    (h : g.treeRule.Feas (quotaRule g M) (Fintype.card V - 1) (EdgeVec T)) :
    Candidate g M T := by
  constructor
  · have t := h.left (univ \ T)
    simp only [Graph.treeRule] at t
    simp only [vec_mass,show T ∩ (univ \ T) = ∅ by ext;simp,
      show univ \ (univ \ T) = T by ext;simp,card_empty,Nat.cast_zero] at t
    have b : g.count T ≤ 1 := by exact_mod_cast (sub_nonpos.mp t)
    exact le_antisymm b (g.count_pos T)
  · have ht := h.full
    rw [vec_mass,inter_univ] at ht
    exact_mod_cast ht
  · intro A ha
    have lo : floorTerm g A (inside g A) ≤ (quotaRule g M).val (inside g A) :=
      single_le_sum (fun B _ => term_nonneg g B (inside g A)) ha
    have hi := lo.trans (h.right _)
    rw [floorTerm,if_pos (Subset.refl _),vec_mass] at hi
    have v : A.card - 2 ≤ (T ∩ inside g A).card := by exact_mod_cast hi
    omega

theorem HK.trees (h : HK g s t x)
    (dis : (↑M : Set (Finset V)).PairwiseDisjoint (fun A => A))
    (floor : ∀ A ∈ M, (A.card:ℝ) - 2 ≤ mass x (inside g A)) :
    ∃ p : Law (Finset E), (∀ i, p.pr (fun T => i ∈ T) = x i) ∧
      ∀ T, 0 < p.w T → Candidate g M T := by
  letI : Nonempty V := ⟨s⟩
  have total : mass x univ = ((Fintype.card V - 1 : ℕ) : ℝ) := by
    rw [h.total,Nat.cast_sub (show 1 ≤ Fintype.card V from Fintype.card_pos),Nat.cast_one]
  have ok : g.treeRule.Feas (quotaRule g M) (Fintype.card V - 1) x :=
    ⟨h.nn,h.edge_bound,total,h.tree_floor,quota_ok h.nn dis floor⟩
  obtain ⟨p,mg,hp⟩ := FloorRule.round ok
  exact ⟨p,mg,fun T ht => feasible_tree (hp T ht)⟩

end PathTSP
