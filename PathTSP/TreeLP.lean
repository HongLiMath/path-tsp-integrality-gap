import PathTSP.Closest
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

structure TreeLP (g : Graph V E) (M : Finset (Finset V)) (x : E → ℝ) : Prop where
  box : ∀ i, 0 ≤ x i ∧ x i ≤ 1
  total : mass x univ = (Fintype.card V : ℝ) - 1
  forest : ∀ A : Finset V, A.Nonempty → mass x (inside g A) ≤ (A.card : ℝ) - 1
  quota : ∀ A ∈ M, (A.card : ℝ) - 2 ≤ mass x (inside g A)

theorem TreeLP.forest_edges (h : TreeLP g M x) (S : Finset E) :
    mass x S ≤ (Fintype.card V : ℝ) - g.count S := by
  have subs : S ⊆ (g.parts S).biUnion (inside g) := by
    intro i hi
    exact mem_biUnion.mpr ⟨_,g.mem_parts S (g.src i),
      mem_inside.mpr ⟨Graph.part_mem.mpr (Graph.Linked.refl _ _ _),
      Graph.part_mem.mpr (g.edge hi)⟩⟩
  have card : ∑ A ∈ g.parts S, (A.card : ℝ) = Fintype.card V := by
    have co := card_biUnion (g.disj_parts S)
    rw [g.parts_all,card_univ] at co
    exact_mod_cast co.symm
  calc
    _ ≤ mass x ((g.parts S).biUnion (inside g)) :=
      sum_le_sum_of_subset_of_nonneg subs (fun e _ _ => (h.box e).1)
    _ = ∑ A ∈ g.parts S, mass x (inside g A) := sum_biUnion (inside_disj g (g.disj_parts S))
    _ ≤ ∑ A ∈ g.parts S, ((A.card:ℝ)-1) := by
      apply sum_le_sum
      intro A ha
      obtain ⟨v,_,rfl⟩ := mem_image.mp ha
      exact h.forest _ ⟨v,Graph.part_mem.mpr (Graph.Linked.refl _ _ _)⟩
    _ = _ := by rw [sum_sub_distrib,card]; simp [Graph.count]

theorem tree_formulation [Nonempty V]
    (dis : (↑M : Set (Finset V)).PairwiseDisjoint (fun A => A)) :
    Formulation (Candidate g M) (TreeLP g M) := by
  have n : 1 ≤ Fintype.card V := Fintype.card_pos
  constructor
  · intro T h
    refine ⟨fun i => by unfold EdgeVec;split <;> simp,?_,?_,?_⟩
    · rw [vec_mass,inter_univ,h.size,Nat.cast_sub n,Nat.cast_one]
    · rintro A ⟨v,hv⟩
      have s := h.touches A (Subset.refl _)
      have k : 0 < (g.touches (T ∩ inside g A) A).card :=
        card_pos.mpr ⟨_,mem_image_of_mem _ hv⟩
      rw [vec_mass,le_sub_iff_add_le]
      exact_mod_cast (show (T ∩ inside g A).card + 1 ≤ A.card from by omega)
    · intro A m
      rw [vec_mass,sub_le_iff_le_add]
      exact_mod_cast h.pieces A m
  · intro x h
    have nn : ∀ i, 0 ≤ x i := fun i => (h.box i).1
    have left (S : Finset E) : g.treeRule.val S ≤ mass x S := by
      have z : mass x (univ \ S) + mass x S = mass x univ := sum_sdiff (subset_univ _)
      change (g.count (univ \ S):ℝ)-1 ≤ _
      linarith [h.total,h.forest_edges (univ \ S)]
    have full : mass x univ = ((Fintype.card V - 1 : ℕ) : ℝ) := by
      rw [h.total,Nat.cast_sub n,Nat.cast_one]
    have ok : g.treeRule.Feas (quotaRule g M) (Fintype.card V - 1) x :=
      ⟨nn,fun i => (h.box i).2,full,left,quota_ok nn dis h.quota⟩
    obtain ⟨l,m,j⟩ := FloorRule.round ok
    exact ⟨l,m,fun T t => feasible_tree (j T t)⟩

variable {P : ∀ h, Anchors g s t x u c h} (d : Grid E c)

def useAt (P : ∀ h, Anchors g s t x u c h) (h : ℝ) (e : E) :=
  ∑ A ∈ (P h).set, EdgeVec (inside g A) e

def weight (d : Grid E c) (P : ∀ h, Anchors g s t x u c h) (e : E) :=
  c e - d.integral (fun h => useAt P h e)

theorem charge_eq (P : ∀ h, Anchors g s t x u c h) (h : ℝ) (T : Finset E) :
    charge g (budget g s t x u) (fun j => (P j).set) T h =
    charge g (budget g s t x u) (fun j => (P j).set) ∅ h - mass (useAt P h) T := by
  simp only [charge,useAt,mass]
  rw [sum_comm (s := T),← sum_sub_distrib]
  apply sum_congr rfl
  intro A _
  have eq : (∑ e ∈ T, EdgeVec (inside g A) e) = ((T ∩ inside g A).card:ℝ) := by
    rw [inter_comm T];exact vec_mass _ _
  rw [eq]
  simp [k];ring

theorem tree_affine (P : ∀ h, Anchors g s t x u c h) (T : Finset E) :
    treeObj d P T = treeObj d P ∅ + mass (weight d P) T := by
  let a := fun J h => charge g (budget g s t x u) (fun j => (P j).set) J h
  have z : (fun h => 1 + a T h) = fun h => 1 + a ∅ h - mass (useAt P h) T := by
    funext h;rw [show a T h = _ from charge_eq P h T];unfold a;ring
  have u1 : mass (weight d P) T =
      mass c T - d.integral (fun h => mass (useAt P h) T) := by
    simp only [weight,mass,Grid.integral,sum_sub_distrib,mul_sum]
    rw [sum_comm (s := T) (t := d.levels)]
  change mass c T + d.integral (fun h => 1 + a T h) =
    mass c ∅ + d.integral (fun h => 1 + a ∅ h) + _
  rw [z,d.sub,u1,show mass c ∅ = 0 from sum_empty]
  ring

theorem tree_min (P : ∀ h, Anchors g s t x u c h)
    (h : Minimum (Candidate g M) (mass (weight d P)) T) :
    Minimum (Candidate g M) (treeObj d P) T := by
  refine ⟨h.valid,fun J j => ?_⟩
  rw [tree_affine d P T,tree_affine d P J]
  exact add_le_add le_rfl (h.le J j)

end PathTSP.Opt
