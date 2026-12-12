import PathTSP.HeldKarp
import PathTSP.Upper
open Finset
open scoped Classical
noncomputable section
namespace PathTSP.Alg
open Opt DP LP

variable {E V : Type} [Fintype V] [Fintype E] {g : Graph V E}
    {s t : V} {x c u : E → ℝ} {Q A S : Finset V} {M : Finset (Finset V)}
    {B H n : ℕ} {K J U F T : Finset E} {p : E → ℕ}


section
variable {I : Type} [Fintype I] (R : Finset I) (rel : I → I → Prop)

def wave (rel : I → I → Prop) (S : Finset I) :=
  S ∪ univ.filter (fun i => ∃ j ∈ S, rel i j)
def flood (R : Finset I) (rel : I → I → Prop) : ℕ → Finset I
  | 0 => R
  | n+1 => wave rel (flood R rel n)

theorem next (n : ℕ) : flood R rel n ⊆ flood R rel (n+1) := subset_union_left
theorem reached (n : ℕ) : R ⊆ flood R rel n := by
  induction n with
  | zero => exact Subset.refl _
  | succ n ih => exact ih.trans (next ..)

theorem steady (n : ℕ) :
    flood R rel n = flood R rel (n+1) ∨ n ≤ (flood R rel n).card := by
  induction n with
  | zero => exact Or.inr (Nat.zero_le _)
  | succ n ih =>
    rcases ih with e|m
    · exact Or.inl (congrArg (wave rel) e)
    by_cases k : flood R rel n = flood R rel (n+1)
    · exact Or.inl (congrArg (wave rel) k)
    right
    exact lt_of_le_of_lt m (card_lt_card ⟨next ..,fun l => k (Subset.antisymm (next ..) l)⟩)

theorem steady_closed (i j : I) (e : rel i j) (m : j ∈ flood R rel (Fintype.card I)) :
    i ∈ flood R rel (Fintype.card I) := by
  rcases steady R rel (Fintype.card I) with k|k
  · rw [k]
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,j,m,e⟩)
  have w := eq_of_subset_of_card_le (subset_univ _) (k.trans' card_univ.le)
  rw [w];exact mem_univ _

def depth (R : Finset I) (rel : I → I → Prop) (i : I) :=
  let n := Fintype.card I
  let s := insert n ((range n).filter fun k => i ∈ flood R rel k)
  s.min' ⟨_,mem_insert_self ..⟩

theorem depth_rank (i : I) (j : ℕ) (w : i ∈ flood R rel j) :
    depth R rel i ≤ j := by
  rcases lt_or_ge j (Fintype.card I) with l|l
  · exact min'_le _ _ (mem_insert_of_mem (mem_filter.mpr ⟨mem_range.mpr l,w⟩))
  exact le_trans (min'_le _ _ (mem_insert_self ..)) l

theorem depth_found (i : I) (h : i ∈ flood R rel (Fintype.card I)) :
    i ∈ flood R rel (depth R rel i) := by
  let n := Fintype.card I
  let u := insert n ((range n).filter fun k => i ∈ flood R rel k)
  have k : depth R rel i ∈ u := min'_mem ..
  rcases mem_insert.mp k with m|m
  · rw [m];exact h
  exact (mem_filter.mp m).2

theorem predecessor (i : I) (h : i ∈ flood R rel (Fintype.card I)) (m : i ∉ R) :
    ∃ j, rel i j ∧ depth R rel j < depth R rel i := by
  have k := depth_found R rel i h
  cases e : depth R rel i with
  | zero =>
    rw [e,flood] at k
    exact (m k).elim
  | succ n =>
    rw [e,flood] at k
    rcases mem_union.mp k with v|v
    · have z := depth_rank R rel i n v;omega
    obtain ⟨j,p,s⟩ := (mem_filter.mp v).2
    exact ⟨j,s,Nat.lt_succ_of_le (depth_rank R rel j n p)⟩
end

def edgeRel (g : Graph V E) (F : Finset E) (i j : V) :=
  ∃ e ∈ F, (g.src e = i ∧ g.dst e = j) ∨ (g.src e = j ∧ g.dst e = i)

theorem components (g : Graph V E) (F : Finset E) (v : V) :
    g.part F v = flood {v} (edgeRel g F) (Fintype.card V) := by
  let Y := flood {v} (edgeRel g F) (Fintype.card V)
  have z : g.Closed F Y := fun e m =>
    ⟨steady_closed _ _ _ _ ⟨e,m,Or.inr ⟨rfl,rfl⟩⟩,steady_closed _ _ _ _ ⟨e,m,Or.inl ⟨rfl,rfl⟩⟩⟩
  have inc (n) : flood {v} (edgeRel g F) n ⊆ g.part F v := by
    induction n with
    | zero => exact singleton_subset_iff.mpr (Graph.part_mem.mpr (Graph.Linked.refl g F v))
    | succ n h =>
      intro i k
      rcases mem_union.mp k with a|a
      · exact h a
      obtain ⟨j,m,e,b,(⟨rfl,rfl⟩|⟨rfl,rfl⟩)⟩ := (mem_filter.mp a).2
      · exact Graph.part_mem.mpr ((Graph.part_mem.mp (h m)).trans (g.edge b).symm)
      exact Graph.part_mem.mpr ((Graph.part_mem.mp (h m)).trans (g.edge b))
  exact Subset.antisymm (fun i m => ((Graph.part_mem.mp m) Y z).mp
    (reached _ _ _ (mem_singleton_self _))) (inc _)

def orient {h : ℝ} (P : Anchors g s t x u c h) (F : Finset E) : Directions P F := by
  let R := roots P F
  let rel := stepNode g s t x u c F h
  let d := depth R rel
  have endAt : flood R rel (Fintype.card (Nodes g F c h)) = univ :=
    P.reach _ _ (reached ..) (steady_closed R rel)
  let Vals := fun i => univ.filter fun v =>
    node g F c h v = i ∧ ∃ z, SameBlock g s t x u v z ∧ d (node g F c h z) < d i
  have has (i) (k : i ∉ R) : (Vals i).Nonempty := by
    obtain ⟨j,⟨v,z,a,b,m⟩,e⟩ := predecessor R rel i (by rw [endAt];exact mem_univ _) k
    exact ⟨v,mem_filter.mpr ⟨mem_univ _,a,z,m,by rw [b];exact e⟩⟩
  refine ⟨d,fun i => if k : i ∉ R then Scan.label (has i k) else s,fun i k => ?_⟩
  change i ∉ R at k
  dsimp only
  rw [dif_pos k]
  exact (mem_filter.mp (Scan.label_mem (has i k))).2

theorem block_list (m : ListOf g s t x u M) (v z : V) :
    SameBlock g s t x u v z ↔ ∀ S ∈ M, v ∈ S ↔ z ∈ S :=
  ⟨fun k A a => k A ((m _).mp a).1 ((m _).mp a).2,
    fun k A i j => k A ((m _).mpr ⟨i,j⟩)⟩

end PathTSP.Alg
