import PathTSP.Anchors
open Finset
open scoped Classical
noncomputable section
namespace PathTSP
variable {V E : Type} [Fintype V] [Fintype E] {g : Graph V E}
    {s t : V} {x u c : E → ℝ} {F T J : Finset E} {M : Finset (Finset V)}
    {A B L : Finset V}

variable {p : E → ℕ} {v z : V}


theorem descending {N : Type} [Fintype N] (R : Finset N) (link : N → N → Prop)
    (full : ∀ Y : Finset N, R ⊆ Y → (∀ i j, link i j → j ∈ Y → i ∈ Y) → Y = univ) :
    ∃ d : N → ℕ, ∀ i ∉ R, ∃ j, link i j ∧ d j < d i := by
  let ok := fun (Y : Finset N) (d : N → ℕ) =>
    ∀ i ∈ Y, i ∉ R → ∃ j ∈ Y, link i j ∧ d j < d i
  let L := univ.filter fun Y => R ⊆ Y ∧ ∃ d, ok Y d
  have ne : L.Nonempty :=
    ⟨R,mem_filter.mpr ⟨mem_univ _,Subset.refl _,fun _ => 0,
      fun i h k => False.elim (k h)⟩⟩
  obtain ⟨Y,hy,maxi⟩ := exists_max_image L Finset.card ne
  obtain ⟨sub,d,hd⟩ := (mem_filter.mp hy).2
  have eq : Y = univ := by
    apply full Y sub
    intro i j ij hj
    by_contra n
    let f := Function.update d i (d j + 1)
    have same (v) (hv : v ∈ Y) : f v = d v :=
      Function.update_of_ne (fun e : v = i => n (e ▸ hv)) _ _
    have ext : insert i Y ∈ L := by
      refine mem_filter.mpr ⟨mem_univ _,sub.trans (subset_insert ..),f,?_⟩
      intro v hv hn
      rcases mem_insert.mp hv with rfl|k
      · exact ⟨j,mem_insert_of_mem hj,ij,by rw [same _ hj];simp [f]⟩
      · obtain ⟨w,hw,r,lt⟩ := hd _ k hn
        exact ⟨w,mem_insert_of_mem hw,r,by rw [same _ k,same _ hw];exact lt⟩
    have cnt := maxi _ ext
    rw [card_insert_of_not_mem n] at cnt
    omega
  refine ⟨d,fun i hi => ?_⟩
  obtain ⟨j,_,k⟩ := hd i (eq.symm ▸ mem_univ _) hi
  exact ⟨j,k⟩

namespace Graph
variable {S U : Finset E}
def repr (g : Graph V E) (S : Finset E) : ↥(g.parts S) → V :=
  Function.surjInv (g.π_surj S)
@[simp] theorem repr_π (g : Graph V E) (S : Finset E) (i : ↥(g.parts S)) :
    g.π S (g.repr S i) = i := Function.surjInv_eq (g.π_surj S) i

def send (g : Graph V E) (S U : Finset E) : ↥(g.parts S) → ↥(g.parts U) :=
  fun i => g.π U (g.repr S i)

theorem send_π (g : Graph V E) (sub : S ⊆ U) (v : V) :
    g.send S U (g.π S v) = g.π U v :=
  π_eq.mpr ((π_eq.mp (g.repr_π S (g.π S v))).mono sub)

theorem send_surjective (g : Graph V E) (sub : S ⊆ U) : Function.Surjective (g.send S U) := by
  intro j
  obtain ⟨v,rfl⟩ := g.π_surj U j
  exact ⟨_,g.send_π sub v⟩
end Graph

variable {h : ℝ}

abbrev prior (F : Finset E) (c : E → ℝ) (h : ℝ) := F ∪ Graph.cheap c h
abbrev Nodes (g : Graph V E) (F : Finset E) (c : E → ℝ) (h : ℝ) := ↥(g.parts (prior F c h))
abbrev node (g : Graph V E) (F : Finset E) (c : E → ℝ) (h : ℝ) := g.π (prior F c h)
abbrev label (g : Graph V E) (s t : V) (x u c : E → ℝ) (F : Finset E) (h : ℝ) :=
  g.send (prior F c h) (hubEdges g s t x u c h)

def roots (P : Anchors g s t x u c h) (F : Finset E) : Finset (Nodes g F c h) :=
  univ.biUnion (fun j => (P.pick j).image (node g F c h))

theorem root_mem {P : Anchors g s t x u c h} {i : Nodes g F c h} :
    i ∈ roots P F ↔ ∃ j, ∃ v ∈ P.pick j, node g F c h v = i := by
  simp [roots]

theorem label_node (hf : ∀ e ∈ F, Internal g s t x u e) (v : V) :
    label g s t x u c F h (node g F c h v) = grp g s t x u c h v := by
  apply Graph.send_π
  refine union_subset_union ?_ (Subset.refl _)
  exact fun e he => mem_sdiff.mpr ⟨mem_univ _,fun k => (mem_filter.mp k).2 (hf e he)⟩

def stepNode (g : Graph V E) (s t : V) (x u c : E → ℝ) (F : Finset E) (h : ℝ)
    (i j : Nodes g F c h) : Prop :=
  ∃ v z : V, node g F c h v = i ∧ node g F c h z = j ∧ SameBlock g s t x u v z

theorem Anchors.reach (P : Anchors g s t x u c h) (F : Finset E) (Y : Finset (Nodes g F c h))
    (sub : roots P F ⊆ Y)
    (clos : ∀ i j, stepNode g s t x u c F h i j → j ∈ Y → i ∈ Y) : Y = univ := by
  let S := univ.filter fun v => node g F c h v ∈ Y
  have mem (v) : v ∈ S ↔ node g F c h v ∈ Y := by simp [S]
  have stable : g.Closed (hubEdges g s t x u c h) S := by
    intro e he
    rw [mem,mem]
    rcases mem_union.mp he with l|r
    · have int : Internal g s t x u e := of_not_not fun no =>
        (mem_sdiff.mp l).2 (mem_filter.mpr ⟨mem_univ _,no⟩)
      exact ⟨clos _ _ ⟨_,_,rfl,rfl,fun A s t => (int A s t).symm⟩,
        clos _ _ ⟨_,_,rfl,rfl,int⟩⟩
    · have edge : e ∈ prior F c h := mem_union_right _ r
      unfold node; rw [Graph.π_eq.mpr (g.edge edge)]
  apply eq_univ_of_forall
  intro i
  obtain ⟨v,rfl⟩ := g.π_surj _ i
  let j := grp g s t x u c h v
  obtain ⟨z,hz⟩ := block_nonempty (P.inB j)
  have zY := sub (root_mem.mpr ⟨j,z,hz,rfl⟩)
  have l : g.Linked (hubEdges g s t x u c h) z v := Graph.π_eq.mp (P.own j z hz)
  exact (mem _).mp ((l S stable).mp ((mem _).mpr zY))

structure Directions (P : Anchors g s t x u c h) (F : Finset E) where
  depth : Nodes g F c h → ℕ
  point : Nodes g F c h → V
  step : ∀ i ∉ roots P F, node g F c h (point i) = i ∧
    ∃ z, SameBlock g s t x u (point i) z ∧ depth (node g F c h z) < depth i

theorem Anchors.orient (P : Anchors g s t x u c h) (F : Finset E) :
    Nonempty (Directions P F) := by
  obtain ⟨d,hd⟩ := descending (roots P F) _ (P.reach F)
  have key (i) : ∃ v, i ∉ roots P F → node g F c h v = i ∧
      ∃ z, SameBlock g s t x u v z ∧ d (node g F c h z) < d i := by
    by_cases k : i ∈ roots P F
    · exact ⟨s,fun n => False.elim (n k)⟩
    obtain ⟨j,⟨v,z,hv,hz,m⟩,lt⟩ := hd i k
    exact ⟨v,fun _ => ⟨hv,z,m,by rw [hz];exact lt⟩⟩
  choose v hv using key
  exact ⟨d,v,hv⟩

end PathTSP
