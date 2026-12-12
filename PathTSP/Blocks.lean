import PathTSP.Setup
import PathTSP.Pieces
open Finset
open scoped Classical
noncomputable section
namespace PathTSP
variable {V E : Type} [Fintype V] [Fintype E] {g : Graph V E}
    {s t : V} {x u c : E → ℝ} {F T J : Finset E} {M : Finset (Finset V)}
    {A B L : Finset V}

variable {p : E → ℕ} {v z : V}


def block (g : Graph V E) (s t : V) (x u : E → ℝ) (v : V) : Finset V :=
  univ.filter (SameBlock g s t x u v)
def blocks (g : Graph V E) (s t : V) (x u : E → ℝ) :=
  univ.image (block g s t x u)
def forest (g : Graph V E) (s t : V) (x u : E → ℝ) (T : Finset E) :=
  T \ Interblock g s t x u

@[simp] theorem block_mem : z ∈ block g s t x u v ↔ SameBlock g s t x u v z := by simp [block]

theorem block_self (g : Graph V E) (s t : V) (x u : E → ℝ) (v : V) :
    v ∈ block g s t x u v := block_mem.mpr fun _ _ _ => Iff.rfl

theorem block_in (g : Graph V E) (s t : V) (x u : E → ℝ) (v : V) :
    block g s t x u v ∈ blocks g s t x u := mem_image_of_mem _ (mem_univ _)

theorem block_eq (ha : A ∈ blocks g s t x u) (hv : v ∈ A) : A = block g s t x u v := by
  obtain ⟨k,_,rfl⟩ := mem_image.mp ha
  ext z
  simp only [block_mem] at hv ⊢
  exact ⟨fun h S hs ht => (hv S hs ht).symm.trans (h S hs ht),
    fun h S hs ht => (hv S hs ht).trans (h S hs ht)⟩

theorem block_nonempty (ha : A ∈ blocks g s t x u) : A.Nonempty := by
  obtain ⟨v,_,rfl⟩ := mem_image.mp ha
  exact ⟨v,block_self ..⟩

theorem block_same (ha : A ∈ blocks g s t x u) (hv : v ∈ A) (hz : z ∈ A) :
    SameBlock g s t x u v z := block_mem.mp ((block_eq ha hv) ▸ hz)

theorem blocks_disj (g : Graph V E) (s t : V) (x u : E → ℝ) :
    (↑(blocks g s t x u) : Set (Finset V)).PairwiseDisjoint (fun A => A) := by
  intro A ha B hb ne
  exact disjoint_left.mpr fun i x y => ne ((block_eq ha x).trans (block_eq hb y).symm)

theorem forest_in (he : v ∈ A) (ha : A ∈ blocks g s t x u)
    (hz : SameBlock g s t x u v z) : z ∈ A := by
  rw [block_eq ha he]; exact block_mem.mpr hz

theorem forest_internal {e : E} (h : e ∈ forest g s t x u T) : Internal g s t x u e :=
  of_not_not fun n => (mem_sdiff.mp h).2 (mem_filter.mpr ⟨mem_univ _,n⟩)

theorem block_sub (ha : A ∈ blocks g s t x u) (T : Finset E) :
    T ∩ inside g A ⊆ forest g s t x u T := by
  intro e he
  obtain ⟨te,ae⟩ := mem_inter.mp he
  obtain ⟨l,r⟩ := mem_inside.mp ae
  exact mem_sdiff.mpr ⟨te,fun m => (mem_filter.mp m).2 (block_same ha l r)⟩

theorem block_closed (ha : A ∈ blocks g s t x u)
    (hf : ∀ e ∈ F, Internal g s t x u e) : g.Closed F A := by
  intro e he
  have h := hf e he
  exact ⟨fun l => forest_in l ha h,fun r =>
    forest_in r ha (fun S k m => (h S k m).symm)⟩

theorem Setup.ends (D : Setup g s t x u c p) :
    Boundary g s t x u {s} ∧ Boundary g s t x u (univ \ {t}) := by
  have ne := D.hk.distinct
  have a := D.hk.deg s
  have b := D.hk.deg t
  simp at a b
  constructor
  · exact ⟨⟨by simp,by simp [ne.symm],by rw [a];norm_num⟩,D.witness.endcap D.hk (Or.inl rfl)⟩
  · have eq (y : E → ℝ) : cap g y (univ \ {t}) = cap g y {t} := by rw [cap,cut_complement];rfl
    exact ⟨⟨by simp [ne],by simp,by rw [eq,b];norm_num⟩,by rw [eq];exact D.witness.endcap D.hk (Or.inr rfl)⟩

theorem Setup.endblocks (D : Setup g s t x u c p) :
    block g s t x u s = {s} ∧ block g s t x u t = {t} := by
  constructor
  · apply Subset.antisymm
    · exact fun v hv => (block_mem.mp hv _ D.ends.1.1 D.ends.1.2).mp (mem_singleton_self _)
    · exact singleton_subset_iff.mpr (block_self ..)
  · apply Subset.antisymm
    · intro v hv
      have key := block_mem.mp hv _ D.ends.2.1 D.ends.2.2
      simpa using key
    · exact singleton_subset_iff.mpr (block_self ..)

structure Window (g : Graph V E) (s t : V) (x u : E → ℝ) (A L : Finset V) : Prop where
  mid : Middle g s t x u A L
  lo : Boundary g s t x u L
  hi : Boundary g s t x u (A ∪ L)

theorem Setup.chain (D : Setup g s t x u c p)
    (ha : Boundary g s t x u A) (hb : Boundary g s t x u B) : A ⊆ B ∨ B ⊆ A :=
  D.hk.narrow_chain ha.1 hb.1

theorem Setup.window (D : Setup g s t x u c p) (vs : v ≠ s) (vt : v ≠ t) :
    ∃ L, Window g s t x u (block g s t x u v) L := by
  let P := univ.filter fun S => Boundary g s t x u S ∧ v ∉ S
  let Q := univ.filter fun S => Boundary g s t x u S ∧ v ∈ S
  have pn : P.Nonempty := ⟨{s},mem_filter.mpr ⟨mem_univ _,D.ends.1,by simp [vs]⟩⟩
  have qn : Q.Nonempty := ⟨univ \ {t},mem_filter.mpr ⟨mem_univ _,D.ends.2,by simp [vt]⟩⟩
  obtain ⟨L,hl,largest⟩ := exists_max_image P Finset.card pn
  obtain ⟨R,hr,least⟩ := exists_min_image Q Finset.card qn
  obtain ⟨left,vl⟩ := (mem_filter.mp hl).2
  obtain ⟨right,vr⟩ := (mem_filter.mp hr).2
  have sub := (D.chain left right).resolve_right (fun k => vl (k vr))
  let A := block g s t x u v
  have eq : A = R \ L := by
    ext z
    rw [mem_sdiff]
    constructor
    · intro h
      have same := block_mem.mp h
      exact ⟨(same _ right.1 right.2).mp vr,fun k => vl ((same _ left.1 left.2).mpr k)⟩
    · rintro ⟨zr,zl⟩
      apply block_mem.mpr
      intro S ns cap
      have hs : Boundary g s t x u S := ⟨ns,cap⟩
      constructor
      · intro vv
        have hle := least S (mem_filter.mpr ⟨mem_univ _,hs,vv⟩)
        have ss : R ⊆ S := by
          rcases D.chain right hs with i|i
          · exact i
          · rw [eq_of_subset_of_card_le i hle]
        exact ss zr
      · intro zz
        by_contra vv
        have hle := largest S (mem_filter.mpr ⟨mem_univ _,hs,vv⟩)
        have ss : S ⊆ L := by
          rcases D.chain hs left with i|i
          · exact i
          · rw [eq_of_subset_of_card_le i hle]
        exact zl (ss zz)
  have top : A ∪ L = R := by rw [eq,sdiff_union_of_subset sub]
  have bound : Boundary g s t x u (A ∪ L) := by rw [top];exact right
  refine ⟨L,⟨⟨v,block_self ..⟩,left.1.1,bound.1.2.1,?_,left.2,bound.2,?_⟩,left,bound⟩
  · change Disjoint A L;rw [eq];exact disjoint_left.mpr fun _ a b => (mem_sdiff.mp a).2 b
  · intro i hi j hj
    exact block_same (block_in ..) hi hj

theorem Setup.cases (D : Setup g s t x u c p) (ha : A ∈ blocks g s t x u) :
    A = {s} ∨ A = {t} ∨ ∃ L, Window g s t x u A L := by
  obtain ⟨v,hv⟩ := block_nonempty ha
  rw [block_eq ha hv]
  by_cases vs : v = s
  · rw [vs];exact Or.inl D.endblocks.1
  by_cases vt : v = t
  · rw [vt];exact Or.inr (Or.inl D.endblocks.2)
  exact Or.inr (Or.inr (D.window vs vt))

theorem Setup.tree_law (D : Setup g s t x u c p) :
    ∃ l : Law (Finset E), (∀ i, l.pr (fun T => i ∈ T) = x i) ∧
      ∀ T, 0 < l.w T → Candidate g (blocks g s t x u) T := by
  apply D.hk.trees (blocks_disj ..)
  intro A ha
  have hn := mass_nonneg D.hk.nn (inside g A)
  rcases D.cases ha with e|e|⟨L,m⟩
  · subst A;rw [card_singleton,Nat.cast_one];linarith
  · subst A;rw [card_singleton,Nat.cast_one];linarith
  · have low := (m.mid.balance D.hk D.witness).2.2.2
    unfold slack at low;linarith

end PathTSP
