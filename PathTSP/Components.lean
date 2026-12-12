import PathTSP.Grid
open Finset
open scoped Classical
noncomputable section
namespace PathTSP
namespace Graph
variable {V E : Type} [Fintype V] (g : Graph V E)

def Closed (S : Finset E) (U : Finset V) : Prop :=
  ∀ e ∈ S, (g.src e ∈ U ↔ g.dst e ∈ U)

def Linked (S : Finset E) (a b : V) : Prop :=
  ∀ U, g.Closed S U → (a ∈ U ↔ b ∈ U)

def part (S : Finset E) (v : V) : Finset V :=
  univ.filter (g.Linked S v)
def parts (S : Finset E) := univ.image (g.part S)
def count (S : Finset E) := (g.parts S).card

variable {g} {S T : Finset E} {a b d : V}

theorem Linked.refl (g : Graph V E) (S : Finset E) (a : V) : g.Linked S a a :=
  fun _ _ => Iff.rfl
theorem Linked.symm (h : g.Linked S a b) : g.Linked S b a :=
  fun U hu => (h U hu).symm
theorem Linked.trans (h : g.Linked S a b) (h' : g.Linked S b d) :
    g.Linked S a d := fun U hu => (h U hu).trans (h' U hu)
theorem Linked.mono (h : g.Linked S a b) (st : S ⊆ T) : g.Linked T a b :=
  fun U hu => h U (fun _ he => hu _ (st he))
theorem edge (g : Graph V E) {S : Finset E} {e : E} (he : e ∈ S) :
    g.Linked S (g.src e) (g.dst e) := fun _ hu => hu e he
@[simp] theorem part_mem : b ∈ g.part S a ↔ g.Linked S a b := by simp [part]
theorem part_eq : g.part S a = g.part S b ↔ g.Linked S a b := by
  constructor
  · intro h
    have h' : b ∈ g.part S b := part_mem.mpr (Linked.refl _ _ _)
    exact part_mem.mp (h.symm ▸ h')
  · intro h
    ext z
    simp only [part_mem]
    exact ⟨fun q => h.symm.trans q, fun q => h.trans q⟩
theorem mem_parts (g : Graph V E) (S : Finset E) (a : V) : g.part S a ∈ g.parts S :=
  mem_image_of_mem _ (mem_univ _)

def π (g : Graph V E) (S : Finset E) (a : V) : ↥(g.parts S) :=
  ⟨g.part S a,g.mem_parts S a⟩

theorem π_surj (g : Graph V E) (S : Finset E) : Function.Surjective (g.π S) := by
  intro A
  obtain ⟨a,_,h⟩ := mem_image.mp A.2
  exact ⟨a, Subtype.ext h⟩

theorem π_eq : g.π S a = g.π S b ↔ g.Linked S a b := by
  rw [Subtype.ext_iff]; exact part_eq

theorem count_pos (g : Graph V E) [Nonempty V] (S : Finset E) : 0 < g.count S := by
  obtain ⟨a⟩ := ‹Nonempty V›
  exact card_pos.mpr ⟨_,g.mem_parts S a⟩

theorem count_le (g : Graph V E) (S : Finset E) : g.count S ≤ Fintype.card V :=
  by simpa only [card_univ] using (card_image_le (s := (univ : Finset V)) (f := g.part S))

theorem one_of_linked (g : Graph V E) [Nonempty V] (S : Finset E)
    (h : ∀ u v, g.Linked S u v) : g.count S = 1 := by
  obtain ⟨v⟩ := ‹Nonempty V›
  apply card_eq_one.mpr
  refine ⟨g.part S v,?_⟩
  ext z
  rw [mem_singleton]
  constructor
  · intro hz
    obtain ⟨w,_,rfl⟩ := mem_image.mp hz
    exact part_eq.mpr (h w v)
  · intro he; rw [he]; exact g.mem_parts S v

theorem linked_of_one (h : g.count S = 1) (u v : V) : g.Linked S u v := by
  obtain ⟨B,hB⟩ := card_eq_one.mp h
  have h1 := g.mem_parts S u
  have h2 := g.mem_parts S v
  rw [hB,mem_singleton] at h1 h2
  exact part_eq.mp (h1.trans h2.symm)

theorem count_congr (g : Graph V E) (S T : Finset E)
    (a : ∀ e ∈ S, g.Linked T (g.src e) (g.dst e))
    (b : ∀ e ∈ T, g.Linked S (g.src e) (g.dst e)) :
    g.count S = g.count T := by
  have eq : g.part S = g.part T := by
    funext v
    ext w
    simp only [part_mem]
    exact ⟨fun h U hu => h U (fun e he => a e he U hu),
      fun h U hu => h U (fun e he => b e he U hu)⟩
  unfold count parts
  rw [eq]

theorem count_union_redundant (g : Graph V E) {B : Finset E}
    (h : ∀ e ∈ B, g.Linked S (g.src e) (g.dst e)) :
    g.count (S ∪ B) = g.count S := by
  apply g.count_congr
  · intro e he
    exact (mem_union.mp he).elim (fun h => g.edge h) (h e)
  · exact fun e he => g.edge (mem_union_left _ he)

theorem part_closed (g : Graph V E) (S : Finset E) (a : V) : g.Closed S (g.part S a) := by
  intro e he
  simp only [part_mem]
  exact ⟨fun h => h.trans (g.edge he),fun h => h.trans (g.edge he).symm⟩

theorem count_insert (g : Graph V E) (S : Finset E) (e : E) :
    g.count S ≤ g.count (insert e S) + 1 := by
  let T := insert e S
  let z := g.part S (g.src e)
  let w := g.part S (g.dst e)
  let f := fun B : Finset V => if B = z ∪ w then w else B
  have inc : g.parts S ⊆ insert z ((g.parts T).image f) := by
    intro B hB
    obtain ⟨v,_,rfl⟩ := mem_image.mp hB
    by_cases hz : g.part S v = z
    · exact mem_insert.mpr (Or.inl hz)
    refine mem_insert.mpr (Or.inr (mem_image.mpr ⟨_,g.mem_parts T v,?_⟩))
    by_cases hw : g.part S v = w
    · have clos : g.Closed T (z ∪ w) := by
        intro i hi
        rcases mem_insert.mp hi with rfl | h
        · simp only [mem_union]
          exact iff_of_true (Or.inl (part_mem.mpr (Linked.refl _ _ _)))
            (Or.inr (part_mem.mpr (Linked.refl _ _ _)))
        · simp only [mem_union]
          exact or_congr (g.part_closed _ _ _ h) (g.part_closed _ _ _ h)
      have zv := part_eq.mp hw
      have eq : g.part T v = z ∪ w := by
        ext b
        rw [part_mem]
        constructor
        · intro hc
          exact (hc _ clos).mp (mem_union_right _ (part_mem.mpr zv.symm))
        · intro hb
          have vt : g.Linked T v (g.dst e) := zv.mono (subset_insert ..)
          rcases mem_union.mp hb with h | h
          · exact (vt.trans (g.edge (mem_insert_self e S)).symm).trans
              ((part_mem.mp h).mono (subset_insert ..))
          · exact vt.trans ((part_mem.mp h).mono (subset_insert ..))
      simp [f,eq,hw]
    · have na : g.src e ∉ g.part S v := fun h => hz (part_eq.mpr (part_mem.mp h))
      have nb : g.dst e ∉ g.part S v := fun h => hw (part_eq.mpr (part_mem.mp h))
      have clos : g.Closed T (g.part S v) := by
        intro i hi
        rcases mem_insert.mp hi with rfl | h
        · exact iff_of_false na nb
        · exact g.part_closed S v i h
      have eq : g.part T v = g.part S v := by
        ext b
        rw [part_mem]
        exact ⟨fun hc => (hc _ clos).mp (part_mem.mpr (Linked.refl _ _ _)),
          fun hb => (part_mem.mp hb).mono (subset_insert ..)⟩
      have ne : g.part S v ≠ z ∪ w := fun he =>
        na (he.symm ▸ mem_union_left _ (show g.src e ∈ z from part_mem.mpr (Linked.refl _ _ _)))
      simp [f,eq,ne]
  exact (card_le_card inc).trans ((card_insert_le _ _).trans
    (Nat.add_le_add_right card_image_le _))

theorem count_extend (g : Graph V E) (S B : Finset E) :
    g.count S ≤ g.count (S ∪ B) + B.card := by
  induction B using Finset.induction_on with
  | empty => simp
  | @insert e B hn ih =>
    rw [card_insert_of_not_mem hn,union_insert]
    have := g.count_insert (S ∪ B) e
    omega
end Graph

namespace Graph
variable {V E : Type} [Fintype V] [Fintype E] (g : Graph V E)

theorem count_drop (S : Finset E) (e : E)
    (sep : ¬g.Linked S (g.src e) (g.dst e)) :
    g.count (insert e S) + 1 = g.count S := by
  let T := insert e S
  let f : Finset V → Finset V :=
    fun B => univ.filter fun v => ∃ a ∈ B, g.Linked T a v
  have hp (v : V) : f (g.part S v) = g.part T v := by
    ext z
    simp only [f,mem_filter,mem_univ,true_and,part_mem]
    constructor
    · rintro ⟨u,hu,hz⟩
      exact (hu.mono (subset_insert ..)).trans hz
    · exact fun h => ⟨v,Linked.refl _ _ _,h⟩
  have img : (g.parts S).image f = g.parts T := by
    unfold parts
    rw [image_image]
    exact image_congr fun v _ => hp v
  have n : ¬ Set.InjOn f ↑(g.parts S) := by
    intro inj
    have eq : g.part T (g.src e) = g.part T (g.dst e) :=
      part_eq.mpr (g.edge (mem_insert_self e S))
    have eq' := inj (g.mem_parts S (g.src e)) (g.mem_parts S (g.dst e))
      (by rw [hp,hp,eq])
    exact sep (part_eq.mp eq')
  have lt : g.count T < g.count S := by
    unfold count
    rw [← img]
    exact lt_of_le_of_ne card_image_le fun eq => n (card_image_iff.mp eq)
  have hi := g.count_insert S e
  exact le_antisymm lt hi

def Complete (g : Graph V E) : Prop :=
  ∀ v w, v ≠ w → ∃ e, (g.src e = v ∧ g.dst e = w) ∨ (g.dst e = v ∧ g.src e = w)

def cheap (c : E → ℝ) (h : ℝ) := univ.filter fun e => c e < h

/-- The recursion adds the cheapest edge joining different current components. -/
theorem reconnect [Nonempty V] (comp : g.Complete) (c : E → ℝ) (S : Finset E) :
    ∃ B : Finset E, g.count (S ∪ B) = 1 ∧ Disjoint S B ∧
      ∀ h, (B.filter fun e => h ≤ c e).card + 1 = g.count (S ∪ cheap c h) := by
  suffices aux : ∀ n : ℕ, ∀ A : Finset E, g.count A ≤ n →
      ∃ B : Finset E, g.count (A ∪ B) = 1 ∧ Disjoint A B ∧
        ∀ h, (B.filter fun e => h ≤ c e).card + 1 = g.count (A ∪ cheap c h) from
    aux _ S le_rfl
  intro n
  induction n with
  | zero => intro A hn; have := g.count_pos A; omega
  | succ n ih =>
    intro A hn
    by_cases ha : g.count A = 1
    · refine ⟨∅, by simpa using ha, by simp, ?_⟩
      intro h
      rw [g.count_union_redundant (fun e _ => linked_of_one ha _ _),ha]
      simp
    let F := univ.filter fun e => ¬g.Linked A (g.src e) (g.dst e)
    have ne : F.Nonempty := by
      by_contra h
      apply ha
      apply g.one_of_linked
      intro a b
      by_cases eq : a = b
      · subst b; exact Linked.refl _ _ _
      obtain ⟨e,he⟩ := comp a b eq
      have he' : g.Linked A (g.src e) (g.dst e) := by
        by_contra hy
        exact h ⟨e,mem_filter.mpr ⟨mem_univ _,hy⟩⟩
      rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact he'
      · exact he'.symm
    obtain ⟨e,he,hm⟩ := exists_min_image F c ne
    have sep := (mem_filter.mp he).2
    have drop := g.count_drop A e sep
    obtain ⟨B,hb,db,eq⟩ := ih (insert e A) (by omega)
    have hn : e ∉ B := fun h => disjoint_left.mp db (mem_insert_self _ _) h
    have heA : e ∉ A := fun h => sep (g.edge h)
    refine ⟨insert e B,?_,?_,?_⟩
    · rwa [union_insert, ← insert_union]
    · refine disjoint_left.mpr ?_
      intro i hi hi'
      rcases mem_insert.mp hi' with rfl | mem
      · exact heA hi
      · exact disjoint_left.mp db (mem_insert_of_mem hi) mem
    intro h
    have e1 := eq h
    rw [filter_insert]
    by_cases small : c e < h
    · have eq2 : insert e A ∪ cheap c h = A ∪ cheap c h := by
        rw [insert_union,insert_eq_of_mem (mem_union_right A (show e ∈ cheap c h from mem_filter.mpr ⟨mem_univ e,small⟩))]
      rw [eq2] at e1
      rw [if_neg (not_le_of_gt small)]
      exact e1
    · have covered (i : E) (hi : i ∈ cheap c h) : g.Linked A (g.src i) (g.dst i) := by
        apply Classical.byContradiction
        intro hno
        have ifs : i ∈ F := mem_filter.mpr ⟨mem_univ i,hno⟩
        exact small (lt_of_le_of_lt (hm i ifs) (mem_filter.mp hi).2)
      rw [g.count_union_redundant (fun i hi => (covered i hi).mono (subset_insert e A))] at e1
      rw [if_pos (le_of_not_gt small),card_insert_of_not_mem
        (fun h' => hn (mem_filter.mp h').1), g.count_union_redundant covered]
      omega

theorem reconnect_price [Nonempty V] (comp : g.Complete)
    {c : E → ℝ} (d : Grid E c) (S : Finset E) :
    ∃ B, g.count (S ∪ B) = 1 ∧ Disjoint S B ∧
      mass c B = d.integral (fun h => (g.count (S ∪ cheap c h) : ℝ) - 1) := by
  obtain ⟨B,hb,hd,he⟩ := g.reconnect comp c S
  refine ⟨B,hb,hd,?_⟩
  rw [← d.count]
  congr 1
  funext h
  rw [← he h]
  push_cast
  ring
end Graph

end PathTSP
