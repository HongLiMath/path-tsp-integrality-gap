import PathTSP.Ends
open Finset
open scoped Classical
noncomputable section
namespace PathTSP
variable {E G V : Type}

/-- Removing the latest edge exposes a cut of its two contracted endpoints.
The statement allows any distinguished root and never assigns an edge to it. -/
theorem assign_by_cuts (l r : E → G) (p : E → ℕ) (hp : Function.Injective p)
    (B : Finset E)
    (hw : ∀ e ∈ B, ∃ P : G → Prop, ¬ (P (l e) ↔ P (r e)) ∧
      ∀ f ∈ B, p f < p e → (P (l f) ↔ P (r f))) (root : G) :
    ∃ child : E → G, (∀ e ∈ B, (child e = l e ∨ child e = r e) ∧ child e ≠ root)
      ∧ Set.InjOn child ↑B := by
  induction B using Finset.strongInductionOn generalizing root with
  | _ B ih =>
    by_cases hb : B.Nonempty
    · obtain ⟨m,hm,hmax⟩ := exists_max_image B p hb
      obtain ⟨P,hcross,hsame⟩ := hw m hm
      let L : G → Prop := fun v => (P v ↔ P root)
      have hL : L root := Iff.rfl
      obtain ⟨z,hz,hout⟩ : ∃ z, (z = l m ∨ z = r m) ∧ ¬ L z := by
        by_cases h : L (l m)
        · exact ⟨r m,Or.inr rfl,fun h' => hcross (Iff.trans h (Iff.symm h'))⟩
        · exact ⟨l m,Or.inl rfl,h⟩
      have same (e : E) (he : e ∈ B) (hne : e ≠ m) : L (l e) ↔ L (r e) := by
        have hlt := lt_of_le_of_ne (hmax e he) (fun h => hne (hp h))
        unfold L
        rw [hsame e he hlt]
      let X := (B.erase m).filter fun e => L (l e)
      let Y := (B.erase m).filter fun e => ¬ L (l e)
      have recSub (S : Finset E) (inc : S ⊆ B.erase m) (a : G) :
          ∃ f : E → G, (∀ e ∈ S, (f e = l e ∨ f e = r e) ∧ f e ≠ a)
            ∧ Set.InjOn f ↑S := by
        apply ih S (Finset.ssubset_of_subset_of_ssubset inc (erase_ssubset hm)) _ a
        have sb := inc.trans (erase_subset m B)
        intro e he
        obtain ⟨Q,hQ,hq⟩ := hw e (sb he)
        exact ⟨Q,hQ,fun i hi => hq i (sb hi)⟩
      obtain ⟨a,ha,ia⟩ := recSub X (filter_subset ..) root
      obtain ⟨b,db,ib⟩ := recSub Y (filter_subset ..) z
      let f : E → G := fun e => if e = m then z else if L (l e) then a e else b e
      have fm : f m = z := by simp [f]
      have basic (e : E) (he : e ∈ B) (hne : e ≠ m) :
          (f e = l e ∨ f e = r e) ∧ f e ≠ root ∧ f e ≠ z ∧ (L (f e) ↔ L (l e)) := by
        have hs := same e he hne
        have mem := mem_erase.mpr ⟨hne,he⟩
        by_cases hy : L (l e)
        · have hd := ha e (mem_filter.mpr ⟨mem,hy⟩)
          have q : L (a e) := hd.1.elim (fun eq => eq.symm ▸ hy) (fun eq => eq.symm ▸ hs.mp hy)
          simp only [f, if_neg hne, if_pos hy]
          exact ⟨hd.1,hd.2,fun eq => hout (eq ▸ q),iff_of_true q hy⟩
        · have hd := db e (mem_filter.mpr ⟨mem,hy⟩)
          have q : ¬ L (b e) := by
            rcases hd.1 with eq | eq
            · rw [eq]; exact hy
            · rw [eq]; exact hs.not.mp hy
          simp only [f, if_neg hne, if_neg hy]
          exact ⟨hd.1,fun eq => q (eq.symm ▸ hL),hd.2,iff_of_false q hy⟩
      refine ⟨f,?_,?_⟩
      · intro e he
        by_cases hn : e = m
        · subst e
          rw [fm]
          exact ⟨hz,fun eq => hout (eq.symm ▸ hL)⟩
        · exact ⟨(basic e he hn).1,(basic e he hn).2.1⟩
      · intro i hi j hj eq
        by_cases im : i = m
        · by_contra ij
          have hn : j ≠ m := fun h => ij (im.trans h.symm)
          exact (basic j hj hn).2.2.1 (eq.symm.trans (by rw [im,fm]))
        by_cases jm : j = m
        · exact False.elim ((basic i hi im).2.2.1 (eq.trans (by rw [jm,fm])))
        have heq : L (l i) ↔ L (l j) := by
          rw [← (basic i hi im).2.2.2,← (basic j hj jm).2.2.2,eq]
        by_cases hl : L (l i)
        · have hr := heq.mp hl
          exact ia (show i ∈ X from mem_filter.mpr ⟨mem_erase.mpr ⟨im,hi⟩,hl⟩)
            (show j ∈ X from mem_filter.mpr ⟨mem_erase.mpr ⟨jm,hj⟩,hr⟩)
            (by simpa [f,im,jm,hl,hr] using eq)
        · have hr := heq.not.mp hl
          exact ib (show i ∈ Y from mem_filter.mpr ⟨mem_erase.mpr ⟨im,hi⟩,hl⟩)
            (show j ∈ Y from mem_filter.mpr ⟨mem_erase.mpr ⟨jm,hj⟩,hr⟩)
            (by simpa [f,im,jm,hl,hr] using eq)
    · rw [not_nonempty_iff_eq_empty.mp hb]
      exact ⟨fun _ => root, by simp, by simp⟩

variable [Fintype E] [Fintype V]
def Big (c u : E → ℝ) (h : ℝ) : Finset E :=
  univ.filter fun e => h ≤ c e ∧ 0 < u e

/-- The partition need only respect two sorts of elementary steps:
cheap edges, and moves within a block of tight narrow cuts. -/
def SameBlock (g : Graph V E) (s t : V) (x u : E → ℝ) (v w : V) : Prop :=
  ∀ S, Narrow g s t x S → cap g (x+u) S = 2 → (v ∈ S ↔ w ∈ S)

def GroupStep (g : Graph V E) (s t : V) (x u c : E → ℝ) (h : ℝ) (v w : V) : Prop :=
  SameBlock g s t x u v w ∨
  ∃ e, c e < h ∧ ((g.src e = v ∧ g.dst e = w) ∨ (g.src e = w ∧ g.dst e = v))

theorem Witnessed.orient {g : Graph V E} {s t : V} {x u : E → ℝ} {p : E → ℕ}
    (hw : Witnessed g s t x u p) (hp : Function.Injective p)
    (c : E → ℝ) (cp : ∀ i j, p i ≤ p j → c i ≤ c j) (h : ℝ)
    (π : V → G)
    (link : ∀ v w, π v = π w → Relation.ReflTransGen (GroupStep g s t x u c h) v w) :
    ∃ child : E → G, (∀ e ∈ Big c u h,
      (child e = π (g.src e) ∨ child e = π (g.dst e)) ∧ child e ≠ π s)
      ∧ Set.InjOn child ↑(Big c u h) := by
  apply assign_by_cuts (π ∘ g.src) (π ∘ g.dst) p hp
  intro e he
  obtain ⟨hh,hu⟩ := (mem_filter.mp he).2
  obtain ⟨S,hs,hcross,ht,ho⟩ := hw.2.2 e hu
  have same : ∀ v w, GroupStep g s t x u c h v w → (v ∈ S ↔ w ∈ S) := by
    rintro v w (hb | ⟨f, hf, hEq⟩)
    · exact hb S hs ht
    have neq : f ∉ cut g S := fun hm => (not_lt_of_ge (hh.trans (cp e f (ho f hm)))) hf
    have heq := not_not.mp (fun hn => neq (mem_cut.mpr hn))
    rcases hEq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact heq
    · exact heq.symm
  let P := fun z => ∃ v ∈ S, π v = z
  have equiv (w : V) : P (π w) ↔ w ∈ S := by
    constructor
    · rintro ⟨v,hv,eq⟩
      have path := link v w eq
      clear eq
      induction path with
      | refl => exact hv
      | tail _ hs ih => exact (same _ _ hs).mp ih
    · exact fun hv => ⟨w,hv,rfl⟩
  refine ⟨P,?_,?_⟩
  · simpa only [Function.comp_apply,equiv] using
      (show ¬(g.src e ∈ S ↔ g.dst e ∈ S) from mem_cut.mp hcross)
  · intro f _ hf
    simp only [Function.comp_apply,equiv]
    exact not_not.mp fun hn => (not_le_of_gt hf) (ho f (mem_cut.mpr hn))

theorem assignment_budget [Fintype G] {B : Finset E} (u : E → ℝ)
    (r : G) (q : G → ℝ) (nq : ∀ i, 0 ≤ q i) (hr : 1 ≤ q r)
    (child : E → G) (inj : Set.InjOn child ↑B) (off : ∀ e ∈ B, child e ≠ r)
    (pays : ∀ e ∈ B, u e ≤ 2 * q (child e)) :
    1 + mass u B / 2 ≤ ∑ i, q i := by
  have hne : r ∉ B.image child := by
    rintro h
    obtain ⟨e,he,eq⟩ := mem_image.mp h
    exact off e he eq
  have sub : ∑ i ∈ insert r (B.image child), q i ≤ ∑ i, q i :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; apply nq)
  rw [sum_insert hne, sum_image inj] at sub
  have b := sum_le_sum pays
  rw [← mul_sum] at b
  unfold mass
  linarith

end PathTSP
