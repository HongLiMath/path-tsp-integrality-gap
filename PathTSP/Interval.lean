import PathTSP.Assembly
open Finset
open scoped Classical
noncomputable section
namespace PathTSP.DP
variable {V E : Type} [Fintype V] [Fintype E] {g : Graph V E}
    {s t : V} {x u c : E → ℝ} {F T J : Finset E} {M : Finset (Finset V)}
    {A B L : Finset V}

variable {p : E → ℕ} {v z : V}

variable {R U S : Finset V} {α β γ K W : Finset E} {h : ℝ}


def Border (g : Graph V E) (s t : V) (x u : E → ℝ) (A : Finset V) :=
  A = ∅ ∨ A = univ ∨ Boundary g s t x u A

structure Interval (g : Graph V E) (s t : V) (x u : E → ℝ) (L R : Finset V) : Prop where
  left : Border g s t x u L
  right : Border g s t x u R
  sub : L ⊂ R

def Between (g : Graph V E) (s t : V) (x u : E → ℝ) (L R A : Finset V) :=
  Boundary g s t x u A ∧ L ⊂ A ∧ A ⊂ R

theorem Border.closed (h : Border g s t x u A) (m : SameBlock g s t x u v z) :
    v ∈ A ↔ z ∈ A := by
  rcases h with rfl|rfl|b
  · simp
  · simp
  · exact m _ b.1 b.2

theorem Border.all (h : Border g s t x u A) (hb : B ∈ blocks g s t x u)
    (hv : v ∈ B) (va : v ∈ A) : B ⊆ A :=
  fun _ hz => (h.closed (block_same hb hv hz)).mp va

theorem Interval.split (m : Interval g s t x u L R) (b : Between g s t x u L R A) :
    Interval g s t x u L A ∧ Interval g s t x u A R :=
  ⟨⟨m.left,Or.inr (Or.inr b.1),b.2.1⟩,⟨Or.inr (Or.inr b.1),m.right,b.2.2⟩⟩

theorem Interval.leaf (m : Interval g s t x u L R) (D : Setup g s t x u c p)
    (leaf : ¬ ∃ A, Between g s t x u L R A) : R \ L ∈ blocks g s t x u := by
  obtain ⟨v,hv,vl⟩ := not_subset.mp m.sub.2
  have all (A) (ha : Boundary g s t x u A) : R ⊆ A ∨ A ⊆ L := by
    by_contra! no
    have la : L ⊆ A := by
      rcases m.left with h|h|h
      · simp [h]
      · exact False.elim (no.2 (by simp [h]))
      · exact (D.chain h ha).resolve_right no.2
    have ar : A ⊆ R := by
      rcases m.right with h|h|h
      · exact False.elim (no.1 (by simp [h]))
      · simp [h]
      · exact (D.chain ha h).resolve_right no.1
    exact leaf ⟨A,ha,⟨la,no.2⟩,⟨ar,no.1⟩⟩
  have eq : R \ L = block g s t x u v := by
    ext z
    rw [mem_sdiff,block_mem]
    constructor
    · rintro ⟨hz,zl⟩ A a b
      rcases all A ⟨a,b⟩ with l|r
      · exact iff_of_true (l hv) (l hz)
      · exact iff_of_false (fun x => vl (r x)) (fun y => zl (r y))
    · intro k
      exact ⟨(m.right.closed k).mp hv,fun x => vl ((m.left.closed k).mpr x)⟩
  rw [eq]
  exact block_in ..

def Cell (g : Graph V E) (s t : V) (x u : E → ℝ) (Q L R : Finset V)
    (α β J : Finset E) : Prop :=
  J ∩ cut g L = α ∧ J ∩ cut g R = β ∧
  (∀ S, Between g s t x u L R S → (J ∩ cut g S).card = 1) ∧
  ∀ S ⊆ R \ L, (J ∩ cut g S).card % 2 = (Q ∩ S).card % 2

variable {Q : Finset V}

theorem between_top (A : Finset V) : Between g s t x u ∅ univ A ↔ Boundary g s t x u A := by
  refine ⟨And.left,fun b => ⟨b,⟨empty_subset _,?_⟩,⟨subset_univ _,?_⟩⟩⟩
  · exact fun inc => (not_mem_empty _ (inc b.1.1))
  · exact fun inc => b.1.2.1 (inc (mem_univ t))

theorem top_cell (spec : ∀ J, Corrects g s t F J ↔ IsJoin g Q J) :
    Cell g s t x u Q ∅ univ ∅ ∅ J ↔ Admissible g s t x u F J := by
  have z : cut g ∅ = ∅ := by ext;simp
  have o : cut g univ = ∅ := by ext;simp
  simp only [Cell,z,o,inter_empty,true_and,between_top,sdiff_empty,subset_univ,forall_true_left]
  exact ⟨fun h => ⟨(spec J).mpr h.2,h.1⟩,fun h => ⟨h.unique,(spec J).mp h.par⟩⟩

theorem Cell.restrict (a : Cell g s t x u Q L R α β J) (b : Between g s t x u L R A) :
    Cell g s t x u Q L A α (J ∩ cut g A) J ∧
    Cell g s t x u Q A R (J ∩ cut g A) β J := by
  obtain ⟨h1,h2,h3,h4⟩ := a
  obtain ⟨_,la,ar⟩ := b
  refine ⟨⟨h1,rfl,?_,?_⟩,⟨rfl,h2,?_,?_⟩⟩
  · rintro S ⟨u,v,w⟩;exact h3 _ ⟨u,v,w.trans ar⟩
  · exact fun S sub => h4 _ (sub.trans (sdiff_subset_sdiff ar.1 (Subset.refl _)))
  · rintro S ⟨u,v,w⟩;exact h3 _ ⟨u,la.trans v,w⟩
  · exact fun S sub => h4 _ (sub.trans (sdiff_subset_sdiff (Subset.refl _) la.1))

theorem Cell.merge (D : Setup g s t x u c p) (b : Between g s t x u L R A)
    (l : Cell g s t x u Q L A α γ J) (r : Cell g s t x u Q A R γ β K)
    (one : γ.card = 1) : Cell g s t x u Q L R α β (seam g A (J,K)) := by
  let U := seam g A (J,K)
  have same : (J,K).1 ∩ cut g A = (J,K).2 ∩ cut g A := l.2.1.trans r.1.symm
  obtain ⟨ll,rr⟩ := seam_compat same
  have right (S : Finset V) (ha : A ⊆ S) : U ∩ cut g S = K ∩ cut g S := by
    rw [← cut_complement g S]
    exact rr _ (sdiff_subset_sdiff (Subset.refl _) ha)
  refine ⟨(ll _ b.2.1.1).trans l.1,(right _ b.2.2.1).trans r.2.1,?_,?_⟩
  · rintro S ⟨bd,ls,sr⟩
    by_cases h : S = A
    · subst S;rw [ll _ (Subset.refl _),show (J,K).1 = J from rfl,l.2.1,one]
    rcases D.chain bd b.1 with k|k
    · rw [ll _ k]
      exact l.2.2.1 _ ⟨bd,ls,⟨k,fun a => h (Subset.antisymm k a)⟩⟩
    · exact (congrArg Finset.card (right _ k)).trans
        (r.2.2.1 _ ⟨bd,⟨k,fun a => h (Subset.antisymm a k)⟩,sr⟩)
  · intro S sub
    have a : S ∩ A ⊆ A \ L := fun _ h =>
      mem_sdiff.mpr ⟨(mem_inter.mp h).2,(mem_sdiff.mp (sub (mem_inter.mp h).1)).2⟩
    have k : S \ A ⊆ R \ A := sdiff_subset_sdiff (sub.trans sdiff_subset) (Subset.refl _)
    have m : S \ A ⊆ univ \ A := sdiff_subset_sdiff (subset_univ _) (Subset.refl _)
    have e := Net.parity_cut_split (Net.mk g.src g.dst) A S U
    simp only [cut_net] at e
    rw [show U = seam g A (J,K) from rfl,ll _ inter_subset_right,rr _ m] at e
    rw [e,Nat.add_mod]
    change (((J ∩ cut g (S ∩ A)).card % 2 + (K ∩ cut g (S \ A)).card % 2) % 2) = _
    rw [l.2.2.2 _ a,r.2.2.2 _ k,← Nat.add_mod,← card_union_of_disjoint (show
      Disjoint (Q ∩ (S ∩ A)) (Q ∩ (S \ A)) from
        disjoint_left.mpr fun _ j k => (mem_sdiff.mp (mem_inter.mp k).2).2
          (mem_inter.mp (mem_inter.mp j).2).2)]
    have eq : Q ∩ (S ∩ A) ∪ Q ∩ (S \ A) = Q ∩ S := by
      ext; simp only [mem_inter,mem_union,mem_sdiff];tauto
    rw [eq]

end PathTSP.DP
