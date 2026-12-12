import PathTSP.Descent
open Finset
open scoped Classical
noncomputable section
namespace PathTSP
variable {V E : Type} [Fintype V] [Fintype E] {g : Graph V E}
    {s t : V} {x u c : E → ℝ} {F T J : Finset E} {M : Finset (Finset V)}
    {A B L : Finset V}

variable {p : E → ℕ} {v z : V}


def Visited (g : Graph V E) (s t : V) (x u : E → ℝ) (A : Finset V) (J : Finset E) :=
  s ∈ A ∨ t ∈ A ∨ ∃ e ∈ J, e ∈ Interblock g s t x u ∧ (g.src e ∈ A ∨ g.dst e ∈ A)

theorem Window.visited (m : Window g s t x u A L) (hit : Meets J (Entry g A L)) :
    Visited g s t x u A J := by
  obtain ⟨e,he,k⟩ := hit
  obtain ⟨inL,out⟩ := mem_sdiff.mp k
  refine Or.inr (Or.inr ⟨e,he,mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩)
  · exact fun h => mem_cut.mp inL (h L m.lo.1 m.lo.2)
  · simp only [mem_cut,mem_union] at out inL
    tauto

theorem Admissible.visited (k : Admissible g s t x u F J)
    (hf : ∀ e ∈ F, Internal g s t x u e) (m : Visited g s t x u A J) :
    ∃ v ∈ A, g.Linked (F ∪ J) v s := by
  rcases m with l|r|⟨e,he,hb,l|r⟩
  · exact ⟨_,l,Graph.Linked.refl _ _ _⟩
  · exact ⟨_,r,k.par.endpoints.symm⟩
  · exact ⟨_,l,(k.par.cross_connected hf k.unique he hb).1.symm⟩
  · exact ⟨_,r,(k.par.cross_connected hf k.unique he hb).2.symm⟩

variable {Ω : Type} [Fintype Ω]

theorem Setup.visit_lower (D : Setup g s t x u c p)
    (hf : ∀ e ∈ F, Internal g s t x u e) (ha : A ∈ blocks g s t x u)
    (l : Law Ω) (f : Ω → Finset E) (ok : ∀ i, Admissible g s t x u F (f i))
    (mg : ∀ e, 2 * l.pr (fun i => e ∈ f i) ≤ (x+u) e) :
    budget g s t x u A ≤ 2 * l.pr (fun i => Visited g s t x u A (f i)) := by
  rcases D.cases ha with rfl|rfl|⟨L,m⟩
  · simp [budget,Visited,Law.pr]
  · simp [budget,Visited,Law.pr]
  · rw [budget_mid m,← entry_pr l f (fun i => (ok i).par) hf mg m.lo m.hi m.mid.disj]
    exact mul_le_mul_of_nonneg_left (l.pr_le (fun _ _ hit => m.visited hit)) (by norm_num)

variable {h : ℝ} {P : Anchors g s t x u c h}

namespace Directions
variable (R : Directions P F)

def earned (J : Finset E) :=
  univ.filter fun i => i ∉ roots P F ∧ Meets J (cut g (g.part F (R.point i)))

def seen (P : Anchors g s t x u c h) (J : Finset E) :=
  univ.filter fun j => Visited g s t x u (P.pick j) J

def score (J : Finset E) : ℝ := (R.earned J).card + ((seen P J).card:ℝ)

theorem expected (D : Setup g s t x u c p) (hf : ∀ e ∈ F, Internal g s t x u e)
    (l : Law Ω) (f : Ω → Finset E) (ok : ∀ i, Admissible g s t x u F (f i))
    (mg : ∀ e, 2 * l.pr (fun i => e ∈ f i) ≤ (x+u) e)
    (hit : ∀ v, 1 ≤ 2 * l.pr (fun i => Meets (f i) (cut g (g.part F v)))) :
    before g c F h - (roots P F).card + ∑ j, budget g s t x u (P.pick j) ≤
      2 * l.avg (fun i => R.score (f i)) := by
  have cert := l.certified (roots P F) (fun i => R.earned (f i))
    (fun j => budget g s t x u (P.pick j)) (fun i => seen P (f i))
    (by
      intro j nj
      exact (hit (R.point j)).trans (mul_le_mul_of_nonneg_left
        (l.pr_le (fun i _ h => mem_filter.mpr ⟨mem_univ _,nj,h⟩)) (by norm_num)))
    (by
      intro j
      exact (D.visit_lower hf (P.inB j) l f ok mg).trans (mul_le_mul_of_nonneg_left
        (l.pr_le (fun i _ h => mem_filter.mpr ⟨mem_univ _,h⟩)) (by norm_num)))
  rw [Fintype.card_coe] at cert
  exact cert

theorem root_cost (P : Anchors g s t x u c h) (ht : Candidate g (blocks g s t x u) T)
    (hf : ∀ e ∈ F, Internal g s t x u e)
    (inc : ∀ A ∈ blocks g s t x u, T ∩ inside g A ⊆ F) :
    ((roots P F).card:ℝ) ≤ ∑ j, k g T (P.pick j) := by
  let G := label g s t x u c F h
  have one (j) : ((roots P F).filter (fun i => G i = j)).card ≤ (g.touches F (P.pick j)).card := by
    have sub : (roots P F).filter (fun i => G i = j) ⊆ (P.pick j).image (node g F c h) := by
      intro i hi
      obtain ⟨m,e⟩ := mem_filter.mp hi
      obtain ⟨b,v,hv,rfl⟩ := root_mem.mp m
      unfold G at e
      rw [label_node hf,P.own b v hv] at e
      subst b;exact mem_image_of_mem _ hv
    exact (card_le_card sub).trans (image_le_of_rel (P.pick j) (g.part F) (node g F c h)
      fun a b e => Graph.π_eq.mpr ((Graph.part_eq.mp e).mono subset_union_left))
  have lo := sum_le_sum (s := univ) (fun j _ => one j)
  rw [← card_eq_sum_card_fiberwise (s := roots P F) (t := univ) (f := G)
    (fun _ _ => mem_univ _)] at lo
  have lr : ((roots P F).card:ℝ) ≤ ∑ j, ((g.touches F (P.pick j)).card : ℝ) := by exact_mod_cast lo
  exact lr.trans (sum_le_sum fun j _ => ht.k_bound _ (inc _ (P.inB j)))

theorem certificate (D : Setup g s t x u c p) (ht : Candidate g (blocks g s t x u) T)
    (hf : ∀ e ∈ F, Internal g s t x u e)
    (inc : ∀ A ∈ blocks g s t x u, T ∩ inside g A ⊆ F)
    (l : Law Ω) (f : Ω → Finset E) (ok : ∀ i, Admissible g s t x u F (f i))
    (mg : ∀ e, 2 * l.pr (fun i => e ∈ f i) ≤ (x+u) e)
    (hit : ∀ v, 1 ≤ 2 * l.pr (fun i => Meets (f i) (cut g (g.part F v)))) :
    before g c F h - (∑ A ∈ P.set, (k g T A - budget g s t x u A)) ≤
      2 * l.avg (fun i => R.score (f i)) := by
  rw [P.sum,sum_sub_distrib]
  linarith [root_cost P ht hf inc,R.expected D hf l f ok mg hit]

end Directions
end PathTSP
