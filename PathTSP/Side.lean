import PathTSP.Network
import Mathlib.Data.Fintype.Sum
open Finset
open scoped Classical
noncomputable section
namespace PathTSP.Net

variable {V E : Type} [Fintype V] [Fintype E]
    {G : Net V E} {a b : V} {w : E → ℝ} {r D : ℝ} {p q : Law (Finset E)}
    {A B S : Finset V} {K L J C : Finset E} {f : E}

def foldSide (A : Finset V) (v : V) : ↥A ⊕ Unit :=
  if h : v ∈ A then .inl ⟨v,h⟩ else .inr ()

theorem fold_small (A : Finset V) (h : 2 ≤ (univ \ A).card) :
    Fintype.card (↥A ⊕ Unit) < Fintype.card V := by
  simp only [Fintype.card_sum,Fintype.card_coe,Fintype.card_unit]
  rw [card_sdiff (subset_univ A),card_univ] at h
  omega

theorem pull_fold {A S : Finset V} (sub : S ⊆ A) :
    pull (foldSide A) (S.image (foldSide A)) = S := by
  ext i
  rw [mem_pull]
  constructor
  · intro hx
    obtain ⟨j,hj,he⟩ := mem_image.mp hx
    unfold foldSide at he
    rw [dif_pos (sub hj)] at he
    split at he
    · have eq : j = i := congrArg Subtype.val (Sum.inl.inj he)
      exact eq ▸ hj
    · contradiction
  · exact mem_image_of_mem _

abbrev Side (G : Net V E) (A : Finset V) (a b : V) (w : E → ℝ) (r D : ℝ)
    (p : Law (Finset E)) :=
  (G.along (foldSide A)).Packing (foldSide A a) (foldSide A b) w r D p

theorem Side.par (h : G.Side A a b w r D p) (hk : 0 < p.w K) (sub : S ⊆ A) :
    (K ∩ G.δ S).card % 2 = 0 := by
  simpa only [δ_along,pull_fold sub] using h.even K hk (S.image (foldSide A))

theorem Side.hits (h : G.Side A a b w r D p) (sub : S ⊆ A) (sep : separates a b S) :
    r ≤ D * p.pr (fun K => Meets K (G.δ S)) := by
  have h1 := h.hit (S.image (foldSide A))
  simp only [δ_along,pull_fold sub,separates,← mem_pull (v := a),← mem_pull (v := b)] at h1
  exact h1 sep

def Star (C : Finset E) (f : E) (K : Finset E) :=
  (K ∩ C).card = if f ∈ K then 2 else 0

theorem Side.star (h : G.Side A a b w r D p) (hd : 0 < D)
    (hf : f ∈ G.δ A) (he : G.val w A = 2*w f) (hk : 0 < p.w K) :
    Star (G.δ A) f K := by
  have eq : (G.along (foldSide A)).δ (A.image (foldSide A)) = G.δ A := by
    rw [δ_along,pull_fold (Subset.refl _)]
  unfold Star
  rw [← eq]
  exact h.tight hd (by rw [eq]; exact hf) (by rw [val,eq]; exact he) K hk

theorem Star.contains (h : Star C f K) {e : E} (he : e ∈ K ∩ C) : f ∈ K := by
  have p := card_pos.mpr ⟨e,he⟩
  by_contra hn
  rw [show (K ∩ C).card = _ from h,if_neg hn] at p
  omega

theorem Star.pair (h : Star C f K) (hf : f ∈ C) {e : E}
    (he : e ∈ C) (ne : e ≠ f) (hk : e ∈ K) : K ∩ C = {f,e} := by
  have fk := h.contains (mem_inter.mpr ⟨hk,he⟩)
  apply (eq_of_subset_of_card_le _ _).symm
  · simp [insert_subset_iff,hf,fk,hk,he]
  · rw [show (K ∩ C).card = _ from h,if_pos fk]
    simp [Ne.symm ne]

theorem Star.off (h : Star C f K) (hf : f ∈ C) (hk : f ∈ K) :
    ∃ e ∈ K ∩ C, e ≠ f := by
  by_contra! hc
  have sub : K ∩ C ⊆ {f} := fun e he => mem_singleton.mpr (hc e he)
  have val := card_le_card sub
  rw [show (K ∩ C).card = _ from h,if_pos hk,card_singleton] at val
  omega

theorem key_eq (hp : ∀ K, 0 < p.w K → Star C f K) (hq : ∀ K, 0 < q.w K → Star C f K)
    (hf : f ∈ C) (eq : ∀ e, p.pr (fun K => e ∈ K) = q.pr (fun K => e ∈ K)) (T : Finset E) :
    p.pr (fun K => K ∩ C = T) = q.pr (fun K => K ∩ C = T) := by
  by_cases emp : T = ∅
  · subst T
    have aux {u : Law (Finset E)} (h : ∀ K, 0 < u.w K → Star C f K) :
        u.pr (fun K => K ∩ C = ∅) = 1 - u.pr (fun K => f ∈ K) := by
      have ee : u.pr (fun K => K ∩ C = ∅) = u.pr (fun K => f ∉ K) := by
        apply u.pr_eq
        intro K hk
        rw [← card_eq_zero,show (K ∩ C).card = _ from h K hk]
        by_cases e : f ∈ K <;> simp [e]
      rw [ee,← u.const 1]
      unfold Law.pr
      rw [← u.sub]
      congr 1
      funext K
      by_cases e : f ∈ K <;> simp [e]
    rw [aux hp,aux hq,eq]
  by_cases form : ∃ e ∈ C, e ≠ f ∧ T = {f,e}
  · obtain ⟨e,he,hn,rfl⟩ := form
    have aux {u : Law (Finset E)} (h : ∀ K, 0 < u.w K → Star C f K) :
        u.pr (fun K => K ∩ C = {f,e}) = u.pr (fun K => e ∈ K) := by
      apply u.pr_eq
      intro K hk
      refine ⟨fun val => ?_, fun ex => (h K hk).pair hf he hn ex⟩
      have hh : e ∈ K ∩ C := by rw [val]; simp
      exact (mem_inter.mp hh).1
    rw [aux hp,aux hq,eq]
  have aux {u : Law (Finset E)} (h : ∀ K, 0 < u.w K → Star C f K) :
      u.pr (fun K => K ∩ C = T) = 0 := by
    rw [u.pr_eq (Q := fun _ => False) ?_]
    · simp [Law.pr]
    intro K hk
    simp only [iff_false]
    intro hK
    obtain ⟨j,hj⟩ := nonempty_iff_ne_empty.mpr (show K ∩ C ≠ ∅ from hK.symm ▸ emp)
    obtain ⟨i,hi,hne⟩ := (h K hk).off hf ((h K hk).contains hj)
    obtain ⟨h1,h2⟩ := mem_inter.mp hi
    exact form ⟨i,h2,hne,hK.symm.trans ((h K hk).pair hf h2 hne h1)⟩
  rw [aux hp,aux hq]

theorem Star.internal (h : Star C f K) (hf : f ∈ C) (out : f ∉ J)
    (par : (K ∩ J).card % 2 = 0) (hit : Meets K J) : ∃ e ∈ K ∩ J, e ∉ C := by
  by_contra! incl
  obtain ⟨e,hk,hj⟩ := hit
  have hc := incl e (mem_inter.mpr ⟨hk,hj⟩)
  have neq : e ≠ f := fun m => out (m ▸ hj)
  have eq := h.pair hf hc neq hk
  have sub : K ∩ J ⊆ {e} := by
    intro i hi
    have hx := mem_inter.mpr ⟨(mem_inter.mp hi).1,incl i hi⟩
    rw [eq,mem_insert] at hx
    exact hx.resolve_left fun hi' => out (hi' ▸ (mem_inter.mp hi).2)
  have h1 := card_le_card sub
  have h2 := card_pos.mpr ⟨e,mem_inter.mpr ⟨hk,hj⟩⟩
  rw [card_singleton] at h1
  omega

end PathTSP.Net
