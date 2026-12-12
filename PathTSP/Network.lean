import PathTSP.Couple
import PathTSP.TwoCover
open Finset
open scoped Classical
noncomputable section
namespace PathTSP

/-- Loops are allowed during contraction. They never contribute to a cut.
The underlying label set does not change. -/
structure Net (V E : Type) where
  src : E → V
  dst : E → V

namespace Net
variable {V E W : Type} [Fintype V] [Fintype E] [Fintype W]
variable (G : Net V E)

def δ (S : Finset V) : Finset E :=
  univ.filter (fun e => ¬ (G.src e ∈ S ↔ G.dst e ∈ S))
@[simp] theorem mem_δ {S : Finset V} {e : E} :
    e ∈ G.δ S ↔ ¬ (G.src e ∈ S ↔ G.dst e ∈ S) := by simp [δ]
def val (w : E → ℝ) (S : Finset V) : ℝ := mass w (G.δ S)

def along (q : V → W) : Net W E := ⟨q ∘ G.src,q ∘ G.dst⟩
def pull (q : V → W) (U : Finset W) := univ.filter fun i => q i ∈ U
@[simp] theorem mem_pull {q : V → W} {U : Finset W} {v : V} :
    v ∈ pull q U ↔ q v ∈ U := by simp [pull]

theorem δ_along (q : V → W) (U : Finset W) :
    (G.along q).δ U = G.δ (pull q U) := by ext e; simp [along]

theorem δ_compl (U : Finset V) : G.δ (univ \ U) = G.δ U := by
  ext e; simp only [mem_δ,mem_sdiff,mem_univ,true_and]; tauto

structure Valid (a b : V) (w : E → ℝ) (r : ℝ) : Prop where
  nn : ∀ e, 0 ≤ w e
  pos : 0 ≤ r
  cone : ∀ S, ∀ e ∈ G.δ S, 2 * w e ≤ G.val w S
  term : ∀ S, separates a b S → 2*r ≤ G.val w S

def Eul (K : Finset E) : Prop := ∀ S, (K ∩ G.δ S).card % 2 = 0

/-- With a common scale D the marginal equalities become probabilities.
The empty subgraph pads both laws to this same total mass. -/
structure Packing (a b : V) (w : E → ℝ) (r D : ℝ) (p : Law (Finset E)) : Prop where
  even : ∀ K, 0 < p.w K → G.Eul K
  edge : ∀ e, D * p.pr (fun K => e ∈ K) = w e
  hit : ∀ S, separates a b S → r ≤ D * p.pr (fun K => Meets K (G.δ S))

def Solved (a b : V) (w : E → ℝ) (r : ℝ) : Prop :=
  ∃ M : ℝ, ∀ D, 0 < D → M ≤ D → ∃ p, G.Packing a b w r D p

def TheoremAt : Prop := ∀ a b w r, G.Valid a b w r → G.Solved a b w r

variable {G} {a b : V} {w x : E → ℝ} {r s D : ℝ} {p : Law (Finset E)}

theorem Valid.along (h : G.Valid a b w r) (q : V → W) :
    (G.along q).Valid (q a) (q b) w r := by
  refine ⟨h.nn,h.pos,?_,?_⟩
  · intro S e he
    rw [δ_along] at he
    rw [val,δ_along]
    exact h.cone _ _ he
  · intro S hS
    rw [val,δ_along]
    exact h.term _ (by simpa only [separates,mem_pull] using hS)

theorem Solved.blend (h : G.Solved a b w r) (k : G.Solved a b x s)
    {t : ℝ} (hn : 0 ≤ t) (hl : t ≤ 1) :
    G.Solved a b (fun e => (1-t)*w e + t*x e) ((1-t)*r + t*s) := by
  obtain ⟨M,h⟩ := h
  obtain ⟨N,k⟩ := k
  refine ⟨max M N,fun D hD hm => ?_⟩
  obtain ⟨p,hp⟩ := h D hD (le_trans (le_max_left _ _) hm)
  obtain ⟨q,hq⟩ := k D hD (le_trans (le_max_right _ _) hm)
  refine ⟨p.blend q t hn hl,?_,?_,?_⟩
  · intro K pos
    rcases (p.nonneg K).eq_or_lt with z|z
    · rcases (q.nonneg K).eq_or_lt with u|u
      · simp [Law.blend,← z,← u] at pos
      · exact hq.even K u
    · exact hp.even K z
  · intro e
    rw [Law.blend_pr,← hp.edge e,← hq.edge e]; ring
  · intro S H
    rw [Law.blend_pr]
    have l1 := mul_le_mul_of_nonneg_left (hp.hit S H) (sub_nonneg.mpr hl)
    have l2 := mul_le_mul_of_nonneg_left (hq.hit S H) hn
    linarith

theorem Packing.in_cut (h : G.Packing a b w r D p) (K : Finset E)
    (pos : 0 < p.w K) (S : Finset V) (e : E) (he : e ∈ K ∩ G.δ S) :
    2 ≤ (K ∩ G.δ S).card := by
  have h₁ := card_pos.mpr ⟨e,he⟩
  have h₂ := h.even _ pos S
  omega

theorem Packing.tight (h : G.Packing a b w r D p) (hD : 0 < D)
    {S : Finset V} {f : E} (hf : f ∈ G.δ S) (eq : G.val w S = 2*w f)
    (K : Finset E) (pos : 0 < p.w K) :
    (K ∩ G.δ S).card = if f ∈ K then 2 else 0 := by
  let C := G.δ S
  let d := fun L : Finset E => ((L ∩ C).card : ℝ) - 2 * (if f ∈ L then 1 else 0)
  have tot : D * p.avg d = 0 := by
    unfold d
    rw [p.sub,p.scale,p.inter_count (fun i => i) C,mul_sub,mul_sum,mul_left_comm D]
    have ef : p.avg (fun L => if f ∈ L then 1 else 0) = p.pr (fun L => f ∈ L) := by
      unfold Law.pr; congr 1; funext L; by_cases k : f ∈ L <;> simp [k]
    rw [ef]
    simp only [h.edge]
    exact sub_eq_zero.mpr eq
  have nz (L : Finset E) (hl : 0 < p.w L) : 0 ≤ d L := by
    unfold d
    by_cases fl : f ∈ L
    · rw [if_pos fl,mul_one]
      exact sub_nonneg.mpr (by exact_mod_cast h.in_cut _ hl S f (mem_inter.mpr ⟨fl,hf⟩))
    · simp [fl]
  have nn (L : Finset E) : 0 ≤ p.w L * d L := by
    rcases (p.nonneg L).eq_or_lt with z|z
    · simp [← z]
    · exact mul_nonneg z.le (nz L z)
  have upper : p.w K * d K ≤ p.avg d := single_le_sum (fun i _ => nn i) (mem_univ _)
  have zd : d K = 0 := by
    apply le_antisymm _ (nz K pos)
    apply le_of_not_gt
    intro hh
    linarith [mul_pos hD ((mul_pos pos hh).trans_le upper)]
  unfold d at zd
  rw [sub_eq_zero] at zd
  by_cases e : f ∈ K <;> simp [e] at zd ⊢ <;> exact_mod_cast zd

theorem of_net (g : Graph V E) (h : (Net.mk g.src g.dst).TheoremAt) :
    TerminalLemma g := by
  let G := Net.mk g.src g.dst
  have eq (S : Finset V) : G.δ S = cut g S := by ext e; simp [G]
  have iff (K : Finset E) : G.Eul K ↔ EvenCuts g K := by simp only [Eul,EvenCuts,eq]
  intro w a b _ hc ht
  have hv : G.Valid a b w 1 := by
    refine ⟨hc.1,zero_le_one,?_,?_⟩
    · simp only [val,eq]
      exact hc.2
    intro S sep
    rw [mul_one]
    by_cases ha : a ∈ S
    · rw [val,eq]; exact ht S ha (fun hb => sep (iff_of_true ha hb))
    · have hb : b ∈ S := of_not_not (fun hn => sep (iff_of_false ha hn))
      rw [val,← δ_compl,eq]
      exact ht (univ \ S) (by simp [ha]) (by simp [hb])
  obtain ⟨M,hM⟩ := h a b w 1 hv
  let D := max M 1
  have pos : 0 < D := zero_lt_one.trans_le (le_max_right _ _)
  obtain ⟨p,hp⟩ := hM D pos (le_max_left _ _)
  have key (P : Finset E → Prop) :
      portion (EvenFamily g) (fun K => D * p.w K) P = D * p.pr P := by
    rw [Law.pr_sum,mul_sum]
    unfold portion
    rw [← sum_subset (subset_univ (EvenFamily g)) (f := fun i => D * if P i then p.w i else 0)
      (by
        intro K _ no
        have z : p.w K = 0 := le_antisymm
          (le_of_not_gt fun yes => no (mem_filter.mpr ⟨mem_univ _,(iff K).mp (hp.even K yes)⟩)) (p.nonneg _)
        simp [z])]
    apply sum_congr rfl
    intro i _
    by_cases j : P i <;> simp [j]
  refine ⟨fun K => D*p.w K,fun K _ => mul_nonneg pos.le (p.nonneg K),?_,?_⟩
  · intro e; rw [key]; exact hp.edge e
  · intro S ha hb; rw [key,← eq]; exact hp.hit S (fun m => hb (m.mp ha))

end Net
end PathTSP
