import PathTSP.Parity
open Finset
open scoped Classical
noncomputable section
namespace PathTSP
variable {V E Ω : Type} [Fintype V] [Fintype E] [Fintype Ω]
    {g : Graph V E} {s t : V} {x u : E → ℝ} {F : Finset E}

theorem Law.eq_of_zero (p : Law Ω) (f : Ω → ℝ)
    (nn : ∀ i, 0 ≤ f i) (le : p.avg f ≤ 0) {i : Ω} (hi : 0 < p.w i) : f i = 0 := by
  have low : p.w i * f i ≤ p.avg f :=
    single_le_sum (f := fun j => p.w j * f j) (fun j _ => mul_nonneg (p.nonneg j) (nn j))
      (mem_univ _)
  exact le_antisymm (le_of_not_gt (fun a => not_lt_of_ge (low.trans le) (mul_pos hi a))) (nn i)

theorem Law.inter_count (p : Law Ω) (J : Ω → Finset E) (B : Finset E) :
    p.avg (fun i => ((J i ∩ B).card : ℝ)) = ∑ e ∈ B, p.pr (fun i => e ∈ J i) := by
  rw [p.avg_card (fun i => J i ∩ B)]
  rw [show B = univ.filter (fun e => e ∈ B) by simp] -- both occurrences
  rw [sum_filter]
  refine sum_congr rfl fun e _ => ?_
  by_cases he : e ∈ B
  · simp [he]
  · simp [Law.pr,he]

/-- Tight boundary + parity gives equality at every edge, not only in the sum. -/
theorem boundary_sat (p : Law Ω) (J : Ω → Finset E)
    (par : ∀ i, Corrects g s t F (J i)) (hf : ∀ e ∈ F, Internal g s t x u e)
    (dom : ∀ e, 2 * p.pr (fun i => e ∈ J i) ≤ (x+u) e)
    {S : Finset V} (hs : Boundary g s t x u S) :
    (∀ i, 0 < p.w i → (J i ∩ cut g S).card = 1) ∧
    ∀ e ∈ cut g S, 2 * p.pr (fun i => e ∈ J i) = (x+u) e := by
  let C := cut g S
  let f := fun i => ((J i ∩ C).card : ℝ)
  have lo : ∀ i, 1 ≤ f i := by
    intro i
    have val := par i S
    have se : separates s t S := fun h => hs.1.2.1 (h.mp hs.1.1)
    rw [closed_iff.mp (internal_closed hf hs),card_empty,zero_add,if_pos se] at val
    change (J i ∩ C).card % 2 = 1 at val
    unfold f
    exact_mod_cast (show 1 ≤ (J i ∩ C).card by omega)
  have low := p.min_le lo
  have sat : 2 * p.avg f = ∑ e ∈ C, 2 * p.pr (fun i => e ∈ J i) := by
    rw [← mul_sum,p.inter_count J C]
  have ht : ∑ e ∈ C, (x+u) e = 2 := hs.2
  have upper := sum_le_sum (s := C) (fun e _ => dom e)
  have eq : p.avg f = 1 := by linarith
  constructor
  · intro i hi
    have av : p.avg (fun j => f j - 1) ≤ 0 := by rw [p.sub,p.const,eq]; linarith
    have a := p.eq_of_zero _ (fun j => sub_nonneg.mpr (lo j)) av hi
    have one : f i = 1 := sub_eq_zero.mp a
    unfold f at one
    exact_mod_cast one
  · intro e he
    refine le_antisymm (dom e) ?_
    by_contra! hn
    have lt := sum_lt_sum (s := C) (fun a _ => dom a) ⟨e,he,hn⟩
    linarith

def Entry (g : Graph V E) (A L : Finset V) : Finset E :=
  cut g L \ cut g (A ∪ L)

theorem entry_mass (g : Graph V E) (y : E → ℝ) {A L : Finset V}
    (hd : Disjoint A L) (hL : cap g y L = 2) (hR : cap g y (A ∪ L) = 2) :
    2 * mass y (Entry g A L) = cap g y A := by
  have eq : 2 * mass y (Entry g A L) + cap g y (A ∪ L) = cap g y A + cap g y L := by
    simp only [cap,mass_univ,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro e _
    have a : g.src e ∈ A → g.src e ∉ L := fun h => disjoint_left.mp hd h
    have b : g.dst e ∈ A → g.dst e ∉ L := fun h => disjoint_left.mp hd h
    simp only [wt,Entry,mem_sdiff,mem_cut,mem_union]
    by_cases h1 : g.src e ∈ A <;> by_cases h2 : g.dst e ∈ A <;>
      by_cases h3 : g.src e ∈ L <;> by_cases h4 : g.dst e ∈ L <;>
      first | exact False.elim (a h1 h3) | exact False.elim (b h2 h4) | simp [h1,h2,h3,h4,two_mul]
  linarith

theorem entry_pr (p : Law Ω) (J : Ω → Finset E)
    (par : ∀ i, Corrects g s t F (J i)) (hf : ∀ e ∈ F, Internal g s t x u e)
    (dom : ∀ e, 2 * p.pr (fun i => e ∈ J i) ≤ (x+u) e)
    {A L : Finset V} (hs : Boundary g s t x u L)
    (hr : Boundary g s t x u (A ∪ L)) (hd : Disjoint A L) :
    2 * p.pr (fun i => Meets (J i) (Entry g A L)) = cap g (x+u) A / 2 := by
  obtain ⟨h1,h2⟩ := boundary_sat p J par hf dom hs
  let B := Entry g A L
  have sub : B ⊆ cut g L := sdiff_subset
  have eq : p.pr (fun i => Meets (J i) B) = p.avg (fun i => ((J i ∩ B).card : ℝ)) := by
    unfold Law.pr Law.avg
    apply sum_congr rfl
    intro i _
    rcases eq_or_lt_of_le (p.nonneg i) with hz | hp
    · rw [← hz,zero_mul,zero_mul]
    have le : (J i ∩ B).card ≤ 1 := by
      rw [← h1 i hp]
      exact card_le_card (inter_subset_inter (Subset.refl _) sub)
    dsimp only
    by_cases hit : Meets (J i) B
    · rw [if_pos hit]
      obtain ⟨e,he,heb⟩ := hit
      have pos := card_pos.mpr (show (J i ∩ B).Nonempty from ⟨e,mem_inter.mpr ⟨he,heb⟩⟩)
      rw [show (J i ∩ B).card = 1 by omega,Nat.cast_one]
    · rw [if_neg hit]
      have emp : J i ∩ B = ∅ := eq_empty_of_forall_not_mem
        fun e h => hit ⟨e,(mem_inter.mp h).1,(mem_inter.mp h).2⟩
      rw [emp,card_empty,Nat.cast_zero]
  change 2 * p.pr (fun i => Meets (J i) B) = _
  rw [eq, p.inter_count,mul_sum]
  calc
    _ = mass (x+u) B := sum_congr rfl (fun e he => h2 e (sub he))
    _ = _ := by have z := entry_mass g (x+u) hd hs.2 hr.2; unfold B; linarith
end PathTSP
