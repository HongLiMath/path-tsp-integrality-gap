import PathTSP.Optima
import PathTSP.StrictRing
open Finset
open scoped Classical
noncomputable section
namespace PathTSP

/-- The ratio uses both actual optima, over finite complete undirected
simple graphs. The metric has strictly positive distances off the diagonal. -/
def ratios : Set ℝ :=
  {q | ∃ (V : Type) (_ : Fintype V) (s t : V) (d : V → V → ℝ)
       (x : PairE V → ℝ) (l : List V),
       Distances d ∧ (∀ v w, v ≠ w → 0 < d v w) ∧
       Minimum (HK (completeGraph V) s t) (cost (priced (completeGraph V) d)) x ∧
       Minimum (Hamilton s t) (lengthOf d s t) l ∧
       q = lengthOf d s t l / cost (priced (completeGraph V) d) x}

theorem gap_upper : (3/2:ℝ) ∈ upperBounds ratios := by
  rintro q ⟨V,inst,s,t,d,x,l,hd,strict,lp,best,rfl⟩
  have pos := lp.valid.cost_positive (c := priced (completeGraph V) d)
    (fun i => strict _ _ ((completeGraph V).ne i))
  obtain ⟨r,hr,le⟩ := lp.valid.three_halves hd (complete_ok V)
  exact (div_le_iff₀ pos).mpr ((best.le _ hr).trans le)

theorem ring_arithmetic (n : ℕ) {a b : ℝ} (pos : 0 < b) (u : b ≤ 2*((n:ℝ)+2))
    (low : 3*((n:ℝ)+2)-2 ≤ a) : 3/2 - 1/((n:ℝ)+2) ≤ a / b := by
  rw [le_div_iff₀ pos]
  have hpos : 0 < (n:ℝ)+2 := by positivity
  have hn : 0 ≤ 3/2 - 1/((n:ℝ)+2) := by
    rw [sub_nonneg,div_le_iff₀ hpos]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  refine (mul_le_mul_of_nonneg_left u hn).trans (le_trans (le_of_eq ?_) low)
  field_simp

open RingMetric in
theorem gap_family (n : ℕ) : ∃ q ∈ ratios, 3/2 - 1/((n:ℝ)+2) ≤ q := by
  let V := Sites n
  let d := dist (code n)
  let c := priced (completeGraph V) d
  have hd : Distances d := metric _
  have ok := valid n
  obtain ⟨x,lp⟩ := ok.optimum c
  obtain ⟨r,hr,_⟩ := ok.three_halves hd (complete_ok _)
  obtain ⟨l,m⟩ := hr.optimum d
  have pos : 0 < cost c x := lp.valid.cost_positive (c := c)
    (fun i => strict n _ _ ((completeGraph V).ne i))
  have u : cost c x ≤ 2*((n:ℝ)+2) := (lp.le _ ok).trans (vector_bound n)
  have low : 3*((n:ℝ)+2)-2 ≤ lengthOf d (start n) (finish n) l := ring_lower m.valid
  refine ⟨_,⟨Sites n,inferInstance,start n,finish n,d,x,l,hd,strict n,lp,m,rfl⟩,?_⟩
  change _ ≤ lengthOf d (start n) (finish n) l / cost c x
  exact ring_arithmetic n pos u low

/-- Integrality gap of the path Held–Karp relaxation. -/
theorem path_tsp_gap : IsLUB ratios (3/2:ℝ) := by
  refine ⟨gap_upper,?_⟩
  intro z hz
  by_contra! h
  have pos : 0 < 3/2-z := sub_pos.mpr h
  obtain ⟨n,hn⟩ := exists_nat_gt (1 / (3/2-z))
  obtain ⟨q,hq,ge⟩ := gap_family n
  have key : 1/((n:ℝ)+2) < 3/2-z := by
    rw [div_lt_iff₀ (by positivity : 0 < (n:ℝ)+2)]
    rw [div_lt_iff₀ pos] at hn
    linarith
  linarith [show q ≤ z from hz hq]

theorem gap_sSup : sSup ratios = (3/2:ℝ) := path_tsp_gap.csSup_eq (by
  obtain ⟨q,hq,_⟩ := gap_family 0;exact ⟨q,hq⟩)
end PathTSP
