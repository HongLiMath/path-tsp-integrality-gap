import PathTSP.Program
open Finset
open scoped Classical
noncomputable section
namespace PathTSP

def rationalRatios : Set ℝ :=
  {q | ∃ (V : Type) (_ : Fintype V) (s t : V) (w : V → V → ℚ)
       (x : PairE V → ℝ) (l : List V),
       let d := Alg.distances w
       Distances d ∧ (∀ v w, v ≠ w → 0 < d v w) ∧
       Minimum (HK (completeGraph V) s t) (cost (priced (completeGraph V) d)) x ∧
       Minimum (Hamilton s t) (lengthOf d s t) l ∧
       q = lengthOf d s t l / cost (priced (completeGraph V) d) x}

theorem rational_sub : rationalRatios ⊆ ratios := by
  rintro _ ⟨V,inst,s,t,w,x,l,h⟩
  exact ⟨V,inst,s,t,Alg.distances w,x,l,h⟩

open RingMetric in
theorem rational_family (n : ℕ) : ∃ q ∈ rationalRatios, 3/2 - 1/((n:ℝ)+2) ≤ q := by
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
  let w := fun i j => LP.stored (d i j)
  have eq : Alg.distances w = d := by
    funext i j
    obtain ⟨A,_,k⟩ := realize (code n) i j
    have k' : d i j = ((A.card:ℚ):ℝ) := by simpa [d] using k
    dsimp only [Alg.distances,w]
    rw [k',LP.stored_cast]
  refine ⟨lengthOf d (start n) (finish n) l / cost c x,
    ⟨Sites n,inferInstance,start n,finish n,w,x,l,?_⟩,?_⟩
  · dsimp only
    rw [eq]
    exact ⟨hd,strict n,lp,m,rfl⟩
  exact ring_arithmetic n pos u low

/-- Integrality gap of the path Held–Karp relaxation. -/
theorem rational_gap : IsLUB rationalRatios (3/2:ℝ) := by
  refine ⟨fun _ h => gap_upper (rational_sub h),?_⟩
  intro z hz
  by_contra! h
  have pos : 0 < 3/2-z := sub_pos.mpr h
  obtain ⟨n,hn⟩ := exists_nat_gt (1 / (3/2-z))
  obtain ⟨q,hq,ge⟩ := rational_family n
  have key : 1/((n:ℝ)+2) < 3/2-z := by
    rw [div_lt_iff₀ (by positivity : 0 < (n:ℝ)+2)]
    rw [div_lt_iff₀ pos] at hn
    linarith
  linarith [show q ≤ z from hz hq]

theorem sharp {α : ℝ} (h : α < 3/2) :
    ∃ (V : Type) (_ : Fintype V) (s t : V) (w : V → V → ℚ) (x : PairE V → ℝ),
      let d := Alg.distances w
      s ≠ t ∧ Distances d ∧ (∀ v z, v ≠ z → 0 < d v z) ∧
      Minimum (HK (completeGraph V) s t) (cost (priced (completeGraph V) d)) x ∧
      α * cost (priced (completeGraph V) d) x < lengthOf d s t (Alg.program s t w).1 := by
  have u : ∃ q ∈ rationalRatios, α < q := by
    by_contra! m
    exact (not_le.mpr h) (rational_gap.2 fun q k => m q k)
  obtain ⟨q,⟨V,inst,s,t,w,x,l,b⟩,u⟩ := u
  dsimp only at b
  obtain ⟨hd,strict,lp,m,rfl⟩ := b
  have ne := lp.valid.distinct
  have pos := lp.valid.cost_positive (c := priced (completeGraph V) (Alg.distances w))
    (fun i => strict _ _ ((completeGraph V).ne i))
  have r := (Alg.program_result ne hd).1.ham
  exact ⟨V,inst,s,t,w,x,ne,hd,strict,lp,((lt_div_iff₀ pos).mp u).trans_le (m.le _ r)⟩

end PathTSP
