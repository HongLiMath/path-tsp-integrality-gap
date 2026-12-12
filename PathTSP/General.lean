import PathTSP.Tables
import PathTSP.SplitCycles
open Finset
open scoped Classical
noncomputable section
namespace PathTSP

/-- Includes nonnegative pseudometrics whenever the LP optimum is positive. -/
def allRatios : Set ℝ :=
  {q | ∃ (V : Type) (_ : Fintype V) (s t : V) (d : V → V → ℝ)
       (x : PairE V → ℝ) (l : List V),
       Distances d ∧ 0 < cost (priced (completeGraph V) d) x ∧
       Minimum (HK (completeGraph V) s t) (cost (priced (completeGraph V) d)) x ∧
       Minimum (Hamilton s t) (lengthOf d s t) l ∧
       q = lengthOf d s t l / cost (priced (completeGraph V) d) x}

theorem strict_sub : ratios ⊆ allRatios := by
  rintro q ⟨V,inst,s,t,d,x,l,hd,strict,lp,best,rfl⟩
  have pos := lp.valid.cost_positive (c := priced (completeGraph V) d)
    (fun i => strict _ _ ((completeGraph V).ne i))
  exact ⟨V,inst,s,t,d,x,l,hd,pos,lp,best,rfl⟩

theorem all_gap : IsLUB allRatios (3/2:ℝ) := by
  refine ⟨?_,fun _ h => path_tsp_gap.2 fun _ k => h (strict_sub k)⟩
  rintro q ⟨V,inst,s,t,d,x,l,hd,pos,lp,best,rfl⟩
  obtain ⟨r,hr,le⟩ := lp.valid.three_halves hd (complete_ok V)
  exact (div_le_iff₀ pos).mpr ((best.le _ hr).trans le)

variable {V : Type} [Fintype V] {s t : V} {d : V → V → ℝ}

theorem nonnegative_length (hd : Distances d) (l : List V) :
    0 ≤ lengthOf d s t l := by
  induction l generalizing s with
  | nil => exact hd.nn _ _
  | cons _ _ ih => exact add_nonneg (hd.nn _ _) ih

theorem all_optima (ne : s ≠ t) (hd : Distances d) :
    let c := priced (completeGraph V) d
    ∃ x l, Minimum (HK (completeGraph V) s t) (cost c) x ∧
      Minimum (Hamilton s t) (lengthOf d s t) l ∧
      cost c x ≤ lengthOf d s t l ∧ lengthOf d s t l ≤ 3/2 * cost c x ∧
      (cost c x = 0 → lengthOf d s t l = 0) := by
  let c := priced (completeGraph V) d
  obtain ⟨v,k⟩ := Alg.hk_nonempty ne
  obtain ⟨x,p⟩ := k.optimum c
  obtain ⟨l,u,b⟩ := p.valid.three_halves hd (complete_ok V)
  obtain ⟨r,h⟩ := u.optimum d
  have z : lengthOf d s t r ≤ 3/2 * cost c x := (h.le _ u).trans b
  have m := p.le _ (Alg.path_hk h.valid)
  unfold c at m
  rw [Alg.incidence_cost _ _ _ _ hd.self hd.symm] at m
  refine ⟨x,r,p,h,m,z,fun e => le_antisymm ?_ (nonnegative_length hd _)⟩
  exact z.trans (by change cost c x = 0 at e;rw [e,mul_zero])

end PathTSP
