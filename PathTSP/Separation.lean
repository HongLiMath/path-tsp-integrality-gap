import PathTSP.Law
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.FunProp
open Finset
open scoped Classical
noncomputable section
namespace PathTSP

variable {Ω I : Type} [Fintype Ω] [Fintype I]

def simplex (Ω : Type) [Fintype Ω] : Set (Ω → ℝ) :=
  {p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}

theorem simplex_compact (Ω : Type) [Fintype Ω] : IsCompact (simplex Ω) := by
  have hc : IsClosed (simplex Ω) := by
    unfold simplex
    rw [Set.setOf_and,Set.setOf_forall]
    apply IsClosed.inter
    · exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    · exact isClosed_eq (by fun_prop) continuous_const
  refine (isCompact_Icc (a := (0:Ω → ℝ)) (b := (1:Ω → ℝ))).of_isClosed_subset hc ?_
  intro p hp
  refine ⟨hp.1,fun i => ?_⟩
  change p i ≤ 1
  exact (single_le_sum (fun j _ => hp.1 j) (mem_univ i)).trans hp.2.le

theorem pos_part_step (m d t : ℝ) :
    max 0 (m+t*d) ^ 2 ≤ max 0 m ^ 2 + 2*t*(max 0 m)*d + t^2 * d^2 := by
  by_cases h : 0 ≤ m+t*d
  · rw [max_eq_right h]
    rcases le_total 0 m with h'|h'
    · rw [max_eq_right h']; exact le_of_eq (by ring)
    · rw [max_eq_left h']
      have hl := pow_le_pow_left₀ h (show m+t*d ≤ t*d by linarith) 2
      convert hl using 1
      ring
  · rw [max_eq_left (not_le.mp h).le]
    nlinarith only [sq_nonneg (max 0 m + t*d)]

def Law.pure (i : Ω) : Law Ω where
  w j := if j = i then 1 else 0
  nonneg _ := by split <;> norm_num
  one := by simp

def Law.blend (p q : Law Ω) (t : ℝ) (hn : 0 ≤ t) (hl : t ≤ 1) : Law Ω where
  w i := (1-t) * p.w i + t * q.w i
  nonneg i := add_nonneg (mul_nonneg (sub_nonneg.mpr hl) (p.nonneg i))
    (mul_nonneg hn (q.nonneg i))
  one := by rw [sum_add_distrib, ← mul_sum, ← mul_sum,p.one,q.one]; ring

@[simp] theorem Law.pure_avg (i : Ω) (f : Ω → ℝ) : (Law.pure i).avg f = f i := by
  simp [Law.pure,Law.avg,ite_mul]

@[simp] theorem Law.blend_avg (p q : Law Ω) (t : ℝ) (hn : 0 ≤ t) (hl : t ≤ 1)
    (f : Ω → ℝ) :
    (p.blend q t hn hl).avg f = p.avg f + t * (q.avg f - p.avg f) := by
  simp only [Law.blend,Law.avg,add_mul,sum_add_distrib,mul_assoc,← mul_sum]
  ring

theorem derivative_nonneg (a b : ℝ) (hb : 0 ≤ b)
    (h : ∀ t : ℝ, 0 < t → t ≤ 1 → 0 ≤ 2*t*a+t^2*b) : 0 ≤ a := by
  by_contra! neg
  let t := min 1 (-a/(1+b))
  have pos : 0 < t := lt_min zero_lt_one (div_pos (by linarith) (by linarith))
  have ht : t * (1+b) ≤ -a := (le_div_iff₀ (by linarith : 0 < 1+b)).mp (min_le_right _ _)
  have hd : 2*a + t*b < 0 := by linarith
  nlinarith only [mul_neg_of_pos_of_neg pos hd,h t pos (min_le_left _ _)]

theorem simplex_separate (A : Ω → I → ℝ)
    (dual : ∀ w : I → ℝ, (∀ j, 0 ≤ w j) → ∃ i, ∑ j, w j * A i j ≤ 0) :
    ∃ p : Law Ω, ∀ j, p.avg (fun i => A i j) ≤ 0 := by
  let m := fun (p : Ω → ℝ) (j : I) => ∑ i, p i * A i j
  let F := fun p => ∑ j, max 0 (m p j) ^ 2
  have hcont : Continuous F := by unfold F m; fun_prop
  obtain ⟨i₀,_⟩ := dual (fun _ => 0) (fun _ => le_rfl)
  have ne : (simplex Ω).Nonempty := ⟨(Law.pure i₀).w,(Law.pure i₀).nonneg,(Law.pure i₀).one⟩
  obtain ⟨x,hx,minim⟩ := (simplex_compact Ω).exists_isMinOn ne hcont.continuousOn
  let p : Law Ω := ⟨x,hx.1,hx.2⟩
  let w := fun j => max 0 (m x j)
  obtain ⟨i,hi⟩ := dual w (fun j => le_max_left _ _)
  let d := fun j => A i j - m x j
  have hstep : 0 ≤ ∑ j, w j * d j := by
    apply derivative_nonneg _ (∑ j, d j ^ 2) (sum_nonneg fun j _ => sq_nonneg _)
    intro t ht hl
    let q := p.blend (Law.pure i) t ht.le hl
    have he (j) : m q.w j = m x j + t * d j := by
      change q.avg (fun r => A r j) = _
      rw [show q = _ from (rfl : q = p.blend (Law.pure i) t ht.le hl),Law.blend_avg, Law.pure_avg]
      rfl
    have hbound : F q.w ≤ F x + 2*t*(∑ j, w j * d j) + t^2*(∑ j, d j ^ 2) := by
      unfold F
      rw [mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
      apply sum_le_sum
      intro j _
      rw [he,← mul_assoc (2*t)]
      exact pos_part_step (m x j) (d j) t
    linarith [show F x ≤ F q.w from minim (show q.w ∈ simplex Ω from ⟨q.nonneg,q.one⟩)]
  have sumsq : ∑ j, w j ^ 2 ≤ 0 := by
    have id (j) : w j * d j = w j * A i j - w j ^ 2 := by
      unfold d w
      rcases le_total 0 (m x j) with h|h
      · rw [max_eq_right h]; ring
      · rw [max_eq_left h]; ring
    simp only [id,sum_sub_distrib] at hstep
    linarith
  refine ⟨p,fun j => ?_⟩
  have hu : w j ^ 2 ≤ 0 := (single_le_sum (fun k _ => sq_nonneg (w k)) (mem_univ j)).trans sumsq
  exact (le_max_right 0 (m x j)).trans (show w j ≤ 0 by nlinarith)

end PathTSP
