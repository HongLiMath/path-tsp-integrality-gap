import PathTSP.Separation
import PathTSP.Visit
open Finset
open scoped Classical
noncomputable section
namespace PathTSP.Law

variable {A B D : Type} [Fintype A] [Fintype B] [Fintype D]

theorem pr_sum (p : Law A) (P : A → Prop) :
    p.pr P = ∑ a, if P a then p.w a else 0 := by
  unfold pr avg
  apply sum_congr rfl
  intro a _
  by_cases h : P a <;> simp [h]

theorem pr_eq (p : Law A) {P Q : A → Prop}
    (h : ∀ a, 0 < p.w a → (P a ↔ Q a)) : p.pr P = p.pr Q := by
  rw [pr_sum,pr_sum]
  apply sum_congr rfl
  intro a _
  rcases (p.nonneg a).eq_or_lt with hn|hn
  · simp [← hn]
  · simp [h a hn]

theorem pr_le (p : Law A) {P Q : A → Prop}
    (h : ∀ a, 0 < p.w a → P a → Q a) : p.pr P ≤ p.pr Q := by
  rw [pr_sum,pr_sum]
  apply sum_le_sum
  intro a _
  rcases (p.nonneg a).eq_or_lt with hn|hn
  · simp [← hn]
  · by_cases e : P a
    · simp [e,h a hn e]
    · simp [e]; split <;> linarith

theorem pr_lower (p : Law A) {P : A → Prop} {a : A} (ha : P a) : p.w a ≤ p.pr P := by
  rw [pr_sum,← sum_filter]
  exact single_le_sum (fun i _ => p.nonneg i) (mem_filter.mpr ⟨mem_univ _,ha⟩)

theorem pr_true (p : Law A) {P : A → Prop} (h : ∀ a, 0 < p.w a → P a) : p.pr P = 1 := by
  rw [p.pr_eq (Q := fun _ => True) (fun a ha => iff_true_intro (h a ha))]
  simp [pr]

def push (p : Law A) (f : A → B) : Law B where
  w b := p.pr (fun a => f a = b)
  nonneg b := by
    rw [pr_sum]
    exact sum_nonneg (fun i _ => by split; exact p.nonneg i; exact le_rfl)
  one := by simp only [pr_sum]; rw [sum_comm]; simpa using p.one

theorem push_pr (p : Law A) (f : A → B) (Q : B → Prop) :
    (p.push f).pr Q = p.pr (fun i => Q (f i)) := by
  rw [pr_sum,pr_sum]
  rw [← sum_filter]
  simp only [push,pr_sum]
  rw [sum_comm]
  simp

theorem push_pos (p : Law A) (f : A → B) {b : B} (h : 0 < (p.push f).w b) :
    ∃ a, 0 < p.w a ∧ f a = b := by
  by_contra! he
  change 0 < p.pr _ at h
  rw [pr_sum] at h
  refine (not_lt_of_ge (sum_nonpos ?_)) h
  intro i _
  split
  · exact le_of_not_gt fun hi => he i hi ‹_›
  · exact le_rfl

def pairWeight (p : Law A) (q : Law B) (f : A → D) (g : B → D) (a : A) (b : B) : ℝ :=
  if f a = g b then p.w a / (p.push f).w (f a) * q.w b else 0

theorem pair_sum (p : Law A) (q : Law B) (f : A → D) (g : B → D)
    (eq : ∀ d, (p.push f).w d = (q.push g).w d) (a : A) :
    ∑ b, pairWeight p q f g a b = p.w a := by
  have e (b : B) : pairWeight p q f g a b =
      p.w a / (p.push f).w (f a) * (if g b = f a then q.w b else 0) := by
    by_cases h : f a = g b <;> simp [pairWeight,h,Ne.symm]
  simp only [e,← mul_sum,← pr_sum]
  change p.w a / (p.push f).w (f a) * (q.push g).w (f a) = _
  rw [← eq]
  rcases (p.nonneg a).eq_or_lt with z|z
  · simp [← z]
  · exact div_mul_cancel₀ _ (ne_of_gt (z.trans_le (p.pr_lower rfl)))

theorem pair_symm (p : Law A) (q : Law B) (f : A → D) (g : B → D)
    (eq : ∀ d, (p.push f).w d = (q.push g).w d) (a : A) (b : B) :
    pairWeight p q f g a b = pairWeight q p g f b a := by
  by_cases e : f a = g b
  · unfold pairWeight
    rw [if_pos e,if_pos e.symm,eq,e]
    ring
  · simp [pairWeight,e,Ne.symm e]


/-- Couple two finite laws exactly on a common key. Zero-probability
fibres cause no division problems. -/
theorem couple (p : Law A) (q : Law B) (f : A → D) (g : B → D)
    (eq : ∀ d, p.pr (fun a => f a = d) = q.pr (fun b => g b = d)) :
    ∃ r : Law (A × B),
      (∀ i, 0 < r.w i → 0 < p.w i.1 ∧ 0 < q.w i.2 ∧ f i.1 = g i.2) ∧
      (∀ P : A → Prop, r.pr (fun i => P i.1) = p.pr P) ∧
      (∀ P : B → Prop, r.pr (fun i => P i.2) = q.pr P) := by
  let r : Law (A × B) := {
    w := fun i => pairWeight p q f g i.1 i.2
    nonneg := fun i => by
      unfold pairWeight
      split
      · exact mul_nonneg (div_nonneg (p.nonneg _) ((p.push f).nonneg _)) (q.nonneg _)
      · exact le_rfl
    one := by
      rw [← univ_product_univ,sum_product]
      simp only [pair_sum p q f g eq,p.one] }
  refine ⟨r,?_,?_,?_⟩
  · rintro ⟨a,b⟩ h
    change 0 < pairWeight p q f g a b at h
    by_cases he : f a = g b
    · unfold pairWeight at h
      rw [if_pos he] at h
      rcases (p.nonneg a).eq_or_lt with hp|hp
      · simp [← hp] at h
      rcases (q.nonneg b).eq_or_lt with hq|hq
      · simp [← hq] at h
      exact ⟨hp,hq,he⟩
    · simp [pairWeight,he] at h
  · intro P
    rw [pr_sum,pr_sum,← univ_product_univ,sum_product]
    apply sum_congr rfl
    intro a _
    by_cases h : P a <;> simp [r,h,pair_sum p q f g eq]
  · intro P
    rw [pr_sum,pr_sum,← univ_product_univ,sum_product,sum_comm]
    apply sum_congr rfl
    intro b _
    by_cases h : P b
    · simp only [h,if_true,r,pair_symm p q f g eq]
      exact pair_sum q p g f (fun d => (eq d).symm) b
    · simp [h]

theorem blend_pr (p q : Law A) (t : ℝ) (hn : 0 ≤ t) (hl : t ≤ 1) (P : A → Prop) :
    (p.blend q t hn hl).pr P = (1-t) * p.pr P + t * q.pr P := by
  unfold pr
  rw [blend_avg]; ring

theorem pure_pr (a : A) (P : A → Prop) : (Law.pure a).pr P = if P a then 1 else 0 :=
  Law.pure_avg _ _

end PathTSP.Law
