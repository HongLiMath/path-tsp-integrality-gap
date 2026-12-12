import PathTSP.Rank

open Finset
open scoped Classical
noncomputable section
namespace PathTSP

structure Law (Ω : Type) [Fintype Ω] where
  w : Ω → ℝ
  nonneg : ∀ i, 0 ≤ w i
  one : ∑ i, w i = 1

variable {Ω A D G : Type} [Fintype Ω] [Fintype A] [Fintype D] [Fintype G]
namespace Law
variable (p : Law Ω)
def avg (f : Ω → ℝ) : ℝ := ∑ i, p.w i * f i
def pr (P : Ω → Prop) : ℝ := p.avg fun i => if P i then 1 else 0

theorem mono {f g : Ω → ℝ} (h : ∀ i, f i ≤ g i) :
    p.avg f ≤ p.avg g := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (p.nonneg i)

@[simp] theorem const (a : ℝ) : p.avg (fun _ => a) = a := by
  simp [avg,← sum_mul,p.one]
theorem add (f g : Ω → ℝ) : p.avg (fun i => f i + g i) = p.avg f + p.avg g := by
  simp [avg,mul_add,sum_add_distrib]
theorem sub (f g : Ω → ℝ) : p.avg (fun i => f i - g i) = p.avg f - p.avg g := by
  simp [avg,mul_sub,sum_sub_distrib]
theorem scale (a : ℝ) (f : Ω → ℝ) : p.avg (fun i => a * f i) = a * p.avg f := by
  simp only [avg,mul_sum]
  exact sum_congr rfl fun i _ => mul_left_comm _ _ _
theorem sum_avg {ι : Type} (B : Finset ι) (f : Ω → ι → ℝ) :
    p.avg (fun i => ∑ b ∈ B, f i b) = ∑ b ∈ B, p.avg (fun i => f i b) := by
  simp only [avg,mul_sum]
  rw [sum_comm]
theorem avg_card (S : Ω → Finset A) :
    p.avg (fun i => ((S i).card:ℝ)) = ∑ a, p.pr (fun i => a ∈ S i) := by
  rw [show (fun i => ((S i).card:ℝ)) =
      fun i => ∑ a : A, if a ∈ S i then (1:ℝ) else 0 by
        funext i; simp [← sum_filter]]
  simp only [pr,avg,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun i _ => ?_
  by_cases ha : a ∈ S i <;> simp [ha]
theorem avg_mass (S : Ω → Finset A) (c : A → ℝ) :
    p.avg (fun i => mass c (S i)) = ∑ a, c a * p.pr (fun i => a ∈ S i) := by
  simp only [mass_univ,wt]
  rw [sum_avg p _ (fun i a => if a ∈ S i then c a else 0)]
  apply sum_congr rfl
  intro a _
  unfold pr
  rw [← scale]
  simp [mul_ite]
theorem min_le {f : Ω → ℝ} {a : ℝ} (h : ∀ i, a ≤ f i) : a ≤ p.avg f := by
  simpa using p.mono (f := fun _ => a) h

theorem exists_le (p : Law Ω) (f : Ω → ℝ) : ∃ i, f i ≤ p.avg f := by
  have ne : (univ : Finset Ω).Nonempty := by
    by_contra hn
    have ho := p.one
    rw [not_nonempty_iff_eq_empty.mp hn, sum_empty] at ho
    norm_num at ho
  obtain ⟨i,_,h⟩ := exists_min_image univ f ne
  exact ⟨i,p.min_le (fun j => h j (mem_univ _))⟩

theorem marginal_cost (x c : A → ℝ) (hn : ∀ a, 0 ≤ c a) (S : Ω → Finset A)
    (bound : ∀ a, 2 * p.pr (fun i => a ∈ S i) ≤ x a) :
    2 * p.avg (fun i => mass c (S i)) ≤ cost c x := by
  rw [avg_mass,mul_sum]
  apply sum_le_sum
  intro a _
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (bound a) (hn a)

theorem hits (R : Finset A) (H : Ω → Finset A)
    (hits : ∀ a ∉ R, 1 ≤ 2 * p.pr (fun i => a ∈ H i)) :
    (Fintype.card A:ℝ) - R.card ≤ 2 * p.avg (fun i => ((H i).card:ℝ)) := by
  rw [avg_card, mul_sum]
  have hh : ∀ a ∈ univ \ R, (1:ℝ) ≤ 2 * p.pr (fun i => a ∈ H i) :=
    fun a ha => hits a (mem_sdiff.mp ha).2
  have lower := sum_le_sum hh
  simp only [sum_const,nsmul_eq_mul,mul_one,card_sdiff (subset_univ R),card_univ,
    Nat.cast_sub (card_le_univ _)] at lower
  refine lower.trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) ?_)
  intro a _ _
  apply mul_nonneg (by norm_num)
  exact sum_nonneg fun i _ => mul_nonneg (p.nonneg i) (by dsimp; split <;> norm_num)

theorem visits (Y : G → ℝ) (vis : Ω → Finset G)
    (visit : ∀ g, Y g ≤ 2 * p.pr (fun i => g ∈ vis i)) :
    ∑ g, Y g ≤ 2 * p.avg (fun i => ((vis i).card:ℝ)) := by
  rw [avg_card,mul_sum]
  exact sum_le_sum fun g _ => visit g

/-- Bound on the expected *certified* number of independent connections.
This sum does not assume independence of the events. -/
theorem certified (R : Finset A) (H : Ω → Finset A) (Y : G → ℝ) (vis : Ω → Finset G)
    (hits : ∀ a ∉ R, 1 ≤ 2 * p.pr (fun i => a ∈ H i))
    (visit : ∀ g, Y g ≤ 2 * p.pr (fun i => g ∈ vis i)) :
    (Fintype.card A : ℝ) - R.card + ∑ g, Y g ≤
      2 * p.avg (fun i => ((H i).card:ℝ) + ((vis i).card:ℝ)) := by
  rw [add,mul_add]
  exact add_le_add (p.hits R H hits) (p.visits Y vis visit)

end Law
end PathTSP
