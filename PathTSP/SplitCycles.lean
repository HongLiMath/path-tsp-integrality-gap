import PathTSP.Circuit
open Finset
open scoped Classical
noncomputable section
namespace PathTSP.Cycles
variable {V E : Type} [Fintype V] [Fintype E] {g : Graph V E}
    {s t v a b : V} {K J L : Finset E} {e f : E} {w : E → ℝ} {A : Finset V}


def family (g : Graph V E) := univ.filter (Cycle g)

structure Refinement (g : Graph V E) (K : Finset E) (weight : Finset E → ℝ) : Prop where
  nn : ∀ C ∈ family g, 0 ≤ weight C
  edge : ∀ e, portion (family g) weight (fun C => e ∈ C) = if e ∈ K then 1 else 0

theorem remaining (u : EvenCuts g K) (q : J ⊆ K) (t : EvenCuts g J) :
    EvenCuts g (K \ J) := by
  have eq : flip K J = K \ J := by rw [flip,sdiff_eq_empty_iff_subset.mpr q,union_empty]
  intro S
  have l := flip_count K J (cut g S)
  rw [eq] at l
  have v := u S
  have w := t S
  omega

theorem split_even (u : EvenCuts g K) : ∃ weight, Refinement g K weight := by
  induction K using Finset.strongInductionOn with
  | _ K ih =>
    by_cases ne : K.Nonempty
    · obtain ⟨J,q,c⟩ := extract u ne
      obtain ⟨i,hi⟩ := c.nonempty
      have lt : K \ J ⊂ K := ⟨sdiff_subset,fun h => (mem_sdiff.mp (h (q hi))).2 hi⟩
      obtain ⟨f,k⟩ := ih _ lt (remaining u q c.even)
      have m : J ∈ family g := mem_filter.mpr ⟨mem_univ _,c.cycle⟩
      refine ⟨fun L => f L + if J = L then 1 else 0,
        fun C z => add_nonneg (k.nn _ z) (by split <;> norm_num),fun e => ?_⟩
      calc
        _ = portion (family g) f (fun C => e ∈ C) +
            ∑ C ∈ family g, if J = C then (if e ∈ C then (1:ℝ) else 0) else 0 := by
          rw [portion,portion,← sum_add_distrib]
          apply sum_congr rfl
          intro C _
          by_cases a : e ∈ C <;> by_cases b : J = C <;> simp [a,b]
        _ = _ := by
          simp only [k.edge,sum_ite_eq,m,if_true]
          by_cases z : e ∈ J
          · simp [z,q z]
          simp [z]
    rw [not_nonempty_iff_eq_empty.mp ne]
    exact ⟨fun _ => 0,fun _ _ => le_rfl,fun e => by simp [portion]⟩

variable {μ : Finset E → ℝ}

theorem Refinement.meets (k : Refinement g K μ) (B : Finset E) :
    (if Meets K B then 1 else 0) ≤ portion (family g) μ (fun C => Meets C B) := by
  split
  · rename_i m
    obtain ⟨i,h,b⟩ := m
    have e := k.edge i
    rw [if_pos h] at e
    rw [← e]
    refine sum_le_sum fun C z => ?_
    by_cases n : i ∈ C
    · rw [if_pos n,if_pos (show Meets C B from ⟨i,n,b⟩)]
    rw [if_neg n]
    split
    · exact k.nn _ z
    exact le_rfl
  exact sum_nonneg fun C z => by split;exact k.nn _ z;exact le_rfl


theorem mixed (f : Finset E → Finset E → ℝ) (P : Finset E → Prop) :
    portion (family g) (fun C => ∑ K ∈ EvenFamily g, μ K * f K C) P =
    ∑ K ∈ EvenFamily g, μ K * portion (family g) (f K) P := by
  unfold portion
  simp only [mul_sum]
  rw [sum_comm (s:=EvenFamily g)]
  apply sum_congr rfl
  intro i _
  by_cases h : P i <;> simp [h]

/-- Weighted simple cycles realizing every edge exactly and counting
a cycle at most once for each given terminal cut. -/
theorem simple_cover (ne : a ≠ b) (h : Cone g w)
    (r : ∀ S, a ∈ S → b ∉ S → 2 ≤ cap g w S) :
    ∃ u, (∀ C ∈ family g, 0 ≤ u C) ∧
      (∀ i, portion (family g) u (fun C => i ∈ C) = w i) ∧
      ∀ S, a ∈ S → b ∉ S → 1 ≤ portion (family g) u (fun C => Meets C (cut g S)) := by
  obtain ⟨d,k⟩ := terminal_cover g w a b ne h r
  have z (K : Finset E) : ∃ f, K ∈ EvenFamily g → Refinement g K f := by
    by_cases p : K ∈ EvenFamily g
    · obtain ⟨u,y⟩ := split_even (mem_filter.mp p).2
      exact ⟨u,fun _ => y⟩
    exact ⟨0,fun q => False.elim (p q)⟩
  choose f hf using z
  refine ⟨fun C => ∑ K ∈ EvenFamily g, d K * f K C,?_,?_,?_⟩
  · exact fun C m => sum_nonneg fun K p => mul_nonneg (k.nn _ p) ((hf K p).nn _ m)
  · intro i
    rw [mixed,← k.decomp i]
    refine sum_congr rfl fun K p => ?_
    rw [(hf K p).edge]
    split <;> simp
  intro S s t
  rw [mixed]
  apply (k.hits S s t).trans
  refine sum_le_sum fun K p => ?_
  have u := mul_le_mul_of_nonneg_left ((hf K p).meets (cut g S)) (k.nn K p)
  by_cases y : Meets K (cut g S) <;> simpa [y] using u

end PathTSP.Cycles
