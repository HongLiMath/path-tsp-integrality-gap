import PathTSP.Flip
open Finset
open scoped Classical
noncomputable section
namespace PathTSP

def portion {A : Type} (L : Finset A) (μ : A → ℝ) (P : A → Prop) :=
  ∑ a ∈ L, if P a then μ a else 0

theorem min_hit {A : Type} (L : Finset A) (μ d : A → ℝ) (P : A → Prop)
    (cov : 1 ≤ portion L μ P) :
    ∃ a ∈ L, P a ∧ ∀ b ∈ L, P b → d a ≤ d b := by
  have ne : (L.filter P).Nonempty := by
    by_contra hn
    have he := not_nonempty_iff_eq_empty.mp hn
    unfold portion at cov
    rw [← sum_filter,he,sum_empty] at cov
    linarith
  obtain ⟨a,ha,hmin⟩ := exists_min_image (L.filter P) d ne
  exact ⟨a,(mem_filter.mp ha).1,(mem_filter.mp ha).2,
    fun b hb hp => hmin b (mem_filter.mpr ⟨hb,hp⟩)⟩

/-- Charge the cheapest first hit to all objects hitting the first set.
Only the residual price of the cheapest second hit is then needed. -/
theorem pair_cover {A : Type} (L : Finset A) (μ d : A → ℝ) (P Q : A → Prop)
    (hn : ∀ a ∈ L, 0 ≤ μ a) (hd : ∀ a ∈ L, 0 ≤ d a)
    (p : 1 ≤ portion L μ P) (q : 1 ≤ portion L μ Q) :
    (∃ b ∈ L, P b ∧ Q b ∧ d b ≤ ∑ i ∈ L, μ i * d i) ∨
    (∃ a ∈ L, ∃ b ∈ L, P a ∧ ¬ P b ∧ Q b ∧ d a + d b ≤ ∑ i ∈ L, μ i * d i) := by
  obtain ⟨a,ha,hp,hmin⟩ := min_hit L μ d P p
  let r := fun i => d i - (if P i then d a else 0)
  have nr (i) (hi : i ∈ L) : 0 ≤ r i := by
    unfold r
    split
    · exact sub_nonneg.mpr (hmin i hi ‹_›)
    · simpa using hd i hi
  obtain ⟨b,hb,hq,hmin'⟩ := min_hit L μ r Q q
  have total : d a + r b ≤ ∑ i ∈ L, μ i * d i := by
    calc
      _ ≤ portion L μ P * d a + portion L μ Q * r b := by
        exact add_le_add (le_mul_of_one_le_left (hd _ ha) p)
          (le_mul_of_one_le_left (nr _ hb) q)
      _ ≤ _ := by
        unfold portion
        rw [sum_mul,sum_mul,← sum_add_distrib]
        refine sum_le_sum fun i hi => ?_
        have rr : (if Q i then μ i else 0) * r b ≤ μ i * r i := by
          by_cases qq : Q i
          · rw [if_pos qq]; exact mul_le_mul_of_nonneg_left (hmin' i hi qq) (hn i hi)
          · rw [if_neg qq,zero_mul]; exact mul_nonneg (hn i hi) (nr i hi)
        apply (add_le_add le_rfl rr).trans
        by_cases pp : P i <;> simp [r,pp] <;> linarith
  by_cases pb : P b
  · exact Or.inl ⟨b,hb,pb,hq,by simpa [r,pb] using total⟩
  · exact Or.inr ⟨a,ha,b,hb,hp,pb,hq,by simpa [r,pb] using total⟩

variable {E V : Type} [Fintype E] [Fintype V]
def EvenFamily (g : Graph V E) : Finset (Finset E) :=
  univ.filter (EvenCuts g)

structure RingCover (g : Graph V E) (w : E → ℝ) (a b : V) (μ : Finset E → ℝ) : Prop where
  nn : ∀ K ∈ EvenFamily g, 0 ≤ μ K
  decomp : ∀ e, portion (EvenFamily g) μ (fun K => e ∈ K) = w e
  hits : ∀ S, a ∈ S → b ∉ S → 1 ≤ portion (EvenFamily g) μ (fun K => Meets K (cut g S))

def TerminalLemma (g : Graph V E) : Prop :=
  ∀ (w : E → ℝ) (a b : V), a ≠ b → Cone g w →
    (∀ S, a ∈ S → b ∉ S → 2 ≤ cap g w S) → ∃ μ, RingCover g w a b μ

theorem RingCover.cost_sum {g : Graph V E} {w : E → ℝ} {a b : V} {μ : Finset E → ℝ}
    (h : RingCover g w a b μ) (d : E → ℝ) :
    ∑ K ∈ EvenFamily g, μ K * mass d K = cost d w := by
  simp only [mass_univ,mul_sum]
  rw [sum_comm]
  unfold cost
  refine sum_congr rfl fun e _ => ?_
  rw [← h.decomp e]
  unfold portion
  rw [mul_sum]
  apply sum_congr rfl
  intro K _
  by_cases he : e ∈ K <;> simp [wt,he,mul_comm]

theorem common_pair {S T : Finset V} (hs : proper S) (ht : proper T) :
    ∃ a b, separates a b S ∧ separates a b T := by
  obtain ⟨a,ha⟩ := hs.1
  have hne : ∃ b, b ∉ S := by
    by_contra! h
    exact hs.2 (eq_univ_of_forall h)
  obtain ⟨b,hb⟩ := hne
  by_cases sep : separates a b T
  · exact ⟨a,b,fun h => hb (h.mp ha),sep⟩
  have ht' := not_not.mp sep
  have ex : ∃ d, separates a d T := by
    by_cases x : a ∈ T
    · by_contra! no
      exact ht.2 (eq_univ_of_forall (fun d => (not_not.mp (no d)).mp x))
    · obtain ⟨d,hd⟩ := ht.1
      exact ⟨d,fun h => x (h.mpr hd)⟩
  obtain ⟨d,hd⟩ := ex
  by_cases h : d ∈ S
  · exact ⟨d,b,fun k => hb (k.mp h),fun k => hd (ht'.trans k.symm)⟩
  · exact ⟨a,d,fun k => h (k.mp ha),hd⟩

theorem RingCover.cross {g : Graph V E} {w : E → ℝ} {a b : V} {μ : Finset E → ℝ}
    (h : RingCover g w a b μ) {S : Finset V} (ab : separates a b S) :
    1 ≤ portion (EvenFamily g) μ (fun K => Meets K (cut g S)) := by
  by_cases ha : a ∈ S
  · exact h.hits S ha (fun hb => ab (iff_of_true ha hb))
  · have hb : b ∈ S := by
      by_contra hn
      exact ab (iff_of_false ha hn)
    simpa only [cut_complement] using h.hits (univ \ S) (by simp [ha]) (by simp [hb])

variable {g : Graph V E} {y : E → ℝ} {Q : Finset V}

/-- In this lemma the original join avoids neither, either or both cuts.
We ask the replacement pair to cover *both*, with no lost old rewards. -/
theorem TerminalLemma.pair (term : TerminalLemma g) (hy : UnitCover g y)
    (d : E → ℝ) (J : Finset E) (hj : IsJoin g Q J)
    (best : ∀ H, IsJoin g Q H → mass d J ≤ mass d H)
    {S T : Finset V} (hs : proper S) (ht : proper T) :
    ∃ H K : Finset E, IsJoin g Q H ∧ IsJoin g Q K ∧
      mass d H + mass d K ≤ cost d y ∧
      (Meets H (cut g S) ∨ Meets K (cut g S)) ∧
      (Meets H (cut g T) ∨ Meets K (cut g T)) := by
  let U := if Meets J (cut g S) then T else S
  let W := if Meets J (cut g T) then U else T
  have pu : proper U := by unfold U; split <;> assumption
  have pw : proper W := by unfold W; split <;> assumption
  obtain ⟨a,b,pa,pb⟩ := common_pair pu pw
  have ne : a ≠ b := by
    rintro rfl
    exact pa Iff.rfl
  obtain ⟨hc,hl⟩ := hy.residual_cone J
  obtain ⟨μ,hμ⟩ := term _ a b ne hc (fun Z hZ nZ => hl Z (proper_of_in_out hZ nZ))
  let L := EvenFamily g
  let w := signedPrice d J
  have hjoin (A) (ha : A ∈ L) : IsJoin g Q (flip J A) :=
    hj.toggle (mem_filter.mp ha).2
  have hcost (A) (ha : A ∈ L) : 0 ≤ mass w A := by
    have h := best _ (hjoin A ha)
    rw [flip_cost] at h
    exact (le_add_iff_nonneg_right _).mp h
  have bound := hμ.cost_sum w
  unfold w at bound
  rw [residual_cost] at bound
  have one (K : Finset E) (hk : IsJoin g Q K) (hk' : mass d J + mass d K ≤ cost d y)
      (h1 : ¬ Meets J (cut g S) → Meets K (cut g U))
      (h2 : ¬ Meets J (cut g T) → Meets K (cut g W)) :
      ∃ H K : Finset E, IsJoin g Q H ∧ IsJoin g Q K ∧
      mass d H + mass d K ≤ cost d y ∧
      (Meets H (cut g S) ∨ Meets K (cut g S)) ∧
      (Meets H (cut g T) ∨ Meets K (cut g T)) := by
    refine ⟨J,K,hj,hk,hk',?_,?_⟩
    · by_cases h : Meets J (cut g S)
      · exact Or.inl h
      · exact Or.inr (by simpa [U,h] using h1 h)
    · by_cases h : Meets J (cut g T)
      · exact Or.inl h
      · exact Or.inr (by simpa [W,h] using h2 h)
  rcases pair_cover L μ (mass w) (fun A => Meets A (cut g U)) (fun A => Meets A (cut g W))
      hμ.nn hcost (hμ.cross pa) (hμ.cross pb) with
    ⟨A,hA,h1,h2,hval⟩ | ⟨A,hA,B,hB,h1,hnot,h2,hval⟩
  · apply one (flip J A) (hjoin A hA)
    · rw [flip_cost]
      unfold L w at hval
      linarith
    · intro no
      exact flip_meets (by simpa [U,no] using no) h1
    · intro no
      exact flip_meets (by simpa [W,no] using no) h2
  · have diff : W ≠ U := fun h => hnot (h ▸ h2)
    have na : ¬ Meets J (cut g S) := by
      intro h
      apply diff
      simp [W,U,h]
    have nb : ¬ Meets J (cut g T) := by
      intro h
      apply diff
      simp [W,h]
    refine ⟨flip J A,flip J B,hjoin A hA,hjoin B hB,?_,Or.inl ?_,Or.inr ?_⟩
    · rw [flip_cost,flip_cost]
      unfold L w at hval
      linarith
    · exact flip_meets na (by simpa [U,na] using h1)
    · exact flip_meets nb (by simpa [W,nb] using h2)

def reward (H C : Finset E) (v : ℝ) : ℝ := if Meets H C then v else 0

theorem reward_pair {H K C : Finset E} {v : ℝ} (hv : 0 ≤ v)
    (h : Meets H C ∨ Meets K C) : v ≤ reward H C v + reward K C v := by
  unfold reward
  rcases h with h | h <;> simp [h] <;> split <;> linarith

/-- The dual inequality is (22) in the paper. -/
theorem TerminalLemma.dual (term : TerminalLemma g) (hy : UnitCover g y)
    (feas : ∃ J, IsJoin g Q J) (d : E → ℝ)
    {S T : Finset V} (hs : proper S) (ht : proper T)
    {v w : ℝ} (hv : 0 ≤ v) (hw : 0 ≤ w) :
    ∃ H, IsJoin g Q H ∧
      2 * (mass d H - reward H (cut g S) v - reward H (cut g T) w)
        ≤ cost d y - v - w := by
  let L := univ.filter (IsJoin g Q)
  obtain ⟨J,hj⟩ := feas
  obtain ⟨M,hm,hmin⟩ := exists_min_image L (mass d) ⟨J,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  obtain ⟨H,K,hH,hK,hc,h1,h2⟩ := term.pair hy d M (mem_filter.mp hm).2
    (fun A ha => hmin A (mem_filter.mpr ⟨mem_univ _,ha⟩)) hs ht
  by_cases h : 2 * (mass d H - reward H (cut g S) v - reward H (cut g T) w) ≤ cost d y - v - w
  · exact ⟨H,hH,h⟩
  · exact ⟨K,hK,by linarith [reward_pair hv h1,reward_pair hw h2]⟩

end PathTSP
