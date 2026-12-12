import PathTSP.Basic
open Finset
open scoped Classical
noncomputable section
namespace PathTSP

variable {I : Type} [Fintype I]

def active (u : I → ℝ) := univ.filter fun i => u i = 0

theorem bump {u d : I → ℝ} (hn : ∀ i, 0 ≤ u i)
    (he : ∀ i, u i = 0 → d i = 0) (neg : ∃ i, d i < 0) :
    ∃ t : ℝ, 0 < t ∧ (∀ i, 0 ≤ u i + t * d i) ∧
      (active u).card < (active (fun i => u i + t * d i)).card := by
  let S := univ.filter fun i => d i < 0
  obtain ⟨k,hk⟩ := neg
  have ne : S.Nonempty := ⟨k,mem_filter.mpr ⟨mem_univ _,hk⟩⟩
  obtain ⟨i,hi,hmin⟩ := exists_min_image S (fun j => u j / (-d j)) ne
  have dn := (mem_filter.mp hi).2
  have pos := (hn i).lt_of_ne fun e => dn.ne (he i e.symm)
  let t := u i / (-d i)
  have ht : 0 < t := div_pos pos (neg_pos.mpr dn)
  refine ⟨t,ht,?_,card_lt_card ?_⟩
  · intro j
    rcases lt_or_ge (d j) 0 with e|e
    · have b : t * -d j ≤ u j :=
        (le_div_iff₀ (neg_pos.mpr e)).mp (hmin _ (mem_filter.mpr ⟨mem_univ _,e⟩))
      linarith
    · exact add_nonneg (hn j) (mul_nonneg ht.le e)
  · constructor
    · intro j hj
      have val := (mem_filter.mp hj).2
      exact mem_filter.mpr ⟨mem_univ _,by dsimp; rw [he _ val,val];ring⟩
    · intro h
      have z : t * -d i = u i := div_mul_cancel₀ _ (ne_of_gt (neg_pos.mpr dn))
      have mem : i ∈ active (fun j => u j + t * d j) :=
        mem_filter.mpr ⟨mem_univ _,by dsimp; linarith⟩
      exact pos.ne' (mem_filter.mp (h mem)).2

theorem segment {u d : I → ℝ} (hn : ∀ i, 0 ≤ u i)
    (he : ∀ i, u i = 0 → d i = 0) (neg : ∃ i, d i < 0) (pos : ∃ i, 0 < d i) :
    ∃ l r : ℝ, l < 0 ∧ 0 < r ∧
      (∀ i, 0 ≤ u i + l * d i) ∧ (∀ i, 0 ≤ u i + r * d i) ∧
      (active u).card < (active (fun i => u i + l*d i)).card ∧
      (active u).card < (active (fun i => u i + r*d i)).card := by
  obtain ⟨r,hr,pr,er⟩ := bump hn he neg
  obtain ⟨j,hj⟩ := pos
  obtain ⟨l,hl,pl,el⟩ := bump (d := fun i => -d i) hn
    (fun i h => by dsimp; rw [he i h, neg_zero]) ⟨j,neg_neg_of_pos hj⟩
  refine ⟨-l,r,neg_neg_of_pos hl,hr,?_,pr,?_,er⟩
  · simpa [neg_mul] using pl
  · simpa [neg_mul] using el

theorem between {l r : ℝ} (hl : l < 0) (hr : 0 < r) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ ∀ a d : ℝ, (1-t)*(a+l*d)+t*(a+r*d) = a := by
  have h : 0 < r-l := by linarith
  let t := -l/(r-l)
  have eq : t*(r-l) = -l := div_mul_cancel₀ _ h.ne'
  refine ⟨t,(div_pos (neg_pos.mpr hl) h).le,(div_le_iff₀ h).mpr (by linarith),?_⟩
  intro a d
  linear_combination d * eq

theorem last_face {X : Type} (F : X → I → ℝ) (bad : X → Prop)
    (hex : ∃ x, bad x) :
    ∃ x, bad x ∧ ∀ y, (active (F x)).card < (active (F y)).card → ¬ bad y := by
  let S := univ.filter (fun A : Finset I => ∃ x, bad x ∧ active (F x) = A)
  obtain ⟨x,hx⟩ := hex
  have ne : S.Nonempty := ⟨active (F x),mem_filter.mpr ⟨mem_univ _,x,hx,rfl⟩⟩
  obtain ⟨A,hA,hm⟩ := exists_max_image S Finset.card ne
  obtain ⟨z,hz,eq⟩ := (mem_filter.mp hA).2
  refine ⟨z,hz,fun y gt hy => ?_⟩
  rw [eq] at gt
  exact (not_le_of_gt gt) (hm _ (mem_filter.mpr ⟨mem_univ _,y,hy,rfl⟩))

end PathTSP
