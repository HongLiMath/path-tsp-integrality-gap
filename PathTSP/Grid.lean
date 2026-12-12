import PathTSP.Law
open Finset
open scoped Classical
noncomputable section
namespace PathTSP
/-- An integral over cost thresholds is a finite sum. This avoids any
assumption about inputs being strictly positive or having distinct prices. -/
structure Grid (E : Type) (c : E → ℝ) where
  levels : Finset ℝ
  width : ℝ → ℝ
  nn : ∀ a ∈ levels, 0 ≤ width a
  pos : ∀ a ∈ levels, 0 < a
  only : ∀ a ∈ levels, ∃ e, c e = a
  recovers : ∀ e, ∑ h ∈ levels, (if h ≤ c e then width h else 0) = c e

variable {E : Type} [Fintype E] {c : E → ℝ}

theorem discretize (S : Finset ℝ) (hn : ∀ a ∈ S, 0 < a) :
    ∃ w : ℝ → ℝ, (∀ a ∈ S, 0 ≤ w a) ∧
      ∀ a ∈ S, ∑ b ∈ S, (if b ≤ a then w b else 0) = a := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : S.Nonempty
    · let m := S.max' h
      have hm : m ∈ S := max'_mem .. 
      let T := S.erase m
      have inc : T ⊆ S := erase_subset ..
      obtain ⟨w,hw,heq⟩ := ih T (erase_ssubset hm) (fun a ha => hn a (inc ha))
      have bound : mass w T ≤ m := by
        by_cases nt : T.Nonempty
        · have q := heq (T.max' nt) (max'_mem ..)
          have rr : mass w T = T.max' nt := by
            rw [← q]
            exact sum_congr rfl fun b hb => (if_pos (le_max' T b hb)).symm
          rw [rr]
          exact le_max' S _ (inc (max'_mem ..))
        · rw [not_nonempty_iff_eq_empty.mp nt]
          simpa [mass] using (hn m hm).le
      let v : ℝ → ℝ := Function.update w m (m - mass w T)
      have rest (b : ℝ) (hb : b ∈ T) : v b = w b :=
        Function.update_of_ne (mem_erase.mp hb).1 _ _
      refine ⟨v,?_,?_⟩
      · intro a ha
        by_cases am : a = m
        · subst a; simpa [v] using sub_nonneg.mpr bound
        · have at' : a ∈ T := mem_erase.mpr ⟨am,ha⟩
          rw [rest a at']
          exact hw a at'
      · intro a ha
        rw [← sum_erase_add _ _ hm]
        have part : ∑ b ∈ S.erase m, (if b ≤ a then v b else 0) =
            ∑ b ∈ T, (if b ≤ a then w b else 0) := by
          exact sum_congr rfl fun b hb => by rw [rest b hb]
        rw [part]
        by_cases am : a = m
        · subst a
          have all : ∑ b ∈ T, (if b ≤ m then w b else 0) = mass w T :=
            sum_congr rfl fun b hb => if_pos (le_max' S _ (inc hb))
          rw [all,if_pos le_rfl,show v m = m - mass w T by simp [v]]
          ring
        · have alt : a < m := lt_of_le_of_ne (le_max' S a ha) am
          rw [if_neg (not_le.mpr alt),add_zero]
          exact heq a (mem_erase.mpr ⟨am,ha⟩)
    · rw [not_nonempty_iff_eq_empty.mp h]
      exact ⟨fun _ => 0,by simp,by simp⟩

def buildGrid (c : E → ℝ) (hc : ∀ e, 0 ≤ c e) : Grid E c := by
  let S := (univ.image c).filter fun x => 0 < x
  have pos : ∀ a ∈ S, 0 < a := fun a ha => (mem_filter.mp ha).2
  let w := Classical.choose (discretize S pos)
  have hspec := Classical.choose_spec (discretize S pos)
  refine ⟨S,w,hspec.1,pos,?_,?_⟩
  · intro a ha
    obtain ⟨e,_,he⟩ := mem_image.mp (mem_filter.mp ha).1
    exact ⟨e,he⟩
  · intro e
    rcases eq_or_lt_of_le (hc e) with hz | hp
    · rw [← hz]
      exact sum_eq_zero fun b hb => if_neg (not_le.mpr (pos b hb))
    · exact hspec.2 _ (mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ e),hp⟩)

namespace Grid
variable (d : Grid E c)
def integral (f : ℝ → ℝ) : ℝ := ∑ h ∈ d.levels, d.width h * f h
theorem mono {f g : ℝ → ℝ} (le : ∀ h ∈ d.levels, f h ≤ g h) :
    d.integral f ≤ d.integral g :=
  sum_le_sum fun h hh => mul_le_mul_of_nonneg_left (le h hh) (d.nn h hh)
theorem add (f g : ℝ → ℝ) :
    d.integral (fun h => f h + g h) = d.integral f + d.integral g := by
  simp [integral,mul_add,sum_add_distrib]
theorem sub (f g : ℝ → ℝ) :
    d.integral (fun h => f h - g h) = d.integral f - d.integral g := by
  simp [integral,mul_sub,sum_sub_distrib]
theorem scale (a : ℝ) (f : ℝ → ℝ) :
    d.integral (fun h => a * f h) = a * d.integral f := by
  simp only [integral,mul_sum]
  exact sum_congr rfl fun i _ => mul_left_comm _ _ _
theorem price (w : E → ℝ) (S : Finset E) :
    d.integral (fun h => mass w (S.filter fun e => h ≤ c e)) = ∑ e ∈ S, c e * w e := by
  simp only [integral,mass,sum_filter,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  conv => rhs; lhs; rw [← d.recovers e]
  rw [sum_mul]
  apply sum_congr rfl
  intro h _
  split <;> simp
theorem count (S : Finset E) :
    d.integral (fun h => ((S.filter fun e => h ≤ c e).card:ℝ)) = mass c S := by
  simpa [mass] using d.price (fun _ => 1) S
theorem swap {Ω : Type} [Fintype Ω] (p : Law Ω) (f : Ω → ℝ → ℝ) :
    p.avg (fun i => d.integral (f i)) = d.integral (fun h => p.avg (fun i => f i h)) := by
  simp only [Law.avg,integral,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _
end Grid
end PathTSP
