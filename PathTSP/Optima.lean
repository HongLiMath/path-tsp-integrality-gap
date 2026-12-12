import PathTSP.Simple
open Finset
open scoped Classical
noncomputable section
namespace PathTSP
variable {V E : Type} [Fintype V] [Fintype E] {g : Graph V E}
    {s t : V} {x u c : E → ℝ} {F T J : Finset E} {M : Finset (Finset V)}
    {A B L : Finset V}


variable {d : V → V → ℝ}

def lpSet (g : Graph V E) (s t : V) := {x | HK g s t x}

theorem lpCompact (g : Graph V E) (s t : V) : IsCompact (lpSet g s t) := by
  have capcont (S) : Continuous (fun x : E → ℝ => cap g x S) := by unfold cap mass;fun_prop
  have eq : lpSet g s t =
      {x : E → ℝ | s ≠ t ∧ (∀ i, 0 ≤ x i) ∧
        (∀ v, cap g x {v} = if v = s ∨ v = t then 1 else 2) ∧
        (∀ A, proper A → (if separates s t A then 1 else 2 : ℝ) ≤ cap g x A)} := by
    ext x
    exact ⟨fun h => ⟨h.distinct,h.nn,h.deg,h.cuts⟩,fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2⟩⟩
  have closed : IsClosed (lpSet g s t) := by
    rw [eq]
    simp only [Set.setOf_and,Set.setOf_forall]
    refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_))
    · by_cases h : s = t <;> simp [h]
    · exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    · exact isClosed_iInter fun i => isClosed_eq (capcont _) continuous_const
    · exact isClosed_iInter fun A => isClosed_iInter fun h => isClosed_le continuous_const (capcont A)
  exact (isCompact_Icc (a := (0:E → ℝ)) (b := (1:E → ℝ))).of_isClosed_subset closed
    (fun _ h => ⟨h.nn,h.edge_bound⟩)

theorem HK.optimum (h : HK g s t x) (c : E → ℝ) :
    ∃ y, Minimum (HK g s t) (cost c) y := by
  have cont : Continuous (cost c) := by unfold cost;fun_prop
  obtain ⟨y,hy,best⟩ := (lpCompact g s t).exists_isMinOn ⟨x,h⟩ cont.continuousOn
  exact ⟨y,hy,fun a ha => best ha⟩

def boundedLists (V : Type) [Fintype V] : ℕ → Finset (List V)
  | 0 => {[]}
  | n+1 => insert [] (univ.biUnion fun v => (boundedLists V n).image (List.cons v))

theorem bounded {n : ℕ} (l : List V) (hl : l.length ≤ n) : l ∈ boundedLists V n := by
  induction n generalizing l with
  | zero => cases l <;> simp_all [boundedLists]
  | succ n ih =>
    cases l with
    | nil => simp [boundedLists]
    | cons v l =>
      rw [boundedLists]
      exact mem_insert_of_mem (mem_biUnion.mpr ⟨v,mem_univ _,
        mem_image_of_mem _ (ih l (Nat.le_of_succ_le_succ hl))⟩)

theorem Hamilton.optimum {l : List V} (h : Hamilton s t l) (d : V → V → ℝ) :
    ∃ r, Minimum (Hamilton s t) (lengthOf d s t) r := by
  let H := (boundedLists V (Fintype.card V)).filter (Hamilton s t)
  have all (r) (hr : Hamilton s t r) : r ∈ H :=
    mem_filter.mpr ⟨bounded r hr.2.1.length_le_card,hr⟩
  obtain ⟨r,hr,lo⟩ := exists_min_image H (lengthOf d s t) ⟨l,all l h⟩
  exact ⟨r,(mem_filter.mp hr).2,fun a ha => lo a (all a ha)⟩

theorem HK.cost_positive (h : HK g s t x) (hc : ∀ e, 0 < c e) :
    0 < cost c x := by
  have pos : ∃ e, 0 < x e := by
    by_contra! no
    have le : cap g x {s} ≤ 0 := sum_nonpos fun i _ => no i
    have deg := h.deg s
    simp at deg
    linarith
  obtain ⟨i,hi⟩ := pos
  have b : c i * x i ≤ cost c x :=
    single_le_sum (f := fun e => c e*x e) (fun e _ => mul_nonneg (hc e).le (h.nn e)) (mem_univ i)
  exact (mul_pos (hc i) hi).trans_le b

theorem cost_nn (hc : ∀ e, 0 ≤ c e) (hx : ∀ e, 0 ≤ x e) : 0 ≤ cost c x :=
  sum_nonneg fun e _ => mul_nonneg (hc e) (hx e)

end PathTSP
