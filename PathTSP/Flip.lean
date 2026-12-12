import PathTSP.Visit
open Finset
open scoped Classical
noncomputable section
namespace PathTSP
variable {V E : Type} [Fintype V] [Fintype E]

def flip (J K : Finset E) : Finset E := (J \ K) ∪ (K \ J)
def EvenCuts (g : Graph V E) (K : Finset E) : Prop :=
  ∀ S : Finset V, (K ∩ cut g S).card % 2 = 0

def IsJoin (g : Graph V E) (Q : Finset V) (J : Finset E) : Prop :=
  ∀ S : Finset V, (J ∩ cut g S).card % 2 = (Q ∩ S).card % 2

theorem flip_count (J K C : Finset E) :
    (flip J K ∩ C).card + 2 * ((J ∩ C) ∩ (K ∩ C)).card =
    (J ∩ C).card + (K ∩ C).card := by
  let A := J ∩ C
  let B := K ∩ C
  have ueq : flip J K ∩ C = (A ∪ B) \ (A ∩ B) := by
    ext
    simp only [A,B,flip,mem_union,mem_inter,mem_sdiff]
    tauto
  have h := card_union_add_card_inter A B
  have hs : A ∩ B ⊆ A ∪ B := fun _ he => mem_union_left _ (mem_inter.mp he).1
  have h' := card_sdiff_add_card_eq_card hs
  rw [ueq]
  change ((A ∪ B) \ (A ∩ B)).card + 2 * (A ∩ B).card = A.card + B.card
  omega

theorem IsJoin.toggle {g : Graph V E} {Q : Finset V} {J K : Finset E}
    (hj : IsJoin g Q J) (hk : EvenCuts g K) : IsJoin g Q (flip J K) := by
  intro S
  have a := hj S
  have b := hk S
  have c := flip_count J K (cut g S)
  omega

theorem flip_meets {J K C : Finset E} (h : ¬ Meets J C) (k : Meets K C) :
    Meets (flip J K) C := by
  obtain ⟨e,he,hc⟩ := k
  exact ⟨e,mem_union_right _ (mem_sdiff.mpr ⟨he,fun hj => h ⟨e,hj,hc⟩⟩),hc⟩

def signedPrice (d : E → ℝ) (J : Finset E) (e : E) := if e ∈ J then -d e else d e
def residual (y : E → ℝ) (J : Finset E) (e : E) := if e ∈ J then 2-y e else y e

theorem flip_cost (d : E → ℝ) (J K : Finset E) :
    mass d (flip J K) = mass d J + mass (signedPrice d J) K := by
  simp only [mass_univ, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases a : i ∈ J <;> by_cases b : i ∈ K <;>
    simp [wt,flip,signedPrice,a,b]

theorem residual_cost (d y : E → ℝ) (J : Finset E) :
    cost (signedPrice d J) (residual y J) = cost d y - 2 * mass d J := by
  rw [mass_univ]
  unfold cost
  rw [mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  by_cases h : i ∈ J <;> simp [signedPrice,residual,wt,h] <;> ring

def Cone (g : Graph V E) (w : E → ℝ) : Prop :=
  (∀ i, 0 ≤ w i) ∧ (∀ S : Finset V, ∀ i ∈ cut g S, 2 * w i ≤ cap g w S)

structure UnitCover (g : Graph V E) (y : E → ℝ) : Prop where
  box : ∀ e, 0 ≤ y e ∧ y e ≤ 1
  cover : ∀ S : Finset V, proper S → 2 ≤ cap g y S

theorem UnitCover.residual_cone {g : Graph V E} {y : E → ℝ} (hy : UnitCover g y)
    (J : Finset E) : Cone g (residual y J) ∧
      ∀ S : Finset V, proper S → 2 ≤ cap g (residual y J) S := by
  let w := residual y J
  have inc (e : E) : y e ≤ w e := by
    unfold w residual
    split <;> linarith [(hy.box e).2]
  have lo (S : Finset V) (hs : proper S) : 2 ≤ cap g w S :=
    (hy.cover S hs).trans (sum_le_sum (fun i _ => inc i))
  refine ⟨⟨fun e => (hy.box e).1.trans (inc e),?_⟩,lo⟩
  intro S i hi
  have hs : proper S := by
    by_cases ha : g.src i ∈ S
    · exact proper_of_in_out ha (fun h => mem_cut.mp hi (iff_of_true ha h))
    · have hb : g.dst i ∈ S := by
        by_contra h
        exact mem_cut.mp hi (iff_of_false ha h)
      exact proper_of_in_out hb ha
  have add : w i - y i ≤ cap g w S - cap g y S := by
    simp only [cap,mass,← sum_sub_distrib]
    exact single_le_sum (f := fun j => w j - y j) (fun j _ => sub_nonneg.mpr (inc j)) hi
  have sum2 : w i + y i ≤ 2 := by
    unfold w residual
    split <;> linarith [(hy.box i).2]
  change 2 * w i ≤ cap g w S
  linarith [hy.cover S hs]

end PathTSP
