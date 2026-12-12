import PathTSP.TwoCover
import PathTSP.Separation
import Mathlib.Data.Fintype.Sum
open Finset
open scoped Classical
noncomputable section
namespace PathTSP
variable {V E : Type} [Fintype V] [Fintype E] {g : Graph V E}

def Route (g : Graph V E) (J : Finset E) (s t : V) : Prop :=
  ∀ A, (J ∩ cut g A).card % 2 = if separates s t A then 1 else 0

theorem Route.symm {J : Finset E} {s t : V} (h : Route g J s t) : Route g J t s := by
  intro A
  rw [h]
  by_cases p : s ∈ A <;> by_cases q : t ∈ A <;> simp [separates,p,q]

theorem Route.trans {J K : Finset E} {s t u : V} (h : Route g J s t) (k : Route g K t u) :
    Route g (flip J K) s u := by
  intro A
  have b := flip_count J K (cut g A)
  have h₁ := h A
  have h₂ := k A
  by_cases s' : s ∈ A <;> by_cases t' : t ∈ A <;> by_cases u' : u ∈ A <;>
    simp only [separates,s',t',u',not_true_eq_false,not_false_eq_true,iff_true,true_iff,iff_false,
      false_iff,if_true,if_false] at h₁ h₂ ⊢ <;> omega

theorem route_edge (g : Graph V E) (e : E) : Route g {e} (g.src e) (g.dst e) := by
  intro S
  by_cases h : e ∈ cut g S
  · rw [inter_eq_left.mpr (singleton_subset_iff.mpr h), if_pos (show separates _ _ _ from mem_cut.mp h)]
    rfl
  · have he : {e} ∩ cut g S = ∅ := by apply eq_empty_of_forall_not_mem; intro i; simp only [mem_inter,mem_singleton]; rintro ⟨rfl,hi⟩; exact h hi
    rw [he, if_neg (show ¬ separates (g.src e) (g.dst e) S from fun k => h (mem_cut.mpr k))]
    rfl

theorem UnitCover.route {y : E → ℝ} (hy : UnitCover g y) (a b : V) :
    ∃ J, Route g J a b := by
  let S := univ.filter (fun z => ∃ J, Route g J a z)
  have hi : ∀ z, z ∈ S ↔ ∃ J, Route g J a z := by simp [S]
  have ma : a ∈ S := (hi a).mpr ⟨∅,by intro A; simp [separates]⟩
  apply (hi b).mp
  by_contra mb
  have he : cut g S = ∅ := by
    apply eq_empty_of_forall_not_mem
    intro e hx
    apply mem_cut.mp hx
    rw [hi,hi]
    constructor
    · rintro ⟨K,hk⟩; exact ⟨_,hk.trans (route_edge g e)⟩
    · rintro ⟨K,hk⟩; exact ⟨_,hk.trans (route_edge g e).symm⟩
  have h := hy.cover S (proper_of_in_out ma mb)
  norm_num [cap,he,mass] at h

theorem UnitCover.join {y : E → ℝ} (hy : UnitCover g y) (Q : Finset V)
    (even : Q.card % 2 = 0) : ∃ J, IsJoin g Q J := by
  induction Q using Finset.strongInductionOn with
  | _ Q ih =>
    by_cases ne : Q.Nonempty
    · obtain ⟨a,ha⟩ := ne
      have eq₁ := card_erase_add_one ha
      have pos : 0 < (Q.erase a).card := by omega
      obtain ⟨b,hb⟩ := card_pos.mp pos
      have neq := (mem_erase.mp hb).1
      have eq₂ := card_erase_add_one hb
      let R := (Q.erase a).erase b
      have ss : R ⊂ Q := Finset.ssubset_of_ssubset_of_subset (erase_ssubset hb) (erase_subset _ _)
      obtain ⟨J,hj⟩ := ih R ss (by unfold R; omega)
      obtain ⟨K,hk⟩ := hy.route a b
      refine ⟨flip J K,fun S => ?_⟩
      have hh := hj S
      have kk := hk S
      have cc := flip_count J K (cut g S)
      have hr : a ∉ R := by simp [R]
      have hr' : b ∉ R := by simp [R]
      have eq₃ : Q = insert a (insert b R) := by rw [show insert b R = _ from insert_erase hb,insert_erase ha]
      have hR (z : V) (L : Finset V) (hz : z ∉ L) :
          (insert z L ∩ S).card = (L ∩ S).card + if z ∈ S then 1 else 0 := by
        by_cases h : z ∈ S
        · rw [insert_inter_of_mem h,card_insert_of_not_mem (by simp [hz]), if_pos h]
        · rw [insert_inter_of_not_mem h,if_neg h,Nat.add_zero]
      rw [eq₃,hR _ _ (by simp [Ne.symm neq,hr]),hR _ _ hr']
      by_cases i : a ∈ S <;> by_cases j : b ∈ S <;>
        simp [separates,i,j] at kk ⊢ <;> omega
    · rw [not_nonempty_iff_eq_empty.mp ne]
      exact ⟨∅, fun S => by simp⟩

theorem sum_two_extra (f : E ⊕ Bool → ℝ) :
    ∑ i, f i = (∑ e, f (.inl e)) + f (.inr true) + f (.inr false) := by
  have eq : (univ : Finset (E ⊕ Bool)) =
      insert (.inr false) (insert (.inr true) (univ.image Sum.inl)) := by
    ext i
    rcases i with x|b
    · simp
    · cases b <;> simp
  rw [eq,sum_insert (by simp),sum_insert (by simp),sum_image (fun _ _ _ _ h => Sum.inl.inj h)]
  ring

def Joins (g : Graph V E) (Q : Finset V) := {J : Finset E // IsJoin g Q J}
instance join_fin (g : Graph V E) (Q : Finset V) : Fintype (Joins g Q) := by
  unfold Joins; infer_instance

theorem TerminalLemma.law (term : TerminalLemma g) {y : E → ℝ} (hy : UnitCover g y)
    (Q : Finset V) (even : Q.card % 2 = 0) {S T : Finset V} (hs : proper S) (ht : proper T) :
    ∃ p : Law (Joins g Q), (∀ e, 2 * p.pr (fun J => e ∈ J.val) ≤ y e) ∧
      1 ≤ 2 * p.pr (fun J => Meets J.val (cut g S)) ∧
      1 ≤ 2 * p.pr (fun J => Meets J.val (cut g T)) := by
  let col := fun (J : Joins g Q) (i : E ⊕ Bool) => match i with
    | .inl e => 2 * (if e ∈ J.val then (1:ℝ) else 0) - y e
    | .inr true => 1 - 2 * (if Meets J.val (cut g S) then 1 else 0)
    | .inr false => 1 - 2 * (if Meets J.val (cut g T) then 1 else 0)
  have dual : ∀ w : E ⊕ Bool → ℝ, (∀ i, 0 ≤ w i) → ∃ J, ∑ i, w i * col J i ≤ 0 := by
    intro w hw
    let d := fun e => w (.inl e)
    obtain ⟨J,hj,hc⟩ := term.dual hy (hy.join Q even) d hs ht (hw (.inr true)) (hw (.inr false))
    let I : Joins g Q := ⟨J,hj⟩
    refine ⟨I,?_⟩
    rw [sum_two_extra]
    have val : (∑ e, w (.inl e) * col I (.inl e)) = 2 * mass d J - cost d y := by
      rw [mass_univ]
      unfold cost
      rw [mul_sum,← sum_sub_distrib]
      apply sum_congr rfl
      intro e _
      by_cases he : e ∈ J <;> simp [wt,col,I,d,he] <;> ring
    rw [val]
    by_cases u : Meets J (cut g S) <;> by_cases v : Meets J (cut g T) <;>
      simp [col,I,reward,u,v] at hc ⊢ <;> linarith
  obtain ⟨p,hp⟩ := simplex_separate col dual
  refine ⟨p,fun e => ?_,?_,?_⟩
  · have h := hp (.inl e)
    simp only [col,Law.sub,Law.scale,Law.const] at h
    unfold Law.pr
    convert sub_nonpos.mp h using 1
    congr 2
    funext i
    by_cases he : e ∈ i.val <;> simp [he]
  · have h := hp (.inr true)
    simp only [col,Law.sub,Law.scale,Law.const] at h
    exact sub_nonpos.mp h
  · have h := hp (.inr false)
    simp only [col,Law.sub,Law.scale,Law.const] at h
    exact sub_nonpos.mp h

end PathTSP
