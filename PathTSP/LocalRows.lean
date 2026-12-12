import PathTSP.Spacing
import PathTSP.Small
open Finset
open scoped Classical
noncomputable section
namespace PathTSP.Net

variable {V E : Type} [Fintype V] [Fintype E]
    {G : Net V E} {a b : V} {w : E → ℝ} {r D : ℝ} {p q : Law (Finset E)}
    {A B S : Finset V} {K L J C : Finset E} {f : E}

variable {v : V} {d : E → ℝ} {i j : E} {T : Finset (Finset V)}

def Half (G : Net V E) (w : E → ℝ) (v : V) (i : E) : Prop :=
  i ∈ G.δ {v} ∧ 0 < w i ∧ G.val w {v} = 2 * w i

def Obey (G : Net V E) (w d : E → ℝ) (v : V) : Prop :=
  ∀ i, G.Half w v i → G.val d {v} = 2 * d i

def Reduced (G : Net V E) (a b : V) (w : E → ℝ) (r : ℝ) : Prop :=
  G.LastBad a b w r ∧ G.Smaller ∧ 1 < Fintype.card V

theorem Reduced.deg (h : G.Reduced a b w r) (v : V) : 3 ≤ G.deg w v :=
  h.1.ok.degree h.2.1 h.1.bad h.2.2 v

theorem Reduced.sum (h : G.Reduced a b w r) :
    3 * Fintype.card V ≤ 2 * (supp w).card := by
  have e := sum_le_sum (s := univ) (fun v _ => h.deg v)
  simpa [Nat.mul_comm] using e.trans (handshake G w)

theorem strict_mass (hn : ∀ i, 0 ≤ w i) (inc : K ⊂ L) (pos : ∀ i ∈ L, 0 < w i) :
    mass w K < mass w L := by
  obtain ⟨e,he,ne⟩ := not_subset.mp inc.2
  calc
    mass w K < mass w (insert e K) := by
      unfold mass; rw [sum_insert ne]; exact lt_add_of_pos_left _ (pos e he)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (insert_subset he inc.1) (fun i _ _ => hn i)

theorem Reduced.unique (h : G.Reduced a b w r)
    (hi : G.Half w v i) (hj : G.Half w v j) : i = j := by
  by_contra no
  have hn : i ≠ j := no
  let C := positive w (G.δ {v})
  have inc : ({i,j} : Finset E) ⊂ C := by
    have sub : ({i,j} : Finset E) ⊆ C := by
      rw [insert_subset_iff,singleton_subset_iff]
      exact ⟨mem_positive.mpr ⟨hi.1,hi.2.1⟩,mem_positive.mpr ⟨hj.1,hj.2.1⟩⟩
    have gt : ({i,j} : Finset E).card < C.card := by
      have e : 3 ≤ C.card := h.deg v
      simp [hn];omega
    exact ⟨sub,fun incl => (not_le_of_gt gt) (card_le_card incl)⟩
  have less : mass w {i,j} < mass w C :=
    strict_mass h.1.ok.nn inc (fun e he => (mem_positive.mp he).2)
  have eq : G.val w {v} = mass w C := mass_pos_set h.1.ok.nn _
  rw [show mass w {i,j} = w i + w j by simp [mass,hn]] at less
  linarith [hi.2.2,hj.2.2]

theorem Reduced.dir (h : G.Reduced a b w r)
    (sd : Supported (supp w) d)
    (pts : ∀ v, G.Obey w d v)
    (tm : ∀ S, G.Tight a b w r S → G.val d S = 0) : G.Tangent a b w r d 0 := by
  apply h.1.ok.tangent sd _ tm
  intro S e he pos eq
  have small : S.card < 2 ∨ (univ \ S).card < 2 := by
    by_contra! n
    exact h.1.bad (h.1.ok.split h.2.1 n.1 n.2 he eq)
  have aux (U : Finset V) (hu : U.card < 2) (hu' : G.δ S = G.δ U) :
      G.val d S = 2 * d e := by
    rw [val,hu'] at eq ⊢
    rw [hu'] at he
    have p : U.Nonempty := by
      by_contra hn
      rw [not_nonempty_iff_eq_empty.mp hn] at he
      simp at he
    have po := card_pos.mpr p
    obtain ⟨v,rfl⟩ := card_eq_one.mp (show U.card = 1 by omega)
    exact pts v e ⟨he,pos,eq⟩
  rcases small with l|l
  · exact aux S l rfl
  · exact aux _ l (G.δ_compl S).symm

def vRow (G : Net V E) (w : E → ℝ) (v : V) : Row E :=
  if ex : ∃ i, G.Half w v i then balanceRow (G.δ {v}) ex.choose else measureRow ∅

theorem Reduced.count (h : G.Reduced a b w r) (X : Finset V)
    (R : Finset (Finset E))
    (ok : ∀ d, Supported (supp w) d → (∀ v ∈ X, G.Obey w d v) →
      (∀ L ∈ R, mass d L = 0) → G.Tangent a b w r d 0 ∧ (r = 0 → mass d univ = 0)) :
    (supp w).card ≤ X.card + R.card := by
  let L := X.image (G.vRow w) ∪ R.image measureRow
  have det : Determines (supp w) L := by
    intro d sd ker
    have ob (v) (hv : v ∈ X) : G.Obey w d v := by
      intro e he
      have z := ker (G.vRow w v) (mem_union_left _ (mem_image_of_mem _ hv))
      have ex : ∃ i, G.Half w v i := ⟨e,he⟩
      rw [vRow,dif_pos ex,h.unique ex.choose_spec he] at z
      exact sub_eq_zero.mp z
    have rs (L) (hl : L ∈ R) : mass d L = 0 :=
      ker (measureRow L) (mem_union_right _ (mem_image_of_mem _ hl))
    obtain ⟨hd,hs⟩ := ok d sd ob rs
    exact h.1.rigid hd hs
  exact det.bound.trans ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))

theorem Reduced.two_impossible (h : G.Reduced a b w r)
    (n : Fintype.card V = 2) : False := by
  let C := if r = 0 then (univ : Finset E) else G.δ {a}
  have hi : (supp w).card ≤ ({a} : Finset V).card + ({C} : Finset (Finset E)).card := by
    apply h.count
    intro d sd ob rs
    have z := rs C (mem_singleton_self _)
    have pts (v) : G.Obey w d v := by
      have eq : G.δ {v} = G.δ {a} := by
        by_cases e : v = a
        · rw [e]
        · exact small_twins n e
      have o := ob a (mem_singleton_self _)
      simpa only [Obey,Half,val,eq] using o
    refine ⟨h.dir sd pts ?_,fun e => by simpa [C,e] using z⟩
    intro S hs
    by_cases e : r = 0
    · exact zero_on sd h.1.ok.nn (by rw [← val,hs.2.2,e,mul_zero])
    have mem := hs.1
    have l : S.card < Fintype.card V := by
      rw [← card_univ]; exact card_lt_card ⟨subset_univ _,fun f => hs.2.1 (f (mem_univ _))⟩
    have eq : S = {a} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr mem)
      (by rw [card_singleton]; omega)).symm
    rw [eq]
    simpa [C,e] using z
  simp only [card_singleton] at hi
  have rank := h.sum
  omega

theorem Reduced.positive (h : G.Reduced a b w r) : 0 < r := by
  rcases h.1.ok.pos.eq_or_lt with z|z
  · have hi : (supp w).card ≤ (univ : Finset V).card +
        ({univ} : Finset (Finset E)).card := by
      apply h.count
      intro d sd ob rs
      refine ⟨h.dir sd (fun v => ob v (mem_univ v)) ?_,fun _ => rs _ (mem_singleton_self _)⟩
      intro S hs
      exact zero_on sd h.1.ok.nn (by rw [← val,hs.2.2,← z,mul_zero])
    rw [card_univ,card_singleton] at hi
    have rank := h.sum
    have hv := h.2.2
    exact False.elim (h.two_impossible (by omega))
  · exact z

theorem Reduced.chain_count (h : G.Reduced a b w r) (c : G.Chain a b w r T) (X : Finset V)
    (ok : ∀ d, Supported (supp w) d → (∀ v ∈ X, G.Obey w d v) →
      (∀ S ∈ T, G.val d S = 0) → ∀ v, G.Obey w d v) :
    (supp w).card ≤ X.card + T.card := by
  refine (h.count X (T.image G.δ) ?_).trans (Nat.add_le_add_left card_image_le _)
  intro d sd ob z
  have ht : ∀ S ∈ T, G.val d S = 0 := fun _ e => z _ (mem_image_of_mem _ e)
  exact ⟨h.dir sd (ok d sd ob ht) (c.spans h.1.ok sd ht),
    fun hr => False.elim (h.positive.ne hr.symm)⟩

end PathTSP.Net
