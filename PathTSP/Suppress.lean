import PathTSP.Fusion
open Finset
open scoped Classical
noncomputable section
namespace PathTSP.Net

variable {V E : Type} [Fintype V] [Fintype E]
    {G : Net V E} {a b : V} {w : E → ℝ} {r D : ℝ} {p q : Law (Finset E)}
    {A B S : Finset V} {K L J C : Finset E} {f : E}

variable {v z : V}

def positive (w : E → ℝ) (C : Finset E) := C.filter (fun e => 0 < w e)
@[simp] theorem mem_positive {e : E} : e ∈ positive w C ↔ e ∈ C ∧ 0 < w e := by
  simp [positive]

theorem mass_pos_set (hn : ∀ e, 0 ≤ w e) (C : Finset E) :
    mass w C = mass w (positive w C) := by
  symm
  apply sum_subset (filter_subset _ _)
  intro i hi hn'
  exact le_antisymm (le_of_not_gt fun h => hn' (mem_positive.mpr ⟨hi,h⟩)) (hn i)

theorem support_only (m : ∀ e, D*p.pr (fun K => e ∈ K) = w e) (hd : 0 < D)
    (hk : 0 < p.w K) (C : Finset E) : K ∩ C ⊆ positive w C := by
  intro i hi
  obtain ⟨h1,h2⟩ := mem_inter.mp hi
  exact mem_positive.mpr ⟨h2,(m i) ▸ mul_pos hd (hk.trans_le (p.pr_lower h1))⟩

def pin (v z : V) (hz : z ≠ v) (i : V) : ↥(univ.erase v) :=
  if h : i = v then ⟨z,mem_erase.mpr ⟨hz,mem_univ _⟩⟩
  else ⟨i,mem_erase.mpr ⟨h,mem_univ _⟩⟩

theorem pin_small (v : V) : (univ.erase v).card < Fintype.card V := by
  have t := card_erase_add_one (mem_univ v)
  rw [card_univ] at t
  omega

theorem pin_pull (hz : z ≠ v) (h : v ∈ S ↔ z ∈ S) :
    pull (pin v z hz) (univ.filter fun i : ↥(univ.erase v) => i.val ∈ S) = S := by
  ext i
  by_cases he : i = v
  · simp [he,pin,h]
  · simp [pin,he]

theorem cut_xor (G : Net V E) (S T : Finset V) :
    G.δ (flip S T) = flip (G.δ S) (G.δ T) := by
  ext e
  simp only [flip,mem_δ,mem_union,mem_sdiff]
  tauto

structure LocalLift (G : Net V E) (v z : V) (w : E → ℝ) (D : ℝ)
    (p q : Law (Finset E)) : Prop where
  mg : ∀ e, D*q.pr (fun K => e ∈ K) = w e
  point : ∀ K, 0 < q.w K → (K ∩ G.δ {v}).card % 2 = 0
  stay : ∀ S : Finset V, (v ∈ S ↔ z ∈ S) → ∀ P : Finset E → Prop,
    q.pr (fun K => P (K ∩ G.δ S)) = p.pr (fun K => P (K ∩ G.δ S))
  force : ∀ S, separates v z S → ∀ K, 0 < q.w K → Meets K (G.δ {v}) → Meets K (G.δ S)
  bound : ∀ S, separates v z S → G.val w {v} ≤ 2 * (D * q.pr (fun K => Meets K (G.δ S)))

theorem contraction_ready (hz : z ≠ v)
    (h : (G.along (pin v z hz)).Packing (pin v z hz a) (pin v z hz b) w r D p)
    (k : G.LocalLift v z w D p q) (he : v ∈ S ↔ z ∈ S) :
    (∀ K, 0 < q.w K → (K ∩ G.δ S).card % 2 = 0) ∧
    (separates a b S → r ≤ D*q.pr (fun K => Meets K (G.δ S))) := by
  let U := univ.filter fun i : ↥(univ.erase v) => i.val ∈ S
  have eq : (G.along (pin v z hz)).δ U = G.δ S := by
    rw [δ_along,pin_pull hz he]
  constructor
  · intro K hk
    by_contra bad
    have low := q.pr_lower (P := fun L => (L ∩ G.δ S).card % 2 ≠ 0) bad
    rw [k.stay S he (fun X => X.card % 2 ≠ 0)] at low
    have hh : p.pr (fun L => (L ∩ G.δ S).card % 2 ≠ 0) = 0 := by
      rw [p.pr_eq (Q := fun _ => False) ?_]
      · simp [Law.pr]
      intro L hl
      have e := h.even L hl U
      rw [eq] at e
      simp [e]
    rw [hh] at low
    linarith
  · intro sep
    have hp : separates (pin v z hz a) (pin v z hz b) U := by
      simpa only [separates,← mem_pull (v := a),← mem_pull (v := b),U,pin_pull hz he] using sep
    have hit := h.hit U hp
    rw [eq] at hit
    have eqm (L : Finset E) : Meets L (G.δ S) ↔ (L ∩ G.δ S).Nonempty := by
      simp [Meets,Finset.Nonempty]
    simp only [eqm] at hit ⊢
    rw [k.stay S he Finset.Nonempty]; exact hit

end PathTSP.Net
