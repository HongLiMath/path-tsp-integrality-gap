import PathTSP.Expand
open Finset
open scoped Classical
noncomputable section
namespace PathTSP.Net

variable {V E : Type} [Fintype V] [Fintype E]
    {G : Net V E} {a b : V} {w : E → ℝ} {r D : ℝ} {p q : Law (Finset E)}
    {A B S : Finset V} {K L J C : Finset E} {f : E}

variable {v z : V} {e : E}

theorem mate (h : f ∈ G.δ {v}) :
    ∃ z, z ≠ v ∧ ∀ S, (f ∈ G.δ S ↔ separates v z S) := by
  simp only [mem_δ,mem_singleton] at h
  by_cases a : G.src f = v
  · exact ⟨G.dst f,fun b => h (iff_of_true a b),fun S => by simp [a,separates]⟩
  · have b : G.dst f = v := of_not_not fun ne => h (iff_of_false a ne)
    exact ⟨G.src f,a,fun S => by rw [G.mem_δ,b]; unfold separates; tauto⟩

def tie (f e : E) (K : Finset E) : Finset E :=
  univ.filter fun i => if i = f then e ∈ K else i ∈ K

@[simp] theorem mem_tie {i : E} :
    i ∈ tie f e K ↔ if i = f then e ∈ K else i ∈ K := by simp [tie]

theorem tie_eq (h : f ∉ C) : tie f e K ∩ C = K ∩ C := by
  ext i
  by_cases hi : i = f <;> simp [hi,h]

theorem tie_hit (hf : f ∈ G.δ {v}) (he : e ∈ G.δ {v}) (ne : f ≠ e)
    (supp : positive w (G.δ {v}) = {f,e})
    (m : ∀ i, D * p.pr (fun K => i ∈ K) = w i) (hd : 0 < D) (hk : 0 < p.w K) :
    tie f e K ∩ G.δ {v} = if e ∈ K then {f,e} else ∅ := by
  have sub := support_only m hd hk (G.δ {v})
  rw [supp] at sub
  ext i
  by_cases a : i = f
  · subst i; by_cases h : e ∈ K <;> simp only [mem_inter,mem_tie,hf,h,if_true,if_false,
      and_true,mem_insert,mem_singleton,or_true,true_or] <;> simp
  by_cases b : i = e
  · subst i; by_cases h : e ∈ K <;> simp [Ne.symm ne,h,he]
  have no : ¬ (i ∈ K ∧ i ∈ G.δ {v}) := by
    intro hi
    have ex := sub (mem_inter.mpr hi)
    simp [a,b] at ex
  by_cases h : e ∈ K <;> simp only [mem_inter,mem_tie,if_neg a,h,if_true,if_false,
    mem_insert,mem_singleton,no,a,b] <;> simp

theorem Valid.two (h : G.Valid a b w r) (ih : G.Smaller)
    (supp : positive w (G.δ {v}) = {f,e}) (ne : f ≠ e) : G.Solved a b w r := by
  have hf : f ∈ G.δ {v} := (mem_positive.mp (show f ∈ positive w (G.δ {v}) by simp [supp])).1
  have he : e ∈ G.δ {v} := (mem_positive.mp (show e ∈ positive w (G.δ {v}) by simp [supp])).1
  have val₂ : G.val w {v} = w f + w e := by
    rw [val,mass_pos_set h.nn,supp]; simp [mass,ne]
  have eq : w f = w e := by linarith [h.cone _ f hf,h.cone _ e he]
  obtain ⟨z,hz,mate⟩ := mate hf
  apply h.collapse ih hz
  intro D p hd mg
  let u := p.push (tie f e)
  have hm (i) : D * u.pr (fun K => i ∈ K) = w i := by
    unfold u
    rw [Law.push_pr]
    by_cases hi : i = f
    · subst i; rw [p.pr_eq (Q := fun K => e ∈ K) (by intros; simp),mg,eq]
    · rw [p.pr_eq (Q := fun K => i ∈ K) (by intros; simp [hi]),mg]
  have ht (K) (hk : 0 < p.w K) := tie_hit hf he ne supp mg hd hk
  refine ⟨u,hm,?_,?_,?_,?_⟩
  · intro K hk
    obtain ⟨L,hl,rfl⟩ := p.push_pos _ hk
    rw [ht L hl]
    split <;> simp [ne]
  · intro S same P
    have no : f ∉ G.δ S := fun hs => (mate S).mp hs same
    unfold u
    rw [Law.push_pr]
    exact p.pr_eq fun K _ => by rw [tie_eq no]
  · rintro S sep K hk ⟨j,hj,hi⟩
    obtain ⟨L,hl,rfl⟩ := p.push_pos _ hk
    have key := mem_inter.mpr ⟨hj,hi⟩
    rw [ht L hl] at key
    have hx : e ∈ L := of_not_not (fun hn => by simp [hn] at key)
    exact ⟨f,by simp [hx],(mate S).mpr sep⟩
  · intro S sep
    have low := mul_le_mul_of_nonneg_left
      (u.pr_le (P := fun K => f ∈ K) (Q := fun K => Meets K (G.δ S))
        (fun _ _ hk => ⟨f,hk,(mate S).mpr sep⟩)) hd.le
    rw [hm] at low
    linarith

theorem Valid.degree (h : G.Valid a b w r) (ih : G.Smaller)
    (bad : ¬ G.Solved a b w r) (hv : 1 < Fintype.card V) (v : V) :
    3 ≤ (positive w (G.δ {v})).card := by
  let T := positive w (G.δ {v})
  change 3 ≤ T.card
  by_contra! no
  have cases : T.card = 0 ∨ T.card = 1 ∨ T.card = 2 := by omega
  rcases cases with z|one|two
  · have hpos : 0 < (univ.erase v).card := by
      have t := card_erase_add_one (mem_univ v)
      rw [card_univ] at t; omega
    obtain ⟨i,hi⟩ := card_pos.mp hpos
    exact bad (h.isolated ih (mem_erase.mp hi).1 (card_eq_zero.mp z))
  · obtain ⟨i,hi⟩ := card_eq_one.mp one
    have hi' : i ∈ positive w (G.δ {v}) := by change i ∈ T; simp [hi]
    obtain ⟨hc,hp⟩ := mem_positive.mp hi'
    have lo := h.cone _ _ hc
    unfold T at hi
    rw [val,mass_pos_set h.nn,hi] at lo
    simp [mass] at lo
    linarith
  · obtain ⟨i,j,ne,eq⟩ := card_eq_two.mp two
    exact bad (h.two ih eq ne)

end PathTSP.Net
