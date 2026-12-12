import PathTSP.LocalRows
open Finset
open scoped Classical
noncomputable section
namespace PathTSP.Net

variable {V E : Type} [Fintype V] [Fintype E]
    {G : Net V E} {a b : V} {w : E → ℝ} {r D : ℝ} {p q : Law (Finset E)}
    {A B S : Finset V} {K L J C : Finset E} {f : E}

variable {v : V} {d : E → ℝ} {T : Finset (Finset V)}

theorem flip_mass (x : E → ℝ) (F H : Finset E) :
    mass x (flip F H) = mass x F + mass x H - 2*mass x (F ∩ H) := by
  simp only [mass_univ,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ F <;> by_cases hj : i ∈ H <;> simp [wt,flip,hi,hj] <;> ring

theorem step_eq (G : Net V E) (S : Finset V) (v : V) (x : E → ℝ) :
    G.val x (flip S {v}) = G.val x S + G.val x {v} - 2 * mass x (G.δ S ∩ G.δ {v}) := by
  simp only [val,cut_xor,flip_mass]

theorem mass_same (sd : Supported (supp w) d) (hn : ∀ i, 0 ≤ w i) (he : f ∈ C)
    (eq : mass w C = w f) : mass d C = d f := by
  have e : mass w (C.erase f) = 0 := by
    have s : mass w (C.erase f) + w f = mass w C := sum_erase_add _ _ he
    linarith
  have z := zero_on sd hn e
  have s : mass d (C.erase f) + d f = mass d C := sum_erase_add _ _ he
  linarith

theorem flip_swap {A B : Finset V} (eq : flip A {v} = B) : flip B {v} = A := by
  rw [← eq]; ext i
  simp only [flip,mem_union,mem_sdiff]; tauto

theorem Chain.free_obey (c : G.Chain a b w r T) (hn : ∀ i, 0 ≤ w i)
    (sd : Supported (supp w) d) (z : ∀ S ∈ T, G.val d S = 0) (fr : Free T v) :
    G.Obey w d v := by
  obtain ⟨A,ha,no,hb⟩ := fr
  intro i hi
  have aux (S U : Finset V) (hs : S ∈ T) (hu : U ∈ T) (e : flip S {v} = U)
      (cross : i ∈ G.δ S) : G.val d {v} = 2*d i := by
    have q := G.step_eq S v w
    rw [e] at q
    have k : mass w (G.δ S ∩ G.δ {v}) = w i := by
      linarith [(c.tight _ hs).2.2,(c.tight _ hu).2.2,hi.2.2]
    have t := G.step_eq S v d
    rw [e,z _ hs,z _ hu,mass_same sd hn (mem_inter.mpr ⟨cross,hi.1⟩) k] at t
    linarith
  have e : flip A {v} = insert v A := by
    ext j; by_cases hh : j = v <;> simp [flip,hh,no]
  by_cases hc : i ∈ G.δ A
  · exact aux A _ ha hb e hc
  · apply aux _ _ hb ha (flip_swap e)
    rw [← e,G.cut_xor]
    exact mem_union_right _ (mem_sdiff.mpr ⟨hi.1,hc⟩)

structure EqualCase (G : Net V E) (a b : V) (w : E → ℝ) (r : ℝ)
    (T : Finset (Finset V)) : Prop where
  h : G.Reduced a b w r
  c : G.Chain a b w r T
  nofree : ∀ v, ¬ Free T v
  allhalf : ∀ v, ∃ i, G.Half w v i
  cubic : ∀ v, G.deg w v = 3
  len : 2*T.card = Fintype.card V
  full : (supp w).card = Fintype.card V + T.card

theorem Reduced.equal (h : G.Reduced a b w r) (c : G.Chain a b w r T) :
    G.EqualCase a b w r T := by
  let X := univ.filter fun v => ¬ Free T v ∧ ∃ i, G.Half w v i
  have rank : (supp w).card ≤ X.card + T.card := by
    apply h.chain_count c
    intro d sd ob z v
    by_cases fr : Free T v
    · exact c.free_obey h.1.ok.nn sd z fr
    · intro i hi
      exact ob v (mem_filter.mpr ⟨mem_univ _,fr,i,hi⟩) i hi
  have space := c.length (U := univ \ X) (fun v hv => by simp [X,hv])
  rw [card_sdiff (subset_univ X),card_univ] at space
  have count := h.sum
  have sub := card_le_univ X
  have eq : X = univ := eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ]; omega)
  have key (v : V) := (mem_filter.mp (show v ∈ X by rw [eq]; exact mem_univ _)).2
  refine ⟨h,c,fun v => (key v).1,fun v => (key v).2,?_,by omega,by omega⟩
  intro v
  apply le_antisymm _ (h.deg v)
  by_contra! gt
  have lo := sum_lt_sum (s := univ) (fun i _ => h.deg i) ⟨v,mem_univ v,gt⟩
  simp only [sum_const,smul_eq_mul,card_univ] at lo
  have hi := handshake G w
  omega

end PathTSP.Net
