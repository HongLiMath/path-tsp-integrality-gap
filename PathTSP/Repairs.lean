import PathTSP.Demand
open Finset
open scoped Classical
noncomputable section
namespace PathTSP
variable {V E : Type} [Fintype V] [Fintype E] {g : Graph V E}
    {s t : V} {x u c : E → ℝ} {F T J : Finset E} {M : Finset (Finset V)}
    {A B L : Finset V}

variable {p : E → ℕ} {v z : V}


structure RepairLaw (g : Graph V E) (s t : V) (x u : E → ℝ)
    (F : Finset E) (l : Law (Finset E)) : Prop where
  par : ∀ J, 0 < l.w J → Corrects g s t F J
  dom : ∀ e, 2*l.pr (fun J => e ∈ J) ≤ (x+u) e

def PaysHit (g : Graph V E) (l : Law (Finset E)) (A : Finset V) :=
  1 ≤ 2 * l.pr (fun J => Meets J (cut g A))

variable {l q : Law (Finset E)}

theorem Setup.two (D : Setup g s t x u c p) (F : Finset E)
    (ha : proper A) (hb : proper B) :
    ∃ l, RepairLaw g s t x u F l ∧ PaysHit g l A ∧ PaysHit g l B := by
  obtain ⟨Q,even,hq⟩ := demand g D.hk.distinct F
  obtain ⟨m,mg,lh,rh⟩ := two_cut D.unit Q even ha hb
  let f := fun J : Joins g Q => J.val
  refine ⟨m.push f,⟨?_,?_⟩,?_,?_⟩
  · intro J hj
    obtain ⟨i,_,rfl⟩ := m.push_pos f hj
    exact (hq _).mpr i.property
  · intro e; rw [Law.push_pr];exact mg e
  · rw [PaysHit,Law.push_pr];exact lh
  · rw [PaysHit,Law.push_pr];exact rh

theorem RepairLaw.sat (r : RepairLaw g s t x u F l)
    (hf : ∀ e ∈ F, Internal g s t x u e) (ha : Boundary g s t x u A) :
    (∀ J, 0 < l.w J → (J ∩ cut g A).card = 1) ∧
    ∀ e ∈ cut g A, 2*l.pr (fun J => e ∈ J) = (x+u) e := by
  obtain ⟨f,hf',id,pr⟩ := restrict_law l _ r.par
  have dom (e) : 2*l.pr (fun J => e ∈ f J) ≤ (x+u) e := by
    rw [pr (fun K => e ∈ K)]; exact r.dom e
  obtain ⟨a,b⟩ := boundary_sat l f hf' hf dom ha
  constructor
  · intro J h
    simpa only [id J h] using a J h
  · intro e he
    rw [← pr (fun K => e ∈ K)]
    exact b e he

theorem single_key {C : Finset E} (l : Law (Finset E)) (y : E → ℝ)
    (one : ∀ J, 0 < l.w J → (J ∩ C).card = 1)
    (mg : ∀ i ∈ C, 2 * l.pr (fun J => i ∈ J) = y i) (T : Finset E) :
    2 * l.pr (fun J => J ∩ C = T) =
      if T.card = 1 ∧ T ⊆ C then mass y T else 0 := by
  by_cases e : T.card = 1 ∧ T ⊆ C
  · rw [if_pos e]
    obtain ⟨i,rfl⟩ := card_eq_one.mp e.1
    have hi := singleton_subset_iff.mp e.2
    have eq : l.pr (fun J => J ∩ C = {i}) = l.pr (fun J => i ∈ J) := by
      apply l.pr_eq
      intro J hj
      constructor
      · intro h
        exact (mem_inter.mp (show i ∈ J ∩ C by simp [h])).1
      · intro k
        symm
        exact eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_inter.mpr ⟨k,hi⟩))
          (by rw [one _ hj,card_singleton])
    rw [eq,mg i hi]
    simp [mass]
  · rw [if_neg e,l.pr_eq (Q := fun _ => False) ?_]
    · simp [Law.pr]
    intro J hj
    simp only [iff_false]
    rintro rfl
    exact e ⟨one _ hj,inter_subset_right⟩

theorem RepairLaw.matching (r : RepairLaw g s t x u F l) (r' : RepairLaw g s t x u F q)
    (hf : ∀ e ∈ F, Internal g s t x u e) (ha : Boundary g s t x u A) (T : Finset E) :
    l.pr (fun J => J ∩ cut g A = T) = q.pr (fun J => J ∩ cut g A = T) := by
  obtain ⟨s1,m1⟩ := r.sat hf ha
  obtain ⟨s2,m2⟩ := r'.sat hf ha
  linarith [single_key l (x+u) s1 m1 T,single_key q (x+u) s2 m2 T]

end PathTSP
