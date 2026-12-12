import PathTSP.Enumerate
open Finset
open scoped Classical
noncomputable section
namespace PathTSP.Opt
open DP
variable {V E : Type} [Fintype V] [Fintype E] {g : Graph V E}
    {s t : V} {x u c : E → ℝ} {F T J : Finset E} {M : Finset (Finset V)}
    {A B L : Finset V}

variable {p : E → ℕ} {v z : V}

variable {R U S : Finset V} {α β γ K W : Finset E} {h : ℝ}


variable {Q Z : Finset V} {C H : Finset E}

def after (p : E → ℕ) (i : E) : Finset E := univ.filter (fun j => p i < p j)
def applicable (g : Graph V E) (M : Finset (Finset V)) (p : E → ℕ) (i : E) :=
  M.filter fun S => i ∈ cut g S ∧ ∀ j ∈ cut g S, p i ≤ p j

def step (g : Graph V E) (M : Finset (Finset V)) (p : E → ℕ)
    (x u : E → ℝ) (i : E) :=
  let f := fun S => 2 - cap g x S - mass u ((cut g S).erase i)
  let D := insert (0 : ℝ) ((applicable g M p i).image f)
  D.max' ⟨0,mem_insert_self ..⟩

def rounds (g : Graph V E) (M : Finset (Finset V)) (p : E → ℕ) (x : E → ℝ) : ℕ → E → ℝ
  | 0 => 0
  | k+1 => step g M p x (rounds g M p x k)

theorem stable (w : Witnessed g s t x u p) (list : ∀ A, A ∈ M ↔ Narrow g s t x A) :
    step g M p x u = u := by
  funext i
  let f := fun S => 2 - cap g x S - mass u ((cut g S).erase i)
  let D := insert (0 : ℝ) ((applicable g M p i).image f)
  have nz : D.Nonempty := ⟨0,mem_insert_self ..⟩
  have add (A) (k : i ∈ cut g A) : cap g (x+u) A = 2 - f A + u i := by
    rw [cap,mass_add,show mass u (cut g A) = _ from (sum_erase_add _ _ k).symm]
    unfold f cap mass;ring
  change D.max' nz = _
  apply le_antisymm
  · have m := max'_mem D nz
    rcases mem_insert.mp m with e|h
    · exact e.le.trans (w.1 _).1
    obtain ⟨A,ha,eq⟩ := mem_image.mp h
    obtain ⟨n,k,_⟩ := mem_filter.mp ha
    have z := (list _).mp n
    have b := w.2.1 A (proper_of_in_out z.1 z.2.1)
    rw [add _ k,eq] at b;linarith
  · apply le_max'
    rcases (w.1 i).1.eq_or_lt with z|z
    · exact mem_insert.mpr (Or.inl z.symm)
    obtain ⟨A,a,k,h,r⟩ := w.2.2 i z
    rw [add _ k] at h
    exact mem_insert_of_mem (mem_image.mpr ⟨A,mem_filter.mpr ⟨(list _).mpr a,k,r⟩,by linarith⟩)

theorem agree_next (inj : Function.Injective p) (g : Graph V E) (M : Finset (Finset V))
    (x : E → ℝ) {w : E → ℝ} {i : E} (agree : ∀ j ∈ after p i, u j = w j) :
    step g M p x u i = step g M p x w i := by
  have eq : ((applicable g M p i).image fun S => 2 - cap g x S - mass u ((cut g S).erase i)) =
      ((applicable g M p i).image fun S => 2 - cap g x S - mass w ((cut g S).erase i)) := by
    apply image_congr
    intro S s
    dsimp only
    congr 1
    apply sum_congr rfl
    intro j m
    obtain ⟨d,t⟩ := mem_erase.mp m
    exact agree j (mem_filter.mpr ⟨mem_univ _,lt_of_le_of_ne ((mem_filter.mp s).2.2 _ t)
      (fun h => d (inj h.symm))⟩)
  unfold step
  simp only [eq]

theorem compute (D : Setup g s t x u c p) (o : MinCut g x) :
    rounds g (narrowList o s t) p x (Fintype.card E) = u := by
  have aux (k : ℕ) (i : E) (m : (after p i).card < k) :
      rounds g (narrowList o s t) p x k i = u i := by
    induction k generalizing i with
    | zero => omega
    | succ k ih =>
      rw [rounds]
      apply Eq.trans _ (congrFun (stable D.witness (fun _ => list_narrow o D.hk)) i)
      apply agree_next D.inj
      intro j h
      have ss : after p j ⊂ after p i := by
        refine ⟨fun l a => mem_filter.mpr ⟨mem_univ _,
          lt_trans (mem_filter.mp h).2 (mem_filter.mp a).2⟩,fun k => ?_⟩
        exact lt_irrefl _ (mem_filter.mp (k h)).2
      have := card_lt_card ss
      exact ih j (by omega)
  funext i
  exact aux _ i ((card_lt_card (show after p i ⊂ univ from
    ⟨subset_univ _,fun z => lt_irrefl _ (mem_filter.mp (z (mem_univ i))).2⟩)).trans_eq card_univ)

end PathTSP.Opt
