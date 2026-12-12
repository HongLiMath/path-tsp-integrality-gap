import PathTSP.Layers
open Finset
open scoped Classical
noncomputable section
namespace PathTSP
variable {V E : Type} [Fintype V] [Fintype E] {g : Graph V E}
    {s t : V} {x u c : E → ℝ} {F T J : Finset E} {M : Finset (Finset V)}
    {A B L : Finset V}

variable {p : E → ℕ} {v z : V}


variable {d : V → V → ℝ} {R H : Finset E} {l r : List V}

def priced (g : Graph V E) (d : V → V → ℝ) := fun e => d (g.src e) (g.dst e)

structure Sweep (g : Graph V E) (d : V → V → ℝ)
    (F R : Finset E) (s t : V) (l : List V) : Prop where
  sub : R ⊆ F
  even : EvenCuts g R
  bill : lengthOf d s t l + mass (priced g d) R ≤ mass (priced g d) F
  dry : ∀ e ∈ R, ¬ OnWalk s t l (g.src e) ∧ ¬ OnWalk s t l (g.dst e)
  covered : ∀ e ∈ F, e ∉ R → OnWalk s t l (g.src e) ∧ OnWalk s t l (g.dst e)

theorem enter {e : E} (he : e ∈ cut g {s}) :
    ∃ v, (g.src e = s ∧ g.dst e = v) ∨ (g.src e = v ∧ g.dst e = s) := by
  simp only [mem_cut,mem_singleton] at he
  by_cases a : g.src e = s
  · exact ⟨_,Or.inl ⟨a,rfl⟩⟩
  · exact ⟨_,Or.inr ⟨rfl,of_not_not (fun n => he (iff_of_false a n))⟩⟩

theorem Route.remove (h : Route g F s t) {e : E} (he : e ∈ F)
    (hv : (g.src e = s ∧ g.dst e = v) ∨ (g.src e = v ∧ g.dst e = s)) :
    Route g (F.erase e) v t := by
  have r : Route g {e} v s := by
    have k := route_edge g e
    rcases hv with ⟨i,j⟩|⟨i,j⟩
    · rw [i,j] at k;exact k.symm
    · rw [i,j] at k;exact k
  have eq : F.erase e = flip {e} F := by
    ext i
    by_cases hx : i = e <;> simp [flip,hx,he]
  rw [eq]; exact r.trans h

theorem Route.stuck (h : Route g F s t) (hd : Distances d)
    (out : ¬ Meets F (cut g {s})) : Sweep g d F F s t [] := by
  have no (e) (he : e ∈ F) : g.src e ≠ s ∧ g.dst e ≠ s := by
    have m : e ∉ cut g {s} := fun hc => out ⟨e,he,hc⟩
    simp only [mem_cut,mem_singleton,not_not] at m
    exact ⟨fun n => g.ne e (n.trans (m.mp n).symm),
      fun n => g.ne e ((m.mpr n).trans n.symm)⟩
  have st : s = t := by
    by_contra ne
    have emp : F ∩ cut g {s} = ∅ := eq_empty_of_forall_not_mem fun i hi =>
      out ⟨i,(mem_inter.mp hi).1,(mem_inter.mp hi).2⟩
    have m := h {s}
    simp [emp,separates,Ne.symm ne] at m
  subst t
  refine ⟨Subset.refl _,fun A => by simpa [separates] using h A,
    by simp [lengthOf,hd.self],?_,fun e he n => False.elim (n he)⟩
  intro e he
  simp [OnWalk,(no e he).1,(no e he).2]

theorem sweep_join {e : E} (hd : Distances d) (he : e ∈ F)
    (hv : (g.src e = s ∧ g.dst e = v) ∨ (g.src e = v ∧ g.dst e = s))
    (a : Sweep g d (F.erase e) R v t l) (b : Sweep g d R H s s r) :
    Sweep g d F H s t (r ++ s :: v :: l) := by
  have eq (i) : OnWalk s t (r ++ s :: v :: l) i ↔ OnWalk s s r i ∨ OnWalk v t l i := by
    simp only [OnWalk,List.mem_append,List.mem_cons]
    tauto
  refine ⟨b.sub.trans (a.sub.trans (erase_subset _ _)),b.even,?_,?_,?_⟩
  · rw [length_append,lengthOf]
    have c : priced g d e = d s v := by
      unfold priced
      rcases hv with ⟨i,j⟩|⟨i,j⟩
      · rw [i,j]
      · rw [i,j,hd.symm v s]
    have tot : mass (priced g d) (F.erase e) + priced g d e = mass (priced g d) F :=
      sum_erase_add _ _ he
    linarith [a.bill,b.bill]
  · intro i hi
    rw [eq,eq]
    exact ⟨not_or.mpr ⟨(b.dry i hi).1,(a.dry i (b.sub hi)).1⟩,
      not_or.mpr ⟨(b.dry i hi).2,(a.dry i (b.sub hi)).2⟩⟩
  · intro i hi hn
    rw [eq,eq]
    by_cases h : i ∈ R
    · exact ⟨Or.inl (b.covered i h hn).1,Or.inl (b.covered i h hn).2⟩
    by_cases x : i = e
    · subst i
      rcases hv with ⟨i,j⟩|⟨i,j⟩ <;> simp [OnWalk,i,j]
    · have k := a.covered i (mem_erase.mpr ⟨x,hi⟩) h
      exact ⟨Or.inr k.1,Or.inr k.2⟩

theorem sweep (hd : Distances d) (p : Route g F s t) :
    ∃ R l, Sweep g d F R s t l := by
  induction F using Finset.strongInductionOn generalizing s t with
  | _ F ih =>
    by_cases hit : Meets F (cut g {s})
    · obtain ⟨e,he,hi⟩ := hit
      obtain ⟨v,hv⟩ := enter hi
      obtain ⟨R,l,a⟩ := ih _ (erase_ssubset he) (p.remove he hv)
      have small := Finset.ssubset_of_subset_of_ssubset a.sub (erase_ssubset he)
      have ev : Route g R s s := fun A => by simpa [separates] using a.even A
      obtain ⟨H,r,b⟩ := ih R small ev
      exact ⟨_,_,sweep_join hd he hv a b⟩
    · exact ⟨_,_,p.stuck hd hit⟩

theorem Route.euler (p : Route g F s t) (hd : Distances d)
    (conn : ∀ v z, g.Linked F v z) :
    ∃ l, (∀ v, OnWalk s t l v) ∧ lengthOf d s t l ≤ mass (priced g d) F := by
  obtain ⟨R,l,k⟩ := sweep hd p
  have nn : 0 ≤ mass (priced g d) R := mass_nonneg (fun _ => hd.nn _ _) _
  refine ⟨l,?_,by linarith [k.bill]⟩
  let U := univ.filter (OnWalk s t l)
  have eq (v) : v ∈ U ↔ OnWalk s t l v := by simp [U]
  have closed : g.Closed F U := by
    intro e he
    rw [eq,eq]
    by_cases h : e ∈ R
    · exact iff_of_false (k.dry e h).1 (k.dry e h).2
    · exact iff_of_true (k.covered e he h).1 (k.covered e he h).2
  exact fun v => (eq v).mp ((conn s v U closed).mp ((eq s).mpr (Or.inl rfl)))

end PathTSP
