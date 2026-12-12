import PathTSP.LocalCost
open Finset
open scoped Classical
noncomputable section
namespace PathTSP.DP
variable {V E : Type} [Fintype V] [Fintype E] {g : Graph V E}
    {s t : V} {x u c : E → ℝ} {F T J : Finset E} {M : Finset (Finset V)}
    {A B L : Finset V}

variable {p : E → ℕ} {v z : V}

variable {R U S : Finset V} {α β γ K W : Finset E} {h : ℝ}


variable {Q Z : Finset V} {H C : Finset E}

def odds (g : Graph V E) (H : Finset E) :=
  univ.filter fun v => (H ∩ cut g {v}).card % 2 = 1

theorem odds_eq (h : IsJoin g Q H) : odds g H = Q := by
  ext v
  have a := h {v}
  by_cases k : v ∈ Q
  · have r : Q ∩ {v} = {v} := inter_eq_right.mpr (singleton_subset_iff.mpr k)
    simp [odds,a,r,k]
  · have r : Q ∩ {v} = ∅ := by ext i;by_cases e : i = v <;> simp [k,e]
    simp [odds,a,r,k]

theorem join_odds (g : Graph V E) (H : Finset E) : IsJoin g (odds g H) H := by
  obtain ⟨Z,h⟩ := induced g H
  rw [odds_eq h];exact h

def localQ (g : Graph V E) (A Q : Finset V) (C : Finset E) :=
  flip Q (odds g C) ∩ A

def LocalParity (g : Graph V E) (A Q : Finset V) (J : Finset E) :=
  ∀ S ⊆ A, (J ∩ cut g S).card % 2 = (Q ∩ S).card % 2

theorem local_iff (dis : Disjoint C H) (sub : H ⊆ inside g A) :
    LocalParity g A Q (C ∪ H) ↔ IsJoin g (localQ g A Q C) H := by
  have aux (S : Finset V) (hs : S ⊆ A) :
      ((C ∪ H) ∩ cut g S).card % 2 = (Q ∩ S).card % 2 ↔
      (H ∩ cut g S).card % 2 = (localQ g A Q C ∩ S).card % 2 := by
    rw [union_inter_distrib_right,card_union_of_disjoint (Disjoint.mono
      inter_subset_left inter_subset_left dis),localQ,inter_assoc,inter_eq_right.mpr hs]
    have z := flip_count Q (odds g C) S
    have k := join_odds g C S
    omega
  constructor
  · intro a S
    have eq : H ∩ cut g S = H ∩ cut g (A ∩ S) := by
      ext e
      by_cases m : e ∈ H
      · obtain ⟨l,r⟩ := mem_inside.mp (sub m)
        simp [l,r]
      · simp [m]
    have val := (aux (A ∩ S) inter_subset_left).mp (a _ inter_subset_left)
    rw [eq,val]
    rw [← inter_assoc,inter_eq_left.mpr (show localQ g A Q C ⊆ A from inter_subset_right)]
  · exact fun j S sub => (aux _ sub).mpr (j S)

theorem Agree.parity (a : Agree g A J K) (h : LocalParity g A Q J) : LocalParity g A Q K := by
  intro S sub
  have eq : J ∩ cut g S = K ∩ cut g S := by
    ext e
    by_cases z : e ∈ cut g S
    · simp only [mem_inter,a e ((incident z).imp (@sub _) (@sub _))]
    · simp [z]
  rw [← eq]
  exact h S sub

theorem external {e : E} (a : g.src e ∈ R \ L ∨ g.dst e ∈ R \ L)
    (b : e ∉ inside g (R \ L)) : e ∈ cut g L ∨ e ∈ cut g R := by
  simp only [mem_cut,mem_inside,mem_sdiff] at *
  tauto

theorem border_disj (g : Graph V E) (L R : Finset V) :
    Disjoint (cut g L ∪ cut g R) (inside g (R \ L)) := by
  apply disjoint_left.mpr
  intro e a b
  simp only [mem_union,mem_cut,mem_inside,mem_sdiff] at a b
  tauto

theorem Cell.record (j : Cell g s t x u Q L R α β J) :
    α ∪ β = J ∩ (cut g L ∪ cut g R) := by rw [← j.1,← j.2.1,inter_union_distrib_left]

theorem Cell.localize (j : Cell g s t x u Q L R α β J) :
    Agree g (R \ L) J (α ∪ β ∪ (J ∩ inside g (R \ L))) := by
  intro e hit
  rw [j.record]
  have : e ∈ cut g L ∪ cut g R ∨ e ∈ inside g (R \ L) :=
    or_iff_not_imp_right.mpr fun k => mem_union.mpr (external hit k)
  simp only [mem_union,mem_inter] at *
  tauto

def Compat (g : Graph V E) (L R : Finset V) (α β : Finset E) :=
  (α ∪ β) ∩ cut g L = α ∧ (α ∪ β) ∩ cut g R = β

theorem Cell.compat (j : Cell g s t x u Q L R α β J) : Compat g L R α β := by
  rw [Compat,j.record,inter_assoc,inter_eq_right.mpr subset_union_left,
    inter_assoc,inter_eq_right.mpr subset_union_right]
  exact ⟨j.1,j.2.1⟩

theorem Compat.sub (k : Compat g L R α β) : α ∪ β ⊆ cut g L ∪ cut g R := by
  intro e he
  exact mem_union.mpr ((mem_union.mp he).imp
    (fun a => (mem_inter.mp (k.1.symm ▸ a : e ∈ (α ∪ β) ∩ cut g L)).2)
    (fun a => (mem_inter.mp (k.2.symm ▸ a : e ∈ (α ∪ β) ∩ cut g R)).2))

end PathTSP.DP
