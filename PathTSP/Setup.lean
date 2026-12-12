import PathTSP.Trees
import PathTSP.Flip
import Mathlib.Data.Fintype.Prod
open Finset
open scoped Classical
noncomputable section
namespace PathTSP
variable {V E : Type} [Fintype V] [Fintype E] {g : Graph V E}
    {s t : V} {x u c : E → ℝ} {F T J : Finset E} {M : Finset (Finset V)}
    {A B L : Finset V}


structure Setup (g : Graph V E) (s t : V) (x u c : E → ℝ) (p : E → ℕ) : Prop where
  hk : HK g s t x
  witness : Witnessed g s t x u p
  unit : UnitCover g (x+u)
  inj : Function.Injective p
  order : ∀ i j, p i ≤ p j → c i ≤ c j
  nn : ∀ e, 0 ≤ c e
  complete : g.Complete

theorem priority (c : E → ℝ) :
    ∃ p : E → ℕ, Function.Injective p ∧ ∀ i j, p i ≤ p j → c i ≤ c j := by
  let idx := Fintype.equivFin E
  let prior := fun i j => c i < c j ∨ (c i = c j ∧ idx i < idx j)
  let L := fun j => univ.filter fun i => prior i j
  let p := fun j => (L j).card
  have lt (i j) (h : prior i j) : p i < p j := by
    apply card_lt_card
    constructor
    · intro k hk
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      rcases (mem_filter.mp hk).2 with e|⟨e,u⟩ <;> rcases h with f|⟨f,v⟩
      · exact Or.inl (e.trans f)
      · exact Or.inl (e.trans_eq f)
      · exact Or.inl (e.symm ▸ f)
      · exact Or.inr ⟨e.trans f,u.trans v⟩
    · intro sub
      have a := sub (show i ∈ L j from mem_filter.mpr ⟨mem_univ _,h⟩)
      simp [L,prior] at a
  have co (i j) (e : p i ≤ p j) : c i ≤ c j :=
    le_of_not_gt fun gt => (not_lt_of_ge e) (lt j i (Or.inl gt))
  refine ⟨p,?_,co⟩
  intro i j eq
  have same := le_antisymm (co _ _ eq.le) (co _ _ eq.ge)
  apply idx.injective
  exact le_antisymm (le_of_not_gt fun gt => eq.not_gt (lt j i (Or.inr ⟨same.symm,gt⟩)))
    (le_of_not_gt fun gt => eq.not_lt (lt i j (Or.inr ⟨same,gt⟩)))

def copies (g : Graph V E) : Graph V (E × Bool) :=
  ⟨fun e => g.src e.1,fun e => g.dst e.1,fun e => g.ne _⟩
def original (x : E → ℝ) (e : E × Bool) := if e.2 then x e.1 else 0
def prices (c : E → ℝ) (e : E × Bool) := c e.1

theorem copies_cost (x c : E → ℝ) : cost (prices c) (original x) = cost c x := by
  have eq : (univ : Finset Bool) = {true,false} := by ext i; cases i <;> simp
  unfold cost
  rw [← univ_product_univ,sum_product]
  simp [original,prices,eq]

theorem copies_cap (g : Graph V E) (x : E → ℝ) (S : Finset V) :
    cap (copies g) (original x) S = cap g x S := by
  have eq : (univ : Finset Bool) = {true,false} := by ext i; cases i <;> simp
  rw [cap,mass_univ,cap,mass_univ,← univ_product_univ,sum_product]
  apply sum_congr rfl
  intro e _
  by_cases he : g.src e ∈ S ↔ g.dst e ∈ S <;> simp [eq,wt,copies,original,he]

theorem HK.copies_ok (h : HK g s t x) : HK (copies g) s t (original x) := by
  refine ⟨h.distinct,fun e => ?_,fun v => by rw [copies_cap,h.deg],fun S hs => ?_⟩
  · unfold original;split;exact h.nn _;exact le_rfl
  · rw [copies_cap];exact h.cuts S hs

theorem HK.setup (h : HK g s t x) (hc : ∀ e, 0 ≤ c e) (comp : g.Complete) :
    ∃ u p, Setup (copies g) s t (original x) u (prices c) p := by
  obtain ⟨o,ho,sort⟩ := priority c
  let p := fun e : E × Bool => 2*o e.1 + if e.2 then 1 else 0
  have inj : Function.Injective p := by
    rintro ⟨i,b⟩ ⟨j,d⟩ he
    cases b <;> cases d <;> simp [p] at he ⊢ <;> first | omega | apply ho;omega
  have ord (i j : E × Bool) (le : p i ≤ p j) : prices c i ≤ prices c j := by
    apply sort
    unfold p at le
    split at le <;> split at le <;> omega
  obtain ⟨u,k⟩ := h.copies_ok.witnessed p
  refine ⟨u,p,h.copies_ok,k,⟨?_,k.2.1⟩,inj,ord,fun _ => hc _,?_⟩
  · rintro ⟨i,b⟩
    rw [Pi.add_apply]
    refine ⟨add_nonneg (h.copies_ok.nn _) (k.1 _).1,?_⟩
    cases b
    · simpa [original] using (k.1 (i,false)).2
    · have z : u (i,true) = 0 := by
        apply le_antisymm _ (k.1 _).1
        by_contra! pos
        obtain ⟨S,_,hi,_,mi⟩ := k.2.2 _ pos
        have h' : (i,false) ∈ cut (copies g) S := by simpa [copies] using hi
        have bad := mi _ h'
        simp [p] at bad
      simpa [z] using h.copies_ok.edge_bound (i,true)
  · intro v z ne
    obtain ⟨e,he⟩ := comp v z ne
    exact ⟨(e,false),he⟩

end PathTSP
