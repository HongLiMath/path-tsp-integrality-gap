import PathTSP.Branch
open Finset
open scoped Classical
noncomputable section
namespace PathTSP.DP
variable {V E : Type} [Fintype V] [Fintype E] {g : Graph V E}
    {s t : V} {x u c : E → ℝ} {F T J : Finset E} {M : Finset (Finset V)}
    {A B L : Finset V}

variable {p : E → ℕ} {v z : V}

variable {R U S : Finset V} {α β γ K W : Finset E} {h : ℝ}


inductive Plan (V : Type) where
  | leaf
  | node (A : Finset V) (l r : Plan V)

variable {N : Finset (Finset V)}

def Valid (g : Graph V E) (s t : V) (x u : E → ℝ) :
    Plan V → Finset V → Finset V → Prop
  | .leaf, L, R => ¬ ∃ A, Between g s t x u L R A
  | .node A l r, L, R => Between g s t x u L R A ∧
      Valid g s t x u l L A ∧ Valid g s t x u r A R

def build (N : Finset (Finset V)) : ℕ → Finset V → Finset V → Plan V
  | 0, _, _ => .leaf
  | n+1, L, R =>
    if h : (N.filter fun A => L ⊂ A ∧ A ⊂ R).Nonempty then
      .node (Scan.pickSet h) (build N n L (Scan.pickSet h)) (build N n (Scan.pickSet h) R)
    else .leaf

def Plan.tips : Plan V → ℕ
  | .leaf => 1
  | .node _ l r => l.tips + r.tips

def Plan.size : Plan V → ℕ
  | .leaf => 1
  | .node _ l r => l.size + r.size + 1

theorem Plan.count (a : Plan V) : a.size + 1 = 2 * a.tips := by
  induction a with
  | leaf => rfl
  | node _ _ _ h k => rw [size,tips];omega

theorem within {a : Plan V} (m : Interval g s t x u L R) (h : Valid g s t x u a L R) :
    a.tips + L.card ≤ R.card := by
  induction a generalizing L R with
  | leaf =>
    have := card_lt_card m.sub
    rw [Plan.tips];omega
  | node A l r il ir =>
    rw [Valid] at h
    obtain ⟨ml,mr⟩ := m.split h.1
    have := il ml h.2.1
    have := ir mr h.2.2
    rw [Plan.tips];omega

def ListOf (g : Graph V E) (s t : V) (x u : E → ℝ) (N : Finset (Finset V)) :=
  ∀ A, A ∈ N ↔ Boundary g s t x u A

theorem build_valid (list : ListOf g s t x u N) {n : ℕ} (m : Interval g s t x u L R)
    (len : R.card ≤ L.card + n) : Valid g s t x u (build N n L R) L R := by
  induction n generalizing L R with
  | zero => have := card_lt_card m.sub;omega
  | succ n ih =>
    rw [build]
    split
    · rename_i h
      have sub := mem_filter.mp (Scan.pickSet_mem h)
      have b : Between g s t x u L R (Scan.pickSet h) := ⟨(list _).mp sub.1,sub.2⟩
      have a := card_lt_card b.2.1
      have z := card_lt_card b.2.2
      exact ⟨b,ih (m.split b).1 (by omega),ih (m.split b).2 (by omega)⟩
    · rename_i h
      rintro ⟨A,a,b⟩
      exact h ⟨A,mem_filter.mpr ⟨(list _).mpr a,b⟩⟩

theorem outer (g : Graph V E) (s t : V) (x u : E → ℝ) :
    Interval g s t x u ∅ univ :=
  ⟨Or.inl rfl,Or.inr (Or.inl rfl),empty_ssubset.mpr ⟨s,mem_univ s⟩⟩

def fullPlan (N : Finset (Finset V)) := build N (Fintype.card V) ∅ univ

theorem ListOf.valid (list : ListOf g s t x u N) :
    Valid g s t x u (fullPlan N) ∅ univ :=
  build_valid list (outer ..) (by simp)

theorem ListOf.size (list : ListOf g s t x u N) : (fullPlan N).tips ≤ Fintype.card V ∧
    (fullPlan N).size + 1 ≤ 2 * Fintype.card V := by
  have h := within (outer ..) list.valid
  simp only [card_empty,Nat.add_zero,card_univ] at h
  exact ⟨h,by rw [Plan.count];omega⟩

variable {P : ∀ h, Anchors g s t x u c h}
    (d : Grid E c) (Y : ∀ h, Directions (P h) F) (o : JoinSolver g c) (Q : Finset V)

def run : Plan V → Finset V → Finset V → Table E
  | .leaf, L, R => leafTable d Y o Q L R
  | .node A l r, L, R =>
    branchTable d Y L A R (run l L A) (run r A R)

theorem run_best (D : Setup g s t x u c p) (hf : ∀ e ∈ F, Internal g s t x u e)
    (small : ∀ A ∈ blocks g s t x u, (g.touches F A).card ≤ 2)
    {a : Plan V} (m : Interval g s t x u L R) (va : Valid g s t x u a L R) :
    Optimal d Y Q L R (run d Y o Q a L R) := by
  induction a generalizing L R with
  | leaf => exact leaf_best d Y o D m va hf small Q
  | node A l r il ir =>
    rw [Valid] at va
    exact branch_best d Y D m va.1 hf (il (m.split va.1).1 va.2.1) (ir (m.split va.1).2 va.2.2)

end PathTSP.DP
