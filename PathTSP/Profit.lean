import PathTSP.Closure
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

variable {I : Finset (V × V)} {a b : V} {H' : Finset (V ⊕ E)} {d : V → ℝ}

def Admits (I : Finset (V × V)) (A B S : Finset V) :=
  A ⊆ S ∧ Disjoint B S ∧ Tied I S

def profit (g : Graph V E) (d : V → ℝ) (x : E → ℝ) (S : Finset V) :=
  mass d S - mass x (inside g S)

def nodes (H : Finset (V ⊕ E)) := univ.filter fun i => Sum.inl i ∈ H
def labels (H : Finset (V ⊕ E)) := univ.filter fun i => Sum.inr i ∈ H
def pins (E : Type) (A : Finset V) : Finset (V ⊕ E) := A.image Sum.inl
def buildSet (g : Graph V E) (S : Finset V) :=
  pins E S ∪ ((inside g S).image Sum.inr)
def arcs (g : Graph V E) (I : Finset (V × V)) : Finset ((V ⊕ E) × (V ⊕ E)) :=
  (I.image fun z => (Sum.inl z.1,Sum.inl z.2)) ∪
  (I.image fun z => (Sum.inl z.2,Sum.inl z.1)) ∪
  (univ.image fun e => (Sum.inr e,Sum.inl (g.src e))) ∪
  (univ.image fun e => (Sum.inr e,Sum.inl (g.dst e)))

def cweight (d : V → ℝ) (x : E → ℝ) : V ⊕ E → ℝ
  | .inl v => d v
  | .inr e => -x e

@[simp] theorem nodes_mem : v ∈ nodes H' ↔ Sum.inl v ∈ H' := by simp [nodes]
@[simp] theorem labels_mem {e : E} : e ∈ labels H' ↔ Sum.inr e ∈ H' := by simp [labels]
@[simp] theorem pins_mem : Sum.inl v ∈ pins E A ↔ v ∈ A := by simp [pins]

theorem projection (g : Graph V E) (I : Finset (V × V)) (A B : Finset V) (H : Finset (V ⊕ E)) :
    ClosedSet (arcs g I) (pins E A) (pins E B) H ↔
    Admits I A B (nodes H) ∧ labels H ⊆ inside g (nodes H) := by
  constructor
  · rintro ⟨l,r,f⟩
    refine ⟨⟨fun i m => nodes_mem.mpr (l (pins_mem.mpr m)),
      disjoint_left.mpr fun _ m u => disjoint_left.mp r (pins_mem.mpr m) (nodes_mem.mp u),?_⟩,?_⟩
    · intro z k
      rw [nodes_mem,nodes_mem]
      exact ⟨f _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_image_of_mem _ k)))),
        f _ (mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_image_of_mem _ k))))⟩
    · intro e m
      rw [mem_inside,nodes_mem,nodes_mem]
      exact ⟨f _ (mem_union_left _ (mem_union_right _ (mem_image_of_mem _ (mem_univ e))))
        (labels_mem.mp m),
        f _ (mem_union_right _ (mem_image_of_mem _ (mem_univ e))) (labels_mem.mp m)⟩
  · rintro ⟨⟨l,r,t⟩,sub⟩
    refine ⟨?_,disjoint_left.mpr ?_,?_⟩
    · intro i m
      obtain ⟨v,k,rfl⟩ := mem_image.mp m
      exact nodes_mem.mp (l k)
    · intro i m j
      obtain ⟨v,k,rfl⟩ := mem_image.mp m
      exact disjoint_left.mp r k (nodes_mem.mpr j)
    · intro z m
      simp only [arcs,mem_union,mem_image] at m
      rcases m with ((⟨i,h,rfl⟩|⟨i,h,rfl⟩)|⟨e,_,rfl⟩)|⟨e,_,rfl⟩
      · exact fun u => nodes_mem.mp ((t i h).mp (nodes_mem.mpr u))
      · exact fun u => nodes_mem.mp ((t i h).mpr (nodes_mem.mpr u))
      · exact fun u => nodes_mem.mp (mem_inside.mp (sub (labels_mem.mpr u))).1
      · exact fun u => nodes_mem.mp (mem_inside.mp (sub (labels_mem.mpr u))).2

theorem split_sum (f : V ⊕ E → ℝ) :
    ∑ i, f i = (∑ e, f (.inl e)) + ∑ e, f (.inr e) := by
  have eq : (univ : Finset (V ⊕ E)) = (univ.image Sum.inl) ∪ (univ.image Sum.inr) := by
    ext i;rcases i with a|a <;> simp
  have dis : Disjoint (univ.image (Sum.inl : V → V ⊕ E)) (univ.image Sum.inr) := by
    apply disjoint_left.mpr
    intro i a b
    obtain ⟨e,_,rfl⟩ := mem_image.mp a
    simp at b
  rw [eq,sum_union dis,sum_image (fun _ _ _ _ h => Sum.inl.inj h),
    sum_image (fun _ _ _ _ h => Sum.inr.inj h)]

theorem cprice (d : V → ℝ) (x : E → ℝ) (H : Finset (V ⊕ E)) :
    mass (cweight d x) H = mass d (nodes H) - mass x (labels H) := by
  rw [mass_univ,split_sum]
  simp [wt,cweight,nodes,labels,mass,sum_filter,sub_eq_add_neg]
  rw [← sum_neg_distrib]
  apply sum_congr rfl
  intro e _
  split <;> simp

theorem build_eq (g : Graph V E) (S : Finset V) :
    nodes (buildSet g S) = S ∧ labels (buildSet g S) = inside g S := by
  constructor <;> ext <;> simp [buildSet,pins]

theorem build_valid (g : Graph V E) (m : Admits I A B S) :
    ClosedSet (arcs g I) (pins E A) (pins E B) (buildSet g S) := by
  rw [projection,(build_eq ..).1,(build_eq ..).2]
  exact ⟨m,Subset.refl _⟩

theorem profit_min (nn : ∀ i, 0 ≤ x i)
    (m : Minimum (ClosedSet (arcs g I) (pins E A) (pins E B)) (mass (cweight d x)) H') :
    Minimum (Admits I A B) (profit g d x) (nodes H') := by
  obtain ⟨k,h⟩ := (projection ..).mp m.valid
  refine ⟨k,fun S s => ?_⟩
  have z := m.le _ (build_valid g s)
  rw [cprice,cprice,(build_eq ..).1,(build_eq ..).2] at z
  exact le_trans (sub_le_sub_left (sum_le_sum_of_subset_of_nonneg h (fun e _ _ => nn e)) _) z

end PathTSP.Opt
