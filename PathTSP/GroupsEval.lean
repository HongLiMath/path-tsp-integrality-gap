import PathTSP.PayMemo
open Finset
open scoped Classical
noncomputable section
namespace PathTSP.Alg
open Opt DP LP

variable {E V : Type} [Fintype V] [Fintype E] {g : Graph V E}
    {s t : V} {x c u : E → ℝ} {Q A S : Finset V} {M : Finset (Finset V)}
    {B H n : ℕ} {K J U F T : Finset E} {p : E → ℕ}


variable {h : ℝ}
def partAt (g : Graph V E) (F : Finset E) (v : V) :=
  flood {v} (edgeRel g F) (Fintype.card V)

theorem partAt_eq (g : Graph V E) (F : Finset E) : partAt g F = g.part F :=
  funext fun v => (components g F v).symm

def partitionRel (M : Finset (Finset V)) (v z : V) := ∀ A ∈ M, v ∈ A ↔ z ∈ A

theorem rel_eq (k : ListOf g s t x u M) :
    partitionRel M = SameBlock g s t x u :=
  funext fun i => funext fun j => propext (block_list k i j).symm

def classAt (M : Finset (Finset V)) (v : V) :=
  univ.filter (partitionRel M v)

theorem class_eq (k : ListOf g s t x u M) :
    classAt M = block g s t x u := by funext v;rw [classAt,rel_eq k];rfl

def crossList (g : Graph V E) (M : Finset (Finset V)) :=
  univ.filter fun i => ¬ partitionRel M (g.src i) (g.dst i)

theorem cross_eq (k : ListOf g s t x u M) :
    crossList g M = Interblock g s t x u := by rw [crossList,rel_eq k];rfl

abbrev Classes (f : V → Finset V) := ↥(univ.image f)
def code (f : V → Finset V) (v : V) : Classes f :=
  ⟨f v,mem_image_of_mem _ (mem_univ _)⟩

def centers (f b : V → Finset V) (value : Finset V → ℝ) : Classes f → Finset V := by
  let S := fun i => univ.filter fun v => code f v = i
  have ne (i) : (S i).Nonempty := by
    obtain ⟨v,_,h⟩ := mem_image.mp i.property
    exact ⟨v,mem_filter.mpr ⟨mem_univ _,Subtype.ext h⟩⟩
  exact fun i => b (Scan.best (ne i) (fun v => - value (b v)))

def groupAt (g : Graph V E) (s t : V) (x u c : E → ℝ) (M : Finset (Finset V)) (h : ℝ) :=
  let f := partAt g ((univ \ crossList g M) ∪ Graph.cheap c h)
  univ.image (centers f (classAt M) (gain g x (budget g s t x u)))

theorem group_eq (D : Setup g s t x u c p) (k : ListOf g s t x u M) (h : ℝ) :
    groupAt g s t x u c M h = (anchors D h).set := by
  unfold groupAt
  rw [partAt_eq,class_eq k,cross_eq k]
  rfl

def pricesList (c : E → ℝ) := (univ.image c).filter fun a => 0 < a
def spacing (L : Finset ℝ) (h : ℝ) :=
  h - (insert (0:ℝ) (L.filter fun a => a < h)).max' ⟨_,mem_insert_self ..⟩

theorem spacing_eq (z : ∀ i, 0 ≤ c i) (m : h ∈ pricesList c) :
    spacing (pricesList c) h = (buildGrid c z).width h := (width_eq (d:=buildGrid c z) m).symm

def integrate (c : E → ℝ) (f : ℝ → ℝ) :=
  ∑ h ∈ pricesList c, spacing (pricesList c) h * f h

theorem integrate_eq (z : ∀ i, 0 ≤ c i) (f : ℝ → ℝ) :
    integrate c f = (buildGrid c z).integral f :=
  sum_congr rfl fun _ m => congrArg (· * _) (spacing_eq z m)

def weightAt (g : Graph V E) (s t : V) (x u c : E → ℝ) (M : Finset (Finset V)) :=
  fun e => c e - integrate c (fun h =>
    ∑ A ∈ groupAt g s t x u c M h, EdgeVec (inside g A) e)

theorem weight_eq (D : Setup g s t x u c p) (k : ListOf g s t x u M) :
    weightAt g s t x u c M = wTree D := by
  funext e
  simp only [weightAt,group_eq D k,integrate_eq D.nn]
  rfl

def connectAt (g : Graph V E) (c : E → ℝ) : ℕ → Finset E → Finset E
  | 0, _ => ∅
  | n+1, A =>
    let F := univ.filter fun e => g.dst e ∉ partAt g A (g.src e)
    if ne : F.Nonempty then
      let e := Scan.best ne c
      insert e (connectAt g c n (insert e A))
    else ∅

theorem connect_eq (g : Graph V E) (c : E → ℝ) (n : ℕ) (A : Finset E) :
    connectAt g c n A = kruskal g c n A := by
  induction n generalizing A with
  | zero => rfl
  | succ n ih =>
    simp only [connectAt,kruskal,partAt_eq,Graph.part_mem,ih]

end PathTSP.Alg
