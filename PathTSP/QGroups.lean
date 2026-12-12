import PathTSP.QRounds
open Finset
open scoped Classical
noncomputable section
namespace PathTSP.Exact
open LP Opt DP
variable {E V : Type} [Fintype V] [Fintype E] {g : Graph V E}
    {s t : V} {x c u : E → ℚ} {Q A S : Finset V} {M : Finset (Finset V)}
    {B H n : ℕ} {K J U F T : Finset E} {p : E → ℕ}


def cheapQ (c : E → ℚ) (h : ℚ) := univ.filter fun i => c i < h

theorem cheap_eq (c : E → ℚ) (h : ℚ) : cheapQ c h = Graph.cheap (vector c) h := by
  ext i;simp [cheapQ,Graph.cheap,vector]

def benefit (g : Graph V E) (s t : V) (x u : E → ℚ) (A : Finset V) :=
  (if s ∈ A ∨ t ∈ A then 2 else flow g (x+u) A / 2) -
    (A.card - ∑ i ∈ inside g A, x i)

theorem benefit_eq (g : Graph V E) (s t : V) (x u : E → ℚ) :
    vector (benefit g s t x u) = gain g (vector x) (budget g s t (vector x) (vector u)) := by
  funext A
  have e : vector (x+u) = vector x + vector u := by funext i;simp [vector]
  change (benefit g s t x u A:ℝ) = _
  simp only [benefit,gain,budget,Rat.cast_sub,Rat.cast_natCast,cast_sum]
  split <;> simp [flow_cast,e]

def centersQ (f b : V → Finset V) (value : Finset V → ℚ) : Alg.Classes f → Finset V := by
  let S := fun i => univ.filter fun v => Alg.code f v = i
  have ne (i) : (S i).Nonempty := by
    obtain ⟨v,_,h⟩ := mem_image.mp i.property
    exact ⟨v,mem_filter.mpr ⟨mem_univ _,Subtype.ext h⟩⟩
  exact fun i => b (Scan.best (ne i) (fun v => - value (b v)))

theorem centers_eq (f b : V → Finset V) (v : Finset V → ℚ) :
    centersQ f b v = Alg.centers f b (vector v) := by
  have eq : vector (fun i => -v (b i)) = fun i => -vector v (b i) := by
    funext i;simp [vector]
  funext i
  simp only [centersQ,Alg.centers,best_eq,eq]

def groupQ (g : Graph V E) (s t : V) (x u c : E → ℚ) (M : Finset (Finset V)) (h : ℚ) :=
  let f := Alg.partAt g ((univ \ Alg.crossList g M) ∪ cheapQ c h)
  univ.image (centersQ f (Alg.classAt M) (benefit g s t x u))

theorem groups_eq (g : Graph V E) (s t : V) (x u c : E → ℚ) (M : Finset (Finset V)) (h : ℚ) :
    groupQ g s t x u c M h = Alg.groupAt g s t (vector x) (vector u) (vector c) M h := by
  rw [groupQ,cheap_eq]
  simp only [centers_eq,benefit_eq,Alg.groupAt]

def levels (c : E → ℚ) := (univ.image c).filter fun a => 0 < a

theorem levels_eq (c : E → ℚ) : (levels c).image coeQ = Alg.pricesList (vector c) := by
  ext a
  simp [levels,Alg.pricesList,vector]
  constructor
  · rintro ⟨q,⟨⟨i,rfl⟩,m⟩,rfl⟩
    exact ⟨⟨_,rfl⟩,by simpa using m⟩
  rintro ⟨⟨i,rfl⟩,m⟩
  exact ⟨_,⟨⟨i,rfl⟩,by simpa using m⟩,rfl⟩

def width (L : Finset ℚ) (h : ℚ) :=
  h - (insert (0:ℚ) (L.filter fun a => a < h)).max' ⟨_,mem_insert_self ..⟩

theorem width_eq (L : Finset ℚ) (h : ℚ) :
    (width L h:ℝ) = Alg.spacing (L.image coeQ) h := by
  rw [width,Alg.spacing,Rat.cast_sub]
  congr 1
  apply cast_max
  rw [image_insert,coe_eq,Rat.cast_zero]
  congr 1
  ext a
  simp [and_assoc]
  constructor
  · rintro ⟨q,m,l,rfl⟩; exact ⟨⟨_,m,rfl⟩,by simpa using l⟩
  rintro ⟨⟨q,m,rfl⟩,l⟩;exact ⟨_,m,by simpa using l,rfl⟩

def total (c : E → ℚ) (f : ℚ → ℚ) := ∑ h ∈ levels c, width (levels c) h * f h

theorem total_eq (c : E → ℚ) {f : ℚ → ℚ} {r : ℝ → ℝ}
    (h : ∀ a : ℚ, (f a:ℝ) = r a) : (total c f:ℝ) = Alg.integrate (vector c) r := by
  rw [total,Alg.integrate,← levels_eq,sum_image coe_inj.injOn,Rat.cast_sum]
  apply sum_congr rfl
  intro i _
  rw [Rat.cast_mul,width_eq,h];rfl

def weightQ (g : Graph V E) (s t : V) (x u c : E → ℚ) (M : Finset (Finset V)) :=
  fun e => c e - total c (fun h =>
    ∑ A ∈ groupQ g s t x u c M h, if e ∈ inside g A then 1 else 0)

theorem weightQ_eq (g : Graph V E) (s t : V) (x u c : E → ℚ) (M : Finset (Finset V)) :
    vector (weightQ g s t x u c M) = Alg.weightAt g s t (vector x) (vector u) (vector c) M := by
  funext i
  simp only [weightQ,vector,Rat.cast_sub,Alg.weightAt]
  congr 1
  apply total_eq
  intro a
  rw [groups_eq,Rat.cast_sum]
  apply sum_congr rfl
  intro A _
  unfold EdgeVec
  split <;> simp

end PathTSP.Exact
