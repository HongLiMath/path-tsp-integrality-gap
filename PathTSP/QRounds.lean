import PathTSP.QRepair
open Finset
open scoped Classical
noncomputable section
namespace PathTSP.Exact
open LP Opt DP
variable {E V : Type} [Fintype V] [Fintype E] {g : Graph V E}
    {s t : V} {x c u : E → ℚ} {Q A S : Finset V} {M : Finset (Finset V)}
    {B H n : ℕ} {K J U F T : Finset E} {p : E → ℕ}


def coeQ (a : ℚ) : ℝ := a
theorem coe_inj : Function.Injective coeQ := Rat.cast_injective
@[simp] theorem coe_eq (a : ℚ) : coeQ a = (a:ℝ) := rfl

theorem cast_max {A : Finset ℚ} {D : Finset ℝ} (k : A.image coeQ = D)
    (a : A.Nonempty) (d : D.Nonempty) : (A.max' a:ℝ) = D.max' d := by
  apply le_antisymm
  · exact le_max' D _ (k ▸ mem_image_of_mem coeQ (max'_mem _ _))
  have h : D.max' d ∈ A.image coeQ := k.symm ▸ max'_mem D d
  obtain ⟨v,m,e⟩ := mem_image.mp h
  rw [← e,coe_eq];exact_mod_cast le_max' A v m

theorem cast_sum (c : E → ℚ) (A : Finset E) : ((∑ i ∈ A, c i:ℚ):ℝ) = mass (vector c) A := by
  simp [mass,vector]

def stage (g : Graph V E) (M : Finset (Finset V)) (p : E → ℕ) (x u : E → ℚ) (i : E) :=
  let f := fun S => 2 - flow g x S - ∑ j ∈ (cut g S).erase i, u j
  let D := insert (0:ℚ) ((applicable g M p i).image f)
  D.max' ⟨0,mem_insert_self ..⟩

theorem stage_eq (g : Graph V E) (M : Finset (Finset V)) (p : E → ℕ) (x u : E → ℚ) :
    vector (stage g M p x u) = step g M p (vector x) (vector u) := by
  funext i
  apply cast_max
  rw [image_insert,image_image]
  simp only [Function.comp_def,coe_eq,Rat.cast_zero,Rat.cast_sub,Rat.cast_ofNat,flow_cast,cast_sum]

def recallQ (A : Finset (E × ℚ)) (i : E) := ∑ v ∈ A, if v.1 = i then v.2 else 0
theorem recall_eq (f : E → ℚ) : recallQ (Tables.store univ f) = f := by
  funext i
  rw [recallQ,Tables.store,sum_image (Tables.distinct _ _)]
  simp

def roundsQ (g : Graph V E) (M : Finset (Finset V)) (p : E → ℕ) (x : E → ℚ) :
    ℕ → Finset (E × ℚ)
  | 0 => Tables.store univ (fun _ => 0)
  | k+1 =>
    let prev := roundsQ g M p x k
    Tables.store univ (stage g M p x (recallQ prev))

theorem rounds_eq (g : Graph V E) (M : Finset (Finset V)) (p : E → ℕ) (x : E → ℚ) (k : ℕ) :
    vector (recallQ (roundsQ g M p x k)) = rounds g M p (vector x) k := by
  induction k with
  | zero => rw [roundsQ,recall_eq,rounds];funext i;simp [vector]
  | succ k ih => rw [roundsQ,recall_eq,stage_eq,ih,rounds]

def marked (g : Graph V E) (N : Finset (Finset V)) (x u : E → ℚ) :=
  N.filter fun A => flow g (x+u) A = 2

theorem marked_eq (g : Graph V E) (N : Finset (Finset V)) (x u : E → ℚ) :
    marked g N x u = N.filter fun A => cap g (vector x + vector u) A = 2 := by
  apply filter_congr
  intro A _
  have e : vector (x+u) = vector x + vector u := by funext i;simp [vector]
  rw [← e,← flow_cast]
  norm_cast

def rank (c : E → ℚ) :=
  let idx := Fintype.equivFin E
  fun j => (univ.filter fun i => c i < c j ∨ (c i = c j ∧ idx i < idx j)).card

def order (c : E → ℚ) :=
  fun e : E × Bool => 2*rank c e.1 + if e.2 then 1 else 0

theorem order_eq (c : E → ℚ) : order c = Alg.priorities (vector c) := by
  funext e
  simp [order,rank,Alg.priorities,Alg.rankByCost,vector]

end PathTSP.Exact
