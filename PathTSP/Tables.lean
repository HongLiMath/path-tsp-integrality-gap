import PathTSP.RationalGap
open Finset
open scoped Classical
noncomputable section
namespace PathTSP.Tables

variable {I J : Type} [Fintype I] [DecidableEq I]

def store [DecidableEq J] (K : Finset I) (f : I → J) := K.image fun i => (i,f i)

theorem distinct (K : Finset I) (f : I → J) :
    Set.InjOn (fun i => (i,f i)) (K : Set I) := fun _ _ _ _ h => congrArg Prod.fst h

theorem entries [DecidableEq J] (K : Finset I) (f : I → J) : (store K f).card = K.card :=
  card_image_of_injOn (distinct K f)

def read (A : Finset (I × ℝ)) (i : I) := ∑ v ∈ A, if v.1 = i then v.2 else 0

theorem read_store (f : I → ℝ) : read (store univ f) = f := by
  funext i
  rw [read,store,sum_image (distinct _ _)]
  simp

/-- One pass over the keys evaluates a subproblem and saves both outputs.
The rest of the calculation reads the resulting table only. -/
def collectOnce [DecidableEq J] (K : Finset I) (f : I → J × ℕ) :=
  let A := store K f
  (A.image (fun z => (z.1,z.2.1)),∑ z ∈ A, z.2.2)

theorem single_pass [DecidableEq J] (K : Finset I) (f : I → J × ℕ) :
    collectOnce K f = Alg.collect K f := by
  dsimp only [collectOnce,Alg.collect,store]
  rw [image_image,sum_image (distinct _ _)]
  rfl

/-- Save all partial solutions before processing the next pivot. -/
def solveTable (P : Matrix I I ℝ) (d : I → ℝ) :
    List I → Finset ((Option I × I) × ℝ) × ℕ
  | [] => (store univ (fun _ => 0), (Fintype.card I + 1)*Fintype.card I)
  | i::l =>
    let t := solveTable P d l
    let old := fun j k => read t.1 (j,k)
    let fresh := fun z : Option I × I =>
      LP.eliminate P i (old (some i)) (LP.column P d z.1) (old z.1) z.2
    let a := store univ fresh
    (a,t.2+a.card)

theorem solve_table (P : Matrix I I ℝ) (d : I → ℝ) (l : List I) :
    read (solveTable P d l).1 = (fun z => LP.systems P d l z.1 z.2) ∧
    (solveTable P d l).2 = (l.length+1)*(Fintype.card I+1)*Fintype.card I := by
  induction l with
  | nil => simp [solveTable,read_store,LP.systems]
  | cons i l ih =>
    simp only [solveTable,read_store,LP.systems,ih.1,ih.2,entries,card_univ,
      Fintype.card_prod,Fintype.card_option,List.length_cons]
    exact ⟨trivial,by ring⟩

theorem gauss_table (a : Ell.Shape I) (d : I → ℝ) :
    let t := solveTable a.P d univ.toList
    (fun i => read t.1 (none,i)) = LP.gauss a d ∧ t.2 = LP.linCells (Fintype.card I) := by
  dsimp only
  rw [(solve_table ..).1,(solve_table ..).2,length_toList,card_univ]
  exact ⟨rfl,rfl⟩

variable {V : Type} [Fintype V]

def updates (g : Graph V I) (M : Finset (Finset V)) (p : I → ℕ) (x : I → ℝ) :
    ℕ → Finset (I × ℝ) × ℕ
  | 0 => (store univ (fun _ => 0), Fintype.card I)
  | k+1 =>
    let t := updates g M p x k
    let a := store univ (Opt.step g M p x (read t.1))
    (a,t.2+a.card)

theorem updates_table (g : Graph V I) (M : Finset (Finset V)) (p : I → ℕ) (x : I → ℝ)
    (k : ℕ) :
    read (updates g M p x k).1 = Opt.rounds g M p x k ∧
    (updates g M p x k).2 = Fintype.card I * (k+1) := by
  induction k with
  | zero => simp [updates,read_store,Opt.rounds];rfl
  | succ k ih =>
    simp only [updates,read_store,Opt.rounds,ih.1,ih.2,entries,card_univ]
    exact ⟨trivial,by ring⟩

end PathTSP.Tables
