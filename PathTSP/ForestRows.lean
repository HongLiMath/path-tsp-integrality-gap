import PathTSP.JoinRows
open Finset
open scoped Classical
noncomputable section
namespace PathTSP.LP
open Ell Opt DP

variable {E V : Type} [Fintype V] [Fintype E] {g : Graph V E}
    {s t : V} {x c u : E → ℝ} {Q A S : Finset V} {M : Finset (Finset V)}
    {B H n : ℕ} {K J U F T : Finset E} {p : E → ℕ}


def forestRow (g : Graph V E) (A : Finset V) :=
  upper (inside g A) (A.card - (1:ℤ))
def quotaRow (g : Graph V E) (A : Finset V) :=
  lower (inside g A) (A.card - (2:ℤ))
def treeExtras (g : Graph V E) (M : Finset (Finset V)) :=
  (M.image (quotaRow g)) ∪ equality (univ : Finset E) (Fintype.card V - (1:ℤ))
def forestRows (g : Graph V E) :=
  (univ.filter (fun A : Finset V => A.Nonempty)).image (forestRow g)
def treeRows (g : Graph V E) (M : Finset (Finset V)) :=
  forestRows g ∪ treeExtras g M

theorem fscore (g : Graph V E) (A : Finset V) (x : E → ℝ) :
    (forestRow g A).score x = mass x (inside g A) - (A.card - 1) := by
  simp [forestRow,up_score]
theorem qscore (g : Graph V E) (A : Finset V) (x : E → ℝ) :
    (quotaRow g A).score x = A.card - 2 - mass x (inside g A) := by
  simp [quotaRow,low_score]

theorem tree_eq (g : Graph V E) (M : Finset (Finset V)) :
    Feas (treeRows g M) = TreeLP g M := by
  funext x
  apply propext
  simp only [Feas,treeRows,treeExtras,forestRows,forall_mem_union,eq_score,
    forall_mem_image,Int.cast_sub,Int.cast_natCast,Int.cast_one,fscore,qscore,sub_nonpos]
  constructor
  · rintro ⟨k,f,j,h⟩
    exact ⟨k,h,fun A a => f (mem_filter.mpr ⟨mem_univ _,a⟩),fun _ m => j m⟩
  intro h
  exact ⟨h.box,fun _ m => h.forest _ (mem_filter.mp m).2,h.quota,h.total⟩

theorem count_small {n m z : ℕ} (p : m ≤ n) (w : z ≤ 2) :
    |(((m:ℤ)-z:ℤ):ℝ)| ≤ 2^(n+1) := by
  rw [Int.cast_sub,Int.cast_natCast,Int.cast_natCast,abs_le,pow_succ]
  have a : (m:ℝ) ≤ n := by exact_mod_cast p
  have b : (z:ℝ) ≤ 2 := by exact_mod_cast w
  constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) m,Nat.cast_nonneg (α:=ℝ) z,
    one_le_pow₀ (n:=n) (by norm_num : (1:ℝ) ≤ 2),power_bound n]

theorem tree_bound (g : Graph V E) (M : Finset (Finset V)) :
    Bounds (treeRows g M) (Fintype.card V+1) := by
  apply Bounds.join
  · intro r m
    obtain ⟨A,_,rfl⟩ := mem_image.mp m
    exact up_small _ (by simpa using count_small (card_le_univ A) (by decide : 1 ≤ 2))
  apply Bounds.join
  · intro r m
    obtain ⟨A,_,rfl⟩ := mem_image.mp m
    exact (up_small _ (by simpa using count_small (card_le_univ A) (le_refl 2))).rev
  exact eq_small _ (by simpa using count_small (le_refl (Fintype.card V)) (by decide : 1 ≤ 2))

def treeProbe (g : Graph V E) (M : Finset (Finset V)) : Probe (treeRows g M) :=
  Probe.add (R := forestRows g) {
    localRows := fun x =>
      ((univ.image (densest (closure (V ⊕ E)) g x)).filter Finset.Nonempty).image (forestRow g)
    sound := by
      intro x _ r m
      obtain ⟨A,j,rfl⟩ := mem_image.mp m
      exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp j).2⟩)
    detect := by
      intro x b r m _
      obtain ⟨A,k,rfl⟩ := mem_image.mp m
      obtain ⟨S,u,v,l⟩ := density_test (closure (V ⊕ E)) (g := g)
        (fun i => (b i).1) A (mem_filter.mp k).2
      exact ⟨forestRow g S,mem_image_of_mem _ (mem_filter.mpr ⟨u,v⟩),
        by rw [fscore,fscore];linarith⟩
  } (treeExtras g M)

def treeAlgorithm (g : Graph V E) (M : Finset (Finset V)) (w : E → ℝ) :=
  decode (ideal (treeRows g M) w)

theorem tree_best [Nonempty V] (g : Graph V E) (w : E → ℝ)
    (d : (↑M : Set (Finset V)).PairwiseDisjoint (fun A => A)) :
    Best (Candidate g M) (mass w) (treeAlgorithm g M w) :=
  decoded (tree_formulation d) (by rw [← tree_eq];exact ideal_ok ..)

end PathTSP.LP
