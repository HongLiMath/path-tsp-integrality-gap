import PathTSP.Rows
import Mathlib.Data.Finset.Powerset
open Finset
open scoped Classical
noncomputable section
namespace PathTSP

variable {E : Type} [Fintype E]

def Integral (a : ℝ) := ∃ n : ℤ, a = n
theorem Integral.add {a b} (ha : Integral a) (hb : Integral b) : Integral (a+b) := by
  obtain ⟨n,rfl⟩ := ha
  obtain ⟨m,rfl⟩ := hb
  exact ⟨n+m,by simp⟩
theorem Integral.sub {a b} (ha : Integral a) (hb : Integral b) : Integral (a-b) := by
  obtain ⟨n,rfl⟩ := ha
  obtain ⟨m,rfl⟩ := hb
  exact ⟨n-m,by simp⟩
theorem Integral.endpt {a} (h : Integral a) (z : 0 ≤ a) (o : a ≤ 1) :
    a = 0 ∨ a = 1 := by
  obtain ⟨n,rfl⟩ := h
  have nn : (0:ℤ) ≤ n := by exact_mod_cast z
  have le : n ≤ (1:ℤ) := by exact_mod_cast o
  have e : n = 0 ∨ n = 1 := by omega
  rcases e with rfl|rfl <;> simp
theorem integral_sum (S : Finset E) {x : E → ℝ} (h : ∀ e ∈ S, Integral (x e)) :
    Integral (mass x S) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by simp [mass]⟩
  | @insert i S hi ih =>
    rw [mass,sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih (fun e he => h e (mem_insert_of_mem he)))

def frac (x : E → ℝ) := univ.filter fun e => ¬ Integral (x e)
@[simp] theorem frac_mem {i : E} {x : E → ℝ} : i ∈ frac x ↔ ¬ Integral (x i) := by
  simp [frac]

structure LatticeRows (L : Finset (Finset E)) (x : E → ℝ) : Prop where
  top : univ ∈ L
  bot : ∅ ∈ L
  inf : ∀ A ∈ L, ∀ B ∈ L, A ∩ B ∈ L
  sup : ∀ A ∈ L, ∀ B ∈ L, A ∪ B ∈ L
  int : ∀ A ∈ L, Integral (mass x A)

def atom (L : Finset (Finset E)) (i : E) : Finset E :=
  univ.filter fun j => ∀ A ∈ L, (i ∈ A ↔ j ∈ A)
def atoms (L : Finset (Finset E)) (x : E → ℝ) := (frac x).image (atom L)

variable {L R : Finset (Finset E)} {x d : E → ℝ} {i j : E}
@[simp] theorem atom_mem : j ∈ atom L i ↔ ∀ A ∈ L, (i ∈ A ↔ j ∈ A) := by simp [atom]
theorem atom_self (L : Finset (Finset E)) (i : E) : i ∈ atom L i :=
  atom_mem.mpr fun _ _ => Iff.rfl
theorem atom_eq (h : j ∈ atom L i) : atom L i = atom L j := by
  ext k
  simp only [atom_mem]
  exact ⟨fun g A ha => (atom_mem.mp h A ha).symm.trans (g A ha),
    fun g A ha => (atom_mem.mp h A ha).trans (g A ha)⟩

theorem LatticeRows.diff (h : LatticeRows L x) (i : E) :
    ∃ A ∈ L, ∃ B ∈ L, B ⊆ A ∧ atom L i = A \ B := by
  let P := L.filter fun A => i ∈ A
  let N := L.filter fun A => i ∉ A
  obtain ⟨A,ha,mi⟩ := exists_min_image P Finset.card
    ⟨univ,mem_filter.mpr ⟨h.top,mem_univ i⟩⟩
  obtain ⟨B,hb,ma⟩ := exists_max_image N Finset.card
    ⟨∅,mem_filter.mpr ⟨h.bot,by simp⟩⟩
  obtain ⟨hA,ia⟩ := mem_filter.mp ha
  obtain ⟨hB,ib⟩ := mem_filter.mp hb
  refine ⟨A,hA,A ∩ B,h.inf _ hA _ hB,inter_subset_left,?_⟩
  ext j
  simp only [atom_mem,mem_sdiff,mem_inter]
  constructor
  · intro k
    exact ⟨(k _ hA).mp ia,fun p => ib ((k _ hB).mpr p.2)⟩
  · rintro ⟨ja,nb⟩ C hc
    constructor
    · intro ic
      have eq := eq_of_subset_of_card_le (inter_subset_left (s₁ := A) (s₂ := C))
        (mi _ (mem_filter.mpr ⟨h.inf _ hA _ hc,mem_inter.mpr ⟨ia,ic⟩⟩))
      exact (mem_inter.mp (show j ∈ A ∩ C by rw [eq];exact ja)).2
    · intro jc
      by_contra ic
      have eq := eq_of_subset_of_card_le (show B ⊆ B ∪ C from subset_union_left)
        (ma _ (mem_filter.mpr ⟨h.sup _ hB _ hc,by simp [ib,ic]⟩))
      exact nb ⟨ja,by rw [eq]; exact mem_union_right _ jc⟩

theorem mass_sdiff {A B : Finset E} (h : B ⊆ A) (x : E → ℝ) :
    mass x (A \ B) = mass x A - mass x B := eq_sub_of_add_eq (sum_sdiff h)

theorem LatticeRows.min_two (h : LatticeRows L x) {A : Finset E} (ha : A ∈ atoms L x) :
    2 ≤ (A ∩ frac x).card := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  obtain ⟨B,hb,C,hc,sub,eq⟩ := h.diff i
  have int : Integral (mass x (atom L i)) := by
    rw [eq,mass_sdiff sub]; exact (h.int _ hb).sub (h.int _ hc)
  by_contra! less
  have s : atom L i ∩ frac x = {i} := by
    symm
    apply eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_inter.mpr ⟨atom_self L i,hi⟩))
    rw [card_singleton];omega
  have rest : Integral (mass x ((atom L i).erase i)) := by
    apply integral_sum
    intro j hj
    obtain ⟨ne,hj⟩ := mem_erase.mp hj
    by_contra n
    have e := mem_inter.mpr ⟨hj,frac_mem.mpr n⟩
    rw [s,mem_singleton] at e
    exact ne e
  have z : mass x (atom L i) - mass x ((atom L i).erase i) = x i := by
    exact sub_eq_of_eq_add (by rw [add_comm];exact (sum_erase_add _ _ (atom_self L i)).symm)
  exact frac_mem.mp hi (z ▸ int.sub rest)

theorem atom_disj {A B : Finset E} (ha : A ∈ atoms L x) (hb : B ∈ atoms L x) (ne : A ≠ B) :
    Disjoint A B := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp ha
  obtain ⟨j,_,rfl⟩ := mem_image.mp hb
  exact disjoint_left.mpr fun k h₁ h₂ => ne ((atom_eq h₁).trans (atom_eq h₂).symm)

theorem LatticeRows.bound (h : LatticeRows L x) :
    2 * (atoms L x).card ≤ (frac x).card := by
  let f := fun A : Finset E => A ∩ frac x
  have dis : (↑(atoms L x) : Set (Finset E)).PairwiseDisjoint f := by
    intro A ha B hb ne
    exact (atom_disj ha hb ne).mono inter_subset_left inter_subset_left
  have s : (atoms L x).biUnion f ⊆ frac x := by
    intro e he
    obtain ⟨A,_,h⟩ := mem_biUnion.mp he
    exact (mem_inter.mp h).2
  have c := card_le_card s
  rw [card_biUnion dis] at c
  have lo := sum_le_sum (s := atoms L x) (fun A ha => h.min_two ha)
  simpa [Nat.mul_comm] using lo.trans c

theorem atom_mass {S : Finset E} (hs : S ∈ L) (sd : Supported (frac x) d) :
    mass d S = ∑ A ∈ (atoms L x).filter (fun A => A ⊆ S), mass d A := by
  let R := (atoms L x).filter (fun A => A ⊆ S)
  have dis : (↑R : Set (Finset E)).PairwiseDisjoint (fun A => A) := by
    intro A ha B hb ne
    exact atom_disj (mem_filter.mp ha).1 (mem_filter.mp hb).1 ne
  have sub : R.biUnion (fun A => A) ⊆ S := by
    intro i hi
    obtain ⟨A,ha,he⟩ := mem_biUnion.mp hi
    exact (mem_filter.mp ha).2 he
  unfold mass
  rw [← sum_biUnion dis]
  symm
  apply sum_subset sub
  intro i hi notin
  apply sd i
  intro fi
  apply notin
  refine mem_biUnion.mpr ⟨atom L i,mem_filter.mpr ⟨mem_image_of_mem _ fi,?_⟩,atom_self L i⟩
  exact fun j hj => (atom_mem.mp hj S hs).mp hi

theorem LatticeRows.whole (h : LatticeRows L x) (sd : Supported (frac x) d) :
    mass d univ = ∑ A ∈ atoms L x, mass d A := by
  rw [atom_mass h.top sd]
  simp

theorem LatticeRows.nonzero (h : LatticeRows L x) (k : LatticeRows R x)
    (fr : (frac x).Nonempty) :
    ∃ d, Supported (frac x) d ∧ (∀ A ∈ L, mass d A = 0) ∧ (∀ A ∈ R, mass d A = 0) ∧
      (∃ e, d e ≠ 0) := by
  obtain ⟨i,hi⟩ := fr
  let P := atoms L x
  let Q := atoms R x
  let C := atom R i
  have mem : C ∈ Q := mem_image_of_mem _ hi
  let F := P.image measureRow ∪ (Q.erase C).image measureRow
  by_contra! no
  have det : Determines (frac x) F := by
    intro d sd z
    have l (A) (ha : A ∈ P) : mass d A = 0 :=
      z _ (mem_union_left _ (mem_image_of_mem measureRow ha))
    have r (A) (ha : A ∈ Q.erase C) : mass d A = 0 :=
      z _ (mem_union_right _ (mem_image_of_mem measureRow ha))
    have tot : mass d univ = 0 := (h.whole sd).trans (sum_eq_zero l)
    have c : mass d C = 0 := by
      have e := sum_erase_add Q (mass d) mem
      rw [sum_eq_zero r,zero_add] at e
      exact e.trans ((k.whole sd).symm.trans tot)
    have r' (A) (ha : A ∈ Q) : mass d A = 0 := by
      by_cases e : A = C
      · rw [e,c]
      · exact r _ (mem_erase.mpr ⟨e,ha⟩)
    apply no d sd
    · intro A ha
      rw [atom_mass ha sd]
      exact sum_eq_zero fun B hb => l B (mem_filter.mp hb).1
    · intro A ha
      rw [atom_mass ha sd]
      exact sum_eq_zero fun B hb => r' B (mem_filter.mp hb).1
  have len : (frac x).card ≤ P.card + (Q.erase C).card :=
    det.bound.trans ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))
  have k₁ : 2*P.card ≤ (frac x).card := h.bound
  have k₂ : 2*Q.card ≤ (frac x).card := k.bound
  have n := card_erase_add_one mem
  omega

end PathTSP
