import PathTSP.Atoms
import PathTSP.Segment
import PathTSP.Couple
import Mathlib.Data.Fintype.Sum
open Finset
open scoped Classical
noncomputable section
namespace PathTSP
variable {E : Type} [Fintype E]

def EdgeVec (T : Finset E) (e : E) : ℝ := if e ∈ T then 1 else 0

theorem vec_mass (T A : Finset E) : mass (EdgeVec T) A = ((T ∩ A).card : ℝ) := by
  unfold mass EdgeVec
  rw [← sum_filter,show A.filter (fun e => e ∈ T) = T ∩ A by ext; simp [and_comm]]
  simp

structure FloorRule (E : Type) where
  val : Finset E → ℝ
  int : ∀ A, Integral (val A)
  super : ∀ A B, val A + val B ≤ val (A ∩ B) + val (A ∪ B)

namespace FloorRule
variable {u v : FloorRule E} {x d : E → ℝ} {n : ℕ}

def rules (u : FloorRule E) (x : E → ℝ) :=
  insert univ (insert ∅ (univ.filter fun A => mass x A = u.val A))

theorem mod_mass (x : E → ℝ) (A B : Finset E) :
    mass x (A ∪ B) + mass x (A ∩ B) = mass x A + mass x B := sum_union_inter

theorem closed (u : FloorRule E) (hx : ∀ A, u.val A ≤ mass x A)
    (full : Integral (mass x univ)) : LatticeRows (u.rules x) x := by
  have eq (A B) (ha : mass x A = u.val A) (hb : mass x B = u.val B) :
      mass x (A ∩ B) = u.val (A ∩ B) ∧ mass x (A ∪ B) = u.val (A ∪ B) := by
    have i := hx (A ∩ B)
    have j := hx (A ∪ B)
    have k := mod_mass x A B
    have l := u.super A B
    constructor <;> linarith
  have mem (S) : S ∈ u.rules x ↔ S = univ ∨ S = ∅ ∨ mass x S = u.val S := by simp [rules]
  have pair (A) (ha : A ∈ u.rules x) (B) (hb : B ∈ u.rules x) :
      A ∩ B ∈ u.rules x ∧ A ∪ B ∈ u.rules x := by
    have top : univ ∈ u.rules x := by simp [rules]
    have bot : ∅ ∈ u.rules x := by simp [rules]
    rcases (mem _).mp ha with rfl|rfl|a
    · rw [union_eq_left.mpr (subset_univ _),univ_inter]; exact ⟨hb,top⟩
    · simp [hb,bot]
    rcases (mem _).mp hb with rfl|rfl|b
    · rw [union_eq_right.mpr (subset_univ _),inter_univ]; exact ⟨ha,top⟩
    · simp [ha,bot]
    obtain ⟨l,j⟩ := eq A B a b
    simp [mem,l,j]
  refine ⟨by simp [rules],by simp [rules],fun A h B k => (pair A h B k).1,
    fun A h B k => (pair A h B k).2,?_⟩
  intro A ha
  rcases (mem _).mp ha with rfl|rfl|e
  · exact full
  · exact ⟨0,by simp [mass]⟩
  · rw [e]; exact u.int A

structure Feas (u v : FloorRule E) (n : ℕ) (x : E → ℝ) : Prop where
  lo : ∀ i, 0 ≤ x i
  hi : ∀ i, x i ≤ 1
  full : mass x univ = n
  left : ∀ A, u.val A ≤ mass x A
  right : ∀ A, v.val A ≤ mass x A

def Realized (u v : FloorRule E) (n : ℕ) (x : E → ℝ) : Prop :=
  ∃ p : Law (Finset E), (∀ i, p.pr (fun T => i ∈ T) = x i) ∧
    ∀ T, 0 < p.w T → Feas u v n (EdgeVec T)

theorem Feas.int_case (h : Feas u v n x) (z : ¬ (frac x).Nonempty) : Realized u v n x := by
  let T := univ.filter fun i => x i = 1
  have eq : EdgeVec T = x := by
    funext i
    have ix : Integral (x i) := of_not_not fun he => z ⟨i,frac_mem.mpr he⟩
    rcases ix.endpt (h.lo i) (h.hi i) with zero|one <;> simp [EdgeVec,T, *]
  refine ⟨Law.pure T,?_,?_⟩
  · intro e
    rw [Law.pure_pr]
    have he := congrFun eq e
    by_cases k : e ∈ T <;> simp [EdgeVec,k] at he ⊢ <;> exact he
  · intro S hs
    by_cases a : S = T
    · rw [a,eq]; exact h
    · simp [Law.pure,a] at hs

theorem Realized.blend {y : E → ℝ} (h : Realized u v n x) (k : Realized u v n y)
    {t : ℝ} (ht : 0 ≤ t) (hl : t ≤ 1) :
    Realized u v n (fun e => (1-t)*x e+t*y e) := by
  obtain ⟨p,hp,m⟩ := h
  obtain ⟨q,hq,l⟩ := k
  refine ⟨p.blend q t ht hl,fun e => by rw [Law.blend_pr,hp,hq],?_⟩
  intro T pos
  rcases (p.nonneg T).eq_or_lt with a|a
  · rcases (q.nonneg T).eq_or_lt with b|b
    · simp [Law.blend,← a,← b] at pos
    · exact l _ b
  · exact m _ a

abbrev RowType (E : Type) := (E ⊕ Unit ⊕ Finset E) × Bool

def slack (u v : FloorRule E) (n : ℕ) (x : E → ℝ) : RowType E → ℝ
  | (.inl i,true) => x i
  | (.inl i,false) => 1-x i
  | (.inr (.inl _),true) => mass x univ - n
  | (.inr (.inl _),false) => n - mass x univ
  | (.inr (.inr A),true) => mass x A - u.val A
  | (.inr (.inr A),false) => mass x A - v.val A

def slope (d : E → ℝ) : RowType E → ℝ
  | (.inl i,true) => d i
  | (.inl i,false) => -d i
  | (.inr (.inl _),true) => mass d univ
  | (.inr (.inl _),false) => -mass d univ
  | (.inr (.inr A),_) => mass d A

theorem feas_iff : u.Feas v n x ↔ ∀ j, 0 ≤ u.slack v n x j := by
  constructor
  · intro h j
    rcases j with ⟨i|i|A,b⟩ <;> cases b <;>
      simp [slack,h.lo,h.hi,h.left,h.right,h.full]
  · intro h
    exact ⟨fun i => h (.inl i,true),fun i => sub_nonneg.mp (h (.inl i,false)),
      le_antisymm (sub_nonneg.mp (h (.inr (.inl ()),false))) (sub_nonneg.mp (h (.inr (.inl ()),true))),
      fun A => sub_nonneg.mp (h (.inr (.inr A),true)),
      fun A => sub_nonneg.mp (h (.inr (.inr A),false))⟩

theorem linear (u v : FloorRule E) (n : ℕ) (x d : E → ℝ) (t : ℝ) :
    u.slack v n (fun i => x i + t*d i) = fun j => u.slack v n x j + t*slope d j := by
  funext j
  rcases j with ⟨i|i|A,b⟩ <;> cases b <;> simp only [slack,slope,mass_line] <;> ring

theorem zero_slope (sd : Supported (frac x) d)
    (a : ∀ A ∈ u.rules x, mass d A = 0) (b : ∀ A ∈ v.rules x, mass d A = 0)
    (n : ℕ) : ∀ j, u.slack v n x j = 0 → slope d j = 0 := by
  have t := a univ (by simp [rules])
  rintro ⟨i|i|A,q⟩ h
  · cases q
    · simp only [slack,sub_eq_zero] at h
      have ix : Integral (x i) := ⟨1,by rw [← h];simp⟩
      simp [slope,sd i (by simp [ix])]
    · change x i = 0 at h
      have ix : Integral (x i) := ⟨0,by simp [h]⟩
      exact sd i (by simp [ix])
  · cases q <;> simp [slope,t]
  · cases q
    · exact b A (by simp [rules,(sub_eq_zero.mp (show mass x A - v.val A = 0 from h))])
    · exact a A (by simp [rules,(sub_eq_zero.mp (show mass x A - u.val A = 0 from h))])

theorem round (h : u.Feas v n x) : u.Realized v n x := by
  by_contra no
  let B := fun x => u.Feas v n x ∧ ¬ u.Realized v n x
  obtain ⟨y,⟨hy,bad⟩,last⟩ := last_face (u.slack v n) B ⟨x,h,no⟩
  have fr : (frac y).Nonempty := of_not_not (fun z => bad (hy.int_case z))
  have tot : Integral (mass y univ) := ⟨n,by simp [hy.full]⟩
  obtain ⟨d,sd,lu,lv,i,non⟩ :=
    (u.closed hy.left tot).nonzero (v.closed hy.right tot) fr
  have both : (∃ j, slope d j < 0) ∧ (∃ j, 0 < slope d j) := by
    rcases lt_or_gt_of_ne non with a|a
    · exact ⟨⟨(.inl i,true),a⟩,⟨(.inl i,false),neg_pos.mpr a⟩⟩
    · exact ⟨⟨(.inl i,false),neg_neg_of_pos a⟩,⟨(.inl i,true),a⟩⟩
  obtain ⟨l,r,hl,hr,pl,pr,el,er⟩ :=
    segment (feas_iff.mp hy) (zero_slope sd lu lv n) both.1 both.2
  have ready (t : ℝ) (p : ∀ j, 0 ≤ u.slack v n y j + t * slope d j)
      (inc : (active (u.slack v n y)).card <
        (active (fun j => u.slack v n y j + t * slope d j)).card) :
      u.Realized v n (fun i => y i + t*d i) := by
    rw [← linear] at inc
    have ok : u.Feas v n (fun i => y i + t*d i) := by
      rw [feas_iff,linear]; exact p
    exact of_not_not fun hn => last _ inc ⟨ok,hn⟩
  obtain ⟨t,ht,ht',eq⟩ := between hl hr
  have res := (ready _ pl el).blend (ready _ pr er) ht ht'
  simp only [eq] at res
  exact bad res

end FloorRule
end PathTSP
