import PathTSP.ForestRows
open Finset
open scoped Classical
noncomputable section
namespace PathTSP.LP
open Ell Opt DP

variable {E V : Type} [Fintype V] [Fintype E] {g : Graph V E}
    {s t : V} {x c u : E → ℝ} {Q A S : Finset V} {M : Finset (Finset V)}
    {B H n : ℕ} {K J U F T : Finset E} {p : E → ℕ}


def rhsCut (s t : V) (S : Finset V) : ℤ := if separates s t S then 1 else 2
def hkRow (g : Graph V E) (s t : V) (S : Finset V) :=
  lower (cut g S) (rhsCut s t S)
def hkCuts (g : Graph V E) (s t : V) :=
  (univ.filter proper).image (hkRow g s t)
def degRows (g : Graph V E) (s t : V) :=
  univ.biUnion fun v => equality (cut g {v}) (if v = s ∨ v = t then (1:ℤ) else 2)
def hkRows (g : Graph V E) (s t : V) := hkCuts g s t ∪ degRows g s t

theorem hscore (g : Graph V E) (s t : V) (S : Finset V) (x : E → ℝ) :
    (hkRow g s t S).score x =
      (if separates s t S then (1:ℝ) else 2) - cap g x S := by
  simp [hkRow,low_score,rhsCut,cap,apply_ite Int.cast]

theorem hk_eq (g : Graph V E) (ne : s ≠ t) : Feas (hkRows g s t) = HK g s t := by
  funext x
  apply propext
  simp only [hkRows,Feas,forall_mem_union,hkCuts,forall_mem_image,hscore,sub_nonpos]
  have eq : (∀ r ∈ degRows g s t, r.score x ≤ 0) ↔
      ∀ v, cap g x {v} = if v = s ∨ v = t then 1 else 2 := by
    have e (v : V) : (∀ r ∈ equality (cut g {v}) (if v = s ∨ v = t then 1 else 2),
        r.score x ≤ 0) ↔ cap g x {v} = if v = s ∨ v = t then 1 else 2 := by
      rw [eq_score];simp [cap,apply_ite Int.cast]
    constructor
    · exact fun h v => (e v).mp fun r m => h r (mem_biUnion.mpr ⟨v,mem_univ _,m⟩)
    intro h r m
    obtain ⟨v,_,k⟩ := mem_biUnion.mp m
    exact (e v).mpr (h v) _ k
  rw [eq]
  constructor
  · rintro ⟨k,h,j⟩
    exact ⟨ne,fun i => (k i).1,j,fun S p => h (mem_filter.mpr ⟨mem_univ _,p⟩)⟩
  exact fun h => ⟨fun i => ⟨h.nn i,h.edge_bound i⟩,fun _ p => h.cuts _ (mem_filter.mp p).2,h.deg⟩

theorem hk_bound (g : Graph V E) (s t : V) : Bounds (hkRows g s t) 1 := by
  apply Bounds.join
  · intro r m
    obtain ⟨S,_,rfl⟩ := mem_image.mp m
    apply Row.small.rev
    apply up_small
    unfold rhsCut;split <;> norm_num
  intro r m
  obtain ⟨v,_,e⟩ := mem_biUnion.mp m
  exact eq_small (cut g {v}) (j := if v = s ∨ v = t then 1 else 2) (by split <;> norm_num) r e

def hkTests (o : MinCut g x) (s t : V) :=
  insert (o.val ∅ s t) (univ.image fun i : V × V => o.val {(s,t)} i.1 i.2)

theorem detects_cut (o : MinCut g x) (s t : V) (m : proper S) :
    ∃ A ∈ hkTests o s t, proper A ∧ (hkRow g s t S).score x ≤ (hkRow g s t A).score x := by
  by_cases k : separates s t S
  · have n : s ≠ t := fun e => k (by rw [e])
    have h := o.ok ∅ s t ⟨{s},by simp [Tied],by simp,by simp [n.symm]⟩
    have a : separates s t (o.val ∅ s t) := fun y => h.valid.right (y.mp h.valid.left)
    have z := h.separate (I := ∅) (by simp [Tied]) k
    exact ⟨_,mem_insert_self ..,proper_of_in_out h.valid.left h.valid.right,
      by rw [hscore,hscore,if_pos k,if_pos a];linarith⟩
  obtain ⟨a,i⟩ := m.1
  obtain ⟨b,_,j⟩ := not_subset.mp (show ¬univ ⊆ S from fun h => m.2 (Subset.antisymm (subset_univ _) h))
  have w : Shore {(s,t)} a b S := ⟨by simpa [Tied] using (not_not.mp k : s ∈ S ↔ t ∈ S),i,j⟩
  have h := o.ok _ _ _ ⟨_,w⟩
  have y : ¬ separates s t (o.val {(s,t)} a b) := fun e => e (h.valid.tied (s,t) (by simp))
  exact ⟨o.val {(s,t)} a b,mem_insert_of_mem (mem_image_of_mem _ (mem_univ (a,b))),
    proper_of_in_out h.valid.left h.valid.right,by rw [hscore,hscore,if_neg k,if_neg y];linarith [h.le _ w]⟩

def hkCheck (g : Graph V E) (s t : V) (x : E → ℝ) :=
  if h : Box x then
    ((hkTests (findCut g x (fun i => (h i).1)) s t).filter proper).image (hkRow g s t)
  else ∅

def hkProbe (g : Graph V E) (s t : V) : Probe (hkRows g s t) :=
  Probe.add (R := hkCuts g s t) {
    localRows := hkCheck g s t
    sound := by
      intro x b
      rw [hkCheck,dif_pos b]
      intro r m
      obtain ⟨A,j,rfl⟩ := mem_image.mp m
      exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp j).2⟩)
    detect := by
      intro x b r m _
      obtain ⟨A,j,rfl⟩ := mem_image.mp m
      rw [hkCheck,dif_pos b]
      obtain ⟨S,u,v,l⟩ := detects_cut (findCut g x (fun i => (b i).1)) s t (mem_filter.mp j).2
      exact ⟨_,mem_image_of_mem _ (mem_filter.mpr ⟨u,v⟩),l⟩
  } (degRows g s t)

end PathTSP.LP
