import PathTSP.Basic
open Finset
open scoped Classical
noncomputable section
namespace PathTSP.Scan
variable {A I : Type} {S : Finset A} {β : Type} [LinearOrder β]

def minima (S : Finset A) (f : A → β) :=
  S.filter fun a => ∀ b ∈ S, f a ≤ f b

theorem minima_ok {a : A} {f : A → β} (k : a ∈ minima S f) :
    a ∈ S ∧ ∀ b ∈ S, f a ≤ f b := mem_filter.mp k

theorem minima_ne (h : S.Nonempty) (f : A → β) : (minima S f).Nonempty := by
  obtain ⟨x,m,k⟩ := exists_min_image S f h
  exact ⟨x,mem_filter.mpr ⟨m,k⟩⟩

def screen (f : A → I → β) : List I → Finset A → Finset A
  | [], S => S
  | i :: l, S => screen f l (minima S fun a => f a i)

theorem screen_ok (f : A → I → β) (l : List I) (h : S.Nonempty) :
    (screen f l S).Nonempty ∧ screen f l S ⊆ S ∧
    ∀ a ∈ screen f l S, ∀ b ∈ screen f l S, ∀ i ∈ l, f a i = f b i := by
  induction l generalizing S with
  | nil => exact ⟨h,Subset.refl _,by simp⟩
  | cons i l ih =>
    obtain ⟨e,sub,k⟩ := ih (minima_ne h (fun a => f a i))
    rw [screen]
    refine ⟨e,sub.trans (filter_subset ..),fun a ma b mb j m => ?_⟩
    rcases List.mem_cons.mp m with rfl|m
    · obtain ⟨u,v⟩ := mem_filter.mp (sub ma)
      obtain ⟨w,y⟩ := mem_filter.mp (sub mb)
      exact le_antisymm (v _ w) (y _ u)
    exact k _ ma _ mb _ m

variable [Fintype I]

def lex (f : A → I → β) (h : S.Nonempty) :=
  let l := (screen f univ.toList S).toList
  have ne : l ≠ [] := by
    have m := (screen_ok f univ.toList h).1
    simpa [l] using m.ne_empty
  l.head ne

theorem lex_in (f : A → I → β) (h : S.Nonempty) :
    lex f h ∈ screen f univ.toList S := by
  rw [← mem_toList]
  exact List.head_mem _

theorem lex_mem (f : A → I → β) (h : S.Nonempty) : lex f h ∈ S :=
  (screen_ok f _ h).2.1 (lex_in f h)

theorem lex_unique {f : A → I → β} (inj : Function.Injective f) (h : S.Nonempty) :
    screen f univ.toList S = {lex f h} := by
  ext a
  rw [mem_singleton]
  exact ⟨fun m => inj (funext fun i => (screen_ok f _ h).2.2 _ m _ (lex_in f h) i (by simp)),
    fun e => e.symm ▸ lex_in f h⟩

def bits (K : Finset I) (i : I) : ℕ := if i ∈ K then 1 else 0

theorem bits_inj : Function.Injective (bits (I := I)) := by
  intro s t e
  ext i
  have a := congrFun e i
  by_cases k : i ∈ s <;> by_cases m : i ∈ t <;> simp [bits,k,m] at a ⊢

def pickSet {N : Finset (Finset I)} (h : N.Nonempty) := lex bits h
theorem pickSet_mem {N : Finset (Finset I)} (h : N.Nonempty) : pickSet h ∈ N :=
  lex_mem _ _

def label {S : Finset I} (h : S.Nonempty) : I :=
  let p := Fintype.equivFin I
  p.symm ((S.image p).min' (h.image p))

theorem label_mem {S : Finset I} (h : S.Nonempty) : label h ∈ S := by
  let p := Fintype.equivFin I
  obtain ⟨a,m,e⟩ := mem_image.mp (min'_mem (S.image p) (h.image p))
  unfold label
  dsimp only
  rw [← e,p.symm_apply_apply];exact m

def best {S : Finset I} (h : S.Nonempty) (f : I → β) := label (minima_ne h f)
theorem best_spec {S : Finset I} (h : S.Nonempty) (f : I → β) :
    best h f ∈ S ∧ ∀ b ∈ S, f (best h f) ≤ f b := minima_ok (label_mem (minima_ne h f))

def bestSet {N : Finset (Finset I)} (h : N.Nonempty) (f : Finset I → β) :=
  pickSet (minima_ne h f)
theorem bestSet_spec {N : Finset (Finset I)} (h : N.Nonempty) (f : Finset I → β) :
    bestSet h f ∈ N ∧ ∀ b ∈ N, f (bestSet h f) ≤ f b := minima_ok (pickSet_mem (minima_ne h f))

end PathTSP.Scan
