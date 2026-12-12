import PathTSP.Witnesses
open Finset
open scoped Classical
noncomputable section
namespace PathTSP.DP
variable {V E : Type} [Fintype V] [Fintype E] {g : Graph V E}
    {s t : V} {x u c : E → ℝ} {F T J : Finset E} {M : Finset (Finset V)}
    {A B L : Finset V}

variable {p : E → ℕ} {v z : V}

variable {R U S : Finset V} {α β γ K W : Finset E} {h : ℝ}


/-- A result has one minimizer in the feasible case and no entries otherwise. -/
structure Best {I : Type} (P : I → Prop) (f : I → ℝ) (S : Finset I) : Prop where
  small : S.card ≤ 1
  sound : ∀ i ∈ S, P i
  covers : ∀ i, P i → ∃ j ∈ S, f j ≤ f i

variable {I : Type} {D : I → Prop} {f : I → ℝ} {N : Finset I}

theorem Best.chosen (k : Best D f N) (h : ∃ i, D i) : ∃ i ∈ N, Minimum D f i := by
  obtain ⟨j,hj⟩ := h
  obtain ⟨i,hi,_⟩ := k.covers j hj
  refine ⟨i,hi,k.sound i hi,fun w hw => ?_⟩
  obtain ⟨v,hv,l⟩ := k.covers w hw
  rw [card_le_one.mp k.small i hi v hv]
  exact l

/-- A minimum scan over the explicitly enumerated set. -/
def scan (N : Finset (Finset E)) (f : Finset E → ℝ) : Finset (Finset E) :=
  if h : N.Nonempty then {Scan.bestSet h f} else ∅

theorem scan_size (N : Finset (Finset E)) (f : Finset E → ℝ) : (scan N f).card ≤ 1 := by
  unfold scan;split <;> simp

theorem scan_best {N : Finset (Finset E)} {f : Finset E → ℝ} {D : Finset E → Prop}
    (sound : ∀ i ∈ N, D i)
    (cover : ∀ i, D i → ∃ j ∈ N, f j ≤ f i) : Best D f (scan N f) := by
  refine ⟨scan_size ..,?_,?_⟩
  · intro i hi
    unfold scan at hi
    split at hi
    · rename_i h
      rw [mem_singleton.mp hi]
      exact sound _ (Scan.bestSet_spec h f).1
    · simp at hi
  · intro i e
    obtain ⟨v,hv,l⟩ := cover i e
    have h : N.Nonempty := ⟨_,hv⟩
    rw [scan,dif_pos h]
    exact ⟨_,mem_singleton_self _,((Scan.bestSet_spec h f).2 v hv).trans l⟩

def Allowed (g : Graph V E) (U : Finset E) (Q : Finset V) (J : Finset E) :=
  J ⊆ U ∧ IsJoin g Q J

structure JoinSolver (g : Graph V E) (c : E → ℝ) where
  solve : Finset E → Finset V → Finset (Finset E)
  best : ∀ U Q, Best (Allowed g U Q) (mass c) (solve U Q)

variable (o : JoinSolver g c) {Q : Finset V} {C H : Finset E}

def trial (A Q : Finset V) (C W : Finset E) (o : JoinSolver g c) :=
  (o.solve (inside g A \ W) (localQ g A Q (C ∪ W))).image (fun K => C ∪ W ∪ K)

theorem trial_size (A Q : Finset V) (C W : Finset E) :
    (trial A Q C W o).card ≤ 1 := card_image_le.trans (o.best ..).small

theorem trial_valid (dis : Disjoint C (inside g A)) (ws : W ⊆ inside g A)
    (m : J ∈ trial A Q C W o) :
    LocalParity g A Q J ∧ ∃ K ⊆ inside g A, J = C ∪ K := by
  obtain ⟨K,h,rfl⟩ := mem_image.mp m
  obtain ⟨ks,j⟩ := (o.best _ _).sound _ h
  have sub := ks.trans sdiff_subset
  have d : Disjoint (C ∪ W) K := by
    rw [disjoint_union_left]
    exact ⟨dis.mono_right sub,disjoint_left.mpr fun _ a b => (mem_sdiff.mp (ks b)).2 a⟩
  exact ⟨(local_iff d sub).mpr j,_,union_subset ws sub,union_assoc ..⟩

theorem trial_cover (dis : Disjoint C (inside g A)) (hs : H ⊆ inside g A)
    (ws : W ⊆ H) (j : LocalParity g A Q (C ∪ H)) :
    ∃ K ⊆ inside g A, W ⊆ K ∧ C ∪ K ∈ trial A Q C W o ∧ mass c K ≤ mass c H := by
  have ds : Disjoint W (H \ W) := disjoint_left.mpr (fun _ a b => (mem_sdiff.mp b).2 a)
  have sub : H \ W ⊆ inside g A := sdiff_subset.trans hs
  have d : Disjoint (C ∪ W) (H \ W) :=
    disjoint_union_left.mpr ⟨dis.mono_right sub,ds⟩
  have orig : W ∪ (H \ W) = H := by rw [union_comm,sdiff_union_of_subset ws]
  have ok : Allowed g (inside g A \ W) (localQ g A Q (C ∪ W)) (H \ W) := by
    refine ⟨sdiff_subset_sdiff hs (Subset.refl _),(local_iff d sub).mp ?_⟩
    rw [union_assoc,orig];exact j
  obtain ⟨K,hk,l⟩ := (o.best ..).covers _ ok
  have ks := ((o.best _ _).sound _ hk).1
  refine ⟨W ∪ K,union_subset (ws.trans hs) (ks.trans sdiff_subset),subset_union_left,
    mem_image.mpr ⟨K,hk,union_assoc ..⟩,?_⟩
  have dd : Disjoint W K := disjoint_left.mpr (fun _ a b => (mem_sdiff.mp (ks b)).2 a)
  calc
    _ ≤ mass c (W ∪ (H \ W)) := by
      rw [mass,mass,sum_union dd,sum_union ds]
      exact add_le_add le_rfl l
    _ = _ := by rw [orig]

end PathTSP.DP
