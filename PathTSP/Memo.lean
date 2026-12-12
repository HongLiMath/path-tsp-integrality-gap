import PathTSP.Layout
open Finset
open scoped Classical
noncomputable section
namespace PathTSP.DP
variable {V E : Type} [Fintype V] [Fintype E] {g : Graph V E}
    {s t : V} {x u c : E → ℝ} {F T J : Finset E} {M : Finset (Finset V)}
    {A B L : Finset V}

variable {p : E → ℕ} {v z : V}

variable {R U S : Finset V} {α β γ K W : Finset E} {h : ℝ}


def keys (E : Type) [Fintype E] := pool E ×ˢ pool E
theorem keys_size (E : Type) [Fintype E] : (keys E).card ≤ (Fintype.card E + 1)^2 := by
  rw [keys,card_product,pow_two]
  exact Nat.mul_le_mul (pool_size E) (pool_size E)

abbrev Cache (E : Type) := Finset ((Finset E × Finset E) × Finset (Finset E))
def save (f : Table E) : Cache E := (keys E).image (fun w => (w,f w.1 w.2))

def lookup (M : Cache E) : Table E :=
  fun α β => M.biUnion (fun z => if z.1 = (α,β) then z.2 else ∅)

theorem cache_size (f : Table E) : (save f).card ≤ (Fintype.card E + 1)^2 :=
  card_image_le.trans (keys_size E)

theorem recall (f : Table E) (a : α ∈ pool E) (b : β ∈ pool E) :
    lookup (save f) α β = f α β := by
  ext J
  constructor
  · intro h
    obtain ⟨z,hz,m⟩ := mem_biUnion.mp h
    obtain ⟨w,_,rfl⟩ := mem_image.mp hz
    split at m
    · rename_i e
      change w = _ at e
      subst w;exact m
    · simp at m
  · intro h
    exact mem_biUnion.mpr ⟨_,mem_image.mpr ⟨(α,β),mem_product.mpr ⟨a,b⟩,rfl⟩,by simpa⟩

theorem keys_congr {l r : Table E} (e : ∀ α ∈ pool E, ∀ β ∈ pool E, l α β = r α β) :
    save l = save r := by
  apply image_congr
  intro w hw
  obtain ⟨a,b⟩ := mem_product.mp hw
  simp only [e _ a _ b]

theorem branches_read (l r : Table E) (a : α ∈ pool E) (b : β ∈ pool E) :
    branches g A (lookup (save l)) (lookup (save r)) α β = branches g A l r α β := by
  apply biUnion_congr rfl
  intro i _
  have k : {i} ∈ pool E := pool_iff.mpr (by simp)
  rw [recall l a k,recall r k b]

variable {P : ∀ h, Anchors g s t x u c h}
    (d : Grid E c) (Y : ∀ h, Directions (P h) F) (o : JoinSolver g c) (Q : Finset V)

def memo : Plan V → Finset V → Finset V → Cache E
  | .leaf, L, R => save (leafTable d Y o Q L R)
  | .node A l r, L, R =>
    let left := memo l L A
    let right := memo r A R
    save (branchTable d Y L A R (lookup left) (lookup right))

theorem memo_eq (a : Plan V) (L R : Finset V) :
    memo d Y o Q a L R = save (run d Y o Q a L R) := by
  induction a generalizing L R with
  | leaf => rfl
  | node A l r il ir =>
    simp only [memo,il,ir,run]
    apply keys_congr
    intro α a β b
    simp only [branchTable,branches_read _ _ a b]

def target (g : Graph V E) (s t : V) (F : Finset E) :=
  flip (odds g F) {s,t}

theorem request (g : Graph V E) (ne : s ≠ t) (F : Finset E) (J : Finset E) :
    Corrects g s t F J ↔ IsJoin g (target g s t F) J := by
  have val (S : Finset V) : (target g s t F ∩ S).card % 2 =
      ((F ∩ cut g S).card + (if separates s t S then 1 else 0)) % 2 := by
    have eq := flip_count (odds g F) {s,t} S
    have par := pair_parity ne S
    have f := join_odds g F S
    unfold target
    omega
  constructor
  · intro k S
    rw [val]
    have h := k S
    omega
  · intro k S
    have h := k S
    rw [val] at h
    split <;> rename_i e <;> simp [e] at h <;> omega

def repair (N : Finset (Finset V)) : Finset (Finset E) :=
  lookup (memo d Y o (target g s t F) (fullPlan N) ∅ univ) ∅ ∅

theorem repair_best (D : Setup g s t x u c p) (hf : ∀ e ∈ F, Internal g s t x u e)
    (small : ∀ A ∈ blocks g s t x u, (g.touches F A).card ≤ 2)
    {N : Finset (Finset V)} (list : ListOf g s t x u N) :
    Best (Admissible g s t x u F) (repairObj d Y) (repair d Y o N) := by
  have e : (∅ : Finset E) ∈ pool E := pool_iff.mpr (by simp)
  rw [repair,memo_eq,recall _ e e]
  have z := run_best d Y o (target g s t F) D hf small (outer ..) list.valid ∅ ∅
  have eq : Cell g s t x u (target g s t F) ∅ univ ∅ ∅ = Admissible g s t x u F := by
    funext J
    exact propext (top_cell (request g D.hk.distinct F))
  rw [eq,sdiff_empty,region_full] at z
  exact z

end PathTSP.DP
