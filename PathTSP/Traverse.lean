import PathTSP.Kruskal
open Finset
open scoped Classical
noncomputable section
namespace PathTSP.Alg
open Opt DP LP

variable {E V : Type} [Fintype V] [Fintype E] {g : Graph V E}
    {s t : V} {x c u : E → ℝ} {Q A S : Finset V} {M : Finset (Finset V)}
    {B H n : ℕ} {K J U F T : Finset E} {p : E → ℕ}


variable {d : V → V → ℝ}

structure Log (V E : Type) where
  rest : Finset E
  walk : List V
  calls : ℕ

def nextEdge (k : Meets F (cut g {s})) :=
  Scan.label (show (F ∩ cut g {s}).Nonempty from
    by obtain ⟨i,a,b⟩ := k;exact ⟨i,mem_inter.mpr ⟨a,b⟩⟩)

theorem nextEdge_mem (k : Meets F (cut g {s})) :
    nextEdge k ∈ F ∧ nextEdge k ∈ cut g {s} := mem_inter.mp (Scan.label_mem _)

def other (g : Graph V E) (s : V) (e : E) := if g.src e = s then g.dst e else g.src e
theorem other_ok {e : E} (k : e ∈ cut g {s}) :
    (g.src e = s ∧ g.dst e = other g s e) ∨ (g.src e = other g s e ∧ g.dst e = s) := by
  rw [mem_cut,mem_singleton,mem_singleton] at k
  by_cases a : g.src e = s
  · exact Or.inl ⟨a,(if_pos a).symm⟩
  exact Or.inr ⟨(if_neg a).symm,of_not_not fun b => k (iff_of_false a b)⟩

def visit (g : Graph V E) : ℕ → Finset E → V → Log V E
  | 0, F, _ => ⟨F,[],1⟩
  | n+1, F, s =>
    if hit : Meets F (cut g {s}) then
      let e := nextEdge hit
      let v := other g s e
      let a := visit g n (F.erase e) v
      let b := visit g n a.rest s
      ⟨b.rest, b.walk ++ s :: v :: a.walk, a.calls+b.calls+1⟩
    else ⟨F,[],1⟩

theorem visit_spec (hd : Distances d) (p : Route g F s t) (fuel : F.card ≤ n) :
    let a := visit g n F s
    Sweep g d F a.rest s t a.walk ∧ a.calls + 2*a.rest.card = 2*F.card+1 ∧
      a.walk.length + 2*a.rest.card = 2*F.card := by
  induction n generalizing F s t with
  | zero =>
    have out : ¬Meets F (cut g {s}) := fun k =>
      (not_lt_of_ge fuel) (card_pos.mpr ⟨_,(nextEdge_mem k).1⟩)
    exact ⟨p.stuck hd out, Nat.add_comm 1 _, Nat.zero_add _⟩
  | succ n ih =>
    by_cases hit : Meets F (cut g {s})
    · let e := nextEdge hit
      let v := other g s e
      have he : e ∈ F := (nextEdge_mem hit).1
      have hv : (g.src e = s ∧ g.dst e = v) ∨ (g.src e = v ∧ g.dst e = s) :=
        other_ok (nextEdge_mem hit).2
      let a := visit g n (F.erase e) v
      let b := visit g n a.rest s
      have er := card_erase_add_one he
      have k := ih (p.remove he hv) (by omega)
      have sa : Sweep g d (F.erase e) a.rest v t a.walk := k.1
      have ev : Route g a.rest s s := fun A => by simpa [separates] using sa.even A
      have sm := card_le_card sa.sub
      have h := ih ev (by omega)
      rw [visit,dif_pos hit]
      refine ⟨sweep_join hd he hv sa h.1,?_,?_⟩
      · dsimp only
        change a.calls + b.calls + 1 + 2 * b.rest.card = _
        have k1 : a.calls + 2*a.rest.card = _ := k.2.1
        have h1 : b.calls + 2*b.rest.card = _ := h.2.1
        omega
      · dsimp only
        rw [List.length_append,List.length_cons,List.length_cons]
        change b.walk.length + (a.walk.length+1+1) + 2*b.rest.card = _
        have k1 : a.walk.length + 2*a.rest.card = _ := k.2.2
        have h1 : b.walk.length + 2*b.rest.card = _ := h.2.2
        omega
    · rw [visit,dif_neg hit]
      exact ⟨p.stuck hd hit, Nat.add_comm 1 _, Nat.zero_add _⟩

theorem full_visit (hd : Distances d) (p : Route g F s t)
    (conn : ∀ v z, g.Linked F v z) :
    let l := (visit g F.card F s).walk
    (∀ v, OnWalk s t l v) ∧ lengthOf d s t l ≤ mass (priced g d) F := by
  let R := (visit g F.card F s).rest
  let l := (visit g F.card F s).walk
  have k : Sweep g d F R s t l := (visit_spec hd p le_rfl).1
  have nn : 0 ≤ mass (priced g d) R := mass_nonneg (fun _ => hd.nn _ _) _
  refine ⟨?_,by linarith [k.bill]⟩
  let U := univ.filter (OnWalk s t l)
  have eq (v) : v ∈ U ↔ OnWalk s t l v := by simp [U]
  have closed : g.Closed F U := by
    intro e he
    rw [eq,eq]
    by_cases h : e ∈ R
    · exact iff_of_false (k.dry e h).1 (k.dry e h).2
    · exact iff_of_true (k.covered e he h).1 (k.covered e he h).2
  exact fun v => (eq v).mp ((conn s v U closed).mp ((eq s).mpr (Or.inl rfl)))


def unique : List V → (V → Prop) → List V
  | [], _ => []
  | a :: l, P => if P a then a :: unique l (fun v => P v ∧ v ≠ a) else unique l P

theorem unique_spec {d : V → V → ℝ} (h : Distances d) (s t : V) (l : List V)
    (P : V → Prop) :
    let r := unique l P
    r.Nodup ∧ (∀ v, v ∈ r ↔ v ∈ l ∧ P v) ∧
      lengthOf d s t r ≤ lengthOf d s t l := by
  induction l generalizing s P with
  | nil => simp [unique]
  | cons a l ih =>
    by_cases k : P a
    · obtain ⟨n,f,c⟩ := ih a (fun v => P v ∧ v ≠ a)
      rw [unique,if_pos k]
      refine ⟨List.nodup_cons.mpr ⟨by simp [f],n⟩,?_,?_⟩
      · intro v
        by_cases e : v = a <;> simp [e,k,f]
      · exact add_le_add le_rfl c
    · obtain ⟨n,f,c⟩ := ih a P
      rw [unique,if_neg k]
      refine ⟨n,?_,?_⟩
      · intro v
        by_cases e : v = a <;> simp [e,k,f]
      · exact (skipped h s a t (unique l P)).trans (add_le_add le_rfl c)


def finish (g : Graph V E) (s t : V) (F J B : Finset E) : List V :=
  let L := layers F J B
  let a := visit (copies (copies g)) L.card L s
  unique a.walk (fun v => v ≠ s ∧ v ≠ t)

theorem finish_spec {B : Finset E} (hd : Distances d) (ne : s ≠ t)
    (par : Corrects g s t F J) (conn : Connected g F J B) :
    let r := finish g s t F J B
    Hamilton s t r ∧ lengthOf d s t r ≤
      mass (priced g d) F + mass (priced g d) J + 2 * mass (priced g d) B := by
  obtain ⟨cov,cost⟩ := full_visit hd (layers_route (B := B) par) (layers_conn conn)
  obtain ⟨n,f,k⟩ := unique_spec hd s t (fun v => v ≠ s ∧ v ≠ t) (l :=
    (visit (copies (copies g)) (layers F J B).card (layers F J B) s).walk)
  rw [← layers_cost]
  refine ⟨⟨ne,n,fun v => ?_⟩,k.trans cost⟩
  unfold finish
  dsimp only
  rw [f]
  exact and_iff_right_of_imp (fun k => ((cov v).resolve_left k.1).resolve_left k.2)

end PathTSP.Alg
