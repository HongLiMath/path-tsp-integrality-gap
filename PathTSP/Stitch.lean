import PathTSP.Side
open Finset
open scoped Classical
noncomputable section
namespace PathTSP.Net

variable {V E : Type} [Fintype V] [Fintype E]
    {G : Net V E} {a b : V} {w : E → ℝ} {r D : ℝ} {p q : Law (Finset E)}
    {A B S : Finset V} {K L J C : Finset E} {f : E}

def splice (G : Net V E) (A : Finset V) (i : Finset E × Finset E) :=
  univ.filter fun e => if G.src e ∈ A then e ∈ i.1 else e ∈ i.2

theorem splice_agree (h : K ∩ G.δ A = L ∩ G.δ A) :
    (∀ S ⊆ A, G.splice A (K,L) ∩ G.δ S = K ∩ G.δ S) ∧
    (∀ S ⊆ univ \ A, G.splice A (K,L) ∩ G.δ S = L ∩ G.δ S) := by
  have eq (e : E) (he : e ∈ G.δ A) : e ∈ K ↔ e ∈ L := by
    have k : e ∈ K ∩ G.δ A ↔ e ∈ L ∩ G.δ A := by rw [h]
    simpa only [mem_inter,he,and_true] using k
  constructor
  · intro S sub
    ext e
    simp only [splice,mem_inter,mem_filter,mem_univ,true_and]
    by_cases i : G.src e ∈ A
    · simp [i]
    rw [if_neg i]
    by_cases sep : e ∈ G.δ S
    · have ne : G.src e ∉ S := fun k => i (sub k)
      have yes : G.dst e ∈ S := of_not_not (fun z => G.mem_δ.mp sep (iff_of_false ne z))
      rw [eq e (G.mem_δ.mpr (fun m => i (m.mpr (sub yes))))]
    · simp [sep]
  · intro S sub
    ext e
    simp only [splice,mem_inter,mem_filter,mem_univ,true_and]
    by_cases i : G.src e ∈ A
    · rw [if_pos i]
      by_cases sep : e ∈ G.δ S
      · have ne : G.src e ∉ S := fun k => (mem_sdiff.mp (sub k)).2 i
        have yes : G.dst e ∈ S := of_not_not (fun z => G.mem_δ.mp sep (iff_of_false ne z))
        rw [eq e (G.mem_δ.mpr (fun m => (mem_sdiff.mp (sub yes)).2 (m.mp i)))]
      · simp [sep]
    · simp [i]

theorem splice_events {u : Law (Finset E × Finset E)}
    (H : ∀ i, 0 < u.w i → 0 < p.w i.1 ∧ 0 < q.w i.2 ∧ i.1 ∩ G.δ A = i.2 ∩ G.δ A)
    (h₁ : ∀ P : Finset E → Prop, u.pr (fun i => P i.1) = p.pr P)
    (h₂ : ∀ P : Finset E → Prop, u.pr (fun i => P i.2) = q.pr P)
    (he : ∀ e, p.pr (fun L => e ∈ L) = q.pr (fun L => e ∈ L)) :
    let m := u.push (G.splice A)
    (∀ e, m.pr (fun L => e ∈ L) = p.pr (fun L => e ∈ L)) ∧
    (∀ S ⊆ A, m.pr (fun L => Meets L (G.δ S)) = p.pr (fun L => Meets L (G.δ S))) ∧
    (∀ S ⊆ univ \ A, m.pr (fun L => Meets L (G.δ S)) = q.pr (fun L => Meets L (G.δ S))) := by
  dsimp only
  have eq (K L C : Finset E) (h : K ∩ C = L ∩ C) : Meets K C ↔ Meets L C := by
    have aux (T : Finset E) : Meets T C ↔ (T ∩ C).Nonempty := by
      simp [Meets,Finset.Nonempty]
    rw [aux,aux,h]
  refine ⟨fun e => ?_,fun S hs => ?_,fun S hs => ?_⟩
  · rw [Law.push_pr]
    by_cases a : G.src e ∈ A
    · rw [← h₁]
      exact u.pr_eq fun i _ => by simp [splice,a]
    · rw [he,← h₂]
      exact u.pr_eq fun i _ => by simp [splice,a]
  · rw [Law.push_pr,← h₁]
    exact u.pr_eq fun i hi => eq _ _ _ ((splice_agree (H i hi).2.2).1 S hs)
  · rw [Law.push_pr,← h₂]
    exact u.pr_eq fun i hi => eq _ _ _ ((splice_agree (H i hi).2.2).2 S hs)

theorem parity_cut_split (G : Net V E) (A S : Finset V) (J : Finset E) :
    (J ∩ G.δ S).card % 2 =
    ((J ∩ G.δ (S ∩ A)).card + (J ∩ G.δ (S \ A)).card) % 2 := by
  have eq : G.δ S = flip (G.δ (S ∩ A)) (G.δ (S \ A)) := by
    ext e
    simp only [flip,mem_δ,mem_union,mem_sdiff,mem_inter]
    tauto
  have h := flip_count (G.δ (S ∩ A)) (G.δ (S \ A)) J
  rw [eq,inter_comm J,inter_comm J,inter_comm J]
  omega

theorem splice_even {u : Law (Finset E × Finset E)}
    (H : ∀ i, 0 < u.w i → 0 < p.w i.1 ∧ 0 < q.w i.2 ∧ i.1 ∩ G.δ A = i.2 ∩ G.δ A)
    (hp : G.Side A a b w r D p) (hq : G.Side (univ \ A) a b w r D q)
    (pos : 0 < (u.push (G.splice A)).w J) : G.Eul J := by
  obtain ⟨i,hi,rfl⟩ := u.push_pos _ pos
  obtain ⟨hl,hr,h⟩ := H i hi
  obtain ⟨hl',hr'⟩ := splice_agree h
  intro S
  have l : S ∩ A ⊆ A := inter_subset_right
  have k : S \ A ⊆ univ \ A := fun j hj => mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hj).2⟩
  rw [parity_cut_split G A,hl' _ l,hr' _ k,Nat.add_mod,hp.par hl l,hq.par hr k]

end PathTSP.Net
