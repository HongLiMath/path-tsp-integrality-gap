import PathTSP.RingCuts
open Finset
open scoped Classical
noncomputable section
namespace PathTSP.RingMetric
variable {n : ℕ}


theorem end_mark (n : ℕ) (v : Sites n) :
    (true,Fin.last (n+1)) ∈ code n v ↔ v = finish n := by
  rcases v with i|⟨k,j⟩
  · cases i <;> simp [code,finish]
  · simp [code,finish]

theorem code_inj (n : ℕ) : Function.Injective (code n) := by
  intro a b h
  have last : a = finish n ↔ b = finish n := by rw [← end_mark,← end_mark,h]
  rcases a with k|⟨i,p⟩ <;> rcases b with m|⟨j,q⟩
  · cases k <;> cases m <;> simp [finish] at last ⊢
  · have key : (j,q.castSucc) ∈ code n (.inr (j,q)) := by simp [code]
    rw [← h] at key
    cases k <;> simp [finish,code] at last key
  · have key : (i,p.castSucc) ∈ code n (.inr (i,p)) := by simp [code]
    rw [h] at key
    cases m <;> simp [finish,code] at last key
  · have a₁ : (i,p.castSucc) ∈ code n (.inr (i,p)) := by simp [code]
    have a₂ : (j,q.castSucc) ∈ code n (.inr (j,q)) := by simp [code]
    rw [h] at a₁
    rw [← h] at a₂
    simp [code] at a₁ a₂
    exact congrArg Sum.inr (Prod.ext a₁.1 (Fin.ext (le_antisymm a₁.2 a₂.2)))

theorem off_mark (n : ℕ) (v : Sites n) :
    (false,Fin.last (n+1)) ∉ code n v := by
  rcases v with i|⟨k,j⟩
  · cases i <;> simp [code]
  · simp [code]

theorem nonempty_segment {E : Type} [Fintype E] {A B S : Finset E}
    (s : Segment A B S) (n : (flip A B).Nonempty) {i : E} (a : i ∉ A) (b : i ∉ B) :
    S.Nonempty := by
  rcases s with rfl|rfl
  · exact n
  · exact ⟨i,mem_sdiff.mpr ⟨mem_univ _,by simp [flip,a,b]⟩⟩

theorem strict (n : ℕ) (a b : Sites n) (ne : a ≠ b) : 0 < dist (code n) a b := by
  have nonzero : (flip (code n a) (code n b)).Nonempty := by
    by_contra no
    apply ne
    apply code_inj
    ext i
    have x : i ∉ flip (code n a) (code n b) := fun k => no ⟨i,k⟩
    simp only [flip,mem_union,mem_sdiff] at x;tauto
  let i : Marks n := (false,Fin.last (n+1))
  obtain ⟨S,seg,eq⟩ := realize (code n) a b
  have hn := nonempty_segment seg nonzero (off_mark n a) (off_mark n b)
  rw [eq]
  exact_mod_cast card_pos.mpr hn
end PathTSP.RingMetric
