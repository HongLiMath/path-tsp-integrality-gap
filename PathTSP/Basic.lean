import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

/-! A loopless graph with individually labelled, undirected edges.
The order of the two fields of an edge is only an encoding. -/
open Finset
open scoped Classical
noncomputable section
namespace PathTSP

structure Graph (V E : Type) where
  src : E → V
  dst : E → V
  ne : ∀ e, src e ≠ dst e

variable {V E : Type} [Fintype V] [Fintype E]

def crosses (g : Graph V E) (S : Finset V) (e : E) : Prop :=
  ¬ (g.src e ∈ S ↔ g.dst e ∈ S)

def cut (g : Graph V E) (S : Finset V) : Finset E :=
  univ.filter (crosses g S)

def inside (g : Graph V E) (S : Finset V) : Finset E :=
  univ.filter fun e => g.src e ∈ S ∧ g.dst e ∈ S

def proper (S : Finset V) : Prop := S.Nonempty ∧ S ≠ univ

def separates (s t : V) (S : Finset V) : Prop := ¬ (s ∈ S ↔ t ∈ S)

def mass {α : Type} (w : α → ℝ) (S : Finset α) : ℝ := ∑ e ∈ S, w e

def wt {α : Type} (w : α → ℝ) (S : Finset α) (e : α) : ℝ :=
  if e ∈ S then w e else 0

def cost (c x : E → ℝ) : ℝ := ∑ e, c e * x e

def cap (g : Graph V E) (x : E → ℝ) (S : Finset V) : ℝ := mass x (cut g S)

structure HK (g : Graph V E) (s t : V) (x : E → ℝ) : Prop where
  distinct : s ≠ t
  nn : ∀ e, 0 ≤ x e
  deg : ∀ v, cap g x {v} = if v = s ∨ v = t then 1 else 2
  cuts : ∀ S, proper S → (if separates s t S then 1 else 2 : ℝ) ≤ cap g x S

def Narrow (g : Graph V E) (s t : V) (x : E → ℝ) (S : Finset V) : Prop :=
  s ∈ S ∧ t ∉ S ∧ cap g x S < 2

omit [Fintype V] in
@[simp] theorem mem_cut {g : Graph V E} {S : Finset V} {e : E} :
    e ∈ cut g S ↔ ¬ (g.src e ∈ S ↔ g.dst e ∈ S) := by
  simp [cut, crosses]

omit [Fintype V] in
@[simp] theorem mem_inside {g : Graph V E} {S : Finset V} {e : E} :
    e ∈ inside g S ↔ g.src e ∈ S ∧ g.dst e ∈ S := by
  simp [inside]

theorem proper_of_in_out {S : Finset V} {a b : V} (ha : a ∈ S) (hb : b ∉ S) :
    proper S := ⟨⟨a, ha⟩, fun h => hb (h.symm ▸ mem_univ b)⟩

theorem mass_univ {α : Type} [Fintype α] (w : α → ℝ) (S : Finset α) :
    mass w S = ∑ e, wt w S e := by
  simp [wt, mass, ← sum_filter]

theorem mass_add {α : Type} (x y : α → ℝ) (S : Finset α) :
    mass (x + y) S = mass x S + mass y S := by
  simp [mass, sum_add_distrib]

theorem mass_nonneg {α : Type} {x : α → ℝ} (hx : ∀ i, 0 ≤ x i) (S : Finset α) :
    0 ≤ mass x S := sum_nonneg fun i _ => hx i

theorem cut_complement (g : Graph V E) (S : Finset V) :
    cut g (univ \ S) = cut g S := by
  ext e
  simp only [mem_cut, mem_sdiff, mem_univ, true_and]
  tauto

theorem cap_diff (g : Graph V E) {x : E → ℝ} (hn : ∀ e, 0 ≤ x e)
    (A B : Finset V) :
    cap g x (A \ B) + cap g x (B \ A) ≤ cap g x A + cap g x B := by
  simp only [cap, mass_univ, ← sum_add_distrib]
  apply sum_le_sum
  intro e _
  simp only [wt, mem_cut, mem_sdiff]
  by_cases h₁ : g.src e ∈ A <;> by_cases h₂ : g.dst e ∈ A <;>
    by_cases h₃ : g.src e ∈ B <;> by_cases h₄ : g.dst e ∈ B <;>
      simp [h₁, h₂, h₃, h₄, hn e, add_nonneg (hn e) (hn e)]

theorem cap_inter (g : Graph V E) {x : E → ℝ} (hn : ∀ e, 0 ≤ x e)
    (A B : Finset V) :
    cap g x (A ∩ B) + cap g x (A ∪ B) ≤ cap g x A + cap g x B := by
  simp only [cap, mass_univ, ← sum_add_distrib]
  apply sum_le_sum
  intro e _
  simp only [wt, mem_cut, mem_inter, mem_union]
  by_cases h₁ : g.src e ∈ A <;> by_cases h₂ : g.dst e ∈ A <;>
    by_cases h₃ : g.src e ∈ B <;> by_cases h₄ : g.dst e ∈ B <;>
      simp [h₁, h₂, h₃, h₄, hn e, add_nonneg (hn e) (hn e)]

theorem HK.narrow_chain {g : Graph V E} {s t : V} {x : E → ℝ} (h : HK g s t x)
    {A B : Finset V} (a : Narrow g s t x A) (b : Narrow g s t x B) :
    A ⊆ B ∨ B ⊆ A := by
  by_contra! hc
  have aux : ∀ U W, Narrow g s t x U → Narrow g s t x W → ¬ U ⊆ W →
      2 ≤ cap g x (U \ W) := by
    intro U W hu hw hn
    obtain ⟨v,hv,hnv⟩ := not_subset.mp hn
    have hs : s ∉ U \ W := fun he => (mem_sdiff.mp he).2 hw.1
    have ht : t ∉ U \ W := fun he => hu.2.1 (mem_sdiff.mp he).1
    have bound := h.cuts _ (proper_of_in_out (mem_sdiff.mpr ⟨hv,hnv⟩) hs)
    simpa [separates,hs,ht] using bound
  linarith [aux A B a b hc.1, aux B A b a hc.2, a.2.2, b.2.2, cap_diff g h.nn A B]

end PathTSP
