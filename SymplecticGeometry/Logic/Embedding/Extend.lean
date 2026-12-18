/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Logic.Embedding.Basic
public import Mathlib.Basic.Finite.Defs
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.Fintype.EquivFin

/-!
# Extending an embedding into an infinite type

An embedding `f : α ↪ β` into an infinite type extends along any embedding `e : α ↪ γ` of `α`
into a finite type: there is `g : γ ↪ β` with `e.trans g = f`. The points of `γ` outside the
range of `e` are sent injectively into the complement of the range of `f`, which is infinite.

## Main results

* `Function.Embedding.exists_trans_eq_of_infinite`: the extension.
-/

public section

namespace Function.Embedding

/-- An embedding of `α` into an infinite type `β` extends along any embedding `e` of `α` into a
finite type `γ`. -/
theorem exists_trans_eq_of_infinite {α β γ : Type*} [Finite γ] [Infinite β] (e : α ↪ γ)
    (f : α ↪ β) : ∃ g : γ ↪ β, e.trans g = f := by
  classical
  have : Finite α := Finite.of_injective e e.injective
  have : Infinite ((Set.range f)ᶜ : Set β) :=
    Set.infinite_coe_iff.mpr (Set.finite_range f).infinite_compl
  obtain ⟨n, ⟨u⟩⟩ := Finite.exists_equiv_fin ((Set.range e)ᶜ : Set γ)
  let k : ((Set.range e)ᶜ : Set γ) ↪ ((Set.range f)ᶜ : Set β) :=
    u.toEmbedding.trans (Fin.valEmbedding.trans (Infinite.natEmbedding _))
  let g : γ → β := fun c ↦
    if h : c ∈ Set.range e then f h.choose else (k ⟨c, h⟩ : β)
  have hg : ∀ a, g (e a) = f a := fun a ↦ by
    have h : e a ∈ Set.range e := ⟨a, rfl⟩
    simp only [g, dite_eq_left h]
    exact congrArg f (e.injective h.choose_spec)
  refine ⟨⟨g, fun c c' hcc' ↦ ?_⟩, ext hg⟩
  by_cases hc : c ∈ Set.range e <;> by_cases hc' : c' ∈ Set.range e
  · obtain ⟨a, rfl⟩ := hc
    obtain ⟨a', rfl⟩ := hc'
    rw [hg, hg] at hcc'
    rw [f.injective hcc']
  · obtain ⟨a, rfl⟩ := hc
    rw [hg] at hcc'
    exact absurd ⟨a, hcc'.trans (dite_eq_right hc')⟩ (k ⟨c', hc'⟩).property
  · obtain ⟨a', rfl⟩ := hc'
    rw [hg] at hcc'
    exact absurd ⟨a', hcc'.symm.trans (dite_eq_right hc)⟩ (k ⟨c, hc⟩).property
  · simp only [g, dite_eq_right hc, dite_eq_right hc'] at hcc'
    simpa using k.injective (Subtype.ext hcc')

end Function.Embedding

end
