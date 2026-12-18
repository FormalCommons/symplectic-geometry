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
import Mathlib.Logic.Embedding.Set

/-!
# Extending an embedding into an infinite type

An embedding `f : α ↪ β` into an infinite type extends along any embedding `e : α ↪ γ` of `α`
into a finite type: there is `g : γ ↪ β` with `e.trans g = f`. The points of `γ` outside the
range of `e` are sent injectively into the complement of the range of `f`, which is infinite,
and the two embeddings are glued along `Set.range e` and its complement with
`Function.Embedding.sumSet`, as in the proof of `Cardinal.extend_function`.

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
  have : Fintype ((Set.range e)ᶜ : Set γ) := Fintype.ofFinite _
  let k : ((Set.range e)ᶜ : Set γ) ↪ ((Set.range f)ᶜ : Set β) :=
    (Fintype.equivFin _).toEmbedding.trans (Fin.valEmbedding.trans (Infinite.natEmbedding _))
  let r : Set.range e ↪ Set.range f :=
    ((Equiv.ofInjective e e.injective).symm.trans (Equiv.ofInjective f f.injective)).toEmbedding
  refine ⟨(Equiv.Set.sumCompl (Set.range e)).symm.toEmbedding.trans
    ((r.sumMap k).trans (sumSet disjoint_compl_right)), ?_⟩
  ext a
  simp [r, Equiv.Set.sumCompl_symm_apply_of_mem]

end Function.Embedding

end
