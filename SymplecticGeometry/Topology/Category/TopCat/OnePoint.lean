/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Category.TopCat.Basic
public import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# The inclusion of a space in its one-point compactification in `TopCat`

The coercion `X → OnePoint X` of a topological space into its one-point compactification, as a
morphism `OnePoint.coeHom X : TopCat.of X ⟶ TopCat.of (OnePoint X)` of `TopCat`, whose underlying
function is that coercion (`OnePoint.coe_coeHom`). It is an open embedding
(`OnePoint.isOpenEmbedding_coeHom`), so it is injective (`OnePoint.coeHom_injective`). These are
Mathlib's `OnePoint.continuous_coe`, `OnePoint.isOpenEmbedding_coe` and `OnePoint.coe_injective`,
read in `TopCat`.
-/

public section

open CategoryTheory Topology

universe u

namespace OnePoint

variable (X : Type u) [TopologicalSpace X]

/-- The inclusion `x ↦ (x : OnePoint X)` of a topological space `X` in its one-point
compactification, as a morphism of `TopCat`. -/
def coeHom : TopCat.of X ⟶ TopCat.of (OnePoint X) :=
  TopCat.ofHom ⟨((↑) : X → OnePoint X), continuous_coe⟩

lemma coeHom_def : coeHom X = TopCat.ofHom ⟨((↑) : X → OnePoint X), continuous_coe⟩ :=
  (rfl)

/-- The continuous map underlying `OnePoint.coeHom X` is the coercion `X → OnePoint X`. -/
@[simp]
lemma hom_coeHom : (coeHom X).hom = ⟨((↑) : X → OnePoint X), continuous_coe⟩ :=
  (rfl)

variable {X}

lemma coeHom_apply (x : X) : coeHom X x = (x : OnePoint X) := by
  simp

/-- As a function, the inclusion of `X` in `OnePoint X` is the coercion `X → OnePoint X`. -/
lemma coe_coeHom : ⇑(coeHom X) = ((↑) : X → OnePoint X) :=
  funext coeHom_apply

/-- The inclusion of `X` in `OnePoint X` is an open embedding. -/
lemma isOpenEmbedding_coeHom : IsOpenEmbedding (coeHom X) :=
  coe_coeHom (X := X) ▸ isOpenEmbedding_coe

/-- The inclusion of `X` in `OnePoint X` is injective. -/
lemma coeHom_injective : Function.Injective (coeHom X) :=
  isOpenEmbedding_coeHom.injective

end OnePoint

end
