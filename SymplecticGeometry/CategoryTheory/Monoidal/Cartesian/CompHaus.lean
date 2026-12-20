/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Category.CompHaus.Basic
public import Mathlib.Topology.Category.CompHausLike.Cartesian

/-!
# The cartesian monoidal structure on `CompHaus`

Compact Hausdorff spaces form a cartesian monoidal category, with the product of spaces as tensor
product and the one-point space as unit: this is `CompHausLike.cartesianMonoidalCategory`, made
an instance for `CompHaus` as Mathlib does for `LightProfinite`; and two facts on precomposing
with `eqToHom`, which does not change closed embeddings or ranges.
-/

public section

universe u

open CategoryTheory Topology

namespace CompHaus

noncomputable instance instCartesianMonoidalCategory : CartesianMonoidalCategory CompHaus.{u} :=
  CompHausLike.cartesianMonoidalCategory

/-- Precomposing a closed embedding with `eqToHom` gives a closed embedding. -/
lemma isClosedEmbedding_eqToHom_comp {A B C : CompHaus.{u}} (e : A = B) {g : B ⟶ C}
    (hg : IsClosedEmbedding g) : IsClosedEmbedding (eqToHom e ≫ g) := by
  subst e
  simpa using hg

/-- Precomposing with `eqToHom` does not change the range. -/
lemma range_eqToHom_comp {A B C : CompHaus.{u}} (e : A = B) (g : B ⟶ C) :
    Set.range (eqToHom e ≫ g) = Set.range g := by
  subst e
  simp

end CompHaus

end
