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
an instance for `CompHaus` as Mathlib does for `LightProfinite`.

The lemmas that compute its structure morphisms on points, such as `CompHausLike.tensorHom_apply`,
hold for every `CompHausLike P` and are in
`SymplecticGeometry/CategoryTheory/Monoidal/Cartesian/CompHausLike.lean`.
-/

public section

universe u

open CategoryTheory

namespace CompHaus

noncomputable instance instCartesianMonoidalCategory : CartesianMonoidalCategory CompHaus.{u} :=
  CompHausLike.cartesianMonoidalCategory

end CompHaus

end
