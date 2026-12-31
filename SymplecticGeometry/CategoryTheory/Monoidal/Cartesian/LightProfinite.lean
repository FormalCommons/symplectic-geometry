/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.CategoryTheory.Monoidal.Cartesian.CompHausLike
public import TauCeti.Topology.Category.LightProfinite.Cartesian

/-!
# Points of products of light profinite sets

Tau Ceti's `LightProfinite.prodMk`, in `TauCeti/Topology/Category/LightProfinite/Cartesian.lean`,
builds a point of a product `X ⊗ Y` of light profinite sets from its coordinates, and
`CompHausLike.prodMk` does the same for every `CompHausLike P`. The two agree
(`LightProfinite.prodMk_eq_compHausLike_prodMk`), and `simp` rewrites the first to the second, so
that a file that imports both lemma sets has one normal form for such points: that of
`SymplecticGeometry/CategoryTheory/Monoidal/Cartesian/CompHausLike.lean`, whose lemmas then
compute the structure morphisms of light profinite sets on points.
-/

public section

universe u

namespace LightProfinite

variable {X Y : LightProfinite.{u}}

@[simp]
theorem prodMk_eq_compHausLike_prodMk (x : X) (y : Y) : prodMk x y = CompHausLike.prodMk x y :=
  rfl

end LightProfinite

end
