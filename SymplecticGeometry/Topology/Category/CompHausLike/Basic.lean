/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Category.CompHausLike.Basic

/-!
# Homeomorphisms from isomorphisms of compact Hausdorff spaces

The homeomorphism `CompHausLike.homeoOfIso f` of an isomorphism `f` is `f.hom` on points, and its
inverse is `f.inv` (`CompHausLike.coe_homeoOfIso`, `CompHausLike.coe_homeoOfIso_symm`). The
lemmas that `@[simps!]` generates in Mathlib state this through the underlying morphisms of
topological spaces instead. These are the analogues of `AlgebraicGeometry.Scheme.coe_homeoOfIso`
and `AlgebraicGeometry.Scheme.coe_homeoOfIso_symm`.
-/

public section

universe u

open CategoryTheory

namespace CompHausLike

variable {P : TopCat.{u} → Prop} {X Y : CompHausLike.{u} P}

@[simp]
lemma coe_homeoOfIso (f : X ≅ Y) : ⇑(homeoOfIso f) = f.hom :=
  rfl

@[simp]
lemma coe_homeoOfIso_symm (f : X ≅ Y) : ⇑(homeoOfIso f).symm = f.inv :=
  rfl

end CompHausLike

end
