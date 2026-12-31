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
and `AlgebraicGeometry.Scheme.coe_homeoOfIso_symm`. The lemma `CompHausLike.hom_hom_apply` reads
the underlying morphism of topological spaces of a morphism on points, so that `simp` also
reaches `f.hom x` from Mathlib's lemmas.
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

/-- The underlying morphism of topological spaces of a morphism `f` of `CompHausLike P` is `f` on
points. With it, `simp` brings the lemmas that `@[simps!]` generates for `homeoOfIso` back to
the morphisms of `CompHausLike P`. -/
@[simp]
lemma hom_hom_apply (f : X ⟶ Y) (x : X) : f.hom x = f x :=
  rfl

end CompHausLike

end
