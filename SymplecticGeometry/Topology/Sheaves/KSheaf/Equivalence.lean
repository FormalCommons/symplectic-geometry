/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Topology.Sheaves.KSheaf.Equivalence

/-!
# The values of the sheaf of a K-sheaf

On a locally compact Hausdorff space `X`, Tau Ceti's `TopCat.sheafEquivKSheaf` sends a K-sheaf `F`
back to a sheaf whose underlying presheaf is `F.obj.toPresheaf`
(`TopCat.sheafEquivKSheaf_inverse_obj_obj`). This file states the same on the value at a single
open set `U`: the sections of that sheaf over `U` are `F.obj.toPresheafObj U`
(`TopCat.sheafEquivKSheaf_inverse_obj_obj_obj`).

The equation holds by definition, but not at instance transparency. A section of the sheaf of `F`
over `U` that is followed by `TopCat.KPresheaf.kRestrict`, whose source is `F.obj.toPresheafObj U`,
gives a composite that `rw` can reassociate only once the `eqToHom` of this equation is put
between the two factors.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Lemma A.1.8 (sheaves and K-sheaves).
-/

public section

open CategoryTheory Opposite TopologicalSpace

universe u v w

namespace TopCat

variable {C : Type u} [Category.{v} C] {X : TopCat.{w}} [Limits.HasLimitsOfSize.{w, w} C]
  [Limits.HasColimitsOfSize.{w, w} C] [T2Space X] [LocallyCompactSpace X]
  {FC : C → C → Type*} {CC : C → Type w} [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)]
  [ConcreteCategory C FC] [(forget C).ReflectsIsomorphisms]
  [Limits.PreservesLimitsOfSize.{w, w} (forget C)]
  [Limits.PreservesFilteredColimitsOfSize.{w, w} (forget C)]

variable (C X) in
/-- The sections over an open set `U` of the sheaf `(TopCat.sheafEquivKSheaf C X).inverse.obj F`
attached to a K-sheaf `F` are `F.obj.toPresheafObj U`, the source of the components
`F.obj.kRestrict U K h` on compact sets `K ⊆ U`. -/
theorem sheafEquivKSheaf_inverse_obj_obj_obj (F : KSheaf C X) (U : Opens X) :
    ((sheafEquivKSheaf C X).inverse.obj F).obj.obj (op U) = F.obj.toPresheafObj U :=
  (rfl)

end TopCat
