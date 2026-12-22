/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Preserves.Limits

/-!
# The comparison isomorphisms of a composite functor

For functors `G : C ⥤ D` and `G' : D ⥤ E` and a diagram `F : J ⥤ C`, Mathlib's comparison
isomorphism `CategoryTheory.preservesColimitIso (G ⋙ G') F : G'(G(colim F)) ≅ colim (F ⋙ G ⋙ G')`
is `G'` applied to `preservesColimitIso G F`, followed by `preservesColimitIso G' (F ⋙ G)`. The
diagrams `F ⋙ G ⋙ G'` and `(F ⋙ G) ⋙ G'` agree by definition (`CategoryTheory.Functor.assoc`
is `Iso.refl`), so the statement needs no transport. The same holds for limits and
`CategoryTheory.preservesLimitIso`.

## Main results

* `CategoryTheory.preservesColimitIso_comp`: `preservesColimitIso` for a composite functor.
* `CategoryTheory.preservesLimitIso_comp`: `preservesLimitIso` for a composite functor.
-/

public section

universe w' w v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory

open Limits

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {E : Type u₃} [Category.{v₃} E] (G : C ⥤ D) (G' : D ⥤ E)
  {J : Type w} [Category.{w'} J] (F : J ⥤ C)

/-- For functors `G` and `G'` that preserve the colimit of `F` and of `F ⋙ G`, the comparison
isomorphism `preservesColimitIso` of the composite `G ⋙ G'` is `G'` applied to that of `G`,
followed by that of `G'` for the diagram `F ⋙ G`. -/
theorem preservesColimitIso_comp [HasColimit F] [PreservesColimit F G]
    [PreservesColimit (F ⋙ G) G'] :
    preservesColimitIso (G ⋙ G') F =
      G'.mapIso (preservesColimitIso G F) ≪≫ preservesColimitIso G' (F ⋙ G) := by
  refine Iso.ext <| (Iso.inv_eq_inv _ _).1 (colimit.hom_ext (F := F ⋙ G ⋙ G') fun j ↦ ?_)
  rw [ι_preservesColimitIso_inv, Iso.trans_inv, Functor.mapIso_inv, Functor.comp_map,
    ← ι_preservesColimitIso_inv G F, G'.map_comp]
  -- `F ⋙ G ⋙ G'` and `(F ⋙ G) ⋙ G'` are the same functor by definition, so Mathlib's lemma for
  -- `G'` and the diagram `F ⋙ G` applies to the colimit of the former
  exact (ι_preservesColimitIso_inv_assoc G' (F ⋙ G) j _).symm

/-- For functors `G` and `G'` that preserve the limit of `F` and of `F ⋙ G`, the comparison
isomorphism `preservesLimitIso` of the composite `G ⋙ G'` is `G'` applied to that of `G`,
followed by that of `G'` for the diagram `F ⋙ G`. -/
theorem preservesLimitIso_comp [HasLimit F] [PreservesLimit F G] [PreservesLimit (F ⋙ G) G'] :
    preservesLimitIso (G ⋙ G') F =
      G'.mapIso (preservesLimitIso G F) ≪≫ preservesLimitIso G' (F ⋙ G) := by
  refine Iso.ext (limit.hom_ext fun j ↦ ?_)
  rw [preservesLimitIso_hom_π, Iso.trans_hom, Functor.mapIso_hom, Functor.comp_map,
    ← preservesLimitIso_hom_π G F, G'.map_comp, Category.assoc]
  -- `F ⋙ G ⋙ G'` and `(F ⋙ G) ⋙ G'` are the same functor by definition, so Mathlib's lemma for
  -- `G'` and the diagram `F ⋙ G` applies to the limit of the former
  exact congrArg (G'.map _ ≫ ·) (preservesLimitIso_hom_π G' (F ⋙ G) j).symm

end CategoryTheory

end
