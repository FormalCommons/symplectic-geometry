/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.CategoryTheory.CatCommSq
public import TauCeti.Topology.Sheaves.KSheaf.Pushforward
import SymplecticGeometry.CategoryTheory.Equivalence

/-!
# Pushforward along a proper map and the sheaf of a K-sheaf

For a proper map `f : X ⟶ Y` of locally compact Hausdorff spaces, Tau Ceti compares pushforward
of sheaves with pushforward of K-sheaves on the side of the functor of the equivalence
`TopCat.sheafEquivKSheaf`: `TopCat.Sheaf.pushforwardSheafEquivKSheafFunctorIso` identifies the
K-sheaf of `f_* P` with `f_*` of the K-sheaf of `P`, for a sheaf `P` on `X`. This file gives the
same comparison on the side of the inverse equivalence, which builds a sheaf from a K-sheaf:
`TopCat.Sheaf.sheafEquivKSheafInversePushforwardIso` identifies `f_*` of the sheaf of a K-sheaf
`F` on `X` with the sheaf of the K-sheaf `f_* F` on `Y`, naturally in `F`.

It is the vertical inverse (Mathlib's `CategoryTheory.CatCommSq.vInv`) of the square of functors
that Tau Ceti's comparison makes commute. Applying the functor of the equivalence on `Y` to its
components gives Tau Ceti's comparison followed by the counits of the two equivalences
(`TopCat.Sheaf.sheafEquivKSheaf_functor_map_sheafEquivKSheafInversePushforwardIso_hom_app`), and
`TopCat.Sheaf.sheafEquivKSheafInversePushforwardIso_hom_app` states this on germs along a compact
set `K ⊆ Y`.

## Main definitions

* `TopCat.Sheaf.sheafEquivKSheafInversePushforwardIso`: pushing forward along a proper map the
  sheaf of a K-sheaf is, naturally, taking the sheaf of its pushforward.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix A.3, Definition A.3.4.
-/

public section

universe w v u

open CategoryTheory Limits Opposite TopologicalSpace

namespace TopCat.Sheaf

variable {C : Type u} [Category.{v} C] [HasLimitsOfSize.{w, w} C] [HasColimitsOfSize.{w, w} C]
  {FC : C → C → Type*} {CC : C → Type w} [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)]
  [ConcreteCategory C FC] [(CategoryTheory.forget C).ReflectsIsomorphisms]
  [PreservesLimitsOfSize.{w, w} (CategoryTheory.forget C)]
  [PreservesFilteredColimitsOfSize.{w, w} (CategoryTheory.forget C)] {X Y : TopCat.{w}}
  [T2Space X] [LocallyCompactSpace X] [T2Space Y] [LocallyCompactSpace Y]
  (f : X ⟶ Y) (hf : IsProperMap f)

/-- **Pushforward commutes with the inverse of the equivalence of sheaves and K-sheaves.** For a
proper map `f : X ⟶ Y` of locally compact Hausdorff spaces, pushing forward along `f` the sheaf
of a K-sheaf `F` on `X` gives, naturally in `F`, the sheaf of the K-sheaf `f_* F` on `Y`. -/
noncomputable def sheafEquivKSheafInversePushforwardIso :
    (sheafEquivKSheaf C X).inverse ⋙ pushforward C f ≅
      KSheaf.pushforward f hf ⋙ (sheafEquivKSheaf C Y).inverse :=
  (CatCommSq.vInv (pushforward C f) (sheafEquivKSheaf C X) (sheafEquivKSheaf C Y)
    (KSheaf.pushforward f hf) ⟨pushforwardSheafEquivKSheafFunctorIso f hf⟩).iso.symm

/-- `sheafEquivKSheafInversePushforwardIso` is the inverse of the vertical inverse of the square
that Tau Ceti's `pushforwardSheafEquivKSheafFunctorIso` makes commute. -/
theorem sheafEquivKSheafInversePushforwardIso_def :
    sheafEquivKSheafInversePushforwardIso (C := C) f hf =
      (CatCommSq.vInv (pushforward C f) (sheafEquivKSheaf C X) (sheafEquivKSheaf C Y)
        (KSheaf.pushforward f hf) ⟨pushforwardSheafEquivKSheafFunctorIso f hf⟩).iso.symm :=
  (rfl)

/-- The K-sheaf map of a component of `sheafEquivKSheafInversePushforwardIso`, at a K-sheaf `F`
on `X`: Tau Ceti's comparison `pushforwardSheafEquivKSheafFunctorIso` at the sheaf of `F`, then
`f_*` of the counit of the equivalence on `X` at `F`, then the inverse of the counit of the
equivalence on `Y` at `f_* F`. -/
theorem sheafEquivKSheaf_functor_map_sheafEquivKSheafInversePushforwardIso_hom_app
    (F : KSheaf C X) :
    (sheafEquivKSheaf C Y).functor.map ((sheafEquivKSheafInversePushforwardIso f hf).hom.app F) =
      (pushforwardSheafEquivKSheafFunctorIso f hf).hom.app ((sheafEquivKSheaf C X).inverse.obj F) ≫
        (KSheaf.pushforward f hf).map ((sheafEquivKSheaf C X).counitIso.hom.app F) ≫
        (sheafEquivKSheaf C Y).counitIso.inv.app ((KSheaf.pushforward f hf).obj F) := by
  rw [sheafEquivKSheafInversePushforwardIso_def, Iso.symm_hom, CatCommSq.vInv_iso_inv_app,
    ← Functor.map_comp, Equivalence.functor_map_unit_app_comp_inverse_map, Category.assoc]
  -- the square's isomorphism is Tau Ceti's comparison, by the anonymous constructor above, and
  -- `counitInv` is `counitIso.inv` by definition
  rfl

/-- At a compact set `K ⊆ Y`, the map of germs along `K` that a component of
`sheafEquivKSheafInversePushforwardIso` induces, at a K-sheaf `F` on `X`: the germs of `f_*` of
the sheaf of `F` along `K` are the germs of the sheaf of `F` along `f⁻¹(K)`
(`TopCat.Presheaf.toKPresheafPushforwardIso`), which the counit on `X` maps to `F(f⁻¹(K))`, and
the inverse of the counit on `Y` maps this to the germs along `K` of the sheaf of `f_* F`. -/
theorem sheafEquivKSheafInversePushforwardIso_hom_app (F : KSheaf C X) (K : Compacts Y) :
    Presheaf.toKPresheafFunctorMapApp ((sheafEquivKSheafInversePushforwardIso f hf).hom.app F).hom
        K =
      (Presheaf.toKPresheafPushforwardIso f hf ((sheafEquivKSheaf C X).inverse.obj F).obj).hom.app
          (op K) ≫
        ((sheafEquivKSheaf C X).counitIso.hom.app F).hom.app
          (op (Compacts.properPreimage hf K)) ≫
        ((sheafEquivKSheaf C Y).counitIso.inv.app ((KSheaf.pushforward f hf).obj F)).hom.app
          (op K) := by
  rw [← Presheaf.toKPresheafFunctorMap_app _ (op K), ← sheafEquivKSheaf_functor_map_hom,
    sheafEquivKSheaf_functor_map_sheafEquivKSheafInversePushforwardIso_hom_app]
  simp only [ObjectProperty.FullSubcategory.comp_hom,
    pushforwardSheafEquivKSheafFunctorIso_hom_app_hom]
  -- `erw`: these compositions are of the natural transformations underlying morphisms of
  -- K-sheaves, which `rw` does not see as compositions in the functor category
  erw [NatTrans.comp_app, NatTrans.comp_app, KSheaf.pushforward_map_hom_app]
  -- the two sides differ only in writing `K` as `unop (op K)`
  rfl

end TopCat.Sheaf

end
