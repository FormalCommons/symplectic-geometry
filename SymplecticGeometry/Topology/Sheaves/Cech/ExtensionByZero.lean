/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.Sheaves.ExtensionByZero
public import TauCeti.Topology.Sheaves.Cech.ExtensionByZero
public import TauCeti.Topology.Sheaves.Cech.Supports.Pullback

/-!
# Čech cohomology with compact supports of an extension by zero

For an open embedding `f : X ⟶ Y` of Hausdorff spaces, with `Y` locally compact, and a sheaf of
modules `G` on `X`, the Čech cohomology with compact supports of the extension by zero `f_! G`
(`Topology.IsOpenEmbedding.extendByZero`) on `Y` is that of `G` on `X`
(`Topology.IsOpenEmbedding.compactSupportCechCohomologyExtendByZeroIso`). The extension by zero
along `f` is the pushforward `e_* G` along the homeomorphism `e : X ≅ f(X)` onto the range,
extended by zero from the open set `f(X)`. So the isomorphism is Tau Ceti's
`TopologicalSpace.Opens.compactSupportCechCohomologyExtendByZero`, invertible by Pardon's
Lemma A.4.7 (`TopologicalSpace.Opens.isIso_compactSupportCechCohomologyExtendByZero`), followed
by the inverse of Pardon's Lemma A.4.8 for the proper, injective map `e`
(`TauCeti.Topology.compactSupportCechCohomologyPushforwardIsoOfIsProperMapOfFiniteFibers`).

When `Y` is moreover compact, such as the one-point compactification of `X`, Čech cohomology
with compact supports on `Y` is Čech cohomology (Tau Ceti's
`TauCeti.Topology.isIso_compactSupportCechCohomologyToCech_app_sheaf`), so the Čech cohomology of
`f_! G` on `Y` is the Čech cohomology with compact supports of `G` on `X`
(`Topology.IsOpenEmbedding.cechCohomologyExtendByZeroIso`). For a locally compact Hausdorff
subset `X` of a space `M` and a sheaf `F` on `M`, this identifies the Čech cohomology of
`f_! i^* F` on `OnePoint X` (`OnePoint.extendByZeroPullbackSubtype`) with the Čech cohomology with
compact supports of `i^* F` on `X` (`OnePoint.cechCohomologyExtendByZeroPullbackSubtypeIso`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Lemmas A.4.7 and A.4.8.
-/

public section

noncomputable section

open CategoryTheory Limits TopologicalSpace TauCeti.Topology

universe u

namespace Topology.IsOpenEmbedding

variable {X Y : TopCat.{u}} [T2Space X] [T2Space Y] [LocallyCompactSpace Y] {f : X ⟶ Y}
  (hf : IsOpenEmbedding f) {R : Type u} [Ring R] (n : ℕ)
  (G : TopCat.Sheaf (ModuleCat.{u} R) X)

/-- **Čech cohomology with compact supports of an extension by zero.** For an open embedding
`f : X ⟶ Y` of Hausdorff spaces with `Y` locally compact, and a sheaf of modules `G` on `X`, the
Čech cohomology with compact supports in degree `n` of the extension by zero `f_! G` on `Y` is
that of `G` on `X`. -/
def compactSupportCechCohomologyExtendByZeroIso :
    (compactSupportCechCohomology Y (ModuleCat.{u} R) n).obj
        ((hf.extendByZero (ModuleCat.{u} R)).obj G).obj ≅
      (compactSupportCechCohomology X (ModuleCat.{u} R) n).obj G.obj :=
  have := (hf.isOpenMap.functor.obj ⊤).isIso_compactSupportCechCohomologyExtendByZero n
    ((TopCat.Sheaf.pushforward _ hf.isoFunctorObjTop.hom).obj G)
  (compactSupportCechCohomology Y (ModuleCat.{u} R) n).mapIso ((sheafToPresheaf _ _).mapIso
      ((hf.extendByZeroIsoPushforwardCompExtendByZero (ModuleCat.{u} R)).app G)) ≪≫
    (asIso ((hf.isOpenMap.functor.obj ⊤).compactSupportCechCohomologyExtendByZero n
      ((TopCat.Sheaf.pushforward _ hf.isoFunctorObjTop.hom).obj G))).symm ≪≫
    compactSupportCechCohomologyPushforwardIsoOfIsProperMapOfFiniteFibers
      (TopCat.homeoOfIso hf.isoFunctorObjTop).isProperMap
      (fun _ ↦ (Set.finite_singleton _).preimage
        (ConcreteCategory.bijective_of_isIso hf.isoFunctorObjTop.hom).1.injOn) n G

theorem compactSupportCechCohomologyExtendByZeroIso_def :
    hf.compactSupportCechCohomologyExtendByZeroIso n G =
      have := (hf.isOpenMap.functor.obj ⊤).isIso_compactSupportCechCohomologyExtendByZero n
        ((TopCat.Sheaf.pushforward _ hf.isoFunctorObjTop.hom).obj G)
      (compactSupportCechCohomology Y (ModuleCat.{u} R) n).mapIso ((sheafToPresheaf _ _).mapIso
          ((hf.extendByZeroIsoPushforwardCompExtendByZero (ModuleCat.{u} R)).app G)) ≪≫
        (asIso ((hf.isOpenMap.functor.obj ⊤).compactSupportCechCohomologyExtendByZero n
          ((TopCat.Sheaf.pushforward _ hf.isoFunctorObjTop.hom).obj G))).symm ≪≫
        compactSupportCechCohomologyPushforwardIsoOfIsProperMapOfFiniteFibers
          (TopCat.homeoOfIso hf.isoFunctorObjTop).isProperMap
          (fun _ ↦ (Set.finite_singleton _).preimage
            (ConcreteCategory.bijective_of_isIso hf.isoFunctorObjTop.hom).1.injOn) n G :=
  (rfl)

/-- The inverse of `Hⁿ_c(Y; f_! G) ≅ Hⁿ_c(X; G)` is the inverse of Pardon's Lemma A.4.8 for the
homeomorphism `e : X ≅ f(X)`, followed by extension by zero from the open set `f(X)` and the
identification of the extension by zero of `e_* G` with `f_! G`. -/
@[simp]
theorem compactSupportCechCohomologyExtendByZeroIso_inv :
    (hf.compactSupportCechCohomologyExtendByZeroIso n G).inv =
      (compactSupportCechCohomologyPushforwardIsoOfIsProperMapOfFiniteFibers
          (TopCat.homeoOfIso hf.isoFunctorObjTop).isProperMap
          (fun _ ↦ (Set.finite_singleton _).preimage
            (ConcreteCategory.bijective_of_isIso hf.isoFunctorObjTop.hom).1.injOn) n G).inv ≫
        (hf.isOpenMap.functor.obj ⊤).compactSupportCechCohomologyExtendByZero n
          ((TopCat.Sheaf.pushforward _ hf.isoFunctorObjTop.hom).obj G) ≫
        (compactSupportCechCohomology Y (ModuleCat.{u} R) n).map ((sheafToPresheaf _ _).map
          ((hf.extendByZeroIsoPushforwardCompExtendByZero (ModuleCat.{u} R)).inv.app G)) :=
  (rfl)

/-- **Čech cohomology of an extension by zero to a compact space.** For an open embedding
`f : X ⟶ Y` of Hausdorff spaces with `Y` compact, such as the inclusion of a locally compact space
in its one-point compactification, and a sheaf of modules `G` on `X`, the Čech cohomology in
degree `n` of the extension by zero `f_! G` on `Y` is the Čech cohomology with compact supports of
`G` on `X`. -/
def cechCohomologyExtendByZeroIso [CompactSpace Y] :
    (cechCohomology Y (ModuleCat.{u} R) n).obj ((hf.extendByZero (ModuleCat.{u} R)).obj G).obj ≅
      (compactSupportCechCohomology X (ModuleCat.{u} R) n).obj G.obj :=
  have := isIso_compactSupportCechCohomologyToCech_app_sheaf n
    ((hf.extendByZero (ModuleCat.{u} R)).obj G)
  (asIso ((compactSupportCechCohomologyToCech Y (ModuleCat.{u} R) n).app
    ((hf.extendByZero (ModuleCat.{u} R)).obj G).obj)).symm ≪≫
    hf.compactSupportCechCohomologyExtendByZeroIso n G

theorem cechCohomologyExtendByZeroIso_def [CompactSpace Y] :
    hf.cechCohomologyExtendByZeroIso n G =
      have := isIso_compactSupportCechCohomologyToCech_app_sheaf n
        ((hf.extendByZero (ModuleCat.{u} R)).obj G)
      (asIso ((compactSupportCechCohomologyToCech Y (ModuleCat.{u} R) n).app
        ((hf.extendByZero (ModuleCat.{u} R)).obj G).obj)).symm ≪≫
        hf.compactSupportCechCohomologyExtendByZeroIso n G :=
  (rfl)

/-- The inverse of `Hⁿ(Y; f_! G) ≅ Hⁿ_c(X; G)` is the inverse of
`Hⁿ_c(Y; f_! G) ≅ Hⁿ_c(X; G)` followed by the map from Čech cohomology with compact supports on
`Y` to Čech cohomology. -/
@[simp]
theorem cechCohomologyExtendByZeroIso_inv [CompactSpace Y] :
    (hf.cechCohomologyExtendByZeroIso n G).inv =
      (hf.compactSupportCechCohomologyExtendByZeroIso n G).inv ≫
        (compactSupportCechCohomologyToCech Y (ModuleCat.{u} R) n).app
          ((hf.extendByZero (ModuleCat.{u} R)).obj G).obj :=
  (rfl)

end Topology.IsOpenEmbedding

namespace OnePoint

variable {M : Type u} [TopologicalSpace M] (X : Set M) [T2Space X] [WeaklyLocallyCompactSpace X]
  {R : Type u} [Ring R] (n : ℕ) (F : TopCat.Sheaf (ModuleCat.{u} R) (TopCat.of M))

/-- **Čech cohomology on the one-point compactification of a sheaf restricted to a subset.** For
a locally compact Hausdorff subset `X` of a topological space `M` and a sheaf of modules `F` on
`M`, the Čech cohomology in degree `n` of `f_! i^* F` on `OnePoint X`
(`OnePoint.extendByZeroPullbackSubtype`), where `i : X → M` and `f : X → OnePoint X` are the
inclusions, is the Čech cohomology with compact supports in degree `n` of `i^* F` on `X`. -/
def cechCohomologyExtendByZeroPullbackSubtypeIso :
    (cechCohomology (TopCat.of (OnePoint X)) (ModuleCat.{u} R) n).obj
        ((extendByZeroPullbackSubtype (ModuleCat.{u} R) X).obj F).obj ≅
      (compactSupportCechCohomology (TopCat.of X) (ModuleCat.{u} R) n).obj
        ((TopCat.Sheaf.pullback (ModuleCat.{u} R)
          (TopCat.ofHom (ContinuousMap.subtypeVal X))).obj F).obj :=
  (cechCohomology _ _ n).mapIso
      ((sheafToPresheaf _ _).mapIso (eqToIso (extendByZeroPullbackSubtype_obj X F))) ≪≫
    isOpenEmbedding_coeHom.cechCohomologyExtendByZeroIso n _

theorem cechCohomologyExtendByZeroPullbackSubtypeIso_def :
    cechCohomologyExtendByZeroPullbackSubtypeIso X n F =
      (cechCohomology _ _ n).mapIso
          ((sheafToPresheaf _ _).mapIso (eqToIso (extendByZeroPullbackSubtype_obj X F))) ≪≫
        isOpenEmbedding_coeHom.cechCohomologyExtendByZeroIso n _ :=
  (rfl)

/-- The inverse of `Hⁿ(OnePoint X; f_! i^* F) ≅ Hⁿ_c(X; i^* F)` is the inverse of
`Topology.IsOpenEmbedding.cechCohomologyExtendByZeroIso` for the inclusion `X → OnePoint X`,
followed by the identification of that extension by zero with
`OnePoint.extendByZeroPullbackSubtype`. -/
@[simp]
theorem cechCohomologyExtendByZeroPullbackSubtypeIso_inv :
    (cechCohomologyExtendByZeroPullbackSubtypeIso X n F).inv =
      (isOpenEmbedding_coeHom.cechCohomologyExtendByZeroIso n _).inv ≫
        (cechCohomology _ _ n).map
          ((sheafToPresheaf _ _).map (eqToHom (extendByZeroPullbackSubtype_obj X F).symm)) :=
  (rfl)

end OnePoint
