/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Sheaves.Functors
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.KSheaf
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.KSheaf
public import SymplecticGeometry.Topology.Homeomorph.SubtypeUniv
public import SymplecticGeometry.Topology.Sheaves.KSheaf.Restrict
public import TauCeti.Geometry.Manifold.Boundary.Interior
public import TauCeti.Topology.Sheaves.KSheaf.Equivalence
public import TauCeti.Topology.Sheaves.KSheaf.Pushforward

/-!
# The orientation sheaves of a manifold with boundary

Let `M` be a Hausdorff space charted on the closed half-space `{x | 0 ≤ f x}` of a
finite-dimensional real normed space `E`, for a nonzero continuous linear functional `f`, and let
`k` be a ring. Following Pardon, `M` carries two orientation sheaves of `k`-modules:

* `SymplecticGeometry.orientationRelBoundarySheaf k M hf`, the orientation sheaf of `M` relative
  to its boundary. The local homology groups `Hₙ(M, M ∖ K; k)` along the compact sets `K`,
  `n = dim E`, form a K-sheaf by Tau Ceti
  (`TauCeti.isKSheaf_localHomologyKPresheaf_halfSpace`), and the sheaf is the one that Tau Ceti's
  equivalence of sheaves and K-sheaves `TopCat.sheafEquivKSheaf` attaches to it.
* `SymplecticGeometry.orientationSheaf k M I`, the orientation sheaf of `M`: the pushforward along
  the inclusion `I.interior M → M` of the sheaf of the orientation K-sheaf
  `TauCeti.orientationKSheaf` of the interior, which is a manifold without boundary modelled on `E`
  (`ModelWithCorners.instChartedSpaceInterior`). Only the model with corners `I` enters, so it is
  defined for any `I` on a finite-dimensional `E`; the half-space case is
  `I = ContinuousLinearMap.halfSpaceModelWithCorners f hf`.

Each comes with the lemma `_def` that states its construction.

When `M` has no boundary, charted on `E` with the model `𝓘(ℝ, E)`, the interior is all of `M`
and its inclusion is a homeomorphism (`Homeomorph.subtypeUnivEquiv`). Then
`SymplecticGeometry.orientationSheafIso` identifies `orientationSheaf k M 𝓘(ℝ, E)` with the sheaf
of the orientation K-sheaf of `M` itself. It combines Tau Ceti's comparison of the pushforwards
of sheaves and of K-sheaves along a proper map
(`TopCat.Sheaf.pushforwardSheafEquivKSheafFunctorIso`)
with `TauCeti.localHomologyKPresheafPushforwardIso`: the pushforward of the local homology
K-presheaf along a homeomorphism is the local homology K-presheaf of the target, through the maps
of local homology that the homeomorphism induces. Its lemma `orientationSheafIso_def` states
the construction, and `orientationSheafIso_hom_app` gives the map of germs along a compact set
`K` that it induces: the map `Hₙ(M°, M° ∖ K) → Hₙ(M, M ∖ K)` of the inclusion.

For such a boundaryless `M` and an open `U ⊆ M`, itself charted on `E`,
`SymplecticGeometry.orientationSheafRestrictIso` identifies the restriction to `U` of the sheaf of
the orientation K-sheaf of `M` with the sheaf of the orientation K-sheaf of `U`. It is the
library's comparison of restriction of sheaves with pullback of K-sheaves
(`TopCat.Sheaf.sheafEquivKSheafInverseSheafRestrictIso`) followed by excision for the local
homology K-presheaf (`TauCeti.localHomologyKPresheafPullbackIso`): at a compact `K ⊆ U`, the
inclusion induces an isomorphism `Hₙ(U, U ∖ K) ≅ Hₙ(M, M ∖ K)`. The restriction is stated
with `TopologicalSpace.Opens.sheafRestrict`; Mathlib's
`TopologicalSpace.Opens.sheafRestrictSheafEquivOver`
turns it into the restriction `F.over U` to the site over `U`.
`orientationSheafRestrictIso_hom_app_kRestrict` and `kGerm_orientationSheafRestrictIso_hom` say
what it does to sections and to their germs along a compact set.

Tau Ceti's orientation local
system `ModelWithCorners.orientationLocalSystem` is built from the same local homology groups of
the interior, with integer coefficients; this file does not compare it with the sheaves.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition A.6.2.
-/

public section

noncomputable section

open CategoryTheory TopologicalSpace Manifold

universe w

namespace SymplecticGeometry

variable (k : Type w) [Ring k] (M : Type w) [TopologicalSpace M] [T2Space M]
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

section RelBoundary

variable {f : StrongDual ℝ E} [ChartedSpace {x : E | 0 ≤ f x} M]

/-- The **orientation sheaf of `M` relative to its boundary**, for `M` charted on the half-space
`{x | 0 ≤ f x}` of a real normed space `E` of dimension `n`, with `f ≠ 0`: the sheaf of
`k`-modules that corresponds, under the equivalence of sheaves and K-sheaves, to the K-sheaf
`K ↦ Hₙ(M, M ∖ K; k)` of local homology along compact sets. -/
def orientationRelBoundarySheaf (hf : f ≠ 0) : TopCat.Sheaf (ModuleCat.{w} k) (TopCat.of M) :=
  haveI := ChartedSpace.locallyCompactSpace {x : E | 0 ≤ f x} M
  (TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of M)).inverse.obj
    ⟨TauCeti.localHomologyKPresheaf (ModuleCat.of k k) M (Module.finrank ℝ E),
      TauCeti.isKSheaf_localHomologyKPresheaf_halfSpace (ModuleCat.of k k) hf rfl⟩

/-- The relative orientation sheaf is the sheaf that corresponds to the K-sheaf of local homology
in the dimension. -/
theorem orientationRelBoundarySheaf_def (hf : f ≠ 0) :
    orientationRelBoundarySheaf k M hf =
      haveI := ChartedSpace.locallyCompactSpace {x : E | 0 ≤ f x} M
      (TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of M)).inverse.obj
        ⟨TauCeti.localHomologyKPresheaf (ModuleCat.of k k) M (Module.finrank ℝ E),
          TauCeti.isKSheaf_localHomologyKPresheaf_halfSpace (ModuleCat.of k k) hf rfl⟩ :=
  (rfl)

end RelBoundary

section Interior

variable {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [ChartedSpace H M]

/-- The **orientation sheaf** of a Hausdorff space `M` charted with corners on a
finite-dimensional real normed space `E`, with coefficients `k`: the pushforward along the
inclusion of the interior `I.interior M → M` of the sheaf of the orientation K-sheaf
`K ↦ Hₙ(M°, M° ∖ K; k)` of the interior `M°`, `n = dim E`, which is charted on `E`. -/
def orientationSheaf : TopCat.Sheaf (ModuleCat.{w} k) (TopCat.of M) :=
  haveI := ChartedSpace.locallyCompactSpace E (I.interior M)
  (TopCat.Sheaf.pushforward (ModuleCat.{w} k)
      (Opens.inclusion' (X := TopCat.of M)
        ⟨I.interior M, I.isOpen_interior_of_finiteDimensional M⟩)).obj
    ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of (I.interior M))).inverse.obj
      (TauCeti.orientationKSheaf (ModuleCat.of k k) (I.interior M) E))

/-- The orientation sheaf is the pushforward from the interior of the sheaf that corresponds to
the orientation K-sheaf of the interior. -/
theorem orientationSheaf_def :
    orientationSheaf k M I =
      haveI := ChartedSpace.locallyCompactSpace E (I.interior M)
      (TopCat.Sheaf.pushforward (ModuleCat.{w} k)
          (Opens.inclusion' (X := TopCat.of M)
            ⟨I.interior M, I.isOpen_interior_of_finiteDimensional M⟩)).obj
        ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of (I.interior M))).inverse.obj
          (TauCeti.orientationKSheaf (ModuleCat.of k k) (I.interior M) E)) :=
  (rfl)

end Interior

section Boundaryless

variable [ChartedSpace E M]

/-- For a Hausdorff space `M` charted on a finite-dimensional real normed space `E`, a manifold
without boundary, the orientation sheaf of `M` for the model `𝓘(ℝ, E)` is isomorphic to the sheaf
that corresponds, under the equivalence of sheaves and K-sheaves, to the orientation K-sheaf
`K ↦ Hₙ(M, M ∖ K; k)` of `M` itself, `n = dim E`. -/
def orientationSheafIso :
    orientationSheaf k M 𝓘(ℝ, E) ≅
      haveI := ChartedSpace.locallyCompactSpace E M
      (TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of M)).inverse.obj
        (TauCeti.orientationKSheaf (ModuleCat.of k k) M E) :=
  haveI := ChartedSpace.locallyCompactSpace E M
  haveI := ChartedSpace.locallyCompactSpace E (𝓘(ℝ, E).interior M)
  let U : Opens (TopCat.of M) :=
    ⟨𝓘(ℝ, E).interior M, 𝓘(ℝ, E).isOpen_interior_of_finiteDimensional M⟩
  haveI : LocallyCompactSpace ((Opens.toTopCat (TopCat.of M)).obj U) :=
    inferInstanceAs (LocallyCompactSpace (𝓘(ℝ, E).interior M))
  -- the interior is all of `M`, so its inclusion is a homeomorphism
  let hj : IsHomeomorph (Opens.inclusion' U) := (Homeomorph.subtypeUnivEquiv
    (Set.eq_univ_iff_forall.1 (𝓘(ℝ, E).interior_eq_univ (M := M)))).isHomeomorph
  let eM := TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of M)
  let eU := TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of (𝓘(ℝ, E).interior M))
  let oU := TauCeti.orientationKSheaf (ModuleCat.of k k) (𝓘(ℝ, E).interior M) E
  let φ : ((TopCat.KSheaf.pushforward (Opens.inclusion' U) hj.isProperMap).obj oU).obj ≅
      (TauCeti.orientationKSheaf (ModuleCat.of k k) M E).obj :=
    eqToIso (congrArg (TopCat.KPresheaf.pushforward _ hj.isProperMap).obj
        (TauCeti.orientationKSheaf_obj _ _ E)) ≪≫
      TauCeti.localHomologyKPresheafPushforwardIso (ModuleCat.of k k) _ hj (Module.finrank ℝ E) ≪≫
      eqToIso (TauCeti.orientationKSheaf_obj _ M E).symm
  eqToIso (orientationSheaf_def k M _) ≪≫ eM.unitIso.app _ ≪≫ eM.inverse.mapIso
    ((TopCat.Sheaf.pushforwardSheafEquivKSheafFunctorIso (Opens.inclusion' U)
        hj.isProperMap).app (eU.inverse.obj oU) ≪≫
      (TopCat.KSheaf.pushforward _ hj.isProperMap).mapIso (eU.counitIso.app oU) ≪≫
      ObjectProperty.isoMk _ φ)

/-- The isomorphism `orientationSheafIso` unfolds `orientationSheaf`, then applies the unit of the
equivalence of sheaves and K-sheaves on `M`, and then the inverse of that equivalence applied to a
comparison of K-sheaves: Tau Ceti's comparison of the pushforwards along the inclusion of the
interior, the counit on the interior, and the maps of local homology that the inclusion induces. -/
theorem orientationSheafIso_def :
    orientationSheafIso k M (E := E) =
      haveI := ChartedSpace.locallyCompactSpace E M
      haveI := ChartedSpace.locallyCompactSpace E (𝓘(ℝ, E).interior M)
      let U : Opens (TopCat.of M) :=
        ⟨𝓘(ℝ, E).interior M, 𝓘(ℝ, E).isOpen_interior_of_finiteDimensional M⟩
      haveI : LocallyCompactSpace ((Opens.toTopCat (TopCat.of M)).obj U) :=
        inferInstanceAs (LocallyCompactSpace (𝓘(ℝ, E).interior M))
      let hj : IsHomeomorph (Opens.inclusion' U) := (Homeomorph.subtypeUnivEquiv
        (Set.eq_univ_iff_forall.1 (𝓘(ℝ, E).interior_eq_univ (M := M)))).isHomeomorph
      let eM := TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of M)
      let eU := TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of (𝓘(ℝ, E).interior M))
      let oU := TauCeti.orientationKSheaf (ModuleCat.of k k) (𝓘(ℝ, E).interior M) E
      let φ : ((TopCat.KSheaf.pushforward (Opens.inclusion' U) hj.isProperMap).obj oU).obj ≅
          (TauCeti.orientationKSheaf (ModuleCat.of k k) M E).obj :=
        eqToIso (congrArg (TopCat.KPresheaf.pushforward _ hj.isProperMap).obj
            (TauCeti.orientationKSheaf_obj _ _ E)) ≪≫
          TauCeti.localHomologyKPresheafPushforwardIso (ModuleCat.of k k) _ hj
              (Module.finrank ℝ E) ≪≫
          eqToIso (TauCeti.orientationKSheaf_obj _ M E).symm
      eqToIso (orientationSheaf_def k M _) ≪≫ eM.unitIso.app _ ≪≫ eM.inverse.mapIso
        ((TopCat.Sheaf.pushforwardSheafEquivKSheafFunctorIso (Opens.inclusion' U)
            hj.isProperMap).app (eU.inverse.obj oU) ≪≫
          (TopCat.KSheaf.pushforward _ hj.isProperMap).mapIso (eU.counitIso.app oU) ≪≫
          ObjectProperty.isoMk _ φ) :=
  (rfl)

/-- At a compact set `K ⊆ M`, the map of germs along `K` that `orientationSheafIso` induces is
the map `Hₙ(M°, M° ∖ K) → Hₙ(M, M ∖ K)` that the inclusion of the interior `M°` induces,
`n = dim E`, read through Tau Ceti's comparison of germs of a pushforward
(`TopCat.Presheaf.toKPresheafPushforwardIso`) and through the counits of the equivalences of
sheaves and K-sheaves on `M°` and on `M`. -/
@[simp]
theorem orientationSheafIso_hom_app (K : Compacts (TopCat.of M)) :
    haveI := ChartedSpace.locallyCompactSpace E M
    haveI := ChartedSpace.locallyCompactSpace E (𝓘(ℝ, E).interior M)
    haveI : LocallyCompactSpace ((Opens.toTopCat (TopCat.of M)).obj
        ⟨𝓘(ℝ, E).interior M, 𝓘(ℝ, E).isOpen_interior_of_finiteDimensional M⟩) :=
      inferInstanceAs (LocallyCompactSpace (𝓘(ℝ, E).interior M))
    have hj : IsHomeomorph (Opens.inclusion' (X := TopCat.of M)
        ⟨𝓘(ℝ, E).interior M, 𝓘(ℝ, E).isOpen_interior_of_finiteDimensional M⟩) :=
      (Homeomorph.subtypeUnivEquiv
        (Set.eq_univ_iff_forall.1 (𝓘(ℝ, E).interior_eq_univ (M := M)))).isHomeomorph
    TopCat.Presheaf.toKPresheafFunctorMapApp (orientationSheafIso k M (E := E)).hom.hom K =
      eqToHom (by rw [orientationSheaf_def]; rfl) ≫
      (TopCat.Presheaf.toKPresheafPushforwardIso _ hj.isProperMap
          ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k)
            (TopCat.of (𝓘(ℝ, E).interior M))).inverse.obj
            (TauCeti.orientationKSheaf (ModuleCat.of k k) (𝓘(ℝ, E).interior M) E)).obj).hom.app
          (Opposite.op K) ≫
        ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k)
            (TopCat.of (𝓘(ℝ, E).interior M))).counitIso.hom.app
            (TauCeti.orientationKSheaf (ModuleCat.of k k) (𝓘(ℝ, E).interior M) E)).hom.app
          (Opposite.op (Compacts.properPreimage hj.isProperMap K)) ≫
        eqToHom (by simp; congr) ≫
        TauCeti.localHomologyMap (ModuleCat.of k k)
          (ConcreteCategory.hom (C := TopCat) (Opens.inclusion'
            (X := TopCat.of M)
            ⟨𝓘(ℝ, E).interior M, 𝓘(ℝ, E).isOpen_interior_of_finiteDimensional M⟩))
          (S := _ ⁻¹' (K : Set M)) subset_rfl (Module.finrank ℝ E) ≫
        eqToHom (by simp) ≫
        ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of M)).counitIso.inv.app
            (TauCeti.orientationKSheaf (ModuleCat.of k k) M E)).hom.app (Opposite.op K) := by
  intro hj
  have := ChartedSpace.locallyCompactSpace E M
  have := ChartedSpace.locallyCompactSpace E (𝓘(ℝ, E).interior M)
  have : LocallyCompactSpace ((Opens.toTopCat (TopCat.of M)).obj
      ⟨𝓘(ℝ, E).interior M, 𝓘(ℝ, E).isOpen_interior_of_finiteDimensional M⟩) :=
    inferInstanceAs (LocallyCompactSpace (𝓘(ℝ, E).interior M))
  rw [← TopCat.Presheaf.toKPresheafFunctorMap_app _ (Opposite.op K),
    ← TopCat.sheafEquivKSheaf_functor_map_hom, orientationSheafIso_def]
  dsimp only
  have key {C D : Type (w + 1)} [Category.{w} C] [Category.{w} D] (e : C ≌ D) (X X' : C)
      (Y : D) (h : X' = X) (ψ : e.functor.obj X ≅ Y) :
      e.functor.map (eqToIso h ≪≫ e.unitIso.app X ≪≫ e.inverse.mapIso ψ).hom =
        e.functor.map (eqToHom h) ≫ ψ.hom ≫ e.counitIso.inv.app Y := by
    simp [Equivalence.fun_inv_map]
  erw [key, eqToHom_map]
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app]
  erw [Iso.trans_hom, Iso.trans_hom, ObjectProperty.FullSubcategory.comp_hom,
    ObjectProperty.FullSubcategory.comp_hom]
  simp only [NatTrans.comp_app, Category.assoc]
  erw [Iso.app_hom, TopCat.Sheaf.pushforwardSheafEquivKSheafFunctorIso_hom_app_hom,
    Functor.mapIso_hom, TopCat.KSheaf.pushforward_map_hom_app, ObjectProperty.eqToHom_hom]
  simp only [eqToHom_app]
  congr 3
  simp only [← Category.assoc]
  congr 1
  erw [ObjectProperty.isoMk_hom, ObjectProperty.homMk_hom, Iso.trans_hom, Iso.trans_hom]
  simp only [NatTrans.comp_app, eqToIso.hom, eqToHom_app]
  erw [TauCeti.localHomologyKPresheafPushforwardIso_hom_app]
  simp only [Category.assoc]
  -- the two sides differ only in the proofs of the equalities in `eqToHom`
  congr 1

end Boundaryless

section Restrict

variable {M} [ChartedSpace E M] (U : Opens (TopCat.of M))

/-- For a Hausdorff space `M` charted on a finite-dimensional real normed space `E`, a manifold
without boundary, and an open `U ⊆ M`, charted on `E` as an open subset, the restriction to `U`
of the sheaf of the orientation K-sheaf of `M` is isomorphic to the sheaf of the orientation
K-sheaf of `U`. On a compact `K ⊆ U` the underlying comparison of K-sheaves is the inverse of
excision, the map `Hₙ(U, U ∖ K) → Hₙ(M, M ∖ K)` induced by the inclusion, `n = dim E`. -/
def orientationSheafRestrictIso :
    haveI := ChartedSpace.locallyCompactSpace E M
    haveI := ChartedSpace.locallyCompactSpace E U
    U.sheafRestrict.obj ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of M)).inverse.obj
        (TauCeti.orientationKSheaf (ModuleCat.of k k) M E)) ≅
      (TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of U)).inverse.obj
        (TauCeti.orientationKSheaf (ModuleCat.of k k) U E) :=
  haveI := ChartedSpace.locallyCompactSpace E M
  haveI := ChartedSpace.locallyCompactSpace E U
  (TopCat.Sheaf.sheafEquivKSheafInverseSheafRestrictIso U).app _ ≪≫
    (TopCat.sheafEquivKSheaf _ _).inverse.mapIso (ObjectProperty.isoMk _
      (eqToIso (congrArg (TopCat.KPresheaf.pullback (Opens.inclusion' U)).obj
          (TauCeti.orientationKSheaf_obj _ M E)) ≪≫
        TauCeti.localHomologyKPresheafPullbackIso (ModuleCat.of k k)
          (j := (Opens.inclusion' U).hom) U.isOpenEmbedding _ ≪≫
        eqToIso (TauCeti.orientationKSheaf_obj _ U E).symm))

/-- The isomorphism `orientationSheafRestrictIso` is the comparison of the restriction of the
sheaf of a K-sheaf with the sheaf of its pullback, followed by the inverse of the equivalence of
sheaves and K-sheaves applied to excision for the local homology K-presheaf. -/
theorem orientationSheafRestrictIso_def :
    orientationSheafRestrictIso k U (E := E) =
      haveI := ChartedSpace.locallyCompactSpace E M
      haveI := ChartedSpace.locallyCompactSpace E U
      (TopCat.Sheaf.sheafEquivKSheafInverseSheafRestrictIso U).app _ ≪≫
        (TopCat.sheafEquivKSheaf _ _).inverse.mapIso (ObjectProperty.isoMk _
          (eqToIso (congrArg (TopCat.KPresheaf.pullback (Opens.inclusion' U)).obj
              (TauCeti.orientationKSheaf_obj _ M E)) ≪≫
            TauCeti.localHomologyKPresheafPullbackIso (ModuleCat.of k k)
              (j := (Opens.inclusion' U).hom) U.isOpenEmbedding _ ≪≫
            eqToIso (TauCeti.orientationKSheaf_obj _ U E).symm)) :=
  (rfl)

/-- On sections over an open `V ⊆ U`: the component on a compact `L ⊆ V` of the image of a section
`s` under `orientationSheafRestrictIso`, carried to `Hₙ(M, M ∖ L)` by the map that the inclusion
`U → M` induces, `n = dim E`, is the component of `s` on `L`, seen as a compact subset of `M`. -/
theorem orientationSheafRestrictIso_hom_app_kRestrict (V : Opens U) (L : Compacts U)
    (hL : (L : Set U) ⊆ V) :
    (orientationSheafRestrictIso k U (E := E)).hom.hom.app (Opposite.op V) ≫
        (TauCeti.orientationKSheaf (ModuleCat.of k k) U E).obj.kRestrict V L hL ≫
        eqToHom (by rw [TauCeti.orientationKSheaf_obj]; rfl) ≫
        TauCeti.localHomologyMap (ModuleCat.of k k) (Opens.inclusion' U).hom
          (T := Opens.inclusion' U '' (L : Set U))
          (U.isOpenEmbedding.injective.preimage_image _).subset (Module.finrank ℝ E) =
      (TauCeti.orientationKSheaf (ModuleCat.of k k) M E).obj.kRestrict
          (U.isOpenEmbedding.isOpenMap.functor.obj V)
          (L.map _ (Opens.inclusion' U).hom.continuous) (Set.image_mono hL) ≫
        eqToHom (by rw [TauCeti.orientationKSheaf_obj]; rfl) := by
  have := ChartedSpace.locallyCompactSpace E M
  have := ChartedSpace.locallyCompactSpace E U
  -- `erw`: the restricted sheaf lives on `(Opens.toTopCat (TopCat.of M)).obj U` and the sheaf of
  -- `U` on `TopCat.of U`, which agree only up to unfolding
  erw [orientationSheafRestrictIso_def, Iso.trans_hom, ObjectProperty.FullSubcategory.comp_hom,
    NatTrans.comp_app, Category.assoc, Iso.app_hom,
    TopCat.Sheaf.sheafEquivKSheafInverseSheafRestrictIso_hom_app_hom, Functor.mapIso_hom,
    TopCat.sheafEquivKSheaf_inverse_map_hom,
    TopCat.KPresheaf.toPresheafFunctorMap_app_kRestrict_assoc, ObjectProperty.isoMk_hom,
    ObjectProperty.homMk_hom, Iso.trans_hom, Iso.trans_hom, NatTrans.comp_app, NatTrans.comp_app,
    eqToIso.hom, eqToIso.hom, eqToHom_app, eqToHom_app]
  simp only [Category.assoc]
  rw [eqToHom_trans_assoc]
  erw [eqToHom_refl, Category.id_comp,
    TauCeti.localHomologyKPresheafPullbackIso_hom_app_comp_localHomologyMap, Category.comp_id,
    TopCat.KPresheaf.toPresheafPullbackIso_hom_app_kRestrict_assoc]
  -- the two sides differ only in the proofs inside `eqToHom` and in how the inclusion is written
  rfl

/-- The map of germs along a compact `K ⊆ U` that `orientationSheafRestrictIso` induces. Send the
germ along `K` of a section `s` over an open `V ⊇ K` of `U` to a germ of the sheaf of `U`, read
it in `Hₙ(U, U ∖ K)` through the counit of the equivalence of sheaves and K-sheaves, `n = dim E`,
and carry it to `Hₙ(M, M ∖ K)` by the map that the inclusion `U → M` induces: the result is the
component of `s` on `K`. -/
theorem kGerm_orientationSheafRestrictIso_hom (K : Compacts U) (V : Opens U)
    (h : (K : Set U) ⊆ V) :
    haveI := ChartedSpace.locallyCompactSpace E U
    TopCat.Presheaf.kGerm _ _ V h ≫
        (TopCat.Presheaf.toKPresheafFunctorMap
          (orientationSheafRestrictIso k U (E := E)).hom.hom).app (Opposite.op K) ≫
        ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of U)).counitIso.hom.app
            (TauCeti.orientationKSheaf (ModuleCat.of k k) U E)).hom.app (Opposite.op K) ≫
        eqToHom (by erw [TauCeti.orientationKSheaf_obj]; rfl) ≫
        TauCeti.localHomologyMap (ModuleCat.of k k) (Opens.inclusion' U).hom
          (T := Opens.inclusion' U '' (K : Set U))
          (U.isOpenEmbedding.injective.preimage_image _).subset (Module.finrank ℝ E) =
      (TauCeti.orientationKSheaf (ModuleCat.of k k) M E).obj.kRestrict
          (U.isOpenEmbedding.isOpenMap.functor.obj V)
          (K.map _ (Opens.inclusion' U).hom.continuous) (Set.image_mono h) ≫
        eqToHom (by rw [TauCeti.orientationKSheaf_obj]; rfl) := by
  have := ChartedSpace.locallyCompactSpace E U
  -- `erw`, for the same reason as in `orientationSheafRestrictIso_hom_app_kRestrict`
  erw [TopCat.Presheaf.toKPresheafFunctorMap_app,
    TopCat.Presheaf.kGerm_toKPresheafFunctorMapApp_assoc,
    TopCat.sheafEquivKSheaf_counitIso_hom_app_hom,
    TopCat.KPresheaf.kGerm_toPresheafCounit_app_assoc]
  exact orientationSheafRestrictIso_hom_app_kRestrict k U V K h

end Restrict

end SymplecticGeometry

end
