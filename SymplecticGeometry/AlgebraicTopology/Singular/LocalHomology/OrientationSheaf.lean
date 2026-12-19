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

For Hausdorff spaces `M` and `N` charted on `E`, manifolds without boundary, and a homeomorphism
`f : M → N`, `SymplecticGeometry.orientationSheafPushforwardIso` identifies the pushforward along
`f` of the sheaf of the orientation K-sheaf of `M` with the sheaf of the orientation K-sheaf of
`N`. It combines Tau Ceti's comparison of the pushforwards of sheaves and of K-sheaves along a
proper map (`TopCat.Sheaf.pushforwardSheafEquivKSheafFunctorIso`) with
`TauCeti.localHomologyKPresheafPushforwardIso`: the pushforward of the local homology K-presheaf
along a homeomorphism is the local homology K-presheaf of the target, through the maps of local
homology that the homeomorphism induces. Its lemma `orientationSheafPushforwardIso_def` states
the construction, and `orientationSheafPushforwardIso_hom_app` gives the map of germs along a
compact set `K ⊆ N` that it induces: the map `Hₙ(M, M ∖ f⁻¹K) → Hₙ(N, N ∖ K)` of `f`.

When `M` has no boundary, charted on `E` with the model `𝓘(ℝ, E)`, the interior is all of `M`
and its inclusion is a homeomorphism (`isHomeomorph_subtypeVal_interior`). Then
`SymplecticGeometry.orientationSheafIso` identifies `orientationSheaf k M 𝓘(ℝ, E)` with the sheaf
of the orientation K-sheaf of `M` itself: it is `orientationSheafPushforwardIso` for that
inclusion (`orientationSheafIso_def`), and `orientationSheafIso_hom_app` reduces its maps of germs
to those of `orientationSheafPushforwardIso`.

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

section Homeomorph

variable {M} {N : Type w} [TopologicalSpace N] [T2Space N] [ChartedSpace E M] [ChartedSpace E N]

/-- For Hausdorff spaces `M` and `N` charted on a finite-dimensional real normed space `E`,
manifolds without boundary, and a homeomorphism `f : M → N`, the pushforward along `f` of the
sheaf of the orientation K-sheaf `K ↦ Hₙ(M, M ∖ K; k)` of `M`, `n = dim E`, is isomorphic to the
sheaf of the orientation K-sheaf of `N`, through the maps of local homology that `f` induces
(`orientationSheafPushforwardIso_hom_app`). -/
def orientationSheafPushforwardIso (f : C(M, N)) (hf : IsHomeomorph f) :
    haveI := ChartedSpace.locallyCompactSpace E M
    haveI := ChartedSpace.locallyCompactSpace E N
    (TopCat.Sheaf.pushforward (ModuleCat.{w} k) (TopCat.ofHom f)).obj
        ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of M)).inverse.obj
          (TauCeti.orientationKSheaf (ModuleCat.of k k) M E)) ≅
      (TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of N)).inverse.obj
        (TauCeti.orientationKSheaf (ModuleCat.of k k) N E) :=
  haveI := ChartedSpace.locallyCompactSpace E M
  haveI := ChartedSpace.locallyCompactSpace E N
  let eM := TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of M)
  let eN := TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of N)
  let oM := TauCeti.orientationKSheaf (ModuleCat.of k k) M E
  let φ : ((TopCat.KSheaf.pushforward (TopCat.ofHom f) hf.isProperMap).obj oM).obj ≅
      (TauCeti.orientationKSheaf (ModuleCat.of k k) N E).obj :=
    eqToIso (congrArg (TopCat.KPresheaf.pushforward _ hf.isProperMap).obj
        (TauCeti.orientationKSheaf_obj _ M E)) ≪≫
      TauCeti.localHomologyKPresheafPushforwardIso (ModuleCat.of k k) f hf
        (Module.finrank ℝ E) ≪≫
      eqToIso (TauCeti.orientationKSheaf_obj _ N E).symm
  eN.unitIso.app _ ≪≫ eN.inverse.mapIso
    ((TopCat.Sheaf.pushforwardSheafEquivKSheafFunctorIso (TopCat.ofHom f)
        hf.isProperMap).app (eM.inverse.obj oM) ≪≫
      (TopCat.KSheaf.pushforward _ hf.isProperMap).mapIso (eM.counitIso.app oM) ≪≫
      ObjectProperty.isoMk _ φ)

/-- The isomorphism `orientationSheafPushforwardIso` applies the unit of the equivalence of
sheaves and K-sheaves on `N`, and then the inverse of that equivalence applied to a comparison of
K-sheaves: Tau Ceti's comparison of the pushforwards along `f`, the counit on `M`, and the maps of
local homology that `f` induces. -/
theorem orientationSheafPushforwardIso_def (f : C(M, N)) (hf : IsHomeomorph f) :
    orientationSheafPushforwardIso k (E := E) f hf =
      haveI := ChartedSpace.locallyCompactSpace E M
      haveI := ChartedSpace.locallyCompactSpace E N
      let eM := TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of M)
      let eN := TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of N)
      let oM := TauCeti.orientationKSheaf (ModuleCat.of k k) M E
      let φ : ((TopCat.KSheaf.pushforward (TopCat.ofHom f) hf.isProperMap).obj oM).obj ≅
          (TauCeti.orientationKSheaf (ModuleCat.of k k) N E).obj :=
        eqToIso (congrArg (TopCat.KPresheaf.pushforward _ hf.isProperMap).obj
            (TauCeti.orientationKSheaf_obj _ M E)) ≪≫
          TauCeti.localHomologyKPresheafPushforwardIso (ModuleCat.of k k) f hf
            (Module.finrank ℝ E) ≪≫
          eqToIso (TauCeti.orientationKSheaf_obj _ N E).symm
      eN.unitIso.app _ ≪≫ eN.inverse.mapIso
        ((TopCat.Sheaf.pushforwardSheafEquivKSheafFunctorIso (TopCat.ofHom f)
            hf.isProperMap).app (eM.inverse.obj oM) ≪≫
          (TopCat.KSheaf.pushforward _ hf.isProperMap).mapIso (eM.counitIso.app oM) ≪≫
          ObjectProperty.isoMk _ φ) :=
  (rfl)

/-- At a compact set `K ⊆ N`, the map of germs along `K` that `orientationSheafPushforwardIso`
induces is the map `Hₙ(M, M ∖ f⁻¹K) → Hₙ(N, N ∖ K)` that the homeomorphism `f` induces,
`n = dim E`, read through Tau Ceti's comparison of germs of a pushforward
(`TopCat.Presheaf.toKPresheafPushforwardIso`) and through the counits of the equivalences of
sheaves and K-sheaves on `M` and on `N`. -/
@[simp]
theorem orientationSheafPushforwardIso_hom_app (f : C(M, N)) (hf : IsHomeomorph f)
    (K : Compacts (TopCat.of N)) :
    haveI := ChartedSpace.locallyCompactSpace E M
    haveI := ChartedSpace.locallyCompactSpace E N
    TopCat.Presheaf.toKPresheafFunctorMapApp
        (orientationSheafPushforwardIso k (E := E) f hf).hom.hom K =
      (TopCat.Presheaf.toKPresheafPushforwardIso _ hf.isProperMap
          ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of M)).inverse.obj
            (TauCeti.orientationKSheaf (ModuleCat.of k k) M E)).obj).hom.app
          (Opposite.op K) ≫
        ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of M)).counitIso.hom.app
            (TauCeti.orientationKSheaf (ModuleCat.of k k) M E)).hom.app
          (Opposite.op (Compacts.properPreimage hf.isProperMap K)) ≫
        eqToHom (by simp) ≫
        TauCeti.localHomologyMap (ModuleCat.of k k) f (S := f ⁻¹' (K : Set N)) subset_rfl
          (Module.finrank ℝ E) ≫
        eqToHom (by simp) ≫
        ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of N)).counitIso.inv.app
            (TauCeti.orientationKSheaf (ModuleCat.of k k) N E)).hom.app (Opposite.op K) := by
  have := ChartedSpace.locallyCompactSpace E M
  have := ChartedSpace.locallyCompactSpace E N
  rw [← TopCat.Presheaf.toKPresheafFunctorMap_app _ (Opposite.op K),
    ← TopCat.sheafEquivKSheaf_functor_map_hom, orientationSheafPushforwardIso_def]
  dsimp only
  have key {C D : Type (w + 1)} [Category.{w} C] [Category.{w} D] (e : C ≌ D) (X : C)
      (Y : D) (ψ : e.functor.obj X ≅ Y) :
      e.functor.map (e.unitIso.app X ≪≫ e.inverse.mapIso ψ).hom =
        ψ.hom ≫ e.counitIso.inv.app Y := by
    simp [Equivalence.fun_inv_map]
  erw [key]
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app]
  erw [Iso.trans_hom, Iso.trans_hom, ObjectProperty.FullSubcategory.comp_hom,
    ObjectProperty.FullSubcategory.comp_hom]
  simp only [NatTrans.comp_app, Category.assoc]
  erw [Iso.app_hom, TopCat.Sheaf.pushforwardSheafEquivKSheafFunctorIso_hom_app_hom,
    Functor.mapIso_hom, TopCat.KSheaf.pushforward_map_hom_app]
  congr 2
  simp only [← Category.assoc]
  congr 1
  erw [ObjectProperty.isoMk_hom, ObjectProperty.homMk_hom, Iso.trans_hom, Iso.trans_hom]
  simp only [NatTrans.comp_app, eqToIso.hom, eqToHom_app]
  erw [TauCeti.localHomologyKPresheafPushforwardIso_hom_app]
  simp only [Category.assoc]
  -- the two sides differ only in the proofs of the equalities in `eqToHom`
  congr 1

end Homeomorph

section Boundaryless

variable [ChartedSpace E M]

omit [T2Space M] [FiniteDimensional ℝ E] in
/-- For a manifold `M` without boundary charted on `E`, the interior of `M` for the model
`𝓘(ℝ, E)` is all of `M`, so its inclusion into `M` is a homeomorphism. -/
theorem isHomeomorph_subtypeVal_interior :
    IsHomeomorph (ContinuousMap.subtypeVal (𝓘(ℝ, E).interior M)) :=
  (Homeomorph.subtypeUnivEquiv
    (Set.eq_univ_iff_forall.1 (𝓘(ℝ, E).interior_eq_univ (M := M)))).isHomeomorph

/-- For a Hausdorff space `M` charted on a finite-dimensional real normed space `E`, a manifold
without boundary, the orientation sheaf of `M` for the model `𝓘(ℝ, E)` is isomorphic to the sheaf
that corresponds, under the equivalence of sheaves and K-sheaves, to the orientation K-sheaf
`K ↦ Hₙ(M, M ∖ K; k)` of `M` itself, `n = dim E`. -/
def orientationSheafIso :
    orientationSheaf k M 𝓘(ℝ, E) ≅
      haveI := ChartedSpace.locallyCompactSpace E M
      (TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of M)).inverse.obj
        (TauCeti.orientationKSheaf (ModuleCat.of k k) M E) :=
  eqToIso (by exact orientationSheaf_def k M _) ≪≫
    orientationSheafPushforwardIso k (ContinuousMap.subtypeVal (𝓘(ℝ, E).interior M))
      (isHomeomorph_subtypeVal_interior M)

/-- The isomorphism `orientationSheafIso` unfolds `orientationSheaf` into the pushforward along
the inclusion of the interior, which is a homeomorphism since the interior is all of `M`, and
then applies `orientationSheafPushforwardIso` to that inclusion. -/
theorem orientationSheafIso_def :
    orientationSheafIso k M (E := E) =
      eqToIso (by exact orientationSheaf_def k M _) ≪≫
        orientationSheafPushforwardIso k (ContinuousMap.subtypeVal (𝓘(ℝ, E).interior M))
          (isHomeomorph_subtypeVal_interior M) :=
  (rfl)

/-- At a compact set `K ⊆ M`, the map of germs along `K` that `orientationSheafIso` induces is
the one that `orientationSheafPushforwardIso` induces for the inclusion of the interior `M°`,
which `orientationSheafPushforwardIso_hom_app` gives as the map `Hₙ(M°, M° ∖ K) → Hₙ(M, M ∖ K)`
of the inclusion, `n = dim E`. -/
@[simp]
theorem orientationSheafIso_hom_app (K : Compacts (TopCat.of M)) :
    TopCat.Presheaf.toKPresheafFunctorMapApp (orientationSheafIso k M (E := E)).hom.hom K =
      eqToHom (by rw [orientationSheaf_def]; rfl) ≫
        TopCat.Presheaf.toKPresheafFunctorMapApp
          (orientationSheafPushforwardIso k (ContinuousMap.subtypeVal (𝓘(ℝ, E).interior M))
            (isHomeomorph_subtypeVal_interior M)).hom.hom K := by
  have := ChartedSpace.locallyCompactSpace E M
  have := ChartedSpace.locallyCompactSpace E (𝓘(ℝ, E).interior M)
  rw [← TopCat.Presheaf.toKPresheafFunctorMap_app, ← TopCat.Presheaf.toKPresheafFunctorMap_app,
    ← TopCat.sheafEquivKSheaf_functor_map_hom, ← TopCat.sheafEquivKSheaf_functor_map_hom,
    orientationSheafIso_def, Iso.trans_hom, Functor.map_comp, eqToIso.hom, eqToHom_map]
  rw [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, ObjectProperty.eqToHom_hom,
    eqToHom_app]
  -- the two `eqToHom`s differ only in how their source and target are written
  rfl

end Boundaryless

end SymplecticGeometry

end
