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
public import TauCeti.Topology.Sheaves.ExtensionByZero
public import SymplecticGeometry.Geometry.Manifold.Instances.FunctionalHalfSpace
import SymplecticGeometry.Topology.Sheaves.ExtensionByZero
public import SymplecticGeometry.Topology.Sheaves.KSheaf.Restrict
import SymplecticGeometry.Topology.Sheaves.KSheaf.Stalk
public import SymplecticGeometry.Topology.Sheaves.Restrict
import TauCeti.AlgebraicTopology.Singular.LocalHomology.HalfSpace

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

On the interior `M°` the two sheaves agree: excision along the open inclusion `j : M° → M`
(`TauCeti.localHomologyKPresheafPullbackIso`) identifies the restriction of the first, the sheaf of
the pullback of its K-sheaf (`TopCat.Sheaf.sheafEquivKSheafInverseSheafRestrictIso`), with the
restriction of the second (`TopologicalSpace.Opens.sheafRestrictPushforwardIso`); this is
`SymplecticGeometry.orientationRelBoundarySheafRestrictIso`. At a boundary point the stalk of the
relative orientation sheaf is the local homology `Hₙ(M, M ∖ {x}; k)` (`TopCat.KSheaf.stalkIso`),
which vanishes there
(`TauCeti.isZero_localHomology_singleton_of_mem_source_halfSpace_of_eq_zero`). So the relative
orientation sheaf is the extension by zero of its restriction to `M°`
(`TopologicalSpace.Opens.isIso_extendByZeroAdjunction_counit_app`), and
`SymplecticGeometry.orientationRelBoundarySheafIso` identifies it with `j_! j^* 𝔬_M`, `𝔬_M` the
orientation sheaf, as Pardon does in Definition A.6.2. Tau Ceti states this comparison in the
docstring of `TauCeti.isKSheaf_localHomologyKPresheaf_halfSpace` without proving it.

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

section ExtensionByZero

variable {f : StrongDual ℝ E} [ChartedSpace {x : E | 0 ≤ f x} M] (hf : f ≠ 0)

/-- For `M` charted on the half-space `{x | 0 ≤ f x}`, `f ≠ 0`, the restrictions of the two
orientation sheaves to the interior `M°` of `M` are isomorphic. The restriction of the relative
orientation sheaf is the sheaf of the K-sheaf `K ↦ Hₙ(M, M ∖ K; k)` of compact subsets `K ⊆ M°`,
`n = dim E`; excision along the open inclusion of `M°` identifies it with the orientation K-sheaf
`K ↦ Hₙ(M°, M° ∖ K; k)` of `M°`, whose sheaf is the restriction of the orientation sheaf. -/
def orientationRelBoundarySheafRestrictIso :
    (⟨(f.halfSpaceModelWithCorners hf).interior M,
        (f.halfSpaceModelWithCorners hf).isOpen_interior_of_finiteDimensional M⟩ :
        Opens (TopCat.of M)).sheafRestrict.obj (orientationRelBoundarySheaf k M hf) ≅
      (⟨(f.halfSpaceModelWithCorners hf).interior M,
          (f.halfSpaceModelWithCorners hf).isOpen_interior_of_finiteDimensional M⟩ :
          Opens (TopCat.of M)).sheafRestrict.obj
        (orientationSheaf k M (f.halfSpaceModelWithCorners hf)) :=
  haveI := ChartedSpace.locallyCompactSpace {x : E | 0 ≤ f x} M
  haveI := ChartedSpace.locallyCompactSpace E ((f.halfSpaceModelWithCorners hf).interior M)
  let U : Opens (TopCat.of M) := ⟨(f.halfSpaceModelWithCorners hf).interior M,
    (f.halfSpaceModelWithCorners hf).isOpen_interior_of_finiteDimensional M⟩
  haveI : LocallyCompactSpace ((Opens.toTopCat (TopCat.of M)).obj U) :=
    inferInstanceAs (LocallyCompactSpace ((f.halfSpaceModelWithCorners hf).interior M))
  -- excision: the pullback to `M°` of the local homology K-sheaf of `M` is that of `M°`
  let φ : (TopCat.KSheaf.pullback (Opens.inclusion' U) Subtype.val_injective).obj
        ⟨TauCeti.localHomologyKPresheaf (ModuleCat.of k k) M (Module.finrank ℝ E),
          TauCeti.isKSheaf_localHomologyKPresheaf_halfSpace (ModuleCat.of k k) hf rfl⟩ ≅
      TauCeti.orientationKSheaf (ModuleCat.of k k)
        ((f.halfSpaceModelWithCorners hf).interior M) E :=
    ObjectProperty.isoMk _ (TauCeti.localHomologyKPresheafPullbackIso (ModuleCat.of k k)
      (j := ⟨Subtype.val, continuous_subtypeVal⟩) U.isOpenEmbedding (Module.finrank ℝ E) ≪≫
      eqToIso (TauCeti.orientationKSheaf_obj (ModuleCat.of k k)
        ((f.halfSpaceModelWithCorners hf).interior M) E).symm)
  U.sheafRestrict.mapIso (eqToIso (orientationRelBoundarySheaf_def k M hf)) ≪≫
    (TopCat.Sheaf.sheafEquivKSheafInverseSheafRestrictIso U).app _ ≪≫
    (TopCat.sheafEquivKSheaf (ModuleCat.{w} k)
      (TopCat.of ((f.halfSpaceModelWithCorners hf).interior M))).inverse.mapIso φ ≪≫
    (U.sheafRestrictPushforwardIso _).symm ≪≫
    U.sheafRestrict.mapIso (eqToIso (orientationSheaf_def k M _)).symm

/-- The isomorphism `orientationRelBoundarySheafRestrictIso` unfolds the relative orientation sheaf,
compares its restriction with the sheaf of the pullback of its K-sheaf, applies excision to that
pullback, and identifies the restriction of the orientation sheaf, unfolded by
`orientationSheaf_def`, with the sheaf of the orientation K-sheaf of the interior. -/
theorem orientationRelBoundarySheafRestrictIso_def :
    orientationRelBoundarySheafRestrictIso k M hf =
      haveI := ChartedSpace.locallyCompactSpace {x : E | 0 ≤ f x} M
      haveI := ChartedSpace.locallyCompactSpace E ((f.halfSpaceModelWithCorners hf).interior M)
      let U : Opens (TopCat.of M) := ⟨(f.halfSpaceModelWithCorners hf).interior M,
        (f.halfSpaceModelWithCorners hf).isOpen_interior_of_finiteDimensional M⟩
      haveI : LocallyCompactSpace ((Opens.toTopCat (TopCat.of M)).obj U) :=
        inferInstanceAs (LocallyCompactSpace ((f.halfSpaceModelWithCorners hf).interior M))
      let φ : (TopCat.KSheaf.pullback (Opens.inclusion' U) Subtype.val_injective).obj
            ⟨TauCeti.localHomologyKPresheaf (ModuleCat.of k k) M (Module.finrank ℝ E),
              TauCeti.isKSheaf_localHomologyKPresheaf_halfSpace (ModuleCat.of k k) hf rfl⟩ ≅
          TauCeti.orientationKSheaf (ModuleCat.of k k)
            ((f.halfSpaceModelWithCorners hf).interior M) E :=
        ObjectProperty.isoMk _ (TauCeti.localHomologyKPresheafPullbackIso (ModuleCat.of k k)
          (j := ⟨Subtype.val, continuous_subtypeVal⟩) U.isOpenEmbedding
            (Module.finrank ℝ E) ≪≫
          eqToIso (TauCeti.orientationKSheaf_obj (ModuleCat.of k k)
            ((f.halfSpaceModelWithCorners hf).interior M) E).symm)
      U.sheafRestrict.mapIso (eqToIso (orientationRelBoundarySheaf_def k M hf)) ≪≫
        (TopCat.Sheaf.sheafEquivKSheafInverseSheafRestrictIso U).app _ ≪≫
        (TopCat.sheafEquivKSheaf (ModuleCat.{w} k)
          (TopCat.of ((f.halfSpaceModelWithCorners hf).interior M))).inverse.mapIso φ ≪≫
        (U.sheafRestrictPushforwardIso _).symm ≪≫
        U.sheafRestrict.mapIso (eqToIso (orientationSheaf_def k M _)).symm :=
  (rfl)

/-- At a point outside the interior of `M`, a boundary point, the stalk of the relative orientation
sheaf vanishes: it is the local homology `Hₙ(M, M ∖ {x}; k)`, which vanishes at boundary points. -/
private theorem isZero_stalk_orientationRelBoundarySheaf_of_notMem {x : M}
    (hx : x ∉ (f.halfSpaceModelWithCorners hf).interior M) :
    Limits.IsZero ((orientationRelBoundarySheaf k M hf).presheaf.stalk x) := by
  have := ChartedSpace.locallyCompactSpace {x : E | 0 ≤ f x} M
  have hb : x ∈ (f.halfSpaceModelWithCorners hf).boundary M := by
    rw [← ModelWithCorners.compl_interior]; exact hx
  rw [ContinuousLinearMap.mem_boundary_halfSpaceModelWithCorners_iff] at hb
  rw [orientationRelBoundarySheaf_def, TopCat.Sheaf.presheaf,
    TopCat.sheafEquivKSheaf_inverse_obj_obj]
  exact (TauCeti.isZero_localHomology_singleton_of_mem_source_halfSpace_of_eq_zero
    (ModuleCat.of k k) (chartAt _ x) hf (mem_chart_source _ x) hb _).of_iso
      (TopCat.KSheaf.stalkIso (X := TopCat.of M)
        ⟨_, TauCeti.isKSheaf_localHomologyKPresheaf_halfSpace (ModuleCat.of k k) hf rfl⟩ x)

/-- The counit `j_! j^* 𝔬_rel → 𝔬_rel` of extension by zero along the inclusion `j` of the
interior of `M` is an isomorphism at the relative orientation sheaf `𝔬_rel`, since its stalks
vanish at the boundary points. -/
instance isIso_extendByZeroAdjunction_counit_app_orientationRelBoundarySheaf :
    IsIso (((⟨(f.halfSpaceModelWithCorners hf).interior M,
        (f.halfSpaceModelWithCorners hf).isOpen_interior_of_finiteDimensional M⟩ :
        Opens (TopCat.of M)).extendByZeroAdjunction (ModuleCat.{w} k)).counit.app
      (orientationRelBoundarySheaf k M hf)) :=
  Opens.isIso_extendByZeroAdjunction_counit_app _ fun _ hx ↦
    isZero_stalk_orientationRelBoundarySheaf_of_notMem k M hf hx

/-- For `M` charted on the half-space `{x | 0 ≤ f x}`, `f ≠ 0`, the orientation sheaf of `M`
relative to its boundary is the extension by zero `j_! j^* 𝔬_M` of the restriction of the
orientation sheaf `𝔬_M` to the interior, `j` being the inclusion of the interior. -/
def orientationRelBoundarySheafIso :
    orientationRelBoundarySheaf k M hf ≅
      ((⟨(f.halfSpaceModelWithCorners hf).interior M,
          (f.halfSpaceModelWithCorners hf).isOpen_interior_of_finiteDimensional M⟩ :
          Opens (TopCat.of M)).extendByZero (ModuleCat.{w} k)).obj
        ((⟨(f.halfSpaceModelWithCorners hf).interior M,
            (f.halfSpaceModelWithCorners hf).isOpen_interior_of_finiteDimensional M⟩ :
            Opens (TopCat.of M)).sheafRestrict.obj
          (orientationSheaf k M (f.halfSpaceModelWithCorners hf))) :=
  (@asIso _ _ _ _ ((Opens.extendByZeroAdjunction _ _).counit.app
      (orientationRelBoundarySheaf k M hf))
      (isIso_extendByZeroAdjunction_counit_app_orientationRelBoundarySheaf k M hf)).symm ≪≫
    (Opens.extendByZero _ _).mapIso (orientationRelBoundarySheafRestrictIso k M hf)

/-- The isomorphism `orientationRelBoundarySheafIso` is the inverse of the counit of the
adjunction between extension by zero and restriction, followed by the extension by zero of
`orientationRelBoundarySheafRestrictIso`. -/
theorem orientationRelBoundarySheafIso_def :
    orientationRelBoundarySheafIso k M hf =
      (@asIso _ _ _ _ ((Opens.extendByZeroAdjunction _ _).counit.app
          (orientationRelBoundarySheaf k M hf))
          (isIso_extendByZeroAdjunction_counit_app_orientationRelBoundarySheaf k M hf)).symm ≪≫
        (Opens.extendByZero _ _).mapIso (orientationRelBoundarySheafRestrictIso k M hf) :=
  (rfl)

/-- The inverse of `orientationRelBoundarySheafIso` is the extension by zero of the inverse of
`orientationRelBoundarySheafRestrictIso`, followed by the counit of the adjunction between
extension by zero and restriction. -/
theorem orientationRelBoundarySheafIso_inv :
    (orientationRelBoundarySheafIso k M hf).inv =
      (Opens.extendByZero _ _).map (orientationRelBoundarySheafRestrictIso k M hf).inv ≫
        ((⟨(f.halfSpaceModelWithCorners hf).interior M,
            (f.halfSpaceModelWithCorners hf).isOpen_interior_of_finiteDimensional M⟩ :
            Opens (TopCat.of M)).extendByZeroAdjunction (ModuleCat.{w} k)).counit.app
          (orientationRelBoundarySheaf k M hf) :=
  (rfl)

end ExtensionByZero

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

end SymplecticGeometry

end
