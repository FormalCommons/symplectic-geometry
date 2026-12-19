/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Sheaves.Functors
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.KSheaf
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
and its inclusion is a homeomorphism (`ModelWithCorners.isHomeomorph_inclusion'_interior`). Then
`SymplecticGeometry.orientationSheafIso` identifies `orientationSheaf k M 𝓘(ℝ, E)` with the sheaf of
the orientation K-sheaf of `M` itself. It combines Tau Ceti's comparison of the pushforwards of
sheaves and of K-sheaves along a proper map (`TopCat.Sheaf.pushforwardSheafEquivKSheafFunctorIso`)
with `TauCeti.localHomologyKPresheafPushforwardIso`: the pushforward of the local homology
K-presheaf along a homeomorphism is the local homology K-presheaf of the target, through the
maps of local homology that the homeomorphism induces.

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

universe w v u

namespace TauCeti

variable {A : Type u} [Category.{v} A] [Limits.HasCoproducts.{w} A] [Abelian A] (R : A)
  {X Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]

/-- The pushforward of the local homology K-presheaf `K ↦ Hₖ(X, X ∖ K)` along a homeomorphism
`f : X → Y` is the local homology K-presheaf of `Y`: at a compact `K ⊆ Y`, the map induced by `f`
identifies `Hₖ(X, X ∖ f⁻¹(K))` with `Hₖ(Y, Y ∖ K)`. -/
def localHomologyKPresheafPushforwardIso (f : C(X, Y)) (hf : IsHomeomorph f) (k : ℕ) :
    (TopCat.KPresheaf.pushforward (TopCat.ofHom f) hf.isProperMap).obj
        (localHomologyKPresheaf R X k) ≅
      localHomologyKPresheaf R Y k :=
  NatIso.ofComponents
    (fun K ↦ @asIso _ _ _ _ (localHomologyMap R f (S := f ⁻¹' (K.unop : Set Y)) subset_rfl k) (by
      rw [localHomologyMap_congr R (ContinuousMap.ext fun _ ↦ rfl :
        f = (hf.homeomorph f).toContinuousMap)]
      exact isIso_localHomologyMap_homeomorph R _ _
        (by rw [Homeomorph.preimage_symm]; exact (hf.homeomorph f).image_preimage _ |>.subset) k))
    fun _ ↦ (localHomologyRestriction_comp_localHomologyMap R f _ _ k).trans
      (localHomologyMap_comp_localHomologyRestriction R f _ _ k).symm

@[simp]
lemma localHomologyKPresheafPushforwardIso_hom_app (f : C(X, Y)) (hf : IsHomeomorph f) (k : ℕ)
    (K : (Compacts (TopCat.of Y))ᵒᵖ) :
    (localHomologyKPresheafPushforwardIso R f hf k).hom.app K =
      localHomologyMap R f (S := f ⁻¹' (K.unop : Set Y)) subset_rfl k :=
  (rfl)

end TauCeti

namespace ModelWithCorners

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M) [TopologicalSpace M] [ChartedSpace H M]
  [BoundarylessManifold I M]

/-- For a manifold `M` without boundary, the inclusion of the interior into `M` is a
homeomorphism: the interior is all of `M`. -/
theorem isHomeomorph_inclusion'_interior :
    IsHomeomorph (Opens.inclusion' (X := TopCat.of M)
      ⟨I.interior M, I.isOpen_interior_of_finiteDimensional M⟩) :=
  isHomeomorph_iff_isEmbedding_surjective.2 ⟨Topology.IsEmbedding.subtypeVal, fun x ↦
    ⟨⟨x, Set.eq_univ_iff_forall.1 (I.interior_eq_univ (M := M)) x⟩, rfl⟩⟩

end ModelWithCorners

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
  let hj := 𝓘(ℝ, E).isHomeomorph_inclusion'_interior M
  let eM := TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of M)
  let eU := TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of (𝓘(ℝ, E).interior M))
  let oU := TauCeti.orientationKSheaf (ModuleCat.of k k) (𝓘(ℝ, E).interior M) E
  let φ : ((TopCat.KSheaf.pushforward (Opens.inclusion' U) hj.isProperMap).obj oU).obj ≅
      (TauCeti.orientationKSheaf (ModuleCat.of k k) M E).obj :=
    eqToIso (congrArg (TopCat.KPresheaf.pushforward _ hj.isProperMap).obj
        (TauCeti.orientationKSheaf_obj _ _ E)) ≪≫
      TauCeti.localHomologyKPresheafPushforwardIso (ModuleCat.of k k) _ hj (Module.finrank ℝ E) ≪≫
      eqToIso (TauCeti.orientationKSheaf_obj _ M E).symm
  eM.unitIso.app _ ≪≫ eM.inverse.mapIso
    ((TopCat.Sheaf.pushforwardSheafEquivKSheafFunctorIso (Opens.inclusion' U)
        hj.isProperMap).app (eU.inverse.obj oU) ≪≫
      (TopCat.KSheaf.pushforward _ hj.isProperMap).mapIso (eU.counitIso.app oU) ≪≫
      ObjectProperty.isoMk _ φ)

end Boundaryless

end SymplecticGeometry

end
