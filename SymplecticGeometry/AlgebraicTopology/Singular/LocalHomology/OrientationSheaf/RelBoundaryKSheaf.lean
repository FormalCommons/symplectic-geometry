/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.KSheaf
public import SymplecticGeometry.Geometry.Manifold.IsManifold.InteriorBoundary
public import SymplecticGeometry.Geometry.Manifold.Instances.FunctionalHalfSpace
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.HalfSpace
public import TauCeti.Geometry.Manifold.Boundary.Interior
public import TauCeti.Topology.Sets.Opens.SubtypeVal
public import TauCeti.Topology.Sheaves.KSheaf.Pullback

/-!
# The local homology K-sheaf of a manifold with boundary

Let `M` be a Hausdorff space charted on the closed half-space `{x | 0 ≤ f x}` of a
finite-dimensional real normed space `E`, for a nonzero continuous linear functional `f`, and
`n = dim E`. This file names the K-sheaf `K ↦ Hₙ(M, M ∖ K; k)` of local homology along the compact
sets of `M`, `SymplecticGeometry.orientationRelBoundaryKSheaf`, which is a K-sheaf by Tau Ceti
(`TauCeti.isKSheaf_localHomologyKPresheaf_halfSpace`). Its sheaf is the orientation sheaf of `M`
relative to its boundary, `SymplecticGeometry.orientationRelBoundarySheaf`.

On the interior `M°`, a manifold without boundary modelled on `E`, excision along the open
inclusion `M° → M` identifies the pullback of this K-sheaf with Tau Ceti's orientation K-sheaf
`TauCeti.orientationKSheaf` of `M°`: this is
`SymplecticGeometry.orientationRelBoundaryKSheafPullbackIso`, the case of the open inclusion
`M° → M` of `TauCeti.localHomologyKSheafPullbackIso`, as `TauCeti.orientationKSheafPullbackIso` is
for open embeddings of manifolds without boundary. Its component at a compact `K ⊆ M°`, followed
by the map `Hₙ(M°, M° ∖ K; k) → Hₙ(M, M ∖ K; k)` that the inclusion induces, is the identity
(`SymplecticGeometry.orientationRelBoundaryKSheafPullbackIso_hom_hom_app_comp_localHomologyMap`).

For a homeomorphism `φ : M → N` onto another such space, the maps of local homology that `φ`
induces (`TauCeti.localHomologyKPresheafPushforwardIso`) identify the pushforward along `φ` of
this K-sheaf of `M` with that of `N`: this is
`SymplecticGeometry.orientationRelBoundaryKSheafPushforwardIso`, as
`TauCeti.orientationKSheafPushforwardIso` is for manifolds without boundary, and
`SymplecticGeometry.orientationRelBoundaryKSheafPushforwardIso_hom_hom` gives its underlying
morphism of K-presheaves.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition A.6.2
  (the orientation sheaf).
-/

public section

noncomputable section

open CategoryTheory TopologicalSpace

universe w

namespace SymplecticGeometry

variable (k : Type w) [Ring k] (M : Type w) [TopologicalSpace M] [T2Space M]
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {f : StrongDual ℝ E} [ChartedSpace {x : E | 0 ≤ f x} M] (hf : f ≠ 0)

/-- The K-sheaf `K ↦ Hₙ(M, M ∖ K; k)` of local homology along the compact sets `K ⊆ M`,
`n = dim E`, for `M` charted on the half-space `{x | 0 ≤ f x}` with `f ≠ 0`: Tau Ceti's local
homology K-presheaf, which is a K-sheaf by `TauCeti.isKSheaf_localHomologyKPresheaf_halfSpace`. -/
@[expose] def orientationRelBoundaryKSheaf : TopCat.KSheaf (ModuleCat.{w} k) (TopCat.of M) :=
  ⟨TauCeti.localHomologyKPresheaf (ModuleCat.of k k) M (Module.finrank ℝ E),
    TauCeti.isKSheaf_localHomologyKPresheaf_halfSpace (ModuleCat.of k k) hf rfl⟩

/-- The K-presheaf underlying `orientationRelBoundaryKSheaf` is the local homology K-presheaf in
the dimension. -/
theorem orientationRelBoundaryKSheaf_obj :
    (orientationRelBoundaryKSheaf k M hf).obj =
      TauCeti.localHomologyKPresheaf (ModuleCat.of k k) M (Module.finrank ℝ E) :=
  (rfl)

/-- **Excision for the relative orientation K-sheaf.** For `M` charted on the half-space
`{x | 0 ≤ f x}`, `f ≠ 0`, the pullback to the interior `M°` of the K-sheaf
`K ↦ Hₙ(M, M ∖ K; k)` of `M`, `n = dim E`, is the orientation K-sheaf `K ↦ Hₙ(M°, M° ∖ K; k)`
of `M°`: it is `TauCeti.localHomologyKSheafPullbackIso` for the open inclusion `M° → M`, read
through `orientationRelBoundaryKSheaf_obj` and `TauCeti.orientationKSheaf_obj`. -/
def orientationRelBoundaryKSheafPullbackIso :
    haveI := ChartedSpace.locallyCompactSpace E ((f.halfSpaceModelWithCorners hf).interior M)
    (TopCat.KSheaf.pullback
        (TopCat.ofHom ((f.halfSpaceModelWithCorners hf).interiorOpens M).subtypeVal)
        Subtype.val_injective).obj (orientationRelBoundaryKSheaf k M hf) ≅
      TauCeti.orientationKSheaf (ModuleCat.of k k)
        ((f.halfSpaceModelWithCorners hf).interior M) E :=
  haveI := ChartedSpace.locallyCompactSpace E ((f.halfSpaceModelWithCorners hf).interior M)
  TauCeti.localHomologyKSheafPullbackIso (ModuleCat.of k k)
    (j := ContinuousMap.subtypeVal ((f.halfSpaceModelWithCorners hf).interior M))
    ((f.halfSpaceModelWithCorners hf).interiorOpens M : Opens M).isOpenEmbedding'
    (Module.finrank ℝ E) (orientationRelBoundaryKSheaf_obj k M hf)
    (TauCeti.orientationKSheaf_obj (ModuleCat.of k k)
      ((f.halfSpaceModelWithCorners hf).interior M) E)

/-- The component at a compact `K ⊆ M°` of `orientationRelBoundaryKSheafPullbackIso` is that of
`TauCeti.localHomologyKPresheafPullbackIso`, followed by the identification
`TauCeti.orientationKSheaf_obj` of the local homology K-presheaf of `M°` with the orientation
K-sheaf. -/
theorem orientationRelBoundaryKSheafPullbackIso_hom_hom_app
    (K : (Compacts (TopCat.of ((f.halfSpaceModelWithCorners hf).interior M)))ᵒᵖ) :
    haveI := ChartedSpace.locallyCompactSpace E ((f.halfSpaceModelWithCorners hf).interior M)
    (orientationRelBoundaryKSheafPullbackIso k M hf).hom.hom.app K =
      (TauCeti.localHomologyKPresheafPullbackIso (ModuleCat.of k k)
          (j := ContinuousMap.subtypeVal _)
          ((f.halfSpaceModelWithCorners hf).interiorOpens M : Opens M).isOpenEmbedding'
          (Module.finrank ℝ E)).hom.app K ≫
        (eqToHom (TauCeti.orientationKSheaf_obj (ModuleCat.of k k)
          ((f.halfSpaceModelWithCorners hf).interior M) E).symm).app K := by
  have := ChartedSpace.locallyCompactSpace E ((f.halfSpaceModelWithCorners hf).interior M)
  refine (TauCeti.localHomologyKSheafPullbackIso_hom_hom_app (ModuleCat.of k k)
    (j := ContinuousMap.subtypeVal ((f.halfSpaceModelWithCorners hf).interior M))
    ((f.halfSpaceModelWithCorners hf).interiorOpens M : Opens M).isOpenEmbedding'
    (Module.finrank ℝ E) (orientationRelBoundaryKSheaf_obj k M hf)
    (TauCeti.orientationKSheaf_obj (ModuleCat.of k k)
      ((f.halfSpaceModelWithCorners hf).interior M) E) K).trans ?_
  rw [eqToHom_app]
  -- `erw`: the first `eqToHom` is between two ways of writing the value at `K` of the pullback
  -- of the local homology K-presheaf of `M`, which agree only by unfolding
  -- `orientationRelBoundaryKSheaf`
  erw [eqToHom_refl, Category.id_comp]

/-- For a compact `K ⊆ M°` with image `T` in `M`, the component at `K` of
`orientationRelBoundaryKSheafPullbackIso`, followed by the identification
`TauCeti.orientationKSheaf_obj` and the map `Hₙ(M°, M° ∖ K; k) → Hₙ(M, M ∖ T; k)` induced by the
inclusion `M° → M`, is the identity of `Hₙ(M, M ∖ T; k)`, written as an `eqToHom` from the value
of the pulled-back K-sheaf at `K`. -/
theorem orientationRelBoundaryKSheafPullbackIso_hom_hom_app_comp_localHomologyMap
    (K : (Compacts (TopCat.of ((f.halfSpaceModelWithCorners hf).interior M)))ᵒᵖ) {T : Set M}
    (hT : Subtype.val '' (K.unop : Set ((f.halfSpaceModelWithCorners hf).interior M)) = T) :
    haveI := ChartedSpace.locallyCompactSpace E ((f.halfSpaceModelWithCorners hf).interior M)
    (orientationRelBoundaryKSheafPullbackIso k M hf).hom.hom.app K ≫
        eqToHom (congrArg (fun P ↦ P.obj K) (TauCeti.orientationKSheaf_obj (ModuleCat.of k k)
          ((f.halfSpaceModelWithCorners hf).interior M) E)) ≫
        TauCeti.localHomologyMap (ModuleCat.of k k)
          (ContinuousMap.subtypeVal ((f.halfSpaceModelWithCorners hf).interior M))
          (S := (K.unop : Set ((f.halfSpaceModelWithCorners hf).interior M))) (T := T)
          (hT ▸ (Subtype.val_injective.preimage_image _).subset) (Module.finrank ℝ E) =
      eqToHom (by subst hT; rfl) :=
  haveI := ChartedSpace.locallyCompactSpace E ((f.halfSpaceModelWithCorners hf).interior M)
  TauCeti.localHomologyKSheafPullbackIso_hom_hom_app_comp_localHomologyMap (ModuleCat.of k k)
    (j := ContinuousMap.subtypeVal ((f.halfSpaceModelWithCorners hf).interior M))
    ((f.halfSpaceModelWithCorners hf).interiorOpens M : Opens M).isOpenEmbedding'
    (Module.finrank ℝ E) (orientationRelBoundaryKSheaf_obj k M hf)
    (TauCeti.orientationKSheaf_obj (ModuleCat.of k k)
      ((f.halfSpaceModelWithCorners hf).interior M) E) K hT

variable {M} {N : Type w} [TopologicalSpace N] [T2Space N] [ChartedSpace {x : E | 0 ≤ f x} N]

/-- For a homeomorphism `φ : M → N` of Hausdorff spaces charted on the half-space
`{x | 0 ≤ f x}`, `f ≠ 0`, the pushforward along `φ` of the K-sheaf `K ↦ Hₙ(M, M ∖ K; k)`,
`n = dim E`, is the K-sheaf `K ↦ Hₙ(N, N ∖ K; k)`: at a compact `K ⊆ N` it is the map
`Hₙ(M, M ∖ φ⁻¹(K); k) → Hₙ(N, N ∖ K; k)` that `φ` induces. -/
def orientationRelBoundaryKSheafPushforwardIso (φ : C(M, N)) (hφ : IsHomeomorph φ) :
    haveI := ChartedSpace.locallyCompactSpace {x : E | 0 ≤ f x} N
    (TopCat.KSheaf.pushforward (TopCat.ofHom φ) hφ.isProperMap).obj
        (orientationRelBoundaryKSheaf k M hf) ≅
      orientationRelBoundaryKSheaf k N hf :=
  haveI := ChartedSpace.locallyCompactSpace {x : E | 0 ≤ f x} N
  ObjectProperty.isoMk _
    (TauCeti.localHomologyKPresheafPushforwardIso (ModuleCat.of k k) φ hφ (Module.finrank ℝ E))

/-- The morphism of K-presheaves underlying `orientationRelBoundaryKSheafPushforwardIso` is
`TauCeti.localHomologyKPresheafPushforwardIso` in the dimension of `E`. -/
theorem orientationRelBoundaryKSheafPushforwardIso_hom_hom (φ : C(M, N)) (hφ : IsHomeomorph φ) :
    haveI := ChartedSpace.locallyCompactSpace {x : E | 0 ≤ f x} N
    (orientationRelBoundaryKSheafPushforwardIso k hf φ hφ).hom.hom =
      (TauCeti.localHomologyKPresheafPushforwardIso (ModuleCat.of k k) φ hφ
        (Module.finrank ℝ E)).hom :=
  (rfl)

end SymplecticGeometry

end
