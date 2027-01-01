/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Boundary.OrientationSheaf
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Equivariant
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.RelativeCone.Interior.Homeomorph
public import SymplecticGeometry.Topology.Sheaves.Equivariant.OfMono

/-!
# The isomorphism of the orientation sheaf with the relative cone sheaf is equivariant

Let `M` be a Hausdorff `(n + 1)`-manifold with boundary, charted on `EuclideanHalfSpace (n + 1)`,
`k` a ring, and `I` a model of `M` on a space `E` of dimension `n + 1` that gives `M` the
interior of `𝓡∂ (n + 1)`, as in `Boundary/OrientationSheaf`. Let a group `G` act on `M` by
homeomorphisms through `ρ : G →* (M ≃ₜ M)`.

Transporting the structure `SymplecticGeometry.orientationSheafEquivariantStructure` of the
orientation sheaf along the comparison isomorphism
`SymplecticGeometry.orientationSheafRelativeConeIso` with `EquivariantStructure.ofIso` gives a
`G`-equivariant structure
`SymplecticGeometry.relativeConeHomologyZeroSheafBoundaryEquivariantStructure` on the cohomology
sheaf `relativeConeHomologyZeroSheaf (ModuleCat.of k k)` of the relative cone at `N = ∂M`. The
comparison isomorphism, in both directions, is equivariant for it
(`SymplecticGeometry.isHom_relativeConeHomologyZeroSheafToOrientationSheaf_boundary`,
`SymplecticGeometry.isHom_orientationSheafRelativeConeIso_hom`), and it is the only structure
with this property
(`SymplecticGeometry.eq_relativeConeHomologyZeroSheafBoundaryEquivariantStructure_of_isHom`).

Every homeomorphism of `M` maps `∂M` onto `∂M`
(`Homeomorph.mapsTo_boundary`), so it transports the cone sheaf at `∂M`
to itself by `SymplecticGeometry.relativeConeHomologyZeroSheafPushforwardIsoOfHomeomorph`. The
isomorphism of `g` of the structure is this transport along `ρ g`
(`relativeConeHomologyZeroSheafBoundaryEquivariantStructure_iso_hom_eq_pushforwardIsoOfHomeomorph`):
followed by the comparison map, a monomorphism, both are the pushforward of the comparison map
followed by the isomorphism of `g` of the orientation sheaf, for the first since the comparison
map is equivariant, for the second by
`SymplecticGeometry.relativeConeHomologyZeroSheafToOrientationSheaf_naturality_homeomorph`. In
particular the structure does not depend on the model `I`. On components at compact sets, the
isomorphism of `g` is therefore the map on `H⁰` of the relative cones induced by `ρ g`
(`relativeConeHomologyZeroSheafBoundaryEquivariantStructure_iso_hom_app_kRestrict`).

The proofs follow those of `SymplecticGeometry.orientationRelBoundarySheafEquivariantStructure`
and its lemmas in `OrientationSheaf/RelBoundaryEquivariant`, for the relative orientation sheaf.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition A.6.2
  and Appendix A on equivariant sheaves.
-/

public section

noncomputable section

open CategoryTheory Opposite TopologicalSpace Set TauCeti
open TopCat (actionHom)
open scoped Manifold

universe w

/-- A homeomorphism of a space charted with corners on a finite-dimensional space maps the
boundary into itself. -/
theorem Homeomorph.mapsTo_boundary {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E H : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E] [TopologicalSpace H]
    (I : ModelWithCorners 𝕜 E H) {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
    (φ : N ≃ₜ N) : MapsTo φ (I.boundary N) (I.boundary N) :=
  φ.isLocalHomeomorph.mapsTo_modelWithCorners_boundary I I rfl

namespace SymplecticGeometry

variable {n : ℕ} {M : Type w} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
  (k : Type w) [Ring k] {G : Type*} [Group G] (ρ : G →* (M ≃ₜ M))

/-- **The equivariant structure of the relative cone sheaf at `N = ∂M`.** For a Hausdorff
`(n + 1)`-manifold with boundary `M`, a model `I` of `M` on a space of dimension `n + 1` that
gives `M` the interior of `𝓡∂ (n + 1)`, and an action `ρ` of a group `G` on `M` by
homeomorphisms, the `G`-equivariant structure on the cohomology sheaf of the relative cone at
`N = ∂M` transported from the structure `orientationSheafEquivariantStructure` of the orientation
sheaf along the isomorphism `orientationSheafRelativeConeIso`. It does not depend on `I`: its
isomorphism of `g` is the transport along `ρ g`
(`relativeConeHomologyZeroSheafBoundaryEquivariantStructure_iso_hom_eq_pushforwardIsoOfHomeomorph`).
-/
def relativeConeHomologyZeroSheafBoundaryEquivariantStructure (hE : Module.finrank ℝ E = n + 1)
    (hI : I.interiorOpens M = (𝓡∂ (n + 1)).interiorOpens M) :
    EquivariantStructure (Y := TopCat.of M) ρ
      (relativeConeHomologyZeroSheaf (ModuleCat.of k k)
        (isTameBoundarySubset_boundary (n := n) M)) :=
  (orientationSheafEquivariantStructure k I ρ).ofIso (orientationSheafRelativeConeIso k hE hI).symm

/-- `relativeConeHomologyZeroSheafBoundaryEquivariantStructure` is the structure
`orientationSheafEquivariantStructure` transported along the inverse of
`orientationSheafRelativeConeIso`. -/
theorem relativeConeHomologyZeroSheafBoundaryEquivariantStructure_def
    (hE : Module.finrank ℝ E = n + 1) (hI : I.interiorOpens M = (𝓡∂ (n + 1)).interiorOpens M) :
    relativeConeHomologyZeroSheafBoundaryEquivariantStructure k ρ hE hI =
      (orientationSheafEquivariantStructure k I ρ).ofIso
        (orientationSheafRelativeConeIso k hE hI).symm :=
  (rfl)

/-- The comparison map `relativeConeHomologyZeroSheafToOrientationSheaf` at `N = ∂M` is
equivariant, from the structure `relativeConeHomologyZeroSheafBoundaryEquivariantStructure` to
the structure `orientationSheafEquivariantStructure`. -/
theorem isHom_relativeConeHomologyZeroSheafToOrientationSheaf_boundary
    (hE : Module.finrank ℝ E = n + 1) (hI : I.interiorOpens M = (𝓡∂ (n + 1)).interiorOpens M) :
    EquivariantStructure.IsHom (relativeConeHomologyZeroSheafBoundaryEquivariantStructure k ρ hE hI)
      (orientationSheafEquivariantStructure k I ρ)
      (relativeConeHomologyZeroSheafToOrientationSheaf k hE
        ((isTameBoundarySubset_boundary (n := n) M).subset_boundary_of_interiorOpens_eq hI)
        (isTameBoundarySubset_boundary (n := n) M)) := by
  rw [← orientationSheafRelativeConeIso_inv k hE hI, ← Iso.symm_hom]
  exact EquivariantStructure.isHom_ofIso _ _

/-- **The isomorphism `orientationSheafRelativeConeIso` is equivariant**, from the structure
`orientationSheafEquivariantStructure` of the orientation sheaf to the structure
`relativeConeHomologyZeroSheafBoundaryEquivariantStructure` of the relative cone sheaf at
`N = ∂M`. -/
theorem isHom_orientationSheafRelativeConeIso_hom (hE : Module.finrank ℝ E = n + 1)
    (hI : I.interiorOpens M = (𝓡∂ (n + 1)).interiorOpens M) :
    EquivariantStructure.IsHom (orientationSheafEquivariantStructure k I ρ)
      (relativeConeHomologyZeroSheafBoundaryEquivariantStructure k ρ hE hI)
      (orientationSheafRelativeConeIso k hE hI).hom :=
  (EquivariantStructure.isHom_ofIso (orientationSheafEquivariantStructure k I ρ)
    (orientationSheafRelativeConeIso k hE hI).symm).inv

/-- A `G`-equivariant structure on the relative cone sheaf at `N = ∂M` for which the comparison
map `relativeConeHomologyZeroSheafToOrientationSheaf` is equivariant, to the structure
`orientationSheafEquivariantStructure`, is the structure
`relativeConeHomologyZeroSheafBoundaryEquivariantStructure`. -/
theorem eq_relativeConeHomologyZeroSheafBoundaryEquivariantStructure_of_isHom
    (hE : Module.finrank ℝ E = n + 1) (hI : I.interiorOpens M = (𝓡∂ (n + 1)).interiorOpens M)
    {e : EquivariantStructure (Y := TopCat.of M) ρ
      (relativeConeHomologyZeroSheaf (ModuleCat.of k k)
        (isTameBoundarySubset_boundary (n := n) M))}
    (h : EquivariantStructure.IsHom e (orientationSheafEquivariantStructure k I ρ)
      (relativeConeHomologyZeroSheafToOrientationSheaf k hE
        ((isTameBoundarySubset_boundary (n := n) M).subset_boundary_of_interiorOpens_eq hI)
        (isTameBoundarySubset_boundary (n := n) M))) :
    e = relativeConeHomologyZeroSheafBoundaryEquivariantStructure k ρ hE hI := by
  rw [← orientationSheafRelativeConeIso_inv k hE hI, ← Iso.symm_hom] at h
  exact EquivariantStructure.eq_ofIso_of_isHom _ _ h

/-- **The equivariant structure of the relative cone sheaf at `N = ∂M` is the transport along the
action.** The isomorphism of `g` of `relativeConeHomologyZeroSheafBoundaryEquivariantStructure` is
the transport `relativeConeHomologyZeroSheafPushforwardIsoOfHomeomorph` of the relative cone sheaf
at `∂M` along the homeomorphism `ρ g`, which maps `∂M` onto `∂M`. -/
theorem
relativeConeHomologyZeroSheafBoundaryEquivariantStructure_iso_hom_eq_pushforwardIsoOfHomeomorph
    (hE : Module.finrank ℝ E = n + 1) (hI : I.interiorOpens M = (𝓡∂ (n + 1)).interiorOpens M)
    (g : G) :
    ((relativeConeHomologyZeroSheafBoundaryEquivariantStructure k ρ hE hI).iso g).hom =
      (relativeConeHomologyZeroSheafPushforwardIsoOfHomeomorph (ModuleCat.of k k) (ρ g)
        (isTameBoundarySubset_boundary (n := n) M) (isTameBoundarySubset_boundary (n := n) M)
        ((ρ g).mapsTo_boundary (𝓡∂ (n + 1)))
        ((ρ g).symm.mapsTo_boundary (𝓡∂ (n + 1)))).hom.hom := by
  -- both sides followed by the comparison map, an isomorphism, are the pushforward of the
  -- comparison map followed by the isomorphism of `g` of the orientation sheaf, by
  -- `isHom_relativeConeHomologyZeroSheafToOrientationSheaf_boundary` and
  -- `relativeConeHomologyZeroSheafToOrientationSheaf_naturality_homeomorph`
  have := isIso_relativeConeHomologyZeroSheafToOrientationSheaf_boundary k hE hI
  have := (TopCat.Sheaf.forget _ _).map_isIso (relativeConeHomologyZeroSheafToOrientationSheaf k hE
    ((isTameBoundarySubset_boundary (n := n) M).subset_boundary_of_interiorOpens_eq hI)
    (isTameBoundarySubset_boundary (n := n) M))
  refine (cancel_mono (relativeConeHomologyZeroSheafToOrientationSheaf k hE
    ((isTameBoundarySubset_boundary (n := n) M).subset_boundary_of_interiorOpens_eq hI)
    (isTameBoundarySubset_boundary (n := n) M)).hom).1 ?_
  rw [← (isHom_relativeConeHomologyZeroSheafToOrientationSheaf_boundary k ρ hE hI).comm g,
    orientationSheafEquivariantStructure_iso_hom]
  have h := relativeConeHomologyZeroSheafToOrientationSheaf_naturality_homeomorph k hE hE
    ((isTameBoundarySubset_boundary (n := n) M).subset_boundary_of_interiorOpens_eq hI)
    ((isTameBoundarySubset_boundary (n := n) M).subset_boundary_of_interiorOpens_eq hI)
    (isTameBoundarySubset_boundary (n := n) M) (isTameBoundarySubset_boundary (n := n) M) (ρ g)
    ((ρ g).mapsTo_boundary (𝓡∂ (n + 1)))
    ((ρ g).symm.mapsTo_boundary (𝓡∂ (n + 1)))
  rw [
orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph_eq_orientationSheafPushforwardIsoOfHomeomorph]
    at h
  -- `exact`: the pushforward of a morphism of sheaves is that of presheaves, and the sources of
  -- the composites are the pushforwards of sheaves and of presheaves, which agree by definition
  -- but not syntactically, so `rw` cannot match them
  exact (congrArg InducedCategory.Hom.hom h).symm

/-- **The action of the equivariant structure of the relative cone sheaf at `N = ∂M` on
components at compact sets.** For `g : G`, an open `U ⊆ M`, a compact `K ⊆ U` and a compact
`L ⊆ (ρ g)⁻¹(U)` that contains `(ρ g)⁻¹(K)`, such as `(ρ g)⁻¹(K)` itself, the isomorphism of `g`
of `relativeConeHomologyZeroSheafBoundaryEquivariantStructure` over `U`, which maps sections over
`(ρ g)⁻¹(U)` to sections over `U`, followed by the component at `K`, is the component at `L`,
restricted to `(ρ g)⁻¹(K)`, followed by the map on `H⁰` of the relative cones of `(M, ∂M)` from
`(ρ g)⁻¹(K)` to `K` that `ρ g` induces. The sections are read as sections of the presheaves of
the K-sheaves by `relativeConeHomologyZeroSheaf_presheaf`, and the values of the K-sheaves as
cohomology of the cones by `relativeConeHomologyZeroKSheaf_obj`. -/
@[reassoc]
theorem relativeConeHomologyZeroSheafBoundaryEquivariantStructure_iso_hom_app_kRestrict
    (hE : Module.finrank ℝ E = n + 1) (hI : I.interiorOpens M = (𝓡∂ (n + 1)).interiorOpens M)
    (g : G) (U : Opens M) (K : Compacts M) (hK : (K : Set M) ⊆ U) (L : Compacts M)
    (hL : (L : Set M) ⊆ (Opens.map (actionHom (Y := TopCat.of M) ρ g)).obj U)
    (hKL : Compacts.properPreimage (ρ g).isProperMap K ≤ L) :
    ((relativeConeHomologyZeroSheafBoundaryEquivariantStructure k ρ hE hI).iso g).hom.app
          (op U) ≫
        eqToHom (congrArg (fun P ↦ P.obj (op U))
          (relativeConeHomologyZeroSheaf_presheaf (ModuleCat.of k k)
            (isTameBoundarySubset_boundary (n := n) M))) ≫
        (relativeConeHomologyZeroKSheaf (ModuleCat.of k k)
          (isTameBoundarySubset_boundary (n := n) M)).obj.kRestrict U K hK ≫
        eqToHom (congrArg (fun P ↦ P.obj (op K))
          (relativeConeHomologyZeroKSheaf_obj (ModuleCat.of k k)
            (isTameBoundarySubset_boundary (n := n) M))) =
      eqToHom (TopCat.Sheaf.pushforward_obj_obj_obj (actionHom (Y := TopCat.of M) ρ g)
          (relativeConeHomologyZeroSheaf (ModuleCat.of k k)
            (isTameBoundarySubset_boundary (n := n) M)) U) ≫
        eqToHom (congrArg
          (fun P ↦ P.obj (op ((Opens.map (actionHom (Y := TopCat.of M) ρ g)).obj U)))
          (relativeConeHomologyZeroSheaf_presheaf (ModuleCat.of k k)
            (isTameBoundarySubset_boundary (n := n) M))) ≫
        (relativeConeHomologyZeroKSheaf (ModuleCat.of k k)
          (isTameBoundarySubset_boundary (n := n) M)).obj.kRestrict _ L hL ≫
        eqToHom (congrArg (fun P ↦ P.obj (op L))
          (relativeConeHomologyZeroKSheaf_obj (ModuleCat.of k k)
            (isTameBoundarySubset_boundary (n := n) M))) ≫
        HomologicalComplex.homologyMap
          ((relativeConeKPresheafOf (ModuleCat.of k k) ((𝓡∂ (n + 1)).boundary M)
            (Compacts.coeOrderHom (TopCat.of M)) (n + 1)).map (homOfLE hKL).op) 0 ≫
        HomologicalComplex.homologyMap
          ((relativeConeKPresheafOfPushforwardIsoOfHomeomorph (ModuleCat.of k k) (n + 1) (ρ g)
            ((ρ g).mapsTo_boundary (𝓡∂ (n + 1)))
            ((ρ g).symm.mapsTo_boundary (𝓡∂ (n + 1)))).hom.app (op K)) 0 := by
  exact (eq_whisker (NatTrans.congr_app
    (relativeConeHomologyZeroSheafBoundaryEquivariantStructure_iso_hom_eq_pushforwardIsoOfHomeomorph
      k ρ hE hI g) (op U)) _).trans
    (relativeConeHomologyZeroSheafPushforwardIsoOfHomeomorph_hom_app_kRestrict _ (ρ g) _ _ _ _ U
      K hK L hL hKL)

end SymplecticGeometry

end
