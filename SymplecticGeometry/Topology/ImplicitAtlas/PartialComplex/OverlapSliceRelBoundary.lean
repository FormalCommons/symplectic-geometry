/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.PartialComplex.OverlapSliceOrientation
public import SymplecticGeometry.Topology.ImplicitAtlas.VirtualOrientationBoundary
public import SymplecticGeometry.Geometry.Manifold.IsManifold.InteriorBoundary
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.ExtensionByZero
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.RelBoundaryEquivariant
public import SymplecticGeometry.Topology.Sheaves.Pullback.ExtensionByZero
public import SymplecticGeometry.Topology.Sheaves.Equivariant.ExtensionByZero
public import SymplecticGeometry.Topology.Sheaves.Restrict.ExtensionByZero
import SymplecticGeometry.Topology.Sheaves.Pullback.Ihom.Basic

/-!
# The zeros above `V_I ∩ V_J` off the boundary, and the relative orientation sheaf of `Y_IJ`

Let `𝒜` be an implicit atlas with boundary `∂X = bd` on `X`, and `I ⊆ J`. As in
`PartialComplex/OverlapSliceOrientation.lean`, write `L` for the preimage in `Z_J` of the open
`footprintInter J I` of `V_J`, `Y_IJ = regLocusSlice h` for the slice of `X_J^reg` over
`X_I^reg`, charted as the slice of the normal coordinate `s_(J∖I)`
(`isNormalCoordinate_regLocusSlice`), `c = regZeroSetOverlapSliceMap h : L → Y_IJ` for the
inclusion, and `φ = regZeroSetOverlapFootprint h : L → W` for the footprint map to
`W = V_I ⊓ V_J`.

## Main definitions and results

* `TauCeti.ImplicitAtlasWithBoundary.regZeroSetOverlapInteriorOpens I J`: the open `L°` of `L` made
  of the points whose footprint in `X` is off `∂X` (`mem_regZeroSetOverlapInteriorOpens`), the
  preimage of the open `V_J ∖ ∂X` of `V_J` (`footprintInteriorOpens`).
* `TauCeti.ImplicitAtlasWithBoundary.map_regZeroSetOverlapSliceMap_interiorOpens`: `L°` is the
  preimage under `c` of the manifold interior of `Y_IJ`.
* `TauCeti.ImplicitAtlasWithBoundary.map_regZeroSetOverlapFootprint_baseInteriorOpens`: `L°` is
  the preimage under `φ` of the trace on `W` of the interior `X ∖ ∂X` (`baseInteriorOpens`).
* `TauCeti.ImplicitAtlasWithBoundary.regZeroSetOverlapInteriorOpens_eq_top`: where
  `dim X_I^reg = regLocusDim I` is `0`, `L° = L`, as `Y_IJ` then has no boundary.
* `TauCeti.ImplicitAtlasWithBoundary.regZeroSetOverlapSliceRelBoundaryIso k h hf`: where
  `f = halfSpaceFunctionalOrZero (regLocusDim I)` is nonzero, the isomorphism from the twisted
  pullback `Hom(k ⊗ o(E_I), c^* o_(Y_IJ rel ∂Y_IJ))` of the orientation sheaf of `Y_IJ` relative to
  its boundary (`SymplecticGeometry.orientationRelBoundarySheaf`) to the extension by zero from
  `L°` of the restriction of `𝓞_IJ = regZeroSetOverlapSliceOrientationSheaf k h`. It composes
  `SymplecticGeometry.orientationRelBoundarySheafIso`, the commutation of extension by zero with
  the pullback along `c` (`TopCat.Sheaf.pullbackExtendByZeroRestrictIso`) and with the twist
  (`TopologicalSpace.Opens.sheafComposeExtendByZeroRestrictIso`), and the equality of
  `c⁻¹(interior Y_IJ)` with `L°`. Its composite with the counit of `L°`
  (`regZeroSetOverlapSliceRelBoundaryIso_hom_comp_counit`) and its value on stalks
  (`stalkPullbackIso_inv_extendByZeroRestrictStalkIso_regZeroSetOverlapSliceRelBoundaryIso_apply`)
  are the twisted pullback of `SymplecticGeometry.orientationRelBoundarySheafToOrientationSheaf`.
* `TauCeti.ImplicitAtlasWithBoundary.isHom_regZeroSetOverlapSliceRelBoundaryIso_hom`: this
  isomorphism is `Γ_J`-equivariant, from the twisted pullback of
  `SymplecticGeometry.orientationRelBoundarySheafEquivariantStructure` to the structure
  `SymplecticGeometry.EquivariantStructure.extendByZeroRestrict` on `j_! j^* 𝓞_IJ`. Its composite
  with the counit of `L°`, an equivariant monomorphism, is the twisted pullback of an equivariant
  morphism (`SymplecticGeometry.isHom_orientationRelBoundarySheafToOrientationSheaf`), so it is
  equivariant by `SymplecticGeometry.EquivariantStructure.IsHom.of_comp_of_mono`.
* `TauCeti.ImplicitAtlasWithBoundary.regZeroSetOverlapSliceVirtualRelBoundaryIso k h`: the
  isomorphism from the sheaf on `W` of `Γ_J`-invariant sections of `φ_* (j_! j^* 𝓞_IJ)`, for the
  extension by zero from `L°` with the equivariant structure
  `SymplecticGeometry.EquivariantStructure.extendByZeroRestrict`, to the restriction to `W` of
  the virtual orientation sheaf relative to the boundary, `virtualOrientationRelBoundary 𝒜 k`. It
  is the extension by zero from `W ∩ (X ∖ ∂X)` of `regZeroSetOverlapSliceVirtualOrientationIso`,
  read through
  `SymplecticGeometry.EquivariantStructure.invariantPushforwardExtendByZeroRestrictIsoOfEq` (for
  the closed map `φ`, `isClosedMap_regZeroSetOverlapFootprint`) and
  `TopologicalSpace.Opens.sheafRestrictExtendByZeroRestrictIso`. Followed by the inclusion
  `virtualOrientationRelBoundaryι`, it is the map induced by the counit of `L°` followed by
  `regZeroSetOverlapSliceVirtualOrientationIso`
  (`regZeroSetOverlapSliceVirtualRelBoundaryIso_hom_comp_map_virtualOrientationRelBoundaryι`).
* `regZeroSetOverlapSliceVirtualRelBoundaryIso_eq_of_regLocusDim_eq_zero`, in the same namespace:
  where `regLocusDim I = 0`, so that `L° = L` and the relative sheaf of `Y_IJ` is `𝓞_IJ` itself
  (`isIso_extendByZeroAdjunction_counit_app_regZeroSetOverlapSliceOrientationSheaf`), and `W`
  misses `∂X` (`footprintOpens_inf_footprintOpens_le_baseInteriorOpens`), the isomorphism above is
  `regZeroSetOverlapSliceVirtualOrientationIso` between the two counits, which are then
  isomorphisms. The second of them, the restriction to `W` of `virtualOrientationRelBoundaryι`,
  is `footprintOpensInfVirtualOrientationRelBoundaryIso`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition 3.2.1
  (implicit atlases with boundary), Definition A.6.2 (the orientation sheaf relative to the
  boundary) and Section 4.3 (the local computation of the partial virtual complexes), as context.
-/

public section

open CategoryTheory TopCat TopologicalSpace SymplecticGeometry
open scoped TensorProduct

universe w

namespace TauCeti.ImplicitAtlasWithBoundary

variable {A : Type w} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type w} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type w} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type w} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  (𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d)

/-- For `I ⊆ J`, **the open `L°` of the zeros above `V_I ∩ V_J` off the boundary**: the points of
the preimage `L` of `footprintInter J I` in `Z_J` whose footprint in `X` is not on the boundary
`∂X`, that is, the preimage of the open `V_J ∖ ∂X` of `V_J` (`footprintInteriorOpens`). -/
def regZeroSetOverlapInteriorOpens (I J : Finset A) :
    Opens (TopCat.of ((Opens.map (ofHom (𝒜.regZeroSetFootprint J))).obj
      (𝒜.footprintInter J I))) :=
  (Opens.map (Opens.inclusion' _ ≫ ofHom (𝒜.regZeroSetFootprint J))).obj
    (𝒜.footprintInteriorOpens J)

@[simp]
theorem mem_regZeroSetOverlapInteriorOpens {I J : Finset A}
    {x : TopCat.of ((Opens.map (ofHom (𝒜.regZeroSetFootprint J))).obj (𝒜.footprintInter J I))} :
    x ∈ 𝒜.regZeroSetOverlapInteriorOpens I J ↔ (𝒜.regZeroSetFootprint J x.val : X) ∉ bd := by
  rw [regZeroSetOverlapInteriorOpens]
  -- `x` lives in `TopCat.of L`, not `(toTopCat _).obj L`, so `rw` and `simp` cannot apply
  -- `Opens.mem_map` here; the term below matches up to unfolding the composite of the inclusion
  -- and the footprint map.
  exact Opens.mem_map.trans 𝒜.mem_footprintInteriorOpens

/-- **`L°` is the preimage of the interior of `Y_IJ`**: for `I ⊆ J`, the open
`regZeroSetOverlapInteriorOpens I J` of `L` is the preimage under
`c = regZeroSetOverlapSliceMap h` of the manifold interior of the slice `Y_IJ = regLocusSlice h`,
for its charts `isNormalCoordinate_regLocusSlice` on the model of `X_I^reg`. -/
theorem map_regZeroSetOverlapSliceMap_interiorOpens {I J : Finset A} (h : I ⊆ J) :
    letI := 𝒜.regLocusChartedSpace J
    letI := (𝒜.isNormalCoordinate_regLocusSlice h).chartedSpace
    (Opens.map (𝒜.regZeroSetOverlapSliceMap h)).obj
        ((modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I)).interiorOpens (𝒜.regLocusSlice h)) =
      𝒜.regZeroSetOverlapInteriorOpens I J := by
  let := 𝒜.regLocusChartedSpace J
  let := (𝒜.isNormalCoordinate_regLocusSlice h).chartedSpace
  ext x
  rw [Opens.map_coe, Set.mem_preimage, SetLike.mem_coe,
    ModelWithCorners.mem_interiorOpens_iff_mem_interior,
    (𝒜.isNormalCoordinate_regLocusSlice h).mem_interior_iff, interior_regLocus,
    Set.mem_ofPred_eq, SetLike.mem_coe, mem_regZeroSetOverlapInteriorOpens,
    coe_regZeroSetOverlapSliceMap_apply, coe_regZeroSetFootprint_mem_iff]

/-- **`L°` is the preimage of `W ⊓ (X ∖ ∂X)`**: for `I ⊆ J`, the open
`regZeroSetOverlapInteriorOpens I J` of `L` is the preimage under the footprint map
`regZeroSetOverlapFootprint h : L → W`, `W = V_I ⊓ V_J`, of the trace on `W` of the interior
`baseInteriorOpens` of `X`. -/
theorem map_regZeroSetOverlapFootprint_baseInteriorOpens {I J : Finset A} (h : I ⊆ J) :
    (Opens.map (𝒜.regZeroSetOverlapFootprint h)).obj
        ((Opens.map (𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J : Opens (TopCat.of X)).ofHomVal).obj
          𝒜.baseInteriorOpens) =
      𝒜.regZeroSetOverlapInteriorOpens I J := by
  ext x
  rw [Opens.map_coe, Set.mem_preimage, Opens.map_coe, Set.mem_preimage, SetLike.mem_coe,
    ConcreteCategory.hom_ofHom, ContinuousMap.coe_mk, mem_baseInteriorOpens,
    coe_regZeroSetOverlapFootprint_apply, SetLike.mem_coe, mem_regZeroSetOverlapInteriorOpens]

/-- **`L° = L` in dimension `0`**: for `I ⊆ J` with `regLocusDim I = 0`, no point of the zeros
`L` above `V_I ∩ V_J` has its footprint on the boundary `∂X`, so
`regZeroSetOverlapInteriorOpens I J` is all of `L`. Equivalently
(`map_regZeroSetOverlapSliceMap_interiorOpens`), the slice `Y_IJ` has no boundary. -/
theorem regZeroSetOverlapInteriorOpens_eq_top {I J : Finset A} (h : I ⊆ J)
    (hI : 𝒜.regLocusDim I = 0) :
    𝒜.regZeroSetOverlapInteriorOpens I J = ⊤ := by
  refine eq_top_iff.2 fun x _ ↦ (𝒜.mem_regZeroSetOverlapInteriorOpens).2 fun hx ↦ ?_
  obtain ⟨hz, hreg⟩ := 𝒜.mem_regLocusSlice.1 (𝒜.regZeroSetOverlapSliceMap h x).property
  have hb : ((𝒜.regZeroSetOverlapSliceMap h x : 𝒜.regLocus J) : T J) ∈ 𝒜.boundary J := by
    rw [coe_regZeroSetOverlapSliceMap_apply]
    exact (𝒜.coe_regZeroSetFootprint_mem_iff J x.val).1 hx
  have := 𝒜.one_le_of_mem_boundary h ⟨_, hz⟩ hreg hb
  rw [regLocusDim_def] at hI
  omega

section RelBoundarySheaf

variable (k : Type w) [CommRing k]

/-- **The twisted relative orientation sheaf of `Y_IJ` on `L` as an extension by zero of
`𝓞_IJ`**, for `I ⊆ J` with `f = halfSpaceFunctionalOrZero (regLocusDim I)` nonzero. With
`c = regZeroSetOverlapSliceMap h : L → Y_IJ` and `E_I = ∏_(α ∈ I) E_α`, this is the isomorphism
from `Hom(k ⊗ o(E_I), c^* o_(Y_IJ rel ∂Y_IJ))`, where `o_(Y_IJ rel ∂Y_IJ)` is the orientation sheaf
`orientationRelBoundarySheaf` of `Y_IJ` relative to its boundary, for the charts
`isNormalCoordinate_regLocusSlice` of `Y_IJ` on the half-space of `f`, to the extension by zero
`j_! j^* 𝓞_IJ` of the restriction of `𝓞_IJ = regZeroSetOverlapSliceOrientationSheaf k h` to the
open `L° = regZeroSetOverlapInteriorOpens I J` of `L`.

It is made of `SymplecticGeometry.orientationRelBoundarySheafIso` for `Y_IJ`, read for the model
`modelWithCornersHalfSpaceOrSelf (regLocusDim I)` of `𝓞_IJ` through
`halfSpaceModelWithCorners_halfSpaceFunctionalOrZero`, of
`TopCat.Sheaf.pullbackExtendByZeroRestrictIso` along `c`, of the equality of `c⁻¹(interior Y_IJ)`
with `L°` (`map_regZeroSetOverlapSliceMap_interiorOpens`), and of
`TopologicalSpace.Opens.sheafComposeExtendByZeroRestrictIso` for the twist. It is characterized
by its composite with the counit of `L°`
(`regZeroSetOverlapSliceRelBoundaryIso_hom_comp_counit`).

Where `regLocusDim I = 0` the functional `f` is zero and the relative sheaf is not defined; there
`Y_IJ` has no boundary and `L° = L` (`regZeroSetOverlapInteriorOpens_eq_top`), so that `𝓞_IJ`
itself takes the place of the relative sheaf. -/
noncomputable def regZeroSetOverlapSliceRelBoundaryIso {I J : Finset A} (h : I ⊆ J)
    (hf : halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) ≠ 0) :
    letI := 𝒜.regLocusChartedSpace J
    letI := (𝒜.isNormalCoordinate_regLocusSlice h).chartedSpace
    (sheafCompose _ 𝕆ₑ[k, E] I).obj
        ((Sheaf.pullback (ModuleCat.{w} k) (𝒜.regZeroSetOverlapSliceMap h)).obj
          (orientationRelBoundarySheaf k (𝒜.regLocusSlice h) hf)) ≅
      (Sheaf.extendByZeroRestrictFunctor (𝒜.regZeroSetOverlapSliceOrientationSheaf k h)).obj
        (𝒜.regZeroSetOverlapInteriorOpens I J) :=
  letI := 𝒜.regLocusChartedSpace J
  letI := (𝒜.isNormalCoordinate_regLocusSlice h).chartedSpace
  (sheafCompose _ 𝕆ₑ[k, E] I).mapIso
      ((Sheaf.pullback (ModuleCat.{w} k) (𝒜.regZeroSetOverlapSliceMap h)).mapIso
          (orientationRelBoundarySheafIso k (𝒜.regLocusSlice h) hf ≪≫
            eqToIso (by rw [halfSpaceModelWithCorners_halfSpaceFunctionalOrZero hf])) ≪≫
        Sheaf.pullbackExtendByZeroRestrictIso (𝒜.regZeroSetOverlapSliceMap h)
          (orientationSheaf k (𝒜.regLocusSlice h)
            (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I)))
          ((modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I)).interiorOpens
            (𝒜.regLocusSlice h)) ≪≫
        (Sheaf.extendByZeroRestrictFunctor ((Sheaf.pullback (ModuleCat.{w} k)
            (𝒜.regZeroSetOverlapSliceMap h)).obj (orientationSheaf k (𝒜.regLocusSlice h)
              (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I))))).mapIso
          (eqToIso (𝒜.map_regZeroSetOverlapSliceMap_interiorOpens h))) ≪≫
    (𝒜.regZeroSetOverlapInteriorOpens I J).sheafComposeExtendByZeroRestrictIso
      𝕆ₑ[k, E] I
      ((Sheaf.pullback (ModuleCat.{w} k) (𝒜.regZeroSetOverlapSliceMap h)).obj
        (orientationSheaf k (𝒜.regLocusSlice h)
          (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I))))

theorem regZeroSetOverlapSliceRelBoundaryIso_def {I J : Finset A} (h : I ⊆ J)
    (hf : halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) ≠ 0) :
    𝒜.regZeroSetOverlapSliceRelBoundaryIso k h hf =
      letI := 𝒜.regLocusChartedSpace J
      letI := (𝒜.isNormalCoordinate_regLocusSlice h).chartedSpace
      (sheafCompose _ 𝕆ₑ[k, E] I).mapIso
          ((Sheaf.pullback (ModuleCat.{w} k) (𝒜.regZeroSetOverlapSliceMap h)).mapIso
              (orientationRelBoundarySheafIso k (𝒜.regLocusSlice h) hf ≪≫
                eqToIso (by rw [halfSpaceModelWithCorners_halfSpaceFunctionalOrZero hf])) ≪≫
            Sheaf.pullbackExtendByZeroRestrictIso (𝒜.regZeroSetOverlapSliceMap h)
              (orientationSheaf k (𝒜.regLocusSlice h)
                (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I)))
              ((modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I)).interiorOpens
                (𝒜.regLocusSlice h)) ≪≫
            (Sheaf.extendByZeroRestrictFunctor ((Sheaf.pullback (ModuleCat.{w} k)
                (𝒜.regZeroSetOverlapSliceMap h)).obj (orientationSheaf k (𝒜.regLocusSlice h)
                  (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I))))).mapIso
              (eqToIso (𝒜.map_regZeroSetOverlapSliceMap_interiorOpens h))) ≪≫
        (𝒜.regZeroSetOverlapInteriorOpens I J).sheafComposeExtendByZeroRestrictIso
          𝕆ₑ[k, E] I
          ((Sheaf.pullback (ModuleCat.{w} k) (𝒜.regZeroSetOverlapSliceMap h)).obj
            (orientationSheaf k (𝒜.regLocusSlice h)
              (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I)))) :=
  (rfl)

/-- **The isomorphism `regZeroSetOverlapSliceRelBoundaryIso`, followed by the counit of `L°`**:
for `I ⊆ J` with `halfSpaceFunctionalOrZero (regLocusDim I) ≠ 0`, the isomorphism followed by the
counit `j_! j^* 𝓞_IJ → 𝓞_IJ` of extension by zero from `L° = regZeroSetOverlapInteriorOpens I J`
is `Hom(k ⊗ o(E_I), c^* -)` applied to the morphism
`SymplecticGeometry.orientationRelBoundarySheafToOrientationSheaf` from the relative orientation
sheaf of `Y_IJ` to its orientation sheaf, read for the model
`modelWithCornersHalfSpaceOrSelf (regLocusDim I)`. Since the counit is a monomorphism, this
characterizes the isomorphism. -/
theorem regZeroSetOverlapSliceRelBoundaryIso_hom_comp_counit {I J : Finset A} (h : I ⊆ J)
    (hf : halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) ≠ 0) :
    letI := 𝒜.regLocusChartedSpace J
    letI := (𝒜.isNormalCoordinate_regLocusSlice h).chartedSpace
    (𝒜.regZeroSetOverlapSliceRelBoundaryIso k h hf).hom ≫
        ((𝒜.regZeroSetOverlapInteriorOpens I J).extendByZeroAdjunction
          (ModuleCat.{w} k)).counit.app (𝒜.regZeroSetOverlapSliceOrientationSheaf k h) =
      (sheafCompose _ 𝕆ₑ[k, E] I).map
        ((Sheaf.pullback (ModuleCat.{w} k) (𝒜.regZeroSetOverlapSliceMap h)).map
          (orientationRelBoundarySheafToOrientationSheaf k (𝒜.regLocusSlice h) hf ≫
            eqToHom (congrArg (fun I' ↦ orientationSheaf k (𝒜.regLocusSlice h) I')
              (halfSpaceModelWithCorners_halfSpaceFunctionalOrZero hf)))) := by
  let := 𝒜.regLocusChartedSpace J
  let := (𝒜.isNormalCoordinate_regLocusSlice h).chartedSpace
  simp only [regZeroSetOverlapSliceRelBoundaryIso_def, Iso.trans_hom, Functor.mapIso_hom,
    eqToIso.hom, Category.assoc]
  rw [Opens.sheafComposeExtendByZeroRestrictIso_hom_comp_counit, ← Functor.map_comp]
  simp only [Category.assoc]
  rw [Opens.extendByZeroRestrictMap_comp_counit,
    Sheaf.pullbackExtendByZeroRestrictIso_hom_comp_counit, ← Functor.map_comp, Category.assoc,
    ← eqToHom_naturality (fun I' : ModelWithCorners ℝ
        (ULift.{w} (EuclideanSpace ℝ (Fin (𝒜.regLocusDim I))))
        (HalfSpaceOrSelf.{w} (𝒜.regLocusDim I)) ↦
      (Opens.extendByZeroAdjunction
        (I'.interiorOpens (𝒜.regLocusSlice h) : Opens (TopCat.of (𝒜.regLocusSlice h)))
        (ModuleCat.{w} k)).counit.app (orientationSheaf k (𝒜.regLocusSlice h) I'))
      (halfSpaceModelWithCorners_halfSpaceFunctionalOrZero hf),
    orientationRelBoundarySheafToOrientationSheaf_def, Category.assoc]

/-- **The isomorphism `regZeroSetOverlapSliceRelBoundaryIso` on stalks**, for `I ⊆ J` with
`halfSpaceFunctionalOrZero (regLocusDim I) ≠ 0`, at a point `z` of
`L° = regZeroSetOverlapInteriorOpens I J`. Read a germ `t` at `z` of
`Hom(k ⊗ o(E_I), c^* o_(Y_IJ rel ∂Y_IJ))` as a linear map from `k ⊗ o(E_I)` to the stalk of the
relative orientation sheaf of `Y_IJ` at `c z`, through `TopCat.Presheaf.stalkCompIso` and the
inverse of Tau Ceti's `TopCat.Sheaf.stalkPullbackIso`; read the image of `t` under the stalk map at
`z` of the isomorphism, taken to the stalk of `𝓞_IJ` at `z` by
`TopologicalSpace.Opens.extendByZeroRestrictStalkIso`, in the same way, as a linear map to the
stalk of the orientation sheaf `o_(Y_IJ)` at `c z`. Then the second is the first followed by the
stalk map at `c z` of `SymplecticGeometry.orientationRelBoundarySheafToOrientationSheaf`, read
for the model `modelWithCornersHalfSpaceOrSelf (regLocusDim I)`. -/
theorem stalkPullbackIso_inv_extendByZeroRestrictStalkIso_regZeroSetOverlapSliceRelBoundaryIso_apply
    {I J : Finset A} (h : I ⊆ J) (hf : halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) ≠ 0)
    {z : TopCat.of ((Opens.map (ofHom (𝒜.regZeroSetFootprint J))).obj (𝒜.footprintInter J I))}
    (hz : z ∈ 𝒜.regZeroSetOverlapInteriorOpens I J)
    (t : letI := 𝒜.regLocusChartedSpace J
      letI := (𝒜.isNormalCoordinate_regLocusSlice h).chartedSpace
      ↑(Presheaf.stalk (Sheaf.presheaf ((sheafCompose _ 𝕆ₑ[k, E] I).obj
          ((Sheaf.pullback (ModuleCat.{w} k) (𝒜.regZeroSetOverlapSliceMap h)).obj
            (orientationRelBoundarySheaf k (𝒜.regLocusSlice h) hf)))) z))
    (l : k ⊗[ℤ] orientationModule ((α : I) → E α)) :
    letI := 𝒜.regLocusChartedSpace J
    letI := (𝒜.isNormalCoordinate_regLocusSlice h).chartedSpace
    (Sheaf.stalkPullbackIso (ModuleCat.{w} k) (𝒜.regZeroSetOverlapSliceMap h)
        (orientationSheaf k (𝒜.regLocusSlice h)
          (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I))) z).inv
      (((Presheaf.stalkCompIso 𝕆ₑ[k, E] I
          z ((Sheaf.pullback (ModuleCat.{w} k) (𝒜.regZeroSetOverlapSliceMap h)).obj
            (orientationSheaf k (𝒜.regLocusSlice h)
              (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I)))).presheaf).hom
        (((𝒜.regZeroSetOverlapInteriorOpens I J).extendByZeroRestrictStalkIso
            (𝒜.regZeroSetOverlapSliceOrientationSheaf k h) hz).hom
          ((Presheaf.stalkFunctor (ModuleCat.{w} k) z).map
            (𝒜.regZeroSetOverlapSliceRelBoundaryIso k h hf).hom.hom t))).hom l) =
      (Presheaf.stalkFunctor (ModuleCat.{w} k) (𝒜.regZeroSetOverlapSliceMap h z)).map
        (orientationRelBoundarySheafToOrientationSheaf k (𝒜.regLocusSlice h) hf ≫
          eqToHom (congrArg (fun I' ↦ orientationSheaf k (𝒜.regLocusSlice h) I')
            (halfSpaceModelWithCorners_halfSpaceFunctionalOrZero hf))).hom
        ((Sheaf.stalkPullbackIso (ModuleCat.{w} k) (𝒜.regZeroSetOverlapSliceMap h)
            (orientationRelBoundarySheaf k (𝒜.regLocusSlice h) hf) z).inv
          (((Presheaf.stalkCompIso 𝕆ₑ[k, E] I z
              ((Sheaf.pullback (ModuleCat.{w} k) (𝒜.regZeroSetOverlapSliceMap h)).obj
                (orientationRelBoundarySheaf k (𝒜.regLocusSlice h) hf)).presheaf).hom t).hom
            l)) := by
  let := 𝒜.regLocusChartedSpace J
  let := (𝒜.isNormalCoordinate_regLocusSlice h).chartedSpace
  -- the stalk map of the isomorphism followed by the stalk isomorphism of the extension by zero is
  -- the stalk map of the twisted pullback of the morphism to the orientation sheaf
  have hs : (Presheaf.stalkFunctor (ModuleCat.{w} k) z).map
        (𝒜.regZeroSetOverlapSliceRelBoundaryIso k h hf).hom.hom ≫
      ((𝒜.regZeroSetOverlapInteriorOpens I J).extendByZeroRestrictStalkIso
        (𝒜.regZeroSetOverlapSliceOrientationSheaf k h) hz).hom =
      (Presheaf.stalkFunctor (ModuleCat.{w} k) z).map
        ((sheafCompose _ 𝕆ₑ[k, E] I).map
          ((Sheaf.pullback (ModuleCat.{w} k) (𝒜.regZeroSetOverlapSliceMap h)).map
            (orientationRelBoundarySheafToOrientationSheaf k (𝒜.regLocusSlice h) hf ≫
              eqToHom (congrArg (fun I' ↦ orientationSheaf k (𝒜.regLocusSlice h) I')
                (halfSpaceModelWithCorners_halfSpaceFunctionalOrZero hf))))).hom := by
    rw [Opens.extendByZeroRestrictStalkIso_hom, ← Functor.map_comp,
      ← ObjectProperty.FullSubcategory.comp_hom,
      𝒜.regZeroSetOverlapSliceRelBoundaryIso_hom_comp_counit k h hf]
  have ht := ConcreteCategory.congr_hom hs t
  rw [ConcreteCategory.comp_apply] at ht
  rw [ht]
  exact LinearMap.congr_fun
    (Sheaf.stalkCompIso_ihom_sheafCompose_pullback_map_comp_stalkPullbackIso_inv
      _ (𝒜.regZeroSetOverlapSliceMap h) _ z t) l

end RelBoundarySheaf

section VirtualRelBoundary

open EquivariantStructure

variable (k : Type w) [CommRing k]

/-- For `I ⊆ J`, the action of `Γ_J` on the zeros `L` above `V_I ∩ V_J` maps the open `L°` of the
points off the boundary into itself, as `L°` is the preimage of an open of `W = V_I ⊓ V_J` under
the `Γ_J`-invariant footprint map (`map_regZeroSetOverlapFootprint_baseInteriorOpens`). -/
theorem mapsTo_restrictAction_regZeroSetOverlapInteriorOpens {I J : Finset A} (h : I ⊆ J)
    (g : (α : J) → Γ α) :
    Set.MapsTo
      (𝒜.regZeroSetOverlapAct I J g)
      (𝒜.regZeroSetOverlapInteriorOpens I J : Set _) (𝒜.regZeroSetOverlapInteriorOpens I J) := by
  rw [← 𝒜.map_regZeroSetOverlapFootprint_baseInteriorOpens h]
  exact mapsTo_map_obj_of_apply_eq _ (𝒜.regZeroSetOverlapFootprint_restrictAction h) _ g

/-- **The isomorphism `regZeroSetOverlapSliceRelBoundaryIso` is `Γ_J`-equivariant**, for `I ⊆ J`
with `halfSpaceFunctionalOrZero (regLocusDim I) ≠ 0`. On its source
`Hom(k ⊗ o(E_I), c^* o_(Y_IJ rel ∂Y_IJ))`, `Γ_J` acts by the structure
`SymplecticGeometry.orientationRelBoundarySheafEquivariantStructure` of the relative orientation
sheaf of `Y_IJ`, for the action of `Γ_J` on `Y_IJ` restricted from `X_J^reg`, pulled back along
`c = regZeroSetOverlapSliceMap h` and twisted by `k ⊗ o(E_I)` with `Γ_J` acting through
`Γ_J → Γ_I`, as in `regZeroSetOverlapSliceOrientationEquivariantStructure`. On its target
`j_! j^* 𝓞_IJ`, it acts by the structure
`SymplecticGeometry.EquivariantStructure.extendByZeroRestrict` induced from that of `𝓞_IJ`. -/
theorem isHom_regZeroSetOverlapSliceRelBoundaryIso_hom {I J : Finset A} (h : I ⊆ J)
    (hf : halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) ≠ 0) :
    letI := 𝒜.regLocusChartedSpace J
    letI := (𝒜.isNormalCoordinate_regLocusSlice h).chartedSpace
    IsHom
      (((orientationRelBoundarySheafEquivariantStructure k (𝒜.regLocusSlice h) hf
          (restrictAction (Y := TopCat.of (𝒜.regLocus J)) (𝒜.regLocusAct J) (𝒜.regLocusSlice h)
            (𝒜.mapsTo_regLocusAct_regLocusSlice h))).pullback
          (𝒜.regZeroSetOverlapSliceMap h) (𝒜.regZeroSetOverlapSliceMap_restrictAction h)).twist
        (((Representation.externalPi fun α : I ↦ ρ α).orientation.baseChange k).comp
          (Finset.restrict₂MonoidHom Γ h)))
      ((𝒜.regZeroSetOverlapSliceOrientationEquivariantStructure k h).extendByZeroRestrict
        (𝒜.regZeroSetOverlapInteriorOpens I J)
        (𝒜.mapsTo_restrictAction_regZeroSetOverlapInteriorOpens h))
      (𝒜.regZeroSetOverlapSliceRelBoundaryIso k h hf).hom := by
  let := 𝒜.regLocusChartedSpace J
  let := (𝒜.isNormalCoordinate_regLocusSlice h).chartedSpace
  -- the isomorphism followed by the counit, an equivariant monomorphism, is the twisted pullback
  -- of the equivariant morphism from the relative orientation sheaf to the orientation sheaf
  refine IsHom.of_comp_of_mono ?_ (isHom_extendByZeroRestrict_counit _ _ _)
  rw [𝒜.regZeroSetOverlapSliceRelBoundaryIso_hom_comp_counit k h hf,
    regZeroSetOverlapSliceOrientationEquivariantStructure_def]
  exact ((isHom_orientationRelBoundarySheafToOrientationSheaf k _ hf _).comp
    (isHom_eqToHom_orientationSheafEquivariantStructure k _ _ rfl
      (by rw [halfSpaceModelWithCorners_halfSpaceFunctionalOrZero hf]) _)).pullback _ _ |>.twist _

/-- **The extension by zero of `𝓞_IJ` from `L°` as the virtual orientation sheaf relative to the
boundary on `V_I ∩ V_J`**, for `I ⊆ J`. With `W = V_I ⊓ V_J` the open
`footprintOpens I ⊓ footprintOpens J` of `X`, `φ = regZeroSetOverlapFootprint h : L → W` the
footprint map and `L° = regZeroSetOverlapInteriorOpens I J`, this is the isomorphism from the sheaf
on `W` of `Γ_J`-invariant sections of `φ_* (j_! j^* 𝓞_IJ)`, for the extension by zero from `L°` of
`𝓞_IJ = regZeroSetOverlapSliceOrientationSheaf k h` with its equivariant structure
`SymplecticGeometry.EquivariantStructure.extendByZeroRestrict`, to the restriction to `W` of
`virtualOrientationRelBoundary 𝒜 k`. It is the composite of

* `SymplecticGeometry.EquivariantStructure.invariantPushforwardExtendByZeroRestrictIso`, at the
  trace `W ∩ (X ∖ ∂X)` of `baseInteriorOpens` on `W`, whose preimage under `φ` is `L°`
  (`map_regZeroSetOverlapFootprint_baseInteriorOpens`), as `φ` is closed
  (`isClosedMap_regZeroSetOverlapFootprint`);
* the extension by zero from `W ∩ (X ∖ ∂X)` of the restriction of
  `regZeroSetOverlapSliceVirtualOrientationIso k h`;
* the inverse of `TopologicalSpace.Opens.sheafRestrictExtendByZeroRestrictIso`, which moves the
  restriction to `W` past the extension by zero that defines `virtualOrientationRelBoundary`.

It is characterized by its composite with the counits of the two extensions by zero
(`regZeroSetOverlapSliceVirtualRelBoundaryIso_hom_comp_map_virtualOrientationRelBoundaryι`). -/
noncomputable def regZeroSetOverlapSliceVirtualRelBoundaryIso {I J : Finset A} (h : I ⊆ J) :
    ((𝒜.regZeroSetOverlapSliceOrientationEquivariantStructure k h).extendByZeroRestrict
        (𝒜.regZeroSetOverlapInteriorOpens I J)
        (𝒜.mapsTo_restrictAction_regZeroSetOverlapInteriorOpens h)).invariantPushforward
        (𝒜.regZeroSetOverlapFootprint h) (𝒜.regZeroSetOverlapFootprint_restrictAction h) ≅
      (𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J : Opens (TopCat.of X)).sheafRestrict.obj
        (𝒜.virtualOrientationRelBoundary k) :=
  (𝒜.regZeroSetOverlapSliceOrientationEquivariantStructure k
      h).invariantPushforwardExtendByZeroRestrictIsoOfEq (𝒜.regZeroSetOverlapFootprint h)
      (𝒜.regZeroSetOverlapFootprint_restrictAction h)
      ((Opens.map (𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J : Opens (TopCat.of X)).ofHomVal).obj
        𝒜.baseInteriorOpens) (𝒜.isClosedMap_regZeroSetOverlapFootprint h)
      (𝒜.map_regZeroSetOverlapFootprint_baseInteriorOpens h)
      (𝒜.mapsTo_restrictAction_regZeroSetOverlapInteriorOpens h) ≪≫
    (Opens.extendByZero _ _).mapIso
      ((Opens.sheafRestrict _).mapIso (𝒜.regZeroSetOverlapSliceVirtualOrientationIso k h)) ≪≫
    ((𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J :
      Opens (TopCat.of X)).sheafRestrictExtendByZeroRestrictIso (𝒜.virtualOrientationSheaf k)
        𝒜.baseInteriorOpens).symm

theorem regZeroSetOverlapSliceVirtualRelBoundaryIso_def {I J : Finset A} (h : I ⊆ J) :
    𝒜.regZeroSetOverlapSliceVirtualRelBoundaryIso k h =
      (𝒜.regZeroSetOverlapSliceOrientationEquivariantStructure k
          h).invariantPushforwardExtendByZeroRestrictIsoOfEq (𝒜.regZeroSetOverlapFootprint h)
          (𝒜.regZeroSetOverlapFootprint_restrictAction h)
          ((Opens.map (𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J :
            Opens (TopCat.of X)).ofHomVal).obj 𝒜.baseInteriorOpens)
          (𝒜.isClosedMap_regZeroSetOverlapFootprint h)
          (𝒜.map_regZeroSetOverlapFootprint_baseInteriorOpens h)
          (𝒜.mapsTo_restrictAction_regZeroSetOverlapInteriorOpens h) ≪≫
        (Opens.extendByZero _ _).mapIso
          ((Opens.sheafRestrict _).mapIso (𝒜.regZeroSetOverlapSliceVirtualOrientationIso k h)) ≪≫
        ((𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J :
          Opens (TopCat.of X)).sheafRestrictExtendByZeroRestrictIso (𝒜.virtualOrientationSheaf k)
            𝒜.baseInteriorOpens).symm :=
  (rfl)

/-- **The isomorphism `regZeroSetOverlapSliceVirtualRelBoundaryIso`, followed by the inclusion
into the virtual orientation sheaf**: for `I ⊆ J`, the isomorphism followed by the restriction to
`W = V_I ⊓ V_J` of `virtualOrientationRelBoundaryι`, the counit of the extension by zero from
`X ∖ ∂X`, is the morphism of sheaves of `Γ_J`-invariant sections induced by the counit
`j_! j^* 𝓞_IJ → 𝓞_IJ` of the extension by zero from `L°`, followed by
`regZeroSetOverlapSliceVirtualOrientationIso k h`. Since `virtualOrientationRelBoundaryι` is a
monomorphism (`mono_virtualOrientationRelBoundaryι`), and so is its restriction to `W`, this
characterizes the isomorphism. -/
@[reassoc]
theorem regZeroSetOverlapSliceVirtualRelBoundaryIso_hom_comp_map_virtualOrientationRelBoundaryι
    {I J : Finset A} (h : I ⊆ J) :
    (𝒜.regZeroSetOverlapSliceVirtualRelBoundaryIso k h).hom ≫
        (𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J : Opens (TopCat.of X)).sheafRestrict.map
          (𝒜.virtualOrientationRelBoundaryι k) =
      invariantPushforwardMap (𝒜.regZeroSetOverlapFootprint h)
          (𝒜.regZeroSetOverlapFootprint_restrictAction h) _
          ((𝒜.regZeroSetOverlapSliceOrientationEquivariantStructure k
            h).isHom_extendByZeroRestrict_counit (𝒜.regZeroSetOverlapInteriorOpens I J)
            (𝒜.mapsTo_restrictAction_regZeroSetOverlapInteriorOpens h)) ≫
        (𝒜.regZeroSetOverlapSliceVirtualOrientationIso k h).hom := by
  rw [regZeroSetOverlapSliceVirtualRelBoundaryIso_def, virtualOrientationRelBoundaryι_def]
  -- the composite is typed through `virtualOrientationRelBoundary 𝒜 k`, its first factor through
  -- the body of that definition, so `rw` sees an ill-typed goal. Its `_def` lemma cannot be used:
  -- `rw` would abstract it in the types of the factors too, and `dsimp` does not reach the
  -- implicit objects of the composite. `delta` unfolds it everywhere at once
  delta virtualOrientationRelBoundary
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
  rw [Category.assoc, Category.assoc,
    Opens.sheafRestrictExtendByZeroRestrictIso_inv_comp_sheafRestrict_map_counit,
    Adjunction.counit_naturality,
    -- regrouped: the composites are taken in the sheaves on `↥W` and on `TopCat.of ↥W`, so the
    -- `_assoc` form of the next lemma does not match
    ← Category.assoc,
    invariantPushforwardExtendByZeroRestrictIsoOfEq_hom_comp_counit]

end VirtualRelBoundary

section DimensionZero

open EquivariantStructure

variable (k : Type w) [CommRing k]

/-- **`V_I ∩ V_J` misses the boundary in dimension `0`**: for `I ⊆ J` with `regLocusDim I = 0`, the
open `W = V_I ⊓ V_J` of `X` lies in the interior `X ∖ ∂X`, as every point of `W` is the footprint
of a point of `L` (`surjective_regZeroSetOverlapFootprint`) and `L° = L`
(`regZeroSetOverlapInteriorOpens_eq_top`). -/
theorem footprintOpens_inf_footprintOpens_le_baseInteriorOpens {I J : Finset A} (h : I ⊆ J)
    (hI : 𝒜.regLocusDim I = 0) :
    (𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J : Opens (TopCat.of X)) ≤ 𝒜.baseInteriorOpens := by
  intro x hx
  obtain ⟨y, hy⟩ := 𝒜.surjective_regZeroSetOverlapFootprint h ⟨x, hx⟩
  have hy' : y ∈ 𝒜.regZeroSetOverlapInteriorOpens I J := by
    rw [𝒜.regZeroSetOverlapInteriorOpens_eq_top h hI]
    trivial
  rw [mem_regZeroSetOverlapInteriorOpens, ← 𝒜.coe_regZeroSetOverlapFootprint_apply h, hy] at hy'
  exact 𝒜.mem_baseInteriorOpens.2 hy'

/-- **The restriction of `virtualOrientationRelBoundaryι` to `V_I ∩ V_J` as an isomorphism in
dimension `0`**: for `I ⊆ J` with `regLocusDim I = 0`, the isomorphism from the restriction to
`W = V_I ⊓ V_J` of the virtual orientation sheaf relative to the boundary to that of the virtual
orientation sheaf, whose hom is the restriction to `W` of `virtualOrientationRelBoundaryι`
(`footprintOpensInfVirtualOrientationRelBoundaryIso_hom`). It is an isomorphism as `W` misses
`∂X` (`footprintOpens_inf_footprintOpens_le_baseInteriorOpens`). -/
noncomputable def footprintOpensInfVirtualOrientationRelBoundaryIso {I J : Finset A} (h : I ⊆ J)
    (hI : 𝒜.regLocusDim I = 0) :
    (𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J : Opens (TopCat.of X)).sheafRestrict.obj
        (𝒜.virtualOrientationRelBoundary k) ≅
      (𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J : Opens (TopCat.of X)).sheafRestrict.obj
        (𝒜.virtualOrientationSheaf k) :=
  haveI := 𝒜.isIso_sheafRestrict_map_virtualOrientationRelBoundaryι_of_le k
    (𝒜.footprintOpens_inf_footprintOpens_le_baseInteriorOpens h hI)
  asIso ((𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J : Opens (TopCat.of X)).sheafRestrict.map
    (𝒜.virtualOrientationRelBoundaryι k))

@[simp]
theorem footprintOpensInfVirtualOrientationRelBoundaryIso_hom {I J : Finset A} (h : I ⊆ J)
    (hI : 𝒜.regLocusDim I = 0) :
    (𝒜.footprintOpensInfVirtualOrientationRelBoundaryIso k h hI).hom =
      (𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J : Opens (TopCat.of X)).sheafRestrict.map
        (𝒜.virtualOrientationRelBoundaryι k) :=
  (rfl)

/-- **`j_! j^* 𝓞_IJ = 𝓞_IJ` in dimension `0`**: for `I ⊆ J` with `regLocusDim I = 0`, the counit
`j_! j^* 𝓞_IJ → 𝓞_IJ` of the extension by zero from `L° = regZeroSetOverlapInteriorOpens I J` is
an isomorphism, as `L° = L` (`regZeroSetOverlapInteriorOpens_eq_top`). In this dimension the
relative orientation sheaf of `Y_IJ` in `regZeroSetOverlapSliceRelBoundaryIso` is not defined, and
`𝓞_IJ` takes its place. -/
theorem isIso_extendByZeroAdjunction_counit_app_regZeroSetOverlapSliceOrientationSheaf
    {I J : Finset A} (h : I ⊆ J) (hI : 𝒜.regLocusDim I = 0) :
    IsIso (((𝒜.regZeroSetOverlapInteriorOpens I J).extendByZeroAdjunction
      (ModuleCat.{w} k)).counit.app (𝒜.regZeroSetOverlapSliceOrientationSheaf k h)) :=
  Opens.isIso_extendByZeroAdjunction_counit_app _ fun _ hx ↦
    (hx (by rw [𝒜.regZeroSetOverlapInteriorOpens_eq_top h hI]; trivial)).elim

/-- **`regZeroSetOverlapSliceVirtualRelBoundaryIso` in dimension `0`**: for `I ⊆ J` with
`regLocusDim I = 0`, where `L° = L` and `W = V_I ⊓ V_J` misses `∂X`, the isomorphism
`regZeroSetOverlapSliceVirtualRelBoundaryIso k h` is the composite of

* the isomorphism of sheaves of `Γ_J`-invariant sections induced by the counit
  `j_! j^* 𝓞_IJ ≅ 𝓞_IJ` of the extension by zero from `L°`
  (`isIso_extendByZeroAdjunction_counit_app_regZeroSetOverlapSliceOrientationSheaf`);
* the absolute isomorphism `regZeroSetOverlapSliceVirtualOrientationIso k h`;
* the inverse of the restriction to `W` of `virtualOrientationRelBoundaryι`, an isomorphism since
  `W ≤ X ∖ ∂X` (`footprintOpensInfVirtualOrientationRelBoundaryIso`). -/
theorem regZeroSetOverlapSliceVirtualRelBoundaryIso_eq_of_regLocusDim_eq_zero {I J : Finset A}
    (h : I ⊆ J) (hI : 𝒜.regLocusDim I = 0) :
    haveI := 𝒜.isIso_extendByZeroAdjunction_counit_app_regZeroSetOverlapSliceOrientationSheaf k h hI
    𝒜.regZeroSetOverlapSliceVirtualRelBoundaryIso k h =
      invariantPushforwardMapIso (𝒜.regZeroSetOverlapFootprint h)
          (𝒜.regZeroSetOverlapFootprint_restrictAction h)
          (asIso (((𝒜.regZeroSetOverlapInteriorOpens I J).extendByZeroAdjunction
            (ModuleCat.{w} k)).counit.app (𝒜.regZeroSetOverlapSliceOrientationSheaf k h)))
          ((𝒜.regZeroSetOverlapSliceOrientationEquivariantStructure k
            h).isHom_extendByZeroRestrict_counit (𝒜.regZeroSetOverlapInteriorOpens I J)
            (𝒜.mapsTo_restrictAction_regZeroSetOverlapInteriorOpens h)) ≪≫
        𝒜.regZeroSetOverlapSliceVirtualOrientationIso k h ≪≫
        (𝒜.footprintOpensInfVirtualOrientationRelBoundaryIso k h hI).symm := by
  ext1
  rw [← cancel_mono (𝒜.footprintOpensInfVirtualOrientationRelBoundaryIso k h hI).hom]
  simp only [Iso.trans_hom, Iso.symm_hom, invariantPushforwardMapIso_hom, asIso_hom,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [footprintOpensInfVirtualOrientationRelBoundaryIso_hom,
    regZeroSetOverlapSliceVirtualRelBoundaryIso_hom_comp_map_virtualOrientationRelBoundaryι]

end DimensionZero

end TauCeti.ImplicitAtlasWithBoundary

end
