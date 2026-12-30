/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.PartialComplex.OverlapSliceOrientation
public import SymplecticGeometry.Topology.ImplicitAtlas.VirtualOrientationBoundary
public import SymplecticGeometry.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# The zeros above `V_I ∩ V_J` off the boundary

Let `𝒜` be an implicit atlas with boundary `∂X = bd` on `X`, and `I ⊆ J`. As in
`PartialComplex/OverlapSliceOrientation.lean`, write `L` for the preimage in `Z_J` of the open
`footprintInter J I` of `V_J`, `Y_IJ = regLocusSlice h` for the slice of `X_J^reg` over
`X_I^reg`, charted as the slice of the normal coordinate `s_(J∖I)`
(`isNormalCoordinate_regLocusSlice`), `c = regZeroSetOverlapSliceMap h : L → Y_IJ` for the
inclusion, and `φ = regZeroSetOverlapFootprint h : L → W` for the footprint map to
`W = V_I ⊓ V_J`.

## Main definitions and results

* `TauCeti.ImplicitAtlasWithBoundary.coe_regZeroSetFootprint_mem_iff`: a point of `Z_J` has its
  footprint on `∂X` exactly when it lies on the boundary `∂X_J`. This follows from the axioms
  `boundary_empty` and `footprintMap_mem_boundary_iff` of Tau Ceti's implicit atlases with
  boundary.
* `TauCeti.ImplicitAtlasWithBoundary.regZeroSetOverlapInteriorOpens I J`: the open `L°` of `L` made
  of the points whose footprint in `X` is off `∂X` (`mem_regZeroSetOverlapInteriorOpens`).
* `TauCeti.ImplicitAtlasWithBoundary.map_regZeroSetOverlapSliceMap_interiorOpens`: `L°` is the
  preimage under `c` of the manifold interior of `Y_IJ`.
* `TauCeti.ImplicitAtlasWithBoundary.map_regZeroSetOverlapFootprint_baseInteriorOpens`: `L°` is
  the preimage under `φ` of the trace on `W` of the interior `X ∖ ∂X` (`baseInteriorOpens`).
* `TauCeti.ImplicitAtlasWithBoundary.regZeroSetOverlapInteriorOpens_eq_top`: where
  `dim X_I^reg = regLocusDim I` is `0`, `L° = L`, as `Y_IJ` then has no boundary.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition 3.2.1
  (implicit atlases with boundary) and Section 4.3 (the local computation of the partial
  virtual complexes), as context.
-/

public section

open CategoryTheory TopCat TopologicalSpace SymplecticGeometry

universe w

namespace TauCeti.ImplicitAtlasWithBoundary

variable {A : Type w} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type w} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type w} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type w} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  (𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d)

/-- A point of the regular zero set `Z_J` has its footprint on the boundary `∂X` exactly when it
lies on the boundary `∂X_J` of the thickening. -/
theorem coe_regZeroSetFootprint_mem_iff (J : Finset A) (x : 𝒜.regZeroSet J) :
    (𝒜.regZeroSetFootprint J x : X) ∈ bd ↔ ((x : 𝒜.regLocus J) : T J) ∈ 𝒜.boundary J := by
  rw [ImplicitAtlas.Core.coe_regZeroSetFootprint_apply, ← Set.mem_preimage, ← 𝒜.boundary_empty,
    𝒜.footprintMap_mem_boundary_iff]

/-- For `I ⊆ J`, **the open `L°` of the zeros above `V_I ∩ V_J` off the boundary**: the points of
the preimage `L` of `footprintInter J I` in `Z_J` whose footprint in `X` is not on the boundary
`∂X`. -/
def regZeroSetOverlapInteriorOpens (I J : Finset A) :
    Opens (TopCat.of ((Opens.map (ofHom (𝒜.regZeroSetFootprint J))).obj
      (𝒜.footprintInter J I))) :=
  ⟨{x | (𝒜.regZeroSetFootprint J x.val : X) ∉ bd},
    𝒜.isClosed_baseBoundary.isOpen_compl.preimage
      (continuous_subtypeVal.comp ((𝒜.regZeroSetFootprint J).continuous.comp
        continuous_subtypeVal))⟩

@[simp]
theorem mem_regZeroSetOverlapInteriorOpens {I J : Finset A}
    {x : TopCat.of ((Opens.map (ofHom (𝒜.regZeroSetFootprint J))).obj (𝒜.footprintInter J I))} :
    x ∈ 𝒜.regZeroSetOverlapInteriorOpens I J ↔ (𝒜.regZeroSetFootprint J x.val : X) ∉ bd :=
  Iff.rfl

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
        ((Opens.map (ofHom (ContinuousMap.subtypeVal
            ((𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J : Opens (TopCat.of X)) : Set X)))).obj
          𝒜.baseInteriorOpens) =
      𝒜.regZeroSetOverlapInteriorOpens I J := by
  ext x
  rw [Opens.map_coe, Set.mem_preimage, Opens.map_coe, Set.mem_preimage, SetLike.mem_coe,
    ConcreteCategory.hom_ofHom, ContinuousMap.subtypeVal_apply, mem_baseInteriorOpens,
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

end TauCeti.ImplicitAtlasWithBoundary

end
