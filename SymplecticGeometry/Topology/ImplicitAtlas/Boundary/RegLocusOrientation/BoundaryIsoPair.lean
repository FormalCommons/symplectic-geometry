/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.Boundary.RegLocusOrientation.BoundaryMap
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.ManifoldBoundaryPair.Basic
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.BoundaryIsoPullback

/-!
# The boundary isomorphism of a regular locus through its manifold-with-boundary pair

Let `𝒜` be an implicit atlas with boundary (`TauCeti.ImplicitAtlasWithBoundary`, Pardon,
Definition 3.2.1) and `I` a finite set of indices. The regular locus `X_I^reg` with boundary
`X_I^reg ∩ ∂X_I` is a manifold with boundary (`isManifoldBoundaryPair_regLocus`), and the regular
locus `X'_I^reg` of the boundary atlas (Pardon, Definition 3.2.3) is a manifold with boundary in
the same way. The isomorphism `regLocusOrientationSheafBoundaryIso : j_I^* o_(X_I^reg) ≅
o_(X'_I^reg)` of `RegLocusOrientation/BoundaryMap.lean` is built from the manifold boundary of
`X_I^reg` through `regLocusBoundaryHomeomorph`. This file shows that it is also the boundary
isomorphism `TauCeti.IsManifoldBoundaryPair.orientationSheafBoundaryIso` of the pair of `X_I^reg`
(Pardon, Definition A.6.2), carried from `X_I^reg ∩ ∂X_I` to `X'_I^reg` along the homeomorphism
`θ` between them that sends each point to itself, with no sign.

## Main definitions and results

* `TauCeti.ImplicitAtlasWithBoundary.regLocusBoundaryAtlasHomeomorph I`: the homeomorphism `θ`
  from the regular locus of the boundary atlas at `I` onto `X_I^reg ∩ ∂X_I`, sending each point to
  itself in `T I`. Followed by the inclusion of `X_I^reg ∩ ∂X_I` into `X_I^reg`, it is the
  inclusion `j_I` (`isoOfHomeo_regLocusBoundaryAtlasHomeomorph_hom_comp`).
* `TauCeti.ImplicitAtlasWithBoundary.regLocusBoundaryAtlasHomeomorphPreimage I`: the same
  homeomorphism, with its codomain read as a subset of the subspace `X_I^reg`.
* `TauCeti.ImplicitAtlasWithBoundary.regLocusOrientationSheafBoundaryIso_hom_eq`:
  `regLocusOrientationSheafBoundaryIso` is the identification `j_I^* ≅ θ^* ι^*` of
  `TopCat.Sheaf.pullbackCompIsoOfEq`, `ι` the inclusion of the boundary of the pair, followed by
  `θ^*` of the boundary isomorphism of the pair of `X_I^reg` and the transport
  `orientationSheafPullbackIsoOfHomeomorphOfIsManifoldBoundaryPair` along `θ` to the pair of
  `X'_I^reg`.

## Implementation notes

Both isomorphisms are `SymplecticGeometry.orientationSheafBoundaryIsoOfHomeomorph` for two
homeomorphisms out of the manifold boundary of `X_I^reg`: `regLocusBoundaryHomeomorph` onto
`X'_I^reg`, and `TauCeti.IsManifoldBoundaryPair.boundaryHomeomorph` onto `X_I^reg ∩ ∂X_I`, which
is the former followed by `θ`. So the theorem is
`SymplecticGeometry.orientationSheafBoundaryIsoOfHomeomorph_hom_eq_of_homeomorph` for `θ`, once
the identifications of orientation sheaves of the two constructions are matched. Where
`regLocusDim I = 0` the regular locus of the boundary atlas is empty and there is nothing to show.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definitions 3.2.1,
  3.2.3 and A.6.2.
-/

public section

noncomputable section

open Set Topology CategoryTheory

universe w

namespace TauCeti.ImplicitAtlasWithBoundary

open SymplecticGeometry

variable {A : Type*} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type*} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type w} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type*} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  (𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d)

/-- **The regular locus of the boundary atlas is the boundary of the pair of `X_I^reg`.** The
homeomorphism from the regular locus of the boundary atlas at `I` onto `X_I^reg ∩ ∂X_I`, the
boundary of the manifold with boundary `isManifoldBoundaryPair_regLocus`, sending each point to
itself in `T I`. -/
def regLocusBoundaryAtlasHomeomorph (I : Finset A) :
    𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocus I ≃ₜ
      ↥(𝒜.regLocus I ∩ 𝒜.boundary I) :=
  ((Homeomorph.setCongr (𝒜.regLocus_toImplicitAtlasWithBoundary_boundaryAtlas I)).trans
    (Homeomorph.Set.preimageValInter _ _)).trans (Homeomorph.setCongr (Set.inter_comm _ _))

/-- `regLocusBoundaryAtlasHomeomorph` sends a point to itself. -/
@[simp]
theorem coe_regLocusBoundaryAtlasHomeomorph_apply (I : Finset A)
    (y : 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocus I) :
    (𝒜.regLocusBoundaryAtlasHomeomorph I y : T I) = (y : 𝒜.boundary I) := by
  simp [regLocusBoundaryAtlasHomeomorph]

/-- The inverse of `regLocusBoundaryAtlasHomeomorph` sends a point to itself. -/
@[simp]
theorem coe_regLocusBoundaryAtlasHomeomorph_symm_apply (I : Finset A)
    (x : ↥(𝒜.regLocus I ∩ 𝒜.boundary I)) :
    (((𝒜.regLocusBoundaryAtlasHomeomorph I).symm x : 𝒜.boundary I) : T I) = x := by
  simp [regLocusBoundaryAtlasHomeomorph]

/-- The homeomorphism `regLocusBoundaryAtlasHomeomorph`, followed by the inclusion of
`X_I^reg ∩ ∂X_I` into `X_I^reg`, is the inclusion `j_I = regLocusBoundaryAtlasInclusion I`. -/
theorem isoOfHomeo_regLocusBoundaryAtlasHomeomorph_hom_comp (I : Finset A) :
    (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _)
          (𝒜.regLocusBoundaryAtlasHomeomorph I)).hom ≫
        TopCat.ofHom (ContinuousMap.inclusion (𝒜.isManifoldBoundaryPair_regLocus I).subset) =
      TopCat.ofHom (𝒜.regLocusBoundaryAtlasInclusion I) := by
  ext y
  simp [coe_regLocusBoundaryAtlasInclusion_apply]

/-- **The regular locus of the boundary atlas as a subset of `X_I^reg`.** The homeomorphism
`regLocusBoundaryAtlasHomeomorph I`, with its codomain read as the preimage of
`X_I^reg ∩ ∂X_I` in the subspace `X_I^reg` (`Homeomorph.Set.preimageVal`); it sends each point to
itself. -/
def regLocusBoundaryAtlasHomeomorphPreimage (I : Finset A) :
    𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocus I ≃ₜ
      (Subtype.val ⁻¹' (𝒜.regLocus I ∩ 𝒜.boundary I) : Set (𝒜.regLocus I)) :=
  (𝒜.regLocusBoundaryAtlasHomeomorph I).trans
    (Homeomorph.Set.preimageVal (𝒜.isManifoldBoundaryPair_regLocus I).subset).symm

/-- `regLocusBoundaryAtlasHomeomorphPreimage` is `regLocusBoundaryAtlasInclusion` followed by the
inclusion into `X_I^reg`. -/
theorem coe_regLocusBoundaryAtlasHomeomorphPreimage_apply (I : Finset A)
    (y : 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocus I) :
    (𝒜.regLocusBoundaryAtlasHomeomorphPreimage I y : 𝒜.regLocus I) =
      𝒜.regLocusBoundaryAtlasInclusion I y := by
  ext
  rw [regLocusBoundaryAtlasHomeomorphPreimage, Homeomorph.trans_apply,
    Homeomorph.Set.preimageVal_symm_apply, coe_regLocusBoundaryAtlasInclusion_apply]
  exact 𝒜.coe_regLocusBoundaryAtlasHomeomorph_apply I y

/-- The inverse of `regLocusBoundaryAtlasHomeomorphPreimage`, followed by
`regLocusBoundaryAtlasInclusion`, is the inclusion into `X_I^reg`. -/
theorem regLocusBoundaryAtlasInclusion_regLocusBoundaryAtlasHomeomorphPreimage_symm_apply
    (I : Finset A)
    (x : (Subtype.val ⁻¹' (𝒜.regLocus I ∩ 𝒜.boundary I) : Set (𝒜.regLocus I))) :
    𝒜.regLocusBoundaryAtlasInclusion I ((𝒜.regLocusBoundaryAtlasHomeomorphPreimage I).symm x) =
      x := by
  rw [← coe_regLocusBoundaryAtlasHomeomorphPreimage_apply, Homeomorph.apply_symm_apply]

variable (k : Type w) [Ring k]

/-- **`regLocusOrientationSheafBoundaryIso` through the boundary isomorphism of the pair of
`X_I^reg`.** Write `h` for the manifold with boundary `(X_I^reg, X_I^reg ∩ ∂X_I)` of
`isManifoldBoundaryPair_regLocus`, `ι` for the inclusion of its boundary, `θ` for
`regLocusBoundaryAtlasHomeomorph I` and `j_I = θ ≫ ι` for `regLocusBoundaryAtlasInclusion I`. The
isomorphism `regLocusOrientationSheafBoundaryIso : j_I^* o_(X_I^reg) ≅ o_(X'_I^reg)` is the
identification `j_I^* ≅ θ^* ι^*` of `TopCat.Sheaf.pullbackCompIsoOfEq`, then `θ^*` of the boundary
isomorphism `h.orientationSheafBoundaryIso`, then the transport
`orientationSheafPullbackIsoOfHomeomorphOfIsManifoldBoundaryPair` along `θ` from the boundary of
`h` to the manifold with boundary of `X'_I^reg`; the dimensions `d + m_I - 1` and `d - 1 + m_I`
agree. At both ends the orientation sheaves of `X_I^reg` and `X'_I^reg` for their charts are
identified with those of their pairs by `IsManifoldBoundaryPair.orientationSheaf_def`. No sign
appears. -/
theorem regLocusOrientationSheafBoundaryIso_hom_eq (I : Finset A) :
    (𝒜.regLocusOrientationSheafBoundaryIso k I).hom =
      (TopCat.Sheaf.pullback (ModuleCat.{w} k)
          (TopCat.ofHom (𝒜.regLocusBoundaryAtlasInclusion I))).map
          (eqToHom ((𝒜.isManifoldBoundaryPair_regLocus I).orientationSheaf_def k).symm) ≫
      (TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
          (𝒜.isoOfHomeo_regLocusBoundaryAtlasHomeomorph_hom_comp I)).inv.app
          ((𝒜.isManifoldBoundaryPair_regLocus I).orientationSheaf k) ≫
        (TopCat.Sheaf.pullback (ModuleCat.{w} k)
          (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _)
            (𝒜.regLocusBoundaryAtlasHomeomorph I)).hom).map
          ((𝒜.isManifoldBoundaryPair_regLocus I).orientationSheafBoundaryIso k).hom ≫
        (IsManifoldBoundaryPair.orientationSheafPullbackIsoOfHomeomorphOfIsManifoldBoundaryPair k
          (𝒜.isManifoldBoundaryPair_regLocus I).boundary
          (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.isManifoldBoundaryPair_regLocus I)
          (by ring) (𝒜.regLocusBoundaryAtlasHomeomorph I)).hom ≫
        eqToHom ((𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.isManifoldBoundaryPair_regLocus
          I).orientationSheaf_def k) := by
  let h := 𝒜.isManifoldBoundaryPair_regLocus I
  let := 𝒜.regLocusChartedSpace I
  let := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace I
  by_cases hf : halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) = 0
  · -- the regular locus of the boundary atlas is empty
    have := 𝒜.isEmpty_regLocus_boundaryAtlas_of_eq_zero I hf
    exact TopCat.Sheaf.hom_ext_of_isEmpty _ _
  have := h.t2Space_boundary
  let := h.boundary.chartedSpace
  rw [regLocusOrientationSheafBoundaryIso_hom, regLocusOrientationSheafBoundaryMap_def,
    dite_eq_left hf, Adjunction.homEquiv_naturality_left_symm,
    orientationSheafBoundaryMapOfHomeomorph_def, Equiv.symm_apply_apply,
    orientationSheafBoundaryIsoOfHomeomorph_hom_eq_of_homeomorph k _ hf _ _ _ _ _
      (ι' := ContinuousMap.inclusion h.subset)
      (modelWithCornersHalfSpaceOrSelf.{w} (d + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ) - 1).toNat)
      (finrank_ker_halfSpaceFunctionalOrZero_toNat _) (h.boundaryHomeomorph hf)
      (𝒜.regLocusBoundaryAtlasHomeomorph I)
      (fun y ↦ Subtype.ext (by
        simp only [coe_regLocusBoundaryAtlasHomeomorph_apply, coe_regLocusBoundaryHomeomorph_apply]
        exact (h.coe_boundaryHomeomorph_apply hf y).symm))
      (fun y ↦ Subtype.ext (by simp [coe_regLocusBoundaryAtlasInclusion_apply])),
    IsManifoldBoundaryPair.orientationSheafBoundaryIso_of_ne_zero k h hf]
  rw [IsManifoldBoundaryPair.orientationSheafPullbackIsoOfHomeomorphOfIsManifoldBoundaryPair_def]
  -- pass from the pullback along `(TopCat.isoOfHomeo θ).hom` to that along `TopCat.ofHom θ`
  have hθ := TopCat.isoOfHomeo_hom (X := TopCat.of _) (Y := TopCat.of _)
    (𝒜.regLocusBoundaryAtlasHomeomorph I)
  have e : TopCat.ofHom (𝒜.regLocusBoundaryAtlasHomeomorph I).toContinuousMap ≫
      TopCat.ofHom (ContinuousMap.inclusion h.subset) =
        TopCat.ofHom (𝒜.regLocusBoundaryAtlasInclusion I) := by
    ext y
    simp [coe_regLocusBoundaryAtlasInclusion_apply]
  rw [Functor.congr_hom (congrArg (TopCat.Sheaf.pullback (ModuleCat.{w} k)) hθ),
    TopCat.Sheaf.pullbackCompIsoOfEq_inv_app_eq_inv_app_comp_eqToHom hθ]
  simp only [Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom, Functor.map_comp, Category.assoc,
    eqToHom_map, eqToHom_trans_assoc, eqToHom_trans]
  -- move the identification of the two readings of the orientation sheaf of `X_I^reg` past the
  -- identification `j_I^* ≅ θ^* ι^*`
  rw [reassoc_of% eqToHom_naturality
    (fun F ↦ (TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) e).inv.app F)
    (h.orientationSheaf_eq_halfSpaceModelWithCorners k hf)]
  simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id]
  -- `rfl`: the two sides differ in how the dimensions are written, `regLocusDim I` and that of
  -- the boundary atlas on one side and `(d + m_I).toNat` and `(d - 1 + m_I).toNat` on the
  -- other, and in the proofs inside `eqToHom`; the dimensions agree by `regLocusDim_def`
  rfl

end TauCeti.ImplicitAtlasWithBoundary

end
