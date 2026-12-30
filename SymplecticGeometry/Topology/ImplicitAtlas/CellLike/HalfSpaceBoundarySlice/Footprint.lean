/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Boundary.OrientationSheaf
public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.HalfSpaceBoundarySlice.Orientation
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Boundary.LocalHomeomorph
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.BoundaryIsoPullback
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Equivariant
import SymplecticGeometry.Topology.Sheaves.Pullback.Prism

/-!
# The footprint side of the sign of the slice comparison on the boundary slice

Let `σ` be a cell-like stratification of an implicit atlas with boundary `𝒜`, let `I ⊆ J`, and
write `m_I = ∑ α ∈ I, finrank ℝ (E α)`, `Y_J^t = σ.regStratumIic J t`,
`∂Y_J^t = σ.regStratumIio J t` and `C_IJ = 𝒜.regLocusSlice h`.
Where `f_I = halfSpaceFunctionalOrZero (dim t + m_I).toNat` is nonzero, `C' = Y_J^t ↓∩ C_IJ` is
charted on the half-space of `f_I` by the normal coordinate
`isNormalCoordinate_regStratumSlice_halfSpaceModelWithCorners`; write `∂C'` for its manifold
boundary, `j : ∂C' → C'` for the inclusion, `S` for the boundary slice
`{x : ∂Y_J^t | ↑x ∈ C'}`, `β : S ≃ₜ ∂C'` for
`SymplecticGeometry.IsNormalCoordinate.boundarySliceHomeomorph`, `D = ∂Y_J^t ↓∩ C_IJ`,
`φ_C : S ≃ₜ D` for `TauCeti.IsManifoldBoundaryPair.boundaryPreimageHomeomorph`, and `ψ'` for the
footprint map `regStratumSliceFootprintBoundary` of `S`.

This file reads, on `S`, the slice comparison `regStratumSliceNormalOrientationIso` of `C'`
restricted to `D`, followed by the boundary isomorphism
`TauCeti.IsManifoldBoundaryPair.orientationSheafBoundaryIso` of `Y_I^t`, as the slice isomorphism
of the half-space normal coordinate of `C'`, followed by the boundary isomorphism
`SymplecticGeometry.orientationSheafBoundaryIso` of `C'` and by the comparison
`regStratumBoundarySliceOrientationSheafIso` of the boundary slice.

## Main definitions and results

* `regStratumIioSliceInclusion`: the inclusion `D → C'`, as `ContinuousMap.restrictPreimage`;
  `coe_regStratumIioSliceInclusion` writes its function as `Set.restrictPreimage`, the form in
  which Mathlib's lemmas about `restrictPreimage` apply to it.
* `ofHom_regStratumIioSliceInclusion_comp_regLocusSliceInterFootprint`,
  `ofHom_regStratumIioSliceInclusion_comp_subtypeVal`: the squares of footprint maps and of
  inclusions that `D → C'` makes with the boundaries `∂Y_I^t → Y_I^t` and `∂Y_J^t → Y_J^t`.
* `ofHom_boundaryPreimageHomeomorph_comp_regStratumIioSliceInclusion`: the square
  `φ_C ≫ ι = β ≫ j` of inclusions and homeomorphisms on `S`.
* `regStratumIioSliceFootprintOrientationSheafMap`: the morphism of sheaves on `D` made of the
  slice comparison of `C'` restricted to `D` and the boundary isomorphism of `Y_I^t`.
* `pullback_map_regStratumSliceNormalOrientationIso_hom_comp_orientationSheafBoundaryIso_hom`:
  the statement above, as an equation of morphisms of sheaves of `k`-modules on `S`.

The proof follows
`TauCeti.ImplicitAtlasWithBoundary.regLocusFootprintBoundarySliceOrientationSheafMap_eq` of
`ImplicitAtlas/Boundary/SliceFootprint.lean`, which does the same for the slices of the
regular loci: it reads the slice comparison in half-space models
(`regStratumSliceNormalOrientationIso_hom_eq_halfSpaceModelWithCorners`), moves the boundary
isomorphism of `Y_I^t` to the manifold boundary
(`TauCeti.IsManifoldBoundaryPair.pullback_map_orientationSheafBoundaryIso_hom_comp`), and applies
the naturality of the boundary isomorphism under the local homeomorphism `C' → Y_I^t`
(`SymplecticGeometry.orientationSheafBoundaryIso_hom_naturality`). The transport along `β` is
then compared with the footprint maps by
`SymplecticGeometry.orientationSheafPullbackIsoOfFinrankEq_comp_of_eq`, and the identifications of
iterated pullbacks that are left by `TopCat.Sheaf.pullbackCompIsoOfComm_hom_app_hexagon`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, §6.1
  (Definition 6.1.6) and Appendix A.6.
-/

public section

noncomputable section

open CategoryTheory Set Topology TopCat SymplecticGeometry TensorProduct Set.Notation

universe u

namespace TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

variable {A : Type u} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type u} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type u} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type u} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d} {S : Type*} [Preorder S]
  {dim : S → ℤ} {bdS : LowerSet S} (σ : 𝒜.CellLikeStratification S dim bdS)
  (k : Type u) [CommRing k]

/-- The inclusion `∂Y_J^t ↓∩ C_IJ → Y_J^t ↓∩ C_IJ` of the slice of the boundary of a closed
stratum into the slice of the closed stratum: `ContinuousMap.restrictPreimage` of the inclusion
`∂Y_J^t → Y_J^t` to `Y_J^t ↓∩ C_IJ`. It is stated with source `∂Y_J^t ↓∩ C_IJ`, the source of
the footprint map `regLocusSliceInterFootprint` of the boundary, rather than the preimage that
`ContinuousMap.restrictPreimage` has. That source equals the preimage only by unfolding, so
Mathlib's lemmas about `Set.restrictPreimage` reach this map through
`coe_regStratumIioSliceInclusion`. -/
abbrev regStratumIioSliceInclusion {I J : Finset A} (h : I ⊆ J) (t : S) :
    C(σ.regStratumIio J t ↓∩ 𝒜.regLocusSlice h, σ.regStratumIic J t ↓∩ 𝒜.regLocusSlice h) :=
  (ContinuousMap.inclusion (σ.isManifoldBoundaryPair_regStratumIic J t).subset).restrictPreimage
    (σ.regStratumIic J t ↓∩ 𝒜.regLocusSlice h)

/-- The function underlying `regStratumIioSliceInclusion` is `Set.restrictPreimage` of the
inclusion `∂Y_J^t → Y_J^t` to `Y_J^t ↓∩ C_IJ`. -/
theorem coe_regStratumIioSliceInclusion {I J : Finset A} (h : I ⊆ J) (t : S) :
    ⇑(σ.regStratumIioSliceInclusion h t) =
      (σ.regStratumIic J t ↓∩ 𝒜.regLocusSlice h).restrictPreimage
        (Set.inclusion (σ.isManifoldBoundaryPair_regStratumIic J t).subset) :=
  (rfl)

/-- `regStratumIioSliceInclusion` keeps the underlying point of the regular locus. -/
@[simp]
theorem coe_coe_regStratumIioSliceInclusion_apply {I J : Finset A} (h : I ⊆ J) (t : S)
    (x : σ.regStratumIio J t ↓∩ 𝒜.regLocusSlice h) :
    ((σ.regStratumIioSliceInclusion h t x : σ.regStratumIic J t) : 𝒜.regLocus J) = x :=
  (rfl)

/-- The square of footprint maps on the slice of the boundary of a closed stratum, in `TopCat`:
the inclusion `ι : D → C'` followed by the footprint map `ψ_C : C' → Y_I^t` is the footprint map
`ψ_D : D → ∂Y_I^t` followed by the inclusion `i_I : ∂Y_I^t → Y_I^t`. -/
theorem ofHom_regStratumIioSliceInclusion_comp_regLocusSliceInterFootprint {I J : Finset A}
    (h : I ⊆ J) (t : S) :
    ofHom (σ.regStratumIioSliceInclusion h t) ≫
        ofHom (𝒜.regLocusSliceInterFootprint h
          (σ.regLocusSliceFootprint_mem_regStratumIic_iff h t)) =
      ofHom (𝒜.regLocusSliceInterFootprint h
          (σ.regLocusSliceFootprint_mem_regStratumIio_iff h t)) ≫
        ofHom (ContinuousMap.inclusion (σ.isManifoldBoundaryPair_regStratumIic I t).subset) := by
  ext x : 1
  apply Subtype.ext
  simp only [hom_comp, hom_ofHom, ContinuousMap.comp_apply,
    coe_regLocusSliceInterFootprint_apply, ContinuousMap.coe_inclusion, Set.coe_inclusion]
  exact congrArg (𝒜.regLocusSliceFootprint h)
    (Subtype.ext (σ.coe_coe_regStratumIioSliceInclusion_apply h t x))

/-- The square of inclusions on the slice of the boundary of a closed stratum, in `TopCat`: the
inclusion `ι : D → C'` followed by the inclusion `i_C : C' → Y_J^t` is the inclusion
`i_D : D → ∂Y_J^t` followed by the inclusion `i_J : ∂Y_J^t → Y_J^t`. -/
theorem ofHom_regStratumIioSliceInclusion_comp_subtypeVal {I J : Finset A} (h : I ⊆ J) (t : S) :
    ofHom (σ.regStratumIioSliceInclusion h t) ≫
        ofHom (ContinuousMap.subtypeVal (σ.regStratumIic J t ↓∩ 𝒜.regLocusSlice h)) =
      ofHom (ContinuousMap.subtypeVal (σ.regStratumIio J t ↓∩ 𝒜.regLocusSlice h)) ≫
        ofHom (ContinuousMap.inclusion (σ.isManifoldBoundaryPair_regStratumIic J t).subset) := by
  ext x : 1
  exact Subtype.ext (by simp)

/-- The square that the boundary slice makes with the slice of the boundary of a closed stratum,
in `TopCat`: for `I ⊆ J` with `f_I = halfSpaceFunctionalOrZero (dim t + m_I).toNat ≠ 0`, the
homeomorphism `φ_C : S ≃ₜ D` of `TauCeti.IsManifoldBoundaryPair.boundaryPreimageHomeomorph`
followed by the inclusion `ι : D → C'` is the homeomorphism `β : S ≃ₜ ∂C'` of
`SymplecticGeometry.IsNormalCoordinate.boundarySliceHomeomorph` followed by the inclusion
`j : ∂C' → C'` of the manifold boundary of `C'` for the half-space model of `f_I`. -/
theorem ofHom_boundaryPreimageHomeomorph_comp_regStratumIioSliceInclusion {I J : Finset A}
    (h : I ⊆ J) (t : S) (hf : halfSpaceFunctionalOrZero.{u}
      (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat ≠ 0) :
    letI := (σ.isManifoldBoundaryPair_regStratumIic J t).chartedSpace
    letI := (σ.isNormalCoordinate_regStratumSlice_halfSpaceModelWithCorners h t hf).chartedSpace
    ofHom ((σ.isManifoldBoundaryPair_regStratumIic J t).boundaryPreimageHomeomorph
          (halfSpaceFunctionalOrZero_toNat_add_sum_finrank_ne_zero_of_subset h (dim t) hf)
          (𝒜.regLocusSlice h)).toContinuousMap ≫
        ofHom (σ.regStratumIioSliceInclusion h t) =
      ofHom (σ.isNormalCoordinate_regStratumSlice_halfSpaceModelWithCorners h t
          hf).boundarySliceHomeomorph.toContinuousMap ≫
        ofHom (ContinuousMap.subtypeVal
          (((halfSpaceFunctionalOrZero (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat
            ).halfSpaceModelWithCorners hf).boundary
              (σ.regStratumIic J t ↓∩ 𝒜.regLocusSlice h))) := by
  ext x : 1
  refine Subtype.ext (Subtype.ext ?_)
  simp

/-- **The slice comparison of a closed stratum, followed by the boundary isomorphism at `I`, on
the slice of its boundary.** Let `I ⊆ J`, `C' = Y_J^t ↓∩ C_IJ` and `D = ∂Y_J^t ↓∩ C_IJ`, write
`ι : D → C'`, `i_C : C' → Y_J^t` and `i_I : ∂Y_I^t → Y_I^t` for the inclusions, `ψ_C` and
`ψ_D` for the footprint maps of `C'` and `D`, and `Λ = k ⊗ o(E_(J∖I))`. This is the morphism of
sheaves of `k`-modules on `D`, from `ι^* Hom(Λ, i_C^* o_(Y_J^t))` to `ψ_D^* o_(∂Y_I^t)`, made of
`ι^*` of the forward map of `regStratumSliceNormalOrientationIso`, the identification
`ι^* ψ_C^* ≅ ψ_D^* i_I^*` of the square
`ofHom_regStratumIioSliceInclusion_comp_regLocusSliceInterFootprint`, and `ψ_D^*` of the
boundary isomorphism `TauCeti.IsManifoldBoundaryPair.orientationSheafBoundaryIso` of `Y_I^t`
(`regStratumIioSliceFootprintOrientationSheafMap_def`). -/
def regStratumIioSliceFootprintOrientationSheafMap {I J : Finset A} (h : I ⊆ J) (t : S) :
    (Sheaf.pullback (ModuleCat.{u} k) (ofHom (σ.regStratumIioSliceInclusion h t))).obj
        ((sheafCompose _ (ihom (ModuleCat.of k
          (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))).obj
          ((Sheaf.pullback (ModuleCat.{u} k)
            (ofHom (ContinuousMap.subtypeVal (σ.regStratumIic J t ↓∩ 𝒜.regLocusSlice h)))).obj
            ((σ.isManifoldBoundaryPair_regStratumIic J t).orientationSheaf k))) ⟶
      (Sheaf.pullback (ModuleCat.{u} k) (ofHom (𝒜.regLocusSliceInterFootprint h
          (σ.regLocusSliceFootprint_mem_regStratumIio_iff h t)))).obj
        ((σ.isManifoldBoundaryPair_regStratumIic I t).boundary.orientationSheaf k) :=
  (Sheaf.pullback (ModuleCat.{u} k) (ofHom (σ.regStratumIioSliceInclusion h t))).map
      (σ.regStratumSliceNormalOrientationIso k h t).hom ≫
    (Sheaf.pullbackCompIsoOfComm (ModuleCat.{u} k)
        (σ.ofHom_regStratumIioSliceInclusion_comp_regLocusSliceInterFootprint h t)).hom.app
      ((σ.isManifoldBoundaryPair_regStratumIic I t).orientationSheaf k) ≫
    (Sheaf.pullback (ModuleCat.{u} k) (ofHom (𝒜.regLocusSliceInterFootprint h
        (σ.regLocusSliceFootprint_mem_regStratumIio_iff h t)))).map
      ((σ.isManifoldBoundaryPair_regStratumIic I t).orientationSheafBoundaryIso k).hom

/-- `regStratumIioSliceFootprintOrientationSheafMap` is `ι^*` of the slice comparison of `C'`,
followed by the identification of the square of footprint maps and `ψ_D^*` of the boundary
isomorphism of `Y_I^t`. -/
theorem regStratumIioSliceFootprintOrientationSheafMap_def {I J : Finset A} (h : I ⊆ J)
    (t : S) :
    σ.regStratumIioSliceFootprintOrientationSheafMap k h t =
      (Sheaf.pullback (ModuleCat.{u} k) (ofHom (σ.regStratumIioSliceInclusion h t))).map
          (σ.regStratumSliceNormalOrientationIso k h t).hom ≫
        (Sheaf.pullbackCompIsoOfComm (ModuleCat.{u} k)
            (σ.ofHom_regStratumIioSliceInclusion_comp_regLocusSliceInterFootprint h t)).hom.app
          ((σ.isManifoldBoundaryPair_regStratumIic I t).orientationSheaf k) ≫
        (Sheaf.pullback (ModuleCat.{u} k) (ofHom (𝒜.regLocusSliceInterFootprint h
            (σ.regLocusSliceFootprint_mem_regStratumIio_iff h t)))).map
          ((σ.isManifoldBoundaryPair_regStratumIic I t).orientationSheafBoundaryIso k).hom :=
  (rfl)

/-- A step of the proof below: `ψ'^*` of
`TauCeti.IsManifoldBoundaryPair.pullback_map_orientationSheafBoundaryIso_hom_comp` for `Y_I^t`,
split into its factors, with the instances of the statement below. -/
private theorem pullback_map_orientationSheafBoundaryIso_hom_comp_regStratumIic {I J : Finset A}
    (h : I ⊆ J) (t : S) (hf : halfSpaceFunctionalOrZero.{u}
      (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat ≠ 0) :
    letI := (σ.isManifoldBoundaryPair_regStratumIic I t).chartedSpace
    letI := (σ.isManifoldBoundaryPair_regStratumIic I t).boundary.chartedSpace
    (Sheaf.pullback (ModuleCat.{u} k) (ofHom (σ.regStratumSliceFootprintBoundary h t hf))).map
        ((Sheaf.pullback (ModuleCat.{u} k) (ofHom ((σ.isManifoldBoundaryPair_regStratumIic I
          t).boundaryHomeomorph hf).toContinuousMap)).map
          ((σ.isManifoldBoundaryPair_regStratumIic I t).orientationSheafBoundaryIso k).hom) ≫
      (Sheaf.pullback (ModuleCat.{u} k) (ofHom (σ.regStratumSliceFootprintBoundary h t hf))).map
        ((Sheaf.pullback (ModuleCat.{u} k) (ofHom ((σ.isManifoldBoundaryPair_regStratumIic I
          t).boundaryHomeomorph hf).toContinuousMap)).map
          (eqToHom ((σ.isManifoldBoundaryPair_regStratumIic I t).boundary.orientationSheaf_def
            k))) ≫
      (Sheaf.pullback (ModuleCat.{u} k) (ofHom (σ.regStratumSliceFootprintBoundary h t hf))).map
        (orientationSheafPullbackIsoOfFinrankEq k _
          (modelWithCornersHalfSpaceOrSelf.{u}
            (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ) - 1).toNat)
          (finrank_ker_halfSpaceFunctionalOrZero_toNat
            (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)))
          ((σ.isManifoldBoundaryPair_regStratumIic I t).boundaryHomeomorph hf)).hom =
    (Sheaf.pullback (ModuleCat.{u} k) (ofHom (σ.regStratumSliceFootprintBoundary h t hf))).map
      ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k)
          (f := ofHom ((σ.isManifoldBoundaryPair_regStratumIic I t).boundaryHomeomorph
            hf).toContinuousMap)
          (g := ofHom (ContinuousMap.inclusion
            (σ.isManifoldBoundaryPair_regStratumIic I t).subset))
          (h := ofHom (ContinuousMap.subtypeVal
            (((halfSpaceFunctionalOrZero (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat
              ).halfSpaceModelWithCorners hf).boundary (σ.regStratumIic I t))))
          (TopCat.isoOfHomeo_hom_comp_ofHom_eq_ofHom_subtypeVal _ fun y ↦ Subtype.ext
            ((σ.isManifoldBoundaryPair_regStratumIic I t).coe_boundaryHomeomorph_apply hf
              y))).hom.app
          ((σ.isManifoldBoundaryPair_regStratumIic I t).orientationSheaf k) ≫
        (Sheaf.pullback (ModuleCat.{u} k) (ofHom (ContinuousMap.subtypeVal
            (((halfSpaceFunctionalOrZero (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat
              ).halfSpaceModelWithCorners hf).boundary (σ.regStratumIic I t))))).map
          (eqToHom (IsManifoldBoundaryPair.orientationSheaf_eq_halfSpaceModelWithCorners k
            (σ.isManifoldBoundaryPair_regStratumIic I t) hf)) ≫
        (orientationSheafBoundaryIso k (σ.regStratumIic I t) hf
          (finrank_eq_sub_one_add_one_of_halfSpaceFunctionalOrZero_ne_zero hf)).hom) := by
  rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp_assoc]
  exact congrArg _ (IsManifoldBoundaryPair.pullback_map_orientationSheafBoundaryIso_hom_comp k
    (σ.isManifoldBoundaryPair_regStratumIic I t) hf)

/-- **The footprint side of the sign of the slice comparison on the boundary slice.** Let
`I ⊆ J` with `f_I = halfSpaceFunctionalOrZero (dim t + m_I).toNat ≠ 0`, and let `C'`, `∂C'`,
`j`, `S`, `β`, `D`, `φ_C` and `ψ'` be as in the module docstring; write `ι : D → C'` for the
inclusion, `ψ_C` and `ψ_D` for the footprint maps of `C'` and `D`, `i_I : ∂Y_I^t → Y_I^t` for
the inclusion, `φ_I` for `boundaryHomeomorph` of `Y_I^t`, and `h'` for the half-space normal
coordinate of `C'`. Then two morphisms of sheaves of `k`-modules on `S`, from
`φ_C^* ι^* Hom(k ⊗ o(E_(J∖I)), o_(Y_J^t)|_(C'))` to
`ψ'^* o_(∂Y_I^t)`, agree, `o_(∂Y_I^t)` being the orientation sheaf of the manifold boundary of
`Y_I^t` for the half-space model of `f_I`, charted on `ker f_I`:

* `φ_C^*` of `regStratumIioSliceFootprintOrientationSheafMap`, that is, of `ι^*` of the forward
  map of `regStratumSliceNormalOrientationIso`, followed by the identification
  `ι^* ψ_C^* ≅ ψ_D^* i_I^*` and `ψ_D^*` of the boundary isomorphism
  `TauCeti.IsManifoldBoundaryPair.orientationSheafBoundaryIso` of `Y_I^t`; then the
  identification `φ_C^* ψ_D^* ≅ ψ'^* φ_I^*` and `ψ'^*` of the transport
  `orientationSheafPullbackIsoOfFinrankEq` along `φ_I`, which make up
  `regStratumBoundarySliceFootprintOrientationSheafIso`;
* the identification `φ_C^* ι^* ≅ β^* j^*` of the square
  `ofHom_boundaryPreimageHomeomorph_comp_regStratumIioSliceInclusion`, then `β^*` of `j^*` of
  the slice isomorphism
  `SymplecticGeometry.IsNormalCoordinate.sliceOrientationSheafIso` of `h'` (after the reading
  `TauCeti.IsManifoldBoundaryPair.orientationSheaf_eq_halfSpaceModelWithCorners` of the
  orientation sheaf of `Y_J^t`) followed by the boundary isomorphism
  `SymplecticGeometry.orientationSheafBoundaryIso` of `C'`; and last the comparison
  `regStratumBoundarySliceOrientationSheafIso`.

There is no sign. -/
theorem pullback_map_regStratumSliceNormalOrientationIso_hom_comp_orientationSheafBoundaryIso_hom
    {I J : Finset A} (h : I ⊆ J) (t : S) (hf : halfSpaceFunctionalOrZero.{u}
      (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat ≠ 0) :
    letI := (σ.isManifoldBoundaryPair_regStratumIic J t).chartedSpace
    letI := (σ.isManifoldBoundaryPair_regStratumIic I t).chartedSpace
    letI := (σ.isManifoldBoundaryPair_regStratumIic I t).boundary.chartedSpace
    letI := (σ.isNormalCoordinate_regStratumSlice_halfSpaceModelWithCorners h t hf).chartedSpace
    letI := (σ.isNormalCoordinate_regStratumSlice_halfSpaceModelWithCorners h t
      hf).boundary.chartedSpace
    (Sheaf.pullback (ModuleCat.{u} k) (ofHom ((σ.isManifoldBoundaryPair_regStratumIic J
        t).boundaryPreimageHomeomorph
          (halfSpaceFunctionalOrZero_toNat_add_sum_finrank_ne_zero_of_subset h (dim t) hf)
          (𝒜.regLocusSlice h)).toContinuousMap)).map
        (σ.regStratumIioSliceFootprintOrientationSheafMap k h t) ≫
      (σ.regStratumBoundarySliceFootprintOrientationSheafIso k h t hf).hom =
    (Sheaf.pullbackCompIsoOfComm (ModuleCat.{u} k)
        (σ.ofHom_boundaryPreimageHomeomorph_comp_regStratumIioSliceInclusion h t hf)).hom.app
        ((sheafCompose _ (ihom (ModuleCat.of k
          (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))).obj
          ((Sheaf.pullback (ModuleCat.{u} k)
            (ofHom (ContinuousMap.subtypeVal (σ.regStratumIic J t ↓∩ 𝒜.regLocusSlice h)))).obj
            ((σ.isManifoldBoundaryPair_regStratumIic J t).orientationSheaf k))) ≫
      (Sheaf.pullback (ModuleCat.{u} k)
          (ofHom (σ.isNormalCoordinate_regStratumSlice_halfSpaceModelWithCorners h t
            hf).boundarySliceHomeomorph.toContinuousMap)).map
        ((Sheaf.pullback (ModuleCat.{u} k) (ofHom (ContinuousMap.subtypeVal
            (((halfSpaceFunctionalOrZero (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat
              ).halfSpaceModelWithCorners hf).boundary
                (σ.regStratumIic J t ↓∩ 𝒜.regLocusSlice h))))).map
            ((sheafCompose _ (ihom (ModuleCat.of k
                (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))).map
                ((Sheaf.pullback (ModuleCat.{u} k) (ofHom (ContinuousMap.subtypeVal
                    (σ.regStratumIic J t ↓∩ 𝒜.regLocusSlice h)))).map
                  (eqToHom (IsManifoldBoundaryPair.orientationSheaf_eq_halfSpaceModelWithCorners k
                    (σ.isManifoldBoundaryPair_regStratumIic J t)
                    (halfSpaceFunctionalOrZero_toNat_add_sum_finrank_ne_zero_of_subset h (dim t)
                      hf)))) ≫
              ((σ.isNormalCoordinate_regStratumSlice_halfSpaceModelWithCorners h t
                hf).sliceOrientationSheafIso k).hom) ≫
          (orientationSheafBoundaryIso k (σ.regStratumIic J t ↓∩ 𝒜.regLocusSlice h) hf
            (finrank_eq_sub_one_add_one_of_halfSpaceFunctionalOrZero_ne_zero hf)).hom) ≫
      (σ.regStratumBoundarySliceOrientationSheafIso k h t hf).hom := by
  -- no `let` for the charts: the lemmas below state them in full, and `rw` does not unfold a
  -- local definition to match them
  -- the boundary isomorphism of `Y_I^t`, read back on its manifold boundary
  have hB := σ.pullback_map_orientationSheafBoundaryIso_hom_comp_regStratumIic k h t hf
  rw [regStratumIioSliceFootprintOrientationSheafMap_def,
    regStratumBoundarySliceFootprintOrientationSheafIso_hom]
  simp only [Functor.map_comp, Category.assoc]
  -- move the boundary isomorphism of `Y_I^t` past the identification `φ_C^* ψ_D^* ≅ ψ'^* φ_I^*`
  rw [← Functor.comp_map (Sheaf.pullback (ModuleCat.{u} k) (ofHom (𝒜.regLocusSliceInterFootprint h
    (σ.regLocusSliceFootprint_mem_regStratumIio_iff h t)))), NatTrans.naturality_assoc,
    Functor.comp_map]
  rw [hB, σ.regStratumSliceNormalOrientationIso_hom_eq_halfSpaceModelWithCorners k h t hf]
  simp only [Functor.map_comp, Category.assoc]
  -- the readings of the orientation sheaf of `Y_I^t` in its half-space model cancel
  generalize IsManifoldBoundaryPair.orientationSheaf_eq_halfSpaceModelWithCorners k
    (σ.isManifoldBoundaryPair_regStratumIic I t) hf = pI
  generalize (σ.isManifoldBoundaryPair_regStratumIic I t).orientationSheaf k = OI at pI ⊢
  subst pI
  simp only [eqToHom_refl, CategoryTheory.Functor.map_id, Category.id_comp]
  -- on the right, move the reading of `Y_J^t` and the slice isomorphism of `C'` to the front
  rw [← Functor.comp_map (letI := (σ.isManifoldBoundaryPair_regStratumIic J t).chartedSpace
    letI := (σ.isNormalCoordinate_regStratumSlice_halfSpaceModelWithCorners h t hf).chartedSpace
    Sheaf.pullback (ModuleCat.{u} k) (ofHom (ContinuousMap.subtypeVal
      (((halfSpaceFunctionalOrZero (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat
        ).halfSpaceModelWithCorners hf).boundary (σ.regStratumIic J t ↓∩ 𝒜.regLocusSlice h))))),
    ← NatTrans.naturality_assoc,
    ← Functor.comp_map (letI := (σ.isManifoldBoundaryPair_regStratumIic J t).chartedSpace
    letI := (σ.isNormalCoordinate_regStratumSlice_halfSpaceModelWithCorners h t hf).chartedSpace
    Sheaf.pullback (ModuleCat.{u} k) (ofHom (ContinuousMap.subtypeVal
      (((halfSpaceFunctionalOrZero (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat
        ).halfSpaceModelWithCorners hf).boundary (σ.regStratumIic J t ↓∩ 𝒜.regLocusSlice h))))),
    ← NatTrans.naturality_assoc]
  simp only [Functor.comp_map]
  refine whisker_eq _ (whisker_eq _ ?_)
  -- the naturality of the boundary isomorphism under the footprint map `ψ_C : C' → Y_I^t`, solved
  -- for the boundary isomorphism of `C'`
  have hN :=
    letI := (σ.isManifoldBoundaryPair_regStratumIic J t).chartedSpace
    letI := (σ.isManifoldBoundaryPair_regStratumIic I t).chartedSpace
    letI := (σ.isNormalCoordinate_regStratumSlice_halfSpaceModelWithCorners h t hf).chartedSpace
    orientationSheafBoundaryIso_hom_naturality k hf
      (finrank_eq_sub_one_add_one_of_halfSpaceFunctionalOrZero_ne_zero hf)
      (M := ↥(σ.regStratumIic J t ↓∩ 𝒜.regLocusSlice h)) (M' := ↥(σ.regStratumIic I t))
      (𝒜.regLocusSliceInterFootprint h (σ.regLocusSliceFootprint_mem_regStratumIic_iff h t))
      (𝒜.isLocalHomeomorph_regLocusSliceInterFootprint h
        (σ.regLocusSliceFootprint_mem_regStratumIic_iff h t))
  rw [← Functor.mapIso_hom, ← Iso.eq_inv_comp, Functor.mapIso_inv] at hN
  rw [hN]
  simp only [Functor.map_comp, Category.assoc]
  rw [← Functor.comp_map (letI := (σ.isManifoldBoundaryPair_regStratumIic J t).chartedSpace
    letI := (σ.isNormalCoordinate_regStratumSlice_halfSpaceModelWithCorners h t hf).chartedSpace
    Sheaf.pullback (ModuleCat.{u} k) (ofHom (ContinuousMap.subtypeVal
      (((halfSpaceFunctionalOrZero (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat
        ).halfSpaceModelWithCorners hf).boundary (σ.regStratumIic J t ↓∩ 𝒜.regLocusSlice h))))),
    ← NatTrans.naturality_assoc]
  simp only [Functor.comp_map]
  refine whisker_eq _ ?_
  -- the transport along `β` after the isomorphism of `∂ψ_C` is the isomorphism of `ψ'`
  rw [regStratumBoundarySliceOrientationSheafIso_def, Iso.trans_hom, Iso.symm_hom,
    reassoc_of% (letI := (σ.isManifoldBoundaryPair_regStratumIic J t).chartedSpace
      letI := (σ.isManifoldBoundaryPair_regStratumIic I t).chartedSpace
      letI := (σ.isNormalCoordinate_regStratumSlice_halfSpaceModelWithCorners h t hf).chartedSpace
      letI := (σ.isNormalCoordinate_regStratumSlice_halfSpaceModelWithCorners h t
        hf).boundary.chartedSpace
      orientationSheafPullbackIsoOfFinrankEq_comp_of_eq k _ _ _ _ _ _
        ((𝒜.isLocalHomeomorph_regLocusSliceInterFootprint h
          _).isLocalHomeomorph_restrictModelWithCornersBoundary _ _ rfl)
        (σ.isLocalHomeomorph_regStratumSliceFootprintBoundary h t hf)
        (σ.restrictModelWithCornersBoundary_boundarySliceHomeomorph_apply h t hf)), Iso.hom_inv_id,
    Category.comp_id, Sheaf.pullbackCompIsoOfEq_hom_naturality]
  simp only [← Category.assoc]
  congr 1
  -- what is left are two identifications of the pullbacks along equal composites
  exact
    letI := (σ.isManifoldBoundaryPair_regStratumIic J t).chartedSpace
    letI := (σ.isManifoldBoundaryPair_regStratumIic I t).chartedSpace
    letI := (σ.isNormalCoordinate_regStratumSlice_halfSpaceModelWithCorners h t hf).chartedSpace
    Sheaf.pullbackCompIsoOfComm_hom_app_hexagon
      (ofHom ((σ.isManifoldBoundaryPair_regStratumIic J t).boundaryPreimageHomeomorph
        (halfSpaceFunctionalOrZero_toNat_add_sum_finrank_ne_zero_of_subset h (dim t) hf)
        (𝒜.regLocusSlice h)).toContinuousMap)
      (ofHom (σ.regStratumIioSliceInclusion h t))
      (ofHom (𝒜.regLocusSliceInterFootprint h
        (σ.regLocusSliceFootprint_mem_regStratumIic_iff h t)))
      (ofHom (𝒜.regLocusSliceInterFootprint h
        (σ.regLocusSliceFootprint_mem_regStratumIio_iff h t)))
      (ofHom (ContinuousMap.inclusion (σ.isManifoldBoundaryPair_regStratumIic I t).subset))
      (ofHom (σ.regStratumSliceFootprintBoundary h t hf))
      (ofHom ((σ.isManifoldBoundaryPair_regStratumIic I t).boundaryHomeomorph hf).toContinuousMap)
      (ofHom (ContinuousMap.subtypeVal
        (((halfSpaceFunctionalOrZero (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat
          ).halfSpaceModelWithCorners hf).boundary (σ.regStratumIic I t))))
      (ofHom (σ.isNormalCoordinate_regStratumSlice_halfSpaceModelWithCorners h t
        hf).boundarySliceHomeomorph.toContinuousMap)
      (ofHom (ContinuousMap.subtypeVal
        (((halfSpaceFunctionalOrZero (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat
          ).halfSpaceModelWithCorners hf).boundary (σ.regStratumIic J t ↓∩ 𝒜.regLocusSlice h))))
      (ofHom ((𝒜.isLocalHomeomorph_regLocusSliceInterFootprint h
        (σ.regLocusSliceFootprint_mem_regStratumIic_iff h t)).restrictModelWithCornersBoundary
        ((halfSpaceFunctionalOrZero (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat
          ).halfSpaceModelWithCorners hf)
        ((halfSpaceFunctionalOrZero (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat
          ).halfSpaceModelWithCorners hf) rfl))
      _ _ _ _ _ _ _

end TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

end
