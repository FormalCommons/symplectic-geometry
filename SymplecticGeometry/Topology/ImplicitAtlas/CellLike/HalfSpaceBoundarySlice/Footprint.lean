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

/-!
# The footprint side of the sign of the slice comparison on the boundary slice

Let `σ` be a cell-like stratification of an implicit atlas with boundary `𝒜`, let `I ⊆ J`, and
write `Y_J^t = σ.regStratumIic J t`, `∂Y_J^t = σ.regStratumIio J t` and `C_IJ = 𝒜.regLocusSlice h`.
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

## Main results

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
(`SymplecticGeometry.orientationSheafBoundaryIso_hom_naturality`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, §6.1
  (Definition 6.1.6) and Appendix A.6.
-/

public section

noncomputable section

open CategoryTheory Set Topology TopCat SymplecticGeometry TensorProduct Set.Notation

universe u

namespace SymplecticGeometry

/-- **The transport along a homeomorphism after the isomorphism of a local homeomorphism.** Let
`φ : M ≃ₜ N` be a homeomorphism and `ψ : N → P`, `ψ' : M → P` local homeomorphisms with
`ψ ∘ φ = ψ'`, the spaces charted with corners on the same `E`, with models `I₁`, `I₂` and `I'`.
Then `φ^*` of the isomorphism `ψ^* 𝔬_P ≅ 𝔬_N` of `orientationSheafPullbackIsoOfIsLocalHomeomorph`,
followed by the transport `φ^* 𝔬_N ≅ 𝔬_M` of `orientationSheafPullbackIsoOfFinrankEq`, is the
identification `φ^* ψ^* ≅ ψ'^*` of `TopCat.Sheaf.pullbackCompIsoOfEq` followed by the isomorphism
`ψ'^* 𝔬_P ≅ 𝔬_M`. -/
theorem orientationSheafPullbackIsoOfFinrankEq_comp_of_eq (k : Type u) [Ring k] {M N P : Type u}
    [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P] [T2Space M] [T2Space N]
    [T2Space P] {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H₁ H₂ H' : Type*} [TopologicalSpace H₁] [TopologicalSpace H₂] [TopologicalSpace H']
    (I₁ : ModelWithCorners ℝ E H₁) (I₂ : ModelWithCorners ℝ E H₂)
    (I' : ModelWithCorners ℝ E H') [ChartedSpace H₁ M] [ChartedSpace H₂ N] [ChartedSpace H' P]
    (φ : M ≃ₜ N) (ψ : C(N, P)) (ψ' : C(M, P)) (hψ : IsLocalHomeomorph ψ)
    (hψ' : IsLocalHomeomorph ψ') (hw : ∀ x, ψ (φ x) = ψ' x) :
    (Sheaf.pullback (ModuleCat.{u} k) (ofHom φ.toContinuousMap)).map
        (orientationSheafPullbackIsoOfIsLocalHomeomorph k I₂ I' ψ hψ).hom ≫
      (orientationSheafPullbackIsoOfFinrankEq k I₁ I₂ rfl φ).hom =
    (Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k) (f := ofHom φ.toContinuousMap) (g := ofHom ψ)
        (h := ofHom ψ') (by ext x; exact hw x)).hom.app (orientationSheaf k P I') ≫
      (orientationSheafPullbackIsoOfIsLocalHomeomorph k I₁ I' ψ' hψ').hom := by
  -- the charts of `N` pulled back to `M`
  let c : ChartedSpace H₂ M := φ.symm.chartedSpace
  have hc := orientationSheafPullbackIsoOfIsLocalHomeomorph_comp_of_eq k I₂ I₂ I'
    φ.toContinuousMap ψ ψ' φ.isLocalHomeomorph hψ hψ' (ContinuousMap.ext hw)
  rw [Iso.comp_inv_eq, Category.assoc] at hc
  rw [orientationSheafPullbackIsoOfFinrankEq_def, Iso.trans_hom, eqToIso.hom, reassoc_of% hc,
    ← Functor.map_comp_assoc, Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp,
    orientationSheafPullbackIsoOfIsLocalHomeomorph_hom_comp_eqToHom]
  exact (φ.modelWithCornersInterior_eq_symm_chartedSpace I₁ I₂ rfl).symm

end SymplecticGeometry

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
stratum into the slice of the closed stratum. -/
def regStratumIioSliceInclusion {I J : Finset A} (h : I ⊆ J) (t : S) :
    C(σ.regStratumIio J t ↓∩ 𝒜.regLocusSlice h, σ.regStratumIic J t ↓∩ 𝒜.regLocusSlice h) where
  toFun x :=
    ⟨Set.inclusion (σ.isManifoldBoundaryPair_regStratumIic J t).subset x.val, x.property⟩
  continuous_toFun :=
    ((continuous_inclusion (σ.isManifoldBoundaryPair_regStratumIic J t).subset).comp
      continuous_subtypeVal).subtype_mk _

/-- `regStratumIioSliceInclusion` keeps the underlying point of the regular locus. -/
@[simp]
theorem coe_coe_regStratumIioSliceInclusion_apply {I J : Finset A} (h : I ⊆ J) (t : S)
    (x : σ.regStratumIio J t ↓∩ 𝒜.regLocusSlice h) :
    ((σ.regStratumIioSliceInclusion h t x : σ.regStratumIic J t) : 𝒜.regLocus J) = x :=
  (rfl)

/-- A step of the proof below: two identifications of iterated pullbacks along the two sides of
a diagram of continuous maps, one through `f^* g₂^* h₂^*` and `f'^* g₃^* h₂^*`, the other through
`β^* j^* h₁^*` and `β^* d^* k₃^*`, agree. -/
private theorem pullbackCompIsoOfComm_coherence {S D C B Y P N : TopCat.{u}} (f : S ⟶ D)
    (g₁ : D ⟶ C) (h₁ : C ⟶ Y) (g₂ : D ⟶ B) (h₂ : B ⟶ Y) (f' : S ⟶ P) (g₃ : P ⟶ B) (k₃ : P ⟶ Y)
    (β : S ⟶ N) (j : N ⟶ C) (d : N ⟶ P) (w₁ : g₁ ≫ h₁ = g₂ ≫ h₂) (wm : f ≫ g₂ = f' ≫ g₃)
    (w₃ : g₃ ≫ h₂ = k₃) (w₀ : f ≫ g₁ = β ≫ j) (w₄ : j ≫ h₁ = d ≫ k₃) (w₅ : β ≫ d = f')
    (F : Y.Sheaf (ModuleCat.{u} k)) :
    (Sheaf.pullback (ModuleCat.{u} k) f).map
        ((Sheaf.pullbackCompIsoOfComm (ModuleCat.{u} k) w₁).hom.app F) ≫
      (Sheaf.pullbackCompIsoOfComm (ModuleCat.{u} k) wm).hom.app
        ((Sheaf.pullback (ModuleCat.{u} k) h₂).obj F) ≫
      (Sheaf.pullback (ModuleCat.{u} k) f').map
        ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k) w₃).hom.app F) =
    (Sheaf.pullbackCompIsoOfComm (ModuleCat.{u} k) w₀).hom.app
        ((Sheaf.pullback (ModuleCat.{u} k) h₁).obj F) ≫
      (Sheaf.pullback (ModuleCat.{u} k) β).map
        ((Sheaf.pullbackCompIsoOfComm (ModuleCat.{u} k) w₄).hom.app F) ≫
      (Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k) w₅).hom.app
        ((Sheaf.pullback (ModuleCat.{u} k) k₃).obj F) := by
  subst w₃ w₅
  rw [← cancel_mono ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k) (f := β ≫ d)
    (g := g₃ ≫ h₂) rfl).hom.app F)]
  simp [Sheaf.pullbackCompIsoOfComm_hom_app]

/-- **The footprint side of the sign of the slice comparison on the boundary slice.** Let
`I ⊆ J` with `f_I = halfSpaceFunctionalOrZero (dim t + m_I).toNat ≠ 0`, and let `C'`, `∂C'`,
`j`, `S`, `β`, `D`, `φ_C` and `ψ'` be as in the module docstring; write `ι : D → C'` for the
inclusion, `ψ_C` and `ψ_D` for the footprint maps of `C'` and `D`, `φ_I` for `boundaryHomeomorph`
of `Y_I^t`, and `h'` for the half-space normal coordinate of `C'`. Then two morphisms of sheaves
of `k`-modules on `S`, from `φ_C^* ι^* Hom(k ⊗ o(E_(J∖I)), o_(Y_J^t)|_(C'))` to
`ψ'^* o_(∂Y_I^t)`, agree, `o_(∂Y_I^t)` being the orientation sheaf of the manifold boundary of
`Y_I^t` for the half-space model of `f_I`, charted on `ker f_I`:

* `φ_C^*` of `ι^*` of the forward map of `regStratumSliceNormalOrientationIso`, followed by the
  identification `ι^* ψ_C^* ≅ ψ_D^* i_I^*` and `ψ_D^*` of the boundary isomorphism
  `TauCeti.IsManifoldBoundaryPair.orientationSheafBoundaryIso` of `Y_I^t`; then the
  identification `φ_C^* ψ_D^* ≅ ψ'^* φ_I^*` and `ψ'^*` of the transport
  `orientationSheafPullbackIsoOfFinrankEq` along `φ_I`;
* the identification `φ_C^* ι^* ≅ β^* j^*`, then `β^*` of `j^*` of the slice isomorphism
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
        ((Sheaf.pullback (ModuleCat.{u} k) (ofHom (σ.regStratumIioSliceInclusion h t))).map
            (σ.regStratumSliceNormalOrientationIso k h t).hom ≫
          (Sheaf.pullbackCompIsoOfComm (ModuleCat.{u} k)
              (f := ofHom (σ.regStratumIioSliceInclusion h t))
              (g := ofHom (𝒜.regLocusSliceInterFootprint h
                (σ.regLocusSliceFootprint_mem_regStratumIic_iff h t)))
              (f' := ofHom (𝒜.regLocusSliceInterFootprint h
                (σ.regLocusSliceFootprint_mem_regStratumIio_iff h t)))
              (g' := ofHom (ContinuousMap.inclusion
                (σ.isManifoldBoundaryPair_regStratumIic I t).subset))
              (by
                ext x : 1
                apply Subtype.ext
                simp only [hom_comp, hom_ofHom, ContinuousMap.comp_apply,
                  coe_regLocusSliceInterFootprint_apply, ContinuousMap.coe_inclusion,
                  Set.coe_inclusion]
                exact congrArg (𝒜.regLocusSliceFootprint h) (Subtype.ext rfl))).hom.app
            ((σ.isManifoldBoundaryPair_regStratumIic I t).orientationSheaf k) ≫
          (Sheaf.pullback (ModuleCat.{u} k) (ofHom (𝒜.regLocusSliceInterFootprint h
              (σ.regLocusSliceFootprint_mem_regStratumIio_iff h t)))).map
            ((σ.isManifoldBoundaryPair_regStratumIic I t).orientationSheafBoundaryIso k).hom) ≫
      (Sheaf.pullbackCompIsoOfComm (ModuleCat.{u} k)
          (f := ofHom ((σ.isManifoldBoundaryPair_regStratumIic J t).boundaryPreimageHomeomorph
            (halfSpaceFunctionalOrZero_toNat_add_sum_finrank_ne_zero_of_subset h (dim t) hf)
            (𝒜.regLocusSlice h)).toContinuousMap)
          (g := ofHom (𝒜.regLocusSliceInterFootprint h
            (σ.regLocusSliceFootprint_mem_regStratumIio_iff h t)))
          (f' := ofHom (σ.regStratumSliceFootprintBoundary h t hf))
          (g' := ofHom ((σ.isManifoldBoundaryPair_regStratumIic I t).boundaryHomeomorph
            hf).toContinuousMap)
          (by ext x : 1; exact (σ.boundaryHomeomorph_regStratumSliceFootprintBoundary_apply h t hf
            x).symm)).hom.app
          ((σ.isManifoldBoundaryPair_regStratumIic I t).boundary.orientationSheaf k) ≫
      (Sheaf.pullback (ModuleCat.{u} k) (ofHom (σ.regStratumSliceFootprintBoundary h t hf))).map
        ((Sheaf.pullback (ModuleCat.{u} k) (ofHom ((σ.isManifoldBoundaryPair_regStratumIic I
            t).boundaryHomeomorph hf).toContinuousMap)).map
            (eqToHom ((σ.isManifoldBoundaryPair_regStratumIic I t).boundary.orientationSheaf_def
              k)) ≫
          (orientationSheafPullbackIsoOfFinrankEq k _
            (modelWithCornersHalfSpaceOrSelf.{u}
              (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ) - 1).toNat)
            (finrank_ker_halfSpaceFunctionalOrZero_toNat
              (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)))
            ((σ.isManifoldBoundaryPair_regStratumIic I t).boundaryHomeomorph hf)).hom) =
    (Sheaf.pullbackCompIsoOfComm (ModuleCat.{u} k)
        (f := ofHom ((σ.isManifoldBoundaryPair_regStratumIic J t).boundaryPreimageHomeomorph
          (halfSpaceFunctionalOrZero_toNat_add_sum_finrank_ne_zero_of_subset h (dim t) hf)
          (𝒜.regLocusSlice h)).toContinuousMap)
        (g := ofHom (σ.regStratumIioSliceInclusion h t))
        (f' := ofHom (σ.isNormalCoordinate_regStratumSlice_halfSpaceModelWithCorners h t
          hf).boundarySliceHomeomorph.toContinuousMap)
        (g' := ofHom (ContinuousMap.subtypeVal
          (((halfSpaceFunctionalOrZero (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat
            ).halfSpaceModelWithCorners hf).boundary (σ.regStratumIic J t ↓∩ 𝒜.regLocusSlice h))))
        (by
          ext x : 1
          refine Subtype.ext (Subtype.ext ?_)
          simp)).hom.app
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
  -- the boundary isomorphism of `Y_I^t`, read back on its manifold boundary; stated here so that
  -- its instances are those of the goal
  have hB :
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
        ).halfSpaceModelWithCorners hf).boundary (σ.regStratumIic J t ↓∩ 𝒜.regLocusSlice h))))), ← NatTrans.naturality_assoc,
    ← Functor.comp_map (letI := (σ.isManifoldBoundaryPair_regStratumIic J t).chartedSpace
    letI := (σ.isNormalCoordinate_regStratumSlice_halfSpaceModelWithCorners h t hf).chartedSpace
    Sheaf.pullback (ModuleCat.{u} k) (ofHom (ContinuousMap.subtypeVal
      (((halfSpaceFunctionalOrZero (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat
        ).halfSpaceModelWithCorners hf).boundary (σ.regStratumIic J t ↓∩ 𝒜.regLocusSlice h))))), ← NatTrans.naturality_assoc]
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
        ).halfSpaceModelWithCorners hf).boundary (σ.regStratumIic J t ↓∩ 𝒜.regLocusSlice h))))), ← NatTrans.naturality_assoc]
  simp only [Functor.comp_map]
  refine whisker_eq _ ?_
  -- the transport along `β` after the isomorphism of `∂ψ_C` is the isomorphism of `ψ'`
  have hβ :=
    letI := (σ.isManifoldBoundaryPair_regStratumIic J t).chartedSpace
    letI := (σ.isManifoldBoundaryPair_regStratumIic I t).chartedSpace
    letI := (σ.isNormalCoordinate_regStratumSlice_halfSpaceModelWithCorners h t hf).chartedSpace
    letI := (σ.isNormalCoordinate_regStratumSlice_halfSpaceModelWithCorners h t
      hf).boundary.chartedSpace
    orientationSheafPullbackIsoOfFinrankEq_comp_of_eq k
      (modelWithCornersSelf ℝ (LinearMap.ker (halfSpaceFunctionalOrZero.{u}
        (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat :
          ULift.{u} (EuclideanSpace ℝ
            (Fin (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat)) →ₗ[ℝ] ℝ)))
      (modelWithCornersSelf ℝ (LinearMap.ker (halfSpaceFunctionalOrZero.{u}
        (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat :
          ULift.{u} (EuclideanSpace ℝ
            (Fin (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat)) →ₗ[ℝ] ℝ)))
      (modelWithCornersSelf ℝ (LinearMap.ker (halfSpaceFunctionalOrZero.{u}
        (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat :
          ULift.{u} (EuclideanSpace ℝ
            (Fin (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat)) →ₗ[ℝ] ℝ)))
      (σ.isNormalCoordinate_regStratumSlice_halfSpaceModelWithCorners h t
        hf).boundarySliceHomeomorph _ (σ.regStratumSliceFootprintBoundary h t hf)
      ((𝒜.isLocalHomeomorph_regLocusSliceInterFootprint h
        (σ.regLocusSliceFootprint_mem_regStratumIic_iff h t)).isLocalHomeomorph_restrictModelWithCornersBoundary
          _ _ rfl)
      (σ.isLocalHomeomorph_regStratumSliceFootprintBoundary h t hf)
      (σ.restrictModelWithCornersBoundary_boundarySliceHomeomorph_apply h t hf)
  rw [regStratumBoundarySliceOrientationSheafIso_def, Iso.trans_hom, Iso.symm_hom,
    reassoc_of% hβ, Iso.hom_inv_id, Category.comp_id, Sheaf.pullbackCompIsoOfEq_hom_naturality]
  simp only [← Category.assoc]
  congr 1
  -- what is left are two identifications of the pullbacks along equal composites
  exact
    letI := (σ.isManifoldBoundaryPair_regStratumIic J t).chartedSpace
    letI := (σ.isManifoldBoundaryPair_regStratumIic I t).chartedSpace
    letI := (σ.isNormalCoordinate_regStratumSlice_halfSpaceModelWithCorners h t hf).chartedSpace
    pullbackCompIsoOfComm_coherence k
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
