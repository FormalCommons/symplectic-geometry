/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.SliceOrientation
import TauCeti.Topology.IsLocalHomeomorph.Basic

/-!
# The slice in the boundary of a closed stratum along the footprint maps

Let `σ` be a cell-like stratification of an implicit atlas with boundary `𝒜` by a preorder `S`
with dimension function `dim` (`TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification`), and
let `I ⊆ J`. Write `Y_I^t = σ.regStratumIic I t` for the closed stratum of `t` in the regular
locus `X_I^reg`, and `∂Y_I^t = σ.regStratumIio I t` for its boundary, a manifold of dimension
`dim t + m_I - 1` without boundary (`TauCeti.IsManifoldBoundaryPair.boundary` of
`isManifoldBoundaryPair_regStratumIic`), charted by `TauCeti.IsManifoldBoundaryPair.chartedSpace`.
Write `C_IJ = regLocusSlice h` for the slice of `X_J^reg` over `X_I^reg` and
`ψ_IJ = regLocusSliceFootprint h` for its footprint map. This file does for `∂Y_J^t` what
`CellLike/SliceOrientation.lean` does for `Y_J^t`.

* `regStratumIioSlice h t`: the part `C_IJ ∩ ∂Y_J^t` of the slice in `∂Y_J^t`, as a set of
  `∂Y_J^t`. It is the part of `C_IJ` that `ψ_IJ` sends into `∂Y_I^t`
  (`regLocusSliceFootprint_mem_regStratumIio_iff`), since `ψ_IJ` preserves the strata
  (`stratum_regLocusSliceFootprint`).
* `regStratumIioSliceFootprint h t`: the footprint map `C_IJ ∩ ∂Y_J^t → ∂Y_I^t`, a local
  homeomorphism (`isLocalHomeomorph_regStratumIioSliceFootprint`), as the restriction of `ψ_IJ` to
  the whole preimage of `∂Y_I^t`.
* `exists_openPartialHomeomorph_halfSpaceOrSelf_stratumIio`: the cell-like local product models
  of condition 2 of Pardon's Definition 6.1.6, read on the boundary `X_J^<t` of the closed stratum
  of their first factor, a manifold without boundary
  (`TauCeti.IsManifoldBoundaryPair.boundary`), through
  `TauCeti.IsManifoldBoundaryPair.exists_openPartialHomeomorph_prod`, and then on the model
  `HalfSpaceOrSelf (dim t + m_I - 1)` through
  `SymplecticGeometry.exists_openPartialHomeomorph_halfSpaceOrSelf_prod`. This follows the proof
  of `exists_openPartialHomeomorph_halfSpaceOrSelf_stratum`, with the boundary in place of the
  closed stratum.
* `isNormalCoordinate_regStratumIioSlice`: `s_(J ∖ I)` is a normal coordinate of
  `C_IJ ∩ ∂Y_J^t` in `∂Y_J^t`, for the charts of `∂Y_J^t` and the model of `∂Y_I^t`. Its normal
  slice charts are the product charts above, pulled back along the open embedding
  `regStratumIioToPreimageIio` of `∂Y_J^t` into `X_J^<t`, as in the proof of
  `isNormalCoordinate_regStratumSlice`, through
  `TauCeti.ImplicitAtlasWithBoundary.isNormalSliceChart_of_product`.
* `regStratumIioSliceNormalOrientationIso h t`: the isomorphism
  `Hom(k ⊗ o(E_(J∖I)), i^* o_(∂Y_J^t)) ≅ ψ^* o_(∂Y_I^t)` of sheaves of `k`-modules on
  `C_IJ ∩ ∂Y_J^t`, for its inclusion `i` into `∂Y_J^t` and its footprint map `ψ`, built as
  `regStratumSliceNormalOrientationIso` is.

The dimensions need no case split: when `dim t + m_I - 1` or `dim t + m_J - 1` is negative, the
models are those of dimension `0` (`Int.toNat`), and then the boundaries are empty, since the
charts of `TauCeti.IsManifoldBoundaryPair` have nonnegative dimension.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, §6.1
  (Definition 6.1.6, conditions 2 and 3).
-/

public section

noncomputable section

open CategoryTheory Set Topology TopCat SymplecticGeometry TensorProduct

universe u

namespace TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

section Slice

variable {A : Type*} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type*} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type u} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type*} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d} {S : Type*} [Preorder S]
  {dim : S → ℤ} {bdS : LowerSet S} (σ : 𝒜.CellLikeStratification S dim bdS)

/-- The part `C_IJ ∩ ∂Y_J^t` of the slice `C_IJ = regLocusSlice h` of `X_J^reg` over `X_I^reg`,
for `I ⊆ J`, in the boundary `∂Y_J^t` of the closed stratum of `t`, as a set of `∂Y_J^t`. -/
def regStratumIioSlice {I J : Finset A} (h : I ⊆ J) (t : S) : Set (σ.regStratumIio J t) :=
  {y | (y : 𝒜.regLocus J) ∈ 𝒜.regLocusSlice h}

variable {σ}

@[simp]
theorem mem_regStratumIioSlice_iff {I J : Finset A} {h : I ⊆ J} {t : S}
    {y : σ.regStratumIio J t} :
    y ∈ σ.regStratumIioSlice h t ↔ (y : 𝒜.regLocus J) ∈ 𝒜.regLocusSlice h :=
  Iff.rfl

/-- `C_IJ ∩ ∂Y_J^t` is the preimage of the slice `C_IJ` under the inclusion of `∂Y_J^t` into
`X_J^reg`. -/
theorem regStratumIioSlice_eq_preimage {I J : Finset A} (h : I ⊆ J) (t : S) :
    σ.regStratumIioSlice h t = Subtype.val ⁻¹' 𝒜.regLocusSlice h :=
  (rfl)

variable (σ)

/-- A point of the slice `C_IJ` has its footprint in the boundary `∂Y_I^t` of the closed stratum
of `t` exactly when it lies in the boundary `∂Y_J^t`. -/
theorem regLocusSliceFootprint_mem_regStratumIio_iff {I J : Finset A} {h : I ⊆ J} {t : S}
    {y : 𝒜.regLocusSlice h} :
    𝒜.regLocusSliceFootprint h y ∈ σ.regStratumIio I t ↔
      (y : 𝒜.regLocus J) ∈ σ.regStratumIio J t := by
  rw [mem_regStratumIio_iff, mem_regStratumIio_iff, stratum_regLocusSliceFootprint]

/-- The inclusion of `C_IJ ∩ ∂Y_J^t` into the slice `C_IJ`. -/
def regStratumIioSliceToRegLocusSlice {I J : Finset A} (h : I ⊆ J) (t : S) :
    C(σ.regStratumIioSlice h t, 𝒜.regLocusSlice h) where
  toFun y := ⟨y.val, y.property⟩
  continuous_toFun := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _

@[simp]
theorem coe_regStratumIioSliceToRegLocusSlice_apply {I J : Finset A} (h : I ⊆ J) (t : S)
    (y : σ.regStratumIioSlice h t) :
    (σ.regStratumIioSliceToRegLocusSlice h t y : 𝒜.regLocus J) = y :=
  (rfl)

/-- The inclusion of `C_IJ ∩ ∂Y_J^t` into the slice `C_IJ` is an embedding. -/
theorem isEmbedding_regStratumIioSliceToRegLocusSlice {I J : Finset A} (h : I ⊆ J) (t : S) :
    IsEmbedding (σ.regStratumIioSliceToRegLocusSlice h t) := by
  have : IsEmbedding ((Subtype.val : 𝒜.regLocusSlice h → 𝒜.regLocus J) ∘
      σ.regStratumIioSliceToRegLocusSlice h t) :=
    (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal :
      IsEmbedding fun y : σ.regStratumIioSlice h t ↦ ((y : σ.regStratumIio J t) : 𝒜.regLocus J))
  exact IsEmbedding.subtypeVal.of_comp_iff.1 this

/-- The footprint map `ψ : C_IJ ∩ ∂Y_J^t → ∂Y_I^t` of the slice in the boundary of the closed
stratum, the restriction of `ψ_IJ = regLocusSliceFootprint h`. -/
def regStratumIioSliceFootprint {I J : Finset A} (h : I ⊆ J) (t : S) :
    C(σ.regStratumIioSlice h t, σ.regStratumIio I t) where
  toFun y := ⟨𝒜.regLocusSliceFootprint h (σ.regStratumIioSliceToRegLocusSlice h t y),
    σ.regLocusSliceFootprint_mem_regStratumIio_iff.2 y.val.property⟩
  continuous_toFun := ((𝒜.regLocusSliceFootprint h).continuous.comp
    (σ.regStratumIioSliceToRegLocusSlice h t).continuous).subtype_mk _

@[simp]
theorem coe_regStratumIioSliceFootprint_apply {I J : Finset A} (h : I ⊆ J) (t : S)
    (y : σ.regStratumIioSlice h t) :
    (σ.regStratumIioSliceFootprint h t y : 𝒜.regLocus I) =
      𝒜.regLocusSliceFootprint h (σ.regStratumIioSliceToRegLocusSlice h t y) :=
  (rfl)

/-- **The footprint map of the slice in the boundary of a closed stratum is a local
homeomorphism.** For `I ⊆ J`, the footprint map `C_IJ ∩ ∂Y_J^t → ∂Y_I^t` is a local
homeomorphism: it is the restriction of the local homeomorphism `ψ_IJ` to the whole preimage of
`∂Y_I^t`. -/
theorem isLocalHomeomorph_regStratumIioSliceFootprint {I J : Finset A} (h : I ⊆ J) (t : S) :
    IsLocalHomeomorph (σ.regStratumIioSliceFootprint h t) := by
  refine (𝒜.isLocalHomeomorph_regLocusSliceFootprint h).of_isEmbedding_of_range_eq
    (σ.isEmbedding_regStratumIioSliceToRegLocusSlice h t) IsEmbedding.subtypeVal rfl ?_
  ext y
  rw [Subtype.range_coe, mem_preimage, regLocusSliceFootprint_mem_regStratumIio_iff]
  refine ⟨?_, fun hy ↦ ⟨⟨⟨y, hy⟩, y.property⟩, rfl⟩⟩
  rintro ⟨z, rfl⟩
  exact z.val.property

variable (J : Finset A) (t : S)

/-- The inclusion of the boundary `∂Y_J^t` of the closed stratum of the regular locus into the
boundary `X_J^<t` of the closed stratum of the thickening. -/
def regStratumIioToPreimageIio : C(σ.regStratumIio J t, σ.stratum J ⁻¹' Iio t) where
  toFun y := ⟨y.val, mem_regStratumIio_iff.1 y.property⟩
  continuous_toFun := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _

@[simp]
theorem coe_regStratumIioToPreimageIio_apply (y : σ.regStratumIio J t) :
    (σ.regStratumIioToPreimageIio J t y : T J) = y :=
  (rfl)

/-- The inclusion of `∂Y_J^t` into `X_J^<t` is an open embedding, since `X_J^reg` is open in
`X_J`. -/
theorem isOpenEmbedding_regStratumIioToPreimageIio :
    IsOpenEmbedding (σ.regStratumIioToPreimageIio J t) := by
  have : IsEmbedding ((Subtype.val : σ.stratum J ⁻¹' Iio t → T J) ∘
      σ.regStratumIioToPreimageIio J t) :=
    (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal :
      IsEmbedding fun y : σ.regStratumIio J t ↦ ((y : 𝒜.regLocus J) : T J))
  refine ⟨IsEmbedding.subtypeVal.of_comp_iff.1 this, ?_⟩
  convert (𝒜.isOpen_regLocus J).preimage continuous_subtypeVal
  ext y
  refine ⟨?_, fun hy ↦ ⟨⟨⟨y, hy⟩, mem_regStratumIio_iff.2 y.property⟩, rfl⟩⟩
  rintro ⟨z, rfl⟩
  exact z.val.property

variable {J t}

/-- **Product charts on the boundary of a closed stratum.** For `I ⊆ J` and a point `x` of `Z_IJ`
whose footprint `ψ_IJ(x)` is regular and whose stratum lies strictly below `t`, the boundary
`X_J^<t` of the closed stratum of `t` has a chart at `x` with values in
`HalfSpaceOrSelf (dim t + m_I - 1) × E_(J ∖ I)`, whose second factor is `s_(J ∖ I)` and whose
first factor the model sends into the interior of its range. -/
theorem exists_openPartialHomeomorph_halfSpaceOrSelf_stratumIio {I : Finset A} (h : I ⊆ J)
    (x : kuranishiZeroSet 𝒜.kuranishi I J) (hx : 𝒜.footprintMap h x ∈ 𝒜.regLocus I)
    (hxt : σ.stratum J x.val < t) :
    ∃ c : OpenPartialHomeomorph (σ.stratum J ⁻¹' Iio t)
        (HalfSpaceOrSelf.{u} (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ) - 1).toNat ×
          ((α : ↥(J \ I)) → E α)),
      ⟨x.val, hxt⟩ ∈ c.source ∧
        (∀ y ∈ c.source, modelWithCornersHalfSpaceOrSelf _ (c y).1 ∈
          interior (range (modelWithCornersHalfSpaceOrSelf
            (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ) - 1).toNat))) ∧
        ∀ y ∈ c.source, (c y).2 = kuranishiSdiff 𝒜.kuranishi I J y := by
  obtain ⟨F, _, τ, hτ, e, hxe, he, hστ⟩ := σ.exists_openPartialHomeomorph_stratum h x hx
  obtain ⟨c, hxc, hB, hg⟩ := exists_openPartialHomeomorph_halfSpaceOrSelf_prod
    (B := (∅ : Set (σ.stratum J ⁻¹' Iio t)))
    (g := fun y : σ.stratum J ⁻¹' Iio t ↦ kuranishiSdiff 𝒜.kuranishi I J y) <| by
    rcases (hτ.isManifoldBoundaryPair t).boundary.exists_openPartialHomeomorph_prod e
        (P := σ.stratum J ⁻¹' Iio t) (Q := ∅) (fun y hy ↦ by simp [hστ y hy])
        (fun _ _ ↦ by simp) hxe hxt with
      ⟨m, hm, c, hcx, hce, -, hc⟩ | ⟨m, hm, c, hcx, hce, hcQ, hc⟩
    · exact Or.inl ⟨m, hm, c, hcx, disjoint_empty _,
        fun y hy ↦ by rw [hc y hy, he y.val (hce hy)]⟩
    · exact Or.inr ⟨m, hm, c, hcx, fun y hy ↦ by simpa using hcQ y hy,
        fun y hy ↦ by rw [hc y hy, he y.val (hce hy)]⟩
  exact ⟨c, hxc, fun y hy ↦ by simpa using hB y hy, hg⟩

/-- **`s_(J ∖ I)` is a normal coordinate of the slice in the boundary of a closed stratum.** For
`I ⊆ J`, the map `s_(J ∖ I) : ∂Y_J^t → E_(J ∖ I)` is a normal coordinate, in the sense of
`IsNormalCoordinate`, of `C_IJ ∩ ∂Y_J^t`, for the charts of the manifold `∂Y_J^t` without
boundary (`TauCeti.IsManifoldBoundaryPair.boundary` of `isManifoldBoundaryPair_regStratumIic`)
and the model of `∂Y_I^t`. -/
theorem isNormalCoordinate_regStratumIioSlice {I J : Finset A} (h : I ⊆ J) (t : S) :
    letI := (σ.isManifoldBoundaryPair_regStratumIic J t).boundary.chartedSpace
    IsNormalCoordinate
      (modelWithCornersHalfSpaceOrSelf.{u}
        (dim t + ∑ α ∈ J, (Module.finrank ℝ (E α) : ℤ) - 1).toNat)
      (modelWithCornersHalfSpaceOrSelf.{u}
        (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ) - 1).toNat)
      (fun y : σ.regStratumIio J t ↦ kuranishiSdiff 𝒜.kuranishi I J ((y : 𝒜.regLocus J) : T J))
      (σ.regStratumIioSlice h t) := by
  let := (σ.isManifoldBoundaryPair_regStratumIic J t).boundary.chartedSpace
  refine isNormalCoordinate_iff.2 fun x hx ↦ ?_
  rw [regStratumIioSlice_eq_preimage]
  obtain ⟨hz, hreg⟩ := 𝒜.mem_regLocusSlice.1 (mem_regStratumIioSlice_iff.1 hx)
  obtain ⟨W, hWo, hxW, hW⟩ := 𝒜.exists_isOpen_forall_footprintMap_mem_regLocus h ⟨_, hz⟩ hreg
  obtain ⟨c, hxc, hint, hsnd⟩ :=
    σ.exists_openPartialHomeomorph_halfSpaceOrSelf_stratumIio h ⟨_, hz⟩ hreg
      (mem_regStratumIio_iff.1 x.property)
  have : Nonempty (σ.regStratumIio J t) := ⟨x⟩
  set ι := σ.regStratumIioToPreimageIio J t
  have hι : ∀ y, (ι y : T J) = y := σ.coe_regStratumIioToPreimageIio_apply J t
  set e := ((σ.isOpenEmbedding_regStratumIioToPreimageIio J t).toOpenPartialHomeomorph ι).trans c
  have hsrc : ∀ y, y ∈ e.source ↔ ι y ∈ c.source := fun y ↦ by
    simp [e]
  have happ : ∀ y, e y = c (ι y) := fun y ↦ by
    simp [e]
  have hιx : ι x = ⟨((x : 𝒜.regLocus J) : T J), mem_regStratumIio_iff.1 x.property⟩ :=
    Subtype.ext (hι x)
  refine ⟨_, ?_, 𝒜.isNormalSliceChart_of_product h _ _ Subtype.val e
    (hWo.preimage (continuous_subtypeVal.comp continuous_subtypeVal))
    (fun y hy hz ↦ hW (subset_refl I) h ⟨_, hz⟩ hy) (fun y hy ↦ ?_) (fun y hy ↦ ?_)⟩
  · simpa [hsrc] using ⟨hιx ▸ hxc, hxW⟩
  · rw [happ, ← hι]
    exact hsnd _ ((hsrc y).1 hy)
  · rw [(σ.isManifoldBoundaryPair_regStratumIic J t).boundary.interior_chartedSpace, happ]
    exact iff_of_true (notMem_empty _) (hint _ ((hsrc y).1 hy))

end Slice

section OrientationIso

variable {A : Type u} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type u} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type u} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type u} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d} {S : Type*} [Preorder S]
  {dim : S → ℤ} {bdS : LowerSet S} (σ : 𝒜.CellLikeStratification S dim bdS)
  (k : Type u) [CommRing k]

/-- **The slice comparison of orientation sheaves on the slice in the boundary of a closed
stratum.** For `I ⊆ J`, with `i : C_IJ ∩ ∂Y_J^t → ∂Y_J^t` the inclusion,
`ψ : C_IJ ∩ ∂Y_J^t → ∂Y_I^t` the footprint map `regStratumIioSliceFootprint` and
`E_(J∖I) = ∏_(α ∈ J∖I) E_α`, this is the isomorphism
`Hom(k ⊗ o(E_(J∖I)), i^* o_(∂Y_J^t)) ≅ ψ^* o_(∂Y_I^t)` of sheaves of `k`-modules on
`C_IJ ∩ ∂Y_J^t`, for the charts of `C_IJ ∩ ∂Y_J^t` as the slice of the normal coordinate
`s_(J∖I)` (`isNormalCoordinate_regStratumIioSlice`). The orientation sheaves of `∂Y_J^t` and
`∂Y_I^t` are those of the manifolds without boundary
`TauCeti.IsManifoldBoundaryPair.boundary`, read in their charts through
`TauCeti.IsManifoldBoundaryPair.orientationSheaf_def`; between them, this is the slice isomorphism
`SymplecticGeometry.IsNormalCoordinate.sliceOrientationSheafIso`, followed by the inverse of
`SymplecticGeometry.orientationSheafPullbackIsoOfIsLocalHomeomorph` for the local homeomorphism
`ψ` (`isLocalHomeomorph_regStratumIioSliceFootprint`). -/
def regStratumIioSliceNormalOrientationIso {I J : Finset A} (h : I ⊆ J) (t : S) :
    (sheafCompose _ (ihom (ModuleCat.of k
        (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))).obj
        ((Sheaf.pullback (ModuleCat.{u} k)
          (ofHom (ContinuousMap.subtypeVal (σ.regStratumIioSlice h t)))).obj
          ((σ.isManifoldBoundaryPair_regStratumIic J t).boundary.orientationSheaf k)) ≅
      (Sheaf.pullback (ModuleCat.{u} k) (ofHom (σ.regStratumIioSliceFootprint h t))).obj
        ((σ.isManifoldBoundaryPair_regStratumIic I t).boundary.orientationSheaf k) :=
  letI := (σ.isManifoldBoundaryPair_regStratumIic J t).boundary.chartedSpace
  letI := (σ.isManifoldBoundaryPair_regStratumIic I t).boundary.chartedSpace
  letI := (σ.isNormalCoordinate_regStratumIioSlice h t).chartedSpace
  (sheafCompose _ (ihom (ModuleCat.of k
      (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))).mapIso
      ((Sheaf.pullback (ModuleCat.{u} k)
        (ofHom (ContinuousMap.subtypeVal (σ.regStratumIioSlice h t)))).mapIso
        (eqToIso ((σ.isManifoldBoundaryPair_regStratumIic J t).boundary.orientationSheaf_def k))) ≪≫
    (σ.isNormalCoordinate_regStratumIioSlice h t).sliceOrientationSheafIso k ≪≫
    (orientationSheafPullbackIsoOfIsLocalHomeomorph k
      (modelWithCornersHalfSpaceOrSelf
        (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ) - 1).toNat)
      (modelWithCornersHalfSpaceOrSelf
        (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ) - 1).toNat)
      (σ.regStratumIioSliceFootprint h t)
      (σ.isLocalHomeomorph_regStratumIioSliceFootprint h t)).symm ≪≫
    (Sheaf.pullback (ModuleCat.{u} k) (ofHom (σ.regStratumIioSliceFootprint h t))).mapIso
      (eqToIso ((σ.isManifoldBoundaryPair_regStratumIic I t).boundary.orientationSheaf_def k)).symm

theorem regStratumIioSliceNormalOrientationIso_def {I J : Finset A} (h : I ⊆ J) (t : S) :
    σ.regStratumIioSliceNormalOrientationIso k h t =
      letI := (σ.isManifoldBoundaryPair_regStratumIic J t).boundary.chartedSpace
      letI := (σ.isManifoldBoundaryPair_regStratumIic I t).boundary.chartedSpace
      letI := (σ.isNormalCoordinate_regStratumIioSlice h t).chartedSpace
      (sheafCompose _ (ihom (ModuleCat.of k
          (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))).mapIso
          ((Sheaf.pullback (ModuleCat.{u} k)
            (ofHom (ContinuousMap.subtypeVal (σ.regStratumIioSlice h t)))).mapIso
            (eqToIso
              ((σ.isManifoldBoundaryPair_regStratumIic J t).boundary.orientationSheaf_def k))) ≪≫
        (σ.isNormalCoordinate_regStratumIioSlice h t).sliceOrientationSheafIso k ≪≫
        (orientationSheafPullbackIsoOfIsLocalHomeomorph k
          (modelWithCornersHalfSpaceOrSelf
            (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ) - 1).toNat)
          (modelWithCornersHalfSpaceOrSelf
            (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ) - 1).toNat)
          (σ.regStratumIioSliceFootprint h t)
          (σ.isLocalHomeomorph_regStratumIioSliceFootprint h t)).symm ≪≫
        (Sheaf.pullback (ModuleCat.{u} k) (ofHom (σ.regStratumIioSliceFootprint h t))).mapIso
          (eqToIso
            ((σ.isManifoldBoundaryPair_regStratumIic I t).boundary.orientationSheaf_def k)).symm :=
  (rfl)

/-- The forward map of `regStratumIioSliceNormalOrientationIso`: read the orientation sheaf of
`∂Y_J^t` in its charts, apply the slice isomorphism, then the inverse of
`SymplecticGeometry.orientationSheafPullbackIsoOfIsLocalHomeomorph` for the footprint map of the
slice in the boundary of the closed stratum, and read the orientation sheaf of `∂Y_I^t` back. -/
theorem regStratumIioSliceNormalOrientationIso_hom {I J : Finset A} (h : I ⊆ J) (t : S) :
    (σ.regStratumIioSliceNormalOrientationIso k h t).hom =
      letI := (σ.isManifoldBoundaryPair_regStratumIic J t).boundary.chartedSpace
      letI := (σ.isManifoldBoundaryPair_regStratumIic I t).boundary.chartedSpace
      letI := (σ.isNormalCoordinate_regStratumIioSlice h t).chartedSpace
      (sheafCompose _ (ihom (ModuleCat.of k
          (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))).map
          ((Sheaf.pullback (ModuleCat.{u} k)
            (ofHom (ContinuousMap.subtypeVal (σ.regStratumIioSlice h t)))).map
            (eqToHom
              ((σ.isManifoldBoundaryPair_regStratumIic J t).boundary.orientationSheaf_def k))) ≫
        ((σ.isNormalCoordinate_regStratumIioSlice h t).sliceOrientationSheafIso k).hom ≫
        (orientationSheafPullbackIsoOfIsLocalHomeomorph k
          (modelWithCornersHalfSpaceOrSelf
            (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ) - 1).toNat)
          (modelWithCornersHalfSpaceOrSelf
            (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ) - 1).toNat)
          (σ.regStratumIioSliceFootprint h t)
          (σ.isLocalHomeomorph_regStratumIioSliceFootprint h t)).inv ≫
        (Sheaf.pullback (ModuleCat.{u} k) (ofHom (σ.regStratumIioSliceFootprint h t))).map
          (eqToHom ((σ.isManifoldBoundaryPair_regStratumIic I t).boundary.orientationSheaf_def
            k).symm) := by
  simp only [regStratumIioSliceNormalOrientationIso_def, Iso.trans_hom, Iso.symm_hom,
    Functor.mapIso_hom, eqToIso.hom, eqToIso.inv]

end OrientationIso

end TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

end
