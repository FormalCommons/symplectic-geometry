/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.ClosedStratum
public import SymplecticGeometry.Topology.ImplicitAtlas.SliceNormalOrientation.Basic
import TauCeti.Topology.IsLocalHomeomorph.Basic

/-!
# The closed strata of the regular loci along the footprint maps

Let `σ` be a cell-like stratification of an implicit atlas with boundary `𝒜` by a preorder `S`
with dimension function `dim` (`TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification`), and
let `I ⊆ J`. Write `Y_I^s = σ.regStratumIic I s` for the closed stratum of `s` in the regular locus
`X_I^reg`, a manifold with boundary `∂Y_I^s = σ.regStratumIio I s` of dimension `dim s + m_I`
(`isManifoldBoundaryPair_regStratumIic`), charted by
`TauCeti.IsManifoldBoundaryPair.chartedSpace`. Write `C_IJ = regLocusSlice h` for the slice of
`X_J^reg` over `X_I^reg` and `ψ_IJ = regLocusSliceFootprint h` for its footprint map.

* `regStratumSlice h s`: the part `C_IJ ∩ Y_J^s` of the slice in the closed stratum `Y_J^s`, as a
  set of `Y_J^s`. Since `σ_I ∘ ψ_IJ = σ_J` on the zero set (`stratum_footprintMap`), it is the
  part of `C_IJ` that `ψ_IJ` sends into `Y_I^s`
  (`regLocusSliceFootprint_mem_regStratumIic_iff`).
* `regStratumSliceFootprint h s`: the footprint map `C_IJ ∩ Y_J^s → Y_I^s`, a local
  homeomorphism (`isLocalHomeomorph_regStratumSliceFootprint`), as the restriction of `ψ_IJ` to
  the whole preimage of `Y_I^s` (`IsLocalHomeomorph.of_isEmbedding_of_range_eq`).
* `exists_openPartialHomeomorph_halfSpaceOrSelf_stratum`: the cell-like local product models of
  condition 2 of Pardon's Definition 6.1.6, read on the closed stratum `X_J^≤s` of their first
  factor (`TauCeti.IsManifoldBoundaryPair.exists_openPartialHomeomorph_prod`) and on the model
  `HalfSpaceOrSelf (dim s + m_I)`. This is how Tau Ceti's
  `TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification.restrictAtlas` builds its product
  charts, without its finiteness hypothesis on `S`, followed by the passage to the model
  `SymplecticGeometry.exists_openPartialHomeomorph_halfSpaceOrSelf_prod`, which
  `TauCeti.ImplicitAtlasWithBoundary.exists_openPartialHomeomorph_halfSpaceOrSelf` also uses.
* `isNormalCoordinate_regStratumSlice`: `s_(J ∖ I)` is a normal coordinate of `C_IJ ∩ Y_J^s` in
  `Y_J^s`, for the charts of `Y_J^s` and the model of `Y_I^s`. Its normal slice charts are the
  product charts above, pulled back along the open embedding `regStratumIicToPreimageIic` of
  `Y_J^s` into `X_J^≤s`, restricted to an open set over which the footprints of the
  zero set are regular, with their factors swapped, as in
  `TauCeti.ImplicitAtlasWithBoundary.isNormalSliceChart_of_product`.
* `regStratumSliceNormalOrientationIso h s`: the isomorphism
  `Hom(k ⊗ o(E_(J∖I)), i^* o_(Y_J^s)) ≅ ψ^* o_(Y_I^s)` of sheaves of `k`-modules on
  `C_IJ ∩ Y_J^s`, for its inclusion `i` into `Y_J^s` and its footprint map `ψ`: the slice
  isomorphism `SymplecticGeometry.IsNormalCoordinate.sliceOrientationSheafIso` followed by the
  inverse of `SymplecticGeometry.orientationSheafPullbackIsoOfIsLocalHomeomorph`, as
  `TauCeti.ImplicitAtlasWithBoundary.regLocusSliceNormalOrientationIso` is for `X_J^reg`.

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

/-- The part `C_IJ ∩ Y_J^s` of the slice `C_IJ = regLocusSlice h` of `X_J^reg` over `X_I^reg`, for
`I ⊆ J`, in the closed stratum `Y_J^s` of `s`, as a set of `Y_J^s`. -/
def regStratumSlice {I J : Finset A} (h : I ⊆ J) (s : S) : Set (σ.regStratumIic J s) :=
  {y | (y : 𝒜.regLocus J) ∈ 𝒜.regLocusSlice h}

variable {σ}

@[simp]
theorem mem_regStratumSlice_iff {I J : Finset A} {h : I ⊆ J} {s : S} {y : σ.regStratumIic J s} :
    y ∈ σ.regStratumSlice h s ↔ (y : 𝒜.regLocus J) ∈ 𝒜.regLocusSlice h :=
  Iff.rfl

variable (σ)

/-- On the slice `C_IJ`, the footprint map `ψ_IJ` preserves the strata. -/
theorem stratum_regLocusSliceFootprint {I J : Finset A} (h : I ⊆ J) (y : 𝒜.regLocusSlice h) :
    σ.stratum I (𝒜.regLocusSliceFootprint h y : T I) = σ.stratum J ((y : 𝒜.regLocus J) : T J) := by
  rw [coe_regLocusSliceFootprint_apply]
  exact σ.stratum_footprintMap h _

/-- A point of the slice `C_IJ` has its footprint in the closed stratum `Y_I^s` exactly when it
lies in the closed stratum `Y_J^s`. -/
theorem regLocusSliceFootprint_mem_regStratumIic_iff {I J : Finset A} {h : I ⊆ J} {s : S}
    {y : 𝒜.regLocusSlice h} :
    𝒜.regLocusSliceFootprint h y ∈ σ.regStratumIic I s ↔
      (y : 𝒜.regLocus J) ∈ σ.regStratumIic J s := by
  rw [mem_regStratumIic_iff, mem_regStratumIic_iff, stratum_regLocusSliceFootprint]

/-- The inclusion of `C_IJ ∩ Y_J^s` into the slice `C_IJ`. -/
def regStratumSliceToRegLocusSlice {I J : Finset A} (h : I ⊆ J) (s : S) :
    C(σ.regStratumSlice h s, 𝒜.regLocusSlice h) where
  toFun y := ⟨y.val, y.property⟩
  continuous_toFun := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _

@[simp]
theorem coe_regStratumSliceToRegLocusSlice_apply {I J : Finset A} (h : I ⊆ J) (s : S)
    (y : σ.regStratumSlice h s) :
    (σ.regStratumSliceToRegLocusSlice h s y : 𝒜.regLocus J) = y :=
  (rfl)

/-- The inclusion of `C_IJ ∩ Y_J^s` into the slice `C_IJ` is an embedding. -/
theorem isEmbedding_regStratumSliceToRegLocusSlice {I J : Finset A} (h : I ⊆ J) (s : S) :
    IsEmbedding (σ.regStratumSliceToRegLocusSlice h s) := by
  have : IsEmbedding ((Subtype.val : 𝒜.regLocusSlice h → 𝒜.regLocus J) ∘
      σ.regStratumSliceToRegLocusSlice h s) :=
    (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal :
      IsEmbedding fun y : σ.regStratumSlice h s ↦ ((y : σ.regStratumIic J s) : 𝒜.regLocus J))
  exact IsEmbedding.subtypeVal.of_comp_iff.1 this

/-- The footprint map `ψ : C_IJ ∩ Y_J^s → Y_I^s` of the slice in the closed stratum, the
restriction of `ψ_IJ = regLocusSliceFootprint h`. -/
def regStratumSliceFootprint {I J : Finset A} (h : I ⊆ J) (s : S) :
    C(σ.regStratumSlice h s, σ.regStratumIic I s) where
  toFun y := ⟨𝒜.regLocusSliceFootprint h (σ.regStratumSliceToRegLocusSlice h s y),
    σ.regLocusSliceFootprint_mem_regStratumIic_iff.2 y.val.property⟩
  continuous_toFun := ((𝒜.regLocusSliceFootprint h).continuous.comp
    (σ.regStratumSliceToRegLocusSlice h s).continuous).subtype_mk _

@[simp]
theorem coe_regStratumSliceFootprint_apply {I J : Finset A} (h : I ⊆ J) (s : S)
    (y : σ.regStratumSlice h s) :
    (σ.regStratumSliceFootprint h s y : 𝒜.regLocus I) =
      𝒜.regLocusSliceFootprint h (σ.regStratumSliceToRegLocusSlice h s y) :=
  (rfl)

/-- **The footprint map of the slice in a closed stratum is a local homeomorphism.** For `I ⊆ J`,
the footprint map `C_IJ ∩ Y_J^s → Y_I^s` is a local homeomorphism: it is the restriction of the
local homeomorphism `ψ_IJ` to the whole preimage of `Y_I^s`. -/
theorem isLocalHomeomorph_regStratumSliceFootprint {I J : Finset A} (h : I ⊆ J) (s : S) :
    IsLocalHomeomorph (σ.regStratumSliceFootprint h s) := by
  refine (𝒜.isLocalHomeomorph_regLocusSliceFootprint h).of_isEmbedding_of_range_eq
    (σ.isEmbedding_regStratumSliceToRegLocusSlice h s) IsEmbedding.subtypeVal rfl ?_
  ext y
  rw [Subtype.range_coe, mem_preimage, regLocusSliceFootprint_mem_regStratumIic_iff]
  refine ⟨?_, fun hy ↦ ⟨⟨⟨y, hy⟩, y.property⟩, rfl⟩⟩
  rintro ⟨z, rfl⟩
  exact z.val.property

/-- **Product charts on a closed stratum.** For `I ⊆ J` and a point `x` of `Z_IJ` whose footprint
`ψ_IJ(x)` is regular and whose stratum is at most `s`, the closed stratum `X_J^≤s` has a chart at
`x` with values in `HalfSpaceOrSelf (dim s + m_I) × E_(J ∖ I)`: its second factor is `s_(J ∖ I)`,
and a point of its source lies in `X_J^<s` exactly when the model does not send its first factor
into the interior of its range. -/
theorem exists_openPartialHomeomorph_halfSpaceOrSelf_stratum {I J : Finset A} (h : I ⊆ J) (s : S)
    (x : kuranishiZeroSet 𝒜.kuranishi I J) (hx : 𝒜.footprintMap h x ∈ 𝒜.regLocus I)
    (hxs : σ.stratum J x.val ≤ s) :
    ∃ c : OpenPartialHomeomorph (σ.stratum J ⁻¹' Iic s)
        (HalfSpaceOrSelf.{u} (dim s + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat ×
          ((α : ↥(J \ I)) → E α)),
      ⟨x.val, hxs⟩ ∈ c.source ∧
        (∀ y ∈ c.source, σ.stratum J y < s ↔ modelWithCornersHalfSpaceOrSelf _ (c y).1 ∉
          interior (range (modelWithCornersHalfSpaceOrSelf
            (dim s + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat))) ∧
        ∀ y ∈ c.source, (c y).2 = kuranishiSdiff 𝒜.kuranishi I J y := by
  obtain ⟨F, _, τ, hτ, e, hxe, he, hστ⟩ := σ.exists_openPartialHomeomorph_stratum h x hx
  obtain ⟨c, hxc, hB, hg⟩ := exists_openPartialHomeomorph_halfSpaceOrSelf_prod
    (B := Subtype.val ⁻¹' (σ.stratum J ⁻¹' Iio s))
    (g := fun y : σ.stratum J ⁻¹' Iic s ↦ kuranishiSdiff 𝒜.kuranishi I J y) <| by
    rcases (hτ.isManifoldBoundaryPair s).exists_openPartialHomeomorph_prod e
        (P := σ.stratum J ⁻¹' Iic s) (Q := σ.stratum J ⁻¹' Iio s) (fun y hy ↦ by simp [hστ y hy])
        (fun y hy ↦ by simp [hστ y hy]) hxe hxs with
      ⟨m, hm, c, hcx, hce, hcQ, hc⟩ | ⟨m, hm, c, hcx, hce, hcQ, hc⟩
    · exact Or.inl ⟨m, hm, c, hcx, hcQ, fun y hy ↦ by rw [hc y hy, he y.val (hce hy)]⟩
    · exact Or.inr ⟨m, hm, c, hcx, hcQ, fun y hy ↦ by rw [hc y hy, he y.val (hce hy)]⟩
  exact ⟨c, hxc, fun y hy ↦ by simpa using hB y hy, hg⟩

/-- **`s_(J ∖ I)` is a normal coordinate of the slice in a closed stratum.** For `I ⊆ J`, the map
`s_(J ∖ I) : Y_J^s → E_(J ∖ I)` is a normal coordinate, in the sense of `IsNormalCoordinate`, of
`C_IJ ∩ Y_J^s`, for the charts of the manifold with boundary `Y_J^s`
(`isManifoldBoundaryPair_regStratumIic`) and the model of `Y_I^s`. -/
theorem isNormalCoordinate_regStratumSlice {I J : Finset A} (h : I ⊆ J) (s : S) :
    letI := (σ.isManifoldBoundaryPair_regStratumIic J s).chartedSpace
    IsNormalCoordinate
      (modelWithCornersHalfSpaceOrSelf.{u} (dim s + ∑ α ∈ J, (Module.finrank ℝ (E α) : ℤ)).toNat)
      (modelWithCornersHalfSpaceOrSelf.{u} (dim s + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat)
      (fun y : σ.regStratumIic J s ↦ kuranishiSdiff 𝒜.kuranishi I J ((y : 𝒜.regLocus J) : T J))
      (σ.regStratumSlice h s) := by
  let := (σ.isManifoldBoundaryPair_regStratumIic J s).chartedSpace
  refine isNormalCoordinate_iff.2 fun x hx ↦ ?_
  obtain ⟨hz, hreg⟩ := 𝒜.mem_regLocusSlice.1 (mem_regStratumSlice_iff.1 hx)
  obtain ⟨W, hWo, hxW, hW⟩ := 𝒜.exists_isOpen_forall_footprintMap_mem_regLocus h ⟨_, hz⟩ hreg
  obtain ⟨c, hxc, hbd, hsnd⟩ :=
    σ.exists_openPartialHomeomorph_halfSpaceOrSelf_stratum h s ⟨_, hz⟩ hreg
      (mem_regStratumIic_iff.1 x.property)
  have : Nonempty (σ.regStratumIic J s) := ⟨x⟩
  set ι := σ.regStratumIicToPreimageIic J s
  have hι : ∀ y, (ι y : T J) = y := σ.coe_regStratumIicToPreimageIic_apply J s
  have hW' : IsOpen {y : σ.regStratumIic J s | ((y : 𝒜.regLocus J) : T J) ∈ W} :=
    hWo.preimage (continuous_subtypeVal.comp continuous_subtypeVal)
  set e := ((((σ.isOpenEmbedding_regStratumIicToPreimageIic J s).toOpenPartialHomeomorph ι).trans
    c).restrOpen _ hW').trans (Homeomorph.prodComm _ _).toOpenPartialHomeomorph
  have hsrc : ∀ y, y ∈ e.source ↔ ι y ∈ c.source ∧ ((y : 𝒜.regLocus J) : T J) ∈ W := fun y ↦ by
    simp [e]
  have happ : ∀ y, e y = ((c (ι y)).2, (c (ι y)).1) := fun y ↦ by
    simp [e, Prod.swap]
  have hιx : ι x = ⟨((x : 𝒜.regLocus J) : T J), mem_regStratumIic_iff.1 x.property⟩ :=
    Subtype.ext (hι x)
  refine ⟨e, (hsrc x).2 ⟨hιx ▸ hxc, hxW⟩, fun y hy ↦ ?_, TauCeti.isSliceChart_iff.2 fun y hy ↦ ?_,
    fun y hy ↦ ?_⟩
  · rw [happ, ← hι]
    exact hsnd _ ((hsrc y).1 hy).1
  · obtain ⟨hyc, hyW⟩ := (hsrc y).1 hy
    simp only [happ, mem_prod, mem_singleton_iff, mem_univ, and_true, hsnd _ hyc,
      kuranishiSdiff_eq_zero_iff, mem_regStratumSlice_iff, mem_regLocusSlice, hι]
    exact ⟨fun ⟨hz, _⟩ ↦ hz, fun hz ↦ ⟨hz, hW (subset_refl I) h ⟨_, hz⟩ hyW⟩⟩
  · rw [(σ.isManifoldBoundaryPair_regStratumIic J s).interior_chartedSpace, mem_ofPred_eq, happ,
      mem_regStratumIio_iff, ← not_iff_not, not_not]
    rw [← hι]
    exact hbd _ ((hsrc y).1 hy).1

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

/-- **The slice comparison of orientation sheaves on the slice in a closed stratum.** For
`I ⊆ J`, with `i : C_IJ ∩ Y_J^s → Y_J^s` the inclusion, `ψ : C_IJ ∩ Y_J^s → Y_I^s` the footprint
map `regStratumSliceFootprint` and `E_(J∖I) = ∏_(α ∈ J∖I) E_α`, this is the isomorphism
`Hom(k ⊗ o(E_(J∖I)), i^* o_(Y_J^s)) ≅ ψ^* o_(Y_I^s)` of sheaves of `k`-modules on
`C_IJ ∩ Y_J^s`, for the charts of `C_IJ ∩ Y_J^s` as the slice of the normal coordinate
`s_(J∖I)` (`isNormalCoordinate_regStratumSlice`). The orientation sheaves of `Y_J^s` and `Y_I^s`
are those of their charts (`TauCeti.IsManifoldBoundaryPair.orientationSheaf_def`); between them,
this is the slice isomorphism `SymplecticGeometry.IsNormalCoordinate.sliceOrientationSheafIso`,
followed by the inverse of the identification
`SymplecticGeometry.orientationSheafPullbackIsoOfIsLocalHomeomorph` of the orientation sheaf of
`C_IJ ∩ Y_J^s` with the pullback of that of `Y_I^s` along the local homeomorphism `ψ`
(`isLocalHomeomorph_regStratumSliceFootprint`). -/
def regStratumSliceNormalOrientationIso {I J : Finset A} (h : I ⊆ J) (s : S) :
    (sheafCompose _ (ihom (ModuleCat.of k
        (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))).obj
        ((Sheaf.pullback (ModuleCat.{u} k)
          (ofHom (ContinuousMap.subtypeVal (σ.regStratumSlice h s)))).obj
          ((σ.isManifoldBoundaryPair_regStratumIic J s).orientationSheaf k)) ≅
      (Sheaf.pullback (ModuleCat.{u} k) (ofHom (σ.regStratumSliceFootprint h s))).obj
        ((σ.isManifoldBoundaryPair_regStratumIic I s).orientationSheaf k) :=
  letI := (σ.isManifoldBoundaryPair_regStratumIic J s).chartedSpace
  letI := (σ.isManifoldBoundaryPair_regStratumIic I s).chartedSpace
  letI := (σ.isNormalCoordinate_regStratumSlice h s).chartedSpace
  (sheafCompose _ (ihom (ModuleCat.of k
      (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))).mapIso
      ((Sheaf.pullback (ModuleCat.{u} k)
        (ofHom (ContinuousMap.subtypeVal (σ.regStratumSlice h s)))).mapIso
        (eqToIso ((σ.isManifoldBoundaryPair_regStratumIic J s).orientationSheaf_def k))) ≪≫
    (σ.isNormalCoordinate_regStratumSlice h s).sliceOrientationSheafIso k ≪≫
    (orientationSheafPullbackIsoOfIsLocalHomeomorph k
      (modelWithCornersHalfSpaceOrSelf (dim s + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat)
      (modelWithCornersHalfSpaceOrSelf (dim s + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat)
      (σ.regStratumSliceFootprint h s) (σ.isLocalHomeomorph_regStratumSliceFootprint h s)).symm ≪≫
    (Sheaf.pullback (ModuleCat.{u} k) (ofHom (σ.regStratumSliceFootprint h s))).mapIso
      (eqToIso ((σ.isManifoldBoundaryPair_regStratumIic I s).orientationSheaf_def k)).symm

theorem regStratumSliceNormalOrientationIso_def {I J : Finset A} (h : I ⊆ J) (s : S) :
    σ.regStratumSliceNormalOrientationIso k h s =
      letI := (σ.isManifoldBoundaryPair_regStratumIic J s).chartedSpace
      letI := (σ.isManifoldBoundaryPair_regStratumIic I s).chartedSpace
      letI := (σ.isNormalCoordinate_regStratumSlice h s).chartedSpace
      (sheafCompose _ (ihom (ModuleCat.of k
          (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))).mapIso
          ((Sheaf.pullback (ModuleCat.{u} k)
            (ofHom (ContinuousMap.subtypeVal (σ.regStratumSlice h s)))).mapIso
            (eqToIso ((σ.isManifoldBoundaryPair_regStratumIic J s).orientationSheaf_def k))) ≪≫
        (σ.isNormalCoordinate_regStratumSlice h s).sliceOrientationSheafIso k ≪≫
        (orientationSheafPullbackIsoOfIsLocalHomeomorph k
          (modelWithCornersHalfSpaceOrSelf (dim s + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat)
          (modelWithCornersHalfSpaceOrSelf (dim s + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat)
          (σ.regStratumSliceFootprint h s)
          (σ.isLocalHomeomorph_regStratumSliceFootprint h s)).symm ≪≫
        (Sheaf.pullback (ModuleCat.{u} k) (ofHom (σ.regStratumSliceFootprint h s))).mapIso
          (eqToIso ((σ.isManifoldBoundaryPair_regStratumIic I s).orientationSheaf_def k)).symm :=
  (rfl)

/-- The forward map of `regStratumSliceNormalOrientationIso`: read the orientation sheaf of
`Y_J^s` in its charts, apply the slice isomorphism, then the inverse of
`SymplecticGeometry.orientationSheafPullbackIsoOfIsLocalHomeomorph` for the footprint map of the
slice in the closed stratum, and read the orientation sheaf of `Y_I^s` back. -/
theorem regStratumSliceNormalOrientationIso_hom {I J : Finset A} (h : I ⊆ J) (s : S) :
    (σ.regStratumSliceNormalOrientationIso k h s).hom =
      letI := (σ.isManifoldBoundaryPair_regStratumIic J s).chartedSpace
      letI := (σ.isManifoldBoundaryPair_regStratumIic I s).chartedSpace
      letI := (σ.isNormalCoordinate_regStratumSlice h s).chartedSpace
      (sheafCompose _ (ihom (ModuleCat.of k
          (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))).map
          ((Sheaf.pullback (ModuleCat.{u} k)
            (ofHom (ContinuousMap.subtypeVal (σ.regStratumSlice h s)))).map
            (eqToHom ((σ.isManifoldBoundaryPair_regStratumIic J s).orientationSheaf_def k))) ≫
        ((σ.isNormalCoordinate_regStratumSlice h s).sliceOrientationSheafIso k).hom ≫
        (orientationSheafPullbackIsoOfIsLocalHomeomorph k
          (modelWithCornersHalfSpaceOrSelf (dim s + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat)
          (modelWithCornersHalfSpaceOrSelf (dim s + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat)
          (σ.regStratumSliceFootprint h s)
          (σ.isLocalHomeomorph_regStratumSliceFootprint h s)).inv ≫
        (Sheaf.pullback (ModuleCat.{u} k) (ofHom (σ.regStratumSliceFootprint h s))).map
          (eqToHom ((σ.isManifoldBoundaryPair_regStratumIic I s).orientationSheaf_def k).symm) := by
  simp only [regStratumSliceNormalOrientationIso_def, Iso.trans_hom, Iso.symm_hom,
    Functor.mapIso_hom, eqToIso.hom, eqToIso.inv]

end OrientationIso

end TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

end
