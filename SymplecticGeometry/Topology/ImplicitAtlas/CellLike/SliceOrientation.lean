/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Slice.ZeroDim
public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.ClosedStratum
public import SymplecticGeometry.Topology.ImplicitAtlas.SliceNormalOrientation.Basic
import SymplecticGeometry.CategoryTheory.Sites.Whiskering.ModuleCat
import SymplecticGeometry.Topology.ImplicitAtlas.SliceNormalOrientation.Self
import SymplecticGeometry.Topology.Sheaves.Pullback.Ihom.IsoUnit

/-!
# The closed strata of the regular loci along the footprint maps

Let `σ` be a cell-like stratification of an implicit atlas with boundary `𝒜` by a preorder `S`
with dimension function `dim` (`TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification`), and
let `I ⊆ J`. Write `Y_I^s = σ.regStratumIic I s` for the closed stratum of `s` in the regular locus
`X_I^reg`, a manifold with boundary `∂Y_I^s = σ.regStratumIio I s` of dimension `dim s + m_I`
(`isManifoldBoundaryPair_regStratumIic`), charted by
`TauCeti.IsManifoldBoundaryPair.chartedSpace`. Write `C_IJ = regLocusSlice h` for the slice of
`X_J^reg` over `X_I^reg` and `ψ_IJ = regLocusSliceFootprint h` for its footprint map.

* `regLocusSliceFootprint_mem_regStratumIic_iff`: since `σ_I ∘ ψ_IJ = σ_J` on the zero set
  (`stratum_footprintMap`), a point of `C_IJ` lies in `Y_J^s` exactly when `ψ_IJ` sends it into
  `Y_I^s`. So the footprint map
  `TauCeti.ImplicitAtlasWithBoundary.regLocusSliceInterFootprint h
  (σ.regLocusSliceFootprint_mem_regStratumIic_iff h s)` of the part `C_IJ ∩ Y_J^s` of the
  slice (`Y_J^s ↓∩ C_IJ`) into `Y_I^s` is a local homeomorphism
  (`TauCeti.ImplicitAtlasWithBoundary.isLocalHomeomorph_regLocusSliceInterFootprint`).
  `CellLike/StratumBoundarySlice.lean` does the same for their boundaries.
* `regStratumIicSliceInclusion h s`: the inclusion `Y_J^s ↓∩ C_IJ → C_IJ`, with its source
  written as `Y_J^s ↓∩ C_IJ`, the source of the inclusion into `Y_J^s` and of the footprint map,
  so that the statements of condition 3 compose morphisms of sheaves over one spelling of it.
* `exists_openPartialHomeomorph_halfSpaceOrSelf_stratum`: the cell-like local product models of
  condition 2 of Pardon's Definition 6.1.6, read on the part `X_J^P` of `X_J` with strata in a set
  `P`, for a pair `(P, Q)` of sets of strata that cell-like stratifications read as manifolds with
  boundary (`TauCeti.IsManifoldBoundaryPair.exists_openPartialHomeomorph_prod`), and on the model
  `HalfSpaceOrSelf n` of their dimension `n`. For `(Iic s, Iio s)` this is how Tau Ceti's
  `TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification.restrictAtlas` builds its product
  charts, without its finiteness hypothesis on `S`, followed by the passage to the model
  `SymplecticGeometry.exists_openPartialHomeomorph_halfSpaceOrSelf_prod`, which
  `TauCeti.ImplicitAtlasWithBoundary.exists_openPartialHomeomorph_halfSpaceOrSelf` also uses.
  `CellLike/StratumBoundarySlice.lean` uses the pair `(Iio t, ∅)`.
* `isNormalCoordinate_of_eq_preimage_stratum`: for such a pair `(P, Q)`, `s_(J ∖ I)` is a normal
  coordinate of the slice `C_IJ ∩ Y` in the part `Y` of `X_J^reg` with strata in `P`, given that
  the interior of `Y` is its part with strata outside `Q`. Its normal slice charts are the
  product charts above, pulled back along the open embedding `Set.restrictPreimage Subtype.val`
  of `Y` into `σ_J⁻¹(P)`, through
  `TauCeti.ImplicitAtlasWithBoundary.isNormalCoordinate_of_product`.
  `CellLike/StratumBoundarySlice.lean` applies it to `∂Y_J^t`.
* `isNormalCoordinate_regStratumSlice`: `s_(J ∖ I)` is a normal coordinate of `C_IJ ∩ Y_J^s` in
  `Y_J^s`, for the charts of `Y_J^s` and the model of `Y_I^s`: the case `(Iic s, Iio s)` of
  `isNormalCoordinate_of_eq_preimage_stratum`.
* `regStratumSliceNormalOrientationIso h s`: the isomorphism
  `Hom(k ⊗ o(E_(J∖I)), i^* o_(Y_J^s)) ≅ ψ^* o_(Y_I^s)` of sheaves of `k`-modules on
  `C_IJ ∩ Y_J^s`, for its inclusion `i` into `Y_J^s` and its footprint map `ψ`: the slice
  isomorphism `SymplecticGeometry.IsNormalCoordinate.sliceOrientationSheafIso` followed by the
  inverse of `SymplecticGeometry.orientationSheafPullbackIsoOfIsLocalHomeomorph`, as
  `TauCeti.ImplicitAtlasWithBoundary.regLocusSliceNormalOrientationIso` is for `X_J^reg`.
* `regStratumSliceNormalOrientationIso_self`: at `subset_refl I`, where `Y_I^s ↓∩ C_II` is all
  of `Y_I^s`, its footprint map is the inclusion `i`
  (`TauCeti.ImplicitAtlasWithBoundary.regLocusSliceInterFootprint_self`) and `E_∅` is the zero
  space, this isomorphism is made of canonical identifications only: the removal of the unit
  `k ⊗ o(E_∅) ≅ k` (`CategoryTheory.Sheaf.sheafComposeIhomIsoOfIsoUnit`), the pullback along
  `i` of `TopCat.Sheaf.pullbackIdIso`, and `TopCat.Sheaf.pullbackCompIsoOfEq`, with no sign. These
  are the identifications of
  `TauCeti.ImplicitAtlasWithBoundary.regLocusSliceNormalOrientationIso_self` for `X_I^reg`, and
  both follow from
  `SymplecticGeometry.IsNormalCoordinate.sliceOrientationSheafIso_trans_symm_of_eq_subtypeVal`,
  here after the orientation sheaf of `Y_I^s` is identified with that of its charts.
* `regStratumSliceNormalOrientationIso_self_comm`: so at `subset_refl I` the compatibility of
  condition 3 with the footprint maps (`Orientation.normalIso_footprintMap` in
  `CellLike/Orientation.lean`) holds for any morphism in place of the isomorphism of condition 3:
  once both slice comparisons are written with the identifications above, both sides are the
  same identification followed by the pullback of that morphism along the footprint map. This
  uses that removing a unit twist commutes with the pullback
  (`TopCat.Sheaf.pullbackSheafComposeIso_inv_app_comp_map_sheafComposeIhomIsoOfIsoUnit_hom_app`)
  and with the exchange of two twists
  (`CategoryTheory.Sheaf.sheafComposeIhomCompIhomIso_hom_app_comp_sheafComposeIhomIsoOfIsoUnit`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, §6.1
  (Definition 6.1.6, conditions 2 and 3).
-/

public section

noncomputable section

open CategoryTheory Set Topology TopCat SymplecticGeometry TensorProduct Set.Notation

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

/-- On the slice `C_IJ`, the footprint map `ψ_IJ` preserves the strata. -/
theorem stratum_regLocusSliceFootprint {I J : Finset A} (h : I ⊆ J) (y : 𝒜.regLocusSlice h) :
    σ.stratum I (𝒜.regLocusSliceFootprint h y : T I) = σ.stratum J ((y : 𝒜.regLocus J) : T J) := by
  rw [coe_regLocusSliceFootprint_apply]
  exact σ.stratum_footprintMap h _

/-- A point of the slice `C_IJ` has its footprint in the closed stratum `Y_I^s` exactly when it
lies in the closed stratum `Y_J^s`. -/
theorem regLocusSliceFootprint_mem_regStratumIic_iff {I J : Finset A} (h : I ⊆ J) (s : S)
    (y : 𝒜.regLocusSlice h) :
    𝒜.regLocusSliceFootprint h y ∈ σ.regStratumIic I s ↔
      (y : 𝒜.regLocus J) ∈ σ.regStratumIic J s := by
  rw [mem_regStratumIic_iff, mem_regStratumIic_iff, stratum_regLocusSliceFootprint]

/-- The inclusion `Y_J^s ↓∩ C_IJ → C_IJ` of the part of the slice `C_IJ` in the closed stratum
`Y_J^s`: `ContinuousMap.restrictPreimage` of the inclusion `Y_J^s → X_J^reg` to `C_IJ`. Its
source is written `Y_J^s ↓∩ C_IJ`, as for the inclusion into `Y_J^s` and the footprint map
`TauCeti.ImplicitAtlasWithBoundary.regLocusSliceInterFootprint`, and not as the preimage under
`⇑(ContinuousMap.subtypeVal _)` that `ContinuousMap.restrictPreimage` gives it. The two types
agree only once that coercion is unfolded, so morphisms of sheaves written over the preimage
could not be rewritten together with those over `Y_J^s ↓∩ C_IJ`. -/
abbrev regStratumIicSliceInclusion {I J : Finset A} (h : I ⊆ J) (s : S) :
    C(σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h, 𝒜.regLocusSlice h) :=
  (ContinuousMap.subtypeVal (σ.regStratumIic J s)).restrictPreimage (𝒜.regLocusSlice h)

/-- `regStratumIicSliceInclusion` keeps the underlying point of the regular locus. -/
@[simp]
theorem coe_regStratumIicSliceInclusion_apply {I J : Finset A} (h : I ⊆ J) (s : S)
    (x : σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h) :
    (σ.regStratumIicSliceInclusion h s x : 𝒜.regLocus J) = x :=
  (rfl)

/-- The square of inclusions of `Y_J^s ↓∩ C_IJ` into `X_J^reg`, in `TopCat`: through `C_IJ`
and through `Y_J^s`. -/
theorem ofHom_regStratumIicSliceInclusion_comp_ofHom_subtypeVal {I J : Finset A} (h : I ⊆ J)
    (s : S) :
    ofHom (σ.regStratumIicSliceInclusion h s) ≫
        ofHom (ContinuousMap.subtypeVal (𝒜.regLocusSlice h)) =
      ofHom (ContinuousMap.subtypeVal (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h)) ≫
        ofHom (ContinuousMap.subtypeVal (σ.regStratumIic J s)) :=
  (rfl)

/-- **Product charts on a union of strata.** Let `I ⊆ J`, let `P` and `Q` be sets of strata, and
let `n` be an integer such that for every cell-like stratification `τ` of a space by `S`, for the
dimensions `dim s + m_I`, the pair `(τ⁻¹(P), τ⁻¹(Q))` is a manifold with boundary of dimension `n`.
Then for a point `x` of `Z_IJ` whose footprint `ψ_IJ(x)` is regular and whose stratum lies in `P`,
the part `X_J^P` of `X_J` with strata in `P` has a chart at `x` with values in
`HalfSpaceOrSelf n × E_(J ∖ I)`: its second factor is `s_(J ∖ I)`, and a point of its source has
its stratum in `Q` exactly when the model does not send its first factor into the interior of its
range. -/
theorem exists_openPartialHomeomorph_halfSpaceOrSelf_stratum {I J : Finset A} (h : I ⊆ J)
    (P Q : Set S) (n : ℤ)
    (hPQ : ∀ (F : Type u) [TopologicalSpace F] (τ : F → S),
      IsCellLike τ (fun s ↦ dim s + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)) →
        IsManifoldBoundaryPair (τ ⁻¹' P) (τ ⁻¹' Q) n)
    (x : kuranishiZeroSet 𝒜.kuranishi I J) (hx : 𝒜.footprintMap h x ∈ 𝒜.regLocus I)
    (hxP : σ.stratum J x.val ∈ P) :
    ∃ c : OpenPartialHomeomorph (σ.stratum J ⁻¹' P)
        (HalfSpaceOrSelf.{u} n.toNat × ((α : ↥(J \ I)) → E α)),
      ⟨x.val, hxP⟩ ∈ c.source ∧
        (∀ y ∈ c.source, σ.stratum J y ∈ Q ↔ modelWithCornersHalfSpaceOrSelf _ (c y).1 ∉
          interior (range (modelWithCornersHalfSpaceOrSelf n.toNat))) ∧
        ∀ y ∈ c.source, (c y).2 = kuranishiSdiff 𝒜.kuranishi I J y := by
  obtain ⟨F, _, τ, hτ, e, hxe, he, hστ⟩ := σ.exists_openPartialHomeomorph_stratum h x hx
  obtain ⟨c, hxc, hB, hg⟩ := exists_openPartialHomeomorph_halfSpaceOrSelf_prod
    (B := Subtype.val ⁻¹' (σ.stratum J ⁻¹' Q))
    (g := fun y : σ.stratum J ⁻¹' P ↦ kuranishiSdiff 𝒜.kuranishi I J y) <| by
    rcases (hPQ F τ hτ).exists_openPartialHomeomorph_prod e
        (P := σ.stratum J ⁻¹' P) (Q := σ.stratum J ⁻¹' Q) (fun y hy ↦ by simp [hστ y hy])
        (fun y hy ↦ by simp [hστ y hy]) hxe hxP with
      ⟨m, hm, c, hcx, hce, hcQ, hc⟩ | ⟨m, hm, c, hcx, hce, hcQ, hc⟩
    · exact Or.inl ⟨m, hm, c, hcx, hcQ, fun y hy ↦ by rw [hc y hy, he y.val (hce hy)]⟩
    · exact Or.inr ⟨m, hm, c, hcx, hcQ, fun y hy ↦ by rw [hc y hy, he y.val (hce hy)]⟩
  exact ⟨c, hxc, fun y hy ↦ by simpa using hB y hy, hg⟩

/-- **`s_(J ∖ I)` is a normal coordinate of the slice in a union of strata.** Let `I ⊆ J`, and let
`P`, `Q` and `n` be as in `exists_openPartialHomeomorph_halfSpaceOrSelf_stratum`. Let `Y` be the
part of `X_J^reg` whose strata lie in `P`, a space charted on `H`, such that a point of `Y` lies in
the interior of `Y` for `𝓘` exactly when its stratum does not lie in `Q`. Then
`s_(J ∖ I) : Y → E_(J ∖ I)` is a normal coordinate of `C_IJ ∩ Y` in `Y`, for `𝓘` and the model
`HalfSpaceOrSelf n`. Its normal slice charts are the charts of
`exists_openPartialHomeomorph_halfSpaceOrSelf_stratum`, pulled back along the open embedding
`Set.restrictPreimage Subtype.val` of `Y` into `σ_J⁻¹(P)`
(`TauCeti.ImplicitAtlasWithBoundary.isNormalCoordinate_of_product`). -/
theorem isNormalCoordinate_of_eq_preimage_stratum {I J : Finset A} (h : I ⊆ J) (P Q : Set S)
    (n : ℤ)
    (hPQ : ∀ (F : Type u) [TopologicalSpace F] (τ : F → S),
      IsCellLike τ (fun s ↦ dim s + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)) →
        IsManifoldBoundaryPair (τ ⁻¹' P) (τ ⁻¹' Q) n)
    {F H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
    (𝓘 : ModelWithCorners ℝ F H) {Y : Set (𝒜.regLocus J)} [ChartedSpace H Y]
    (hY : Y = Subtype.val ⁻¹' (σ.stratum J ⁻¹' P))
    (hint : ∀ y : Y, y ∈ 𝓘.interior Y ↔ σ.stratum J ((y : 𝒜.regLocus J) : T J) ∉ Q) :
    IsNormalCoordinate 𝓘 (modelWithCornersHalfSpaceOrSelf.{u} n.toNat)
      (fun y : Y ↦ kuranishiSdiff 𝒜.kuranishi I J ((y : 𝒜.regLocus J) : T J))
      (Y ↓∩ 𝒜.regLocusSlice h) := by
  subst hY
  refine 𝒜.isNormalCoordinate_of_product h 𝓘 _ Subtype.val continuous_subtypeVal
    (g := Subtype.val)
    ((𝒜.isOpen_regLocus J).isOpenEmbedding_subtypeVal.restrictPreimage _)
    (fun y ↦ congrArg Subtype.val (restrictPreimage_mk _ y.property))
    {y | σ.stratum J y ∉ Q} hint fun ⟨x, hxP⟩ hx ↦ ?_
  obtain ⟨hz, hreg⟩ := 𝒜.mem_regLocusSlice.1 hx
  obtain ⟨c, hxc, hbd, hsnd⟩ :=
    σ.exists_openPartialHomeomorph_halfSpaceOrSelf_stratum h P Q n hPQ ⟨_, hz⟩ hreg hxP
  refine ⟨c, ?_, fun y hy ↦ (hbd y hy).not_left, hsnd⟩
  rwa [restrictPreimage_mk]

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
      (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h) :=
  letI := (σ.isManifoldBoundaryPair_regStratumIic J s).chartedSpace
  σ.isNormalCoordinate_of_eq_preimage_stratum h (Iic s) (Iio s) _
    (fun _ _ _ hτ ↦ hτ.isManifoldBoundaryPair s) _ (σ.regStratumIic_eq_preimage J s)
    fun y ↦ by simp [(σ.isManifoldBoundaryPair_regStratumIic J s).interior_chartedSpace,
      mem_regStratumIio_iff]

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
map `regLocusSliceInterFootprint` and `E_(J∖I) = ∏_(α ∈ J∖I) E_α`, this is the isomorphism
`Hom(k ⊗ o(E_(J∖I)), i^* o_(Y_J^s)) ≅ ψ^* o_(Y_I^s)` of sheaves of `k`-modules on
`C_IJ ∩ Y_J^s`, for the charts of `C_IJ ∩ Y_J^s` as the slice of the normal coordinate
`s_(J∖I)` (`isNormalCoordinate_regStratumSlice`). The orientation sheaves of `Y_J^s` and `Y_I^s`
are those of their charts (`TauCeti.IsManifoldBoundaryPair.orientationSheaf_def`); between them,
this is the slice isomorphism `SymplecticGeometry.IsNormalCoordinate.sliceOrientationSheafIso`,
followed by the inverse of the identification
`SymplecticGeometry.orientationSheafPullbackIsoOfIsLocalHomeomorph` of the orientation sheaf of
`C_IJ ∩ Y_J^s` with the pullback of that of `Y_I^s` along the local homeomorphism `ψ`
(`isLocalHomeomorph_regLocusSliceInterFootprint`). -/
def regStratumSliceNormalOrientationIso {I J : Finset A} (h : I ⊆ J) (s : S) :
    (sheafCompose _ (ihom (ModuleCat.of k
        (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))).obj
        ((Sheaf.pullback (ModuleCat.{u} k)
          (ofHom (ContinuousMap.subtypeVal (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h)))).obj
          ((σ.isManifoldBoundaryPair_regStratumIic J s).orientationSheaf k)) ≅
      (Sheaf.pullback (ModuleCat.{u} k) (ofHom (𝒜.regLocusSliceInterFootprint h
          (σ.regLocusSliceFootprint_mem_regStratumIic_iff h s)))).obj
        ((σ.isManifoldBoundaryPair_regStratumIic I s).orientationSheaf k) :=
  letI := (σ.isManifoldBoundaryPair_regStratumIic J s).chartedSpace
  letI := (σ.isManifoldBoundaryPair_regStratumIic I s).chartedSpace
  letI := (σ.isNormalCoordinate_regStratumSlice h s).chartedSpace
  (sheafCompose _ (ihom (ModuleCat.of k
      (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))).mapIso
      ((Sheaf.pullback (ModuleCat.{u} k)
        (ofHom (ContinuousMap.subtypeVal (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h)))).mapIso
        (eqToIso ((σ.isManifoldBoundaryPair_regStratumIic J s).orientationSheaf_def k))) ≪≫
    (σ.isNormalCoordinate_regStratumSlice h s).sliceOrientationSheafIso k ≪≫
    (orientationSheafPullbackIsoOfIsLocalHomeomorph k
      (modelWithCornersHalfSpaceOrSelf (dim s + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat)
      (modelWithCornersHalfSpaceOrSelf (dim s + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat)
      (𝒜.regLocusSliceInterFootprint h (σ.regLocusSliceFootprint_mem_regStratumIic_iff h s))
      (𝒜.isLocalHomeomorph_regLocusSliceInterFootprint h
        (σ.regLocusSliceFootprint_mem_regStratumIic_iff h s))).symm ≪≫
    (Sheaf.pullback (ModuleCat.{u} k) (ofHom (𝒜.regLocusSliceInterFootprint h
        (σ.regLocusSliceFootprint_mem_regStratumIic_iff h s)))).mapIso
      (eqToIso ((σ.isManifoldBoundaryPair_regStratumIic I s).orientationSheaf_def k)).symm

theorem regStratumSliceNormalOrientationIso_def {I J : Finset A} (h : I ⊆ J) (s : S) :
    σ.regStratumSliceNormalOrientationIso k h s =
      letI := (σ.isManifoldBoundaryPair_regStratumIic J s).chartedSpace
      letI := (σ.isManifoldBoundaryPair_regStratumIic I s).chartedSpace
      letI := (σ.isNormalCoordinate_regStratumSlice h s).chartedSpace
      (sheafCompose _ (ihom (ModuleCat.of k
          (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))).mapIso
          ((Sheaf.pullback (ModuleCat.{u} k)
            (ofHom (ContinuousMap.subtypeVal (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h)))).mapIso
            (eqToIso ((σ.isManifoldBoundaryPair_regStratumIic J s).orientationSheaf_def k))) ≪≫
        (σ.isNormalCoordinate_regStratumSlice h s).sliceOrientationSheafIso k ≪≫
        (orientationSheafPullbackIsoOfIsLocalHomeomorph k
          (modelWithCornersHalfSpaceOrSelf (dim s + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat)
          (modelWithCornersHalfSpaceOrSelf (dim s + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat)
          (𝒜.regLocusSliceInterFootprint h (σ.regLocusSliceFootprint_mem_regStratumIic_iff h s))
          (𝒜.isLocalHomeomorph_regLocusSliceInterFootprint h
              (σ.regLocusSliceFootprint_mem_regStratumIic_iff h s))).symm ≪≫
        (Sheaf.pullback (ModuleCat.{u} k) (ofHom (𝒜.regLocusSliceInterFootprint h
            (σ.regLocusSliceFootprint_mem_regStratumIic_iff h s)))).mapIso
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
            (ofHom (ContinuousMap.subtypeVal (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h)))).map
            (eqToHom ((σ.isManifoldBoundaryPair_regStratumIic J s).orientationSheaf_def k))) ≫
        ((σ.isNormalCoordinate_regStratumSlice h s).sliceOrientationSheafIso k).hom ≫
        (orientationSheafPullbackIsoOfIsLocalHomeomorph k
          (modelWithCornersHalfSpaceOrSelf (dim s + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat)
          (modelWithCornersHalfSpaceOrSelf (dim s + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat)
          (𝒜.regLocusSliceInterFootprint h (σ.regLocusSliceFootprint_mem_regStratumIic_iff h s))
          (𝒜.isLocalHomeomorph_regLocusSliceInterFootprint h
              (σ.regLocusSliceFootprint_mem_regStratumIic_iff h s))).inv ≫
        (Sheaf.pullback (ModuleCat.{u} k) (ofHom (𝒜.regLocusSliceInterFootprint h
            (σ.regLocusSliceFootprint_mem_regStratumIic_iff h s)))).map
          (eqToHom ((σ.isManifoldBoundaryPair_regStratumIic I s).orientationSheaf_def k).symm) := by
  simp only [regStratumSliceNormalOrientationIso_def, Iso.trans_hom, Iso.symm_hom,
    Functor.mapIso_hom, eqToIso.hom, eqToIso.inv]

/-- **The slice comparison on the slice of a closed stratum over itself.** At `subset_refl I`,
the part `Y_I^s ↓∩ C_II` of the slice is all of `Y_I^s` (`regLocusSlice_self`), its footprint map
`ψ` is the inclusion `i : Y_I^s ↓∩ C_II → Y_I^s` (`regLocusSliceInterFootprint_self`), and the
normal factor `E_∅ = ∏_(α ∈ I∖I) E_α` is the zero space. The isomorphism
`regStratumSliceNormalOrientationIso` at `subset_refl I` is then

* the identification `CategoryTheory.Sheaf.sheafComposeIhomIsoOfIsoUnit` of
  `Hom(k ⊗ o(E_∅), i^* o_(Y_I^s))` with `i^* o_(Y_I^s)`, given by
  `TauCeti.baseChangeOrientationModuleIsoUnit : k ⊗ o(E_∅) ≅ k`,
* followed by the pullback along `i` of the inverse of `TopCat.Sheaf.pullbackIdIso` at
  `o_(Y_I^s)`,
* followed by `TopCat.Sheaf.pullbackCompIsoOfEq` at `o_(Y_I^s)`, for `i ≫ 𝟙 = ψ`.

These are the identifications of
`TauCeti.ImplicitAtlasWithBoundary.regLocusSliceNormalOrientationIso_self` for `X_I^reg`. -/
theorem regStratumSliceNormalOrientationIso_self (I : Finset A) (s : S) :
    σ.regStratumSliceNormalOrientationIso k (subset_refl I) s =
      (Sheaf.sheafComposeIhomIsoOfIsoUnit
          (baseChangeOrientationModuleIsoUnit ((α : (I \ I : Finset A)) → E α) k)).app _ ≪≫
        (Sheaf.pullback (ModuleCat.{u} k) (ofHom (ContinuousMap.subtypeVal
          (σ.regStratumIic I s ↓∩ 𝒜.regLocusSlice (subset_refl I))))).mapIso
          ((Sheaf.pullbackIdIso (ModuleCat.{u} k) (TopCat.of (σ.regStratumIic I s))).symm.app
            ((σ.isManifoldBoundaryPair_regStratumIic I s).orientationSheaf k)) ≪≫
        (Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k)
          (f := ofHom (ContinuousMap.subtypeVal
            (σ.regStratumIic I s ↓∩ 𝒜.regLocusSlice (subset_refl I))))
          (g := 𝟙 (TopCat.of (σ.regStratumIic I s)))
          (h := ofHom (𝒜.regLocusSliceInterFootprint (subset_refl I)
            (σ.regLocusSliceFootprint_mem_regStratumIic_iff (subset_refl I) s)))
          (by rw [regLocusSliceInterFootprint_self, Category.comp_id])).app
          ((σ.isManifoldBoundaryPair_regStratumIic I s).orientationSheaf k) := by
  let := (σ.isManifoldBoundaryPair_regStratumIic I s).chartedSpace
  let := (σ.isNormalCoordinate_regStratumSlice (subset_refl I) s).chartedSpace
  -- the normal factor `E_∅` is a product over the empty set `I ∖ I`
  have : Subsingleton ((α : (I \ I : Finset A)) → E α) :=
    ⟨fun _ _ ↦ funext fun α ↦ absurd α.property (by simp)⟩
  rw [regStratumSliceNormalOrientationIso_def]
  -- the orientation sheaf of `Y_I^s` and that of its charts are the same sheaf, read on both
  -- sides, so they can be identified before the computation
  generalize (σ.isManifoldBoundaryPair_regStratumIic I s).orientationSheaf_def k = e
  generalize (σ.isManifoldBoundaryPair_regStratumIic I s).orientationSheaf k = F at e ⊢
  subst e
  simp only [eqToIso_refl, Iso.refl_symm, Functor.mapIso_refl, Iso.refl_trans, Iso.trans_refl]
  exact IsNormalCoordinate.sliceOrientationSheafIso_trans_symm_of_eq_subtypeVal
    (σ.isNormalCoordinate_regStratumSlice (subset_refl I) s) k _ _
    (𝒜.regLocusSliceInterFootprint_self I _)

/-- The forward map of `regStratumSliceNormalOrientationIso` at `subset_refl I`, read from
`regStratumSliceNormalOrientationIso_self`. -/
theorem regStratumSliceNormalOrientationIso_self_hom (I : Finset A) (s : S) :
    (σ.regStratumSliceNormalOrientationIso k (subset_refl I) s).hom =
      (Sheaf.sheafComposeIhomIsoOfIsoUnit
          (baseChangeOrientationModuleIsoUnit ((α : (I \ I : Finset A)) → E α) k)).hom.app _ ≫
        (Sheaf.pullback (ModuleCat.{u} k) (ofHom (ContinuousMap.subtypeVal
          (σ.regStratumIic I s ↓∩ 𝒜.regLocusSlice (subset_refl I))))).map
          ((Sheaf.pullbackIdIso (ModuleCat.{u} k) (TopCat.of (σ.regStratumIic I s))).inv.app
            ((σ.isManifoldBoundaryPair_regStratumIic I s).orientationSheaf k)) ≫
        (Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k)
          (f := ofHom (ContinuousMap.subtypeVal
            (σ.regStratumIic I s ↓∩ 𝒜.regLocusSlice (subset_refl I))))
          (g := 𝟙 (TopCat.of (σ.regStratumIic I s)))
          (h := ofHom (𝒜.regLocusSliceInterFootprint (subset_refl I)
            (σ.regLocusSliceFootprint_mem_regStratumIic_iff (subset_refl I) s)))
          (by rw [regLocusSliceInterFootprint_self, Category.comp_id])).hom.app
          ((σ.isManifoldBoundaryPair_regStratumIic I s).orientationSheaf k) := by
  rw [regStratumSliceNormalOrientationIso_self]
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Iso.symm_hom]

/-- The last step of `regStratumSliceNormalOrientationIso_self_comm`: the pullback identifications
that remain once both twists are removed. It is stated for arbitrary maps, so that the footprint
maps, equal to the inclusions only up to a proof, can be replaced by them. -/
private theorem regStratumSliceNormalOrientationIso_self_comm_aux_pullback
    {k : Type u} [CommRing k] {Z Y C X : TopCat.{u}} (i : Z ⟶ Y) (j : Y ⟶ X)
    (r : Z ⟶ C) (c foot : C ⟶ X) (ψ : Z ⟶ Y) (efoot : c ≫ 𝟙 X = foot)
    (eψ : i ≫ 𝟙 Y = ψ)
    (h₁ : r ≫ c = i ≫ j) (h₂ : ψ ≫ j = r ≫ foot) (K : ModuleCat.{u} k)
    [∀ z : Z, Limits.PreservesColimitsOfShape (TopologicalSpace.OpenNhds z)ᵒᵖ (ihom K)]
    [∀ y : Y, Limits.PreservesColimitsOfShape (TopologicalSpace.OpenNhds y)ᵒᵖ (ihom K)]
    (o : X.Sheaf (ModuleCat.{u} k)) {F : Y.Sheaf (ModuleCat.{u} k)}
    (φ : (sheafCompose _ (ihom K)).obj ((Sheaf.pullback (ModuleCat.{u} k) j).obj o) ⟶ F) :
    (Sheaf.pullbackSheafComposeIso (ihom K) i).inv.app _ ≫ (Sheaf.pullback _ i).map φ ≫
        (Sheaf.pullback _ i).map ((Sheaf.pullbackIdIso _ Y).inv.app F) ≫
        (Sheaf.pullbackCompIsoOfEq _ eψ).hom.app F =
      (sheafCompose _ (ihom K)).map
          ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k) (f := i) (g := j) rfl).hom.app o ≫
            (Sheaf.pullbackCompIsoOfEq _ h₁).inv.app o ≫
            (Sheaf.pullback _ r).map
              ((Sheaf.pullback _ c).map ((Sheaf.pullbackIdIso _ X).inv.app o)) ≫
            (Sheaf.pullback _ r).map ((Sheaf.pullbackCompIsoOfEq _ efoot).hom.app o) ≫
            (Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k) (f := r) (g := foot) rfl).hom.app o ≫
            (Sheaf.pullbackCompIsoOfEq _ h₂).inv.app o) ≫
        (Sheaf.pullbackSheafComposeIso (ihom K) ψ).inv.app _ ≫ (Sheaf.pullback _ ψ).map φ := by
  obtain rfl : foot = c := efoot.symm.trans (Category.comp_id c)
  obtain rfl : ψ = i := eψ.symm.trans (Category.comp_id i)
  rw [Sheaf.pullbackCompIsoOfEq_hom_app_comp_id, Sheaf.pullbackCompIsoOfEq_hom_app_comp_id]
  simp only [← Functor.map_comp, ← Functor.map_comp_assoc, Iso.inv_hom_id_app]
  simp only [Functor.id_obj, Category.comp_id, CategoryTheory.Functor.map_id, Category.id_comp]
  rw [reassoc_of% (Sheaf.pullbackCompIsoOfEq_inv_app_comp_hom_app_of_eq h₁ rfl rfl h₂)]
  simp

/-- The step of `regStratumSliceNormalOrientationIso_self_comm` after the slice comparisons are
unfolded, for arbitrary maps in place of the inclusions and footprint maps. -/
private theorem regStratumSliceNormalOrientationIso_self_comm_aux
    {k : Type u} [CommRing k] {Z Y C X : TopCat.{u}} (i : Z ⟶ Y) (j : Y ⟶ X)
    (r : Z ⟶ C) (c foot : C ⟶ X) (ψ : Z ⟶ Y) (efoot : c ≫ 𝟙 X = foot)
    (eψ : i ≫ 𝟙 Y = ψ)
    (h₁ : r ≫ c = i ≫ j) (h₂ : ψ ≫ j = r ≫ foot) (K L' : ModuleCat.{u} k)
    (e : L' ≅ MonoidalCategory.tensorUnit (ModuleCat.{u} k))
    [∀ z : Z, Limits.PreservesColimitsOfShape (TopologicalSpace.OpenNhds z)ᵒᵖ (ihom K)]
    [∀ y : Y, Limits.PreservesColimitsOfShape (TopologicalSpace.OpenNhds y)ᵒᵖ (ihom K)]
    [∀ z : Z, Limits.PreservesColimitsOfShape (TopologicalSpace.OpenNhds z)ᵒᵖ (ihom L')]
    [∀ y : C, Limits.PreservesColimitsOfShape (TopologicalSpace.OpenNhds y)ᵒᵖ (ihom L')]
    (o : X.Sheaf (ModuleCat.{u} k)) {F : Y.Sheaf (ModuleCat.{u} k)}
    (φ : (sheafCompose _ (ihom K)).obj ((Sheaf.pullback (ModuleCat.{u} k) j).obj o) ⟶ F) :
    (sheafCompose _ (ihom L')).map ((Sheaf.pullbackSheafComposeIso (ihom K) i).inv.app _ ≫
        (Sheaf.pullback _ i).map φ) ≫
        (CategoryTheory.Sheaf.sheafComposeIhomIsoOfIsoUnit e).hom.app _ ≫
        (Sheaf.pullback _ i).map ((Sheaf.pullbackIdIso _ Y).inv.app F) ≫
        (Sheaf.pullbackCompIsoOfEq _ eψ).hom.app F =
      (CategoryTheory.Sheaf.sheafComposeIhomCompIhomIso K L').hom.app _ ≫
        (sheafCompose _ (ihom K)).map
          ((sheafCompose _ (ihom L')).map
              ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k) (f := i) (g := j) rfl).hom.app o ≫
                (Sheaf.pullbackCompIsoOfEq _ h₁).inv.app o) ≫
            (Sheaf.pullbackSheafComposeIso (ihom L') r).inv.app _ ≫
            (Sheaf.pullback _ r).map
              ((CategoryTheory.Sheaf.sheafComposeIhomIsoOfIsoUnit e).hom.app _ ≫
                (Sheaf.pullback _ c).map ((Sheaf.pullbackIdIso _ X).inv.app o) ≫
                (Sheaf.pullbackCompIsoOfEq _ efoot).hom.app o) ≫
            (Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k) (f := r) (g := foot) rfl).hom.app o ≫
            (Sheaf.pullbackCompIsoOfEq _ h₂).inv.app o) ≫
        (Sheaf.pullbackSheafComposeIso (ihom K) ψ).inv.app _ ≫ (Sheaf.pullback _ ψ).map φ := by
  have hM :
      (sheafCompose _ (ihom L')).map
          ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k) (f := i) (g := j) rfl).hom.app o ≫
            (Sheaf.pullbackCompIsoOfEq _ h₁).inv.app o) ≫
        (Sheaf.pullbackSheafComposeIso (ihom L') r).inv.app _ ≫
        (Sheaf.pullback _ r).map
          ((CategoryTheory.Sheaf.sheafComposeIhomIsoOfIsoUnit e).hom.app _ ≫
            (Sheaf.pullback _ c).map ((Sheaf.pullbackIdIso _ X).inv.app o) ≫
            (Sheaf.pullbackCompIsoOfEq _ efoot).hom.app o) ≫
        (Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k) (f := r) (g := foot) rfl).hom.app o ≫
        (Sheaf.pullbackCompIsoOfEq _ h₂).inv.app o =
      (CategoryTheory.Sheaf.sheafComposeIhomIsoOfIsoUnit e).hom.app _ ≫
        (Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k) (f := i) (g := j) rfl).hom.app o ≫
        (Sheaf.pullbackCompIsoOfEq _ h₁).inv.app o ≫
        (Sheaf.pullback _ r).map
          ((Sheaf.pullback _ c).map ((Sheaf.pullbackIdIso _ X).inv.app o)) ≫
        (Sheaf.pullback _ r).map ((Sheaf.pullbackCompIsoOfEq _ efoot).hom.app o) ≫
        (Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k) (f := r) (g := foot) rfl).hom.app o ≫
        (Sheaf.pullbackCompIsoOfEq _ h₂).inv.app o := by
    simp only [Functor.map_comp, Category.assoc]
    rw [Sheaf.pullbackSheafComposeIso_inv_app_comp_map_sheafComposeIhomIsoOfIsoUnit_hom_app_assoc]
    rw [← Functor.map_comp_assoc]
    exact ((CategoryTheory.Sheaf.sheafComposeIhomIsoOfIsoUnit e).hom.naturality_assoc _ _).trans
      (by simp only [Functor.id_map, Functor.comp_obj, Category.assoc])
  rw [(CategoryTheory.Sheaf.sheafComposeIhomIsoOfIsoUnit e).hom.naturality_assoc, Functor.id_map,
    hM, Functor.map_comp_assoc]
  conv_rhs => rw [← Category.assoc]
  refine Eq.trans ?_ (congrArg (· ≫ _)
    (CategoryTheory.Sheaf.sheafComposeIhomCompIhomIso_hom_app_comp_sheafComposeIhomIsoOfIsoUnit
      K e _)).symm
  refine congrArg (_ ≫ ·) ?_
  have := regStratumSliceNormalOrientationIso_self_comm_aux_pullback i j r c foot ψ efoot eψ
    h₁ h₂ K o φ
  simp only [Functor.map_comp, Category.assoc] at this ⊢
  exact this

/-- **The footprint compatibility at `I ⊆ I`.** At `subset_refl I`, the compatibility of a
morphism with the footprint maps, the condition `Orientation.normalIso_footprintMap`, holds for
every morphism `φ : Hom(k ⊗ L, j^* o_(X_I^reg)) ⟶ o_(Y_I^s)` of sheaves of `k`-modules on
`Y_I^s`, for any invertible `ℤ`-module `L`, put in place of both `normalIso I s` and
`normalIso J s`: both slice comparisons are then made of canonical identifications
(`regStratumSliceNormalOrientationIso_self` and
`TauCeti.ImplicitAtlasWithBoundary.regLocusSliceNormalOrientationIso_self`), and both sides are
`ψ^* φ`, for the footprint map `ψ`, after the same identification. -/
theorem regStratumSliceNormalOrientationIso_self_comm (I : Finset A) (s : S) (L : ModuleCat.{u} ℤ)
    [Module.Invertible ℤ L]
    (φ : letI := 𝒜.regLocusChartedSpace I
      (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] L)))).obj
        ((Sheaf.pullback (ModuleCat.{u} k)
          (ofHom (ContinuousMap.subtypeVal (σ.regStratumIic I s)))).obj
          (orientationSheaf k (𝒜.regLocus I)
            (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I)))) ⟶
      (σ.isManifoldBoundaryPair_regStratumIic I s).orientationSheaf k) :
    letI := 𝒜.regLocusChartedSpace I
    (sheafCompose _ (ihom (ModuleCat.of k
        (k ⊗[ℤ] orientationModule ((α : (I \ I : Finset A)) → E α))))).map
        ((TopCat.Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k (k ⊗[ℤ] L)))
            (ofHom (ContinuousMap.subtypeVal
              (σ.regStratumIic I s ↓∩ 𝒜.regLocusSlice (subset_refl I))))).inv.app _ ≫
          (Sheaf.pullback (ModuleCat.{u} k)
            (ofHom (ContinuousMap.subtypeVal
              (σ.regStratumIic I s ↓∩ 𝒜.regLocusSlice (subset_refl I))))).map φ) ≫
      (σ.regStratumSliceNormalOrientationIso k (subset_refl I) s).hom =
    (Sheaf.sheafComposeIhomCompIhomIso (ModuleCat.of k (k ⊗[ℤ] L)) (ModuleCat.of k
        (k ⊗[ℤ] orientationModule ((α : (I \ I : Finset A)) → E α)))).hom.app _ ≫
      (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] L)))).map
        ((sheafCompose _ (ihom (ModuleCat.of k
            (k ⊗[ℤ] orientationModule ((α : (I \ I : Finset A)) → E α))))).map
            (((Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k) rfl).app _).hom ≫
              ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k)
                (f := ofHom (σ.regStratumIicSliceInclusion (subset_refl I) s))
                (g := ofHom (ContinuousMap.subtypeVal (𝒜.regLocusSlice (subset_refl I))))
                (σ.ofHom_regStratumIicSliceInclusion_comp_ofHom_subtypeVal (subset_refl I) s)).app
                  _).inv) ≫
          (TopCat.Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k
              (k ⊗[ℤ] orientationModule ((α : (I \ I : Finset A)) → E α))))
              (ofHom (σ.regStratumIicSliceInclusion (subset_refl I) s))).inv.app _ ≫
          (Sheaf.pullback (ModuleCat.{u} k)
              (ofHom (σ.regStratumIicSliceInclusion (subset_refl I) s))).map
            (𝒜.regLocusSliceNormalOrientationIso k (subset_refl I)).hom ≫
          ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k)
              (f := ofHom (σ.regStratumIicSliceInclusion (subset_refl I) s))
              (g := ofHom (𝒜.regLocusSliceFootprint (subset_refl I))) rfl).app _).hom ≫
          ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k)
              (f := ofHom (𝒜.regLocusSliceInterFootprint (subset_refl I)
                  (σ.regLocusSliceFootprint_mem_regStratumIic_iff (subset_refl I) s)))
              (g := ofHom (ContinuousMap.subtypeVal (σ.regStratumIic I s)))
              (by
                ext x
                exact congrArg Subtype.val
                  (𝒜.coe_regLocusSliceInterFootprint_apply (subset_refl I)
                    (σ.regLocusSliceFootprint_mem_regStratumIic_iff (subset_refl I) s) x))).app
                _).inv) ≫
      (TopCat.Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k (k ⊗[ℤ] L)))
          (ofHom (𝒜.regLocusSliceInterFootprint (subset_refl I)
              (σ.regLocusSliceFootprint_mem_regStratumIic_iff (subset_refl I) s)))).inv.app _ ≫
      (Sheaf.pullback (ModuleCat.{u} k) (ofHom (𝒜.regLocusSliceInterFootprint (subset_refl I)
          (σ.regLocusSliceFootprint_mem_regStratumIic_iff (subset_refl I) s)))).map φ := by
  rw [regStratumSliceNormalOrientationIso_self_hom, regLocusSliceNormalOrientationIso_self_hom]
  -- the general step, for the inclusions and footprint maps
  exact regStratumSliceNormalOrientationIso_self_comm_aux _ _ _ _ _ _ _ _ _ _ _ _ _ _ φ
end OrientationIso

end TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

end
