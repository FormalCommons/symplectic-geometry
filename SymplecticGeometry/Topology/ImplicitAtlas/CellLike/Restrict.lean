/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.SliceOrientation
public import SymplecticGeometry.Topology.ImplicitAtlas.Boundary.Chart
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Slice.HomeomorphFinrank
import TauCeti.Topology.Algebra.Module.Equiv.Basic

/-!
# The restricted atlas on a closed stratum

Let `σ` be a cell-like stratification of an implicit atlas with boundary `𝒜` by a finite preorder
`S` (`TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification`), and `s` a stratum. Tau Ceti's
`σ.restrictAtlas s` is the implicit atlas on the closed stratum `(X^≤s, X^<s)`, with thickenings
the closed strata `X_I^≤s`, and `σ.restrictCellLikeStratification s` is its cell-like
stratification by `Iic s`. Its regular locus at `I` is the preimage of `𝒜.regLocus I`
(`regLocus_restrictAtlas`). This file identifies its spaces and orientation sheaves with those of
`σ`:

* `restrictRegLocusHomeomorph I s`: the regular locus of `σ.restrictAtlas s` at `I` is
  homeomorphic to the closed stratum `Y_I^s = σ.regStratumIic I s` of the regular locus of `σ`;
  both are the points of `X_I^reg` of stratum at most `s`, seen in two subspaces of `X_I`.
* `restrictRegStratumIicHomeomorph I s t`: for `t ≤ s`, the closed stratum of `t` of the
  restricted stratification is homeomorphic to `Y_I^t`. It is compatible with the first
  homeomorphism (`inclusion_restrictRegStratumIicHomeomorph`) and with the inclusions of closed
  strata (`inclusion_restrictRegStratumIicHomeomorph_inclusion`).
* `restrictRegLocusSliceHomeomorph h s`: for `h : I ⊆ J`, the slice `regLocusSlice h` of the
  restricted atlas is homeomorphic to the part `Y_J^s ↓∩ C_IJ` of the slice `C_IJ` of `𝒜` in
  `Y_J^s`, by the restriction of `restrictRegLocusHomeomorph J s`. It commutes with the inclusions
  of the two slices (`ofHom_subtypeVal_comp_restrictRegLocusHomeomorph`) and with the
  footprint maps to the regular loci at `I`
  (`regLocusSliceInterFootprint_restrictRegLocusSliceHomeomorph`,
  `ofHom_regLocusSliceFootprint_comp_restrictRegLocusHomeomorph`), and the extra obstructions
  `s_(J ∖ I)` of the two atlases agree under `restrictRegLocusHomeomorph J s`
  (`kuranishiSdiff_restrictAtlas`, `kuranishiSdiff_comp_restrictRegLocusHomeomorph`).
* `restrictRegStratumSliceHomeomorph h s t`: for `h : I ⊆ J` and `t ≤ s`, the slice
  `Y ↓∩ C` of the restricted atlas in the closed stratum `Y` of `t` at `J` of the restricted
  stratification is homeomorphic to the slice `Y_J^t ↓∩ C_IJ` of `σ`
  (`CellLike/SliceOrientation.lean`), by the restriction of `restrictRegStratumIicHomeomorph J s t`
  (membership by `mem_regLocusSlice_restrictAtlas_iff`). It is compatible with the inclusions of
  the slices in the closed strata (`subtypeVal_comp_restrictRegStratumSliceHomeomorph`) and with
  the footprint maps `regLocusSliceInterFootprint`
  (`regLocusSliceInterFootprint_comp_restrictRegStratumSliceHomeomorph`), and the normal
  coordinates `s_(J ∖ I)` of the two atlases agree under it
  (`kuranishiSdiff_restrictRegStratumIicHomeomorph`, from `kuranishiSdiff_restrictAtlas`).
* `restrictRegLocusOrientationSheafIso k I s`: the pushforward along `restrictRegLocusHomeomorph`
  of the orientation sheaf of the regular locus of `σ.restrictAtlas s`, for its charts
  `regLocusChartedSpace`, is the orientation sheaf of the manifold with boundary `Y_I^s`
  (`isManifoldBoundaryPair_regStratumIic`).
* `restrictRegStratumIicOrientationSheafIso k I s t`: the pushforward along
  `restrictRegStratumIicHomeomorph` of the orientation sheaf of the closed stratum of `t` of the
  restricted stratification is the orientation sheaf of `Y_I^t`.
* `pushforward_map_regStratumSliceNormalOrientationIso_restrictCellLikeStratification_hom`: for
  `h : I ⊆ J` and `t ≤ s`, the slice comparison `regStratumSliceNormalOrientationIso k h t` of
  the restricted stratification, pushed forward along `restrictRegStratumSliceHomeomorph h s t`,
  is `σ.regStratumSliceNormalOrientationIso k h t` once `restrictRegStratumIicOrientationSheafIso`
  at `J` and at `I` is inserted through the base change isomorphisms
  `TopCat.Sheaf.pullbackPushforwardBaseChangeIsoOfIso` of the square of the inclusions of the
  slices and of the square of their footprint maps. The proof applies the lemma of
  `SymplecticGeometry.IsNormalCoordinate`
pushforward_map_sliceOrientationSheafIso_comp_orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph
  to the normal coordinates `s_(J∖I)` with the identity of `E_(J∖I)`, as the proof of
  `TauCeti.ImplicitAtlasWithBoundary`
  `.pushforward_map_sliceOrientationSheafIso_regLocusSlice_boundary` does for the boundary atlas,
  and `SymplecticGeometry`'s
  `orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph_comm_pullbackIsoOfIsLocalHomeomorph` to
  the square of the footprint maps; the rest moves the readings of the orientation sheaves of
  the closed strata in their charts (`TauCeti.IsManifoldBoundaryPair.orientationSheaf_def`) past
  the base change isomorphisms.

`restrictRegLocusOrientationSheafIso` and `restrictRegStratumIicOrientationSheafIso` are transports
of the orientation sheaf of a manifold with boundary along a homeomorphism.
The regular locus of `σ.restrictAtlas s` is charted on a model of dimension `regLocusDim`, whose
body is not visible here, equal to the dimension `dim s + m_I` of `Y_I^s`, where
`m_I = ∑ α ∈ I, dim E_α`, by `regLocusDim_def`; so the first isomorphism is
`TauCeti.IsManifoldBoundaryPair.orientationSheafPushforwardIsoOfHomeomorph`. The closed strata of
`t` of the two stratifications are manifolds with boundary of the same dimension `dim t + m_I`, so
the second is
`TauCeti.IsManifoldBoundaryPair.orientationSheafPushforwardIsoOfHomeomorphOfIsManifoldBoundaryPair`.
Their stalk isomorphisms and germ lemmas are those of these two transports.

Finally, `pushforward_map_regLocusSliceNormalOrientationIso_restrictAtlas_hom` compares the slice
comparisons of orientation sheaves on the two slices: the one of the restricted atlas,
`regLocusSliceNormalOrientationIso`, pushed forward along `restrictRegLocusSliceHomeomorph h s`,
is `σ.regStratumSliceNormalOrientationIso k h s`, once `restrictRegLocusOrientationSheafIso` at
`J` and at `I` is applied through the base change isomorphisms
`TopCat.Sheaf.pullbackPushforwardBaseChangeIsoOfIso` of the squares of the inclusions and of the
footprint maps. It combines the naturality of the slice isomorphisms, the lemma of
`SymplecticGeometry.IsNormalCoordinate`
pushforward_map_sliceOrientationSheafIso_comp_orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph
with the identity of `E_(J∖I)` and the normal coordinates matched by
`kuranishiSdiff_comp_restrictRegLocusHomeomorph`, and the square of the footprint maps,
`SymplecticGeometry`'s
`orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph_comm_pullbackIsoOfIsLocalHomeomorph`,
as the proof of
`TauCeti.ImplicitAtlasWithBoundary.pushforward_map_sliceOrientationSheafIso_regLocusSlice_boundary`
uses the former for the boundary atlas.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, §6.1
  (Definition 6.1.6).
-/

public section

noncomputable section

open CategoryTheory Module Set Topology SymplecticGeometry

universe u

namespace TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

variable {A : Type*} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type*} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type u} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type*} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d} {S : Type*} [Preorder S] [Finite S]
  {dim : S → ℤ} {bdS : LowerSet S} (σ : 𝒜.CellLikeStratification S dim bdS)

section Homeomorph

variable (I : Finset A) (s : S)

/-- **The regular locus of the restricted atlas.** The regular locus at `I` of the restricted
atlas `σ.restrictAtlas s` on the closed stratum of `s` is homeomorphic to the closed stratum
`Y_I^s` of the regular locus of `σ`: both consist of the points of `𝒜.regLocus I` whose stratum
is at most `s` (`regLocus_restrictAtlas`), and the homeomorphism is the identity on them. -/
def restrictRegLocusHomeomorph : (σ.restrictAtlas s).regLocus I ≃ₜ σ.regStratumIic I s where
  toFun x := ⟨⟨x.val.val, (Set.ext_iff.1 (regLocus_restrictAtlas (σ := σ) (s := s) I) _).1
    x.property⟩, mem_regStratumIic_iff.2 x.val.property⟩
  invFun y := ⟨⟨y.val.val, mem_regStratumIic_iff.1 y.property⟩,
    (Set.ext_iff.1 (regLocus_restrictAtlas (σ := σ) (s := s) I) _).2 y.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    ((continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _).subtype_mk _
  continuous_invFun :=
    ((continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _).subtype_mk _

/-- The homeomorphism `restrictRegLocusHomeomorph` is the identity on the points of `X_I`. -/
@[simp]
theorem coe_coe_restrictRegLocusHomeomorph_apply (x : (σ.restrictAtlas s).regLocus I) :
    ((σ.restrictRegLocusHomeomorph I s x : 𝒜.regLocus I) : T I) = x :=
  (rfl)

/-- The inverse of `restrictRegLocusHomeomorph` is the identity on the points of `X_I`. -/
@[simp]
theorem coe_coe_restrictRegLocusHomeomorph_symm_apply (y : σ.regStratumIic I s) :
    (((σ.restrictRegLocusHomeomorph I s).symm y : σ.stratum I ⁻¹' Iic s) : T I) = y :=
  (rfl)

variable {σ I s} in
/-- A point of the regular locus of the restricted atlas lies in the closed stratum of `t ≤ s`
of the restricted stratification if and only if its image under `restrictRegLocusHomeomorph`
lies in the closed stratum `Y_I^t` of `σ`. -/
theorem mem_regStratumIic_restrictCellLikeStratification_iff {t : Iic s}
    {x : (σ.restrictAtlas s).regLocus I} :
    x ∈ (σ.restrictCellLikeStratification s).regStratumIic I t ↔
      (σ.restrictRegLocusHomeomorph I s x : 𝒜.regLocus I) ∈ σ.regStratumIic I t := by
  simp [← Subtype.coe_le_coe]

/-- **The closed strata of the restricted stratification.** For `t ≤ s`, the closed stratum of
`t` of the regular locus at `I` of the restricted stratification `σ.restrictCellLikeStratification
s` is homeomorphic to the closed stratum `Y_I^t` of the regular locus of `σ`: both consist of the
points of `𝒜.regLocus I` whose stratum is at most `t`, and the homeomorphism is the identity on
them. -/
def restrictRegStratumIicHomeomorph (t : Iic s) :
    (σ.restrictCellLikeStratification s).regStratumIic I t ≃ₜ σ.regStratumIic I t where
  toFun y := ⟨σ.restrictRegLocusHomeomorph I s y.val,
    mem_regStratumIic_restrictCellLikeStratification_iff.1 y.property⟩
  invFun z := ⟨(σ.restrictRegLocusHomeomorph I s).symm
    ⟨z.val, regStratumIic_subset_regStratumIic t.property z.property⟩,
    mem_regStratumIic_restrictCellLikeStratification_iff.2 (by simp)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    ((σ.restrictRegLocusHomeomorph I s).continuous.comp continuous_subtypeVal |>.subtypeVal
      |>.subtype_mk _)
  continuous_invFun :=
    ((σ.restrictRegLocusHomeomorph I s).symm.continuous.comp
      (continuous_inclusion (regStratumIic_subset_regStratumIic t.property))).subtype_mk _

/-- The homeomorphism `restrictRegStratumIicHomeomorph` is the identity on the points of `X_I`. -/
@[simp]
theorem coe_coe_restrictRegStratumIicHomeomorph_apply (t : Iic s)
    (y : (σ.restrictCellLikeStratification s).regStratumIic I t) :
    ((σ.restrictRegStratumIicHomeomorph I s t y : 𝒜.regLocus I) : T I) =
      ((y : (σ.restrictAtlas s).regLocus I) : σ.stratum I ⁻¹' Iic s) :=
  (rfl)

/-- The inverse of `restrictRegStratumIicHomeomorph` is the identity on the points of `X_I`. -/
@[simp]
theorem coe_coe_coe_restrictRegStratumIicHomeomorph_symm_apply (t : Iic s)
    (z : σ.regStratumIic I t) :
    ((((σ.restrictRegStratumIicHomeomorph I s t).symm z : (σ.restrictAtlas s).regLocus I) :
        σ.stratum I ⁻¹' Iic s) : T I) = z :=
  (rfl)

/-- `restrictRegStratumIicHomeomorph` is compatible with `restrictRegLocusHomeomorph`: followed
by the inclusion `Y_I^t ⊆ Y_I^s`, it is the restriction of `restrictRegLocusHomeomorph` to the
closed stratum of `t` of the restricted stratification. -/
theorem inclusion_restrictRegStratumIicHomeomorph (t : Iic s)
    (y : (σ.restrictCellLikeStratification s).regStratumIic I t) :
    inclusion (regStratumIic_subset_regStratumIic t.property)
        (σ.restrictRegStratumIicHomeomorph I s t y) =
      σ.restrictRegLocusHomeomorph I s y :=
  (rfl)

/-- `restrictRegStratumIicHomeomorph` is compatible with the inclusions of closed strata: for
`t ≤ t'` in `Iic s`, it commutes with the inclusions of the closed strata of `t` in those of
`t'`, for the restricted stratification and for `σ`. -/
theorem inclusion_restrictRegStratumIicHomeomorph_inclusion {t t' : Iic s} (htt' : t ≤ t')
    (y : (σ.restrictCellLikeStratification s).regStratumIic I t) :
    inclusion (regStratumIic_subset_regStratumIic (σ := σ) (I := I) (Subtype.coe_le_coe.2 htt'))
        (σ.restrictRegStratumIicHomeomorph I s t y) =
      σ.restrictRegStratumIicHomeomorph I s t'
        (inclusion (regStratumIic_subset_regStratumIic htt') y) :=
  (rfl)

section Slice

open _root_.TopCat Set.Notation

/-- The extra obstruction `s_(J ∖ I)` of the restricted atlas `σ.restrictAtlas s` is the
restriction of that of `𝒜` to the closed stratum `X_J^≤s`. -/
@[simp]
theorem kuranishiSdiff_restrictAtlas (s : S) (I J : Finset A) (x : σ.stratum J ⁻¹' Iic s) :
    kuranishiSdiff (σ.restrictAtlas s).kuranishi I J x = kuranishiSdiff 𝒜.kuranishi I J x := by
  ext α
  simp

/-- The extra obstruction `s_(J ∖ I)` of the restricted atlas on its regular locus at `J` is that
of `𝒜` after `restrictRegLocusHomeomorph J s`. -/
theorem kuranishiSdiff_comp_restrictRegLocusHomeomorph (s : S) (I J : Finset A) :
    (fun y : σ.regStratumIic J s ↦ kuranishiSdiff 𝒜.kuranishi I J ((y : 𝒜.regLocus J) : T J)) ∘
        σ.restrictRegLocusHomeomorph J s =
      fun x : (σ.restrictAtlas s).regLocus J ↦
        kuranishiSdiff (σ.restrictAtlas s).kuranishi I J (x : σ.stratum J ⁻¹' Iic s) := by
  ext x : 1
  simp

variable {I J : Finset A} (h : I ⊆ J) (s : S)

variable {σ h s} in
/-- A point of the regular locus at `J` of the restricted atlas lies in its slice over the regular
locus at `I` if and only if its image under `restrictRegLocusHomeomorph J s` lies in the slice
`C_IJ` of `𝒜`. -/
theorem mem_regLocusSlice_restrictAtlas_iff {x : (σ.restrictAtlas s).regLocus J} :
    x ∈ (σ.restrictAtlas s).regLocusSlice h ↔
      (σ.restrictRegLocusHomeomorph J s x : 𝒜.regLocus J) ∈ 𝒜.regLocusSlice h := by
  simp only [mem_regLocusSlice, coe_coe_restrictRegLocusHomeomorph_apply]
  refine ⟨fun ⟨hx, hreg⟩ ↦ ⟨(σ.mem_kuranishiZeroSet_restrictAtlas s).1 hx, ?_⟩,
    fun ⟨hx, hreg⟩ ↦ ⟨(σ.mem_kuranishiZeroSet_restrictAtlas s).2 hx, ?_⟩⟩
  · simpa using hreg
  · simpa using hreg

/-- **The slice of the restricted atlas.** For `I ⊆ J`, the slice over the regular locus at `I`
of the regular locus at `J` of the restricted atlas `σ.restrictAtlas s` is homeomorphic to the
part `Y_J^s ∩ C_IJ` of the slice `C_IJ` of `𝒜` in the closed stratum `Y_J^s`. It is the
restriction of `restrictRegLocusHomeomorph J s`, so the identity on the points of `X_J`. -/
def restrictRegLocusSliceHomeomorph :
    (σ.restrictAtlas s).regLocusSlice h ≃ₜ σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h :=
  (σ.restrictRegLocusHomeomorph J s).subtype fun _ ↦ mem_regLocusSlice_restrictAtlas_iff

/-- `restrictRegLocusSliceHomeomorph` is compatible with the inclusions: followed by the
inclusion of `Y_J^s ∩ C_IJ` in `Y_J^s`, it is `restrictRegLocusHomeomorph J s` on the slice of
the restricted atlas. -/
@[simp]
theorem coe_restrictRegLocusSliceHomeomorph_apply (x : (σ.restrictAtlas s).regLocusSlice h) :
    (σ.restrictRegLocusSliceHomeomorph h s x : σ.regStratumIic J s) =
      σ.restrictRegLocusHomeomorph J s x :=
  (rfl)

/-- The inverse of `restrictRegLocusSliceHomeomorph`, followed by the inclusion of the slice of
the restricted atlas in its regular locus, is the inverse of `restrictRegLocusHomeomorph J s` on
`Y_J^s ∩ C_IJ`. -/
@[simp]
theorem coe_restrictRegLocusSliceHomeomorph_symm_apply
    (y : σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h) :
    ((σ.restrictRegLocusSliceHomeomorph h s).symm y : (σ.restrictAtlas s).regLocus J) =
      (σ.restrictRegLocusHomeomorph J s).symm y :=
  (rfl)

/-- `restrictRegLocusSliceHomeomorph` is compatible with the inclusions, as a commutative square
in `TopCat`: the inclusion of the slice of the restricted atlas followed by
`restrictRegLocusHomeomorph J s` is `restrictRegLocusSliceHomeomorph` followed by the inclusion
of `Y_J^s ∩ C_IJ` in `Y_J^s`. -/
theorem ofHom_subtypeVal_comp_restrictRegLocusHomeomorph :
    ofHom (ContinuousMap.subtypeVal ((σ.restrictAtlas s).regLocusSlice h)) ≫
        ofHom (σ.restrictRegLocusHomeomorph J s).toContinuousMap =
      ofHom (σ.restrictRegLocusSliceHomeomorph h s).toContinuousMap ≫
        ofHom (ContinuousMap.subtypeVal (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h)) := by
  ext x : 1
  exact (σ.coe_restrictRegLocusSliceHomeomorph_apply h s x).symm

/-- `restrictRegLocusSliceHomeomorph` is compatible with the footprint maps: the footprint map
`Y_J^s ∩ C_IJ → Y_I^s` after it is `restrictRegLocusHomeomorph I s` after the footprint map of
the restricted atlas. -/
theorem regLocusSliceInterFootprint_restrictRegLocusSliceHomeomorph
    (x : (σ.restrictAtlas s).regLocusSlice h) :
    𝒜.regLocusSliceInterFootprint h (σ.regLocusSliceFootprint_mem_regStratumIic_iff h s)
        (σ.restrictRegLocusSliceHomeomorph h s x) =
      σ.restrictRegLocusHomeomorph I s ((σ.restrictAtlas s).regLocusSliceFootprint h x) := by
  ext
  simp only [coe_regLocusSliceInterFootprint_apply, coe_regLocusSliceFootprint_apply,
    coe_coe_restrictRegLocusHomeomorph_apply, coe_footprintMap_restrictAtlas]
  -- both sides apply `ψ_IJ` of `𝒜` to the same point of `X_J`, with different membership proofs
  congr 1

/-- `restrictRegLocusSliceHomeomorph` is compatible with the footprint maps, as a commutative
square in `TopCat`: the footprint map of the restricted atlas followed by
`restrictRegLocusHomeomorph I s` is `restrictRegLocusSliceHomeomorph` followed by the footprint
map `Y_J^s ∩ C_IJ → Y_I^s`. -/
theorem ofHom_regLocusSliceFootprint_comp_restrictRegLocusHomeomorph :
    ofHom ((σ.restrictAtlas s).regLocusSliceFootprint h) ≫
        ofHom (σ.restrictRegLocusHomeomorph I s).toContinuousMap =
      ofHom (σ.restrictRegLocusSliceHomeomorph h s).toContinuousMap ≫
        ofHom (𝒜.regLocusSliceInterFootprint h
          (σ.regLocusSliceFootprint_mem_regStratumIic_iff h s)) := by
  ext x : 1
  exact (σ.regLocusSliceInterFootprint_restrictRegLocusSliceHomeomorph h s x).symm

end Slice

end Homeomorph

section KuranishiSdiff

variable (s : S)

/-- The normal coordinates agree: at a point `y` of the closed stratum of `t ≤ s` of the restricted
stratification, `s_(J ∖ I)` of the restricted atlas is `s_(J ∖ I)` of `𝒜` at the image of `y`
under `restrictRegStratumIicHomeomorph J s t`. -/
theorem kuranishiSdiff_restrictRegStratumIicHomeomorph (I J : Finset A) (t : Iic s)
    (y : (σ.restrictCellLikeStratification s).regStratumIic J t) :
    kuranishiSdiff 𝒜.kuranishi I J
        ((σ.restrictRegStratumIicHomeomorph J s t y : 𝒜.regLocus J) : T J) =
      kuranishiSdiff (σ.restrictAtlas s).kuranishi I J
        ((y : (σ.restrictAtlas s).regLocus J) : σ.stratum J ⁻¹' Iic s) := by
  rw [coe_coe_restrictRegStratumIicHomeomorph_apply, kuranishiSdiff_restrictAtlas]

end KuranishiSdiff

section StratumSlice

open Set.Notation

variable {I J : Finset A} (h : I ⊆ J) (s : S)

/-- **The slices of the closed strata of the restricted stratification.** For `I ⊆ J` and
`t ≤ s`, the part of the slice of the restricted atlas over its regular locus at `I` in the
closed stratum of `t` of the restricted stratification is homeomorphic to the part
`Y_J^t ↓∩ C_IJ` of the slice of `𝒜` in the closed stratum `Y_J^t` of `σ`: it is the restriction
of `restrictRegStratumIicHomeomorph J s t`, and the identity on the points of `X_J`. -/
def restrictRegStratumSliceHomeomorph (t : Iic s) :
    (σ.restrictCellLikeStratification s).regStratumIic J t ↓∩
        (σ.restrictAtlas s).regLocusSlice h ≃ₜ
      σ.regStratumIic J t ↓∩ 𝒜.regLocusSlice h :=
  (σ.restrictRegStratumIicHomeomorph J s t).subtype fun _ ↦ mem_regLocusSlice_restrictAtlas_iff

/-- `restrictRegStratumSliceHomeomorph` is compatible with the inclusions of the slices in the
closed strata: followed by the inclusion of `Y_J^t ↓∩ C_IJ` in `Y_J^t`, it is
`restrictRegStratumIicHomeomorph J s t` after the inclusion of the slice of the restricted
stratification. -/
@[simp]
theorem coe_restrictRegStratumSliceHomeomorph_apply (t : Iic s)
    (y : (σ.restrictCellLikeStratification s).regStratumIic J t ↓∩
      (σ.restrictAtlas s).regLocusSlice h) :
    (σ.restrictRegStratumSliceHomeomorph h s t y : σ.regStratumIic J t) =
      σ.restrictRegStratumIicHomeomorph J s t y :=
  (rfl)

/-- The inverse of `restrictRegStratumSliceHomeomorph`, followed by the inclusion of the slice of
the restricted stratification in its closed stratum, is the inverse of
`restrictRegStratumIicHomeomorph J s t` after the inclusion of `Y_J^t ↓∩ C_IJ` in `Y_J^t`. -/
@[simp]
theorem coe_restrictRegStratumSliceHomeomorph_symm_apply (t : Iic s)
    (z : σ.regStratumIic J t ↓∩ 𝒜.regLocusSlice h) :
    ((σ.restrictRegStratumSliceHomeomorph h s t).symm z :
        (σ.restrictCellLikeStratification s).regStratumIic J t) =
      (σ.restrictRegStratumIicHomeomorph J s t).symm z :=
  (rfl)

/-- `restrictRegStratumSliceHomeomorph` is compatible with the inclusions of the slices in the
closed strata, as an equation of continuous maps. -/
theorem subtypeVal_comp_restrictRegStratumSliceHomeomorph (t : Iic s) :
    (ContinuousMap.subtypeVal (σ.regStratumIic J t ↓∩ 𝒜.regLocusSlice h)).comp
        (σ.restrictRegStratumSliceHomeomorph h s t).toContinuousMap =
      (σ.restrictRegStratumIicHomeomorph J s t).toContinuousMap.comp
        (ContinuousMap.subtypeVal ((σ.restrictCellLikeStratification s).regStratumIic J t ↓∩
          (σ.restrictAtlas s).regLocusSlice h)) :=
  ContinuousMap.ext <| σ.coe_restrictRegStratumSliceHomeomorph_apply h s t

/-- `restrictRegStratumSliceHomeomorph` is compatible with the footprint maps: the footprint map
`Y_J^t ↓∩ C_IJ → Y_I^t` of `σ` after it is `restrictRegStratumIicHomeomorph I s t` after the
footprint map of the slice of the restricted stratification. -/
theorem regLocusSliceInterFootprint_restrictRegStratumSliceHomeomorph (t : Iic s)
    (y : (σ.restrictCellLikeStratification s).regStratumIic J t ↓∩
      (σ.restrictAtlas s).regLocusSlice h) :
    𝒜.regLocusSliceInterFootprint h (σ.regLocusSliceFootprint_mem_regStratumIic_iff h t)
        (σ.restrictRegStratumSliceHomeomorph h s t y) =
      σ.restrictRegStratumIicHomeomorph I s t
        ((σ.restrictAtlas s).regLocusSliceInterFootprint h
          ((σ.restrictCellLikeStratification s).regLocusSliceFootprint_mem_regStratumIic_iff h t)
          y) := by
  refine Subtype.ext <| Subtype.ext ?_
  simp only [coe_coe_regLocusSliceInterFootprint_apply,
    coe_coe_restrictRegStratumIicHomeomorph_apply, coe_footprintMap_restrictAtlas,
    coe_restrictRegStratumSliceHomeomorph_apply]

/-- `restrictRegStratumSliceHomeomorph` is compatible with the footprint maps, as an equation of
continuous maps. -/
theorem regLocusSliceInterFootprint_comp_restrictRegStratumSliceHomeomorph (t : Iic s) :
    (𝒜.regLocusSliceInterFootprint h (σ.regLocusSliceFootprint_mem_regStratumIic_iff h t)).comp
        (σ.restrictRegStratumSliceHomeomorph h s t).toContinuousMap =
      (σ.restrictRegStratumIicHomeomorph I s t).toContinuousMap.comp
        ((σ.restrictAtlas s).regLocusSliceInterFootprint h
          ((σ.restrictCellLikeStratification s).regLocusSliceFootprint_mem_regStratumIic_iff h
            t)) :=
  ContinuousMap.ext <| σ.regLocusSliceInterFootprint_restrictRegStratumSliceHomeomorph h s t

end StratumSlice

section OrientationSheaf

variable (k : Type u) [Ring k] (I : Finset A) (s : S)

/-- **The orientation sheaf of the regular locus of the restricted atlas.** The pushforward along
`restrictRegLocusHomeomorph I s` of the orientation sheaf of the regular locus at `I` of
`σ.restrictAtlas s`, for its charts `regLocusChartedSpace`, is isomorphic to the orientation
sheaf of the manifold with boundary `Y_I^s` (`isManifoldBoundaryPair_regStratumIic`). It is the
transport `TauCeti.IsManifoldBoundaryPair.orientationSheafPushforwardIsoOfHomeomorph` along the
homeomorphism. -/
def restrictRegLocusOrientationSheafIso :
    letI := (σ.restrictAtlas s).regLocusChartedSpace I
    (TopCat.Sheaf.pushforward (ModuleCat.{u} k)
        (TopCat.isoOfHomeo (X := TopCat.of ((σ.restrictAtlas s).regLocus I))
          (Y := TopCat.of (σ.regStratumIic I s)) (σ.restrictRegLocusHomeomorph I s)).hom).obj
        (orientationSheaf k ((σ.restrictAtlas s).regLocus I)
          (modelWithCornersHalfSpaceOrSelf ((σ.restrictAtlas s).regLocusDim I))) ≅
      (σ.isManifoldBoundaryPair_regStratumIic I s).orientationSheaf k :=
  letI := (σ.restrictAtlas s).regLocusChartedSpace I
  (σ.isManifoldBoundaryPair_regStratumIic I s).orientationSheafPushforwardIsoOfHomeomorph k
    (modelWithCornersHalfSpaceOrSelf ((σ.restrictAtlas s).regLocusDim I))
    (by rw [finrank_ulift, finrank_euclideanSpace_fin, regLocusDim_def])
    (σ.restrictRegLocusHomeomorph I s)

theorem restrictRegLocusOrientationSheafIso_def :
    σ.restrictRegLocusOrientationSheafIso k I s =
      letI := (σ.restrictAtlas s).regLocusChartedSpace I
      (σ.isManifoldBoundaryPair_regStratumIic I s).orientationSheafPushforwardIsoOfHomeomorph k
        (modelWithCornersHalfSpaceOrSelf ((σ.restrictAtlas s).regLocusDim I))
        (by rw [finrank_ulift, finrank_euclideanSpace_fin, regLocusDim_def])
        (σ.restrictRegLocusHomeomorph I s) :=
  (rfl)

variable (t : Iic s)

/-- **The orientation sheaves of the closed strata of the restricted stratification.** For
`t ≤ s`, the pushforward along `restrictRegStratumIicHomeomorph I s t` of the orientation sheaf
of the closed stratum of `t` of the restricted stratification is isomorphic to the orientation
sheaf of the closed stratum `Y_I^t` of `σ`. Both are manifolds with boundary of the same
dimension, so it is the transport
`TauCeti.IsManifoldBoundaryPair.orientationSheafPushforwardIsoOfHomeomorphOfIsManifoldBoundaryPair`
along the homeomorphism. -/
def restrictRegStratumIicOrientationSheafIso :
    (TopCat.Sheaf.pushforward (ModuleCat.{u} k)
        (TopCat.isoOfHomeo
          (X := TopCat.of ((σ.restrictCellLikeStratification s).regStratumIic I t))
          (Y := TopCat.of (σ.regStratumIic I t)) (σ.restrictRegStratumIicHomeomorph I s t)).hom).obj
        (((σ.restrictCellLikeStratification s).isManifoldBoundaryPair_regStratumIic I
          t).orientationSheaf k) ≅
      (σ.isManifoldBoundaryPair_regStratumIic I t).orientationSheaf k :=
  (σ.isManifoldBoundaryPair_regStratumIic I
    t).orientationSheafPushforwardIsoOfHomeomorphOfIsManifoldBoundaryPair k
    ((σ.restrictCellLikeStratification s).isManifoldBoundaryPair_regStratumIic I t)
    (σ.restrictRegStratumIicHomeomorph I s t)

theorem restrictRegStratumIicOrientationSheafIso_def :
    σ.restrictRegStratumIicOrientationSheafIso k I s t =
      (σ.isManifoldBoundaryPair_regStratumIic I
        t).orientationSheafPushforwardIsoOfHomeomorphOfIsManifoldBoundaryPair k
        ((σ.restrictCellLikeStratification s).isManifoldBoundaryPair_regStratumIic I t)
        (σ.restrictRegStratumIicHomeomorph I s t) :=
  (rfl)

end OrientationSheaf

section SliceNormalOrientation

variable {A : Type u} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type u} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type u} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type u} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d} {S : Type*} [Preorder S] [Finite S]
  {dim : S → ℤ} {bdS : LowerSet S} (σ : 𝒜.CellLikeStratification S dim bdS)
  (k : Type u) [CommRing k]

open _root_.TopCat Set.Notation TensorProduct

/-- **The slice comparison of the restricted atlas.** For `I ⊆ J`, write `φ_I`, `φ_J` for the
homeomorphisms `restrictRegLocusHomeomorph` of the regular loci of `σ.restrictAtlas s` with the
closed strata `Y_I^s`, `Y_J^s`, and `φ_C = restrictRegLocusSliceHomeomorph h s` for that of its
slice `C'` with `C = Y_J^s ↓∩ C_IJ`; let `i'`, `i` be the inclusions of `C'` and `C`, `ψ'`, `ψ`
their footprint maps, and `Λ = k ⊗ o(E_(J∖I))`.

Then the pushforward along `φ_C` of the slice comparison
`(σ.restrictAtlas s).regLocusSliceNormalOrientationIso k h`, followed by the inverse base change
isomorphism `(φ_C)_* ψ'^* ≅ ψ^* (φ_I)_*` of the square of the footprint maps and by `ψ^*` of
`restrictRegLocusOrientationSheafIso k I s`, is the move of the twist `Hom(Λ, -)` past
`(φ_C)_*`, then the twist of the inverse base change isomorphism `(φ_C)_* i'^* ≅ i^* (φ_J)_*` of
the square of the inclusions followed by `i^*` of `restrictRegLocusOrientationSheafIso k J s`,
then the slice comparison `regStratumSliceNormalOrientationIso k h s` of `σ`. -/
theorem pushforward_map_regLocusSliceNormalOrientationIso_restrictAtlas_hom
    {I J : Finset A} (h : I ⊆ J) (s : S) :
    letI := (σ.restrictAtlas s).regLocusChartedSpace J
    letI := (σ.restrictAtlas s).regLocusChartedSpace I
    (Sheaf.pushforward (ModuleCat.{u} k) (isoOfHomeo (X := of _) (Y := of _)
        (σ.restrictRegLocusSliceHomeomorph h s)).hom).map
        ((σ.restrictAtlas s).regLocusSliceNormalOrientationIso k h).hom ≫
      (Sheaf.pullbackPushforwardBaseChangeIsoOfIso (ModuleCat.{u} k)
        (isoOfHomeo (X := of _) (Y := of _) (σ.restrictRegLocusHomeomorph I s))
        (isoOfHomeo (X := of _) (Y := of _) (σ.restrictRegLocusSliceHomeomorph h s))
        (f' := ofHom ((σ.restrictAtlas s).regLocusSliceFootprint h))
        (f := ofHom (𝒜.regLocusSliceInterFootprint h
          (σ.regLocusSliceFootprint_mem_regStratumIic_iff h s)))
        (σ.ofHom_regLocusSliceFootprint_comp_restrictRegLocusHomeomorph h s)).inv.app
        (orientationSheaf k ((σ.restrictAtlas s).regLocus I)
          (modelWithCornersHalfSpaceOrSelf ((σ.restrictAtlas s).regLocusDim I))) ≫
      (Sheaf.pullback (ModuleCat.{u} k) (ofHom (𝒜.regLocusSliceInterFootprint h
          (σ.regLocusSliceFootprint_mem_regStratumIic_iff h s)))).map
        (σ.restrictRegLocusOrientationSheafIso k I s).hom =
    (Sheaf.pushforwardSheafComposeIso
        (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))
        (isoOfHomeo (X := of _) (Y := of _) (σ.restrictRegLocusSliceHomeomorph h s)).hom
        ((Sheaf.pullback (ModuleCat.{u} k)
          (ofHom (ContinuousMap.subtypeVal ((σ.restrictAtlas s).regLocusSlice h)))).obj
          (orientationSheaf k ((σ.restrictAtlas s).regLocus J)
            (modelWithCornersHalfSpaceOrSelf ((σ.restrictAtlas s).regLocusDim J))))).inv ≫
      (sheafCompose _
          (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))).map
        ((Sheaf.pullbackPushforwardBaseChangeIsoOfIso (ModuleCat.{u} k)
          (isoOfHomeo (X := of _) (Y := of _) (σ.restrictRegLocusHomeomorph J s))
          (isoOfHomeo (X := of _) (Y := of _) (σ.restrictRegLocusSliceHomeomorph h s))
          (f' := ofHom (ContinuousMap.subtypeVal ((σ.restrictAtlas s).regLocusSlice h)))
          (f := ofHom (ContinuousMap.subtypeVal (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h)))
          (σ.ofHom_subtypeVal_comp_restrictRegLocusHomeomorph h s)).inv.app
            (orientationSheaf k ((σ.restrictAtlas s).regLocus J)
              (modelWithCornersHalfSpaceOrSelf ((σ.restrictAtlas s).regLocusDim J))) ≫
          (Sheaf.pullback (ModuleCat.{u} k)
            (ofHom (ContinuousMap.subtypeVal (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h)))).map
            (σ.restrictRegLocusOrientationSheafIso k J s).hom) ≫
      (σ.regStratumSliceNormalOrientationIso k h s).hom := by
  let := (σ.restrictAtlas s).regLocusChartedSpace J
  let := (σ.restrictAtlas s).regLocusChartedSpace I
  let := (σ.isManifoldBoundaryPair_regStratumIic J s).chartedSpace
  let := (σ.isManifoldBoundaryPair_regStratumIic I s).chartedSpace
  let := ((σ.restrictAtlas s).isNormalCoordinate_regLocusSlice h).chartedSpace
  let := (σ.isNormalCoordinate_regStratumSlice h s).chartedSpace
  have hE : ∀ K : Finset A,
      Module.finrank ℝ (ULift.{u} (EuclideanSpace ℝ (Fin ((σ.restrictAtlas s).regLocusDim K)))) =
        Module.finrank ℝ (ULift.{u} (EuclideanSpace ℝ
          (Fin (dim s + ∑ α ∈ K, (Module.finrank ℝ (E α) : ℤ)).toNat))) := fun K ↦ by
    rw [finrank_ulift, finrank_ulift, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin,
      regLocusDim_def]
  -- the naturality of the slice isomorphisms along `φ_J`, with the identity of `E_(J∖I)`
  open IsNormalCoordinate in
  have hslice :=
pushforward_map_sliceOrientationSheafIso_comp_orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph
    k (σ.isNormalCoordinate_regStratumSlice h s)
    ((σ.restrictAtlas s).isNormalCoordinate_regLocusSlice h) (hE J) (hE I)
    (σ.restrictRegLocusHomeomorph J s) (σ.restrictRegLocusSliceHomeomorph h s)
    (σ.coe_restrictRegLocusSliceHomeomorph_apply h s)
    (ContinuousLinearEquiv.refl ℝ _)
    (by rw [ContinuousLinearEquiv.coe_refl', Function.id_comp,
      σ.kuranishiSdiff_comp_restrictRegLocusHomeomorph])
  -- the square of the transports along `φ_C`, `φ_I` and the footprint maps
  have hfoot :=
    orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph_comm_pullbackIsoOfIsLocalHomeomorph
      k (modelWithCornersHalfSpaceOrSelf ((σ.restrictAtlas s).regLocusDim I))
      (modelWithCornersHalfSpaceOrSelf.{u} (dim s + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat)
      (modelWithCornersHalfSpaceOrSelf ((σ.restrictAtlas s).regLocusDim I))
      (modelWithCornersHalfSpaceOrSelf.{u} (dim s + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat)
      (hE I) (σ.restrictRegLocusSliceHomeomorph h s) (σ.restrictRegLocusHomeomorph I s)
      (𝒜.regLocusSliceInterFootprint h (σ.regLocusSliceFootprint_mem_regStratumIic_iff h s))
      ((σ.restrictAtlas s).regLocusSliceFootprint h)
      (𝒜.isLocalHomeomorph_regLocusSliceInterFootprint h
        (σ.regLocusSliceFootprint_mem_regStratumIic_iff h s))
      ((σ.restrictAtlas s).isLocalHomeomorph_regLocusSliceFootprint h)
      (fun x ↦ σ.regLocusSliceInterFootprint_restrictRegLocusSliceHomeomorph h s x)
  -- with `φ_C` an isomorphism, the base change morphism of the footprint square is invertible
  rw [← Sheaf.pullbackPushforwardBaseChangeIsoOfIso_hom (ModuleCat.{u} k)
    (isoOfHomeo (X := of _) (Y := of _) (σ.restrictRegLocusHomeomorph I s))
    (isoOfHomeo (X := of _) (Y := of _) (σ.restrictRegLocusSliceHomeomorph h s)),
    ← Iso.comp_inv_eq] at hfoot
  rw [regLocusSliceNormalOrientationIso_hom, regStratumSliceNormalOrientationIso_hom,
    restrictRegLocusOrientationSheafIso_def, restrictRegLocusOrientationSheafIso_def]
  simp only [IsManifoldBoundaryPair.orientationSheafPushforwardIsoOfHomeomorph_def, Iso.trans_hom,
    Functor.map_comp, Category.assoc, ← hfoot, Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_map_assoc]
  -- the twist by the identity of `E_(J∖I)` is the identity
  rw [ContinuousLinearEquiv.toLinearEquiv_refl] at hslice
  rw [reassoc_of% hslice]
  simp only [LinearEquiv.orientationModuleEquiv_refl, LinearEquiv.coe_baseChange,
    LinearEquiv.refl_toLinearMap, LinearMap.baseChange_id, ModuleCat.ofHom_id,
    MonoidalClosed.pre_id, sheafCompose_id, NatTrans.id_app, Category.id_comp, eqToIso.hom,
    Functor.map_comp, Category.assoc, eqToHom_map, eqToHom_trans_assoc, eqToHom_refl]

/-- **The slice comparison of the closed strata of the restricted stratification.** For
`I ⊆ J` and `t ≤ s`, write `φ_I`, `φ_J` for the homeomorphisms
`restrictRegStratumIicHomeomorph I s t`, `restrictRegStratumIicHomeomorph J s t` of the closed
strata `Y'_I`, `Y'_J` of `t` of the restricted stratification with `Y_I^t`, `Y_J^t`, and
`φ_C = restrictRegStratumSliceHomeomorph h s t` for that of the slice `C' = Y'_J ↓∩ C'_IJ` of the
restricted atlas with `C = Y_J^t ↓∩ C_IJ`; let `i'`, `i` be the inclusions of `C'` and `C` in
`Y'_J` and `Y_J^t`, `ψ'`, `ψ` their footprint maps to `Y'_I` and `Y_I^t`, and
`Λ = k ⊗ o(E_(J∖I))`.

Then the pushforward along `φ_C` of the slice comparison
`(σ.restrictCellLikeStratification s).regStratumSliceNormalOrientationIso k h t`, followed by the
inverse base change isomorphism `(φ_C)_* ψ'^* ≅ ψ^* (φ_I)_*` of the square of the footprint maps
and by `ψ^*` of `restrictRegStratumIicOrientationSheafIso k I s t`, is the move of the twist
`Hom(Λ, -)` past `(φ_C)_*`, then the twist of the inverse base change isomorphism
`(φ_C)_* i'^* ≅ i^* (φ_J)_*` of the square of the inclusions followed by `i^*` of
`restrictRegStratumIicOrientationSheafIso k J s t`, then the slice comparison
`σ.regStratumSliceNormalOrientationIso k h t`. -/
theorem pushforward_map_regStratumSliceNormalOrientationIso_restrictCellLikeStratification_hom
    {I J : Finset A} (h : I ⊆ J) (s : S) (t : Iic s) :
    (Sheaf.pushforward (ModuleCat.{u} k) (isoOfHomeo (X := of _) (Y := of _)
        (σ.restrictRegStratumSliceHomeomorph h s t)).hom).map
        ((σ.restrictCellLikeStratification s).regStratumSliceNormalOrientationIso k h t).hom ≫
      (Sheaf.pullbackPushforwardBaseChangeIsoOfIso (ModuleCat.{u} k)
        (isoOfHomeo (X := of _) (Y := of _) (σ.restrictRegStratumIicHomeomorph I s t))
        (isoOfHomeo (X := of _) (Y := of _) (σ.restrictRegStratumSliceHomeomorph h s t))
        (f' := ofHom ((σ.restrictAtlas s).regLocusSliceInterFootprint h
          ((σ.restrictCellLikeStratification s).regLocusSliceFootprint_mem_regStratumIic_iff h
            t)))
        (f := ofHom (𝒜.regLocusSliceInterFootprint h
          (σ.regLocusSliceFootprint_mem_regStratumIic_iff h t)))
        (congrArg ofHom
          (σ.regLocusSliceInterFootprint_comp_restrictRegStratumSliceHomeomorph h s
            t).symm)).inv.app
        (((σ.restrictCellLikeStratification s).isManifoldBoundaryPair_regStratumIic I
          t).orientationSheaf k) ≫
      (Sheaf.pullback (ModuleCat.{u} k) (ofHom (𝒜.regLocusSliceInterFootprint h
          (σ.regLocusSliceFootprint_mem_regStratumIic_iff h t)))).map
        (σ.restrictRegStratumIicOrientationSheafIso k I s t).hom =
    (Sheaf.pushforwardSheafComposeIso
        (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))
        (isoOfHomeo (X := of _) (Y := of _) (σ.restrictRegStratumSliceHomeomorph h s t)).hom
        ((Sheaf.pullback (ModuleCat.{u} k)
          (ofHom (ContinuousMap.subtypeVal
            ((σ.restrictCellLikeStratification s).regStratumIic J t ↓∩
              (σ.restrictAtlas s).regLocusSlice h)))).obj
          (((σ.restrictCellLikeStratification s).isManifoldBoundaryPair_regStratumIic J
            t).orientationSheaf k))).inv ≫
      (sheafCompose _
          (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))).map
        ((Sheaf.pullbackPushforwardBaseChangeIsoOfIso (ModuleCat.{u} k)
          (isoOfHomeo (X := of _) (Y := of _) (σ.restrictRegStratumIicHomeomorph J s t))
          (isoOfHomeo (X := of _) (Y := of _) (σ.restrictRegStratumSliceHomeomorph h s t))
          (f' := ofHom (ContinuousMap.subtypeVal
            ((σ.restrictCellLikeStratification s).regStratumIic J t ↓∩
              (σ.restrictAtlas s).regLocusSlice h)))
          (f := ofHom (ContinuousMap.subtypeVal (σ.regStratumIic J t ↓∩ 𝒜.regLocusSlice h)))
          (congrArg ofHom
            (σ.subtypeVal_comp_restrictRegStratumSliceHomeomorph h s t).symm)).inv.app
            (((σ.restrictCellLikeStratification s).isManifoldBoundaryPair_regStratumIic J
              t).orientationSheaf k) ≫
          (Sheaf.pullback (ModuleCat.{u} k)
            (ofHom (ContinuousMap.subtypeVal (σ.regStratumIic J t ↓∩ 𝒜.regLocusSlice h)))).map
            (σ.restrictRegStratumIicOrientationSheafIso k J s t).hom) ≫
      (σ.regStratumSliceNormalOrientationIso k h t).hom := by
  let := ((σ.restrictCellLikeStratification s).isManifoldBoundaryPair_regStratumIic J
    t).chartedSpace
  let := ((σ.restrictCellLikeStratification s).isManifoldBoundaryPair_regStratumIic I
    t).chartedSpace
  let := (σ.isManifoldBoundaryPair_regStratumIic J t).chartedSpace
  let := (σ.isManifoldBoundaryPair_regStratumIic I t).chartedSpace
  let := ((σ.restrictCellLikeStratification s).isNormalCoordinate_regStratumSlice h t).chartedSpace
  let := (σ.isNormalCoordinate_regStratumSlice h t).chartedSpace
  -- the naturality of the slice isomorphisms along `φ_J`, with the identity of `E_(J∖I)`
  open IsNormalCoordinate in
  have hslice :=
pushforward_map_sliceOrientationSheafIso_comp_orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph
    k (σ.isNormalCoordinate_regStratumSlice h t)
    ((σ.restrictCellLikeStratification s).isNormalCoordinate_regStratumSlice h t) rfl rfl
    (σ.restrictRegStratumIicHomeomorph J s t) (σ.restrictRegStratumSliceHomeomorph h s t)
    (σ.coe_restrictRegStratumSliceHomeomorph_apply h s t)
    (ContinuousLinearEquiv.refl ℝ _)
    (by ext y : 1; exact (σ.kuranishiSdiff_restrictRegStratumIicHomeomorph s I J t y).symm)
  -- the square of the transports along `φ_C`, `φ_I` and the footprint maps
  have hfoot :=
    orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph_comm_pullbackIsoOfIsLocalHomeomorph
      k (modelWithCornersHalfSpaceOrSelf.{u} (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat)
      (modelWithCornersHalfSpaceOrSelf.{u} (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat)
      (modelWithCornersHalfSpaceOrSelf.{u} (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat)
      (modelWithCornersHalfSpaceOrSelf.{u} (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat)
      rfl (σ.restrictRegStratumSliceHomeomorph h s t) (σ.restrictRegStratumIicHomeomorph I s t)
      (𝒜.regLocusSliceInterFootprint h (σ.regLocusSliceFootprint_mem_regStratumIic_iff h t))
      ((σ.restrictAtlas s).regLocusSliceInterFootprint h
        ((σ.restrictCellLikeStratification s).regLocusSliceFootprint_mem_regStratumIic_iff h t))
      (𝒜.isLocalHomeomorph_regLocusSliceInterFootprint h
        (σ.regLocusSliceFootprint_mem_regStratumIic_iff h t))
      ((σ.restrictAtlas s).isLocalHomeomorph_regLocusSliceInterFootprint h
        ((σ.restrictCellLikeStratification s).regLocusSliceFootprint_mem_regStratumIic_iff h t))
      (fun y ↦ σ.regLocusSliceInterFootprint_restrictRegStratumSliceHomeomorph h s t y)
  rw [← Sheaf.pullbackPushforwardBaseChangeIsoOfIso_hom (ModuleCat.{u} k)
    (isoOfHomeo (X := of _) (Y := of _) (σ.restrictRegStratumIicHomeomorph I s t))
    (isoOfHomeo (X := of _) (Y := of _) (σ.restrictRegStratumSliceHomeomorph h s t)),
    ← Iso.comp_inv_eq] at hfoot
  rw [regStratumSliceNormalOrientationIso_hom, regStratumSliceNormalOrientationIso_hom,
    restrictRegStratumIicOrientationSheafIso_def, restrictRegStratumIicOrientationSheafIso_def]
  -- unfold the transports of the closed strata into transports across models; the lemma's name
  -- is too long to be indented
  simp only [
    IsManifoldBoundaryPair.orientationSheafPushforwardIsoOfHomeomorphOfIsManifoldBoundaryPair_def,
    ←
orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph_eq_orientationSheafPushforwardIsoOfHomeomorph
      _ _ _ rfl,
    Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom, Functor.map_comp, Category.assoc]
  -- move the reading of the orientation sheaf of the restricted `Y_I^t` in its charts past the
  -- base change isomorphism of the footprint square
  have hnat := (Sheaf.pullbackPushforwardBaseChangeIsoOfIso (ModuleCat.{u} k)
    (isoOfHomeo (X := of _) (Y := of _) (σ.restrictRegStratumIicHomeomorph I s t))
    (isoOfHomeo (X := of _) (Y := of _) (σ.restrictRegStratumSliceHomeomorph h s t))
    (f' := ofHom ((σ.restrictAtlas s).regLocusSliceInterFootprint h
      ((σ.restrictCellLikeStratification s).regLocusSliceFootprint_mem_regStratumIic_iff h t)))
    (f := ofHom (𝒜.regLocusSliceInterFootprint h
      (σ.regLocusSliceFootprint_mem_regStratumIic_iff h t)))
    (congrArg ofHom
      (σ.regLocusSliceInterFootprint_comp_restrictRegStratumSliceHomeomorph h s
        t).symm)).inv.naturality
    (eqToHom (((σ.restrictCellLikeStratification s).isManifoldBoundaryPair_regStratumIic I
      t).orientationSheaf_def k))
  simp only [Functor.comp_map] at hnat
  rw [reassoc_of% hnat.symm]
  simp only [← Functor.map_comp_assoc, ← Functor.map_comp, eqToHom_trans, eqToHom_refl,
    CategoryTheory.Functor.map_id, Category.id_comp]
  simp only [Functor.map_comp, Category.assoc, ← hfoot, Iso.inv_hom_id_app_assoc,
    Iso.inv_hom_id_map_assoc]
  rw [ContinuousLinearEquiv.toLinearEquiv_refl] at hslice
  simp only [LinearEquiv.orientationModuleEquiv_refl, LinearEquiv.coe_baseChange,
    LinearEquiv.refl_toLinearMap, LinearMap.baseChange_id, ModuleCat.ofHom_id,
    MonoidalClosed.pre_id, sheafCompose_id, NatTrans.id_app] at hslice
  rw [reassoc_of% hslice]
  -- what is left is the reading of the orientation sheaf of the restricted `Y_J^t` in its charts,
  -- moved past the twist and the base change isomorphism of the square of the inclusions
  have hJ := Sheaf.pushforwardSheafComposeIso_hom_naturality
    (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))
    (isoOfHomeo (X := of _) (Y := of _) (σ.restrictRegStratumSliceHomeomorph h s t)).hom
    ((Sheaf.pullback (ModuleCat.{u} k) (ofHom (ContinuousMap.subtypeVal
      ((σ.restrictCellLikeStratification s).regStratumIic J t ↓∩
        (σ.restrictAtlas s).regLocusSlice h)))).map
      (eqToHom (((σ.restrictCellLikeStratification s).isManifoldBoundaryPair_regStratumIic J
        t).orientationSheaf_def k)))
  rw [← Iso.inv_comp_eq, ← Category.assoc, eq_comm, ← Iso.comp_inv_eq] at hJ
  have hnatJ := (Sheaf.pullbackPushforwardBaseChangeIsoOfIso (ModuleCat.{u} k)
    (isoOfHomeo (X := of _) (Y := of _) (σ.restrictRegStratumIicHomeomorph J s t))
    (isoOfHomeo (X := of _) (Y := of _) (σ.restrictRegStratumSliceHomeomorph h s t))
    (f' := ofHom (ContinuousMap.subtypeVal
      ((σ.restrictCellLikeStratification s).regStratumIic J t ↓∩
        (σ.restrictAtlas s).regLocusSlice h)))
    (f := ofHom (ContinuousMap.subtypeVal (σ.regStratumIic J t ↓∩ 𝒜.regLocusSlice h)))
    (congrArg ofHom
      (σ.subtypeVal_comp_restrictRegStratumSliceHomeomorph h s t).symm)).inv.naturality
    (eqToHom (((σ.restrictCellLikeStratification s).isManifoldBoundaryPair_regStratumIic J
      t).orientationSheaf_def k))
  simp only [Functor.comp_map] at hnatJ
  rw [reassoc_of% hJ]
  simp only [Functor.map_comp, Category.assoc]
  rw [← Functor.map_comp_assoc (sheafCompose _ _), hnatJ]
  simp only [Functor.map_comp, Category.assoc]

end SliceNormalOrientation

end TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

end
