/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Fibration.Associated
public import SymplecticGeometry.Geometry.Symplectic.Fibration.Basic
public import SymplecticGeometry.Geometry.Manifold.Orientation.PositiveForm
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Smooth
import SymplecticGeometry.Geometry.Manifold.FiberBundle.MapFiber
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Atlas
import SymplecticGeometry.Geometry.Symplectic.Manifold.Surface
import SymplecticGeometry.Geometry.Symplectic.Manifold.TwoForm
import SymplecticGeometry.Geometry.Symplectic.Manifold.Volume
import SymplecticGeometry.Geometry.Symplectic.Orientation
import SymplecticGeometry.LinearAlgebra.Symplectic.Prod
import TauCeti.Geometry.Manifold.DifferentialForm.Closed
import TauCeti.Geometry.Symplectic.Manifold.Orientation

/-!
# Weinstein's form on a circle bundle over a surface is compatible with the oriented atlas

Let `P` be a principal `Circle`-bundle over a surface `B` with an orientation `oB`, `α` a circle
connection form on `P` with curvature `F_α` on `B`, and `F` a surface with an orientation `oF`, a
circle action preserving a two-form `σ` positive for `oF`, and an equivariant moment map `μ`. Let
`Θ` be the associated form of `α` on `P ×_{S¹} F` (`SymplecticGeometry.associatedForm`) and
`ξ₀ = SymplecticGeometry.circleLieGenerator`. For `c > 0` and a two-form `β` on `B` such that
every form `β + c μ(v)(ξ₀) F_α`, `v ∈ F`, is positive for `oB`, the form `c Θ + π^* β` is
compatible with the oriented atlas `TauCeti.ManifoldTotalSpace.mapFiberAtlas` of `P ×_{S¹} F`
(`TauCeti.MapFiber.Atlas.IsOrientedCompatible`), for `oB` on the base and `oF` on the fibre
(`SymplecticGeometry.IsCircleConnectionForm.isOrientedCompatible_smul_associatedForm_add`).

Its pull-back to each fibre of the atlas is `c σ`: `Θ` restricts to `σ`
(`SymplecticGeometry.restrictsTo_associatedForm`) and `π^* β` vanishes on fibres. Through the
derivative `D` of a chart at a point `x` over `b'`, with fibre coordinate `u`, the form at `x` on
`D⁻¹ (a₁, w₁)` and `D⁻¹ (a₂, w₂)` is

  `γ(a₁, a₂) + c σ_u (w₁ + N a₁, w₂ + N a₂)`,

where `γ = β + c μ(u)(ξ₀) F_α` at `b'` and `N a = α(ds a) X_{ξ₀}(u)` for the local section `s` of
the chart (`SymplecticGeometry.IsCircleConnectionForm.associatedForm_trivAt_symm_apply`). This is
the pull-back of the product of the area forms `γ` and `c σ_u` along a shear, so it is
nondegenerate (`TauCeti.SymplecticForm.nondegenerate_of_apply_symm_eq_prod_shear`) and `D`
carries its symplectic orientation to the product of those of `γ` and `c σ_u`
(`TauCeti.SymplecticForm.map_orientation_of_apply_symm_eq_prod_shear`). These are `oB` and `oF`,
since the two forms are positive for them
(`TauCeti.SmoothTwoForm.IsNondegenerate.orientation_eq_of_isPositive`). Closedness needs no
hypothesis: two-forms on the surface `B` are closed, and so is `σ`, hence `Θ`.

## Main results

* `SymplecticGeometry.IsCircleConnectionForm.isOrientedCompatible_smul_associatedForm_add`:
  `c Θ + π^* β` is compatible with the oriented atlas of `P ×_{S¹} F`.

## References

* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], §6.2
  (Definition 6.2.1) and §6.3 (Theorem 6.3.3).
* [A. Weinstein, *A universal phase space for particles in Yang–Mills fields*][Weinstein1978].
-/

public section

noncomputable section

open Bundle Manifold TauCeti
open TauCeti.PrincipalBundle (manifoldLocalSection)
open scoped Manifold ContDiff

namespace SymplecticGeometry

variable {EB HB B : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} [IB.Boundaryless] [TopologicalSpace B]
  [ChartedSpace HB B] [IsManifold IB ∞ B]
  {P : B → Type*} [TopologicalSpace (TotalSpace Circle P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle Circle P] [∀ b, MulAction Circleᵐᵒᵖ (P b)] [PrincipalBundle Circle P]
  [ContMDiffFiberBundle ∞ Circle P IB (𝓡 1)] [∀ b, Nonempty (P b)]
  {EF HF F : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF] [FiniteDimensional ℝ EF]
  [TopologicalSpace HF] {IF : ModelWithCorners ℝ EF HF} [IF.Boundaryless] [TopologicalSpace F]
  [ChartedSpace HF F] [IsManifold IF ∞ F] [MulAction Circle F] [ContinuousSMul Circle F]
  [ContMDiffSMul (𝓡 1) IF ∞ Circle F]
  [ContMDiffFiberBundle ∞ F (AssociatedBundle Circle P F) IB IF]
  {σ : SmoothTwoForm IF F} {μ : F → Module.Dual ℝ (GroupLieAlgebra (𝓡 1) Circle)}
  {α : SmoothForm (IB.prod (𝓡 1)) (ManifoldTotalSpace Circle P) ℝ 1}

/-- The atlas of `P ×_{S¹} F` given by the trivializations of the bundle. -/
local notation "𝒜" => ManifoldTotalSpace.mapFiberAtlas F (AssociatedBundle Circle P F)

/-- Let `e` be the chart at `b` of the atlas of `P ×_{S¹} F`, `x` a point of its source with
`e x = (b', u)`, and `D` the derivative of `e` at `x`. The form `c Θ + π^* β` on `D⁻¹ X` and
`D⁻¹ Y` is `γ(X.1, Y.1) + c σ_u (X.2 + N X.1, Y.2 + N Y.1)`, for `γ = β + c μ(u)(ξ₀) F_α` and
`N a = α(ds a) X_{ξ₀}(u)`. -/
private theorem smul_associatedForm_add_apply_mfderiv_symm
    (hμ : σ.IsEquivariantMomentMap fun v ↦ -μ v)
    (hσG : ∀ g : Circle, SmoothForm.mpullback (fun v : F ↦ g • v)
      (ContMDiffSMul.contMDiff_const_smul (I := 𝓡 1) g) σ = σ)
    (hα : IsCircleConnectionForm α) (c : ℝ) (β : SmoothTwoForm IB B) {b : B}
    {x : ManifoldTotalSpace F (AssociatedBundle Circle P F)} (hx : x ∈ ((𝒜).trivAt b).source)
    (X Y : TangentSpace IB (((𝒜).trivAt b) x).1 × TangentSpace IF (((𝒜).trivAt b) x).2) :
    (c • associatedForm σ hμ hσG (isConnectionForm_mapCoeff_iff.2 hα) +
        SmoothForm.mpullback _ (ManifoldTotalSpace.isContMDiff_mapFiberAtlas
          (n := ∞) (IB := IB) (IF := IF)).contMDiff_proj β).bilinFormAt x
        (((ManifoldTotalSpace.mdifferentiable_trivAt_mapFiberAtlas (n := ∞) (by simp) b).mfderiv
          hx).symm X)
        (((ManifoldTotalSpace.mdifferentiable_trivAt_mapFiberAtlas (n := ∞) (by simp) b).mfderiv
          hx).symm Y) =
      (β + (c * μ (((𝒜).trivAt b) x).2 circleLieGenerator) • hα.curvature).bilinFormAt _ X.1 Y.1 +
        (c • σ).bilinFormAt _
          (X.2 + α.val (manifoldLocalSection Circle P b _)
              ![mfderiv IB (IB.prod (𝓡 1)) (manifoldLocalSection Circle P b) _ X.1] •
            fundamentalVectorField (I := 𝓡 1) (G := Circle) IF circleLieGenerator _)
          (Y.2 + α.val (manifoldLocalSection Circle P b _)
              ![mfderiv IB (IB.prod (𝓡 1)) (manifoldLocalSection Circle P b) _ Y.1] •
            fundamentalVectorField (I := 𝓡 1) (G := Circle) IF circleLieGenerator _) := by
  have hd := ManifoldTotalSpace.mdifferentiable_trivAt_mapFiberAtlas (n := ∞) (IB := IB)
    (IF := IF) (F := F) (E := AssociatedBundle Circle P F) (by simp) b
  have hb' : (((𝒜).trivAt b) x).1 ∈ (trivializationAt Circle P b).baseSet :=
    AssociatedBundle.mem_target_trivAt_mapFiberAtlas_iff.1 (((𝒜).trivAt b).map_source hx)
  -- The associated form, through the chart.
  have hΘ := hα.associatedForm_trivAt_symm_apply hμ hσG hb' X Y
  have hxx : ((𝒜).trivAt b).toOpenPartialHomeomorph.symm (((𝒜).trivAt b) x) = x :=
    ((𝒜).trivAt b).left_inv hx
  rw [hxx] at hΘ
  -- The derivative of the projection after `D⁻¹` is the first projection.
  have hπ (Z : TangentSpace IB (((𝒜).trivAt b) x).1 × TangentSpace IF (((𝒜).trivAt b) x).2) :
      mfderiv (IB.prod IF) IB (fun x : ManifoldTotalSpace F (AssociatedBundle Circle P F) ↦
        ((ManifoldTotalSpace.homeomorph F _).symm x).proj) x ((hd.mfderiv hx).symm Z) = Z.1 := by
    rw [((𝒜).trivAt b).mfderiv_proj_apply hx (hd.mdifferentiableAt hx)]
    -- `mfderiv` of the chart is `hd.mfderiv hx` by definition (`coe_mfderiv`), up to the coercion
    -- of the trivialization to a function.
    exact congrArg Prod.fst ((hd.mfderiv hx).apply_symm_apply Z)
  have hpx : ((ManifoldTotalSpace.homeomorph F _).symm x).proj = (((𝒜).trivAt b) x).1 :=
    (((𝒜).trivAt b).coe_fst hx).symm
  rw [SmoothForm.bilinFormAt_add, SmoothForm.bilinFormAt_smul, SmoothForm.bilinFormAt_mpullback,
    LinearMap.add_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
    LinearMap.BilinForm.comp_apply, ContinuousLinearMap.coe_coe, hπ, hπ, hpx]
  simp only [SmoothForm.bilinFormAt_add, SmoothForm.bilinFormAt_smul, LinearMap.add_apply,
    LinearMap.smul_apply, SmoothForm.bilinFormAt_apply, SmoothBundleForm.eval₂_apply, smul_eq_mul]
  -- `hΘ` is stated through the derivative of the inverse chart at `e x` and the identification
  -- `tangentSpaceProdEquiv`, which are `(hd.mfderiv hx).symm` and the identity by definition
  -- (`coe_mfderiv_symm`, `tangentSpaceProdEquiv_symm_apply`).
  erw [Manifold.tangentSpaceProdEquiv_symm_apply, Manifold.tangentSpaceProdEquiv_symm_apply,
    ← hd.coe_mfderiv_symm hx] at hΘ
  rw [hΘ]
  ring

/-- **Weinstein's form on a circle bundle over a surface is compatible with the oriented atlas.**
Let `P` be a principal `Circle`-bundle over a surface `B` oriented by `oB`, `α` a circle
connection form on `P` with curvature `F_α = hα.curvature`, and `F` a surface oriented by `oF`,
with a circle action preserving a two-form `σ` positive for `oF` and an equivariant moment map
`μ` (in the sign convention of `associatedForm`). Let `ξ₀ = circleLieGenerator`, `c > 0`, and
`β` a two-form on `B` such that `β + c μ(v)(ξ₀) F_α` is positive for `oB` for every `v ∈ F`.
Then `c Θ + π^* β`, for the associated form `Θ` of `α` on `P ×_{S¹} F` and its projection `π`,
is compatible with the atlas `TauCeti.ManifoldTotalSpace.mapFiberAtlas` of `P ×_{S¹} F`, for
`oB` on the base and `oF` on the fibre. -/
theorem IsCircleConnectionForm.isOrientedCompatible_smul_associatedForm_add
    (hμ : σ.IsEquivariantMomentMap fun v ↦ -μ v)
    (hσG : ∀ g : Circle, SmoothForm.mpullback (fun v : F ↦ g • v)
      (ContMDiffSMul.contMDiff_const_smul (I := 𝓡 1) g) σ = σ)
    (hα : IsCircleConnectionForm α) {oB : Manifold.Orientation IB B (Fin 2)}
    {oF : Manifold.Orientation IF F (Fin 2)} (hσ : oF.IsPositive σ.val) {c : ℝ} (hc : 0 < c)
    {β : SmoothTwoForm IB B}
    (hβ : ∀ v : F, oB.IsPositive (β + (c * μ v circleLieGenerator) • hα.curvature).val) :
    (𝒜).IsOrientedCompatible
      (ManifoldTotalSpace.isContMDiff_mapFiberAtlas (n := ∞) (IB := IB) (IF := IF)) oB oF
      (c • associatedForm σ hμ hσG (isConnectionForm_mapCoeff_iff.2 hα) +
        SmoothForm.mpullback _ (ManifoldTotalSpace.isContMDiff_mapFiberAtlas
          (n := ∞) (IB := IB) (IF := IF)).contMDiff_proj β) := by
  have hA := ManifoldTotalSpace.isContMDiff_mapFiberAtlas (n := ∞) (IB := IB) (IF := IF) (F := F)
    (E := AssociatedBundle Circle P F)
  have hEB : Module.finrank ℝ EB = 2 := by simpa using oB.card_eq.symm
  have hEF : Module.finrank ℝ EF = 2 := by simpa using oF.card_eq.symm
  have hcσ : oF.IsPositive (c • σ).val := hσ.smul hc
  have hσ' : (c • σ).IsNondegenerate := hcσ.isSymplectic.isNondegenerate
  have hγ (v : F) := (hβ v).isSymplectic.isNondegenerate
  -- The fibre pull-backs are `c • σ`.
  have hfib (b b' : B) (hb' : b' ∈ ((𝒜).trivAt b).baseSet) :
      SmoothForm.mpullback _ (((𝒜).trivAt b).contMDiff_fiberInclusionMap
          (hA.contMDiffOn_trivAt_symm b) hb')
        (c • associatedForm σ hμ hσG (isConnectionForm_mapCoeff_iff.2 hα) +
          SmoothForm.mpullback _ hA.contMDiff_proj β) = c • σ := by
    simp [(restrictsTo_associatedForm hμ hσG
      (isConnectionForm_mapCoeff_iff.2 hα)).mpullback_fiberInclusionMap_eq hA hb']
  have hd (b : B) := ManifoldTotalSpace.mdifferentiable_trivAt_mapFiberAtlas (n := ∞) (IB := IB)
    (IF := IF) (F := F) (E := AssociatedBundle Circle P F) (by simp) b
  -- Through the derivative of a chart, the form is a product of area forms pulled back by a shear.
  -- At a point `x` of a chart with `e x = (b', u)`, the shear is `a ↦ α(ds a) X_{ξ₀}(u)`.
  have key (b : B) {x : ManifoldTotalSpace F (AssociatedBundle Circle P F)}
      (hx : x ∈ ((𝒜).trivAt b).source) :
      ∃ N : TangentSpace IB (((𝒜).trivAt b) x).1 →ₗ[ℝ] TangentSpace IF (((𝒜).trivAt b) x).2,
      ∀ X Y : TangentSpace IB (((𝒜).trivAt b) x).1 × TangentSpace IF (((𝒜).trivAt b) x).2,
        (c • associatedForm σ hμ hσG (isConnectionForm_mapCoeff_iff.2 hα) +
            SmoothForm.mpullback _ hA.contMDiff_proj β).bilinFormAt x
            (((hd b).mfderiv hx).toLinearEquiv.symm X) (((hd b).mfderiv hx).toLinearEquiv.symm Y) =
          (hγ (((𝒜).trivAt b) x).2).symplecticFormAt (((𝒜).trivAt b) x).1 X.1 Y.1 +
            hσ'.symplecticFormAt (((𝒜).trivAt b) x).2 (X.2 + N X.1) (Y.2 + N Y.1) := by
    refine ⟨((ContinuousLinearMap.toSpanSingleton ℝ
        (fundamentalVectorField (I := 𝓡 1) (G := Circle) IF circleLieGenerator
          (((𝒜).trivAt b) x).2)).comp
      (((ContinuousAlternatingMap.ofSubsingleton ℝ _ ℝ (0 : Fin 1)).symm
        (α.val (manifoldLocalSection Circle P b (((𝒜).trivAt b) x).1))).comp
        (mfderiv IB (IB.prod (𝓡 1)) (manifoldLocalSection Circle P b)
          (((𝒜).trivAt b) x).1))).toLinearMap, fun X Y ↦ ?_⟩
    rw [TauCeti.SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply,
      TauCeti.SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply,
      ← SmoothForm.bilinFormAt_apply, ← SmoothForm.bilinFormAt_apply]
    refine (smul_associatedForm_add_apply_mfderiv_symm hμ hσG hα c β hx X Y).trans ?_
    congr 3 <;> simp [Matrix.vec_single_eq_const]
  have hω : SmoothTwoForm.IsNondegenerate (c • associatedForm σ hμ hσG
      (isConnectionForm_mapCoeff_iff.2 hα) + SmoothForm.mpullback _ hA.contMDiff_proj β) := by
    refine SmoothTwoForm.isNondegenerate_def.2 fun x ↦ ?_
    obtain ⟨N, hN⟩ := key _ (((𝒜).trivAt _).mem_source.2 ((𝒜).mem_baseSet_trivAt _))
    exact TauCeti.SymplecticForm.nondegenerate_of_apply_symm_eq_prod_shear _ _ N _ hN
  have hM : Module.finrank ℝ (EB × EF) = 2 + 2 := by rw [Module.finrank_prod, hEB, hEF]
  refine ⟨⟨((isClosed_associatedForm hσ.isSymplectic.isClosed hμ hσG _).smul c).add
      ((SmoothForm.isClosed_of_finrank_le hEB.le β).mpullback _ _), hω⟩,
    fun b b' hb' ↦ hfib b b' hb' ▸ hσ', fun b b' hb' ↦ ?_, fun b x hx ↦ ⟨hM, ?_⟩⟩
  · convert hσ'.orientation_eq_of_isPositive hEF hcσ using 2
    exact hfib b b' hb'
  · obtain ⟨N, hN⟩ := key b hx
    rw [TauCeti.Manifold.Orientation.isOrientationPreservingAt_iff]
    refine ⟨(hd b).mfderiv hx, ContinuousLinearMap.ext fun u ↦ congrFun ((hd b).coe_mfderiv hx) u,
      ?_⟩
    -- The two area forms have the orientations `oB` and `oF`, being positive for them.
    have h₁ : oB.orientationAt (((𝒜).trivAt b) x).1 =
        ((hγ (((𝒜).trivAt b) x).2).symplecticFormAt (((𝒜).trivAt b) x).1).orientation hEB := by
      rw [← (hγ _).orientation_eq_of_isPositive hEB (hβ _),
        TauCeti.SmoothTwoForm.IsNondegenerate.orientationAt_orientation]
    have h₂ : oF.orientationAt (((𝒜).trivAt b) x).2 =
        (hσ'.symplecticFormAt (((𝒜).trivAt b) x).2).orientation hEF := by
      rw [← hσ'.orientation_eq_of_isPositive hEF hcσ,
        TauCeti.SmoothTwoForm.IsNondegenerate.orientationAt_orientation]
    rw [TauCeti.SmoothTwoForm.IsNondegenerate.orientationAt_orientation,
      TauCeti.Manifold.Orientation.orientationAt_prod, h₁, h₂]
    refine TauCeti.SymplecticForm.map_orientation_of_apply_symm_eq_prod_shear
      (V := TangentSpace (IB.prod IF) x) _ _ N _ (hω.symplecticFormAt x) ?_ hEB hEF hM
    intro X Y
    rw [TauCeti.SmoothTwoForm.IsNondegenerate.toBilinForm_symplecticFormAt]
    exact hN X Y

end SymplecticGeometry

end
