/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Handle.Model
public import SymplecticGeometry.Geometry.Symplectic.Liouville.Filling
public import TauCeti.Geometry.Contact.Isotropic
public import TauCeti.Geometry.Manifold.RegularValue.Scalar.Sublevel.Basic
import SymplecticGeometry.Geometry.Contact.Isotropic
import SymplecticGeometry.Geometry.Manifold.MFDeriv.LinearRange
import SymplecticGeometry.Geometry.Manifold.RegularValue.SublevelBoundary
import SymplecticGeometry.Geometry.Symplectic.Liouville.Sublevel
import SymplecticGeometry.Geometry.Symplectic.Manifold.TwoForm
import SymplecticGeometry.Geometry.Symplectic.Weinstein.Handle.AttachingSphere
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.Instances.Sphere.Basic

/-!
# The attaching sphere of the standard handle in its lower level

On `V = ℂᵏ × ℂᵐ` take the constant form `σ = Im ⟪·, ·⟫_ℂ ⊕ Im ⟪·, ·⟫_ℂ`, the handle field
`X = modelHandleField k m` and the model handle function `f = modelHandle k m a b`, `0 < a`,
`0 < b`, of `Handle/Model.lean`. The function `f` is not bounded below for `k ≥ 1`, so the triple
is not a Weinstein structure, and the results of `Handle/AttachingSphere.lean` on the attaching
spheres of Weinstein cobordisms do not apply to it. This file proves their analogues for the
model directly.

* `SymplecticGeometry.isStrongFilling_modelHandle`: the sublevel `{f ≤ c}`, `c ≠ 0`, with Tau
  Ceti's atlas `TauCeti.scalarRegularSublevelChartedSpace`, is a strong filling for the pull-backs
  of `σ` and `X`. The value `c` is regular (`SymplecticGeometry.isRegularValue_modelHandle`),
  the field is Liouville, and `df(X) > 0` away from `0`
  (`SymplecticGeometry.min_mul_norm_sq_le_fderiv_modelHandle_modelHandleField`), so
  `SymplecticGeometry.isStrongFilling_scalarRegularSublevel` applies. Its boundary is the level
  `{f = c}`, and `IsStrongFilling.isContactForm_fillingContactForm` makes
  `fillingContactForm`, the one-form `-ι^*(ι_X σ)` on it, a contact form.
* `SymplecticGeometry.interior_modelHandleField_apply_mfderiv_eq_zero_of_range_subset`: the
  primitive `ι_X σ` vanishes on the differential of every map into the core
  `ι₀ (ℝᵏ) = range (modelDisc k m)`, since the core is isotropic
  (`SymplecticGeometry.prod_imInnerSymplecticForm_eq_zero_of_mem_range_modelDisc`) and `X` is
  tangent to it (`SymplecticGeometry.modelHandleField_modelDisc`).
* `SymplecticGeometry.isHorizontalMap_kerDistribution_fillingContactForm_modelHandle`: so a map
  into the level whose image lies in the core is horizontal for the kernel of the contact form, by
  `SymplecticGeometry.isHorizontalMap_kerDistribution_fillingContactForm_scalarRegularSublevel`,
  which also gives the analogue for Weinstein structures in `Handle/AttachingSphere.lean`.
* `SymplecticGeometry.exists_isSmoothEmbedding_isHorizontalMap_modelHandle`: for `0 < c`, the
  sphere `u ↦ ι₀ (√(c / a) • u)` of the unit sphere of `ℝᵏ⁺¹`, which is where the core meets the
  level `-c` (`SymplecticGeometry.range_modelDisc_inter_preimage_modelHandle_neg`), lifts to a
  smooth embedding into the boundary of `{f ≤ -c}`, horizontal for that kernel.
* `SymplecticGeometry.exists_isLegendrianEmbedding_modelHandle`: for `m = 0`, that is the standard
  handle of index `k + 1` in `ℂᵏ⁺¹`, the lift is a Legendrian embedding, in the sense of Tau
  Ceti's `TauCeti.IsLegendrianEmbedding`: the level has dimension `2k + 1`
  (`SymplecticGeometry.eq_two_mul_add_one_of_finrank_euclideanSpace_prod_eq`) and the sphere
  dimension `k` (`TauCeti.SmoothForm.IsContactForm.isLegendrianEmbedding_of_isHorizontalMap`).
  For `k = 0` the level is the hyperbola `{b y² - a x² = -c}` in `ℂ` and the sphere is one point
  on each of its two branches.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Lemma 11.13 (a), for the Legendrian property of the attaching sphere of a Weinstein cobordism;
  §12.3 for the standard handle.
-/

public section

open Function Metric Module Set TauCeti
open scoped Manifold ContDiff

namespace SymplecticGeometry

variable {k m : ℕ}

/-- **The regular sublevels of the standard handle are strong fillings.** On `ℂᵏ × ℂᵐ` of
dimension `n + 1`, for `0 < a`, `0 < b` and `c ≠ 0`, the sublevel `{b t - a s ≤ c}`, with its atlas
`TauCeti.scalarRegularSublevelChartedSpace`, the pull-back of the constant form
`Im ⟪·, ·⟫_ℂ ⊕ Im ⟪·, ·⟫_ℂ` and the pull-back of the handle field, is a strong filling, with
the field Liouville on all of the sublevel (`U = univ`). In particular `fillingContactForm` of
it is a contact form on the level `{b t - a s = c}`
(`IsStrongFilling.isContactForm_fillingContactForm`). -/
theorem isStrongFilling_modelHandle {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : c ≠ 0) {n : ℕ}
    (hn : finrank ℝ (EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) = n + 1) :
    letI := scalarRegularSublevelChartedSpace
      ((contDiff_modelHandle (k := k) (m := m) (n := ∞) a b).contMDiff.of_le (by simp))
      (isRegularValue_modelHandle ha hb hc) hn
    haveI := isManifold_scalarRegularSublevel (isRegularValue_modelHandle ha hb hc) hn (by simp)
      (contDiff_modelHandle (k := k) (m := m) (n := ∞) a b).contMDiff
    IsStrongFilling
      (SmoothForm.mpullback Subtype.val (contMDiff_subtypeVal_scalarRegularSublevel
          (isRegularValue_modelHandle ha hb hc) hn (by simp)
          (contDiff_modelHandle (k := k) (m := m) (n := ∞) a b).contMDiff)
        ((imInnerSymplecticForm (EuclideanSpace ℂ (Fin k))).prod
          (imInnerSymplecticForm (EuclideanSpace ℂ (Fin m)))).constSmooth)
      univ (VectorField.mpullback (𝓡∂ (n + 1))
        𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) Subtype.val
        (fun p ↦ modelHandleField k m p :
          (p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) →
            TangentSpace 𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) p)) := by
  refine isStrongFilling_scalarRegularSublevel hn (SymplecticForm.isSymplectic_constSmooth _)
    contMDiff_modelHandleField isLiouvilleVectorField_modelHandleField
    (contDiff_modelHandle a b).contMDiff (isRegularValue_modelHandle ha hb hc) fun p hp ↦ ?_
  have hp0 : p ≠ 0 := by
    rintro rfl
    exact hc (hp ▸ modelHandle_apply_zero a b)
  exact ((mul_pos (lt_min (by positivity) hb) (by positivity)).trans_le
    (min_mul_norm_sq_le_fderiv_modelHandle_modelHandleField hb.le p)).trans_eq
    (mvfderiv_eq_fderiv_apply _ p _).symm

section Core

variable {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] {HN : Type*} [TopologicalSpace HN]
  {IN : ModelWithCorners ℝ EN HN} {N : Type*} [TopologicalSpace N] [ChartedSpace HN N]

/-- **The handle primitive vanishes on the core.** For every map `g` into the core
`ι₀ (ℝᵏ)` of `ℂᵏ × ℂᵐ`, the one-form `ι_X σ`, for the handle field `X` and the constant form
`σ = Im ⟪·, ·⟫_ℂ ⊕ Im ⟪·, ·⟫_ℂ`, vanishes at `g y` on the image of the differential of `g`. -/
theorem interior_modelHandleField_apply_mfderiv_eq_zero_of_range_subset
    {g : N → EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)}
    (hg : range g ⊆ range (modelDisc k m)) (y : N) (v : TangentSpace IN y) :
    RoughForm.interior
      (fun p ↦ modelHandleField k m p :
        (p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) →
          TangentSpace 𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) p)
      ((imInnerSymplecticForm (EuclideanSpace ℂ (Fin k))).prod
        (imInnerSymplecticForm (EuclideanSpace ℂ (Fin m)))).constSmooth.val (g y)
      ![mfderiv IN 𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) g y v] = 0 := by
  obtain ⟨x, hx⟩ := hg ⟨y, rfl⟩
  refine (RoughForm.interior_apply _ _ _ _).trans ?_
  refine (SymplecticForm.constSmooth_val_apply_pair _ _ _ _).trans ?_
  refine prod_imInnerSymplecticForm_eq_zero_of_mem_range_modelDisc ⟨-x, ?_⟩
    ((modelDisc k m).mfderiv_apply_mem_range_of_range_subset _ leftInverse_modelDiscProj hg y v)
  rw [← hx, modelHandleField_modelDisc, map_neg]

/-- **Maps into the core are horizontal in a level of the standard handle.** On `ℂᵏ × ℂᵐ` of
dimension `n + 1`, for `0 < a`, `0 < b` and `c ≠ 0`, give the boundary of the sublevel
`W = {b t - a s ≤ c}`, which is the level `{b t - a s = c}`, the contact form
`α = fillingContactForm σ Y` of the strong filling `isStrongFilling_modelHandle`. Then every map
`γ : N → ∂W` whose composite with the inclusion `∂W → ℂᵏ × ℂᵐ` takes values in the core
`ι₀ (ℝᵏ)` is horizontal for the kernel distribution of `α`. -/
theorem isHorizontalMap_kerDistribution_fillingContactForm_modelHandle {a b c : ℝ} (ha : 0 < a)
    (hb : 0 < b) (hc : c ≠ 0) {n : ℕ}
    (hn : finrank ℝ (EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) = n + 1) :
    letI := scalarRegularSublevelChartedSpace
      ((contDiff_modelHandle (k := k) (m := m) (n := ∞) a b).contMDiff.of_le (by simp))
      (isRegularValue_modelHandle ha hb hc) hn
    haveI := isManifold_scalarRegularSublevel (isRegularValue_modelHandle ha hb hc) hn (by simp)
      (contDiff_modelHandle (k := k) (m := m) (n := ∞) a b).contMDiff
    ∀ {γ : N → (𝓡∂ (n + 1)).boundary {p | modelHandle k m a b p ≤ c}},
      range (fun y ↦ ((γ y : {p | modelHandle k m a b p ≤ c}) :
        EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m))) ⊆ range (modelDisc k m) →
      IsHorizontalMap IN (SmoothForm.kerDistribution (fillingContactForm
        (SmoothForm.mpullback Subtype.val (contMDiff_subtypeVal_scalarRegularSublevel
            (isRegularValue_modelHandle ha hb hc) hn (by simp)
            (contDiff_modelHandle (k := k) (m := m) (n := ∞) a b).contMDiff)
          ((imInnerSymplecticForm (EuclideanSpace ℂ (Fin k))).prod
            (imInnerSymplecticForm (EuclideanSpace ℂ (Fin m)))).constSmooth)
        (isStrongFilling_modelHandle ha hb hc hn).fieldSection)) γ := by
  have hf : ContMDiff 𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) 𝓘(ℝ) ∞
      (modelHandle k m a b) := (contDiff_modelHandle a b).contMDiff
  have hreg := isRegularValue_modelHandle (k := k) (m := m) ha hb hc
  let := scalarRegularSublevelChartedSpace (hf.of_le (by simp)) hreg hn
  have := isManifold_scalarRegularSublevel hreg hn (by simp) hf
  intro γ hs
  exact isHorizontalMap_kerDistribution_fillingContactForm_scalarRegularSublevel hn hf hreg
    (fun hg _ v ↦ interior_modelHandleField_apply_mfderiv_eq_zero_of_range_subset hg _ v)
    (isStrongFilling_modelHandle ha hb hc hn) hs

end Core

/-! ### The attaching sphere -/

attribute [local instance] finrank_euclideanSpace_fin_succ_fact

/-- **The attaching sphere of the standard handle is horizontal in its lower level.** On
`ℂᵏ⁺¹ × ℂᵐ` of dimension `n + 1`, for `0 < a`, `0 < b` and `0 < c`, let `∂W` be the boundary of
the sublevel `W = {b t - a s ≤ -c}`, with the contact form `α = fillingContactForm σ Y` of the
strong filling `isStrongFilling_modelHandle`. The map `u ↦ ι₀ (√(c / a) • u)` of the unit sphere
of `ℝᵏ⁺¹` lifts to a smooth embedding `γ` into `∂W`, horizontal for the kernel distribution of
`α`. Its image in `ℂᵏ⁺¹ × ℂᵐ` is where the core meets the level `-c`
(`range_modelDisc_inter_preimage_modelHandle_neg`). -/
theorem exists_isSmoothEmbedding_isHorizontalMap_modelHandle {a b c : ℝ} (ha : 0 < a)
    (hb : 0 < b) (hc : 0 < c) {n : ℕ}
    (hn : finrank ℝ (EuclideanSpace ℂ (Fin (k + 1)) × EuclideanSpace ℂ (Fin m)) = n + 1) :
    letI := scalarRegularSublevelChartedSpace
      ((contDiff_modelHandle (k := k + 1) (m := m) (n := ∞) a b).contMDiff.of_le (by simp))
      (isRegularValue_modelHandle ha hb (neg_ne_zero.2 hc.ne')) hn
    haveI := isManifold_scalarRegularSublevel (isRegularValue_modelHandle ha hb
      (neg_ne_zero.2 hc.ne')) hn (by simp)
      (contDiff_modelHandle (k := k + 1) (m := m) (n := ∞) a b).contMDiff
    ∃ γ : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 →
        (𝓡∂ (n + 1)).boundary {p | modelHandle (k + 1) m a b p ≤ -c},
      (∀ u, ((γ u : {p | modelHandle (k + 1) m a b p ≤ -c}) :
          EuclideanSpace ℂ (Fin (k + 1)) × EuclideanSpace ℂ (Fin m)) =
        modelDisc (k + 1) m (√(c / a) • (u : EuclideanSpace ℝ (Fin (k + 1))))) ∧
      Manifold.IsSmoothEmbedding (𝓡 k) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (⊤ : ℕ∞) γ ∧
      IsHorizontalMap (𝓡 k) (SmoothForm.kerDistribution (fillingContactForm
        (SmoothForm.mpullback Subtype.val (contMDiff_subtypeVal_scalarRegularSublevel
            (isRegularValue_modelHandle ha hb (neg_ne_zero.2 hc.ne')) hn (by simp)
            (contDiff_modelHandle (k := k + 1) (m := m) (n := ∞) a b).contMDiff)
          ((imInnerSymplecticForm (EuclideanSpace ℂ (Fin (k + 1)))).prod
            (imInnerSymplecticForm (EuclideanSpace ℂ (Fin m)))).constSmooth)
        (isStrongFilling_modelHandle ha hb (neg_ne_zero.2 hc.ne') hn).fieldSection)) γ := by
  have hf : ContMDiff 𝓘(ℝ, EuclideanSpace ℂ (Fin (k + 1)) × EuclideanSpace ℂ (Fin m)) 𝓘(ℝ) ∞
      (modelHandle (k + 1) m a b) := (contDiff_modelHandle a b).contMDiff
  have hc' : -c ≠ 0 := neg_ne_zero.2 hc.ne'
  have hreg := isRegularValue_modelHandle (k := k + 1) (m := m) ha hb hc'
  let := scalarRegularSublevelChartedSpace (hf.of_le (by simp)) hreg hn
  have := isManifold_scalarRegularSublevel hreg hn (by simp) hf
  have hr : 0 < √(c / a) := Real.sqrt_pos.2 (div_pos hc ha)
  -- The sphere in `ℂᵏ⁺¹ × ℂᵐ`, as the map `u ↦ ι (s • L u)` of `Handle/AttachingSphere.lean`
  -- for `ι = ι₀`, `L = id`, `s = √(c / a)` and `ρ = s + 1`.
  set τ : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 →
      EuclideanSpace ℂ (Fin (k + 1)) × EuclideanSpace ℂ (Fin m) :=
    fun u ↦ modelDisc (k + 1) m (√(c / a) • (u : EuclideanSpace ℝ (Fin (k + 1)))) with hτdef
  have hsL : √(c / a) * ‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (k + 1)))‖ <
      √(c / a) + 1 := by
    nlinarith [ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin (k + 1)))]
  have hτ : ContMDiff (𝓡 k) 𝓘(ℝ, EuclideanSpace ℂ (Fin (k + 1)) × EuclideanSpace ℂ (Fin m))
      (⊤ : ℕ∞) τ :=
    contMDiff_comp_smul_coe_sphere (fun _ _ ↦ (modelDisc (k + 1) m).contMDiff.contMDiffAt)
      hr.le hsL
  have hτi : Injective τ := injective_comp_smul_coe_sphere
    (fun z _ ↦ leftInverse_modelDiscProj z) hr hsL injective_id
  have hτd (u) : Injective (mfderiv (𝓡 k)
      𝓘(ℝ, EuclideanSpace ℂ (Fin (k + 1)) × EuclideanSpace ℂ (Fin m)) τ u) :=
    injective_mfderiv_comp_smul_coe_sphere
      (fun z _ ↦ by rw [mfderiv_modelDisc]; exact modelDisc_injective) hr hsL injective_id u
  have hτa (u) : modelHandle (k + 1) m a b (τ u) = -c := by
    rw [hτdef, modelHandle_modelDisc, norm_smul, Real.norm_of_nonneg hr.le,
      norm_eq_of_mem_sphere u, mul_one, Real.sq_sqrt (div_nonneg hc.le ha.le),
      mul_div_cancel₀ _ ha.ne']
  -- The lift of `τ` to the boundary of the sublevel, which is the level `-c`.
  have hbd := boundary_scalarRegularSublevel hreg hn (by simp) hf
  let γ : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 →
      (𝓡∂ (n + 1)).boundary {p | modelHandle (k + 1) m a b p ≤ -c} :=
    fun u ↦ ⟨⟨τ u, (hτa u).le⟩, hbd ▸ hτa u⟩
  have hγ : (fun u ↦ ((γ u : {p | modelHandle (k + 1) m a b p ≤ -c}) :
      EuclideanSpace ℂ (Fin (k + 1)) × EuclideanSpace ℂ (Fin m))) = τ := rfl
  refine ⟨γ, fun u ↦ rfl, ?_, ?_⟩
  · refine isSmoothEmbedding_of_isImmersion_comp_coe_boundary_scalarRegularSublevel hreg hn
      (by simp) hf (by simp) le_rfl ?_ (hγ ▸ hτi)
    exact hγ ▸ ContMDiff.isImmersion_of_injective_mfderiv hτ (by simp) hτd
  · exact isHorizontalMap_kerDistribution_fillingContactForm_modelHandle ha hb hc' hn
      (hγ ▸ range_subset_iff.2 fun u ↦ mem_range_self _)

/-- The sublevels of the standard handle of index `k + 1` in `ℂᵏ⁺¹` have dimension `2 (k + 1)`,
so a dimension `n + 1` for them, as in the hypothesis `hn` of the results of this file, means
`n = 2 k + 1`. -/
theorem eq_two_mul_add_one_of_finrank_euclideanSpace_prod_eq {n : ℕ}
    (hn : finrank ℝ (EuclideanSpace ℂ (Fin (k + 1)) × EuclideanSpace ℂ (Fin 0)) = n + 1) :
    n = 2 * k + 1 := by
  simp [Module.finrank_prod, finrank_real_of_complex] at hn
  omega

/-- **The attaching sphere of the standard handle is Legendrian in its lower level.** On `ℂᵏ⁺¹`,
for `0 < a`, `0 < b` and `0 < c`, let `∂W` be the boundary of the sublevel
`W = {b t - a s ≤ -c}` of the model handle function of index `k + 1`, a manifold of dimension
`2k + 1`, with the contact form `α = fillingContactForm σ Y` of the strong filling
`isStrongFilling_modelHandle`. The map `u ↦ ι₀ (√(c / a) • u)` of the unit sphere of `ℝᵏ⁺¹`
lifts to a Legendrian embedding into `∂W` for the kernel distribution of `α`. For `k = 0` the
level is a hyperbola in `ℂ` and the sphere is one point on each of its two branches.

See [CieliebakEliashberg2012], Lemma 11.13 (a), for the attaching spheres of Weinstein
cobordisms, of which this is the local model. -/
theorem exists_isLegendrianEmbedding_modelHandle {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) {n : ℕ}
    (hn : finrank ℝ (EuclideanSpace ℂ (Fin (k + 1)) × EuclideanSpace ℂ (Fin 0)) = n + 1) :
    letI := scalarRegularSublevelChartedSpace
      ((contDiff_modelHandle (k := k + 1) (m := 0) (n := ∞) a b).contMDiff.of_le (by simp))
      (isRegularValue_modelHandle ha hb (neg_ne_zero.2 hc.ne')) hn
    haveI := isManifold_scalarRegularSublevel (isRegularValue_modelHandle ha hb
      (neg_ne_zero.2 hc.ne')) hn (by simp)
      (contDiff_modelHandle (k := k + 1) (m := 0) (n := ∞) a b).contMDiff
    ∃ γ : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 →
        (𝓡∂ (n + 1)).boundary {p | modelHandle (k + 1) 0 a b p ≤ -c},
      (∀ u, ((γ u : {p | modelHandle (k + 1) 0 a b p ≤ -c}) :
          EuclideanSpace ℂ (Fin (k + 1)) × EuclideanSpace ℂ (Fin 0)) =
        modelDisc (k + 1) 0 (√(c / a) • (u : EuclideanSpace ℝ (Fin (k + 1))))) ∧
      IsLegendrianEmbedding (𝓡 k) (SmoothForm.kerDistribution (fillingContactForm
        (SmoothForm.mpullback Subtype.val (contMDiff_subtypeVal_scalarRegularSublevel
            (isRegularValue_modelHandle ha hb (neg_ne_zero.2 hc.ne')) hn (by simp)
            (contDiff_modelHandle (k := k + 1) (m := 0) (n := ∞) a b).contMDiff)
          ((imInnerSymplecticForm (EuclideanSpace ℂ (Fin (k + 1)))).prod
            (imInnerSymplecticForm (EuclideanSpace ℂ (Fin 0)))).constSmooth)
        (isStrongFilling_modelHandle ha hb (neg_ne_zero.2 hc.ne') hn).fieldSection)) γ := by
  have hf : ContMDiff 𝓘(ℝ, EuclideanSpace ℂ (Fin (k + 1)) × EuclideanSpace ℂ (Fin 0)) 𝓘(ℝ) ∞
      (modelHandle (k + 1) 0 a b) := (contDiff_modelHandle a b).contMDiff
  have hreg := isRegularValue_modelHandle (k := k + 1) (m := 0) ha hb (neg_ne_zero.2 hc.ne')
  let := scalarRegularSublevelChartedSpace (hf.of_le (by simp)) hreg hn
  have := isManifold_scalarRegularSublevel hreg hn (by simp) hf
  have := isManifold_boundary (n := n) (k := 2) {p | modelHandle (k + 1) 0 a b p ≤ -c}
  obtain ⟨γ, hγ, hemb, hhor⟩ := exists_isSmoothEmbedding_isHorizontalMap_modelHandle ha hb hc hn
  obtain rfl := eq_two_mul_add_one_of_finrank_euclideanSpace_prod_eq hn
  have := NormedSpace.sphere_nonempty_rclike ℝ (E := EuclideanSpace ℝ (Fin (k + 1))) zero_le_one
  exact ⟨γ, hγ, (isStrongFilling_modelHandle ha hb (neg_ne_zero.2 hc.ne')
    hn).isContactForm_fillingContactForm.isLegendrianEmbedding_of_isHorizontalMap hemb hhor⟩

end SymplecticGeometry

end
