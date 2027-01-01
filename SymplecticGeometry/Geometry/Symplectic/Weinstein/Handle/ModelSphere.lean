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
import SymplecticGeometry.Geometry.Manifold.RegularValue.SublevelBoundary
import SymplecticGeometry.Geometry.Manifold.VectorField.Pullback
import SymplecticGeometry.Geometry.Symplectic.Liouville.Sublevel
import SymplecticGeometry.Geometry.Symplectic.Manifold.TwoForm
import SymplecticGeometry.Geometry.Symplectic.Weinstein.Handle.AttachingSphere
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.Instances.Sphere.Basic
import TauCeti.Geometry.Manifold.Morse.CriticalPoints

/-!
# The attaching sphere of the standard handle in its lower level

On `V = ℂᵏ × ℂᵐ` take the constant form `σ = Im ⟪·, ·⟫_ℂ ⊕ Im ⟪·, ·⟫_ℂ`, the handle field
`X = modelHandleField k m` and the model handle function `f = modelHandle k m a b`, `0 < a`,
`0 < b`, of `Handle/Model.lean`. The function `f` is not bounded below for `k ≥ 1`, so the triple
is not a Weinstein structure, and the results of `Handle/AttachingSphere.lean` on the attaching
spheres of Weinstein cobordisms do not apply to it. This file proves their analogues for the
model directly.

* `SymplecticGeometry.isRegularValue_modelHandle`: every `c ≠ 0` is a regular value of `f`, since
  `0` is its only critical point (`SymplecticGeometry.criticalPoints_modelHandle`).
* `SymplecticGeometry.isStrongFilling_modelHandle`: the sublevel `{f ≤ c}`, `c ≠ 0`, with Tau
  Ceti's atlas `TauCeti.scalarRegularSublevelChartedSpace`, is a strong filling for the pull-backs
  of `σ` and `X`. The field is Liouville, and `df(X) > 0` away from `0`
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
  into the level whose image lies in the core is horizontal for the kernel of the contact form.
* `SymplecticGeometry.exists_isSmoothEmbedding_isHorizontalMap_modelHandle`: for `0 < c`, the
  sphere `u ↦ ι₀ (√(c / a) • u)` of the unit sphere of `ℝᵏ⁺¹`, which is where the core meets the
  level `-c` (`SymplecticGeometry.range_modelDisc_inter_preimage_modelHandle_neg`), lifts to a
  smooth embedding into the boundary of `{f ≤ -c}`, horizontal for that kernel.
* `SymplecticGeometry.exists_isLegendrianEmbedding_modelHandle`: for `m = 0`, that is the standard
  handle of index `k + 1` in `ℂᵏ⁺¹`, the lift is a Legendrian embedding, in the sense of Tau
  Ceti's `TauCeti.IsLegendrianEmbedding`: the level has dimension `2k + 1` and the sphere
  dimension `k`. For `k = 0` the level is the hyperbola `{b y² - a x² = -c}` in `ℂ` and the sphere
  is one point on each of its two branches.

The horizontality proof follows the library's
`IsWeinsteinStructure.isHorizontalMap_kerDistribution_fillingContactForm_of_range_subset_stableSet`
(`Handle/AttachingSphere.lean`), with the isotropy of the core of the model in place of that of
stable sets.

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

/-- For `0 < a` and `0 < b`, every nonzero `c` is a regular value of the model handle function
`b t - a s` on `ℂᵏ × ℂᵐ`. -/
theorem isRegularValue_modelHandle {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : c ≠ 0) :
    IsRegularValue 𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) 𝓘(ℝ)
      (modelHandle k m a b) c := by
  rw [isRegularValue_iff_notMem_image_criticalPoints, criticalPoints_modelHandle ha hb,
    image_singleton, modelHandle_apply_zero, mem_singleton_iff]
  exact hc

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

/-- The differential of a map into the core `ι₀ (ℝᵏ)` of `ℂᵏ × ℂᵐ` takes values in the core. -/
theorem mfderiv_apply_mem_range_modelDisc
    {g : N → EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)}
    (hg : range g ⊆ range (modelDisc k m)) (y : N) (v : TangentSpace IN y) :
    mfderiv IN 𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) g y v ∈
      range (modelDisc k m) := by
  by_cases hd : MDifferentiableAt IN 𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) g y
  swap
  · rw [mfderiv_zero_of_not_mdifferentiableAt hd]
    exact ⟨0, map_zero _⟩
  have heq : g = modelDisc k m ∘ (modelDiscProj k m ∘ g) := funext fun z ↦ by
    obtain ⟨x, hx⟩ := hg ⟨z, rfl⟩
    rw [comp_apply, comp_apply, ← hx, leftInverse_modelDiscProj x]
  have hd' : MDifferentiableAt IN 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) (modelDiscProj k m ∘ g) y :=
    (modelDiscProj k m).mdifferentiableAt.comp y hd
  rw [heq, mfderiv_comp_apply y (modelDisc k m).mdifferentiableAt hd', mfderiv_modelDisc]
  exact mem_range_self _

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
    (mfderiv_apply_mem_range_modelDisc hg y v)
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
  have hι := contMDiff_subtypeVal_scalarRegularSublevel hreg hn (by simp) hf
  have hinv := isInvertible_mfderiv_subtypeVal_scalarRegularSublevel (hf.of_le (by simp)) hreg hn
  have hbd := (isSmoothEmbedding_subtypeVal_boundary (n := n) (k := (⊤ : ℕ∞))
    {p | modelHandle k m a b p ≤ c}).contMDiff
  intro γ hs
  rw [isHorizontalMap_iff_range_mfderiv_le]
  intro y
  by_cases hγ : MDifferentiableAt IN (𝓡 n) γ y
  swap
  · simp [mfderiv_zero_of_not_mdifferentiableAt hγ]
  rintro _ ⟨v, rfl⟩
  let w : {p | modelHandle k m a b p ≤ c} := (γ y).val
  have hιw : MDifferentiableAt (𝓡∂ (n + 1))
      𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) Subtype.val w :=
    (hι w).mdifferentiableAt (by simp)
  have hbw := (hbd (γ y)).mdifferentiableAt (by simp)
  have hbγ := hbw.comp y hγ
  have h0 := interior_modelHandleField_apply_mfderiv_eq_zero_of_range_subset
    (g := Subtype.val ∘ Subtype.val ∘ γ) hs y v
  rw [mfderiv_comp_apply y hιw hbγ, mfderiv_comp_apply y hbw hγ, Function.comp_apply,
    Function.comp_apply, ← mpullback_apply_one] at h0
  -- `erw`: the handle field enters the statement as a function typed in `ℂᵏ × ℂᵐ` rather than
  -- in its tangent spaces, so `rw` cannot match the pattern of `mpullback_interior_at`.
  erw [mpullback_interior_at _ _ _ _
    (VectorField.mfderiv_apply_mpullback (hinv w) _)] at h0
  rw [SmoothForm.mem_kerDistribution, coe_fillingContactForm, Pi.neg_apply,
    neg_apply, mpullback_apply_one, IsStrongFilling.coe_fieldSection,
    SmoothForm.coe_mpullback]
  exact neg_eq_zero.2 h0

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
  refine ⟨γ, hγ, (isLegendrianEmbedding_iff_of_isSmoothEmbedding hemb).2 ?_⟩
  have hfin : n = 2 * k + 1 := by
    have : finrank ℝ (EuclideanSpace ℂ (Fin (k + 1)) × EuclideanSpace ℂ (Fin 0)) =
        2 * (k + 1) := by
      rw [Module.finrank_prod, finrank_real_of_complex, finrank_real_of_complex,
        finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]
      ring
    omega
  have : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :=
    ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  have hD := SmoothForm.isContactForm_iff_isContactDistribution_kerDistribution (n := 1) |>.1
    (isStrongFilling_modelHandle ha hb (neg_ne_zero.2 hc.ne') hn).isContactForm_fillingContactForm
  refine (isLegendrianImmersion_iff_finrank_le hD le_rfl hemb.isImmersion hhor).2 ?_
  simp [hfin]

end SymplecticGeometry

end
