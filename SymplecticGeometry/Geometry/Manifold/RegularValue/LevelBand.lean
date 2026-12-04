/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.CriticalPoints
import Mathlib.Analysis.Calculus.ContDiff.Comp
import SymplecticGeometry.Analysis.Calculus.TangentCone.Sublevel
import SymplecticGeometry.Analysis.Normed.Module.NegSMul
import SymplecticGeometry.Geometry.Manifold.MFDeriv.UniqueDifferential
import SymplecticGeometry.Topology.Order.Sublevel
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic

/-!
# Differentials that are not opposite near a regular level

Let `φ : M → ℝ` be a `C¹` function on a manifold modelled on a real normed space `E`, and let
`φ̂` be `C¹` on an open set `D ⊇ {φ ≤ 0}` and equal to `φ` on `{φ ≤ 0}`. When `0` is a regular
value of `φ` and `{φ ≤ δ₀}` is compact for some `δ₀ > 0`, the differential of `φ` is not a
nonpositive multiple of that of `φ̂` on a band `{-δ₁ ≤ φ ≤ δ₁}` inside `D`
(`SymplecticGeometry.exists_pos_mfderiv_ne_neg_smul_of_eqOn`). Taking the multiple `0`, the
differential of `φ` does not vanish there either.

The argument has three steps.

* At a point `x` where `φ` is regular, the sublevel set `{φ ≤ φ x}` is a set of unique
  differentiability (`HasFDerivAt.uniqueDiffWithinAt_setOf_le`, in a chart), so a function that
  agrees with `φ` on it has the same differential at `x`
  (`SymplecticGeometry.mfderiv_eq_of_eqOn_setOf_le`).
* Near a point where the two differentials agree and do not vanish, `dφ` is not a nonpositive
  multiple of `dφ̂` (`SymplecticGeometry.eventually_mfderiv_ne_neg_smul`). In the chart at the
  point the two differentials, composed with the same change of tangent coordinates, are
  continuous, and the condition `‖dφ - dφ̂‖ < ‖dφ̂‖` that excludes these multiples
  (`SymplecticGeometry.ne_neg_smul_of_norm_sub_lt`) is open.
* The level `{φ = 0}` is compact, so the open set where the conclusion holds contains a band
  around it (`exists_pos_sublevel_subset_of_isCompact_preimage_Icc`, applied to `|φ|`).

Together with `exists_mem_Ioo_preimage_Iic_subset`, this gives the choices that open the
construction of a function equal to a Stein germ near a sublevel set, by a smoothed maximum.

## References

* [K. Cieliebak, Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  proof of Theorem 8.5.
-/

public section

open Filter Set Topology TauCeti
open scoped Manifold

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*} [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M] {φ φ' : M → ℝ} {x : M}

/-- In the chart at `x`, the differential of `f : M → ℝ` at `y` is that of the coordinate
expression of `f`, composed with a change of tangent coordinates that does not depend on `f`. -/
private theorem fderiv_comp_extChartAt_symm {f : M → ℝ} {y : M}
    (hy : y ∈ (extChartAt 𝓘(ℝ, E) x).source) :
    fderiv ℝ (f ∘ (extChartAt 𝓘(ℝ, E) x).symm) (extChartAt 𝓘(ℝ, E) x y) =
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f y ∘L tangentCoordChange 𝓘(ℝ, E) x y y : E →L[ℝ] ℝ) := by
  rw [← fderivWithin_univ, ← TauCeti.fderivWithin_comp_extChartAt_symm x hy,
    modelWithCornersSelf_coe, range_id]

private theorem fderiv_comp_extChartAt_symm_self {f : M → ℝ} :
    fderiv ℝ (f ∘ (extChartAt 𝓘(ℝ, E) x).symm) (extChartAt 𝓘(ℝ, E) x x) =
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x : E →L[ℝ] ℝ) := by
  ext v
  rw [fderiv_comp_extChartAt_symm (mem_extChartAt_source x)]
  -- `ContinuousLinearMap.comp_apply` does not fire, as the tangent spaces only unfold to `E`.
  change mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x (tangentCoordChange 𝓘(ℝ, E) x x x v) = _
  rw [tangentCoordChange_self (mem_extChartAt_source x)]
  rfl

/-- At a point `x` that is not critical for `φ`, a function `φ'` that is differentiable at `x`
and agrees with `φ` on the sublevel set `{y | φ y ≤ φ x}` has the same differential at `x`. -/
theorem mfderiv_eq_of_eqOn_setOf_le (hφ : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) φ x)
    (hφ' : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) φ' x) (hx : x ∉ criticalPoints 𝓘(ℝ, E) φ)
    (h : EqOn φ' φ {y | φ y ≤ φ x}) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ) φ' x = mfderiv 𝓘(ℝ, E) 𝓘(ℝ) φ x := by
  have hd := hφ.differentiableWithinAt_writtenInExtChartAt
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
    Function.id_comp, modelWithCornersSelf_coe, range_id, differentiableWithinAt_univ] at hd
  rw [mem_criticalPoints_iff_mfderiv_eq_zero, ← fderiv_comp_extChartAt_symm_self] at hx
  have hs := hd.hasFDerivAt.uniqueDiffWithinAt_setOf_le hx
  simp only [Function.comp_apply, extChartAt_to_inv] at hs
  refine UniqueMDiffWithinAt.mfderiv_eq_of_eqOn ?_ (le_refl (φ x)) hφ' hφ h
  simpa [UniqueMDiffWithinAt, preimage_ofPred_eq] using hs

omit [IsManifold 𝓘(ℝ, E) 1 M] in
/-- The differential of the coordinate expression of a `C¹` function in the chart at `x`, read
at the chart image of `y`, is continuous in `y` at `x`. -/
private theorem continuousAt_fderiv_comp_extChartAt_symm {f : M → ℝ}
    (hf : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 1 f x) :
    ContinuousAt (fun y ↦ fderiv ℝ (f ∘ (extChartAt 𝓘(ℝ, E) x).symm)
      (extChartAt 𝓘(ℝ, E) x y)) x := by
  have hc := (contMDiffAt_iff.1 hf).2
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, Function.id_comp,
    modelWithCornersSelf_coe, range_id, contDiffWithinAt_univ] at hc
  exact (hc.continuousAt_fderiv one_ne_zero).comp (continuousAt_extChartAt x)

/-- Near a point `x` where two `C¹` functions `φ` and `φ'` have the same nonzero differential,
the differential of `φ` is not a nonpositive multiple of that of `φ'`. With the multiple `0`,
it does not vanish either. -/
theorem eventually_mfderiv_ne_neg_smul (hφ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 1 φ x)
    (hφ' : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 1 φ' x)
    (heq : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) φ' x = mfderiv 𝓘(ℝ, E) 𝓘(ℝ) φ x)
    (hx : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) φ x ≠ 0) :
    ∀ᶠ y in 𝓝 x, ∀ μ : ℝ, 0 ≤ μ →
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ) φ y ≠ -μ • mfderiv 𝓘(ℝ, E) 𝓘(ℝ) φ' y := by
  have hφc := continuousAt_fderiv_comp_extChartAt_symm hφ
  have hφ'c := continuousAt_fderiv_comp_extChartAt_symm hφ'
  have hab : fderiv ℝ (φ ∘ (extChartAt 𝓘(ℝ, E) x).symm) (extChartAt 𝓘(ℝ, E) x x) =
      fderiv ℝ (φ' ∘ (extChartAt 𝓘(ℝ, E) x).symm) (extChartAt 𝓘(ℝ, E) x x) :=
    fderiv_comp_extChartAt_symm_self.trans (heq.symm.trans fderiv_comp_extChartAt_symm_self.symm)
  have hb : fderiv ℝ (φ' ∘ (extChartAt 𝓘(ℝ, E) x).symm) (extChartAt 𝓘(ℝ, E) x x) ≠ 0 :=
    fun h ↦ hx (heq.symm.trans (fderiv_comp_extChartAt_symm_self.symm.trans h))
  have hlt := (hφc.sub hφ'c).norm.eventually_lt hφ'c.norm (by
    simp only [Pi.sub_apply]
    rw [hab, sub_self, norm_zero]
    exact norm_pos_iff.2 hb)
  filter_upwards [hlt, extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) x] with y hy hys μ hμ h
  refine ne_neg_smul_of_norm_sub_lt hy hμ ?_
  beta_reduce
  rw [fderiv_comp_extChartAt_symm hys, fderiv_comp_extChartAt_symm hys, h]
  -- `ContinuousLinearMap.smul_comp` does not apply across the tangent spaces, which only unfold
  -- to `E` and `ℝ`; pointwise both sides are `-μ * dφ' (T v)`.
  exact ContinuousLinearMap.ext fun v ↦ rfl

/-- Let `φ : M → ℝ` be `C¹`, with `{φ ≤ δ₀}` compact for some `δ₀ > 0` and no critical point on
the level `{φ = 0}`, and let `φ'` be `C¹` on an open set `D ⊇ {φ ≤ 0}` and equal to `φ` on
`{φ ≤ 0}`. Then for every `δ₂ > 0` there is `δ₁ ∈ (0, δ₂)` such that the band
`{-δ₁ ≤ φ ≤ δ₁}` lies in `D` and, at each of its points, the differential of `φ` is not a
nonpositive multiple of that of `φ'`; in particular it does not vanish. -/
theorem exists_pos_mfderiv_ne_neg_smul_of_eqOn {D : Set M} {δ₀ δ₂ : ℝ}
    (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 1 φ) (hφ' : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) 1 φ' D) (hD : IsOpen D)
    (hφD : φ ⁻¹' Iic 0 ⊆ D) (heq : EqOn φ' φ (φ ⁻¹' Iic 0)) (hδ₀ : 0 < δ₀)
    (hK : IsCompact (φ ⁻¹' Iic δ₀)) (hcrit : ∀ x, φ x = 0 → x ∉ criticalPoints 𝓘(ℝ, E) φ)
    (hδ₂ : 0 < δ₂) :
    ∃ δ₁, 0 < δ₁ ∧ δ₁ < δ₂ ∧ φ ⁻¹' Icc (-δ₁) δ₁ ⊆ D ∧ ∀ x, φ x ∈ Icc (-δ₁) δ₁ →
      ∀ μ : ℝ, 0 ≤ μ → mfderiv 𝓘(ℝ, E) 𝓘(ℝ) φ x ≠ -μ • mfderiv 𝓘(ℝ, E) 𝓘(ℝ) φ' x := by
  set S := {y | y ∈ D ∧ ∀ μ : ℝ, 0 ≤ μ →
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ) φ y ≠ -μ • mfderiv 𝓘(ℝ, E) 𝓘(ℝ) φ' y}
  have hS : S ∈ 𝓝ˢ {x | |φ x| ≤ 0} := by
    refine mem_nhdsSet_iff_forall.2 fun x (hx : |φ x| ≤ 0) ↦ ?_
    have hx0 : φ x = 0 := abs_nonpos_iff.1 hx
    have hxD : x ∈ D := hφD (show φ x ≤ 0 from hx0.le)
    have hφ'x := hφ'.contMDiffAt (hD.mem_nhds hxD)
    have hφx := hφ x
    have heqx := mfderiv_eq_of_eqOn_setOf_le (hφx.mdifferentiableAt one_ne_zero)
      (hφ'x.mdifferentiableAt one_ne_zero) (hcrit x hx0) (by rwa [hx0])
    filter_upwards [hD.mem_nhds hxD, eventually_mfderiv_ne_neg_smul hφx hφ'x heqx
      fun h ↦ hcrit x hx0 (mem_criticalPoints_iff_mfderiv_eq_zero.2 h)] with y hy h
    exact ⟨hy, h⟩
  have hcont : Continuous fun x ↦ |φ x| := hφ.continuous.abs
  have hband : IsCompact ((fun x ↦ |φ x|) ⁻¹' Icc 0 δ₀) :=
    hK.of_isClosed_subset (isClosed_Icc.preimage hcont) fun x hx ↦ (le_abs_self _).trans hx.2
  obtain ⟨ε, hε, -, hεS⟩ :=
    exists_pos_sublevel_subset_of_isCompact_preimage_Icc hcont hδ₀ hband hS
  have hsub : ∀ x, φ x ∈ Icc (-min ε (δ₂ / 2)) (min ε (δ₂ / 2)) → x ∈ S := fun x hx ↦
    hεS (show |φ x| ≤ 0 + ε by
      rw [zero_add]; exact (abs_le.2 hx).trans (min_le_left _ _))
  exact ⟨min ε (δ₂ / 2), lt_min hε (half_pos hδ₂), (min_le_right _ _).trans_lt (half_lt_self hδ₂),
    fun x hx ↦ (hsub x hx).1, fun x hx ↦ (hsub x hx).2⟩

end SymplecticGeometry

end
