/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Hypersurface
import Mathlib.LinearAlgebra.Dual.Lemmas
import SymplecticGeometry.Analysis.Complex.Pseudoconvex
import SymplecticGeometry.Analysis.RCLike.Extend
import SymplecticGeometry.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Complex tangencies of a level and the norm of a covector on them

Let `M` be a complex manifold modelled on `E`, seen as a real manifold, and `φ : M → ℝ`. At
`x : M`, the **complex tangencies** of the level of `φ` through `x` are the vectors `v` of the
tangent space `E` with `dφ_x v = 0` and `dφ_x (i v) = 0`: the largest complex subspace of the
kernel of `dφ_x`. They form the complex subspace `SymplecticGeometry.levelTangency E φ x`, the
kernel of the `ℂ`-linear extension of `dφ_x`
(`SymplecticGeometry.levelTangency_eq_ker_extendRCLike`, with Mathlib's `StrongDual.extendRCLike`).

* `SymplecticGeometry.mem_levelTangency_iff`: membership is the two conditions above.
* `SymplecticGeometry.finrank_levelTangency_add_one`: at a regular point of `φ`, the complex
  tangencies have complex codimension one, by Mathlib's
  `Module.Dual.finrank_ker_add_one_of_ne_zero`.
* `SymplecticGeometry.levelTangency_eq_top_of_mfderiv_eq_zero`: at a critical point, every vector
  is a complex tangency.
* `SymplecticGeometry.isManifoldLeviPosLevelAt_iff_forall_mem_levelTangency`: the positivity of
  the Levi form on the complex tangencies
  (`SymplecticGeometry.IsManifoldLeviPosLevelAt`) is positivity on `levelTangency E φ x`.

For `φ` smooth, let `ω_φ = d(-dφ ∘ J)` be the real two-form of
`SymplecticGeometry.Geometry.Manifold.Complex.Plurisubharmonic`, with `J` the complex structure
`ofComplexManifold E M`. For a real linear map `ℓ : E →L[ℝ] ℂ`, such as the differential of a
complex function at `x`, `SymplecticGeometry.levelCovectorNorm φ x ℓ` is the supremum of `‖ℓ v‖`
over the complex tangencies `v` at `x` with `ω_φ(v, J v) ≤ 1`. Where `φ` is strictly
plurisubharmonic at `x`, `ω_φ(v, J v)` is a positive definite quadratic form
(`TauCeti.IsManifoldStrictlyPlurisubharmonicAt.pos_eval₂`), and this supremum is the operator
norm of the restriction of `ℓ` to the complex tangencies for the metric `ω_φ(·, J ·)`, written
without a Riemannian metric on `M`.

* `SymplecticGeometry.norm_apply_le_levelCovectorNorm`,
  `SymplecticGeometry.lt_levelCovectorNorm_iff`,
  `SymplecticGeometry.levelCovectorNorm_le_of_forall`: it bounds `‖ℓ v‖` on those vectors, and it
  is the least such bound that is nonnegative;
* `SymplecticGeometry.levelCovectorNorm_nonneg`, `SymplecticGeometry.levelCovectorNorm_add_le`,
  `SymplecticGeometry.levelCovectorNorm_smul`: it is a seminorm in `ℓ`.

This is the quantity in which Giroux and Pardon measure the transversality of a holomorphic
function to a real hypersurface: the norm of the restriction of its differential to the complex
tangencies of the hypersurface.

## References

* [E. Giroux, J. Pardon, *Existence of Lefschetz fibrations on Stein and Weinstein
  domains*][GirouxPardon2017], §1 and §3.
-/

public section

noncomputable section

open Set Module
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace SymplecticGeometry

open TauCeti TauCeti.SmoothAlmostComplexStructure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

/-! ### The complex tangencies of a level -/

variable (E) in
/-- The **complex tangencies** of the level of `φ : M → ℝ` through `x`: the vectors `v` of the
tangent space `E` at `x` with `dφ_x v = 0` and `dφ_x (i v) = 0`. They form the kernel of the
`ℂ`-linear extension of `dφ_x` (`SymplecticGeometry.levelTangency_eq_ker_extendRCLike`). -/
def levelTangency (φ : M → ℝ) (x : M) : Submodule ℂ E :=
  let ℓ : StrongDual ℝ E := mvfderiv 𝓘(ℝ, E) φ x
  (LinearMap.ker (StrongDual.extendRCLike (𝕜 := ℂ) ℓ).toLinearMap).copy
    {v | ℓ v = 0 ∧ ℓ (Complex.I • v) = 0} <| Set.ext fun v ↦ by
      simpa using (StrongDual.extendRCLike_apply_eq_zero_iff (𝕜 := ℂ) ℓ v).symm

theorem mem_levelTangency_iff {φ : M → ℝ} {x : M} {v : E} :
    v ∈ levelTangency E φ x ↔
      mvfderiv 𝓘(ℝ, E) φ x v = 0 ∧ mvfderiv 𝓘(ℝ, E) φ x (Complex.I • v) = 0 :=
  Iff.rfl

/-- The complex tangencies of the level of `φ` through `x` are the kernel of the `ℂ`-linear
extension of the differential `ℓ = dφ_x`. -/
theorem levelTangency_eq_ker_extendRCLike {φ : M → ℝ} {x : M} {ℓ : StrongDual ℝ E}
    (hℓ : mvfderiv 𝓘(ℝ, E) φ x = ℓ) :
    levelTangency E φ x = LinearMap.ker (StrongDual.extendRCLike (𝕜 := ℂ) ℓ).toLinearMap := by
  subst hℓ
  -- The definition is a copy of this kernel with the two conditions as its carrier.
  delta levelTangency
  exact Submodule.copy_eq _ _ _

/-- **The complex tangencies at a regular point have complex codimension one.** -/
theorem finrank_levelTangency_add_one [FiniteDimensional ℂ E] {φ : M → ℝ} {x : M}
    (hx : IsRegularPoint 𝓘(ℝ, E) 𝓘(ℝ) φ x) :
    finrank ℂ (levelTangency E φ x) + 1 = finrank ℂ E := by
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : StrongDual ℝ E, mvfderiv 𝓘(ℝ, E) φ x = ℓ := ⟨_, rfl⟩
  rw [levelTangency_eq_ker_extendRCLike hℓ]
  refine Module.Dual.finrank_ker_add_one_of_ne_zero fun h ↦ isRegularPoint_iff_mvfderiv_ne_zero.1 hx
    (hℓ.trans (ContinuousLinearMap.ext fun v ↦ ?_ : ℓ = 0))
  -- The real part of the `ℂ`-linear extension of `ℓ` is `ℓ`.
  simpa [StrongDual.re_extendRCLike_apply] using
    congrArg (RCLike.re (K := ℂ)) (LinearMap.congr_fun h v)

/-- **At a critical point, every vector is a complex tangency.** -/
theorem levelTangency_eq_top_of_mfderiv_eq_zero {φ : M → ℝ} {x : M}
    (hx : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) φ x = 0) : levelTangency E φ x = ⊤ := by
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : StrongDual ℝ E, mvfderiv 𝓘(ℝ, E) φ x = ℓ := ⟨_, rfl⟩
  have h0 : ℓ = 0 := hℓ.symm.trans ((mvfderiv_eq_mfderiv φ x).trans hx)
  rw [levelTangency_eq_ker_extendRCLike hℓ, h0]
  ext v
  simp [StrongDual.extendRCLike_apply]

/-- The Levi form of `φ` at `x` is positive on the complex tangencies of its level, in the sense
of `SymplecticGeometry.IsManifoldLeviPosLevelAt`, iff its real part is positive on the nonzero
vectors of `levelTangency E φ x`. -/
theorem isManifoldLeviPosLevelAt_iff_forall_mem_levelTangency {φ : M → ℝ} {x : M} :
    IsManifoldLeviPosLevelAt E φ x ↔
      ∀ v ∈ levelTangency E φ x, v ≠ 0 → 0 < (manifoldLeviForm E φ x v v).re := by
  simp only [isManifoldLeviPosLevelAt_iff, mem_levelTangency_iff]
  exact forall_congr' fun v ↦ ⟨fun h hv h0 ↦ h h0 hv.1 hv.2, fun h h0 h₁ h₂ ↦ h ⟨h₁, h₂⟩ h0⟩

/-! ### The norm of a covector on the complex tangencies -/

variable [IsManifold 𝓘(ℂ, E) ∞ M]

/-- The **norm on the complex tangencies** of the level of `φ` through `x` of a real linear map
`ℓ : E →L[ℝ] ℂ`: the supremum of `‖ℓ v‖` over the `v ∈ levelTangency E φ x` with
`ω_φ(v, J v) ≤ 1`, where `ω_φ = d(-dφ ∘ J)` and `J` is the complex structure of `M`. Where `φ` is
strictly plurisubharmonic at `x`, it is the operator norm of the restriction of `ℓ` to the
complex tangencies for the metric `ω_φ(·, J ·)`. -/
def levelCovectorNorm (φ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (x : M) (ℓ : E →L[ℝ] ℂ) : ℝ :=
  sSup ((fun v ↦ ‖ℓ v‖) '' {v : E | v ∈ levelTangency E φ x ∧
    SmoothBundleForm.eval₂ (mextDerivₗ 𝓘(ℝ, E) 1
      ((ofComplexManifold E M).covectorComplexStructure
        (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ)))) x v
      ((ofComplexManifold E M).toEndomorphism x v) ≤ 1})

theorem levelCovectorNorm_def (φ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (x : M) (ℓ : E →L[ℝ] ℂ) :
    levelCovectorNorm φ x ℓ = sSup ((fun v ↦ ‖ℓ v‖) '' {v : E | v ∈ levelTangency E φ x ∧
      SmoothBundleForm.eval₂ (mextDerivₗ 𝓘(ℝ, E) 1
        ((ofComplexManifold E M).covectorComplexStructure
          (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ)))) x v
        ((ofComplexManifold E M).toEndomorphism x v) ≤ 1}) :=
  (rfl)

variable {φ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯} {x : M} {ℓ : E →L[ℝ] ℂ}

theorem levelCovectorNorm_nonneg (φ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (x : M) (ℓ : E →L[ℝ] ℂ) :
    0 ≤ levelCovectorNorm φ x ℓ := by
  rw [levelCovectorNorm_def]
  exact Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ norm_nonneg _

/-- **A bound checked on vectors.** If `0 ≤ C` and `‖ℓ v‖ ≤ C` for every complex tangency `v` at
`x` with `ω_φ(v, J v) ≤ 1`, then `levelCovectorNorm φ x ℓ ≤ C`. -/
theorem levelCovectorNorm_le_of_forall {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ v : E, v ∈ levelTangency E φ x → SmoothBundleForm.eval₂ (mextDerivₗ 𝓘(ℝ, E) 1
      ((ofComplexManifold E M).covectorComplexStructure
        (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ)))) x v
      ((ofComplexManifold E M).toEndomorphism x v) ≤ 1 → ‖ℓ v‖ ≤ C) :
    levelCovectorNorm φ x ℓ ≤ C := by
  rw [levelCovectorNorm_def]
  exact Real.sSup_le (fun _ ⟨v, ⟨hv, hω⟩, he⟩ ↦ he ▸ h v hv hω) hC

/-- Where `φ` is strictly plurisubharmonic, the values `‖ℓ v‖` over the complex tangencies `v`
with `ω_φ(v, J v) ≤ 1` are bounded above, since `ω_φ(v, J v) = 4 Re L_φ(v, v)` is at least a
positive multiple of `‖v‖ ^ 2`. -/
private theorem bddAbove_image_norm_apply [FiniteDimensional ℂ E]
    (hφ : IsManifoldStrictlyPlurisubharmonicAt E φ x) (ℓ : E →L[ℝ] ℂ) :
    BddAbove ((fun v ↦ ‖ℓ v‖) '' {v : E | v ∈ levelTangency E φ x ∧
      SmoothBundleForm.eval₂ (mextDerivₗ 𝓘(ℝ, E) 1
        ((ofComplexManifold E M).covectorComplexStructure
          (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ)))) x v
        ((ofComplexManifold E M).toEndomorphism x v) ≤ 1}) := by
  have hφ2 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 φ x := φ.contMDiff.contMDiffAt.of_le (by simp)
  -- In the chart at `x`, the Levi form at `x` is at least `a ‖v‖ ^ 2`.
  obtain ⟨a, ha, hL⟩ :=
    IsStrictlyPlurisubharmonicAt.exists_pos_eventually_mul_sq_norm_le_re_leviForm
    (isStrictlyPlurisubharmonicAt_iff.2 fun u hu ↦ by
      rw [← manifoldLeviForm_def]; exact isManifoldStrictlyPlurisubharmonicAt_iff.1 hφ u hu)
    hφ2.contDiffAt_comp_chartAt_symm
  refine ⟨‖ℓ‖ * max 1 (4 * a)⁻¹, ?_⟩
  rintro _ ⟨v, ⟨-, hω⟩, rfl⟩
  -- `ω_φ(v, J v) = 4 Re L_φ(v, v)`, with `v` read as a tangent vector at `x`.
  have hω' : 4 * (manifoldLeviForm E φ x v v).re ≤ 1 := by
    have h (w : TangentSpace 𝓘(ℝ, E) x) := (SmoothBundleForm.eval₂_apply _ x w _).trans
      (mextDerivₗ_covectorComplexStructure_apply_toEndomorphism φ x w w)
    exact (h v).symm.le.trans hω
  have hav : a * ‖v‖ ^ 2 ≤ (manifoldLeviForm E φ x v v).re := by
    rw [manifoldLeviForm_def]; exact hL.self_of_nhds v
  -- So `4 a ‖v‖ ^ 2 ≤ 1`, and `‖v‖ ≤ max 1 (4 a)⁻¹`.
  have hv : ‖v‖ ≤ max 1 (4 * a)⁻¹ := by
    rcases le_or_gt ‖v‖ 1 with h | h
    · exact h.trans (le_max_left _ _)
    · refine le_max_of_le_right ?_
      rw [inv_eq_one_div, le_div_iff₀ (by positivity)]
      nlinarith
  exact (ℓ.le_opNorm v).trans (by gcongr)

/-- For `φ` strictly plurisubharmonic at `x`, `levelCovectorNorm φ x ℓ` bounds `‖ℓ v‖` for every
complex tangency `v` at `x` with `ω_φ(v, J v) ≤ 1`. -/
theorem norm_apply_le_levelCovectorNorm [FiniteDimensional ℂ E]
    (hφ : IsManifoldStrictlyPlurisubharmonicAt E φ x) {v : E} (hv : v ∈ levelTangency E φ x)
    (hω : SmoothBundleForm.eval₂ (mextDerivₗ 𝓘(ℝ, E) 1
      ((ofComplexManifold E M).covectorComplexStructure
        (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ)))) x v
      ((ofComplexManifold E M).toEndomorphism x v) ≤ 1) :
    ‖ℓ v‖ ≤ levelCovectorNorm φ x ℓ := by
  rw [levelCovectorNorm_def]
  exact le_csSup (bddAbove_image_norm_apply hφ ℓ) ⟨v, ⟨hv, hω⟩, rfl⟩

/-- For `φ` strictly plurisubharmonic at `x` and `0 ≤ a`, `levelCovectorNorm φ x ℓ` exceeds `a`
iff `a < ‖ℓ v‖` for some complex tangency `v` at `x` with `ω_φ(v, J v) ≤ 1`. -/
theorem lt_levelCovectorNorm_iff [FiniteDimensional ℂ E]
    (hφ : IsManifoldStrictlyPlurisubharmonicAt E φ x) {a : ℝ} (ha : 0 ≤ a) :
    a < levelCovectorNorm φ x ℓ ↔ ∃ v : E, v ∈ levelTangency E φ x ∧
      SmoothBundleForm.eval₂ (mextDerivₗ 𝓘(ℝ, E) 1
        ((ofComplexManifold E M).covectorComplexStructure
          (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ)))) x v
        ((ofComplexManifold E M).toEndomorphism x v) ≤ 1 ∧ a < ‖ℓ v‖ := by
  refine ⟨fun h ↦ ?_, fun ⟨v, hv, hω, hlt⟩ ↦
    hlt.trans_le (norm_apply_le_levelCovectorNorm hφ hv hω)⟩
  by_contra! hle
  exact h.not_ge (levelCovectorNorm_le_of_forall ha hle)

/-- For `φ` strictly plurisubharmonic at `x`, `levelCovectorNorm φ x` is subadditive. -/
theorem levelCovectorNorm_add_le [FiniteDimensional ℂ E]
    (hφ : IsManifoldStrictlyPlurisubharmonicAt E φ x) (ℓ ℓ' : E →L[ℝ] ℂ) :
    levelCovectorNorm φ x (ℓ + ℓ') ≤ levelCovectorNorm φ x ℓ + levelCovectorNorm φ x ℓ' :=
  levelCovectorNorm_le_of_forall
    (add_nonneg (levelCovectorNorm_nonneg φ x ℓ) (levelCovectorNorm_nonneg φ x ℓ'))
    fun _ hv hω ↦ (norm_add_le _ _).trans (add_le_add
      (norm_apply_le_levelCovectorNorm hφ hv hω) (norm_apply_le_levelCovectorNorm hφ hv hω))

/-- `levelCovectorNorm φ x` is homogeneous under complex scalars. -/
theorem levelCovectorNorm_smul (c : ℂ) (ℓ : E →L[ℝ] ℂ) :
    levelCovectorNorm φ x (c • ℓ) = ‖c‖ * levelCovectorNorm φ x ℓ := by
  simp only [levelCovectorNorm_def]
  rw [← smul_eq_mul, ← Real.sSup_smul_of_nonneg (norm_nonneg c), ← Set.image_smul,
    Set.image_image]
  simp

end SymplecticGeometry

end
