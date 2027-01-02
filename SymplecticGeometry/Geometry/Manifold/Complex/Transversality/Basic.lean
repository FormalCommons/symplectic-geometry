/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Hypersurface
import Mathlib.LinearAlgebra.Dual.Lemmas
import SymplecticGeometry.Geometry.Manifold.Complex.UniformLeviBound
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
* `SymplecticGeometry.IsJConvexLevel.finrank_levelTangency_add_one`: at each point of a J-convex
  level (`SymplecticGeometry.IsJConvexLevel`), the complex tangencies have complex codimension one.
* `SymplecticGeometry.mem_kerDistribution_mpullback_covectorComplexStructure_iff_mem_levelTangency`:
  for a smooth map `ι` into a level near `s`, the kernel of `ι^* λ_φ` at `s`, for
  `λ_φ = -dφ ∘ J`, consists of the vectors that `dι` sends to complex tangencies.

For `φ` smooth, let `ω_φ = d(-dφ ∘ J)` be the real two-form of
`SymplecticGeometry.Geometry.Manifold.Complex.Plurisubharmonic`, with `J` the complex structure
`ofComplexManifold E M`, and let `g_φ(v, w) = ω_φ(v, J w)` be the real bilinear form
`SymplecticGeometry.leviMetric φ x` of that file on the tangent space at `x`: it is `4 Re L_φ`,
for the Levi form `L_φ` of `φ` (`SymplecticGeometry.leviMetric_apply_eq`), and it is positive
definite where `φ` is strictly plurisubharmonic (`SymplecticGeometry.leviMetric_apply_self_pos`).
For a real linear map `ℓ : E →L[ℝ] ℂ`, such as the differential of a complex function at `x`,
`SymplecticGeometry.levelCovectorNorm φ x ℓ` is the supremum of `‖ℓ v‖` over the complex
tangencies `v` at `x` with `g_φ(v, v) ≤ 1`. Where `φ` is strictly plurisubharmonic at `x`, this
supremum is the operator norm of the restriction of `ℓ` to the complex tangencies for the metric
`g_φ`, written without a Riemannian metric on `M`.

* `SymplecticGeometry.norm_apply_le_levelCovectorNorm`,
  `SymplecticGeometry.lt_levelCovectorNorm_iff`,
  `SymplecticGeometry.levelCovectorNorm_le_of_forall`: it bounds `‖ℓ v‖` on those vectors, and it
  is the least such bound;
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

open Set Module Topology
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

@[simp]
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
  exact Module.Dual.finrank_ker_add_one_of_ne_zero fun h ↦ isRegularPoint_iff_mvfderiv_ne_zero.1 hx
    (hℓ.trans ((StrongDual.extendRCLikeₗ (𝕜 := ℂ)).map_eq_zero_iff.1
      (ContinuousLinearMap.coe_injective h)))

/-- **At a critical point, every vector is a complex tangency.** -/
theorem levelTangency_eq_top_of_mfderiv_eq_zero {φ : M → ℝ} {x : M}
    (hx : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) φ x = 0) : levelTangency E φ x = ⊤ := by
  rw [levelTangency_eq_ker_extendRCLike (ℓ := 0) ((mvfderiv_eq_mfderiv φ x).trans hx),
    ← StrongDual.extendRCLikeₗ_apply, map_zero (StrongDual.extendRCLikeₗ (𝕜 := ℂ))]
  exact LinearMap.ker_zero

/-- The Levi form of `φ` at `x` is positive on the complex tangencies of its level, in the sense
of `SymplecticGeometry.IsManifoldLeviPosLevelAt`, iff its real part is positive on the nonzero
vectors of `levelTangency E φ x`. -/
theorem isManifoldLeviPosLevelAt_iff_forall_mem_levelTangency {φ : M → ℝ} {x : M} :
    IsManifoldLeviPosLevelAt E φ x ↔
      ∀ v ∈ levelTangency E φ x, v ≠ 0 → 0 < (manifoldLeviForm E φ x v v).re := by
  simp only [isManifoldLeviPosLevelAt_iff, mem_levelTangency_iff]
  exact forall_congr' fun v ↦ ⟨fun h hv h0 ↦ h h0 hv.1 hv.2, fun h h0 h₁ h₂ ↦ h ⟨h₁, h₂⟩ h0⟩

/-- **At each point of a J-convex level, the complex tangencies have complex codimension one.** -/
theorem IsJConvexLevel.finrank_levelTangency_add_one [FiniteDimensional ℂ E] {f : M → ℝ} {c : ℝ}
    (hf : IsJConvexLevel E f c) {x : M} (hx : f x = c) :
    finrank ℂ (levelTangency E f x) + 1 = finrank ℂ E :=
  _root_.SymplecticGeometry.finrank_levelTangency_add_one (hf.isRegularValue.isRegularPoint hx)

/-! ### The norm of a covector on the complex tangencies -/

variable [IsManifold 𝓘(ℂ, E) ∞ M]

/-- The **norm on the complex tangencies** of the level of `φ` through `x` of a real linear map
`ℓ : E →L[ℝ] ℂ`: the supremum of `‖ℓ v‖` over the `v ∈ levelTangency E φ x` with
`g_φ(v, v) ≤ 1`, for the bilinear form `g_φ = SymplecticGeometry.leviMetric φ x`. Where `φ` is
strictly plurisubharmonic at `x`, it is the operator norm of the restriction of `ℓ` to the
complex tangencies for the metric `g_φ`. -/
def levelCovectorNorm (φ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (x : M) (ℓ : E →L[ℝ] ℂ) : ℝ :=
  sSup ((fun v ↦ ‖ℓ v‖) '' {v : E | v ∈ levelTangency E φ x ∧
    leviMetric φ x v v ≤ 1})

theorem levelCovectorNorm_def (φ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (x : M) (ℓ : E →L[ℝ] ℂ) :
    levelCovectorNorm φ x ℓ = sSup ((fun v ↦ ‖ℓ v‖) '' {v : E | v ∈ levelTangency E φ x ∧
      leviMetric φ x v v ≤ 1}) :=
  (rfl)

variable {φ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯} {x : M} {ℓ : E →L[ℝ] ℂ}

theorem levelCovectorNorm_nonneg (φ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (x : M) (ℓ : E →L[ℝ] ℂ) :
    0 ≤ levelCovectorNorm φ x ℓ := by
  rw [levelCovectorNorm_def]
  exact Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ norm_nonneg _

/-- **A bound checked on vectors.** If `‖ℓ v‖ ≤ C` for every complex tangency `v` at `x` with
`g_φ(v, v) ≤ 1`, then `levelCovectorNorm φ x ℓ ≤ C`. -/
theorem levelCovectorNorm_le_of_forall {C : ℝ}
    (h : ∀ v : E, v ∈ levelTangency E φ x → leviMetric φ x v v ≤ 1 → ‖ℓ v‖ ≤ C) :
    levelCovectorNorm φ x ℓ ≤ C := by
  rw [levelCovectorNorm_def]
  refine Real.sSup_le (fun _ ⟨v, ⟨hv, hω⟩, he⟩ ↦ he ▸ h v hv hω) ?_
  -- `0` is a complex tangency with `g_φ(0, 0) = 0 ≤ 1`, so `0 ≤ ‖ℓ 0‖ ≤ C`.
  exact (norm_nonneg _).trans (h 0 (Submodule.zero_mem _) (by simp))

/-- Where `φ` is strictly plurisubharmonic, the values `‖ℓ v‖` over the complex tangencies `v`
with `g_φ(v, v) ≤ 1` are bounded above, since `g_φ(v, v) = 4 Re L_φ(v, v)` is at least a
positive multiple of `‖v‖ ^ 2`. -/
private theorem bddAbove_image_norm_apply [FiniteDimensional ℂ E]
    (hφ : IsManifoldStrictlyPlurisubharmonicAt E φ x) (ℓ : E →L[ℝ] ℂ) :
    BddAbove ((fun v ↦ ‖ℓ v‖) '' {v : E | v ∈ levelTangency E φ x ∧
      leviMetric φ x v v ≤ 1}) := by
  -- The Levi form at `x` is at least `a ‖v‖ ^ 2`.
  obtain ⟨a, ha, hL⟩ :=
    hφ.exists_pos_mul_sq_norm_le_re_manifoldLeviForm
  refine ⟨‖ℓ‖ * max 1 (4 * a)⁻¹, ?_⟩
  rintro _ ⟨v, ⟨-, hω⟩, rfl⟩
  -- `g_φ(v, v) = 4 Re L_φ(v, v)`.
  have hω' : 4 * (manifoldLeviForm E φ x v v).re ≤ 1 :=
    (leviMetric_apply_eq φ x v v).symm.le.trans hω
  have hav := hL v
  -- So `4 a ‖v‖ ^ 2 ≤ 1`, and `‖v‖ ≤ max 1 (4 a)⁻¹`.
  have hv : ‖v‖ ≤ max 1 (4 * a)⁻¹ := by
    rcases le_or_gt ‖v‖ 1 with h | h
    · exact h.trans (le_max_left _ _)
    · refine le_max_of_le_right ?_
      rw [inv_eq_one_div, le_div_iff₀ (by positivity)]
      nlinarith
  exact (ℓ.le_opNorm v).trans (by gcongr)

/-- For `φ` strictly plurisubharmonic at `x`, `levelCovectorNorm φ x ℓ` bounds `‖ℓ v‖` for every
complex tangency `v` at `x` with `g_φ(v, v) ≤ 1`. -/
theorem norm_apply_le_levelCovectorNorm [FiniteDimensional ℂ E]
    (hφ : IsManifoldStrictlyPlurisubharmonicAt E φ x) {v : E} (hv : v ∈ levelTangency E φ x)
    (hω : leviMetric φ x v v ≤ 1) :
    ‖ℓ v‖ ≤ levelCovectorNorm φ x ℓ := by
  rw [levelCovectorNorm_def]
  exact le_csSup (bddAbove_image_norm_apply hφ ℓ) ⟨v, ⟨hv, hω⟩, rfl⟩

/-- For `φ` strictly plurisubharmonic at `x`, `levelCovectorNorm φ x ℓ` exceeds `a`
iff `a < ‖ℓ v‖` for some complex tangency `v` at `x` with `g_φ(v, v) ≤ 1`. -/
theorem lt_levelCovectorNorm_iff [FiniteDimensional ℂ E]
    (hφ : IsManifoldStrictlyPlurisubharmonicAt E φ x) {a : ℝ} :
    a < levelCovectorNorm φ x ℓ ↔ ∃ v : E, v ∈ levelTangency E φ x ∧
      leviMetric φ x v v ≤ 1 ∧ a < ‖ℓ v‖ := by
  refine ⟨fun h ↦ ?_, fun ⟨v, hv, hω, hlt⟩ ↦
    hlt.trans_le (norm_apply_le_levelCovectorNorm hφ hv hω)⟩
  by_contra! hle
  exact h.not_ge (levelCovectorNorm_le_of_forall hle)

/-- For `φ` strictly plurisubharmonic at `x`, `levelCovectorNorm φ x` is subadditive. -/
theorem levelCovectorNorm_add_le [FiniteDimensional ℂ E]
    (hφ : IsManifoldStrictlyPlurisubharmonicAt E φ x) (ℓ ℓ' : E →L[ℝ] ℂ) :
    levelCovectorNorm φ x (ℓ + ℓ') ≤ levelCovectorNorm φ x ℓ + levelCovectorNorm φ x ℓ' :=
  levelCovectorNorm_le_of_forall
    fun _ hv hω ↦ (norm_add_le _ _).trans (add_le_add
      (norm_apply_le_levelCovectorNorm hφ hv hω) (norm_apply_le_levelCovectorNorm hφ hv hω))

/-- `levelCovectorNorm φ x` is homogeneous under complex scalars. -/
theorem levelCovectorNorm_smul (c : ℂ) (ℓ : E →L[ℝ] ℂ) :
    levelCovectorNorm φ x (c • ℓ) = ‖c‖ * levelCovectorNorm φ x ℓ := by
  simp only [levelCovectorNorm_def]
  rw [← smul_eq_mul, ← Real.sSup_smul_of_nonneg (norm_nonneg c), ← Set.image_smul,
    Set.image_image]
  simp

/-! ### The complex tangencies of a hypersurface in a level -/

variable {F H S : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} [TopologicalSpace S] [ChartedSpace H S]

/-- **The kernel of `ι^* λ_f` consists of the vectors sent to complex tangencies.** Let
`ι : S → M` be a smooth map that sends a neighbourhood of `s` into the level `f ⁻¹' {c}`. A
vector `v` at `s` lies in the kernel of `ι^* λ_f`, for `λ_f = -df ∘ J`, iff `dι(v)` is a
complex tangency of the level of `f` through `ι s`. -/
theorem mem_kerDistribution_mpullback_covectorComplexStructure_iff_mem_levelTangency
    [IsManifold I 2 S] {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯} {c : ℝ} {ι : S → M}
    (hι : ContMDiff I 𝓘(ℝ, E) ∞ ι) {s : S} (hιc : ∀ᶠ s' in 𝓝 s, f (ι s') = c)
    (v : TangentSpace I s) :
    v ∈ (SmoothForm.mpullback ι hι ((ofComplexManifold E M).covectorComplexStructure
        (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction f)))).kerDistribution s ↔
      (show E from mfderiv I 𝓘(ℝ, E) ι s v) ∈ levelTangency E f (ι s) := by
  -- `dι(v)` is tangent to the level, so `df(dι(v)) = 0`.
  have hdv : mvfderiv 𝓘(ℝ, E) f (ι s) (mfderiv I 𝓘(ℝ, E) ι s v) = 0 := by
    have h := range_mfderiv_le_ker_mfderiv_of_eventually_eq (I := 𝓘(ℝ, E)) (J := 𝓘(ℝ))
      (f := f) (g := ι) hιc ⟨v, rfl⟩
    rwa [← ker_mvfderiv] at h
  rw [SmoothForm.mem_kerDistribution, SmoothForm.mpullback_apply_one,
    covectorComplexStructure_ofComplexManifold_mextDerivₗ_apply, neg_eq_zero,
    mem_levelTangency_iff, and_iff_right hdv]

end SymplecticGeometry

end
