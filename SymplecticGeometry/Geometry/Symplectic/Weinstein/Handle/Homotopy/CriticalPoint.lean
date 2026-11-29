/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Homotopy
import SymplecticGeometry.Geometry.Diffeomorphism.Diffeotopy.Support
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Pullback.Smooth
import SymplecticGeometry.Geometry.Manifold.SmoothIsotopy.NearFixedPoint
import SymplecticGeometry.Geometry.Manifold.VectorField.Pullback
import SymplecticGeometry.Geometry.Manifold.Morse.Linearization
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Tangent.Opens
import SymplecticGeometry.Geometry.Symplectic.Liouville.VectorField
import SymplecticGeometry.Geometry.Symplectic.Weinstein.Handle.Homotopy.Function
import SymplecticGeometry.Geometry.Symplectic.Weinstein.Handle.Homotopy.LiouvilleField
import TauCeti.Geometry.Manifold.Morse.Hessian
import TauCeti.Data.Set.Function

/-!
# Weinstein structures near a critical point

This file collects the homotopies of a Weinstein structure `(ω, X, f)` that change it only near a
point `p`, used to put it in a normal form there.

## Transport along a change of chart

Let `U ⊆ M` be open with `p ∈ U`, and `(ω', X', f')` a form, a field and a function on `U`, read
as a manifold. Let `ψ` be smooth near `p`, with `ψ p = p` and orientation-preserving derivative
at `p`, such that `ψ^*(ω, X, f)` agrees with `(ω', X', f')` near `p`. Then there is a
Weinstein homotopy from `(ω, X, f)`, equal to it off a compact subset `K` of `U`, ending equal to
`(ω', X', f')` near `p`, whose functions keep every regular value of `f` and take on `K` only
values within a given `ε > 0` of `f p`; if `p` is the only zero of `X` in `U`, it is the only
zero of each field of the homotopy in `U`
(`SymplecticGeometry.IsWeinsteinStructure.exists_isWeinsteinHomotopy_eq_nhds_of_mpullback`).

The homotopy is `t ↦ Φ_t^*(ω, X, f)` for a diffeotopy `Φ` supported in a compact subset of
`U ∩ f ⁻¹' (f p - ε, f p + ε)`, fixing `p`, whose final map equals `ψ` near `p`
(`SymplecticGeometry.exists_diffeotopy_forall_apply_eq_self_eventuallyEq`); it is a Weinstein
homotopy by `SymplecticGeometry.IsWeinsteinStructure.isWeinsteinHomotopy_diffeotopy`. Each `Φ_t`
fixes the complement of the support, so it maps `U` into itself, and the zeros of `Φ_t^* X` in `U`
are the preimages of those of `X`.

The orientation hypothesis cannot be dropped: the final map of a diffeotopy preserves orientation
(`TauCeti.Diffeotopy.isOrientationPreservingAt_final`), and along a Weinstein homotopy the sign of
`(ω t)ⁿ` at `p` relative to `ωⁿ` is constant, `2 n` being the dimension. On `ℝ²` with
`ω = dx ∧ dy`, `X = ½ (x ∂ₓ + y ∂_y)`, `f = x² + y²`, `p = 0` and `ψ (x, y) = (y, x)`, the
structure `ψ^*(ω, X, f) = (-ω, X, f)` is not the end of any Weinstein homotopy from `(ω, X, f)`.

## From the linear model back to a local structure

Let `e` be a chart of the maximal atlas at `p`, and `(X', f')` a Liouville field of `ω` on `U` and
a function with a nondegenerate critical point at `p` of value `f p`, the field gradient-like for
the function near `p`. If `X` reads in `e` near `e p` as the linear field `z ↦ A' (z - e p)`,
where `A'` is the derivative of `X'` read in `e` at `e p`, then a Weinstein homotopy with the form
fixed, supported in a compact subset of `U`, ends equal to `(X', f')` near `p`
(`IsWeinsteinStructure.exists_isWeinsteinHomotopy_eq_nhds_of_mpullback_eventuallyEq_apply_sub`).
The function of `(ω, X, f)` near `p` plays no role.

The second derivative of `f'` read in `e` at `e p` is a Lyapunov form of `A'`
(`SymplecticGeometry.IsGradientLikeAt.exists_pos_mul_norm_sq_le_fderiv_fderiv_of_mem_maximalAtlas`),
so `X` is gradient-like for `f'` near `p`
(`SymplecticGeometry.isGradientLikeAt_of_mpullback_eventuallyEq_apply_sub`). Hence
`SymplecticGeometry.IsWeinsteinStructure.exists_isWeinsteinHomotopy_function_eq_nhds` moves the
function to `f'` with `X` fixed, and then
`SymplecticGeometry.IsWeinsteinStructure.exists_isWeinsteinHomotopy_field_eq_nhds` moves the field
to `X'` with the new function fixed. Both work in the part of `U` where `f` stays within `ε` of
`f p`, and they are glued at the barriers of `f`
(`SymplecticGeometry.IsWeinsteinHomotopy.trans_of_isRegularValue`). A zero in `U` of a field of
the second homotopy is a critical point of the new function: in the support of the first homotopy
it is `p`, and outside it a critical point of `f`, so a zero of `X`.

## Main results

* `SymplecticGeometry.IsWeinsteinStructure.exists_isWeinsteinHomotopy_eq_nhds_of_mpullback`: a
  Weinstein homotopy, supported near `p`, from a Weinstein structure to its pull-back along an
  orientation-preserving local diffeomorphism fixing `p`, near `p`.
* `IsWeinsteinStructure.exists_isWeinsteinHomotopy_eq_nhds_of_mpullback_eventuallyEq_apply_sub`:
  a Weinstein homotopy, supported near `p`, from a structure whose field is linear in a chart near
  `p` to a local structure with that linearization.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  §12.4, the proof of Proposition 12.12
-/

public section

open Filter Set TauCeti
open scoped Manifold Topology

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) (⊤ : ℕ∞) M]
  {ω : SmoothTwoForm 𝓘(ℝ, E) M} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {f : M → ℝ}

namespace IsWeinsteinStructure

/-- **Transporting a Weinstein structure along a change of chart near a point.** Let
`(ω, X, f)` be a Weinstein structure on a Hausdorff manifold `M`, `U ⊆ M` open with `p ∈ U`, and
`ω'`, `X'`, `f'` a two-form, a vector field and a function on `U`. Let `ψ : M → M` be smooth on
an open `O ∋ p`, with `ψ p = p` and with derivative at `p`, read in the chart at `p`, of positive
determinant, such that near `p` the form `ω'` is the pull-back of `ω` along `ψ`, the fields `X'`
and `X` are `ψ`-related, and `f' = f ∘ ψ`. Then for every `ε > 0` there are a compact `K ⊆ U` and
a Weinstein homotopy `(ω t, X t, f t)` such that

* it starts at `(ω, X, f)` and equals it at every time outside `K`;
* `(ω 1, X 1, f 1)` equals `(ω', X', f')` near `p`;
* every regular value of `f` is a regular value of every `f t`, and `f t` maps `K` into
  `(f p - ε, f p + ε)`;
* if `p` is the only zero of `X` in `U`, then it is the only zero of every `X t` in `U`. -/
theorem exists_isWeinsteinHomotopy_eq_nhds_of_mpullback [T2Space M]
    (hW : IsWeinsteinStructure ω X f) {U : TopologicalSpace.Opens M} {p : M} (hp : p ∈ U)
    {ω' : SmoothTwoForm 𝓘(ℝ, E) U} {X' : (x : U) → TangentSpace 𝓘(ℝ, E) x} {f' : U → ℝ}
    {O : Set M} (hO : IsOpen O) (hpO : p ∈ O) {ψ : M → M}
    (hψ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) (⊤ : ℕ∞) ψ O) (hψp : ψ p = p)
    (hdet : 0 < (fderiv ℝ (chartAt E p ∘ ψ ∘ (chartAt E p).symm) (chartAt E p p)).det)
    (hω' : ∀ᶠ y : U in 𝓝 ⟨p, hp⟩, mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) ψ ω.val y = ω'.val y)
    (hX' : ∀ᶠ y : U in 𝓝 ⟨p, hp⟩, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ψ y (X' y) = X (ψ y))
    (hf' : ∀ᶠ y : U in 𝓝 ⟨p, hp⟩, f (ψ y) = f' y) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : Set M, IsCompact K ∧ K ⊆ U ∧
      ∃ (ωt : unitInterval → SmoothTwoForm 𝓘(ℝ, E) M)
        (Xt : unitInterval → (x : M) → TangentSpace 𝓘(ℝ, E) x) (ft : unitInterval → M → ℝ),
        IsWeinsteinHomotopy ωt Xt ft ∧ ωt 0 = ω ∧ Xt 0 = X ∧ ft 0 = f ∧
        (∀ t, ∀ x ∉ K, (ωt t).val x = ω.val x ∧ Xt t x = X x ∧ ft t x = f x) ∧
        (∀ᶠ y : U in 𝓝 ⟨p, hp⟩, (ωt 1).val y = ω'.val y ∧ Xt 1 y = X' y ∧ ft 1 y = f' y) ∧
        (∀ c, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f c → ∀ t, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (ft t) c) ∧
        (∀ t, ft t '' K ⊆ Ioo (f p - ε) (f p + ε)) ∧
        ((∀ x ∈ U, X x = 0 → x = p) → ∀ t, ∀ x ∈ U, Xt t x = 0 → x = p) := by
  have hf := hW.isGeneralizedMorse.contMDiff
  -- The open set where the diffeotopy may move points.
  set V : Set M := U ∩ f ⁻¹' Ioo (f p - ε) (f p + ε)
  have hV : IsOpen V := U.isOpen.inter (isOpen_Ioo.preimage hf.continuous)
  have hpV : p ∈ V := ⟨hp, by simp [hε]⟩
  obtain ⟨Φ, K, hK, hKV, hΦK, hΦp, hΦψ⟩ :=
    exists_diffeotopy_forall_apply_eq_self_eventuallyEq hV hpV hO hpO hψ hψp hdet
  -- Each time slice fixes `Kᶜ`, so it maps every set containing `K` into itself.
  have hmaps (t : unitInterval) {S : Set M} (hS : K ⊆ S) {x : M} (hx : x ∈ S) :
      Φ.timeSlice t x ∈ S :=
    ((Φ.timeSlice t).injective.apply_mem_iff_of_eq_self
      (fun y hy ↦ (Φ.timeSlice_apply t y).trans (hΦK t y hy)) hS x).2 hx
  -- Each time slice is the identity near every point outside `K`.
  have hid (t : unitInterval) {x : M} (hx : x ∉ K) : (Φ.timeSlice t : M → M) =ᶠ[𝓝 x] id :=
    Diffeotopy.timeSlice_eventuallyEq_id hK.isClosed.isOpen_compl (fun t y hy ↦ hΦK t y hy) t hx
  -- Near `p`, read in `U`, the final map equals `ψ` near each point.
  have hnear : ∀ᶠ y : U in 𝓝 ⟨p, hp⟩, (Φ.timeSlice 1 : M → M) =ᶠ[𝓝 (y : M)] ψ := by
    have h := hΦψ.eventuallyEq_nhds
    rw [Diffeotopy.final_def] at h
    exact (continuous_subtypeVal.continuousAt (x := (⟨p, hp⟩ : U))).eventually h
  have hid0 : (Φ.timeSlice 0 : M → M) = id := by simp
  refine ⟨K, hK, hKV.trans inter_subset_left,
    fun t ↦ SmoothForm.mpullback (Φ.timeSlice t) (Φ.timeSlice t).contMDiff ω,
    fun t ↦ VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) (Φ.timeSlice t) X,
    fun t ↦ f ∘ Φ.timeSlice t, hW.isWeinsteinHomotopy_diffeotopy Φ, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_⟩
  · exact SmoothForm.mpullback_eq_self_of_eq_id _ hid0 ω
  · funext x
    exact VectorField.mpullback_apply_eq_self_of_eventuallyEq_id (.of_eq hid0) X
  · simp only [hid0, Function.comp_id]
  · intro t x hx
    refine ⟨SmoothForm.mpullback_apply_eq_self_of_eventuallyEq_id _ (hid t hx) ω,
      VectorField.mpullback_apply_eq_self_of_eventuallyEq_id (hid t hx) X, ?_⟩
    simp [(hid t hx).eq_of_nhds]
  · filter_upwards [hnear, hω', hX', hf'] with y hy hyω hyX hyf
    have hψy : Φ.timeSlice 1 (y : M) = ψ y := hy.eq_of_nhds
    refine ⟨?_, ?_, ?_⟩
    · rw [SmoothForm.coe_mpullback, hy.mpullback_eq, hyω]
    · refine (VectorField.mpullback_apply_eq_iff
        ((Φ.timeSlice 1).isInvertible_mfderiv (by simp)) X (X' y)).2 ?_
      rw [hy.mfderiv_eq]
      -- `tangentSpaceCast` identifies the tangent spaces at the equal points `ψ y` and `Φ_1 y`.
      exact ((congrArg (fun z ↦ tangentSpaceCast 𝓘(ℝ, E) z (Φ.timeSlice 1 y) (X z)) hψy).trans
        (congrArg (tangentSpaceCast 𝓘(ℝ, E) (ψ y) (Φ.timeSlice 1 y)) hyX.symm)).symm
    · rw [Function.comp_apply, hψy, hyf]
  · exact fun c hc t ↦ ((Φ.timeSlice t).isRegularValue_comp_iff (by simp)).2 hc
  · rintro t _ ⟨x, hx, rfl⟩
    exact (hmaps t hKV (hKV hx)).2
  · intro h0 t x hx (hXt : VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) (Φ.timeSlice t) X x = 0)
    have hx' : Φ.timeSlice t x ∈ (U : Set M) := hmaps t (hKV.trans inter_subset_left) hx
    have h1 : X (Φ.timeSlice t x) = 0 :=
      (VectorField.mpullback_apply_eq_zero_iff
        ((Φ.timeSlice t).isInvertible_mfderiv (by simp)) X).1 hXt
    exact (Φ.timeSlice t).injective
      ((h0 _ hx' h1).trans ((Φ.timeSlice_apply t p).trans (hΦp t)).symm)


/-- **From the linear model at a critical point back to a local structure.** Let `(ω, X, f)` be a
Weinstein structure on a Hausdorff manifold, `U ⊆ M` open with `p ∈ U`, and `e` a chart of the
maximal atlas with `p ∈ e.source`. Let `X'` be a smooth Liouville field, on `U`, of the
restriction of `ω` to `U`, and `Y'` a field on `M` equal to `X'` on `U`. Let `f'` be smooth on `U`,
with `p` a nondegenerate critical point of `f'` of value `f p`, and `Y'` gradient-like for `f'`
near `p`. Let `A'` be the derivative at `e p` of `Y'` read in `e`, and let `X` read in `e` as the
linear field `z ↦ A' (z - e p)` near `e p`. Then for every `ε > 0` there are a compact `K ⊆ U`
and a Weinstein homotopy `(ω, X t, f t)` with the form fixed such that

* it starts at `(X, f)` and equals it at every time outside `K`;
* `(X 1, f 1)` equals `(Y', f')` near `p`;
* every `f t` maps `K` into `(f p - ε, f p + ε)`, and every regular value of `f` outside that
  interval is a regular value of every `f t`;
* if `p` is the only zero of `X` in `U`, then it is the only zero of every `X t` in `U`. -/
theorem exists_isWeinsteinHomotopy_eq_nhds_of_mpullback_eventuallyEq_apply_sub [T2Space M]
    (hW : IsWeinsteinStructure ω X f) {U : TopologicalSpace.Opens M} {p : M} (hp : p ∈ U)
    {e : OpenPartialHomeomorph M E} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) (⊤ : ℕ∞) M)
    (hpe : p ∈ e.source) {X' : (x : U) → TangentSpace 𝓘(ℝ, E) x}
    (hX' : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent (⊤ : ℕ∞) (T% X'))
    (hX'ω : IsLiouvilleVectorField
      (SmoothForm.mpullback (Subtype.val : U → M) contMDiff_subtypeVal ω).val X')
    {Y' : (x : M) → TangentSpace 𝓘(ℝ, E) x} (hY'X' : ∀ x (hx : x ∈ U), Y' x = X' ⟨x, hx⟩)
    {f' : M → ℝ} (hf' : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) (⊤ : ℕ∞) f' U)
    (hpf' : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f' p) (hff' : f' p = f p)
    (hY'f' : IsGradientLikeAt f' Y' p) {A' : E →L[ℝ] E}
    (hA' : HasFDerivAt (VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm Y') A' (e p))
    (hX : VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm X =ᶠ[𝓝 (e p)] fun z ↦ A' (z - e p))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K : Set M, IsCompact K ∧ K ⊆ U ∧
      ∃ (Xt : unitInterval → (x : M) → TangentSpace 𝓘(ℝ, E) x) (ft : unitInterval → M → ℝ),
        IsWeinsteinHomotopy (fun _ ↦ ω) Xt ft ∧ Xt 0 = X ∧ ft 0 = f ∧
        (∀ t, ∀ x ∉ K, Xt t x = X x ∧ ft t x = f x) ∧
        (∀ᶠ x in 𝓝 p, Xt 1 x = Y' x ∧ ft 1 x = f' x) ∧
        (∀ t, ft t '' K ⊆ Ioo (f p - ε) (f p + ε)) ∧
        (∀ c, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f c → c ∉ Ioo (f p - ε) (f p + ε) →
          ∀ t, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (ft t) c) ∧
        ((∀ x ∈ U, X x = 0 → x = p) → ∀ t, ∀ x ∈ U, Xt t x = 0 → x = p) := by
  have : SigmaCompactSpace M := hW.isProperMap.sigmaCompactSpace
  have hfc := hW.isGeneralizedMorse.contMDiff
  -- The part `V` of `U` where `f` takes values within `ε` of `f p`, and `X'` restricted to it.
  let V : TopologicalSpace.Opens M :=
    U ⊓ ⟨f ⁻¹' Ioo (f p - ε) (f p + ε), isOpen_Ioo.preimage hfc.continuous⟩
  have hVU : V ≤ U := inf_le_left
  have hpV : p ∈ V := ⟨hp, by simp [hε]⟩
  have hVf {x : M} (hx : x ∈ V) : f x ∈ Ioo (f p - ε) (f p + ε) := hx.2
  let X'₀ : (x : V) → TangentSpace 𝓘(ℝ, E) x :=
    fun x ↦ X' (TopologicalSpace.Opens.inclusion hVU x)
  have hX'₀ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent (⊤ : ℕ∞) (T% X'₀) :=
    Manifold.contMDiff_tangentBundle_comp_inclusion hVU hX'
  have hX'₀ω : IsLiouvilleVectorField
      (SmoothForm.mpullback (Subtype.val : V → M) contMDiff_subtypeVal ω).val X'₀ :=
    hX'ω.mpullback_inclusion hVU (hX'.of_le (by simp))
  -- In `e`, the second derivative of `f'` at `e p` is a Lyapunov form of `A'`.
  obtain ⟨c, hc, hcB⟩ :=
    hY'f'.exists_pos_mul_norm_sq_le_fderiv_fderiv_of_mem_maximalAtlas hpf' he hpe hA'
  have hp' := (isManifoldNondegenerateCriticalPoint_iff_of_mem_maximalAtlas
    (IsManifold.maximalAtlas_subset_of_le (m := 2) (by simp) he) hpe).1 hpf'
  rw [e.extend_modelWithCornersSelf] at hp'
  -- So `X`, linear in `e` near `p`, is gradient-like for `f'` near `p`.
  have hXf' : IsGradientLikeAt f' X p :=
    isGradientLikeAt_of_mpullback_eventuallyEq_apply_sub he hpe
      (hp'.contDiffAt.hasFDerivAt_fderiv le_rfl) hp'.fderiv_eq_zero hX hc hcB
  -- `X p = 0`, so `p` is a critical point of `f`.
  have hpc : p ∈ criticalPoints 𝓘(ℝ, E) f :=
    hW.isGradientLike.eq_zero_iff.1 (hXf'.eq_zero_iff.2 hpf'.mem_criticalPoints)
  -- Step 1: the function, with the field `X` fixed.
  obtain ⟨K, hK, hKV, -, F, hFW, hF0, hFK, hF1, hFim, hFcrit, hFreg⟩ :=
    hW.exists_isWeinsteinHomotopy_function_eq_nhds hpc V.isOpen hpV (hf'.mono hVU) hXf' hff' hε
  have hW1 : IsWeinsteinStructure ω X (F 1) := hFW.isWeinsteinStructure 1
  -- Step 2: the field, with the function `F 1` fixed.
  obtain ⟨Y, hYW, hY0, ⟨C, hC, hCV, hCX⟩, hY1⟩ :=
    hW1.exists_isWeinsteinHomotopy_field_eq_nhds (.inl (hpf'.congr_of_eventuallyEq hF1.symm))
      hpV hX'₀ hX'₀ω (fun x hx ↦ hY'X' x (hVU hx)) (hY'f'.congr_of_eventuallyEq hF1)
  -- Glue the two at the barriers of `f`.
  obtain ⟨hH, hHreg⟩ := hFW.trans_of_isRegularValue hYW rfl hY0.symm rfl hW.isGeneralizedMorse
    hW.isProperMap bddAbove_Ioo hFreg fun c hc hcS _ ↦ hFreg c hc hcS 1
  -- Each time slice of the glued family is one of the first half or one of the second.
  have hsl (t : unitInterval) : ∃ s,
      (collaredConcat (fun _ ↦ X) Y t = X ∧ collaredConcat F (fun _ ↦ F 1) t = F s) ∨
        (collaredConcat (fun _ ↦ X) Y t = Y s ∧ collaredConcat F (fun _ ↦ F 1) t = F 1) := by
    simp only [collaredConcat_def]
    split_ifs
    exacts [⟨_, .inl ⟨rfl, rfl⟩⟩, ⟨_, .inr ⟨rfl, rfl⟩⟩]
  -- Every `F s` takes values within `ε` of `f p` on `V`.
  have hFV (s : unitInterval) {x : M} (hx : x ∈ V) : F s x ∈ Ioo (f p - ε) (f p + ε) := by
    by_cases hxK : x ∈ K
    · exact hFim s ⟨x, hxK, rfl⟩
    · rw [hFK s x hxK]
      exact hVf hx
  refine ⟨K ∪ C, hK.union hC, union_subset (hKV.trans hVU) (hCV.trans hVU),
    collaredConcat (fun _ ↦ X) Y, collaredConcat F (fun _ ↦ F 1), ?_,
    collaredConcat_zero _ _, (collaredConcat_zero _ _).trans hF0, fun t x hx ↦ ?_, ?_,
    fun t ↦ ?_, hHreg, fun h0 t x hx hx0 ↦ ?_⟩
  · simpa only [collaredConcat_const] using hH
  · obtain ⟨s, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hsl t <;> rw [h1, h2]
    · exact ⟨rfl, hFK s x fun h ↦ hx (.inl h)⟩
    · exact ⟨hCX s fun h ↦ hx (.inr h), hFK 1 x fun h ↦ hx (.inl h)⟩
  · rw [collaredConcat_one, collaredConcat_one]
    filter_upwards [hY1, hF1] with x hxY hxF
    exact ⟨hxY, hxF⟩
  · rintro _ ⟨x, hx, rfl⟩
    have hxV : x ∈ V := hx.elim (fun h ↦ hKV h) fun h ↦ hCV h
    obtain ⟨s, ⟨-, h2⟩ | ⟨-, h2⟩⟩ := hsl t <;> rw [h2]
    exacts [hFV s hxV, hFV 1 hxV]
  · obtain ⟨s, ⟨h1, -⟩ | ⟨h1, -⟩⟩ := hsl t <;> rw [h1] at hx0
    · exact h0 x hx hx0
    -- A zero of `Y s` is a critical point of `F 1`: in `K` it is `p`, and off `K`, where
    -- `F 1 = f` near it, it is a zero of `X`.
    have hcrit : x ∈ criticalPoints 𝓘(ℝ, E) (F 1) :=
      (hYW.isWeinsteinStructure s).isGradientLike.eq_zero_iff.1 hx0
    by_cases hxK : x ∈ K
    · exact hFcrit 1 x hxK hcrit
    · have hFf : F 1 =ᶠ[𝓝 x] f :=
        Filter.mem_of_superset (hK.isClosed.isOpen_compl.mem_nhds hxK) fun y hy ↦ hFK 1 y hy
      exact h0 x hx (hW.isGradientLike.eq_zero_iff.2 (hFf.mem_criticalPoints_iff.1 hcrit))

end IsWeinsteinStructure

end SymplecticGeometry

end
