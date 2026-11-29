/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Homotopy
public import TauCeti.Geometry.Symplectic.Manifold.TwoForm
import SymplecticGeometry.Geometry.Diffeomorphism.Diffeotopy.Support
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Pullback.Smooth
import SymplecticGeometry.Geometry.Manifold.SmoothIsotopy.NearFixedPoint
import SymplecticGeometry.Geometry.Manifold.VectorField.Pullback
import SymplecticGeometry.Geometry.Manifold.Morse.Linearization
import SymplecticGeometry.Geometry.Manifold.VectorField.Chart
import SymplecticGeometry.Geometry.Symplectic.Liouville.Chart
import SymplecticGeometry.Geometry.Symplectic.Weinstein.Handle.Homotopy.Function
import SymplecticGeometry.Geometry.Symplectic.Weinstein.Handle.Homotopy.LiouvilleField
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

## One piece of a path of linear fields

Let `e` be a chart of the maximal atlas at `p` in which, near `p`, the form `ω` is a constant
linear symplectic form `ω₀` and `f` is the quadratic model `f p + R (z - e p) (z - e p) / 2`. Let
`A` be a linear Liouville field of `ω₀` of which `R` is a Lyapunov form, and `Q` another
Lyapunov form of `A`. Then a Weinstein homotopy with the form fixed, supported in a compact
subset of `U`, ends with the field `z ↦ A (z - e p)` and the function
`f p + Q (z - e p) (z - e p) / 2` near `p`, read in `e`
(`IsWeinsteinStructure.exists_isWeinsteinHomotopy_mpullback_eventuallyEq_apply_sub`).
It is one piece of the path of linear fields in the proof of Proposition 12.12 of
[CieliebakEliashberg2012]; the field the structure has near `p` at the start plays no role.

On a small open `V ∋ p`, the field that reads as `z ↦ A (z - e p)` is a smooth Liouville field of
`ω` (`TauCeti.SymplecticForm.contMDiff_and_isLiouvilleVectorField_mpullback_apply_sub`),
gradient-like for `f` near `p` since `R` is a Lyapunov form of `A`
(`SymplecticGeometry.isGradientLikeAt_add_apply_sub_apply_sub_div_two_of_mpullback_eventuallyEq`).
So `SymplecticGeometry.IsWeinsteinStructure.exists_isWeinsteinHomotopy_field_eq_nhds` moves the
field to it with `f` fixed, and then
`SymplecticGeometry.IsWeinsteinStructure.exists_isWeinsteinHomotopy_function_eq_nhds` moves the
function to the model of `Q` with that field fixed. The two are glued at the barriers of `f`
(`SymplecticGeometry.IsWeinsteinHomotopy.trans_of_isRegularValue`). Every field along the way is
gradient-like for `f`, so its zeros in `U` are the critical points of `f` there, that is `p`.

## Main results

* `SymplecticGeometry.IsWeinsteinStructure.exists_isWeinsteinHomotopy_eq_nhds_of_mpullback`: a
  Weinstein homotopy, supported near `p`, from a Weinstein structure to its pull-back along an
  orientation-preserving local diffeomorphism fixing `p`, near `p`.
* `IsWeinsteinStructure.exists_isWeinsteinHomotopy_mpullback_eventuallyEq_apply_sub`:
  one piece of a path of linear fields near a critical point, the field first and then the
  function.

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

/-- **Moving the linear model near a critical point by one piece, field then function.** Let
`(ω, X, f)` be a Weinstein structure on a Hausdorff manifold, `U` an open set in which `p` is the
only critical point of `f`, and `e` a chart of the maximal atlas at `p` in which, near `p`, the
form `ω` reads as the constant form `ω₀` of a linear symplectic form and `f` as
`f p + R (z - e p) (z - e p) / 2`, for a symmetric bilinear form `R`. Let `A` be a linear
Liouville field of `ω₀` (`ω₀ (A u) v + ω₀ u (A v) = ω₀ u v`) with `c * ‖v‖ ^ 2 ≤ R v (A v)`, and
`Q` a symmetric bilinear form with `c' * ‖v‖ ^ 2 ≤ Q v (A v)`, for some `c, c' > 0`. Then for
every `ε > 0` there are a compact `K ⊆ U` and a Weinstein homotopy `(ω, X t, f t)` with the form
fixed such that

* it starts at `(X, f)` and equals it at every time outside `K`;
* `p` is the only zero of each `X t` in `U`, and the only critical point of `f 1` in `U`;
* near `p`, `X 1` reads in `e` as `z ↦ A (z - e p)`, and `f 1` as
  `f p + Q (z - e p) (z - e p) / 2`;
* every `f t` maps `K` into `(f p - ε, f p + ε)`, and every regular value of `f` outside that
  interval is a regular value of every `f t`. -/
theorem exists_isWeinsteinHomotopy_mpullback_eventuallyEq_apply_sub [T2Space M]
    (hW : IsWeinsteinStructure ω X f) {U : TopologicalSpace.Opens M} {p : M} (hp : p ∈ U)
    (hcrit : ∀ x ∈ U, x ∈ criticalPoints 𝓘(ℝ, E) f → x = p) {e : OpenPartialHomeomorph M E}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) (⊤ : ℕ∞) M) (hpe : p ∈ e.source)
    {ω₀ : SymplecticForm E}
    (hω : ∀ᶠ x in 𝓝 p, mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm ω.val (e x) = ω₀.constSmooth.val (e x))
    {R : E →L[ℝ] E →L[ℝ] ℝ} (hR : ∀ u v, R u v = R v u)
    (hf : ∀ᶠ x in 𝓝 p, f x = f p + R (e x - e p) (e x - e p) / 2) {A : E →L[ℝ] E}
    (hA : ∀ u v, ω₀ (A u) v + ω₀ u (A v) = ω₀ u v) {c : ℝ} (hc : 0 < c)
    (hcR : ∀ v, c * ‖v‖ ^ 2 ≤ R v (A v)) {Q : E →L[ℝ] E →L[ℝ] ℝ} (hQ : ∀ u v, Q u v = Q v u)
    {c' : ℝ} (hc' : 0 < c') (hcQ : ∀ v, c' * ‖v‖ ^ 2 ≤ Q v (A v)) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : Set M, IsCompact K ∧ K ⊆ U ∧
      ∃ (Xt : unitInterval → (x : M) → TangentSpace 𝓘(ℝ, E) x) (ft : unitInterval → M → ℝ),
        IsWeinsteinHomotopy (fun _ ↦ ω) Xt ft ∧ Xt 0 = X ∧ ft 0 = f ∧
        (∀ t, ∀ x ∉ K, Xt t x = X x ∧ ft t x = f x) ∧
        (∀ t, ∀ x ∈ U, Xt t x = 0 → x = p) ∧
        (∀ x ∈ U, x ∈ criticalPoints 𝓘(ℝ, E) (ft 1) → x = p) ∧
        VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm (Xt 1) =ᶠ[𝓝 (e p)]
          (fun z ↦ A (z - e p)) ∧
        (∀ᶠ x in 𝓝 p, ft 1 x = f p + Q (e x - e p) (e x - e p) / 2) ∧
        (∀ t, ft t '' K ⊆ Ioo (f p - ε) (f p + ε)) ∧
        ∀ c, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f c → c ∉ Ioo (f p - ε) (f p + ε) →
          ∀ t, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (ft t) c := by
  classical
  have : SigmaCompactSpace M := hW.isProperMap.sigmaCompactSpace
  have hfc := hW.isGeneralizedMorse.contMDiff
  -- An open `V ∋ p` in `U ∩ e.source`, where `f` takes values near `f p` and has its model form.
  obtain ⟨W, hWs, hWo, hpW⟩ := mem_nhds_iff.1 (hω.and hf)
  set V : TopologicalSpace.Opens M :=
    ⟨U ∩ e.source ∩ f ⁻¹' Ioo (f p - ε) (f p + ε) ∩ W,
      ((U.isOpen.inter e.open_source).inter (isOpen_Ioo.preimage hfc.continuous)).inter hWo⟩
  have hpV : p ∈ V := ⟨⟨⟨hp, hpe⟩, by simp [hε]⟩, hpW⟩
  have hVU : (V : Set M) ⊆ U := fun x hx ↦ hx.1.1.1
  have hVe : (V : Set M) ⊆ e.source := fun x hx ↦ hx.1.1.2
  have hVf : (V : Set M) ⊆ f ⁻¹' Ioo (f p - ε) (f p + ε) := fun x hx ↦ hx.1.2
  have hVW : (V : Set M) ⊆ W := fun x hx ↦ hx.2
  -- The linear field `z ↦ A (z - e p)`, read on `V` through `e`, and extended by `0`.
  set Z : (z : E) → TangentSpace 𝓘(ℝ, E) z := fun z ↦ A (z - e p)
  set X' := VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) (fun x : V ↦ e x) Z
  obtain ⟨hX's, hX'ω⟩ := ω₀.contMDiff_and_isLiouvilleVectorField_mpullback_apply_sub he hVe
    (fun x hx ↦ (hWs (hVW hx)).1) hA (e p)
  set Y' : (x : M) → TangentSpace 𝓘(ℝ, E) x := fun x ↦ if hx : x ∈ V then X' ⟨x, hx⟩ else 0
  have hY'X' (x : M) (hx : x ∈ V) : Y' x = X' ⟨x, hx⟩ := by
    simp only [Y', hx, ↓reduceDIte]
    -- The two proofs of `x ∈ V` agree by proof irrelevance.
    rfl
  have he₁ := IsManifold.maximalAtlas_subset_of_le (m := 1) (by simp) he
  -- `Y'` reads in `e` as `Z` near `e p`.
  have hY'e : VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm Y' =ᶠ[𝓝 (e p)] Z := by
    have hV' : ∀ᶠ z in 𝓝 (e p), e.symm z ∈ V := by
      have := e.continuousAt_symm (e.map_source hpe)
      rw [ContinuousAt, e.left_inv hpe] at this
      exact this (V.isOpen.mem_nhds hpV)
    filter_upwards [hV', e.open_target.mem_nhds (e.map_source hpe)] with z hz hzt
    have hΦ : IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E) (⊤ : ℕ∞) (fun x : V ↦ e x) ⟨_, hz⟩ :=
      (TauCeti.isLocalDiffeomorph_subtype_val _).comp
        (hg := e.isLocalDiffeomorphAt_of_mem_maximalAtlas he (hVe hz))
    have h := hΦ.mfderiv_apply_mpullback (by simp) Z
    rw [e.right_inv hzt] at h
    rw [VectorField.mpullback_symm_apply_eq_mvfderiv_of_mem_maximalAtlas Y' he₁ hzt,
      mvfderiv_apply_eq_mfderiv_apply, hY'X' _ hz]
    exact (TauCeti.Manifold.mfderiv_comp_subtype_val_apply (U := V) (f := e) _).symm.trans h
  -- A field that reads as `Z` near `e p` is gradient-like near `p` for every quadratic model
  -- whose form is a Lyapunov form of `A`.
  have hgl (B : E →L[ℝ] E →L[ℝ] ℝ) (hB : ∀ u v, B u v = B v u) {b : ℝ} (hb : 0 < b)
      (hbB : ∀ v, b * ‖v‖ ^ 2 ≤ B v (A v)) {Y : (x : M) → TangentSpace 𝓘(ℝ, E) x}
      (hY : VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm Y =ᶠ[𝓝 (e p)] Z) :
      IsGradientLikeAt (fun x ↦ f p + B (e x - e p) (e x - e p) / 2) Y p :=
    isGradientLikeAt_add_apply_sub_apply_sub_div_two_of_mpullback_eventuallyEq he hpe hB hY hb
      hbB (f p)
  have hY'f : IsGradientLikeAt f Y' p :=
    (hgl R hR hc hcR hY'e).congr_of_eventuallyEq hf
  -- `p` is a critical point of `f`, a zero of `Y'`.
  have hpc : p ∈ criticalPoints 𝓘(ℝ, E) f := by
    refine hY'f.eq_zero_iff.1 ?_
    rw [hY'X' p hpV]
    simp only [X']
    rw [VectorField.mpullback_apply]
    simp only [Z, sub_self, map_zero]
    exact map_zero _
  -- Step 1: the field, with `f` fixed.
  obtain ⟨Y, hYW, hY0, ⟨C, hC, hCV, hCX⟩, hY1⟩ :=
    hW.exists_isWeinsteinHomotopy_field_eq_nhds
      (hW.isGeneralizedMorse.isManifoldNondegenerateCriticalPoint_or_nonempty hpc) hpV hX's hX'ω
      hY'X' hY'f
  have hW1 : IsWeinsteinStructure ω (Y 1) f := hYW.isWeinsteinStructure 1
  have hY1e : VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm (Y 1) =ᶠ[𝓝 (e p)] Z := by
    refine EventuallyEq.trans ?_ hY'e
    have := e.continuousAt_symm (e.map_source hpe)
    rw [ContinuousAt, e.left_inv hpe] at this
    filter_upwards [this.eventually hY1.eventually_nhds] with z hz
    rw [VectorField.mpullback_apply, VectorField.mpullback_apply, hz.self_of_nhds]
  -- Step 2: the function, with the field `Y 1` fixed.
  set f' : M → ℝ := fun x ↦ f p + Q (e x - e p) (e x - e p) / 2
  have hf' : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) (⊤ : ℕ∞) f' V := by
    have hq : ContDiff ℝ (⊤ : ℕ∞) fun z : E ↦ f p + Q (z - e p) (z - e p) / 2 := by fun_prop
    exact (hq.contMDiff.comp_contMDiffOn
      ((contMDiffOn_of_mem_maximalAtlas he).of_le (by simp))).mono hVe
  obtain ⟨K, hK, hKV, -, F, hFW, hF0, hFK, hF1, hFim, -, hFreg⟩ :=
    hW1.exists_isWeinsteinHomotopy_function_eq_nhds hpc V.isOpen hpV hf'
      (hgl Q hQ hc' hcQ hY1e) (by simp [f']) hε
  -- Glue the two at the barriers of `f`.
  obtain ⟨hH, hHreg⟩ := hYW.trans_of_isRegularValue hFW rfl rfl hF0.symm hW.isGeneralizedMorse
    hW.isProperMap bddAbove_Ioo (fun c hc _ _ ↦ hc) hFreg
  -- Each time slice of the glued family is one of the first half or one of the second.
  have hsl (t : unitInterval) : ∃ s,
      (collaredConcat Y (fun _ ↦ Y 1) t = Y s ∧ collaredConcat (fun _ ↦ f) F t = f) ∨
        (collaredConcat Y (fun _ ↦ Y 1) t = Y 1 ∧ collaredConcat (fun _ ↦ f) F t = F s) := by
    simp only [collaredConcat_def]
    split_ifs
    exacts [⟨_, .inl ⟨rfl, rfl⟩⟩, ⟨_, .inr ⟨rfl, rfl⟩⟩]
  -- Every field of the family is gradient-like for `f`, so its zeros in `U` are `p`.
  have hzero (s : unitInterval) (x : M) (hx : x ∈ U) (h0 : Y s x = 0) : x = p :=
    hcrit x hx ((hYW.isWeinsteinStructure s).isGradientLike.eq_zero_iff.1 h0)
  refine ⟨C ∪ K, hC.union hK, union_subset (hCV.trans hVU) (hKV.trans hVU),
    collaredConcat Y (fun _ ↦ Y 1), collaredConcat (fun _ ↦ f) F, ?_,
    (collaredConcat_zero _ _).trans hY0, collaredConcat_zero _ _, fun t x hx ↦ ?_,
    fun t x hx h0 ↦ ?_, fun x hx hx' ↦ ?_, ?_, ?_, fun t ↦ ?_, hHreg⟩
  · simpa only [collaredConcat_const] using hH
  · obtain ⟨s, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hsl t <;> rw [h1, h2]
    · exact ⟨hCX s fun h ↦ hx (.inl h), rfl⟩
    · exact ⟨hCX 1 fun h ↦ hx (.inl h), hFK s x fun h ↦ hx (.inr h)⟩
  · obtain ⟨s, ⟨h1, -⟩ | ⟨h1, -⟩⟩ := hsl t <;> rw [h1] at h0
    exacts [hzero s x hx h0, hzero 1 x hx h0]
  · rw [collaredConcat_one] at hx'
    exact hzero 1 x hx ((hFW.isWeinsteinStructure 1).isGradientLike.eq_zero_iff.2 hx')
  · rw [collaredConcat_one]
    exact hY1e
  · rw [collaredConcat_one]
    exact hF1
  · rintro _ ⟨x, hx, rfl⟩
    have hxV : x ∈ V := hx.elim (fun h ↦ hCV h) fun h ↦ hKV h
    obtain ⟨s, ⟨-, h2⟩ | ⟨-, h2⟩⟩ := hsl t <;> rw [h2]
    · exact hVf hxV
    · by_cases hxK : x ∈ K
      · exact hFim s ⟨x, hxK, rfl⟩
      · rw [hFK s x hxK]
        exact hVf hxV

end IsWeinsteinStructure

end SymplecticGeometry

end
