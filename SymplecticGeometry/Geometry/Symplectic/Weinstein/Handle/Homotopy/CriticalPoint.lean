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

## Main results

* `SymplecticGeometry.IsWeinsteinStructure.exists_isWeinsteinHomotopy_eq_nhds_of_mpullback`: a
  Weinstein homotopy, supported near `p`, from a Weinstein structure to its pull-back along an
  orientation-preserving local diffeomorphism fixing `p`, near `p`.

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
  have hid0 : (Φ.timeSlice 0 : M → M) = id :=
    funext fun x ↦ by rw [Φ.timeSlice_apply, Φ.apply_zero, id]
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
    · refine (Φ.timeSlice 1).isInvertible_mfderiv (by simp) |>.injective ?_
      rw [Diffeomorph.mfderiv_apply_mpullback _ (by simp), hy.mfderiv_eq]
      -- `tangentSpaceCast` identifies the tangent spaces at the equal points `ψ y` and `Φ_1 y`.
      exact (congrArg (fun z ↦ tangentSpaceCast 𝓘(ℝ, E) z (Φ.timeSlice 1 y) (X z)) hψy).trans
        (congrArg (tangentSpaceCast 𝓘(ℝ, E) (ψ y) (Φ.timeSlice 1 y)) hyX.symm)
    · rw [Function.comp_apply, hψy, hyf]
  · exact fun c hc t ↦ ((Φ.timeSlice t).isRegularValue_comp_iff (by simp)).2 hc
  · rintro t _ ⟨x, hx, rfl⟩
    exact (hmaps t hKV (hKV hx)).2
  · intro h0 t x hx (hXt : VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) (Φ.timeSlice t) X x = 0)
    have hx' : Φ.timeSlice t x ∈ (U : Set M) := hmaps t (hKV.trans inter_subset_left) hx
    have h1 : X (Φ.timeSlice t x) = 0 := by
      rw [← Diffeomorph.mfderiv_apply_mpullback (Φ.timeSlice t) (by simp) X x, hXt, map_zero]
    exact (Φ.timeSlice t).injective
      ((h0 _ hx' h1).trans ((Φ.timeSlice_apply t p).trans (hΦp t)).symm)

end IsWeinsteinStructure

end SymplecticGeometry

end
