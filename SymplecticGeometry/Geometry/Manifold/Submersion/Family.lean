/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import TauCeti.Analysis.Normed.Operator.Surjective
import TauCeti.Geometry.Manifold.ContMDiff.MFDeriv
import SymplecticGeometry.Topology.FiberBundle.Basic

/-!
# Stability of surjective differentials in `C¹` families

For a target manifold modelled on a finite-dimensional space over a complete field, surjectivity
of the differential in the source direction persists near a point where a family of maps is
jointly `C¹` (`ContMDiffAt.eventually_surjective_mfderiv`). The source model space may be
infinite-dimensional, and the parameter ranges over a manifold.

In tangent coordinates the differentials form a map into a space of continuous linear maps that
is continuous at the point (Tau Ceti's `ContMDiffAt.mfderiv_right`), they differ from the
differentials by linear equivalences, and surjectivity onto a finite-dimensional space is an
open condition (Tau Ceti's `TauCeti.isOpen_setOf_surjective`). The proof adapts Tau Ceti's
`ContMDiffAt.eventually_injective_mfderiv` from injective to surjective differentials.

The same argument shows, for a family of maps out of a vector space, that spanning by the range
of the differential composed with a fixed continuous linear map, together with the line of a
tangent vector that varies continuously, persists
(`ContMDiffAt.eventually_range_mfderiv_comp_sup_span_eq_top`): in tangent coordinates it is the
surjectivity of a continuous family of linear maps out of a product. This is the manifold
counterpart of the openness in Tau Ceti's
`TauCeti.isOpen_setOf_range_fderiv_perturbedFlow_comp_sup_span_eq_top`, whose proof it follows.
-/

public section

open Bundle Filter Function Set
open scoped ContDiff Manifold Topology

variable
  {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [FiniteDimensional 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners 𝕜 E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N]
  {EP : Type*} [NormedAddCommGroup EP] [NormedSpace 𝕜 EP]
  {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners 𝕜 EP HP}
  {P : Type*} [TopologicalSpace P] [ChartedSpace HP P] [IsManifold IP 1 P]
  {F : P → M → N} {t₀ : P} {x : M} {n : ℕ∞ω}

/-- For a target with finite-dimensional model space, surjectivity of the differential in the
source direction persists near a point where the family is jointly `Cⁿ`, with `1 ≤ n`. -/
theorem ContMDiffAt.eventually_surjective_mfderiv
    (hF : ContMDiffAt (IP.prod I) J n (uncurry F) (t₀, x)) (hn : 1 ≤ n)
    (hsurj : Surjective (mfderiv I J (F t₀) x)) :
    ∀ᶠ p : P × M in 𝓝 (t₀, x), Surjective (mfderiv I J (F p.1) p.2) := by
  let A := inTangentCoordinates I J (fun p : P × M ↦ p.2) (uncurry F)
    (fun p ↦ mfderiv I J (F p.1) p.2) (t₀, x)
  have hA : ContinuousAt A (t₀, x) :=
    (hF.mfderiv_right (m := 0) (by simpa using hn)).continuousAt
  have hcoord (p : P × M)
      (hx : p.2 ∈ (trivializationAt E (TangentSpace I) x).baseSet)
      (hy : F p.1 p.2 ∈ (trivializationAt E' (TangentSpace J) (F t₀ x)).baseSet) :
      Surjective (A p) ↔ Surjective (mfderiv I J (F p.1) p.2) := by
    dsimp only [A, inTangentCoordinates, uncurry]
    rw [ContinuousLinearMap.inCoordinates_eq hx hy]
    simp only [ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe,
      EquivLike.comp_surjective, EquivLike.surjective_comp]
  have hA0 : Surjective (A (t₀, x)) :=
    (hcoord (t₀, x) (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x)
      (FiberBundle.mem_baseSet_trivializationAt E' (TangentSpace J) (F t₀ x))).mpr hsurj
  have hAn := hA.preimage_mem_nhds (TauCeti.isOpen_setOf_surjective.mem_nhds hA0)
  have hxn := (continuousAt_snd (p := (t₀, x))).eventually_mem_baseSet_trivializationAt E
    (TangentSpace I)
  have hyn := hF.continuousAt.eventually_mem_baseSet_trivializationAt E' (TangentSpace J)
  filter_upwards [hAn, hxn, hyn] with p hp hx hy
  exact (hcoord p hx hy).mp hp

/-- Let `F` be a family of maps from a normed space `E` into a manifold with finite-dimensional
model space, jointly `Cⁿ` at `(t₀, x₀)` with `1 ≤ n`, let `L : V →L[𝕜] E` be a continuous linear
map, and let `v p` be a tangent vector at `F p.1 p.2` that depends continuously on `p` at
`(t₀, x₀)` as a point of the tangent bundle. If the range of `mfderiv (F t₀) x₀ ∘L L` and the
line of `v (t₀, x₀)` together span the tangent space at `F t₀ x₀`, then the same holds at every
`p` near `(t₀, x₀)`. -/
theorem ContMDiffAt.eventually_range_mfderiv_comp_sup_span_eq_top {F : P → E → N} {x₀ : E}
    (hF : ContMDiffAt (IP.prod 𝓘(𝕜, E)) J n (uncurry F) (t₀, x₀)) (hn : 1 ≤ n)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V] (L : V →L[𝕜] E)
    {v : (p : P × E) → TangentSpace J (F p.1 p.2)}
    (hv : ContinuousAt (fun p ↦ (⟨F p.1 p.2, v p⟩ : TangentBundle J N)) (t₀, x₀))
    (hspan : LinearMap.range (mfderiv 𝓘(𝕜, E) J (F t₀) x₀ ∘L L).toLinearMap ⊔
      (𝕜 ∙ v (t₀, x₀)) = ⊤) :
    ∀ᶠ p : P × E in 𝓝 (t₀, x₀),
      LinearMap.range (mfderiv 𝓘(𝕜, E) J (F p.1) p.2 ∘L L).toLinearMap ⊔ (𝕜 ∙ v p) = ⊤ := by
  let τ := trivializationAt E' (TangentSpace J) (F t₀ x₀)
  let A := inTangentCoordinates 𝓘(𝕜, E) J (fun p : P × E ↦ p.2) (uncurry F)
    (fun p ↦ mfderiv 𝓘(𝕜, E) J (F p.1) p.2) (t₀, x₀)
  -- The differential composed with `L` and the vector `v`, both read in the trivialization `τ`.
  let B : P × E → (V × 𝕜) →L[𝕜] E' := fun p ↦
    (A p ∘L L).coprod (ContinuousLinearMap.toSpanSingleton 𝕜 (τ ⟨F p.1 p.2, v p⟩).2)
  have hB : ContinuousAt B (t₀, x₀) := by
    have hA : ContinuousAt A (t₀, x₀) :=
      (hF.mfderiv_right (m := 0) (by simpa using hn)).continuousAt
    have hτ : ContinuousAt (fun p : P × E ↦ (τ ⟨F p.1 p.2, v p⟩).2) (t₀, x₀) :=
      ((FiberBundle.continuousAt_totalSpace E' _).1 hv).2
    exact (ContinuousLinearMap.coprodEquivL (S := 𝕜)).continuous.continuousAt.comp
      ((hA.clm_comp continuousAt_const).prodMk
        ((ContinuousLinearMap.toSpanSingletonCLE (𝕜 := 𝕜) (E := E')).continuous.continuousAt.comp
          hτ))
  have hcoord (p : P × E) (hy : F p.1 p.2 ∈ τ.baseSet) :
      Surjective (B p) ↔
        LinearMap.range (mfderiv 𝓘(𝕜, E) J (F p.1) p.2 ∘L L).toLinearMap ⊔ (𝕜 ∙ v p) = ⊤ := by
    have hA : A p = (τ.continuousLinearEquivAt 𝕜 (F p.1 p.2) hy : _ →L[𝕜] E') ∘L
        mfderiv 𝓘(𝕜, E) J (F p.1) p.2 := by
      dsimp only [A, inTangentCoordinates, uncurry]
      have hx : p.2 ∈ (trivializationAt E (TangentSpace 𝓘(𝕜, E)) x₀).baseSet := by simp
      rw [ContinuousLinearMap.inCoordinates_eq hx hy,
        Trivialization.symm_continuousLinearEquivAt_eq', TangentBundle.symmL_model_space]
      exact congrArg (_ ∘L ·) (ContinuousLinearMap.comp_id _)
    have hB' : B p = (τ.continuousLinearEquivAt 𝕜 (F p.1 p.2) hy : _ →L[𝕜] E') ∘L
        (mfderiv 𝓘(𝕜, E) J (F p.1) p.2 ∘L L).coprod
          (ContinuousLinearMap.toSpanSingleton 𝕜 (v p)) := by
      ext w
      · simp only [B, hA, ContinuousLinearMap.coprod_comp_inl, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.inl_apply, ContinuousLinearMap.coprod_apply,
          ContinuousLinearMap.toSpanSingleton_apply, zero_smul, add_zero,
          ContinuousLinearEquiv.coe_coe, Trivialization.continuousLinearEquivAt_apply]
        -- The tangent space at `F p.1 p.2` is `E'` only by definition, so the composite is not
        -- rewritten by `comp_apply`; it is matched with the trivialization by `congrFun`.
        exact congrFun (τ.continuousLinearEquivAt_apply 𝕜 _ hy) _
      · simp [B]
    rw [hB', ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe,
      EquivLike.comp_surjective]
    -- The lemma needs a normed group, which `TangentSpace J (F p.1 p.2)` is as `E'`.
    exact ContinuousLinearMap.surjective_coprod_toSpanSingleton_iff (F := E') _ _
  have hy₀ : F t₀ x₀ ∈ τ.baseSet := FiberBundle.mem_baseSet_trivializationAt E' _ _
  have hBn := hB.preimage_mem_nhds
    (TauCeti.isOpen_setOf_surjective.mem_nhds ((hcoord (t₀, x₀) hy₀).2 hspan))
  have hyn := hF.continuousAt.eventually_mem_baseSet_trivializationAt E' (TangentSpace J)
  filter_upwards [hBn, hyn] with p hp hy
  exact (hcoord p hy).1 hp

end
