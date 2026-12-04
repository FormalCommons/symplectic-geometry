/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import SymplecticGeometry.Analysis.Complex.Pi
public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.Shape.Basic
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Basic
public import TauCeti.LinearAlgebra.TotallyReal.Basic

import SymplecticGeometry.Geometry.Manifold.Complex.TotallyReal.Basic
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.Chart
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.ComplexFrame
import SymplecticGeometry.Geometry.Manifold.Complex.TotallyReal.Stability
import SymplecticGeometry.Geometry.Manifold.LocalDiffeomorph.Basic
import SymplecticGeometry.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Analysis.Normed.Module.Complexification
import TauCeti.Geometry.Manifold.MFDeriv.Basic
import TauCeti.LinearAlgebra.FiniteDimensional.Extension

/-!
# A chart around a totally real disc, thickened to full dimension

Let `V` be a real manifold modelled on a complex space `E` of complex dimension `n`, with a smooth
almost complex structure `J`, and let `ι : F → V` be a smooth embedding of a finite-dimensional
real space whose tangent images are totally real for `J`. Given a linear injection
`L₀ : F → ℝⁿ`, this file builds a partial diffeomorphism `Ψ` from an open subset of `ℂⁿ`
(`Fin n → ℂ`) into `V` that sends the real point `L₀ x` to `ι x` and whose differential at those
points carries multiplication by `i` to `J`. Its restriction to the real points `ℝⁿ` is then a
maximal totally real embedding near the image of `L₀`, which is how Cieliebak and Eliashberg
thicken a totally real disc to a totally real submanifold of full dimension before making the
complex structure integrable near it.

The construction:

1. `F` is identified with `ℝᵏ`, `k = dim F`, by a linear isomorphism `e`. The complex frame
   along `ι ∘ e` of `SymplecticGeometry.exists_complexFrame_mfderiv` gives `J`-linear isomorphisms
   `A x : ℂᵏ × ℂᵐ → T_(ι (e x)) V`, `m = n - k`, extending the differential of `ι ∘ e` along the
   model disc `SymplecticGeometry.modelDisc k m`. That `k ≤ n` follows from the injectivity of
   the extension of `dι` along `J` (`SymplecticGeometry.complexExtensionOf_mfderiv_injective`).
2. The chart `SymplecticGeometry.exists_partialDiffeomorph_modelDisc` realizes these frames as the
   differential of a partial diffeomorphism `Φ₀` from `ℂᵏ × ℂᵐ` along the model disc.
3. A complex-linear isomorphism `T : ℂⁿ → ℂᵏ × ℂᵐ` sends the real point `L₀ (e x)` to the point
   `x` of the model disc
   (`SymplecticGeometry.exists_continuousLinearEquiv_piOfRealCLM_eq_modelDisc`): it is Tau Ceti's
   complexification `ContinuousLinearEquiv.complexify` of a real-linear isomorphism
   `ℝⁿ ≃ ℝᵏ × ℝᵐ` inverse to an extension of `L₀ ∘ e`, which Tau Ceti's
   `TauCeti.exists_linearEquiv_comp_eq_of_injective` provides. Then `Ψ = Φ₀ ∘ T`.
4. At the real points `L₀ x`, the differential of `Ψ` is `A (e⁻¹ x) ∘ T`, so it is bijective and
   carries multiplication by `i` to `J`. The library's lemma in the namespace
   `TauCeti.ContMDiffAlmostComplexStructure`
   `exists_isOpen_isMaximalTotallyReal_range_mfderiv_comp_piOfRealCLM`
   then makes the restriction of `Ψ` to the real points maximal totally real on an open
   neighbourhood of the image of `L₀`.

## Main results

* `SymplecticGeometry.exists_continuousLinearEquiv_piOfRealCLM_eq_modelDisc`: complex coordinates
  on `ℂⁿ` in which the real points of an injective `L : ℝᵏ → ℝⁿ` are the model disc.
* `SymplecticGeometry.exists_partialDiffeomorph_piOfRealCLM_of_isTotallyReal`: the chart around a
  totally real embedding, thickened to full dimension.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Proposition 5.55 and its proof, and Chapter 8.
-/

public section

noncomputable section

open Manifold Set Function Module
open scoped ContDiff Topology

namespace SymplecticGeometry

open TauCeti ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {V : Type*} [TopologicalSpace V] [ChartedSpace E V] [IsManifold 𝓘(ℝ, E) ∞ V] [T2Space V]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Complex coordinates in which a real subspace is the model disc.** For an injective linear
map `L : ℝᵏ → ℝⁿ`, there is a complex-linear isomorphism `T : ℂⁿ ≃ ℂᵏ × ℂⁿ⁻ᵏ` that sends each
real point `L a` to the point `modelDisc k (n - k) a` of the model disc. -/
theorem exists_continuousLinearEquiv_piOfRealCLM_eq_modelDisc {k n : ℕ} (hkn : k ≤ n)
    {L : EuclideanSpace ℝ (Fin k) →L[ℝ] Fin n → ℝ} (hL : Injective L) :
    ∃ T : (Fin n → ℂ) ≃L[ℂ] EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin (n - k)),
      ∀ a, T (Complex.piOfRealCLM (Fin n) (L a)) = modelDisc k (n - k) a := by
  -- A real isomorphism `ℝᵏ × ℝⁿ⁻ᵏ ≃ ℝⁿ` extending `L`.
  let e₀ : (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k))) ≃ₗ[ℝ] (Fin n → ℝ) :=
    LinearEquiv.ofFinrankEq _ _ (by simp; omega)
  obtain ⟨e, he⟩ := exists_linearEquiv_comp_eq_of_injective
    (f₁ := e₀.toLinearMap ∘ₗ LinearMap.inl ℝ _ _) (f₂ := L.toLinearMap)
    (e₀.injective.comp LinearMap.inl_injective) hL
  have hP (a : EuclideanSpace ℝ (Fin k)) : (e₀.trans e) (a, 0) = L a := by
    simpa using LinearMap.congr_fun he a
  -- Its inverse, read on `ℝ^(k ⊕ (n - k))`, complexified.
  let R : (Fin n → ℝ) ≃L[ℝ] (Fin k ⊕ Fin (n - k) → ℝ) :=
    ((e₀.trans e).symm.trans (EuclideanSpace.sumEquivProd.symm.trans
      (EuclideanSpace.equiv _ ℝ)).toLinearEquiv).toContinuousLinearEquiv
  have hR (a : EuclideanSpace ℝ (Fin k)) :
      R (L a) = EuclideanSpace.equiv _ ℝ (EuclideanSpace.sumEquivProd.symm (a, 0)) := by
    simp only [R, LinearEquiv.coe_toContinuousLinearEquiv', LinearEquiv.trans_apply]
    rw [← hP, LinearEquiv.symm_apply_apply, ContinuousLinearEquiv.coe_toLinearEquiv,
      ContinuousLinearEquiv.trans_apply]
  refine ⟨(Complexification.equivPi _).symm.trans (R.complexify.trans
    ((Complexification.equivPi _).trans
      ((EuclideanSpace.equiv _ ℂ).symm.trans EuclideanSpace.sumEquivProd))), fun a ↦ ?_⟩
  ext j <;> simp [modelDisc_apply, hR, ← Pi.zero_def, Complex.ext_iff]

omit [FiniteDimensional ℝ F] in
/-- Steps 1 and 2 of `exists_partialDiffeomorph_piOfRealCLM_of_isTotallyReal`: for a linear
isomorphism `e : ℝᵏ ≃ F`, `k ≤ n`, and there is a chart `Φ₀` from `ℂᵏ × ℂⁿ⁻ᵏ` with target in `O`
that sends the point `modelDisc a` of the model disc to `ι (e a)` and whose differential there is
bijective and carries multiplication by `i` to `J`. -/
private theorem exists_partialDiffeomorph_modelDisc_comp
    (J : SmoothAlmostComplexStructure 𝓘(ℝ, E) V) {n : ℕ} (hn : finrank ℂ E = n)
    {ι : F → V} (hι : IsSmoothEmbedding 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ ι)
    (hιJ : ∀ x, IsTotallyReal (J.toEndomorphism (ι x)).toLinearMap
      (LinearMap.range (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι x).toLinearMap))
    {k : ℕ} (e : EuclideanSpace ℝ (Fin k) ≃L[ℝ] F) {O : Set V} (hO : IsOpen O)
    (hιO : range ι ⊆ O) :
    k ≤ n ∧ ∃ Φ₀ : PartialDiffeomorph
        𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin (n - k))) 𝓘(ℝ, E)
        (EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin (n - k))) V ∞,
      range (modelDisc k (n - k)) ⊆ Φ₀.source ∧ Φ₀.target ⊆ O ∧
      (∀ a, Φ₀ (modelDisc k (n - k) a) = ι (e a)) ∧
      (∀ a, Bijective (mfderiv 𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin (n - k)))
        𝓘(ℝ, E) Φ₀ (modelDisc k (n - k) a))) ∧
      ∀ a (v : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin (n - k))),
        mfderiv 𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin (n - k))) 𝓘(ℝ, E) Φ₀
          (modelDisc k (n - k) a) (Complex.I • v) =
        J.toEndomorphism (ι (e a)) (mfderiv 𝓘(ℝ, EuclideanSpace ℂ (Fin k) ×
          EuclideanSpace ℂ (Fin (n - k))) 𝓘(ℝ, E) Φ₀ (modelDisc k (n - k) a) v) := by
  -- Step 1: the disc read on `ℝᵏ`, and its complex frame.
  have hιs : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ ι := hι.contMDiff
  have hιes : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, E) ∞ (ι ∘ e) :=
    hιs.comp e.contDiff.contMDiff
  have hinj (a : EuclideanSpace ℝ (Fin k)) :
      Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, E) (ι ∘ e) a) :=
    injective_mfderiv_comp (hι.isImmersion.mfderiv_injective (by simp) (e a))
      (by rw [e.mfderiv_eq]; exact e.injective)
  have hR (a : EuclideanSpace ℝ (Fin k)) : IsTotallyReal (J.toEndomorphism ((ι ∘ e) a)).toLinearMap
      (LinearMap.range (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, E) (ι ∘ e) a).toLinearMap) :=
    (hιJ (e a)).range_mfderiv_comp ((hιs (e a)).mdifferentiableAt (by simp)) e.mdifferentiableAt
  have hkn : k ≤ n := by
    have h := LinearMap.finrank_le_finrank_of_injective
      (complexExtensionOf_mfderiv_injective J (hinj 0) (hR 0))
    rw [finrank_real_of_complex, finrank_real_of_complex, hn] at h
    simpa using h
  obtain ⟨A, hA, hAinv, hAI, hAι⟩ := exists_complexFrame_mfderiv J (m := n - k)
    (hιes.isImmersion_of_injective_mfderiv (by simp) hinj) hR (by omega)
  -- Step 2: the chart along the model disc, with differential `A a` at `modelDisc a`.
  obtain ⟨Φ₀, hsrc, htgt, hval, hdΦ⟩ := exists_partialDiffeomorph_modelDisc hιes
    (hι.isEmbedding.isInducing.comp e.toHomeomorph.isInducing) hA hAinv hAι hO
    ((range_comp_subset_range _ _).trans hιO)
  refine ⟨hkn, Φ₀, hsrc, htgt, hval, fun a ↦ ?_, fun a v ↦ ?_⟩
  · rw [hdΦ]
    exact (hAinv a).bijective
  · rw [hdΦ]
    exact hAI a v

/-- **A chart around a totally real disc, thickened to full dimension.** Let `V` be a real
manifold modelled on a finite-dimensional complex space `E` with `dim_ℂ E = n`, `J` a smooth
almost complex structure on `V`, `ι : F → V` a smooth embedding of a finite-dimensional real space
whose tangent images are totally real for `J`, and `L₀ : F → ℝⁿ` an injective linear map. Then,
there is a smooth partial diffeomorphism `Ψ` from `ℂⁿ` to `V` whose target contains the image of
`ι` and lies in a given open neighbourhood `O` of it, such that, writing `re y = (y i : ℂ)ᵢ`:
* the real points `re (L₀ x)` lie in the source of `Ψ`, and `Ψ (re (L₀ x)) = ι x`;
* at these points the differential of `Ψ` carries multiplication by `i` to `J`;
* on an open neighbourhood `U` of the image of `L₀` in `ℝⁿ`, `re` maps into the source of `Ψ`
  and the tangent images of `Ψ ∘ re` are maximal totally real for `J`. -/
theorem exists_partialDiffeomorph_piOfRealCLM_of_isTotallyReal
    (J : SmoothAlmostComplexStructure 𝓘(ℝ, E) V) {n : ℕ} (hn : finrank ℂ E = n)
    {ι : F → V} (hι : IsSmoothEmbedding 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ ι)
    (hιJ : ∀ x, IsTotallyReal (J.toEndomorphism (ι x)).toLinearMap
      (LinearMap.range (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι x).toLinearMap))
    {L₀ : F →L[ℝ] Fin n → ℝ} (hL₀ : Injective L₀)
    {O : Set V} (hO : IsOpen O) (hιO : range ι ⊆ O) :
    ∃ Ψ : PartialDiffeomorph 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, E) (Fin n → ℂ) V ∞,
      range ι ⊆ Ψ.target ∧ Ψ.target ⊆ O ∧ (∀ x, Complex.piOfRealCLM (Fin n) (L₀ x) ∈ Ψ.source) ∧
      (∀ x, Ψ (Complex.piOfRealCLM (Fin n) (L₀ x)) = ι x) ∧
      (∀ x (v : Fin n → ℂ), mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, E) Ψ (Complex.piOfRealCLM (Fin n) (L₀ x))
          (Complex.I • v) =
        J.toEndomorphism (ι x)
          (mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, E) Ψ (Complex.piOfRealCLM (Fin n) (L₀ x)) v)) ∧
      ∃ U : Set (Fin n → ℝ), IsOpen U ∧ range L₀ ⊆ U ∧
        ∀ y ∈ U, Complex.piOfRealCLM (Fin n) y ∈ Ψ.source ∧
          IsMaximalTotallyReal (J.toEndomorphism (Ψ (Complex.piOfRealCLM (Fin n) y))).toLinearMap
            (LinearMap.range (mfderiv 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, E)
              (Ψ ∘ Complex.piOfRealCLM (Fin n)) y).toLinearMap) := by
  set re := Complex.piOfRealCLM (Fin n)
  -- Steps 1 and 2: `F` read as `ℝᵏ`, and the chart `Φ₀` along the model disc.
  set k := finrank ℝ F
  let e : EuclideanSpace ℝ (Fin k) ≃L[ℝ] F := ContinuousLinearEquiv.ofFinrankEq (by simp [k])
  obtain ⟨hkn, Φ₀, hsrc, htgt, hval, hΦD, hΦJ⟩ :=
    exists_partialDiffeomorph_modelDisc_comp J hn hι hιJ e hO hιO
  -- Step 3: complex coordinates on `ℂⁿ` in which `L₀ ∘ e` is the model disc, and `Ψ = Φ₀ ∘ T`.
  obtain ⟨T, hTre⟩ := exists_continuousLinearEquiv_piOfRealCLM_eq_modelDisc hkn
    (L := L₀.comp (e : EuclideanSpace ℝ (Fin k) →L[ℝ] F)) (hL₀.comp e.injective)
  let TR : (Fin n → ℂ) ≃L[ℝ] EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin (n - k)) :=
    (T.toLinearEquiv.restrictScalars ℝ).toContinuousLinearEquiv
  have hTR (v : Fin n → ℂ) : TR v = T v := by simp [TR]
  have hTre' (x : F) : TR (re (L₀ x)) = modelDisc k (n - k) (e.symm x) := by
    have h := hTre (e.symm x)
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, e.apply_symm_apply] at h
    rw [hTR, h]
  let Ψ := TR.toPartialDiffeomorph.trans Φ₀
  have hΨ : ⇑Ψ = Φ₀ ∘ TR := by
    rw [PartialDiffeomorph.coe_trans, ContinuousLinearEquiv.coe_toPartialDiffeomorph]
  have hTsrc (x : F) : TR (re (L₀ x)) ∈ Φ₀.source := hTre' x ▸ hsrc (mem_range_self _)
  have hsrcre (x : F) : re (L₀ x) ∈ Ψ.source := by
    rw [PartialDiffeomorph.trans_source]
    exact ⟨by simp, by simpa using hTsrc x⟩
  have hΨre (x : F) : Ψ (re (L₀ x)) = ι x := by
    rw [hΨ, Function.comp_apply, hTre', hval, e.apply_symm_apply]
  -- Step 4: the differential of `Ψ` at the real point `L₀ x` is that of `Φ₀` after `T`.
  let TL : (Fin n → ℂ) →L[ℝ] EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin (n - k)) := TR
  have hdΨ (x : F) : mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, E) Ψ (re (L₀ x)) =
      (mfderiv 𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin (n - k))) 𝓘(ℝ, E) Φ₀
        (TR (re (L₀ x)))).comp TL := by
    have h := mfderiv_comp_continuousLinearMap TL
      ((Φ₀.contMDiffAt (hTsrc x)).mdifferentiableAt (by simp)) (v := re (L₀ x))
    rwa [ContinuousLinearEquiv.coe_coe, ← hΨ] at h
  have hdre (x : F) (v : Fin n → ℂ) :
      mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, E) Ψ (re (L₀ x)) v =
        mfderiv 𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin (n - k))) 𝓘(ℝ, E) Φ₀
          (modelDisc k (n - k) (e.symm x)) (T v) := by
    rw [hdΨ, ← hTR v]
    -- `(D ∘L TL) v` is `D (TR v)`, but the tangent spaces at two ways of writing the same point
    -- in its type block `comp_apply`; `exact` matches them by unfolding.
    exact congrArg (fun p ↦ mfderiv 𝓘(ℝ, EuclideanSpace ℂ (Fin k) ×
      EuclideanSpace ℂ (Fin (n - k))) 𝓘(ℝ, E) Φ₀ p (TR v)) (hTre' x)
  have hJ (x : F) (v : Fin n → ℂ) :
      mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, E) Ψ (re (L₀ x)) (Complex.I • v) =
        J.toEndomorphism (ι x) (mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, E) Ψ (re (L₀ x)) v) := by
    rw [hdre, hdre, map_smul, hΦJ]
    exact congrArg (fun y ↦ J.toEndomorphism y (mfderiv 𝓘(ℝ, EuclideanSpace ℂ (Fin k) ×
      EuclideanSpace ℂ (Fin (n - k))) 𝓘(ℝ, E) Φ₀ (modelDisc k (n - k) (e.symm x)) (T v)))
      (by rw [e.apply_symm_apply])
  -- Step 5: maximal total reality near the image of `L₀`.
  obtain ⟨U, hUo, hKU, hU⟩ :=
    (J.toContMDiff 1).exists_isOpen_isMaximalTotallyReal_range_mfderiv_comp_piOfRealCLM
      Ψ.open_source (Ψ.contMDiffOn.of_le (by simp)) (K := range L₀)
      (by rintro _ ⟨x, rfl⟩; exact hsrcre x)
      (by
        rintro _ ⟨x, rfl⟩
        rw [show ⇑(mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, E) Ψ (re (L₀ x))) = _ from funext (hdre x)]
        exact (hΦD _).comp T.bijective)
      (by
        rintro _ ⟨x, rfl⟩ v
        rw [ContMDiffAlmostComplexStructure.almostComplexStructureAt_apply,
          SmoothAlmostComplexStructure.toContMDiff_apply]
        exact (hJ x v).trans (congrArg (fun y ↦ J.toEndomorphism y
          (mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, E) Ψ (re (L₀ x)) v)) (hΨre x).symm))
  refine ⟨Ψ, ?_, ?_, hsrcre, hΨre, hJ, U, hUo, hKU, fun y hy ↦ ⟨(hU y hy).1, ?_⟩⟩
  · rintro _ ⟨x, rfl⟩
    rw [← hΨre x]
    exact Ψ.toPartialEquiv.map_source (hsrcre x)
  · rw [PartialDiffeomorph.trans_target]
    exact inter_subset_left.trans htgt
  · simpa using (hU y hy).2

end SymplecticGeometry
