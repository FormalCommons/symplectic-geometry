/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.Immersion
public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.Shape.Basic
public import SymplecticGeometry.Geometry.Manifold.Complex.TotallyReal.Frame

import Mathlib.Analysis.Convex.Contractible
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Tangent.Coordinates

/-!
# Complex frames along a totally real disc

Let `V` be a real manifold modelled on a complex space `E`, with a smooth almost complex
structure `J`, and `ι : ℝᵏ → V` a smooth immersion whose tangent images are totally real for `J`
(Tau Ceti's `TauCeti.IsTotallyReal`, in the weak sense of
`SymplecticGeometry.isTotallyReal_range_mfderiv_modelDisc`). The first step in building a chart
along `ι`, as Cieliebak and Eliashberg do for their model handle, is a frame of the tangent
spaces along `ι` that is complex linear for `J` and extends the differential of `ι`. On a
complex manifold `M`, `J` is `TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M`,
multiplication by `i` on each tangent space.

The frame has two factors, both from
`SymplecticGeometry.Geometry.Manifold.Complex.TotallyReal.Frame`. The first is the extension
`x + i y ↦ dι x + J (dι y)` of the differential along `J`
(`ContinuousLinearMap.complexExtensionOf`). It is injective since `dι` is and its image is
totally real (`SymplecticGeometry.complexExtensionOf_mfderiv_injective`), and smooth in tangent
coordinates (`SymplecticGeometry.contMDiffAt_inTangentCoordinates_complexExtensionOf_mfderiv`).
The second is a `J`-linear complement `B` of its images, smooth in tangent coordinates, which
exists when `dim_ℂ E = k + m` since `ℝᵏ` is contractible
(`SymplecticGeometry.exists_contMDiffAt_inTangentCoordinates_isInvertible_coprod`). The frame
`A x = (extension of dι x, B x) : ℂᵏ × ℂᵐ → T_(ι x) V` is then smooth in tangent coordinates, as
Tau Ceti's `TauCeti.SmoothEmbedding.exists_partialDiffeomorph_mfderiv_eq` asks of a prescribed
differential, and agrees with `dι x` on the image `ℝᵏ × 0` of the model disc
`SymplecticGeometry.modelDisc`.

On a complex manifold `M`, the frame can moreover be fixed at the centre of the disc
(`SymplecticGeometry.exists_complexFrame_mfderiv_apply_zero_mem`). Given a complex subspace `C`
of `E` complementary to the complex span `P` of `dι 0 (ℝᵏ)`, the span `P` lies in the image of
the first factor under `A 0`, which is injective and complex linear, so there is a
complex-linear `S : ℂᵐ → ℂᵏ` with `A 0 (S w, 0)` the component in `P` along `C` of
`A 0 (0, w)` (Mathlib's `Submodule.projection`). The frame `A x ∘ T`, with the constant shear
`T (z, w) = (z - S w, w)`, keeps the properties of `A`, since `T` is complex linear, invertible
and fixes `ℂᵏ × 0`, and `A 0 (T (0, w))` lies in `C`.

## Main results

* `SymplecticGeometry.exists_complexFrame_mfderiv`: for a smooth almost complex structure `J` on
  `V`, along a smooth immersion of `ℝᵏ` with tangent images totally real for `J` there is a frame
  `ℂᵏ × ℂᵐ → T_(ι x) V`, invertible, `J`-linear and smooth in tangent coordinates, that
  restricts to `dι x` along the model disc.
* `SymplecticGeometry.exists_complexFrame_mfderiv_apply_zero_mem`: on a complex manifold, such a
  frame whose second factor at the centre lies in a given complex complement `C` of the complex
  span of `dι 0 (ℝᵏ)`.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Proposition 5.55 and its proof (a chart along a totally real disc).
-/

public section

noncomputable section

open Manifold Set Filter
open scoped ContDiff Topology

namespace SymplecticGeometry

open TauCeti ContinuousLinearMap

variable {k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

section Frame

open Function Module

variable {m : ℕ} [FiniteDimensional ℂ E] {V : Type*} [TopologicalSpace V] [ChartedSpace E V]
  [IsManifold 𝓘(ℝ, E) ∞ V] (J : SmoothAlmostComplexStructure 𝓘(ℝ, E) V)

/-- **Complex frames along a totally real disc.** Let `V` be a real manifold modelled on a
complex space `E` with `dim_ℂ E = k + m`, `J` a smooth almost complex structure on `V`, and
`ι : ℝᵏ → V` a smooth immersion whose tangent images are totally real for `J`. There are
real-linear maps `A x : ℂᵏ × ℂᵐ → T_(ι x) V`, smooth in tangent coordinates along the model disc
`modelDisc k m`, each invertible and carrying `Complex.I •` to `J`, such that `A x` composed with
the differential of `modelDisc k m` at `x` is the differential of `ι` at `x`.

For an embedding `ι`, these are the data that Tau Ceti's
`TauCeti.SmoothEmbedding.exists_partialDiffeomorph_mfderiv_eq` asks for to extend
`ι ∘ (modelDisc k m)⁻¹` to a partial diffeomorphism with differential `A x` along the disc.
On a complex manifold `M`, `J = ofComplexManifold E M` is multiplication by `i` on each tangent
space (`TauCeti.SmoothAlmostComplexStructure.ofComplexManifold_apply`), and the maps `A x` are
complex linear. -/
theorem exists_complexFrame_mfderiv {ι : EuclideanSpace ℝ (Fin k) → V}
    (hι : IsImmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, E) ∞ ι)
    (hιR : ∀ x, IsTotallyReal (J.toEndomorphism (ι x)).toLinearMap
      (LinearMap.range (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, E) ι x).toLinearMap))
    (hdim : finrank ℂ E = k + m) :
    ∃ A : ∀ x, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m) →L[ℝ]
        TangentSpace 𝓘(ℝ, E) (ι x),
      (∀ x₀, ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin k))
        𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m) →L[ℝ] E) ∞
        (inTangentCoordinates 𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m))
          𝓘(ℝ, E) (modelDisc k m) ι A x₀) x₀) ∧
      (∀ x, (A x).IsInvertible) ∧
      (∀ x v, A x (Complex.I • v) = J.toEndomorphism (ι x) (A x v)) ∧
      ∀ x, (A x).comp (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k))
          𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) (modelDisc k m) x) =
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, E) ι x := by
  have hιs := hι.contMDiff
  -- The first factor: the extension along `J` of the differential of `ι`.
  let L (x : EuclideanSpace ℝ (Fin k)) : EuclideanSpace ℂ (Fin k) →L[ℝ] E :=
    complexExtensionOf (W := E) (Fin k) (J.toEndomorphism (ι x))
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, E) ι x)
  have hL (f₁ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℂ (Fin k)) x₀ :=
    contMDiffAt_inTangentCoordinates_complexExtensionOf_mfderiv J (hιs x₀) f₁
  have hLI (x : EuclideanSpace ℝ (Fin k)) (v : EuclideanSpace ℂ (Fin k)) :
      L x (Complex.I • v) = J.toEndomorphism (ι x) (L x v) :=
    complexExtensionOf_apply_I_smul (J.square_neg (ι x)) _ v
  have hinj (x : EuclideanSpace ℝ (Fin k)) : Injective (L x) :=
    complexExtensionOf_mfderiv_injective J (hι.mfderiv_injective (by simp) x) (hιR x)
  -- The second factor: a smooth `J`-linear complement.
  obtain ⟨B, hB, hBI, hBL⟩ := exists_contMDiffAt_inTangentCoordinates_isInvertible_coprod J
    (G₂ := EuclideanSpace ℂ (Fin m)) (by simp [hdim]) hιs (hL 0) hLI hinj
  -- Read `B` as a family of maps into the model space `E`, as `L` is.
  let B' (x : EuclideanSpace ℝ (Fin k)) : EuclideanSpace ℂ (Fin m) →L[ℝ] E := B x
  let A (x : EuclideanSpace ℝ (Fin k)) :
      EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m) →L[ℝ] E :=
    (L x).coprod (B' x)
  have hA (x : EuclideanSpace ℝ (Fin k)) (z : EuclideanSpace ℂ (Fin k))
      (w : EuclideanSpace ℂ (Fin m)) : A x (z, w) = L x z + B' x w :=
    coprod_apply _ _ _
  refine ⟨A, fun x₀ ↦ ?_, hBL, fun x v ↦ ?_, fun x ↦ ?_⟩
  · exact (hL (fun x ↦ (modelDisc k m x).1) x₀).inTangentCoordinates_clm_coprod (A := L)
      (B := B) 𝓘(ℝ, E) (hB (fun x ↦ (modelDisc k m x).2) x₀)
  · -- `A x` takes values in `E` and `J` acts on the tangent space, which is `E` only up to
    -- unfolding, so the goal is restated with `J` at `ι x` as an endomorphism of `E`.
    let Jx : E →L[ℝ] E := J.toEndomorphism (ι x)
    change A x (Complex.I • v) = Jx (A x v)
    obtain ⟨z, w⟩ := v
    rw [Prod.smul_mk, hA, hA, map_add]
    exact congrArg₂ (· + ·) (hLI x z) (hBI x w)
  · ext x'
    rw [mfderiv_modelDisc]
    have hAx : A x (modelDisc k m x') = L x (modelDisc k m x').1 := by
      rw [show modelDisc k m x' = ((modelDisc k m x').1, 0) from
        Prod.ext rfl (modelDisc_apply_snd x'), hA, map_zero, add_zero]
    have hx' : (modelDisc k m x').1 = (complexEuclideanEquivRealProd (Fin k)).symm (x', 0) :=
      (complexEuclideanEquivRealProd (Fin k)).eq_symm_apply.mpr
        (complexEuclideanEquivRealProd_modelDisc_fst x')
    refine (ContinuousLinearMap.comp_apply _ _ _).trans (hAx.trans ?_)
    rw [hx']
    exact complexExtensionOf_apply_symm_real _ _ x'

end Frame

section ComplexManifold

open Module TauCeti.SmoothAlmostComplexStructure
open scoped TauCeti.ComplexManifold

variable {m : ℕ} [FiniteDimensional ℂ E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M]

/-- **Complex frames along a disc, fixed at the centre in a given complement.** Let `M` be a
complex manifold modelled on `E`, with `dim_ℂ E = k + m`, and `ι : ℝᵏ → M` a smooth immersion
with totally real tangent images. Let `C` be a complex subspace of `E` complementary to the
complex span of the tangent image of `ι` at `0`. There are real-linear maps
`A x : ℂᵏ × ℂᵐ → T_(ι x) M`, smooth in tangent coordinates along the model disc
`modelDisc k m`, each invertible and complex linear, such that `A x` composed with the
differential of `modelDisc k m` at `x` is the differential of `ι` at `x`, and such that `A 0`
sends the second factor `0 × ℂᵐ` into `C`. -/
theorem exists_complexFrame_mfderiv_apply_zero_mem {ι : EuclideanSpace ℝ (Fin k) → M}
    (hι : IsImmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, E) ∞ ι)
    (hιR : ∀ x, IsTotallyReal ((ofComplexManifold E M).toEndomorphism (ι x)).toLinearMap
      (LinearMap.range (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, E) ι x).toLinearMap))
    (hdim : finrank ℂ E = k + m) {C : Submodule ℂ E}
    (hC : IsCompl (Submodule.span ℂ
      (range (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, E) ι 0) : Set E)) C) :
    ∃ A : ∀ x, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m) →L[ℝ]
        TangentSpace 𝓘(ℝ, E) (ι x),
      (∀ x₀, ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin k))
        𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m) →L[ℝ] E) ∞
        (inTangentCoordinates 𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m))
          𝓘(ℝ, E) (modelDisc k m) ι A x₀) x₀) ∧
      (∀ x, (A x).IsInvertible) ∧
      (∀ x v, A x (Complex.I • v) = ofComplexManifold E M (ι x) (A x v)) ∧
      (∀ x, (A x).comp (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k))
          𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) (modelDisc k m) x) =
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, E) ι x) ∧
      ∀ w, A 0 (0, w) ∈ C := by
  -- Outline: precompose the frame `A` of `exists_complexFrame_mfderiv` with the constant shear
  -- `T (z, w) = (z - S w, w)`, where `A 0 (S w, 0)` is the component of `A 0 (0, w)` in the
  -- span `P` along `C`.
  obtain ⟨A, hAs, hAinv, hAI, hAd⟩ :=
    exists_complexFrame_mfderiv (ofComplexManifold E M) hι hιR hdim
  -- The two factors of `A 0`, as complex-linear maps into `E`.
  let a : EuclideanSpace ℂ (Fin k) →L[ℝ] E := (A 0).comp (inl ℝ _ _)
  let b : EuclideanSpace ℂ (Fin m) →L[ℝ] E := (A 0).comp (inr ℝ _ _)
  have ha (z : EuclideanSpace ℂ (Fin k)) : a z = A 0 (z, 0) := rfl
  have hb (w : EuclideanSpace ℂ (Fin m)) : b w = A 0 (0, w) := rfl
  have haI (z : EuclideanSpace ℂ (Fin k)) : a (Complex.I • z) = Complex.I • a z := by
    have h := (hAI 0 (z, 0)).trans (ofComplexManifold_apply _ _)
    rwa [Prod.smul_mk, smul_zero] at h
  have hbI (w : EuclideanSpace ℂ (Fin m)) : b (Complex.I • w) = Complex.I • b w := by
    have h := (hAI 0 (0, w)).trans (ofComplexManifold_apply _ _)
    rwa [Prod.smul_mk, smul_zero] at h
  let aC := (a.complexOfMapISmul haI).toLinearMap
  let bC := (b.complexOfMapISmul hbI).toLinearMap
  have haC_apply (z : EuclideanSpace ℂ (Fin k)) : aC z = a z :=
    congrFun (a.coe_complexOfMapISmul haI) z
  have hbC_apply (w : EuclideanSpace ℂ (Fin m)) : bC w = b w :=
    congrFun (b.coe_complexOfMapISmul hbI) w
  have haC : Function.Injective aC := fun z z' h ↦ by
    have h' : A 0 (z, 0) = A 0 (z', 0) := by rw [← ha, ← ha, ← haC_apply, ← haC_apply, h]
    exact congrArg Prod.fst ((hAinv 0).injective h')
  -- The span `P` of the tangent image lies in the image of the first factor.
  let P := Submodule.span ℂ
    (range (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, E) ι 0) : Set E)
  have hP : P ≤ LinearMap.range aC := Submodule.span_le.2 <| by
    rintro _ ⟨v, rfl⟩
    refine ⟨(modelDisc k m v).1, ?_⟩
    -- `v` is a tangent vector, which is a point of `ℝᵏ` only up to unfolding.
    have hv : ((modelDisc k m v).1, 0) = modelDisc k m v :=
      Prod.ext rfl (modelDisc_apply_snd (m := m) (show EuclideanSpace ℝ (Fin k) from v)).symm
    rw [← hAd 0, mfderiv_modelDisc, haC_apply, ha]
    exact (congrArg (A 0) hv).trans (ContinuousLinearMap.comp_apply (A 0) (modelDisc k m) v).symm
  -- The shear coefficient `S`.
  let Sₗ : EuclideanSpace ℂ (Fin m) →ₗ[ℂ] EuclideanSpace ℂ (Fin k) :=
    (LinearEquiv.ofInjective aC haC).symm.toLinearMap ∘ₗ Submodule.inclusion hP ∘ₗ
      P.projectionOnto C hC ∘ₗ bC
  let S := LinearMap.toContinuousLinearMap Sₗ
  have hS (w : EuclideanSpace ℂ (Fin m)) : a (S w) = P.projection C hC (b w) := by
    have h := LinearEquiv.ofInjective_apply aC (h := haC)
      ((LinearEquiv.ofInjective aC haC).symm
        (Submodule.inclusion hP (P.projectionOnto C hC (bC w))))
    rw [LinearEquiv.apply_symm_apply] at h
    simp only [S, Sₗ, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_comp,
      Function.comp_apply, LinearEquiv.coe_coe]
    rw [← haC_apply, ← h, Submodule.coe_inclusion, Submodule.coe_projectionOnto_apply,
      hbC_apply]
  -- The shear `T`, invertible, complex linear and the identity on the first factor.
  let T : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m) →L[ℝ]
      EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m) :=
    ContinuousLinearMap.id ℝ _ - (inl ℝ _ _).comp ((S.restrictScalars ℝ).comp (snd ℝ _ _))
  have hT (v : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) :
      T v = (v.1 - S v.2, v.2) := by
    refine Prod.ext ?_ ?_ <;> simp [T]
  have hTinv : T.IsInvertible := isInvertible_iff_isUnit.2
    (IsNilpotent.isUnit_one_sub ⟨2, ContinuousLinearMap.ext fun v ↦ by simp [pow_two]⟩)
  refine ⟨fun x ↦ (A x).comp T, fun x₀ ↦ ?_, fun x ↦ (hAinv x).comp hTinv, fun x v ↦ ?_,
    fun x ↦ ?_, fun w ↦ ?_⟩
  · exact (hAs x₀).inTangentCoordinates_clm_comp 𝓘(ℝ, E) contMDiffAt_const
  · have hTI : T (Complex.I • v) = Complex.I • T v := by
      simp only [hT, Prod.smul_fst, Prod.smul_snd, map_smul, smul_sub, Prod.smul_mk]
    rw [ContinuousLinearMap.comp_apply, hTI]
    exact hAI x _
  · refine Eq.trans ?_ (hAd x)
    rw [mfderiv_modelDisc]
    refine ContinuousLinearMap.ext fun x' ↦ ?_
    have hTx : T (modelDisc k m x') = modelDisc k m x' := by
      -- `x'` is a tangent vector, which is a point of `ℝᵏ` only up to unfolding.
      have h2 : (modelDisc k m x').2 = 0 :=
        modelDisc_apply_snd (m := m) (show EuclideanSpace ℝ (Fin k) from x')
      simp only [hT, h2, map_zero, sub_zero]
      exact Prod.ext rfl h2.symm
    exact congrArg (A x) hTx
  · have h : (A 0).comp T (0, w) = A 0 (0, w) - A 0 (S w, 0) := by
      rw [ContinuousLinearMap.comp_apply, hT, zero_sub,
        show ((-S w, w) : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) =
          (0, w) - (S w, 0) by simp, map_sub]
    rw [h, ← ha, ← hb, hS]
    exact Submodule.sub_projection_mem hC _

end ComplexManifold

end SymplecticGeometry
