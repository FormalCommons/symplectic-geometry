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

## Main results

* `SymplecticGeometry.exists_complexFrame_mfderiv`: for a smooth almost complex structure `J` on
  `V`, along a smooth immersion of `ℝᵏ` with tangent images totally real for `J` there is a frame
  `ℂᵏ × ℂᵐ → T_(ι x) V`, invertible, `J`-linear and smooth in tangent coordinates, that
  restricts to `dι x` along the model disc.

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

end SymplecticGeometry
