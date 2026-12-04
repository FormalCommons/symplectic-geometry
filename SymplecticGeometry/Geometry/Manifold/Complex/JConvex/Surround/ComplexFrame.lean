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

Let `M` be a complex manifold modelled on `E` and `ι : ℝᵏ → M` a smooth map whose tangent images
are totally real for the complex structure of `M` (Tau Ceti's `TauCeti.IsTotallyReal`, in the
weak sense of `SymplecticGeometry.isTotallyReal_range_mfderiv_modelDisc`). The first step in
building a complex chart along `ι`, as Cieliebak and Eliashberg do for their model handle, is a
complex-linear map from `ℂᵏ` onto the complex span of each tangent image: the complex-linear
extension `x + i y ↦ dι x + i dι y` of the differential (`ContinuousLinearMap.complexExtension`).
It is complex linear (`ContinuousLinearMap.complexExtension_apply_smul`) and restricts to the
differential on the real points (`ContinuousLinearMap.complexExtension_apply_symm_real`). This
file shows that it is injective when `dι` is, and that it depends smoothly on the point when read
in tangent coordinates, as Tau Ceti's `TauCeti.SmoothEmbedding.exists_partialDiffeomorph_mfderiv_eq`
asks of a prescribed differential.

Both facts hold more generally for a real manifold with a smooth almost complex structure `J`,
for the extension `x + i y ↦ dι x + J (dι y)` along `J`, and are proved in that setting in
`SymplecticGeometry.Geometry.Manifold.Complex.TotallyReal.Frame`
(`SymplecticGeometry.complexExtensionOf_mfderiv_injective`,
`SymplecticGeometry.contMDiffAt_inTangentCoordinates_complexExtensionOf_mfderiv`). For a complex
manifold, `J` is `TauCeti.SmoothAlmostComplexStructure.ofComplexManifold`, multiplication by `i`
on each tangent space, and the extension along it is `complexExtension`
(`SymplecticGeometry.complexExtensionOf_toEndomorphism_ofComplexManifold`). That file also gives
the other factor of the frame, a `J`-linear complement of these images that is smooth in tangent
coordinates (`SymplecticGeometry.exists_contMDiffAt_inTangentCoordinates_isInvertible_coprod`).

Together the two factors give the frame along a smooth immersion `ι : ℝᵏ → V`, such as a disc,
into a real manifold `V` modelled on `E` with a smooth almost complex structure `J`, with tangent
images totally real for `J`, when `dim_ℂ E = k + m`. For a complex manifold `M`, `J` is
`ofComplexManifold E M`. The differential of an immersion is
injective, so the extension of `dι x` along `J` is injective on `ℂᵏ`. It is smooth in tangent
coordinates, and hence continuous as a map `ℝᵏ × ℂᵏ → TV`
(`SymplecticGeometry.continuous_of_continuousAt_inTangentCoordinates`), and `ℝᵏ` is
contractible, so it has a smooth `J`-linear complement `B`. The frame
`A x = (extension of dι x, B x) : ℂᵏ × ℂᵐ → T_(ι x) V` then agrees with `dι x` on the image
`ℝᵏ × 0` of the model disc `SymplecticGeometry.modelDisc`.

## Main results

* `SymplecticGeometry.complexExtension_mfderiv_injective`,
  `SymplecticGeometry.contMDiffAt_inTangentCoordinates_complexExtension_mfderiv`: the complex-linear
  extension of an injective differential with totally real image is injective, and the extension
  of the differential of a smooth map is smooth in tangent coordinates.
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
open scoped ContDiff Topology TauCeti.ComplexManifold

namespace SymplecticGeometry

open TauCeti ContinuousLinearMap

variable {k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

section ComplexExtension

variable [IsManifold 𝓘(ℂ, E) ∞ M]

/-- The complex-linear extension `x + i y ↦ dι x + i dι y` of an injective differential of
`ι : ℝᵏ → M` into a complex manifold, whose image is totally real for the complex structure of
`M`, is injective. -/
theorem complexExtension_mfderiv_injective {ι : EuclideanSpace ℝ (Fin k) → M}
    {x : EuclideanSpace ℝ (Fin k)}
    (hι : Function.Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, E) ι x))
    (hιR : IsTotallyReal ((SmoothAlmostComplexStructure.ofComplexManifold E M).toEndomorphism
        (ι x)).toLinearMap
      (LinearMap.range (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, E) ι x).toLinearMap)) :
    Function.Injective
      (complexExtension (Fin k) E (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, E) ι x)) := by
  rw [← complexExtensionOf_toEndomorphism_ofComplexManifold (ι x)]
  exact complexExtensionOf_mfderiv_injective _ hι hιR

/-- For a map `ι : ℝᵏ → M` into a complex manifold, smooth at `x₀`, the complex-linear extensions
`x + i y ↦ dι x + i dι y` of its differentials form a smooth family of maps `ℂᵏ → T M` along
`ι`: read in tangent coordinates at `x₀`, they are smooth at `x₀`. -/
theorem contMDiffAt_inTangentCoordinates_complexExtension_mfderiv
    {ι : EuclideanSpace ℝ (Fin k) → M} {x₀ : EuclideanSpace ℝ (Fin k)}
    (hι : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, E) ∞ ι x₀)
    (f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℂ (Fin k)) :
    ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, EuclideanSpace ℂ (Fin k) →L[ℝ] E) ∞
      (inTangentCoordinates 𝓘(ℝ, EuclideanSpace ℂ (Fin k)) 𝓘(ℝ, E) f ι
        (fun x ↦ complexExtension (Fin k) E
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, E) ι x)) x₀) x₀ := by
  refine (contMDiffAt_inTangentCoordinates_complexExtensionOf_mfderiv
    (SmoothAlmostComplexStructure.ofComplexManifold E M) hι f).congr_of_eventuallyEq
    (.of_forall fun x ↦ ?_)
  -- The two families are typed with `TangentSpace 𝓘(ℝ, E) (ι x)`, which is `E` only up to
  -- unfolding, so they are compared after unfolding `inTangentCoordinates`.
  simp only [inTangentCoordinates]
  rw [complexExtensionOf_toEndomorphism_ofComplexManifold]

end ComplexExtension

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
