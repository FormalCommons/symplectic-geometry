/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.Metric
public import TauCeti.Geometry.Manifold.Morse.PseudoGradient.Gradient
import Mathlib.Analysis.InnerProductSpace.PiL2
import SymplecticGeometry.Geometry.Manifold.MFDeriv.NormedSpace
import SymplecticGeometry.Geometry.Manifold.Morse.QuadraticNormalForm
import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.EuclideanDarboux
import TauCeti.Analysis.InnerProductSpace.PiL2
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.Morse.Generic.Strong
import TauCeti.LinearAlgebra.QuadraticForm.Diagonal.Basic
import TauCeti.LinearAlgebra.QuadraticForm.Isometry
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# A compatible almost complex structure and a Morse function with Euclidean Morse charts

Let `σ` be a symplectic form on a compact Hausdorff boundaryless manifold `M` modelled on a
finite-dimensional real normed space `E`. This file shows that there are a smooth almost complex
structure `J` compatible with `σ` and a Morse function `H₀` such that, for the metric
`g_J(u, v) = σ(u, J v)`, every critical point of `H₀` is the centre of a Morse chart of `H₀` in
which `g_J` is Euclidean (`TauCeti.MorseChart.IsEuclidean`). By Tau Ceti's
`TauCeti.isAdaptedPseudoGradient_neg_mgradient`, the negative gradient of `H₀` for `g_J` is then
an adapted pseudo-gradient of `H₀`. The Morse–Smale condition is not part of this statement.

The proof puts together two results of the library. Start from a Morse function `f₀` (Tau Ceti's
`TauCeti.exists_isMorse_isProperMap_bddBelow`); on a compact manifold it has finitely many
critical points. At these points,
`TauCeti.SmoothTwoForm.IsSymplectic.exists_compatible_metric_eq_inner_darbouxChart` gives a
compatible `J` and charts `χ x` into `ℝⁿ = EuclideanSpace ℝ (Fin n)`, `n = dim E`, in which `g_J`
is the inner product of `ℝⁿ`. Read through a linear isomorphism `A : E ≃ ℝⁿ`, each `χ x` becomes a
chart `A⁻¹ ∘ χ x` of the maximal atlas of `M`. The weights `wᵢ = ±1` of a Morse chart of `f₀` at
`x` (`TauCeti.IsMorse.nonempty_morseChart`) give the quadratic form `Q z = (1/2) Σᵢ wᵢ (A z)ᵢ²` on
`E`, which is nondegenerate and whose negative index is the Morse index of `f₀` at `x`. Then
`TauCeti.IsMorse.exists_isMorse_forall_eventuallyEq_quadraticForm` changes `f₀` near its critical
points into a Morse function `H₀` with the same critical points, equal to
`y ↦ H₀ x + (1/2) Σᵢ wᵢ (χ x y)ᵢ²` near each of them. So `A⁻¹ ∘ χ x`, restricted to a
neighbourhood of `x`, is a Morse chart of `H₀` with the coordinates `A` and the weights `w`
(`TauCeti.exists_morseChart_of_eventuallyEq_sum_weight_mul_sq`), and `g_J` is Euclidean in it,
since there `g_J(u, v) = ⟪dχ u, dχ v⟫`.

## Main results

* `TauCeti.SmoothTwoForm.IsSymplectic.exists_compatible_isMorse_isEuclidean`: the existence
  theorem above.

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017],
  Sections 3.2 and 4.1.
* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Proposition 9.23.
-/

public section

open Set Filter
open scoped ContDiff Manifold Topology RealInnerProductSpace

namespace TauCeti

namespace SmoothTwoForm

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- **A compatible almost complex structure and a Morse function with Euclidean Morse charts.**
Let `σ` be a symplectic form on a compact Hausdorff boundaryless manifold `M` whose model is a
finite-dimensional real normed space `E`. Then there are a smooth almost complex structure `J`
compatible with `σ` and a Morse function `H₀` on `M` such that, for the metric
`g_J(u, v) = σ(u, J v)` of the pair (installed as
`TauCeti.SmoothTwoForm.Compatible.riemannianBundle`), every critical point `x` of `H₀` has a Morse
chart of `H₀` in which `g_J` is Euclidean. -/
theorem IsSymplectic.exists_compatible_isMorse_isEuclidean [T2Space M] [CompactSpace M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsSymplectic) :
    ∃ (J : SmoothAlmostComplexStructure 𝓘(ℝ, E) M) (hJ : σ.Compatible J) (H₀ : M → ℝ),
      IsMorse 𝓘(ℝ, E) H₀ ∧ ∀ x ∈ criticalPoints 𝓘(ℝ, E) H₀,
        letI := hJ.riemannianBundle
        ∃ φ : MorseChart E H₀ x, φ.IsEuclidean := by
  classical
  -- Linear coordinates `A : E ≃ ℝⁿ`, also read as `L : E ≃ (Fin n → ℝ)`.
  let A : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm
  let L : E ≃ₗ[ℝ] (Fin (Module.finrank ℝ E) → ℝ) :=
    A.toLinearEquiv.trans (WithLp.linearEquiv 2 ℝ _)
  have hL (z : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) : L (A.symm z) = WithLp.ofLp z := by
    simp [L]
  -- A Morse function and its finitely many critical points.
  obtain ⟨f₀, hf₀, -, -⟩ := exists_isMorse_isProperMap_bddBelow (I := 𝓘(ℝ, E)) (M := M)
  set C := criticalPoints 𝓘(ℝ, E) f₀
  have hC : C.Finite := by simpa using hf₀.finite_criticalPoints_inter isCompact_univ
  -- A compatible `J` that is Euclidean in charts `χ x` at the critical points of `f₀`.
  obtain ⟨J, hJ, hχ⟩ := hσ.exists_compatible_metric_eq_inner_darbouxChart
    (W := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) finrank_euclideanSpace_fin hC.toFinset
  simp only [Finite.mem_toFinset] at hχ
  choose χ _ hxχ hχ0 _ hχg using hχ
  -- The charts `ψ x = A⁻¹ ∘ χ x` of the maximal atlas.
  let ψ (x : M) : OpenPartialHomeomorph M E := if hx : x ∈ C then
      ((χ x hx).trans A.symm.toDiffeomorph.toPartialDiffeomorph).toOpenPartialHomeomorph
    else chartAt E x
  have hψx (x : M) (hx : x ∈ C) : ψ x =
      ((χ x hx).trans A.symm.toDiffeomorph.toPartialDiffeomorph).toOpenPartialHomeomorph :=
    dite_eq_left hx
  have hψc (x : M) (hx : x ∈ C) : ⇑(ψ x) = A.symm ∘ χ x hx := by simp [hψx x hx]
  have hψs (x : M) (hx : x ∈ C) : x ∈ (ψ x).source := by simpa [hψx x hx] using hxχ x hx
  have hψ (x : M) (hx : x ∈ C) : ψ x ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M := by
    rw [hψx x hx]
    simpa using ((χ x hx).trans A.symm.toDiffeomorph.toPartialDiffeomorph).trans_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas (0 : E))
  -- The weights `w x` of Morse charts of `f₀`, and the quadratic forms `Q x` they give.
  let w (x : M) : Fin (Module.finrank ℝ E) → ℝ := if hx : x ∈ C then
      (hf₀.nonempty_morseChart (mem_criticalPoints_iff_mfderiv_eq_zero.1 hx)).some.weight
    else 1
  have hw (x : M) (hx : x ∈ C) : (∀ i, w x i = -1 ∨ w x i = 1) ∧
      {i | w x i < 0}.ncard = manifoldMorseIndex 𝓘(ℝ, E) f₀ x := by
    rw [show w x = _ from dite_eq_left hx]
    exact ⟨MorseChart.weight_eq_neg_one_or_eq_one _, MorseChart.ncard_weight_neg _⟩
  let Q (x : M) : QuadraticForm ℝ E :=
    (QuadraticMap.weightedSumSquares ℝ fun i ↦ (2 : ℝ)⁻¹ * w x i).comp L.toLinearMap
  have hQneg (x : M) (hx : x ∈ C) : sigNeg (Q x) = manifoldMorseIndex 𝓘(ℝ, E) f₀ x := by
    rw [QuadraticForm.sigNeg_comp_of_surjective _ L.surjective,
      QuadraticForm.sigNeg_weightedSumSquares, ← (hw x hx).2]
    congr 1
    ext i
    simp [mul_neg_iff, show ¬(2 : ℝ) < 0 by norm_num]
  have hQnd (x : M) (hx : x ∈ C) : (QuadraticMap.associated (Q x)).Nondegenerate := by
    rw [QuadraticMap.nondegenerate_associated_iff,
      (QuadraticMap.isometryEquivOfCompLinearEquiv _ L).symm.nondegenerate_iff,
      QuadraticMap.nondegenerate_weightedSumSquares_iff]
    exact fun i ↦ isRegular_iff_ne_zero.2 (by rcases (hw x hx).1 i with h | h <;> simp [h])
  -- The Morse function `H₀`, equal to `y ↦ H₀ x + Q x (ψ x y)` near each critical point `x`.
  obtain ⟨H₀, hH₀, hH₀c, hH₀v, hH₀Q⟩ :=
    hf₀.exists_isMorse_forall_eventuallyEq_quadraticForm ψ hψ hψs Q hQnd hQneg
  refine ⟨J, hJ, H₀, hH₀, fun x hx ↦ ?_⟩
  rw [hH₀c] at hx
  have hψ0 : ψ x x = 0 := by simp [hψc x hx, hχ0 x hx]
  -- Near `x`, `ψ x` is a Morse chart of `H₀` with the coordinates `L` and the weights `w x`.
  obtain ⟨φ, hφs, hφc, hφL, -⟩ := exists_morseChart_of_eventuallyEq_sum_weight_mul_sq (g := H₀)
    (hψ x hx) (hψs x hx) hψ0 L (hw x hx).1 (by
      filter_upwards [hH₀Q x hx] with y hy
      simp [hy, hH₀v x hx, hψ0, Q, QuadraticMap.weightedSumSquares_apply, Finset.mul_sum,
        mul_assoc, sq])
  -- The metric is Euclidean in it, since `L ∘ dψ = dχ` read in `Fin n → ℝ`.
  let := hJ.riemannianBundle
  refine ⟨φ, φ.isEuclidean_iff.2 fun y hy u v ↦ ?_⟩
  have hy' : y ∈ (χ x hx).source := by simpa [hψx x hx] using hφs hy
  have hD (u : TangentSpace 𝓘(ℝ, E) y) :
      φ.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart y u) =
        WithLp.ofLp (mvfderiv 𝓘(ℝ, E) (χ x hx) y u) := by
    rw [hφL, hφc, hψc x hx, mfderiv_comp_apply y A.symm.mdifferentiableAt
      ((χ x hx).mdifferentiableAt (by simp) hy'), A.symm.mfderiv_eq, mvfderiv_eq_mfderiv]
    exact hL _
  rw [hχg x hx y hy' u v, hD, hD, EuclideanSpace.ofLp_dotProduct_ofLp]

end SmoothTwoForm

end TauCeti

end
