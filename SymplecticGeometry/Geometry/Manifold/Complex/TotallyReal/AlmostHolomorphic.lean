/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Euclidean.Complex
public import TauCeti.Geometry.Manifold.Morse.Hessian

import SymplecticGeometry.Analysis.Calculus.IteratedFDeriv.ImaginaryCoordinate
import TauCeti.Geometry.Manifold.Morse.CriticalPoints

/-!
# Almost holomorphic extensions along a totally real map

For a finite type `ι'`, write a point `z` of `EuclideanSpace ℂ ι'` as `x + i y`, with `x` and
`y` the two components of Tau Ceti's `TauCeti.complexEuclideanEquivRealProd ι' z`, and call `z`
real when `y = 0`. This file compares a nonnegative function on a manifold, pulled back to
`EuclideanSpace ℂ ι'`, with the square of the imaginary coordinate near the real points where it
vanishes. The Euclidean bounds it rests on are in
`SymplecticGeometry/Analysis/Calculus/IteratedFDeriv/ImaginaryCoordinate.lean`.

## Main results

* `SymplecticGeometry.exists_mul_norm_sq_le_comp_of_criticalHessian_pos`: a lower bound
  `c * ‖y‖ ^ 2 ≤ ρ₀ (Ψ (x + i y))`, with `c > 0`, where `Ψ : EuclideanSpace ℂ ι' → M` is `C²`
  at a real point `z₀`, and `ρ₀ : M → ℝ` is `C²` at `Ψ z₀` and nonnegative near it, with
  `ρ₀ ∘ Ψ` zero at the real points near `z₀`. Its hypothesis is on `M`: the critical Hessian of
  `ρ₀` at `Ψ z₀` is positive off a subspace `L` (in the application, the tangent image of a
  totally real map), and the injective derivative `dΨ` maps the real vectors onto a space
  containing `L`. The point `Ψ z₀` is a local minimum, hence a critical point, of `ρ₀`, so the
  second derivative of `ρ₀ ∘ Ψ` at `z₀` is the critical Hessian of `ρ₀` on the image vectors
  (Tau Ceti's `TauCeti.criticalHessian_comp_apply`), and `dΨ` sends no nonzero imaginary vector
  into `L`. The Euclidean bound it reduces to is
  `SymplecticGeometry.exists_mul_norm_sq_le_of_nonneg_of_eq_zero`.

## References

* [K. Cieliebak, Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012]
-/

public section

namespace SymplecticGeometry

open TauCeti Topology
open scoped Manifold

variable {ι' : Type*} [Fintype ι']

variable {F H M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]

/-- **Quadratic lower bound in the imaginary coordinate on a manifold.** Let `ρ₀ : M → ℝ` be `C²`
at a point `x` of a manifold without boundary and nonnegative near `x`, and let `Ψ : ℂⁿ → M` be
`C²` at a real point `z₀` with `Ψ z₀ = x`, such that `ρ₀ (Ψ z) = 0` at the real points `z`
near `z₀`. Suppose that the derivative of `Ψ` at `z₀` is injective, that every vector of a
subspace `L` of `T_x M` is the image under it of a real vector, and that the critical Hessian of
`ρ₀` at `x` is positive on every vector outside `L`. Then there are a neighbourhood `U` of `z₀`
and a constant `c > 0` with `c * ‖y‖ ^ 2 ≤ ρ₀ (Ψ z)` for `z = x' + i y ∈ U`. -/
theorem exists_mul_norm_sq_le_comp_of_criticalHessian_pos {ρ₀ : M → ℝ}
    {Ψ : EuclideanSpace ℂ ι' → M} {z₀ : EuclideanSpace ℂ ι'} {x : M} (hΨx : Ψ z₀ = x)
    (hρ : ContMDiffAt I 𝓘(ℝ) 2 ρ₀ x) (hΨ : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℂ ι') I 2 Ψ z₀)
    (hρ0 : ∀ᶠ x' in 𝓝 x, 0 ≤ ρ₀ x')
    (hre : ∀ᶠ z in 𝓝 z₀, (complexEuclideanEquivRealProd ι' z).2 = 0 → ρ₀ (Ψ z) = 0)
    (hz₀re : (complexEuclideanEquivRealProd ι' z₀).2 = 0)
    (hinj : Function.Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℂ ι') I Ψ z₀))
    {L : Submodule ℝ (TangentSpace I x)}
    (hL : ∀ w ∈ L, ∃ u, mfderiv 𝓘(ℝ, EuclideanSpace ℂ ι') I Ψ z₀
      ((complexEuclideanEquivRealProd ι').symm (u, 0)) = w)
    (hpos : ∀ w ∉ L, 0 < criticalHessian I ρ₀ x w w) :
    ∃ U ∈ 𝓝 z₀, ∃ c > 0, ∀ z ∈ U, c * ‖(complexEuclideanEquivRealProd ι' z).2‖ ^ 2 ≤ ρ₀ (Ψ z) := by
  subst hΨx
  set e := complexEuclideanEquivRealProd ι'
  -- `Ψ z₀` is a minimum of `ρ₀`, hence a critical point.
  have hmin : IsLocalMin ρ₀ (Ψ z₀) := by
    have hx0 : ρ₀ (Ψ z₀) = 0 := hre.self_of_nhds hz₀re
    exact hρ0.mono fun x' hx' ↦ hx0 ▸ hx'
  have hcrit := hmin.mem_criticalPoints (I := I) BoundarylessManifold.isInteriorPoint
  -- An open set around `z₀` on which `ρ₀ ∘ Ψ` satisfies the hypotheses of the Euclidean bound.
  obtain ⟨S, hSs, hSo, hz₀S⟩ := mem_nhds_iff.1
    (((contMDiffAt_iff_contDiffAt.1 (hρ.comp z₀ hΨ)).eventually (by simp)).and
      ((hΨ.continuousAt.eventually hρ0).and hre))
  refine exists_mul_norm_sq_le_of_nonneg_of_eq_zero hSo
    (fun z hz ↦ (hSs hz).1.contDiffWithinAt) (fun z hz ↦ (hSs hz).2.1)
    (fun z hz ↦ (hSs hz).2.2) hz₀S hz₀re fun v hv ↦ ?_
  -- The second derivative of `ρ₀ ∘ Ψ` is the critical Hessian of `ρ₀` on the image vectors, and
  -- an imaginary vector `i v` with `dΨ (i v) ∈ L` is real, hence zero.
  have hchain := criticalHessian_comp_apply rfl hρ hΨ hcrit (e.symm (0, v)) (e.symm (0, v))
  rw [criticalHessian_modelSpace] at hchain
  refine (hpos _ fun hmem ↦ hv ?_).trans_eq hchain.symm
  obtain ⟨u, hu⟩ := hL _ hmem
  simpa using (congrArg Prod.snd (e.symm.injective (hinj hu))).symm

end SymplecticGeometry

end
