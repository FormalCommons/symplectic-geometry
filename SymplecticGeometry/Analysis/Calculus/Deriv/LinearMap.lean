/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# The derivative of a path of linear maps applied to a path of vectors

Let `L t` be linear maps from a finite-dimensional space `E`, such that `t ↦ L t f` is
differentiable at `x` for every vector `f`, and let `e` be a path in `E` with derivative `e'` at
`x`. The linear maps need not be continuous, nor `t ↦ L t` differentiable as a path of maps: on a
finite-dimensional space the derivative of `t ↦ L t (e t)` follows from the derivatives on the
vectors of a basis.

* `SymplecticGeometry.hasDerivAt_linearMap_apply`: the path `t ↦ L t (e t)` has derivative
  `L x e' + deriv (fun t ↦ L t (e x)) x` at `x`, the product rule. It writes `e t` in the basis
  `Module.finBasis`, and applies the product rule for scalar multiplication to each coordinate.
-/

public section

namespace SymplecticGeometry

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- **The product rule for a path of linear maps on a finite-dimensional space.** Let `L t` be
linear maps on a finite-dimensional space such that `t ↦ L t f` is differentiable at `x` for every
vector `f`, and let `e` have derivative `e'` at `x`. Then `t ↦ L t (e t)` has derivative
`L x e' + deriv (fun t ↦ L t (e x)) x` at `x`. -/
theorem hasDerivAt_linearMap_apply {L : 𝕜 → E →ₗ[𝕜] G} {e : 𝕜 → E} {e' : E} {x : 𝕜}
    (hL : ∀ f, DifferentiableAt 𝕜 (fun t ↦ L t f) x) (he : HasDerivAt e e' x) :
    HasDerivAt (fun t ↦ L t (e t)) (L x e' + deriv (fun t ↦ L t (e x)) x) x := by
  set b := Module.finBasis 𝕜 E
  have hrepr (t : 𝕜) (f : E) : L t f = ∑ j, b.repr f j • L t (b j) := by
    conv_lhs => rw [← b.sum_repr f]
    simp only [map_sum, map_smul]
  -- The coordinates of `e` in the basis are differentiable.
  have hc (j : Fin (Module.finrank 𝕜 E)) :
      HasDerivAt (fun t ↦ b.repr (e t) j) (b.repr e' j) x :=
    HasFDerivAt.comp_hasDerivAt x (LinearMap.toContinuousLinearMap (b.coord j)).hasFDerivAt he
  have h₁ : HasDerivAt (fun t ↦ ∑ j, b.repr (e t) j • L t (b j))
      (∑ j, (b.repr (e x) j • deriv (fun t ↦ L t (b j)) x + b.repr e' j • L x (b j))) x :=
    HasDerivAt.fun_sum fun j _ ↦ (hc j).smul (hL (b j)).hasDerivAt
  have h₂ : HasDerivAt (fun t ↦ ∑ j, b.repr (e x) j • L t (b j))
      (∑ j, b.repr (e x) j • deriv (fun t ↦ L t (b j)) x) x :=
    HasDerivAt.fun_sum fun j _ ↦ (hL (b j)).hasDerivAt.const_smul (b.repr (e x) j)
  have hfun : (fun t ↦ L t (e t)) = fun t ↦ ∑ j, b.repr (e t) j • L t (b j) :=
    funext fun t ↦ hrepr t (e t)
  have hfun₀ : (fun t ↦ L t (e x)) = fun t ↦ ∑ j, b.repr (e x) j • L t (b j) :=
    funext fun t ↦ hrepr t (e x)
  rw [hfun, hfun₀, h₂.deriv, hrepr x e', ← Finset.sum_add_distrib]
  refine h₁.congr_deriv (Finset.sum_congr rfl fun j _ ↦ add_comm _ _)

end SymplecticGeometry

end
