/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Stable.Transversality
import SymplecticGeometry.LinearAlgebra.Span.Ker
import SymplecticGeometry.Order.ModularLattice
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# The Morse–Smale condition inside a level

Let `X` be a pseudo-gradient adapted to `f` on a compact boundaryless manifold `M` that satisfies
the Morse–Smale condition, and `y` a point of `W^u(p) ∩ W^s(q)` for points `p` and `q`. The tangent
spaces of `W^u(p)` and `W^s(q)` at `y` span `T_y M`
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.span_mtangentConeAt_sup_eq_top`). We show that
their intersections with the kernel of `df_y` span that kernel. This is the linear algebra of the
transversality of the slices `W^u(p) ∩ {f = f y}` and `W^s(q) ∩ {f = f y}` inside the level of
`y`, the kernel of `df_y` being the tangent space of that level at a regular point. No hypothesis
`p ≠ q` is needed: at a critical point `y` the statement is the Morse–Smale condition itself.

When `y` is a regular point of `f`, the velocity `X y` is tangent to both `W^u(p)` and `W^s(q)`
(`TauCeti.IsAdaptedPseudoGradient.mem_mtangentConeAt_of_isInvariant`), and `df_y (X y) < 0`, so
this is the linear-algebra statement `Submodule.inf_ker_sup_inf_ker_eq_ker`. When `y` is a
critical point, the kernel of `df_y` is all of `T_y M`; both cases are instances of the lattice
statement `inf_sup_inf_eq_of_codisjoint`.

## Main results

* `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.span_mtangentConeAt_inf_ker_sup_eq_ker`: the
  slices by `ker df_y` of the tangent spaces of `W^u(p)` and `W^s(q)` at `y` span `ker df_y`.

## References

* J. Milnor, *Lectures on the h-cobordism theorem*, Princeton University Press, 1965, §5.
* A. Banyaga and D. Hurtubise, *Lectures on Morse homology*, Kluwer, 2004.
-/

public section

open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

variable [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace IsAdaptedPseudoGradient

/-- **The Morse–Smale condition inside a level.** Under the Morse–Smale condition, at a point `y`
of `W^u(p) ∩ W^s(q)`, the intersections with `ker df_y` of the tangent spaces of `W^u(p)` and
`W^s(q)` at `y` span `ker df_y`. At a regular point `y`, where `ker df_y` is the tangent space of
the level of `y`, this is the transversality of the slices of `W^u(p)` and `W^s(q)` by that level
read on tangent spaces. -/
theorem IsMorseSmale.span_mtangentConeAt_inf_ker_sup_eq_ker {hX : IsAdaptedPseudoGradient f X}
    (h : hX.IsMorseSmale) {p q y : M} (hy : y ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet q) :
    Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX.flow.unstableSet p) y) ⊓
        LinearMap.ker (mvfderiv 𝓘(ℝ, E) f y : TangentSpace 𝓘(ℝ, E) y →ₗ[ℝ] ℝ) ⊔
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX.flow.stableSet q) y) ⊓
        LinearMap.ker (mvfderiv 𝓘(ℝ, E) f y : TangentSpace 𝓘(ℝ, E) y →ₗ[ℝ] ℝ) =
      LinearMap.ker (mvfderiv 𝓘(ℝ, E) f y : TangentSpace 𝓘(ℝ, E) y →ₗ[ℝ] ℝ) := by
  have hUS := h.span_mtangentConeAt_sup_eq_top hy
  by_cases hdf : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f y = 0
  · -- At a critical point the kernel is everything.
    have hker : LinearMap.ker (mvfderiv 𝓘(ℝ, E) f y : TangentSpace 𝓘(ℝ, E) y →ₗ[ℝ] ℝ) = ⊤ :=
      LinearMap.ker_eq_top.2 (by
        rw [mvfderiv_eq_zero_iff.2 hdf, ContinuousLinearMap.toLinearMap_zero])
    exact inf_sup_inf_eq_of_codisjoint (codisjoint_iff.2 hUS) 
      (codisjoint_iff.2 (top_unique (hker.ge.trans le_sup_right)))
  · -- At a regular point, `X y` is tangent to both sets and `df_y (X y) < 0`.
    exact Submodule.inf_ker_sup_inf_ker_eq_ker hUS _
      ⟨Submodule.subset_span (hX.mem_mtangentConeAt_of_isInvariant
          (hX.flow.isInvariant_unstableSet p) hy.1),
        Submodule.subset_span (hX.mem_mtangentConeAt_of_isInvariant
          (hX.flow.isInvariant_stableSet q) hy.2)⟩
      (hX.mvfderiv_apply_lt_zero y hdf).ne

end IsAdaptedPseudoGradient

end TauCeti

end
