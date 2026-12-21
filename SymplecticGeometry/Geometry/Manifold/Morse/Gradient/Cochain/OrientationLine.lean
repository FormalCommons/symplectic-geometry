/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Basic
public import TauCeti.Dynamics.Flow.Stable
public import TauCeti.Geometry.Manifold.TangentCone.Basic
public import TauCeti.LinearAlgebra.Orientation.Line
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.StableManifold
import TauCeti.Geometry.Manifold.Morse.CriticalPoints

/-!
# The orientation line of a critical point of a negative gradient flow

Let `g` be a smooth Riemannian metric on a compact boundaryless manifold `M` and `f` a `C²`
function. At a point `p` of `M`, the *unstable tangent space* `unstableTangent g hf p` is the span
of the tangent cone at `p` of the unstable set of `p` under the flow of `-∇f`; at a nondegenerate
critical point it is the tangent space of the unstable manifold, and its dimension is the Morse
index of `p` (`finrank_unstableTangent`). The orientation line of `p` with coefficients in a ring
`R`, `unstableOrientationLine g hf p R`, is Tau Ceti's orientation line of that space, the
functions on its orientations that change sign with the orientation. The Morse cochains are
families of elements of these lines, one at each critical point, which is how Weber and Mescher
orient the Morse complex: by the orientations of the unstable manifolds at the critical points.

## Main definitions

* `SymplecticGeometry.unstableTangent`: the span of the tangent cone of the unstable set of `p`
  at `p`.
* `SymplecticGeometry.unstableOrientationLine`: the orientation line of `unstableTangent g hf p`,
  for orientations indexed by `Fin (manifoldMorseIndex 𝓘(ℝ, E) f p)`. It is an abbreviation, so
  that the API of `TauCeti.orientationLine` (`TauCeti.mem_orientationLine_iff`,
  `TauCeti.orientationLine_ext`, `Orientation.orientationLineEquiv`) applies to it.

## Main results

* `SymplecticGeometry.finrank_unstableTangent`: at a nondegenerate critical point `p`, the
  unstable tangent space has dimension the Morse index of `p`.

## References

* [J. Weber, *The Morse–Witten complex via dynamical systems*, Expo. Math. 24 (2006),
  127–159][Weber2006], §3 (orientations of the unstable manifolds).
* [M. Mescher, *Perturbed gradient flow trees and A∞-algebra structures on Morse cochain
  complexes*, arXiv:1611.07916][Mescher2016], Appendix A.1.
-/

public section

open Module TauCeti
open Bundle
open scoped Manifold ContDiff

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x))
  {f : M → ℝ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f)

/-- The **unstable tangent space** at `p` of the negative gradient flow of `f` for the metric `g`:
the span of the tangent cone at `p` of the unstable set of `p`. At a nondegenerate critical point
it has dimension the Morse index (`finrank_unstableTangent`). -/
noncomputable def unstableTangent (p : M) : Submodule ℝ (TangentSpace 𝓘(ℝ, E) p) :=
  Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet p) p : Set E)

/-- The defining formula of `SymplecticGeometry.unstableTangent`. -/
theorem unstableTangent_def (p : M) :
    unstableTangent g hf p =
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet p) p : Set E) :=
  (rfl)

variable {g hf} in
/-- **The dimension of the unstable tangent space.** At a nondegenerate critical point `p` of `f`,
the unstable tangent space of the negative gradient flow has dimension the Morse index of `p`. -/
theorem finrank_unstableTangent {p : M} (hp : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p) :
    finrank ℝ (unstableTangent g hf p) = manifoldMorseIndex 𝓘(ℝ, E) f p := by
  rw [unstableTangent_def]
  exact finrank_span_mtangentConeAt_unstableSet_negGradientFlow g hf hp
    (Flow.self_mem_unstableSet_iff.2 (negGradientFlow_eq_self g hf hp.mem_criticalPoints))

/-- The **orientation line** of `p` with coefficients in `R`: the orientation line of the unstable
tangent space at `p`, for orientations indexed by `Fin` of the Morse index. Its elements are the
functions on these orientations that change sign with the orientation; at a nondegenerate critical
point, evaluation at an orientation identifies it with `R` (`Orientation.orientationLineEquiv`,
with `finrank_unstableTangent`). -/
noncomputable abbrev unstableOrientationLine (p : M) (R : Type*) [Ring R] : Submodule R
    (Orientation ℝ (unstableTangent g hf p) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f p)) → R) :=
  orientationLine R ℝ (unstableTangent g hf p) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f p))

end SymplecticGeometry

end
