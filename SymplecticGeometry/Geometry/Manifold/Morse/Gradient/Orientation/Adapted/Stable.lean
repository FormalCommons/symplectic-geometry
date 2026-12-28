/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Orientation.Stable
public import TauCeti.Geometry.Manifold.Morse.Boundary.Integral
public import TauCeti.Geometry.Manifold.Morse.PseudoGradient.Gradient
public import TauCeti.Geometry.Manifold.Morse.Stable.Frame
import SymplecticGeometry.Analysis.Normed.Module.Orientation
import SymplecticGeometry.Geometry.Manifold.Flow.TangentCone
import TauCeti.LinearAlgebra.Orientation.Basic

/-!
# The coorientations of the stable manifolds against Tau Ceti's normal coordinates
-/

public section

open Bundle TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x))
  {f : M → ℝ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f)
  {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {hX : IsAdaptedPseudoGradient f X}
  (hXg : hX.flow = negGradientFlow g hf) {q : M}
  {φ : MorseChart E f q}
  (hφ : ∀ y ∈ φ.toChart.source, φ.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart y (X y)) =
    fun i ↦ -(φ.weight i * φ.coord (φ.toChart y) i))

variable (hX φ) in
/-- Tau Ceti's normal coordinates at `y`, as a linear map on the model space, the type of the
spans of tangent cones. -/
private noncomputable def stableNormalModel (y : M) : E →ₗ[ℝ] ({i // φ.weight i < 0} → ℝ) where
  toFun v := hX.stableNormal φ y v
  map_add' := map_add (hX.stableNormal φ y)
  map_smul' := map_smul (hX.stableNormal φ y)

include hXg hφ in
/-- At a point `y` of the stable set of `q` for the negative gradient flow, the kernel of Tau
Ceti's normal coordinates is the span of the tangent cone of the stable set at `y`. -/
private theorem ker_stableNormal_eq_span_mtangentConeAt {y : M}
    (hy : y ∈ (negGradientFlow g hf).stableSet q) :
    LinearMap.ker (stableNormalModel hX φ y) =
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).stableSet q) y) := by
  ext v
  rw [LinearMap.mem_ker, ← hXg]
  exact IsAdaptedPseudoGradient.stableNormal_eq_zero_iff hφ (hXg ▸ hy) v

include hXg hφ in
/-- **The normal coordinates as an isomorphism on the normal space of the stable manifold.**
For an adapted pseudo-gradient `X` whose flow is the negative gradient flow of `f`, a Morse chart
`φ` at `q` in which `X` is linear, and a point `y` of the stable set of `q`, Tau Ceti's normal
coordinates `hX.stableNormal φ y`, which vanish exactly on the span of the tangent cone of the
stable set at `y`, as a linear isomorphism from the quotient by that span onto the coordinates
of negative weight of `φ`. -/
noncomputable def stableSetNormalEquiv {y : M} (hy : y ∈ (negGradientFlow g hf).stableSet q) :
    (TangentSpace 𝓘(ℝ, E) y ⧸
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).stableSet q) y)) ≃ₗ[ℝ]
      ({i // φ.weight i < 0} → ℝ) :=
  (Submodule.quotEquivOfEq _ _
    (ker_stableNormal_eq_span_mtangentConeAt g hf hXg hφ hy).symm).trans
    ((stableNormalModel hX φ y).quotKerEquivOfSurjective
      (IsAdaptedPseudoGradient.surjective_stableNormal_of_mem hφ (hXg ▸ hy)))

/-- The value of `SymplecticGeometry.stableSetNormalEquiv` on the class of a tangent vector is
its normal coordinates. -/
@[simp]
theorem stableSetNormalEquiv_mk {y : M} (hy : y ∈ (negGradientFlow g hf).stableSet q)
    (v : TangentSpace 𝓘(ℝ, E) y) :
    stableSetNormalEquiv g hf hXg hφ hy (Submodule.Quotient.mk v) = hX.stableNormal φ y v :=
  (rfl)

end SymplecticGeometry

end
