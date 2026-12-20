/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Dynamics.Flow
public import TauCeti.Geometry.Manifold.TangentCone.Basic
import SymplecticGeometry.Dynamics.Flow.Invariant
import TauCeti.Dynamics.Flow.Diffeomorph
import TauCeti.Geometry.Manifold.TangentCone.Diffeomorph
import TauCeti.LinearAlgebra.Dimension.RankNullity

/-!
# Tangent cones of invariant sets of a flow

Let `Φ` be a flow on a manifold `M` whose orbits are integral curves of a vector field `X`, and
`S` a set invariant under `Φ`. This file shows that `X` is tangent to `S`, and draws the
consequence for the levels of a function `f` whose differential does not vanish on `X`. It also
shows that when the time maps of `Φ` are `C^n`, `n ≠ 0`, their differentials carry the tangent
space of `S` at a point onto its tangent space at the image of that point.

## Main results

In the namespace `Flow`:

* `mem_mtangentConeAt_of_isInvariant`: at a point `y ∈ S`, the vector `X y` lies in the tangent
  cone of `S` at `y`, since the orbit of `y` stays in `S`;
* `span_mtangentConeAt_sup_ker_eq_top_of_isInvariant`: if `df_y (X y) ≠ 0`, then the tangent
  space of `S` at `y` and the kernel of `df_y` span the tangent space of `M`;
* `finrank_span_mtangentConeAt_inf_ker_add_one_of_isInvariant`: if `df_y (X y) ≠ 0`, cutting the
  tangent space of `S` at `y` by the kernel of `df_y` drops one dimension;
* `span_mtangentConeAt_apply`: if the time maps of `Φ` are `C^n`, `n ≠ 0`, the differential of
  `Φ t` at `y` carries the tangent space of `S` at `y` onto its tangent space at `Φ t y`.

## Implementation notes

The first three are the statements, for any flow whose orbits are integral curves of `X`, of Tau
Ceti's
`TauCeti.IsBottAdaptedPseudoGradient.mem_mtangentConeAt_of_isInvariant`,
`TauCeti.IsBottAdaptedPseudoGradient.span_mtangentConeAt_sup_ker_eq_top_of_isInvariant` and
`TauCeti.IsBottAdaptedPseudoGradient.finrank_span_mtangentConeAt_inf_ker_add_one_of_isInvariant`
(`TauCeti.Geometry.Manifold.Morse.Bott.LevelCrossing`), which are stated for the flow of an
adapted Morse–Bott pseudo-gradient; the proofs are theirs. The first is also
`TauCeti.IsAdaptedPseudoGradient.mem_mtangentConeAt_of_isInvariant`
(`TauCeti.Geometry.Manifold.Morse.Stable.Transversality`), for an adapted pseudo-gradient.

`span_mtangentConeAt_apply` is the manifold form of Tau Ceti's `Flow.span_tangentConeAt_apply`
(`TauCeti.Dynamics.Flow.TangentCone`), which is stated on a normed space. Its proof is that of the
library's `TauCeti.IsBottAdaptedPseudoGradient.span_mtangentConeAt_flow_apply`
(`SymplecticGeometry.Geometry.Manifold.Morse.Stable.Tangent`), stated there for the flow of an
adapted Morse–Bott pseudo-gradient: Tau Ceti's `Diffeomorph.map_span_mtangentConeAt_preimage`
applied to the time diffeomorphism `Flow.toDiffeomorph`.
-/

public section

open Filter TauCeti
open scoped Manifold

namespace Flow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {Φ : Flow ℝ M} {X : (x : M) → TangentSpace I x} {S : Set M} {y : M}

/-- **The field is tangent to the invariant sets of its flow.** If the orbits of `Φ` are integral
curves of `X` and `S` is invariant under `Φ`, then at each point `y ∈ S` the vector `X y` lies in
the tangent cone of `S` at `y`. -/
theorem mem_mtangentConeAt_of_isInvariant (hΦ : ∀ x, IsMIntegralCurve (fun t ↦ Φ t x) X)
    (hS : IsInvariant Φ S) (hy : y ∈ S) : X y ∈ mtangentConeAt I S y := by
  have h := ((hΦ y).isMIntegralCurveAt 0).mem_mtangentConeAt (s := S)
    (Eventually.of_forall fun t ↦ hS t hy)
  rwa [Flow.map_zero_apply] at h

/-- **Levels are transverse to invariant sets where the field crosses them.** If the orbits of `Φ`
are integral curves of `X`, `S` is invariant under `Φ`, `y ∈ S` and `df_y (X y) ≠ 0`, then the
tangent space of `S` at `y` and the kernel of `df_y`, the tangent space of the level of `f`
through `y`, span the tangent space of `M`. -/
theorem span_mtangentConeAt_sup_ker_eq_top_of_isInvariant
    (hΦ : ∀ x, IsMIntegralCurve (fun t ↦ Φ t x) X) (hS : IsInvariant Φ S) (hy : y ∈ S)
    {f : M → ℝ} (hf : mvfderiv I f y (X y) ≠ 0) :
    Submodule.span ℝ (mtangentConeAt I S y) ⊔ (mvfderiv I f y).ker = ⊤ := by
  have hmem := Submodule.subset_span (R := ℝ) (mem_mtangentConeAt_of_isInvariant hΦ hS hy)
  exact top_unique ((LinearMap.span_singleton_sup_ker_eq_top _ hf).ge.trans
    (sup_le_sup_right ((Submodule.span_singleton_le_iff_mem _ _).2 hmem) _))

/-- **A level cuts an invariant set in one dimension less.** If the orbits of `Φ` are integral
curves of `X`, `S` is invariant under `Φ`, `y ∈ S` and `df_y (X y) ≠ 0`, then cutting the tangent
space of `S` at `y` by the hyperplane `ker df_y`, which misses `X y`, drops one dimension. -/
theorem finrank_span_mtangentConeAt_inf_ker_add_one_of_isInvariant [FiniteDimensional ℝ E]
    (hΦ : ∀ x, IsMIntegralCurve (fun t ↦ Φ t x) X) (hS : IsInvariant Φ S) (hy : y ∈ S)
    {f : M → ℝ} (hf : mvfderiv I f y (X y) ≠ 0) :
    Module.finrank ℝ ↥(Submodule.span ℝ (mtangentConeAt I S y) ⊓ (mvfderiv I f y).ker) + 1 =
      Module.finrank ℝ (Submodule.span ℝ (mtangentConeAt I S y)) :=
  LinearMap.finrank_inf_ker_add_one_of_apply_ne_zero _
    (Submodule.subset_span (R := ℝ) (mem_mtangentConeAt_of_isInvariant hΦ hS hy)) hf

omit [IsManifold I 1 M] in
/-- **The time maps carry the tangent spaces of an invariant set along the flow.** If the time
maps of `Φ` are `C^n` with `n ≠ 0` and `S` is invariant under `Φ`, then the differential of `Φ t`
at `y` carries the span of the tangent cone of `S` at `y` onto the span of the tangent cone of `S`
at `Φ t y`. -/
theorem span_mtangentConeAt_apply {n : WithTop ℕ∞} (hΦd : ∀ t, ContMDiff I I n (Φ t))
    (hn : n ≠ 0) (hS : IsInvariant Φ S) (t : ℝ) (y : M) :
    Submodule.span ℝ (mtangentConeAt I S (Φ t y)) =
      (Submodule.span ℝ (mtangentConeAt I S y)).map
        ((mfderiv I I (Φ t) y).toLinearMap : E →ₗ[ℝ] E) := by
  have h := (Φ.toDiffeomorph hΦd t).map_span_mtangentConeAt_preimage hn S y
  rw [Flow.coe_toDiffeomorph, hS.preimage_flow_eq t] at h
  exact h.symm

end Flow

end
