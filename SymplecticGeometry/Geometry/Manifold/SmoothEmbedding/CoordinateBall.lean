/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.SmoothEmbedding
import SymplecticGeometry.Geometry.Manifold.SmoothEmbedding.LocalDiffeomorph
import TauCeti.Geometry.Manifold.Diffeomorph.NormedSpace
import TauCeti.Geometry.Manifold.LocalDiffeomorph.RadialContraction

/-!
# Coordinate balls on manifolds modelled on a normed space

Let `M` be a manifold without boundary modelled on a finite-dimensional real normed space `E`,
which need not carry an inner product. Every neighbourhood `S` of a point `p` of `M` contains the
image of an open smooth embedding `f : E → M` with `f 0 = p` whose reading in the chart at `p`
has derivative the identity at `0`
(`SymplecticGeometry.exists_isOpenEmbedding_isSmoothEmbedding_hasFDerivAt_chartAt`).

The map is the inverse of the chart at `p` after Tau Ceti's radial contraction
`TauCeti.radialContraction`, which maps `E` diffeomorphically onto a small Euclidean ball about
the chart image `c` of `p` with derivative the identity at `c`, precomposed with the translation
by `c`. It is an injective local diffeomorphism, hence a smooth embedding by
`IsLocalDiffeomorph.isSmoothEmbedding`.

The construction is adapted from the proof of Tau Ceti's
`TauCeti.exists_diffeomorph_modelSpace_of_isInteriorPoint`, which takes the same steps: a radius
from `Euclidean.nhds_basis_ball` in the chart target, the translation `Diffeomorph.smulAdd`, the
radial contraction of parameter `r⁻¹ ^ 2`, and the inverse chart. It differs in what it records:
here the result is an open smooth embedding `E → M`, together with the derivative of its chart
reading at `0`, which Tau Ceti's statement does not give. Tau Ceti's
`TauCeti.exists_isOpenEmbedding_isLocalDiffeomorph` gives coordinate balls on manifolds modelled
on an inner product space, through `univBall`.

## Main results

* `SymplecticGeometry.exists_isOpenEmbedding_isSmoothEmbedding_hasFDerivAt_chartAt`: a coordinate
  ball about `p` inside a given neighbourhood, with derivative the identity at its centre in the
  chart at `p`.

## References

* [M. W. Hirsch, *Differential Topology*][Hirsch1976], Chapter 1.
-/

public section

open scoped Manifold ContDiff
open Set Topology TauCeti

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] {n : ℕ∞ω} [IsManifold 𝓘(ℝ, E) n M]

/-- Let `M` be a `C^n` manifold modelled on a finite-dimensional real normed space `E`, with
`1 ≤ n ≤ ∞`. Every neighbourhood `S` of a point `p` of `M` contains the image of a map
`f : E → M` with `f 0 = p` that is an open embedding and a `C^n` smooth embedding, and whose
reading `chartAt E p ∘ f` in the chart at `p` has derivative the identity at `0`. -/
theorem exists_isOpenEmbedding_isSmoothEmbedding_hasFDerivAt_chartAt (hn₁ : 1 ≤ n) (hn : n ≤ ∞)
    {p : M} {S : Set M} (hS : S ∈ 𝓝 p) :
    ∃ f : E → M, f 0 = p ∧ (∀ x, f x ∈ S) ∧ IsOpenEmbedding f ∧
      Manifold.IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, E) n f ∧
      HasFDerivAt (chartAt E p ∘ f) (ContinuousLinearMap.id ℝ E) 0 := by
  set φ := chartAt E p
  set c := φ p
  have hc : c ∈ φ.target := φ.map_source (mem_chart_source E p)
  have hT : φ.target ∩ φ.symm ⁻¹' S ∈ 𝓝 c :=
    Filter.inter_mem (φ.open_target.mem_nhds hc) ((φ.continuousAt_symm hc).preimage_mem_nhds
      (by rwa [φ.left_inv (mem_chart_source E p)]))
  obtain ⟨r, hr, hrT⟩ := Euclidean.nhds_basis_ball.mem_iff.1 hT
  -- The radial contraction about `c` onto `Euclidean.ball c r`, after the translation by `c`.
  set g : E → E := fun x ↦ radialContraction c (r⁻¹ ^ 2) (x + c)
  have hgT (x : E) : g x ∈ φ.target ∩ φ.symm ⁻¹' S := hrT (radialContraction_mem_ball _ _ hr)
  have hg : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) n g := by
    have ht : ⇑(Diffeomorph.smulAdd n (1 : ℝ) c one_ne_zero) = (· + c) := by
      funext x
      simp [Diffeomorph.smulAdd_apply]
    intro x
    have := ((Diffeomorph.smulAdd n (1 : ℝ) c one_ne_zero).isLocalDiffeomorph x).comp
      (hg := isLocalDiffeomorph_radialContraction c hn (κ := r⁻¹ ^ 2) (by positivity) _)
    rwa [ht] at this
  have hginj : Function.Injective g := fun x y h ↦ by
    simpa using (isEmbedding_radialContraction c (κ := r⁻¹ ^ 2) (by positivity)).injective h
  have hf : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) n (φ.symm ∘ g) := fun x ↦
    (hg x).comp (hg := φ.isLocalDiffeomorphAt_symm_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas p) (hgT x).1)
  have hfinj : Function.Injective (φ.symm ∘ g) := fun x y h ↦
    hginj (φ.symm.injOn (hgT x).1 (hgT y).1 h)
  have hφg : chartAt E p ∘ (φ.symm ∘ g) = g := funext fun x ↦ φ.right_inv (hgT x).1
  refine ⟨φ.symm ∘ g, ?_, fun x ↦ (hgT x).2,
    .of_continuous_injective_isOpenMap hf.contMDiff.continuous hfinj hf.isOpenMap,
    hf.isSmoothEmbedding hn₁ hfinj, ?_⟩
  · simpa [g] using φ.left_inv (mem_chart_source E p)
  · rw [hφg]
    have h : HasFDerivAt (radialContraction c (r⁻¹ ^ 2)) (ContinuousLinearMap.id ℝ E) (0 + c) := by
      rw [zero_add]
      exact hasFDerivAt_radialContraction_self c _
    simpa [g, Function.comp_def] using h.comp (0 : E) ((hasFDerivAt_id (0 : E)).add_const c)

end SymplecticGeometry

end
