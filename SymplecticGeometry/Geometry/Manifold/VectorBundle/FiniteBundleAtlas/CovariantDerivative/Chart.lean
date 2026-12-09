/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Chart
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.FiniteBundleAtlas.CovariantDerivative

/-!
# Covariant derivatives read in the charts of a finite bundle atlas

Let `A` be a finite bundle atlas of a real vector bundle `V → M` over a manifold modelled on a
real normed space `E`, and let `cov` be a covariant derivative on `V`. Read in chart `i`, through
the preferred trivializations of the tangent bundle and of `V` at the centre of the chart
(`TauCeti.FiniteBundleAtlas.coord_tangentHom`), it is

`(cov s)ᵢ = d sᵢ + Γᵢ sᵢ`,

where `sᵢ = A.coord i s` is the reading of the section and `Γᵢ = A.chartZeroOrder cov i` is Tau
Ceti's zeroth-order term of chart `i`, the reading of `cov` on the frame of chart `i`.

## Main results

Tau Ceti states this chart formula, the value of `Γᵢ` on a vector `v` as the reading of `cov` on
the section that reads as the constant `v`, and the change of chart, in
`TauCeti/Geometry/Manifold/VectorBundle/FiniteBundleAtlas/CovariantDerivative.lean`
(`IsCovariantDerivativeOn.coord_tangentHom_eq_fderiv_add_chartZeroOrder`,
`IsCovariantDerivativeOn.chartZeroOrder_apply_eq_coord_tangentHom`,
`IsCovariantDerivativeOn.fderiv_coordChangeL_add_chartZeroOrder`). This file adds:

* `IsCovariantDerivativeOn.chartZeroOrder_apply_smul`: for a complex vector bundle, `Γᵢ` commutes
  with a complex scalar with which the covariant derivative commutes.
* `IsCovariantDerivativeOn.contDiffOn_chartZeroOrder_of_isOpen`: the zeroth-order term of a
  covariant derivative that is `C^n` on an open set `u` is `C^n` over `u`, from Tau Ceti's
  `TauCeti.FiniteBundleAtlas.contDiffOn_chartZeroOrder_of_contMDiffCovariantDerivativeOn`.
* `IsCovariantDerivativeOn.exists_norm_chartZeroOrder_apply_le`: the zeroth-order term of a `C^n`
  covariant derivative on `M` is bounded on the closure of the chart image, from Tau Ceti's
  `TauCeti.FiniteBundleAtlas.exists_norm_chartZeroOrder_apply_le_of_continuousOn`.

## References

* [D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix C.1.
-/

public section

open Bundle Module Set TauCeti
open scoped Manifold ContDiff Topology

universe u

namespace IsCovariantDerivativeOn

section Complex

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [NormedSpace ℂ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [∀ x, ContinuousSMul ℂ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [VectorBundle ℂ F V]
  [ContMDiffVectorBundle 1 F V 𝓘(ℝ, E)]
  (A : FiniteBundleAtlas E M F V)
  {cov : (Π x : M, V x) → Π x : M, TangentSpace 𝓘(ℝ, E) x →L[ℝ] V x}

/-- On the image of chart `i`, the zeroth-order term of chart `i` of a covariant derivative on the
base set of the trivialization of chart `i` commutes with a complex scalar `c`, if the covariant
derivative commutes with `c` on the sections differentiable at points of that base set. -/
theorem chartZeroOrder_apply_smul {i : Fin A.n}
    (hcov : IsCovariantDerivativeOn F cov (A.triv i).baseSet) {c : ℂ}
    (hc : ∀ ⦃σ : Π x, V x⦄ ⦃x : M⦄, x ∈ (A.triv i).baseSet →
      MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (fun y ↦ TotalSpace.mk' F y (σ y)) x →
        cov (c • σ) x = c • cov σ x)
    {z : E} (hz : z ∈ A.image i) (v : F) :
    A.chartZeroOrder cov i z (c • v) = c • A.chartZeroOrder cov i z v := by
  have hx : (A.chart i).symm z ∈ (A.triv i).baseSet :=
    A.dom_subset_baseSet i (A.symm_mem_dom hz)
  have hσ := Manifold.mdifferentiableAt_symm_of_mem_baseSet (I := 𝓘(ℝ, E)) v hx
  -- The section reading as the constant `c • v` is `c` times the one reading as `v`.
  have heq : cov (fun x ↦ (A.triv i).symm x (c • v)) ((A.chart i).symm z) =
      cov (c • fun x ↦ (A.triv i).symm x v) ((A.chart i).symm z) := by
    refine hcov.congr_of_eventuallyEq (Manifold.mdifferentiableAt_symm_of_mem_baseSet (c • v) hx)
      (hσ.const_smul_section c) ((A.triv i).open_baseSet.mem_nhds hx) ?_
    filter_upwards [(A.triv i).open_baseSet.mem_nhds hx] with y hy
    rw [Pi.smul_apply, ← (A.triv i).coe_symmₗ (R := ℂ) hy, map_smul]
  rw [hcov.chartZeroOrder_apply_eq_coord_tangentHom hz,
    hcov.chartZeroOrder_apply_eq_coord_tangentHom hz,
    FiniteBundleAtlas.coord_tangentHom, FiniteBundleAtlas.coord_tangentHom, heq, hc hx hσ]
  exact ContinuousLinearMap.inCoordinates_smul _ _

end Complex

section Smooth

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)]
  (A : FiniteBundleAtlas E M F V)
  {cov : (Π x : M, V x) → Π x : M, TangentSpace 𝓘(ℝ, E) x →L[ℝ] V x}
  {n : ℕ∞ω} [ENat.LEInfty n]

/-- **Smoothness of the zeroth-order term.** If a covariant derivative on an open set `u` is `C^n`
there, its zeroth-order term in chart `i` is `C^n` on the points of the chart target lying over
`u` and the base set of the trivialization of chart `i`. -/
theorem contDiffOn_chartZeroOrder_of_isOpen {u : Set M} (hcov : IsCovariantDerivativeOn F cov u)
    (hcovs : ContMDiffCovariantDerivativeOn F n cov u) (hu : IsOpen u) (i : Fin A.n) :
    ContDiffOn ℝ n (A.chartZeroOrder cov i)
      ((A.chart i).target ∩ (A.chart i).symm ⁻¹' ((A.triv i).baseSet ∩ u)) :=
  A.contDiffOn_chartZeroOrder_of_contMDiffCovariantDerivativeOn hu i
    (hcovs.mono_of_isOpen (hcov.mono fun _ hx ↦ hx.2.2)
      ((A.chart i).open_source.inter ((A.triv i).open_baseSet.inter hu)) fun _ hx ↦ hx.2.2)

/-- **Boundedness of the zeroth-order term.** The zeroth-order term in chart `i` of a covariant
derivative on `M` which is `C^n` is bounded on the closure of the image of chart `i`. -/
theorem exists_norm_chartZeroOrder_apply_le (hcov : IsCovariantDerivativeOn F cov univ)
    (hcovs : ContMDiffCovariantDerivativeOn F n cov univ) (i : Fin A.n) :
    ∃ C, ∀ z ∈ closure (A.image i : Set E), ∀ v, ‖A.chartZeroOrder cov i z v‖ ≤ C * ‖v‖ :=
  A.exists_norm_chartZeroOrder_apply_le_of_continuousOn
    ((hcov.mono (subset_univ _)).contDiffOn_chartZeroOrder hcovs).continuousOn

end Smooth

end IsCovariantDerivativeOn

end
