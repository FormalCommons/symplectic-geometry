/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import TauCeti.Geometry.Manifold.Morse.CriticalPoints
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Pi.Basic
import SymplecticGeometry.Analysis.Calculus.Morse.RealPart.Perturbation
import SymplecticGeometry.Geometry.Manifold.Complex.HolomorphicCoordinates
import SymplecticGeometry.Geometry.Manifold.Morse.Hessian
import TauCeti.Geometry.Manifold.Complex.Analytic
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart

/-!
# Generic perturbations by holomorphic coordinates

Let `M` be a complex manifold modelled on a finite-dimensional complex normed space `E`, with
`n = dim_ℂ E`, let `K ⊆ U ⊆ M` with `U` open and `K` compact, and let `g` and `h i`, for `i` in a
finite type `ι` with `n` elements, be holomorphic functions on `U` whose differentials `dh i`
are jointly injective at every point of `K`. This file shows that for almost every `a : ι → ℂ`,
for an additive Haar measure on `ι → ℂ`, every critical point in `K` of the real part of
`g + ∑ i, a i * h i` is nondegenerate, for the underlying real manifold; in particular such `a`
are dense.

Near each point of `K` the functions `h i` are holomorphic coordinates, after a linear change of
variables (`SymplecticGeometry.exists_mem_maximalAtlas_eqOn_of_injective_mfderiv_pi`). In such a
chart `e`, the function `g + ∑ i, a i * h i` reads `g ∘ e.symm + ℓ_a`, where `a ↦ ℓ_a` is a linear
isomorphism from `ι → ℂ` onto `E →L[ℂ] ℂ` (built from Tau Ceti's
`TauCeti.piRingContinuousLinearEquiv` and `ContinuousLinearEquiv.arrowCongr`), so it carries an
additive Haar measure to one (`ContinuousLinearEquiv.isAddHaarMeasure_map`). The model-space
statement `DifferentiableOn.ae_hasNondegenerateCriticalPointsOn_re_add` then gives the result on
the chart, since holomorphic charts belong to the maximal `C²` atlas of the underlying real
manifold (`IsManifold.maximalAtlas_subset_restrictScalars_of_ne_zero`), in which critical points
(`TauCeti.mfderiv_eq_zero_iff_of_eqOn`) and their nondegeneracy
(`TauCeti.isManifoldNondegenerateCriticalPoint_modelWithCornersSelf_iff_of_mem_maximalAtlas`) can be
read. Finitely many charts cover `K`, and a finite union of null sets is null. These steps, a
model-space statement read in charts and then a cover, follow Tau Ceti's proof of
`TauCeti.ae_forall_isManifoldNondegenerateCriticalPoint_norm_sq_sub_comp`, which treats the
squared distance to a point along an immersion with countably many charts. This is the Sard
argument that makes the real part of a generic linear combination of coordinates a Morse function,
as in [Milnor1963], Section 6, and [GuilleminPollack1974], Chapter 1, Section 7.

## Main results

* `SymplecticGeometry.ae_isManifoldNondegenerateCriticalPoint_re_add_sum_mul`: for almost every
  `a`, every critical point in `K` of `Re (g + ∑ i, a i * h i)` is nondegenerate.
* `SymplecticGeometry.dense_setOf_isManifoldNondegenerateCriticalPoint_re_add_sum_mul`: the set of
  such `a` is dense in `ι → ℂ`.

## References

* [J. Milnor, *Morse Theory*][Milnor1963], Princeton University Press, 1963.
* [V. Guillemin, A. Pollack, *Differential Topology*][GuilleminPollack1974], Prentice-Hall, 1974.
-/

public section

open Function MeasureTheory Set TauCeti
open scoped Manifold Topology

namespace SymplecticGeometry

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) 1 M]
  {ι : Type*} [Fintype ι] (hι : Fintype.card ι = Module.finrank ℂ E)
  (μ : Measure (ι → ℂ)) [μ.IsAddHaarMeasure]
  {U K : Set M} {g : M → ℂ} {h : ι → M → ℂ}

include hι

/-- The local statement: near a point of `U` where the differentials of the `h i` are jointly
injective, the conclusion of `ae_isManifoldNondegenerateCriticalPoint_re_add_sum_mul` holds. -/
private theorem exists_mem_nhds_ae_isManifoldNondegenerateCriticalPoint (hU : IsOpen U)
    (hg : MDifferentiableOn 𝓘(ℂ, E) 𝓘(ℂ) g U) (hh : ∀ i, MDifferentiableOn 𝓘(ℂ, E) 𝓘(ℂ) (h i) U)
    {x : M} (hx : x ∈ U) (hinj : Injective fun v i ↦ mfderiv 𝓘(ℂ, E) 𝓘(ℂ) (h i) x v) :
    ∃ W ∈ 𝓝 x, ∀ᵐ a ∂μ, ∀ y ∈ W,
      y ∈ criticalPoints 𝓘(ℝ, E) (fun y ↦ (g y + ∑ i, a i * h i y).re) →
        IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) (fun y ↦ (g y + ∑ i, a i * h i y).re) y := by
  classical
  have : IsManifold 𝓘(ℂ, E) 2 M := IsManifold.of_ne_zero 2 one_ne_zero inferInstance
  have : IsManifold 𝓘(ℝ, E) 2 M :=
    IsManifold.restrictScalars_of_ne_zero 2 one_ne_zero ‹IsManifold 𝓘(ℂ, E) 1 M›
  have : IsManifold 𝓘(ℝ, E) 1 M :=
    IsManifold.restrictScalars_of_ne_zero 1 one_ne_zero ‹IsManifold 𝓘(ℂ, E) 1 M›
  let L : (ι → ℂ) ≃L[ℂ] E :=
    ContinuousLinearEquiv.ofFinrankEq ((Module.finrank_fintype_fun_eq_card ℂ).trans hι)
  -- A holomorphic chart `e = L ∘ (h i)ᵢ` at `x`, with source in `U`.
  obtain ⟨e, he, hxe, heU, heq⟩ := exists_mem_maximalAtlas_eqOn_of_injective_mfderiv_pi (n := 2)
    hh (hU.mem_nhds hx) hinj L (hU.mem_nhds hx)
  have he1 : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) 1 M :=
    IsManifold.maximalAtlas_subset_of_le (by norm_num) he
  have heR : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 2 M :=
    IsManifold.maximalAtlas_subset_restrictScalars_of_ne_zero 2 (by simp) he
  have heR1 : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M :=
    IsManifold.maximalAtlas_subset_of_le (by norm_num) heR
  -- The linear isomorphism `a ↦ ℓ_a`, `ℓ_a w = ∑ i, (L.symm w) i * a i`: a functional on `ι → ℂ`
  -- given by its values on the standard basis, read through `L`.
  let Ψ : (ι → ℂ) ≃L[ℂ] (E →L[ℂ] ℂ) :=
    (piRingContinuousLinearEquiv ℂ _ ℂ).symm.trans (L.arrowCongr (.refl ℂ ℂ))
  have hΨ (a : ι → ℂ) (w : E) : Ψ a w = ∑ i, L.symm w i * a i := by
    simp [Ψ]
  -- The model-space step for `G = g ∘ e.symm` on `e.target`, pulled back along `Ψ`.
  set G : E → ℂ := g ∘ e.symm
  have hG : DifferentiableOn ℂ G e.target := fun w hw ↦ by
    have hwU := heU (e.map_target hw)
    exact (mdifferentiableAt_iff_differentiableAt.1 (((hg _ hwU).mdifferentiableAt
      (hU.mem_nhds hwU)).comp w (mdifferentiableAt_symm_of_mem_maximalAtlas he1 hw)))
      |>.differentiableWithinAt
  let : MeasurableSpace (E →L[ℂ] ℂ) := borel _
  have : BorelSpace (E →L[ℂ] ℂ) := ⟨rfl⟩
  have := Ψ.isAddHaarMeasure_map μ
  have hmodel := (Ψ.toHomeomorph.measurableEmbedding.ae_map_iff (μ := μ)).1
    (hG.ae_hasNondegenerateCriticalPointsOn_re_add (μ.map Ψ) e.open_target)
  simp only [ContinuousLinearEquiv.coe_toHomeomorph] at hmodel
  refine ⟨e.source, e.open_source.mem_nhds hxe, ?_⟩
  filter_upwards [hmodel] with a ha y hy hcrit
  -- On the source of `e`, the function is the model-space function read through `e`.
  have hfm : EqOn (fun y ↦ (g y + ∑ i, a i * h i y).re)
      ((fun w ↦ (G w + Ψ a w).re) ∘ e) e.source := fun y hy ↦ by
    simp only [comp_apply, G, e.left_inv hy, hΨ]
    simp_rw [heq y hy, L.symm_apply_apply, mul_comm]
  have hnd := hasNondegenerateCriticalPointsOn_iff.1 ha (e.map_source hy)
    ((mfderiv_eq_zero_iff_of_eqOn heR1 hfm hy).1
      (mem_criticalPoints_iff_mfderiv_eq_zero.1 hcrit))
  rw [isManifoldNondegenerateCriticalPoint_modelWithCornersSelf_iff_of_mem_maximalAtlas heR hy]
  refine hnd.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem
    (e.open_target.mem_nhds (e.map_source hy)) fun w hw ↦ ?_)
  simp only [comp_apply, hfm (e.map_target hw), e.right_inv hw]

/-- **Generic perturbations by holomorphic coordinates are Morse.** Let `M` be a complex manifold
modelled on a finite-dimensional complex normed space `E`, `n = dim_ℂ E`, `U ⊆ M` open and
`K ⊆ U` compact. Let `ι` be a finite type with `n` elements, and let `g` and
`h i`, `i : ι`, be holomorphic on `U`, with the differentials
`v ↦ (mfderiv (h i) x v)ᵢ` injective at every `x ∈ K`. Then for almost every `a : ι → ℂ`,
for an additive Haar measure `μ`, every critical point in `K` of the real function
`x ↦ Re (g x + ∑ i, a i * h i x)` is nondegenerate, for the underlying real manifold. -/
theorem ae_isManifoldNondegenerateCriticalPoint_re_add_sum_mul (hU : IsOpen U)
    (hK : IsCompact K) (hKU : K ⊆ U) (hg : MDifferentiableOn 𝓘(ℂ, E) 𝓘(ℂ) g U)
    (hh : ∀ i, MDifferentiableOn 𝓘(ℂ, E) 𝓘(ℂ) (h i) U)
    (hinj : ∀ x ∈ K, Injective fun v i ↦ mfderiv 𝓘(ℂ, E) 𝓘(ℂ) (h i) x v) :
    ∀ᵐ a ∂μ, ∀ x ∈ K,
      x ∈ criticalPoints 𝓘(ℝ, E) (fun y ↦ (g y + ∑ i, a i * h i y).re) →
        IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) (fun y ↦ (g y + ∑ i, a i * h i y).re) x := by
  -- Finitely many of the neighbourhoods given by the local statement cover `K`.
  choose! W hW hae using fun x (hx : x ∈ K) ↦
    exists_mem_nhds_ae_isManifoldNondegenerateCriticalPoint hι μ hU hg hh (hKU hx) (hinj x hx)
  obtain ⟨t, htK, hKt⟩ := hK.elim_nhds_subcover W hW
  filter_upwards [(Filter.eventually_all_finset t).2 fun x hx ↦ hae x (htK x hx)]
    with a ha x hx
  obtain ⟨y, hyt, hxy⟩ := mem_iUnion₂.1 (hKt hx)
  exact ha y hyt x hxy

/-- **Generic perturbations by holomorphic coordinates are dense.** Under the hypotheses of
`ae_isManifoldNondegenerateCriticalPoint_re_add_sum_mul`, the coefficients `a : ι → ℂ` for which
every critical point in `K` of `x ↦ Re (g x + ∑ i, a i * h i x)` is nondegenerate are dense in
`ι → ℂ`. -/
theorem dense_setOf_isManifoldNondegenerateCriticalPoint_re_add_sum_mul (hU : IsOpen U)
    (hK : IsCompact K) (hKU : K ⊆ U) (hg : MDifferentiableOn 𝓘(ℂ, E) 𝓘(ℂ) g U)
    (hh : ∀ i, MDifferentiableOn 𝓘(ℂ, E) 𝓘(ℂ) (h i) U)
    (hinj : ∀ x ∈ K, Injective fun v i ↦ mfderiv 𝓘(ℂ, E) 𝓘(ℂ) (h i) x v) :
    Dense {a : ι → ℂ | ∀ x ∈ K,
      x ∈ criticalPoints 𝓘(ℝ, E) (fun y ↦ (g y + ∑ i, a i * h i y).re) →
        IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) (fun y ↦ (g y + ∑ i, a i * h i y).re) x} :=
  Measure.dense_of_ae (μ := Measure.addHaar)
    (ae_isManifoldNondegenerateCriticalPoint_re_add_sum_mul hι _ hU hK hKU hg hh hinj)

end SymplecticGeometry

end
