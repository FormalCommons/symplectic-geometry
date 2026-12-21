/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.BirthDeath.Basic
public import TauCeti.Geometry.Manifold.Morse.Cerf.BirthDeathPoint
import Mathlib.Analysis.Calculus.FDeriv.Pow
import SymplecticGeometry.Analysis.Calculus.Morse.BirthDeathNormalForm
import SymplecticGeometry.Geometry.Manifold.Morse.Bott.Chart.Hessian

/-!
# The first three derivatives at a birth–death critical point

For a birth–death chart `φ` of `f` at `x`, with coordinates `L = φ.toMorseBottChart.coord`,
weights `wᵢ` and cubic coordinate `i₀`, the normal form is
`z ↦ f x + (1/2) Σᵢ wᵢ (L z)ᵢ² + (L z)_{i₀}³ / 3`, where `w_{i₀} = 0`. This file computes its second
and third derivatives at every point and reads off the data at the origin that characterize a
birth–death critical point: the differential vanishes, the Hessian is the diagonal form
`Σᵢ wᵢ (L v)ᵢ (L w)ᵢ`, whose kernel is the line spanned by `e = L⁻¹ (Pi.single i₀ 1)`, and the third
derivative takes the value `2` on `(e, e, e)`. So the origin is a birth–death point of the normal
form, in the sense of Tau Ceti's `TauCeti.IsBirthDeathPoint`.

The quadratic part of the second derivative is that of the Morse–Bott chart,
`TauCeti.MorseBottChart.fderiv_fderiv_quadratic_apply`; the cubic term adds the rest.

Since `f` read in the chart of `φ` is the normal form near the origin, the centre `x` of the chart
is a birth–death point of `f` in the sense of Tau Ceti's `TauCeti.IsManifoldBirthDeathPoint`
(`SymplecticGeometry.BirthDeathChart.isManifoldBirthDeathPoint`): Tau Ceti's
`TauCeti.isManifoldBirthDeathPoint_iff_of_mem_maximalAtlas` lets that be read in any chart of the
`C³` maximal atlas, here the chart of `φ`.

## Main declarations

* `SymplecticGeometry.BirthDeathChart.fderiv_fderiv_normalForm_apply`: the second derivative at `z`
  is `(v, w) ↦ Σᵢ wᵢ (L v)ᵢ (L w)ᵢ + 2 (L z)_{i₀} (L v)_{i₀} (L w)_{i₀}`.
* `SymplecticGeometry.BirthDeathChart.fderiv_fderiv_fderiv_normalForm_apply`: the third derivative
  at any point is `(u, v, w) ↦ 2 (L u)_{i₀} (L v)_{i₀} (L w)_{i₀}`.
* `SymplecticGeometry.BirthDeathChart.fderiv_normalForm_zero`,
  `SymplecticGeometry.BirthDeathChart.fderiv_fderiv_normalForm_zero_apply`,
  `SymplecticGeometry.BirthDeathChart.ker_fderiv_fderiv_normalForm_zero` and
  `SymplecticGeometry.BirthDeathChart.fderiv_fderiv_fderiv_normalForm_zero_coord_symm_single`: the
  derivatives at the origin.
* `SymplecticGeometry.BirthDeathChart.isBirthDeathPoint_normalForm`: the origin is a birth–death
  point of the normal form.
* `SymplecticGeometry.BirthDeathChart.isManifoldBirthDeathPoint`: the centre of a birth–death chart
  is a birth–death point of `f`.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012]
* J. Cerf, *La stratification naturelle des espaces de fonctions différentiables réelles et le
  théorème de la pseudo-isotopie*, Publ. Math. IHÉS 39 (1970), 5–173.
-/

public section

open Filter Function Set Topology
open scoped Manifold
open TauCeti

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {f : M → ℝ} {x : M}

namespace BirthDeathChart

variable (φ : BirthDeathChart E f x)

/-- The third derivative of the normal form. -/
private noncomputable def cubicForm : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ :=
  ((2 : ℝ) • φ.toMorseBottChart.coordFun φ.cubicIndex).smulRight
    ((φ.toMorseBottChart.coordFun φ.cubicIndex).smulRight
      (φ.toMorseBottChart.coordFun φ.cubicIndex))

private theorem fderiv_normalForm_eq :
    fderiv ℝ φ.normalForm = fun z ↦ fderiv ℝ φ.toMorseBottChart.quadratic z +
      (φ.toMorseBottChart.coordFun φ.cubicIndex z ^ 2) •
        φ.toMorseBottChart.coordFun φ.cubicIndex := by
  ext z v
  simp [fderiv_normalForm_apply, MorseBottChart.fderiv_quadratic_apply]

private theorem hasFDerivAt_fderiv_normalForm (z : E) :
    HasFDerivAt (fderiv ℝ φ.normalForm)
      ((∑ i, φ.toMorseBottChart.weight i •
        (φ.toMorseBottChart.coordFun i).smulRight (φ.toMorseBottChart.coordFun i)) +
          φ.cubicForm z) z := by
  rw [fderiv_normalForm_eq]
  have hc := (φ.toMorseBottChart.coordFun φ.cubicIndex).hasFDerivAt (x := z)
  convert (φ.toMorseBottChart.hasFDerivAt_fderiv_quadratic z).add
    ((hc.pow 2).smul_const (φ.toMorseBottChart.coordFun φ.cubicIndex)) using 2
  ext v w
  simp [cubicForm, mul_assoc]

private theorem fderiv_fderiv_normalForm_eq :
    fderiv ℝ (fderiv ℝ φ.normalForm) = fun z ↦ (∑ i, φ.toMorseBottChart.weight i •
      (φ.toMorseBottChart.coordFun i).smulRight (φ.toMorseBottChart.coordFun i)) +
        φ.cubicForm z :=
  funext fun z ↦ (φ.hasFDerivAt_fderiv_normalForm z).fderiv

/-- The second derivative of the normal form of a birth–death chart:
`(v, w) ↦ Σᵢ wᵢ (L v)ᵢ (L w)ᵢ + 2 (L z)_{i₀} (L v)_{i₀} (L w)_{i₀}`. -/
theorem fderiv_fderiv_normalForm_apply (z v w : E) :
    fderiv ℝ (fderiv ℝ φ.normalForm) z v w = ∑ i, φ.toMorseBottChart.weight i *
      φ.toMorseBottChart.coord v i * φ.toMorseBottChart.coord w i +
        2 * φ.toMorseBottChart.coord z φ.cubicIndex * φ.toMorseBottChart.coord v φ.cubicIndex *
          φ.toMorseBottChart.coord w φ.cubicIndex := by
  rw [fderiv_fderiv_normalForm_eq, add_apply, add_apply,
    ← (φ.toMorseBottChart.hasFDerivAt_fderiv_quadratic z).fderiv,
    MorseBottChart.fderiv_fderiv_quadratic_apply]
  simp [cubicForm, mul_assoc]

/-- The third derivative of the normal form of a birth–death chart is the same at every point:
`(u, v, w) ↦ 2 (L u)_{i₀} (L v)_{i₀} (L w)_{i₀}`. -/
theorem fderiv_fderiv_fderiv_normalForm_apply (z u v w : E) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ φ.normalForm)) z u v w =
      2 * φ.toMorseBottChart.coord u φ.cubicIndex * φ.toMorseBottChart.coord v φ.cubicIndex *
        φ.toMorseBottChart.coord w φ.cubicIndex := by
  -- The implicit arguments are given: elaborating with them left to unification fails on the
  -- instances of the space of bilinear maps.
  have h : fderiv ℝ (fun z ↦ (∑ i, φ.toMorseBottChart.weight i •
      (φ.toMorseBottChart.coordFun i).smulRight (φ.toMorseBottChart.coordFun i)) +
        φ.cubicForm z) z = φ.cubicForm :=
    (fderiv_const_add (𝕜 := ℝ) (F := E →L[ℝ] E →L[ℝ] ℝ) (f := ⇑φ.cubicForm) (x := z)
      _).trans (ContinuousLinearMap.fderiv (F := E →L[ℝ] E →L[ℝ] ℝ) φ.cubicForm)
  rw [fderiv_fderiv_normalForm_eq, h]
  simp [cubicForm, mul_assoc]

/-- The differential of the normal form of a birth–death chart vanishes at the origin. -/
@[simp]
theorem fderiv_normalForm_zero : fderiv ℝ φ.normalForm 0 = 0 :=
  φ.fderiv_normalForm_eq_zero_iff.2 rfl

/-- The Hessian of the normal form of a birth–death chart at the origin is the diagonal form
`(v, w) ↦ Σᵢ wᵢ (L v)ᵢ (L w)ᵢ` of the weights. -/
theorem fderiv_fderiv_normalForm_zero_apply (v w : E) :
    fderiv ℝ (fderiv ℝ φ.normalForm) 0 v w = ∑ i, φ.toMorseBottChart.weight i *
      φ.toMorseBottChart.coord v i * φ.toMorseBottChart.coord w i := by
  simp [fderiv_fderiv_normalForm_apply]

/-- The kernel of the Hessian at the origin of the normal form of a birth–death chart is the line
spanned by the cubic coordinate vector `L⁻¹ (Pi.single i₀ 1)`. -/
theorem ker_fderiv_fderiv_normalForm_zero :
    (fderiv ℝ (fderiv ℝ φ.normalForm) 0).ker =
      ℝ ∙ φ.toMorseBottChart.coord.symm (Pi.single φ.cubicIndex 1) := by
  ext v
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, Submodule.mem_span_singleton]
  constructor
  · intro hv
    refine ⟨φ.toMorseBottChart.coord v φ.cubicIndex, φ.toMorseBottChart.coord.injective ?_⟩
    ext i
    have h := congr($hv (φ.toMorseBottChart.coord.symm (Pi.single i 1)))
    rw [fderiv_fderiv_normalForm_zero_apply, zero_apply] at h
    simp only [LinearEquiv.apply_symm_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
    rw [map_smul, LinearEquiv.apply_symm_apply, Pi.smul_apply, Pi.single_apply]
    by_cases hi : i = φ.cubicIndex
    · subst hi
      simp
    · simp only [hi, ↓reduceIte, smul_zero]
      exact ((mul_eq_zero.1 h).resolve_left (φ.weight_ne_zero i hi)).symm
  · rintro ⟨a, rfl⟩
    ext w
    simp [fderiv_fderiv_normalForm_zero_apply, Pi.single_apply, φ.weight_cubicIndex]

/-- The third derivative at the origin of the normal form of a birth–death chart takes the value
`2` on the cubic coordinate vector `L⁻¹ (Pi.single i₀ 1)`. -/
theorem fderiv_fderiv_fderiv_normalForm_zero_coord_symm_single :
    fderiv ℝ (fderiv ℝ (fderiv ℝ φ.normalForm)) 0
      (φ.toMorseBottChart.coord.symm (Pi.single φ.cubicIndex 1))
      (φ.toMorseBottChart.coord.symm (Pi.single φ.cubicIndex 1))
      (φ.toMorseBottChart.coord.symm (Pi.single φ.cubicIndex 1)) = 2 := by
  simp [fderiv_fderiv_fderiv_normalForm_apply]

/-- The origin is a birth–death point (`TauCeti.IsBirthDeathPoint`) of the normal form of a
birth–death chart. -/
theorem isBirthDeathPoint_normalForm : IsBirthDeathPoint φ.normalForm 0 :=
  .of_ker_eq_span_singleton (φ.contDiff_normalForm.contDiffAt.of_le (by simp))
    φ.fderiv_normalForm_zero φ.ker_fderiv_fderiv_normalForm_zero (by
      rw [fderiv_fderiv_fderiv_normalForm_zero_coord_symm_single]
      norm_num)

include φ in
/-- **The centre of a birth–death chart is a birth–death point.** If `f` has a birth–death chart
at `x`, then `x` is a birth–death point of `f` (`TauCeti.IsManifoldBirthDeathPoint`): in the
preferred chart at `x`, the reading of `f` has a critical point whose Hessian has a line `ℝ ∙ e`
as kernel, with nonzero cubic term on `(e, e, e)`. -/
theorem isManifoldBirthDeathPoint [IsManifold 𝓘(ℝ, E) 3 M] :
    IsManifoldBirthDeathPoint 𝓘(ℝ, E) f x := by
  set ψ := φ.toMorseBottChart.toChart
  have hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 3 M :=
    IsManifold.maximalAtlas_subset_of_le (by simp) φ.toMorseBottChart.mem_maximalAtlas
  have hx : x ∈ ψ.source := φ.toMorseBottChart.mem_source
  have hψx : ψ x = 0 := φ.toMorseBottChart.apply_self
  have heq : φ.normalForm =ᶠ[𝓝 (ψ x)] f ∘ ψ.symm :=
    Filter.eventuallyEq_of_mem (ψ.open_target.mem_nhds (ψ.map_source hx))
      fun z hz ↦ (φ.eqOn_comp_symm_normalForm hz).symm
  have key : IsBirthDeathPoint (f ∘ ψ.symm) (ψ x) := by
    rw [hψx] at heq ⊢
    exact φ.isBirthDeathPoint_normalForm.congr_of_eventuallyEq heq
  rw [isManifoldBirthDeathPoint_iff_of_mem_maximalAtlas hψ hx]
  simpa using key

end BirthDeathChart

end SymplecticGeometry

end
