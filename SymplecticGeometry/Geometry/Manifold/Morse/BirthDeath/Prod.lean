/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.BirthDeath.Basic
public import TauCeti.Geometry.Manifold.Morse.Prod

/-!
# Birth–death charts and generalized Morse functions on a product

Let `f : M → ℝ` and `g : N → ℝ`. If `φ` is a birth–death chart for `f` at `x` and `ψ` is a Morse
chart for `g` at `y`, then the product chart, with the coordinates of `φ` followed by those of `ψ`,
is a birth–death chart for the separated sum `f ∘ Prod.fst + g ∘ Prod.snd` at `(x, y)`: its
quadratic part is the separated sum of the quadratic part of `φ` and of `g`, and its cubic
coordinate is that of `φ`.

It follows that the separated sum of a generalized Morse function and a Morse function is
generalized Morse. The second function must be Morse: the sum of two cubics `a³/3 + b³/3` on `ℝ²`
has a critical point at the origin whose Hessian vanishes, which is neither nondegenerate nor of
birth–death type.

As in Tau Ceti's `TauCeti.Geometry.Manifold.Morse.Prod`, the product `M × N` carries the product
charts with values in `E × E'` (`TauCeti.chartedSpaceProd`, a local instance), so that
birth–death charts and generalized Morse functions are read for the model `𝓘(ℝ, E × E')`.

`BirthDeathChart.prodMorseChart` and the proof of `BirthDeathChart.index_prodMorseChart` are
adapted from `TauCeti.MorseChart.prod` in `TauCeti.Geometry.Manifold.Morse.Prod`: the same product
of Morse–Bott charts, the same split of the weights along `TauCeti.MorseBottChart.prodIndexEquiv`
and the same count of negative weights, with a birth–death chart in place of the first Morse chart.

## Main declarations

In this list, names without the prefix `TauCeti.` are in the namespace `SymplecticGeometry`.

* `BirthDeathChart.prodMorseChart`: the product of a birth–death chart for `f` and a Morse chart
  (`TauCeti.MorseChart`) for `g`, a birth–death chart for the separated sum, built on the product
  of the Morse–Bott charts (`TauCeti.MorseBottChart.prod`).
* `BirthDeathChart.index_prodMorseChart`: its index is the sum of the index of the birth–death
  chart and the Morse index of `g`.
* `IsGeneralizedMorse.comp_fst_add_comp_snd_chartedSpaceProd`: the separated sum of a generalized
  Morse function and a Morse function is generalized Morse.

## Implementation notes

The critical points of the separated sum are the pairs of critical points
(`TauCeti.criticalPoints_comp_fst_add_comp_snd_chartedSpaceProd`). At a pair of nondegenerate
critical points, the sum is nondegenerate by
`TauCeti.IsManifoldNondegenerateCriticalPoint.comp_fst_add_comp_snd`, as in
`TauCeti.IsMorse.comp_fst_add_comp_snd_chartedSpaceProd`. At a pair whose first entry is a
birth–death centre, the Morse lemma (`TauCeti.IsMorse.nonempty_morseChart`) gives a Morse chart
for `g`, and the product chart above is a birth–death chart for the sum.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012]
-/

public section

open Function Set
open scoped ContDiff Manifold
open TauCeti

namespace SymplecticGeometry

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {M N : Type*} [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N]
  [ChartedSpace E' N] {f : M → ℝ} {g : N → ℝ}

attribute [local instance low] chartedSpaceProd

attribute [local instance] isManifold_chartedSpaceProd

namespace BirthDeathChart

variable [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E') ∞ N] {x : M} {y : N}

-- The body is exposed so that `prodMorseChart_toMorseBottChart` typechecks: its right side is a
-- Morse–Bott chart of `φ.quadraticPart ∘ Prod.fst + g ∘ Prod.snd`, which must be the quadratic
-- part of `φ.prodMorseChart ψ` by unfolding.
/-- **The product of a birth–death chart and a Morse chart.** If `φ` is a birth–death chart for `f`
at `x` and `ψ` a Morse chart for `g` at `y`, the product chart, with the coordinates and weights of
`φ` followed by those of `ψ`, is a birth–death chart for the separated sum
`f ∘ Prod.fst + g ∘ Prod.snd` at `(x, y)`. Its quadratic part is the separated sum of the quadratic
part of `φ` and of `g`, and its cubic coordinate is that of `φ`. -/
@[expose] noncomputable def prodMorseChart (φ : BirthDeathChart E f x) (ψ : MorseChart E' g y) :
    BirthDeathChart (E × E') (f ∘ Prod.fst + g ∘ Prod.snd) (x, y) :=
  haveI := φ.toMorseBottChart.finiteDimensional
  haveI := ψ.finiteDimensional
  { quadraticPart := φ.quadraticPart ∘ Prod.fst + g ∘ Prod.snd
    toMorseBottChart := φ.toMorseBottChart.prod ψ.toMorseBottChart
    cubicIndex := (MorseBottChart.prodIndexEquiv E E').symm (Sum.inl φ.cubicIndex)
    weight_cubicIndex := by simp [φ.weight_cubicIndex]
    weight_ne_zero i hi := by
      rw [MorseBottChart.prod_weight_apply]
      rcases h : MorseBottChart.prodIndexEquiv E E' i with j | j
      · refine φ.weight_ne_zero j fun hj ↦ hi ?_
        rw [← hj, ← h, Equiv.symm_apply_apply]
      · exact ψ.weight_ne_zero j
    eq_add p := by
      simp only [Pi.add_apply, comp_apply, MorseBottChart.prod_toChart,
        OpenPartialHomeomorph.prod_apply, MorseBottChart.prod_coord_apply, Equiv.apply_symm_apply,
        Sum.elim_inl, φ.eq_add p.1]
      ring }

variable (φ : BirthDeathChart E f x) (ψ : MorseChart E' g y)

/-- The quadratic part of the product of a birth–death chart and a Morse chart is the separated
sum of the quadratic part of the birth–death chart and of `g`. -/
@[simp]
theorem prodMorseChart_quadraticPart :
    (φ.prodMorseChart ψ).quadraticPart = φ.quadraticPart ∘ Prod.fst + g ∘ Prod.snd :=
  (rfl)

/-- The Morse–Bott chart of the product of a birth–death chart and a Morse chart is the product of
the Morse–Bott charts. -/
@[simp]
theorem prodMorseChart_toMorseBottChart :
    (φ.prodMorseChart ψ).toMorseBottChart = φ.toMorseBottChart.prod ψ.toMorseBottChart :=
  (rfl)

/-- The cubic coordinate of the product of a birth–death chart and a Morse chart is the cubic
coordinate of the birth–death chart, among the first coordinates of `E × E'`. -/
@[simp]
theorem prodMorseChart_cubicIndex [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] :
    (φ.prodMorseChart ψ).cubicIndex =
      (MorseBottChart.prodIndexEquiv E E').symm (Sum.inl φ.cubicIndex) :=
  (rfl)

/-- The index of the product of a birth–death chart and a Morse chart is the index of the
birth–death chart plus the Morse index of `g` at `y`. -/
@[simp]
theorem index_prodMorseChart :
    (φ.prodMorseChart ψ).index = φ.index + manifoldMorseIndex 𝓘(ℝ, E') g y := by
  classical
  have := φ.toMorseBottChart.finiteDimensional
  have := ψ.finiteDimensional
  rw [index_def, index_def, prodMorseChart_toMorseBottChart, ← ψ.ncard_weight_neg]
  simp only [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred, Finset.card_filter,
    MorseBottChart.prod_weight_apply]
  rw [← Equiv.sum_comp (MorseBottChart.prodIndexEquiv E E').symm, Fintype.sum_sum_type]
  simp

end BirthDeathChart

/-- **The separated sum of a generalized Morse function and a Morse function is generalized
Morse**, in the product charts with values in `E × E'`. If `f` is generalized Morse on `M` and `g`
is Morse on `N`, then `f ∘ Prod.fst + g ∘ Prod.snd` is generalized Morse on `M × N`: at a pair of
nondegenerate critical points it is nondegenerate, and at a pair whose first entry is a
birth–death centre it has a birth–death chart (`BirthDeathChart.prodMorseChart`). -/
theorem IsGeneralizedMorse.comp_fst_add_comp_snd_chartedSpaceProd [FiniteDimensional ℝ E']
    [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E') ∞ N] (hf : IsGeneralizedMorse E f)
    (hg : IsMorse 𝓘(ℝ, E') g) : IsGeneralizedMorse (E × E') (f ∘ Prod.fst + g ∘ Prod.snd) := by
  have hsmooth : ContMDiff 𝓘(ℝ, E × E') 𝓘(ℝ) ∞ (f ∘ Prod.fst + g ∘ Prod.snd) := by
    rw [modelWithCornersSelf_prod]
    exact (hf.contMDiff.comp contMDiff_fst).add (hg.contMDiff.comp contMDiff_snd)
  refine isGeneralizedMorse_iff.2 ⟨hsmooth, fun p hp ↦ ?_⟩
  rw [criticalPoints_comp_fst_add_comp_snd_chartedSpaceProd
    (hf.contMDiff.mdifferentiable (by simp)) (hg.contMDiff.mdifferentiable (by simp))] at hp
  obtain ⟨hp₁, hp₂⟩ := hp
  rw [mem_criticalPoints_iff_mfderiv_eq_zero] at hp₂
  rcases hf.isManifoldNondegenerateCriticalPoint_or_nonempty hp₁ with hnd | hbd
  · left
    rw [modelWithCornersSelf_prod]
    exact hnd.comp_fst_add_comp_snd (hg.isManifoldNondegenerateCriticalPoint_of_mfderiv_eq_zero hp₂)
  · obtain ⟨φ⟩ := hbd
    obtain ⟨ψ⟩ := hg.nonempty_morseChart hp₂
    exact .inr ⟨φ.prodMorseChart ψ⟩

end SymplecticGeometry

end
