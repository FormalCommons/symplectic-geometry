/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Chart
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Cayley.Chart

/-!
# Cayley coordinates of families of almost complex structures read in charts

Fix a smooth almost complex structure `J₀` on `M`. A family `J z`, `z ∈ P`, of smooth almost
complex structures has at every point `x` the pointwise Cayley coordinate
`TauCeti.cayleyCoord (J₀ x) (J z x) = (J₀ x - J z x)(J₀ x + J z x)⁻¹`, an endomorphism of `T_x M`,
and conversely an endomorphism `η` of `T_x M` with `1 + η` invertible gives the structure
`TauCeti.cayleyParam (J₀ x) η = (1 + η)⁻¹ J₀ x (1 + η)`. Tau Ceti shows that these maps send smooth
structures to smooth sections and back
(`TauCeti.ContMDiffAlmostComplexStructure.cayleyEquiv`). This file shows the same for families over
a set `S` of a normed space of parameters, with the regularity of Tau Ceti's Floer theory on
manifolds: the family read in the charts of `M` through `TauCeti.Floer.almostComplexInChartAt` is
`ContDiffOn` on `S ×ˢ (extChartAt I α).target`, for a set `S` that need not be open, such as a
simplex. The Cayley coordinate is read in the same charts, in the trivializations of `End(TM)`
given by `ContinuousLinearMap.inCoordinates`. Since reading in coordinates is conjugation by a
linear isomorphism on the chart target, and conjugation commutes with both Cayley maps, the
chart expression of the Cayley coordinate is the Cayley coordinate of the chart expressions, and
smoothness follows from the analyticity of the Cayley maps in both arguments
(`TauCeti.analyticAt_uncurry_cayleyCoord`, `TauCeti.analyticAt_uncurry_cayleyParam`). This is
the argument of Tau Ceti's `ContMDiffAt.cayleyCoord_hom_bundle` and
`ContMDiffAt.cayleyParam_hom_bundle`, carried out on the chart expressions over a set of
parameters.

For a nondegenerate `ω` and an `ω`-compatible `J₀`, the Cayley coordinates of `ω`-tame structures
lie in the Cayley balls of `ω` at `J₀`, and every section with values there is the coordinate of an
`ω`-tame structure. The Cayley ball is convex and contains `0`, the coordinate of `J₀` (Tau Ceti's
`TauCeti.SymplecticForm.Tames.convex_cayleyBall` and
`TauCeti.SymplecticForm.Tames.zero_mem_cayleyBall`). So the coordinates of tame structures can be
combined convexly and multiplied by functions with values in `[0, 1]`, and families of tame
structures can be glued and cut off through their coordinates. The proof that a Cayley
parametrization with values in the Cayley balls is tame
(`TauCeti.SmoothTwoForm.Compatible.tames_of_mem_cayleyBall`) follows Tau Ceti's private
`TauCeti.ContMDiffAlmostComplexStructure.almostComplexStructureAt_cayleyParam` in
`TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Cayley.Chart`, for a structure that is a
Cayley parametrization only pointwise.

## Main results

* `TauCeti.Floer.contDiffOn_inCoordinates_cayleyCoord`: the Cayley coordinate of a family that is
  smooth in the charts of `M` is smooth in the same charts, wherever `J₀ + J z` is invertible.
* `TauCeti.Floer.contDiffOn_almostComplexInChartAt_of_cayleyParam`: conversely, a family whose
  structures are the Cayley parametrizations of a family of endomorphisms smooth in the charts is
  smooth in the charts.
* `TauCeti.SmoothTwoForm.Tames.isUnit_toEndomorphism_add`: structures tamed by a common form lie in
  each other's Cayley charts.
* `TauCeti.SmoothTwoForm.Compatible.cayleyCoord_mem_cayleyBall`,
  `TauCeti.SmoothTwoForm.Compatible.tames_of_mem_cayleyBall`: tame structures have their Cayley
  coordinates in the Cayley balls, and the Cayley parametrization of a family of endomorphisms in
  the Cayley balls is tame.

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017],
  Section 2.5 (the Cayley transform of linear complex structures and the convexity of the Cayley
  ball).
* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Section 3.2 (families of almost complex structures through their Cayley coordinates).
-/

public section

open ContinuousLinearMap
open scoped Manifold

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (⊤ : ℕ∞) M]

namespace Floer

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {S : Set P} {α : M} {n : ℕ∞}
  {J₀ : SmoothAlmostComplexStructure I M} {J : P → SmoothAlmostComplexStructure I M}

/-- **The Cayley coordinate of a family is smooth in the charts.** Let `J z`, `z ∈ P`, be smooth
almost complex structures on `M` whose expression `almostComplexInChartAt` in the chart at `α` is
`Cⁿ` on `S ×ˢ (extChartAt I α).target`, and let `J₀ + J z` be invertible at every point for
`z ∈ S`. Then the pointwise Cayley coordinates `(J₀ - J z)(J₀ + J z)⁻¹` relative to a smooth
structure `J₀`, read in the trivialization of `End(TM)` at `α`, are `Cⁿ` on the same set. -/
theorem contDiffOn_inCoordinates_cayleyCoord
    (hJ : ContDiffOn ℝ n (almostComplexInChartAt I α fun z ↦ (J z).almostComplexStructureAt)
      (S ×ˢ (extChartAt I α).target))
    (hu : ∀ z ∈ S, ∀ x, IsUnit (J₀.toEndomorphism x + (J z).toEndomorphism x)) :
    ContDiffOn ℝ n (fun p : P × E ↦
      inCoordinates E (TangentSpace I) E (TangentSpace I) α ((extChartAt I α).symm p.2) α
        ((extChartAt I α).symm p.2)
        (cayleyCoord (J₀.toEndomorphism ((extChartAt I α).symm p.2))
          ((J p.1).toEndomorphism ((extChartAt I α).symm p.2))))
      (S ×ˢ (extChartAt I α).target) := by
  have h₀ : ContDiffOn ℝ n (fun p : P × E ↦ J₀.inChart α p.2) (S ×ˢ (extChartAt I α).target) :=
    ((J₀.contDiffOn_inChart α).of_le (by exact_mod_cast le_top)).comp contDiff_snd.contDiffOn
      fun p hp ↦ hp.2
  -- On the chart target, reading in coordinates is conjugation by an algebra isomorphism `φ`,
  -- which commutes with the Cayley coordinate.
  have key : ∀ p ∈ S ×ˢ (extChartAt I α).target,
      IsUnit (J₀.inChart α p.2 + almostComplexInChartAt I α
        (fun z ↦ (J z).almostComplexStructureAt) p) ∧
      inCoordinates E (TangentSpace I) E (TangentSpace I) α ((extChartAt I α).symm p.2) α
        ((extChartAt I α).symm p.2)
        (cayleyCoord (J₀.toEndomorphism ((extChartAt I α).symm p.2))
          ((J p.1).toEndomorphism ((extChartAt I α).symm p.2))) =
        cayleyCoord (J₀.inChart α p.2)
          (almostComplexInChartAt I α (fun z ↦ (J z).almostComplexStructureAt) p) := by
    rintro p ⟨hz, hy⟩
    have hx := TangentBundle.extChartAt_symm_mem_trivializationAt_baseSet hy
    rw [almostComplexInChartAt_almostComplexStructureAt, SmoothAlmostComplexStructure.inChart_def,
      SmoothAlmostComplexStructure.inChart_def, inCoordinates_eq_conjContinuousAlgEquiv hx,
      inCoordinates_eq_conjContinuousAlgEquiv hx, inCoordinates_eq_conjContinuousAlgEquiv hx,
      map_cayleyCoord, ← map_add]
    exact ⟨(hu p.1 hz _).map _, rfl⟩
  refine ContDiffOn.congr (fun p hp ↦ ?_) fun p hp ↦ (key p hp).2
  exact ((analyticAt_uncurry_cayleyCoord (key p hp).1).contDiffAt.comp_contDiffWithinAt p
    ((h₀.prodMk hJ) p hp) :)

/-- **A family given by Cayley parametrizations is smooth in the charts.** Let `η z` be a family
of endomorphisms of the tangent spaces of `M` whose expression in the trivialization of `End(TM)`
at `α` is `Cⁿ` on `S ×ˢ (extChartAt I α).target`, with `1 + η z` invertible at every point for
`z ∈ S`, and let the smooth almost complex structures `J z` be the Cayley parametrizations
`(1 + η z)⁻¹ J₀ (1 + η z)` for `z ∈ S`. Then the family `J` read in the chart at `α` is `Cⁿ` on the
same set. For smooth sections `η z`, such structures are Tau Ceti's
`TauCeti.ContMDiffAlmostComplexStructure.cayleyParam`. -/
theorem contDiffOn_almostComplexInChartAt_of_cayleyParam
    {η : P → (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x}
    (hη : ContDiffOn ℝ n (fun p : P × E ↦
      inCoordinates E (TangentSpace I) E (TangentSpace I) α ((extChartAt I α).symm p.2) α
        ((extChartAt I α).symm p.2) (η p.1 ((extChartAt I α).symm p.2)))
      (S ×ˢ (extChartAt I α).target))
    (hu : ∀ z ∈ S, ∀ x, IsUnit (1 + η z x))
    (hJ : ∀ z ∈ S, ∀ x, (J z).toEndomorphism x = cayleyParam (J₀.toEndomorphism x) (η z x)) :
    ContDiffOn ℝ n (almostComplexInChartAt I α fun z ↦ (J z).almostComplexStructureAt)
      (S ×ˢ (extChartAt I α).target) := by
  have h₀ : ContDiffOn ℝ n (fun p : P × E ↦ J₀.inChart α p.2) (S ×ˢ (extChartAt I α).target) :=
    ((J₀.contDiffOn_inChart α).of_le (by exact_mod_cast le_top)).comp contDiff_snd.contDiffOn
      fun p hp ↦ hp.2
  set ηc := fun p : P × E ↦
    inCoordinates E (TangentSpace I) E (TangentSpace I) α ((extChartAt I α).symm p.2) α
      ((extChartAt I α).symm p.2) (η p.1 ((extChartAt I α).symm p.2))
  -- On the chart target, reading in coordinates is conjugation by an algebra isomorphism `φ`,
  -- which commutes with the Cayley parametrization.
  have key : ∀ p ∈ S ×ˢ (extChartAt I α).target, IsUnit (1 + ηc p) ∧
      almostComplexInChartAt I α (fun z ↦ (J z).almostComplexStructureAt) p =
        cayleyParam (J₀.inChart α p.2) (ηc p) := by
    rintro p ⟨hz, hy⟩
    have hx := TangentBundle.extChartAt_symm_mem_trivializationAt_baseSet hy
    simp only [ηc]
    rw [almostComplexInChartAt_almostComplexStructureAt, SmoothAlmostComplexStructure.inChart_def,
      SmoothAlmostComplexStructure.inChart_def, inCoordinates_eq_conjContinuousAlgEquiv hx,
      inCoordinates_eq_conjContinuousAlgEquiv hx, inCoordinates_eq_conjContinuousAlgEquiv hx,
      hJ p.1 hz, map_cayleyParam]
    refine ⟨?_, rfl⟩
    simpa only [map_add, map_one] using (hu p.1 hz _).map ((trivializationAt E (TangentSpace I)
      α).continuousLinearEquivAt ℝ _ hx).conjContinuousAlgEquiv
  refine ContDiffOn.congr (fun p hp ↦ ?_) fun p hp ↦ (key p hp).2
  exact ((analyticAt_uncurry_cayleyParam (key p hp).1).contDiffAt.comp_contDiffWithinAt p
    ((h₀.prodMk hη) p hp) :)

end Floer

namespace SmoothTwoForm

variable {ω : SmoothTwoForm I M} {J₀ J : SmoothAlmostComplexStructure I M}

/-- **Structures tamed by a common form lie in each other's Cayley charts**: if `ω` tames `J₀` and
`J`, then `J₀ + J` is invertible at every point. -/
theorem Tames.isUnit_toEndomorphism_add (h₀ : ω.Tames J₀) (h : ω.Tames J) (x : M) :
    IsUnit (J₀.toEndomorphism x + J.toEndomorphism x) := by
  simpa only [SmoothAlmostComplexStructure.toContMDiff_toEndomorphism_apply,
    SmoothAlmostComplexStructure.toContMDiff_almostComplexStructureAt] using
    ContMDiffAlmostComplexStructure.isUnit_add_of_tames (J₀ := J₀.toContMDiff ⊤)
      (J := J.toContMDiff ⊤) h₀.isNondegenerate
      (by simpa using h₀.isNondegenerate.tames_iff.1 h₀ x)
      (by simpa using h₀.isNondegenerate.tames_iff.1 h x)

/-- **Tame structures have their Cayley coordinates in the Cayley balls.** If `J₀` is compatible
with `ω` and `J` is tamed by `ω`, the Cayley coordinate `(J₀ - J)(J₀ + J)⁻¹` at every point lies
in the Cayley ball of `ω` at `J₀`. -/
theorem Compatible.cayleyCoord_mem_cayleyBall (h₀ : ω.Compatible J₀) (h : ω.Tames J) (x : M) :
    (cayleyCoord (J₀.toEndomorphism x) (J.toEndomorphism x)).toLinearMap ∈
      (h₀.isNondegenerate.symplecticFormAt x).cayleyBall (J₀.almostComplexStructureAt x) := by
  have hc := ContMDiffAlmostComplexStructure.cayley_almostComplexStructureAt
    (J₀.toContMDiff ⊤) (J.toContMDiff ⊤) x
  simp only [SmoothAlmostComplexStructure.toContMDiff_toEndomorphism_apply,
    SmoothAlmostComplexStructure.toContMDiff_almostComplexStructureAt] at hc
  rw [← hc]
  exact (h₀.isNondegenerate.compatible_iff.1 h₀ x).cayley_mem_cayleyBall
    (h₀.isNondegenerate.tames_iff.1 h x)

/-- **Cayley parametrizations of endomorphisms in the Cayley balls are tame.** Let `J₀` be
compatible with `ω`, and let `J` be the Cayley parametrization `(1 + η)⁻¹ J₀ (1 + η)` of a family
`η` of endomorphisms of the tangent spaces with values in the Cayley balls of `ω` at `J₀`. Then
`ω` tames `J`. This is the reverse implication of Tau Ceti's
`TauCeti.ContMDiffAlmostComplexStructure.tames_cayleyParam_iff`, for a structure that is a Cayley
parametrization pointwise, with no smoothness asked of `η`. -/
theorem Compatible.tames_of_mem_cayleyBall (h₀ : ω.Compatible J₀)
    {η : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x}
    (hη : ∀ x, (η x).toLinearMap ∈
      (h₀.isNondegenerate.symplecticFormAt x).cayleyBall (J₀.almostComplexStructureAt x))
    (hJ : ∀ x, J.toEndomorphism x = cayleyParam (J₀.toEndomorphism x) (η x)) : ω.Tames J := by
  refine h₀.isNondegenerate.tames_iff.2 fun x ↦ ?_
  have hx := h₀.isNondegenerate.compatible_iff.1 h₀ x
  -- At `x`, `J` is the inverse linear Cayley transform of `η x`, which is tame.
  have hJx : J.almostComplexStructureAt x = (hx.cayleyEquiv.symm ⟨_, hη x⟩).val := by
    refine AlmostComplexStructure.toLinearMap_injective ?_
    rw [SymplecticForm.Compatible.cayleyEquiv_symm_apply_toLinearMap,
      SmoothAlmostComplexStructure.almostComplexStructureAt_toLinearMap,
      SmoothAlmostComplexStructure.almostComplexStructureAt_toLinearMap, hJ x,
      ← cayleyParam_eq_mul_mul_inverse
        (by simpa using (J₀.almostComplexStructureAt x).toLinearMap_mul_self)
        (by simpa using (SymplecticForm.mem_cayleyBall.1 (hη x)).1)]
    exact ContinuousLinearMap.coe_cayleyParam (V := E) _ _
  rw [hJx]
  exact (hx.cayleyEquiv.symm _).property

end SmoothTwoForm

end TauCeti
