/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Chart
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Cayley.Chart
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Section.Chart
import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.Tames
import SymplecticGeometry.Topology.VectorBundle.Cayley
import TauCeti.Algebra.Algebra.NatCast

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
given by `ContinuousLinearMap.inCoordinates`. Reading in coordinates commutes with both Cayley
maps on the chart target (`ContinuousLinearMap.inCoordinates_cayleyCoord`,
`ContinuousLinearMap.inCoordinates_cayleyParam`), so the chart expression of the Cayley
coordinate is the Cayley coordinate of the chart expressions, and smoothness follows from the
analyticity of the Cayley maps in both arguments
(`TauCeti.analyticAt_uncurry_cayleyCoord`, `TauCeti.analyticAt_uncurry_cayleyParam`). This is
the argument of Tau Ceti's `ContMDiffAt.cayleyCoord_hom_bundle` and
`ContMDiffAt.cayleyParam_hom_bundle`, carried out on the chart expressions over a set of
parameters. The constant family `J₀` is smooth in the charts over any set of parameters
(`TauCeti.Floer.contDiffOn_inChart_const`), by Tau Ceti's
`TauCeti.Floer.contDiffOn_almostComplexInChartAt_const`.

For a nondegenerate `ω` and an `ω`-compatible `J₀`, the Cayley coordinates of `ω`-tame structures
lie in the Cayley balls of `ω` at `J₀`, and every section with values there is the coordinate of an
`ω`-tame structure. The Cayley ball is convex and contains `0`, the coordinate of `J₀` (Tau Ceti's
`TauCeti.SymplecticForm.Tames.convex_cayleyBall` and
`TauCeti.SymplecticForm.Tames.zero_mem_cayleyBall`). So the coordinates of tame structures can be
combined convexly and multiplied by functions with values in `[0, 1]`, and families of tame
structures can be glued and cut off through their coordinates. For tame families, the
invertibility of `J₀ + J z` that the first theorem asks for is
`TauCeti.SmoothTwoForm.Tames.isUnit_toEndomorphism_add`, in
`SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.Tames`. The proof that a Cayley
parametrization with values in the Cayley balls is tame
(`TauCeti.SmoothTwoForm.Compatible.tames_of_mem_cayleyBall`) follows Tau Ceti's private
`TauCeti.ContMDiffAlmostComplexStructure.almostComplexStructureAt_cayleyParam` in
`TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Cayley.Chart`, for a structure that is a
Cayley parametrization only pointwise.

Together these turn a family `η z` of endomorphisms with values in the Cayley balls, smooth in the
charts over `S`, into a family of tame smooth structures, smooth in the charts over `S`
(`TauCeti.SmoothTwoForm.Compatible.exists_cayleyParam_family`). For a fixed `z ∈ S`, the chart
expressions of `η z` are smooth on every chart target, so `η z` is a smooth section of `End(TM)`
(`Bundle.contMDiffAt_section_of_contDiffOn`), and Tau Ceti's
`TauCeti.ContMDiffAlmostComplexStructure.cayleyParam` gives the structure; off `S` the family is
`J₀`.

Pointwise, the square of a smooth almost complex structure in the ring of endomorphisms of a
tangent space is `-1` (`TauCeti.SmoothAlmostComplexStructure.toEndomorphism_mul_self`), and the
Cayley parametrization inverts the Cayley coordinate at every point where `J₀ + J` is invertible
(`TauCeti.SmoothAlmostComplexStructure.cayleyParam_cayleyCoord_toEndomorphism`). These are the
pointwise forms of Tau Ceti's `TauCeti.ContMDiffAlmostComplexStructure.toEndomorphism_mul_self`
and `TauCeti.ContMDiffAlmostComplexStructure.cayleyParam_cayleyCoord`, with the same proofs.

## Main results

* `TauCeti.SmoothAlmostComplexStructure.toEndomorphism_mul_self`,
  `TauCeti.SmoothAlmostComplexStructure.cayleyParam_cayleyCoord_toEndomorphism`: `J x * J x = -1`,
  and the Cayley parametrization relative to `J₀ x` of the Cayley coordinate of `J x` is `J x`.
* `TauCeti.Floer.contDiffOn_inCoordinates_cayleyCoord`: the Cayley coordinate of a family that is
  smooth in the charts of `M` is smooth in the same charts, wherever `J₀ + J z` is invertible.
* `TauCeti.Floer.contDiffOn_almostComplexInChartAt_of_cayleyParam`: conversely, a family whose
  structures are the Cayley parametrizations of a family of endomorphisms smooth in the charts is
  smooth in the charts.
* `TauCeti.SmoothTwoForm.Compatible.cayleyCoord_mem_cayleyBall`,
  `TauCeti.SmoothTwoForm.Compatible.tames_of_mem_cayleyBall`: tame structures have their Cayley
  coordinates in the Cayley balls, and the Cayley parametrization of a family of endomorphisms in
  the Cayley balls is tame.
* `TauCeti.SmoothTwoForm.Compatible.exists_cayleyParam_family`: a family of endomorphisms in the
  Cayley balls, smooth in the charts over a set of parameters, has as Cayley parametrizations a
  family of tame smooth structures that is smooth in the charts over the same set.
* `TauCeti.SmoothTwoForm.Compatible.exists_cayleyParam_smul_family`: the same for the multiples
  `κ z • ζ z` of such a family by a smooth weight of norm at most `1`, when `ζ z` lies in the
  Cayley balls wherever `κ z ≠ 0`.
* `TauCeti.SmoothTwoForm.Compatible.exists_smul_cayleyCoord_family`: multiplying the Cayley
  coordinates of a chart-smooth family of tame structures by a smooth weight of norm at most `1`
  gives again such a family.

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

namespace SmoothAlmostComplexStructure

omit [FiniteDimensional ℝ E] in
/-- The defining identity `J² = -1` of a smooth almost complex structure, as a product in the ring
of endomorphisms of the tangent space at `x`. -/
@[simp]
theorem toEndomorphism_mul_self (J : SmoothAlmostComplexStructure I M) (x : M) :
    J.toEndomorphism x * J.toEndomorphism x = -1 := by
  rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.one_def]
  exact J.square_neg x

omit [FiniteDimensional ℝ E] in
/-- **The Cayley parametrization inverts the Cayley coordinate, pointwise.** If
`J₀ x + J x` is invertible, the Cayley parametrization relative to `J₀ x` of the Cayley coordinate
`(J₀ x - J x)(J₀ x + J x)⁻¹` is `J x`. -/
@[simp]
theorem cayleyParam_cayleyCoord_toEndomorphism {J₀ J : SmoothAlmostComplexStructure I M} {x : M}
    (hJ : IsUnit (J₀.toEndomorphism x + J.toEndomorphism x)) :
    cayleyParam (J₀.toEndomorphism x) (cayleyCoord (J₀.toEndomorphism x) (J.toEndomorphism x)) =
      J.toEndomorphism x :=
  cayleyParam_cayleyCoord (IsUnit.ofNat_of_algebra (K := ℝ) two_ne_zero.isUnit)
    (J₀.toEndomorphism_mul_self x) (J.toEndomorphism_mul_self x) hJ

end SmoothAlmostComplexStructure

namespace Floer

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {S : Set P} {α : M} {n : ℕ∞}
  {J₀ : SmoothAlmostComplexStructure I M} {J : P → SmoothAlmostComplexStructure I M}

/-- A smooth almost complex structure `J₀`, read in the chart at `α` as a family constant over
`P`, is `Cⁿ` on `S ×ˢ (extChartAt I α).target`. -/
theorem contDiffOn_inChart_const (J₀ : SmoothAlmostComplexStructure I M) (α : M) :
    ContDiffOn ℝ n (fun p : P × E ↦ J₀.inChart α p.2) (S ×ˢ (extChartAt I α).target) :=
  ((contDiffOn_almostComplexInChartAt_const J₀ α (Q := P)).mono
    (Set.prod_mono (Set.subset_univ S) le_rfl)).congr fun p _ ↦
    (almostComplexInChartAt_almostComplexStructureAt (fun _ : P ↦ J₀) α p).symm

/-- **The Cayley coordinate of a family is smooth in the charts.** Let `J z`, `z ∈ P`, be smooth
almost complex structures on `M` whose expression `almostComplexInChartAt` in the chart at `α` is
`Cⁿ` on `S ×ˢ (extChartAt I α).target`, and let `J₀ + J z` be invertible at every point of the
chart's source for `z ∈ S`. Then the pointwise Cayley coordinates `(J₀ - J z)(J₀ + J z)⁻¹`
relative to a smooth structure `J₀`, read in the trivialization of `End(TM)` at `α`, are `Cⁿ` on the
same set. -/
theorem contDiffOn_inCoordinates_cayleyCoord
    (hJ : ContDiffOn ℝ n (almostComplexInChartAt I α fun z ↦ (J z).almostComplexStructureAt)
      (S ×ˢ (extChartAt I α).target))
    (hu : ∀ z ∈ S, ∀ x ∈ (extChartAt I α).source,
      IsUnit (J₀.toEndomorphism x + (J z).toEndomorphism x)) :
    ContDiffOn ℝ n (fun p : P × E ↦
      inCoordinates E (TangentSpace I) E (TangentSpace I) α ((extChartAt I α).symm p.2) α
        ((extChartAt I α).symm p.2)
        (cayleyCoord (J₀.toEndomorphism ((extChartAt I α).symm p.2))
          ((J p.1).toEndomorphism ((extChartAt I α).symm p.2))))
      (S ×ˢ (extChartAt I α).target) := by
  -- Reading in coordinates on the chart target commutes with the Cayley coordinate.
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
      SmoothAlmostComplexStructure.inChart_def]
    refine ⟨?_, inCoordinates_cayleyCoord hx _ _⟩
    rw [inCoordinates_eq_conjContinuousAlgEquiv hx, inCoordinates_eq_conjContinuousAlgEquiv hx,
      ← map_add]
    exact (hu p.1 hz _ ((extChartAt I α).map_target hy)).map _
  refine ContDiffOn.congr (fun p hp ↦ ?_) fun p hp ↦ (key p hp).2
  exact ((analyticAt_uncurry_cayleyCoord (key p hp).1).contDiffAt.comp_contDiffWithinAt p
    ((contDiffOn_inChart_const J₀ α).prodMk hJ p hp) :)

/-- **A family given by Cayley parametrizations is smooth in the charts.** Let `η z` be a family
of endomorphisms of the tangent spaces of `M` whose expression in the trivialization of `End(TM)`
at `α` is `Cⁿ` on `S ×ˢ (extChartAt I α).target`, and let `1 + η z` be invertible and the smooth
almost complex structure `J z` be the Cayley parametrization `(1 + η z)⁻¹ J₀ (1 + η z)` at every
point of the chart's source, for `z ∈ S`. Then the family `J` read in the chart at `α` is `Cⁿ` on
the same set. For smooth sections `η z`, such structures are Tau Ceti's
`TauCeti.ContMDiffAlmostComplexStructure.cayleyParam`. -/
theorem contDiffOn_almostComplexInChartAt_of_cayleyParam
    {η : P → (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x}
    (hη : ContDiffOn ℝ n (fun p : P × E ↦
      inCoordinates E (TangentSpace I) E (TangentSpace I) α ((extChartAt I α).symm p.2) α
        ((extChartAt I α).symm p.2) (η p.1 ((extChartAt I α).symm p.2)))
      (S ×ˢ (extChartAt I α).target))
    (hu : ∀ z ∈ S, ∀ x ∈ (extChartAt I α).source, IsUnit (1 + η z x))
    (hJ : ∀ z ∈ S, ∀ x ∈ (extChartAt I α).source,
      (J z).toEndomorphism x = cayleyParam (J₀.toEndomorphism x) (η z x)) :
    ContDiffOn ℝ n (almostComplexInChartAt I α fun z ↦ (J z).almostComplexStructureAt)
      (S ×ˢ (extChartAt I α).target) := by
  set ηc := fun p : P × E ↦
    inCoordinates E (TangentSpace I) E (TangentSpace I) α ((extChartAt I α).symm p.2) α
      ((extChartAt I α).symm p.2) (η p.1 ((extChartAt I α).symm p.2))
  -- Reading in coordinates on the chart target commutes with the Cayley parametrization.
  have key : ∀ p ∈ S ×ˢ (extChartAt I α).target, IsUnit (1 + ηc p) ∧
      almostComplexInChartAt I α (fun z ↦ (J z).almostComplexStructureAt) p =
        cayleyParam (J₀.inChart α p.2) (ηc p) := by
    rintro p ⟨hz, hy⟩
    have hx := TangentBundle.extChartAt_symm_mem_trivializationAt_baseSet hy
    have hs := (extChartAt I α).map_target hy
    simp only [ηc]
    rw [almostComplexInChartAt_almostComplexStructureAt, SmoothAlmostComplexStructure.inChart_def,
      SmoothAlmostComplexStructure.inChart_def, hJ p.1 hz _ hs]
    refine ⟨?_, inCoordinates_cayleyParam hx _ _⟩
    rw [inCoordinates_eq_conjContinuousAlgEquiv hx]
    simpa only [map_add, map_one] using (hu p.1 hz _ hs).map ((trivializationAt E (TangentSpace I)
      α).continuousLinearEquivAt ℝ _ hx).conjContinuousAlgEquiv
  refine ContDiffOn.congr (fun p hp ↦ ?_) fun p hp ↦ (key p hp).2
  exact ((analyticAt_uncurry_cayleyParam (key p hp).1).contDiffAt.comp_contDiffWithinAt p
    ((contDiffOn_inChart_const J₀ α).prodMk hη p hp) :)

end Floer

namespace SmoothTwoForm

variable {ω : SmoothTwoForm I M} {J₀ J : SmoothAlmostComplexStructure I M}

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

/-- **A chart-smooth family of endomorphisms in the Cayley balls parametrizes a chart-smooth
family of tame structures.** Let `J₀` be compatible with `ω`, and let `η z`, `z ∈ P`, be
endomorphisms of the tangent spaces of `M` whose expression in the trivialization of `End(TM)` at
every point `α` is smooth on `S ×ˢ (extChartAt I α).target`, and whose values lie in the Cayley
balls of `ω` at `J₀` for `z ∈ S`. Then there are smooth almost complex structures `J z` that are
the Cayley parametrizations `(1 + η z)⁻¹ J₀ (1 + η z)` and are tamed by `ω` for `z ∈ S`, and whose
family, read in the chart at every `α`, is smooth on `S ×ˢ (extChartAt I α).target`. The set `S`
need not be open. -/
theorem Compatible.exists_cayleyParam_family {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {S : Set P} (h₀ : ω.Compatible J₀) {η : P → (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x}
    (hη : ∀ α : M, ContDiffOn ℝ (⊤ : ℕ∞) (fun p : P × E ↦
      inCoordinates E (TangentSpace I) E (TangentSpace I) α ((extChartAt I α).symm p.2) α
        ((extChartAt I α).symm p.2) (η p.1 ((extChartAt I α).symm p.2)))
      (S ×ˢ (extChartAt I α).target))
    (hC : ∀ z ∈ S, ∀ x, (η z x).toLinearMap ∈
      (h₀.isNondegenerate.symplecticFormAt x).cayleyBall (J₀.almostComplexStructureAt x)) :
    ∃ J : P → SmoothAlmostComplexStructure I M,
      (∀ z ∈ S, ∀ x, (J z).toEndomorphism x = cayleyParam (J₀.toEndomorphism x) (η z x)) ∧
      (∀ z ∈ S, ω.Tames (J z)) ∧
      ∀ α : M, ContDiffOn ℝ (⊤ : ℕ∞)
        (Floer.almostComplexInChartAt I α fun z ↦ (J z).almostComplexStructureAt)
        (S ×ˢ (extChartAt I α).target) := by
  classical
  -- For `z ∈ S`, the chart smoothness at each `α`, read at `z`, makes `η z` a smooth section.
  have hs : ∀ z ∈ S, ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) (⊤ : ℕ∞) fun x ↦
      Bundle.TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) x (η z x) := fun z hz α ↦
    Bundle.contMDiffAt_section_of_contDiffOn <| (((hη α).comp
      (contDiff_const.prodMk contDiff_id).contDiffOn fun _ hy ↦ ⟨hz, hy⟩).mono
        Set.inter_subset_left).congr fun y _ ↦ by
          simp only [hom_trivializationAt_apply, Function.comp_apply, id]
  let ηs : ∀ z ∈ S, ContMDiffSection I (E →L[ℝ] E) (⊤ : ℕ∞)
      fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x := fun z hz ↦ ⟨η z, hs z hz⟩
  have hu : ∀ z (hz : z ∈ S) x, IsUnit (1 + ηs z hz x) := fun z hz x ↦
    ContMDiffAlmostComplexStructure.isUnit_one_add_of_mem_cayleyBall (J₀ := J₀.toContMDiff ⊤)
      h₀.isNondegenerate (by simpa [ηs] using hC z hz x)
  -- Off `S`, any smooth structure does; take `J₀`.
  let J : P → SmoothAlmostComplexStructure I M := fun z ↦ if hz : z ∈ S then
    ((J₀.toContMDiff ⊤).cayleyParam (ηs z hz) (hu z hz)).toSmooth else J₀
  have hJ : ∀ z ∈ S, ∀ x, (J z).toEndomorphism x = cayleyParam (J₀.toEndomorphism x) (η z x) :=
    fun z hz x ↦ by simp [J, hz, ηs]
  refine ⟨J, hJ, fun z hz ↦ h₀.tames_of_mem_cayleyBall (hC z hz) (hJ z hz), fun α ↦ ?_⟩
  exact Floer.contDiffOn_almostComplexInChartAt_of_cayleyParam (hη α)
    (fun z hz x _ ↦ by simpa [ηs] using hu z hz x) fun z hz x _ ↦ hJ z hz x

/-- **Multiples of a chart-smooth family of endomorphisms in the Cayley balls.** Let `J₀` be
compatible with `ω`, let `ζ z`, `z ∈ P`, be endomorphisms of the tangent spaces of `M` whose
expression in the trivialization of `End(TM)` at every point `α` is smooth on
`S ×ˢ (extChartAt I α).target`, and let `κ` be smooth on `S` with `‖κ z‖ ≤ 1` there, such that
`ζ z` has its values in the Cayley balls of `ω` at `J₀` for each `z ∈ S` with `κ z ≠ 0`. Then
there are smooth almost complex structures `J z` that are the Cayley parametrizations of
`κ z • ζ z` and are tamed by `ω` for `z ∈ S`, and whose family, read in the chart at every `α`, is
smooth on `S ×ˢ (extChartAt I α).target`. The multiples stay in the Cayley balls since these are
balanced and contain `0`, so this is `TauCeti.SmoothTwoForm.Compatible.exists_cayleyParam_family`
for `κ • ζ`. -/
theorem Compatible.exists_cayleyParam_smul_family {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] {S : Set P} (h₀ : ω.Compatible J₀)
    {ζ : P → (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x}
    (hζ : ∀ α : M, ContDiffOn ℝ (⊤ : ℕ∞) (fun p : P × E ↦
      inCoordinates E (TangentSpace I) E (TangentSpace I) α ((extChartAt I α).symm p.2) α
        ((extChartAt I α).symm p.2) (ζ p.1 ((extChartAt I α).symm p.2)))
      (S ×ˢ (extChartAt I α).target))
    {κ : P → ℝ} (hκs : ContDiffOn ℝ (⊤ : ℕ∞) κ S) (hκ : ∀ z ∈ S, ‖κ z‖ ≤ 1)
    (hC : ∀ z ∈ S, κ z ≠ 0 → ∀ x, (ζ z x).toLinearMap ∈
      (h₀.isNondegenerate.symplecticFormAt x).cayleyBall (J₀.almostComplexStructureAt x)) :
    ∃ J : P → SmoothAlmostComplexStructure I M,
      (∀ z ∈ S, ∀ x, (J z).toEndomorphism x = cayleyParam (J₀.toEndomorphism x) (κ z • ζ z x)) ∧
      (∀ z ∈ S, ω.Tames (J z)) ∧
      ∀ α : M, ContDiffOn ℝ (⊤ : ℕ∞)
        (Floer.almostComplexInChartAt I α fun z ↦ (J z).almostComplexStructureAt)
        (S ×ˢ (extChartAt I α).target) :=
  h₀.exists_cayleyParam_family (η := fun z x ↦ κ z • ζ z x)
    (fun α ↦ ((hκs.comp (s := S ×ˢ (extChartAt I α).target) contDiffOn_fst fun _ hp ↦ hp.1).smul
      (hζ α)).congr fun p _ ↦ inCoordinates_smul (κ p.1) _)
    fun z hz x ↦ by
      have htame := (h₀.isNondegenerate.compatible_iff.1 h₀ x).tames
      rw [ContinuousLinearMap.toLinearMap_smul]
      by_cases h0 : κ z = 0
      · rw [h0, zero_smul]
        exact htame.zero_mem_cayleyBall
      · exact htame.balanced_cayleyBall.smul_mem (hκ z hz) (hC z hz h0 x)

/-- **Rescaling the Cayley coordinates of a chart-smooth family of tame structures.** Let `J₀` be
compatible with `ω`, let `J z` be tamed by `ω` for `z ∈ S`, with `J` read in the chart at every
`α` smooth on `S ×ˢ (extChartAt I α).target`, and let `κ` be smooth on `S` with `‖κ z‖ ≤ 1`
there. Then there is a family `J'` such that, for `z ∈ S`, `J' z` is the Cayley parametrization
of `κ z • cayleyCoord (J₀ x) (J z x)` at every point `x`, it is tamed by `ω`, it is `J z` if
`κ z = 1`, and it is `J₀` if `κ z = 0` or `J z = J₀`; and `J'` read in the charts is smooth on
the same sets as `J`. This is `TauCeti.SmoothTwoForm.Compatible.exists_cayleyParam_smul_family`
for the Cayley coordinates of `J`, which lie in the Cayley balls. -/
theorem Compatible.exists_smul_cayleyCoord_family {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] {S : Set P} (h₀ : ω.Compatible J₀)
    {J : P → SmoothAlmostComplexStructure I M} (hJ : ∀ z ∈ S, ω.Tames (J z))
    (hJs : ∀ α : M, ContDiffOn ℝ (⊤ : ℕ∞)
      (Floer.almostComplexInChartAt I α fun z ↦ (J z).almostComplexStructureAt)
      (S ×ˢ (extChartAt I α).target))
    {κ : P → ℝ} (hκs : ContDiffOn ℝ (⊤ : ℕ∞) κ S) (hκ : ∀ z ∈ S, ‖κ z‖ ≤ 1) :
    ∃ J' : P → SmoothAlmostComplexStructure I M,
      (∀ z ∈ S, ∀ x, (J' z).toEndomorphism x = cayleyParam (J₀.toEndomorphism x)
        (κ z • cayleyCoord (J₀.toEndomorphism x) ((J z).toEndomorphism x))) ∧
      (∀ z ∈ S, ω.Tames (J' z)) ∧
      (∀ z ∈ S, κ z = 1 → J' z = J z) ∧
      (∀ z ∈ S, κ z = 0 → J' z = J₀) ∧
      (∀ z ∈ S, J z = J₀ → J' z = J₀) ∧
      ∀ α : M, ContDiffOn ℝ (⊤ : ℕ∞)
        (Floer.almostComplexInChartAt I α fun z ↦ (J' z).almostComplexStructureAt)
        (S ×ˢ (extChartAt I α).target) := by
  have hu : ∀ z ∈ S, ∀ x, IsUnit (J₀.toEndomorphism x + (J z).toEndomorphism x) :=
    fun z hz ↦ h₀.tames.isUnit_toEndomorphism_add (hJ z hz)
  obtain ⟨J', hJ'1, hJ't, hJ's⟩ := h₀.exists_cayleyParam_smul_family
    (ζ := fun z x ↦ cayleyCoord (J₀.toEndomorphism x) ((J z).toEndomorphism x))
    (fun α ↦ Floer.contDiffOn_inCoordinates_cayleyCoord (hJs α) fun z hz x _ ↦ hu z hz x) hκs hκ
    fun z hz _ x ↦ h₀.cayleyCoord_mem_cayleyBall (hJ z hz) x
  refine ⟨J', hJ'1, hJ't, fun z hz h1 ↦ ?_, fun z hz h0 ↦ ?_, fun z hz hJ₀ ↦ ?_, hJ's⟩ <;>
    ext x v <;> dsimp only
  · rw [hJ'1 z hz, h1, one_smul,
      SmoothAlmostComplexStructure.cayleyParam_cayleyCoord_toEndomorphism (hu z hz x)]
  · rw [hJ'1 z hz, h0, zero_smul, cayleyParam_zero]
  · rw [hJ'1 z hz, hJ₀, cayleyCoord_self, smul_zero, cayleyParam_zero]

end SmoothTwoForm

end TauCeti
