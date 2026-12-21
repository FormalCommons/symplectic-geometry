/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import TauCeti.Geometry.Manifold.Measure
public import TauCeti.Geometry.Manifold.RegularValue
import SymplecticGeometry.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import SymplecticGeometry.Geometry.Manifold.IsManifold.Basic
import SymplecticGeometry.LinearAlgebra.Projection
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Atlas
import SymplecticGeometry.Geometry.Manifold.RegularValue.Basic
import SymplecticGeometry.Geometry.Manifold.Sard.Transversality.Countable
import SymplecticGeometry.Geometry.Manifold.SmoothEmbedding.ExtChartAt
import SymplecticGeometry.Geometry.Manifold.Transversality.IntersectionContinuation
import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.MFDeriv.IsInvertible
import TauCeti.Geometry.Manifold.Sard.Transversality.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# A chart-translated family of small spheres

Fix a point `x` of a manifold `M` modelled on `E`, a continuous linear map
`A : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] E`, a radius `r` and an open subset `U` of `E`. The map
`chartSphereFamily I x A r U` sends a point `y` of the unit sphere of
`EuclideanSpace ℝ (Fin (n + 1))` and `s ∈ U` to the point of `M` that reads, in the extended chart
at `x`, as

`extChartAt I x x + A (r • y) + s`

(`chartSphereCoord`). For each `s`, the slice `y ↦ chartSphereFamily I x A r U (y, s)` is the
image under the inverse chart of the image under `A` of the sphere of radius `|r|`, translated by
`extChartAt I x x + s`. Where that lies in the chart's target, the chart sends the family back to
`chartSphereCoord` (`extChartAt_chartSphereFamily`).

The point read in the chart lies within `|r| ‖A‖ + ‖s‖` of the chart point of `x`. So on a
manifold without boundary, for `|r|` and `‖s‖` small, it lies in the chart's target, and the family
takes values in any given neighbourhood of `x` and in the chart's source
(`exists_pos_forall_chartSphereCoord_mem`). Where the points read in the chart lie in the chart's
target, the family is `C^m` on a `C^m` manifold (`contMDiffAt_chartSphereFamily`,
`contMDiff_chartSphereFamily`), and it is a submersion, already in its second factor: the
derivative of `s ↦ chartSphereFamily I x A r U (y, s)` is the derivative of the inverse chart
(`mfderiv_chartSphereFamily_snd_apply`), which is invertible, so the family is regular there
(`isRegularPoint_chartSphereFamily_snd`, `isRegularPoint_chartSphereFamily`).
`exists_pos_chartSphereFamily_ball` gathers these for `U` a ball around `0`.

For `A` injective and `r ≠ 0`, each sphere `y ↦ chartSphereFamily I x A r U (y, s)` of the family
whose points read in the chart lie in the chart's target is a smooth embedding of the unit sphere
into `M` (`isSmoothEmbedding_chartSphereFamily_fst`): read in the chart it is an injective map from
a compact space into `E`, and its derivative at `y` is that of the inverse chart applied to
`r • A` of the derivative of the inclusion of the sphere (`mfderiv_chartSphereFamily_fst_apply`),
which is injective (`injective_mfderiv_chartSphereFamily_fst`). Its tangent space at `y` is the
image of the orthogonal complement of `y` under `A` followed by the derivative of the inverse chart
(`range_mfderiv_chartSphereFamily_fst`). So, choosing `A` with linear algebra
(`Submodule.exists_injective_isCompl_map`), for every nonzero subspace `T` of the tangent space
at `x` with `dim T + n = dim E` some sphere of the family passes through `x` with a tangent space
there complementary to `T`, while all spheres of the family stay in a given neighbourhood of `x`
(`exists_chartSphereFamily_eq_sup_range_mfderiv_eq_top`).

Since the family is a submersion, Tau Ceti's parametric transversality theorems apply to it and
to any `C^k` map `g : Z → M` from a second countable manifold, `k` large enough: for `s` outside
a null set of `U`, the sphere at `s` is transverse to `g`
(`isNullSet_setOf_exists_not_transverse_chartSphereFamily`), and, when `n < dim E`, it misses a
given countable subset of `M` (`isNullSet_setOf_exists_chartSphereFamily_mem`). The parameters
with both properties are therefore dense in `U` (`dense_setOf_transverse_chartSphereFamily`).

If a `C¹` map `u` from a manifold of dimension `dim M - n` meets such a sphere transversally at
`u z₀`, it meets every nearby sphere of the family near `z₀`
(`eventually_exists_eq_chartSphereFamily`). In the chart, meeting the sphere of parameter `s` is
meeting the sphere of parameter `s₀` after a translation by `s₀ - s`, so this follows from the
library's continuation of transverse intersection points over a parameter,
`SymplecticGeometry.exists_continuousOn_mem_range_continuation_of_contMDiffAt`
(`Transversality/IntersectionContinuation.lean`).

In this library the family supplies small divisors for the stabilization of stable maps
([Pardon2016], Lemma 9.2.7): a member of the family that is transverse to a given map is picked by
parametric transversality, for which the family must be a smooth submersion, and each of its
spheres is a divisor. The submersion needs neither the injectivity of `A` nor a relation between
`n` and the dimension of `E`; the embedding needs the first, and no separation axiom on `M`.

The construction follows `SymplecticGeometry.chartDisc` (`ChartDisc.lean`).

## Main definitions

* `SymplecticGeometry.chartSphereCoord`: the family read in the chart at `x`.
* `SymplecticGeometry.chartSphereFamily`: the family in `M`.

## Main results

* `SymplecticGeometry.exists_pos_forall_chartSphereCoord_mem`: for small `|r|` and `‖s‖`, the
  points read in the chart lie in its target, and the family in a given neighbourhood of `x` and
  in the chart's source.
* `SymplecticGeometry.extChartAt_chartSphereFamily`: the chart at `x` reads the family as
  `chartSphereCoord`.
* `SymplecticGeometry.contMDiffAt_chartSphereFamily` and
  `SymplecticGeometry.contMDiff_chartSphereFamily`: the family is `C^m`, at a point and on the
  product.
* `SymplecticGeometry.isRegularPoint_chartSphereFamily_snd` and
  `SymplecticGeometry.isRegularPoint_chartSphereFamily`: the family is a submersion, already in
  the second factor.
* `SymplecticGeometry.exists_pos_chartSphereFamily_ball`: a choice of `r` and of a ball for which
  all of the above hold.
* `SymplecticGeometry.isSmoothEmbedding_chartSphereFamily_fst`: for `A` injective and `r ≠ 0`,
  each sphere of the family is a smooth embedding.
* `SymplecticGeometry.range_mfderiv_chartSphereFamily_fst`: the tangent space of a sphere of the
  family is the image of that of the unit sphere under `A` and the derivative of the inverse chart.
* `SymplecticGeometry.exists_chartSphereFamily_eq_sup_range_mfderiv_eq_top`: a sphere of the
  family through `x` with a tangent space there complementary to a given subspace.
* `SymplecticGeometry.isNullSet_setOf_exists_not_transverse_chartSphereFamily`,
  `SymplecticGeometry.isNullSet_setOf_exists_chartSphereFamily_mem` and
  `SymplecticGeometry.dense_setOf_transverse_chartSphereFamily`: generic spheres of the family are
  transverse to a given map and miss a given countable set.
* `SymplecticGeometry.eventually_exists_eq_chartSphereFamily`: a map that meets a sphere of the
  family transversally meets every nearby sphere of the family near the same point.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Lemma 9.2.7.
* [J. M. Lee, *Introduction to Smooth Manifolds*][Lee2013], second edition, Springer GTM 218, 2013,
  Theorem 6.35 (the parametric transversality theorem).
-/

public section

noncomputable section

open Set Filter Metric Module TauCeti
open scoped Manifold ContDiff Topology

namespace SymplecticGeometry

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}

/-- The chart-translated family of small spheres, read in the extended chart at `x`:
`(y, s) ↦ extChartAt I x x + A (r • y) + s`. -/
def chartSphereCoord (x : M) (A : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] E) (r : ℝ)
    (y : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (s : E) : E :=
  extChartAt I x x + A (r • (y : EuclideanSpace ℝ (Fin (n + 1)))) + s

theorem chartSphereCoord_def (x : M) (A : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] E) (r : ℝ)
    (y : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (s : E) :
    chartSphereCoord I x A r y s =
      extChartAt I x x + A (r • (y : EuclideanSpace ℝ (Fin (n + 1)))) + s :=
  (rfl)

/-- The chart-translated family of small spheres on the product of the unit sphere of
`EuclideanSpace ℝ (Fin (n + 1))` with an open subset `U` of `E`: the inverse of the extended chart
at `x` applied to `chartSphereCoord I x A r y s`. -/
def chartSphereFamily (x : M) (A : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] E) (r : ℝ)
    (U : TopologicalSpace.Opens E) (p : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 × U) : M :=
  (extChartAt I x).symm (chartSphereCoord I x A r p.1 p.2)

theorem chartSphereFamily_def (x : M) (A : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] E) (r : ℝ)
    (U : TopologicalSpace.Opens E) (p : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 × U) :
    chartSphereFamily I x A r U p = (extChartAt I x).symm (chartSphereCoord I x A r p.1 p.2) :=
  (rfl)

variable {I} {x : M} {A : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] E} {r : ℝ}
  {U : TopologicalSpace.Opens E}

/-- The family read in the chart lies within `|r| ‖A‖ + ‖s‖` of the chart point of `x`. -/
theorem norm_chartSphereCoord_sub_le (y : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (s : E) : ‖chartSphereCoord I x A r y s - extChartAt I x x‖ ≤ |r| * ‖A‖ + ‖s‖ := by
  rw [chartSphereCoord_def, add_assoc, add_sub_cancel_left]
  refine (norm_add_le _ _).trans (add_le_add_left ?_ _)
  calc ‖A (r • (y : EuclideanSpace ℝ (Fin (n + 1))))‖
      ≤ ‖A‖ * ‖r • (y : EuclideanSpace ℝ (Fin (n + 1)))‖ := A.le_opNorm _
    _ = |r| * ‖A‖ := by rw [norm_smul, norm_eq_of_mem_sphere y, Real.norm_eq_abs]; ring

/-- **Small spheres stay near `x`.** For every neighbourhood `W` of `x` on a manifold without
boundary, there is `ε > 0` such that, for `|r| < ε` and `‖s‖ < ε`, the family read in the chart
lies in the target of the extended chart at `x`, and its value in `M` lies in `W` and in the
source of that chart. -/
theorem exists_pos_forall_chartSphereCoord_mem [I.Boundaryless] (x : M)
    (A : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] E) {W : Set M} (hW : W ∈ 𝓝 x) :
    ∃ ε > 0, ∀ r : ℝ, |r| < ε → ∀ y : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, ∀ s : E,
      ‖s‖ < ε → chartSphereCoord I x A r y s ∈ (extChartAt I x).target ∧
        (extChartAt I x).symm (chartSphereCoord I x A r y s) ∈ W ∩ (extChartAt I x).source := by
  obtain ⟨δ, hδ, hball⟩ : ∃ δ > 0, ball (extChartAt I x x) δ ⊆
      (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' W := by
    simpa [I.range_eq_univ] using TauCeti.exists_ball_inter_range_subset_extChartAt (I := I) hW
  have hC : 0 < ‖A‖ + 1 := by positivity
  refine ⟨δ / (‖A‖ + 1), div_pos hδ hC, fun r hr y s hs ↦ ?_⟩
  have hmem : chartSphereCoord I x A r y s ∈ (extChartAt I x).target ∩
      (extChartAt I x).symm ⁻¹' W := by
    refine hball ?_
    rw [Metric.mem_ball, dist_eq_norm]
    calc ‖chartSphereCoord I x A r y s - extChartAt I x x‖ ≤ |r| * ‖A‖ + ‖s‖ :=
          norm_chartSphereCoord_sub_le y s
      _ < δ / (‖A‖ + 1) * ‖A‖ + δ / (‖A‖ + 1) :=
          add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_right hr.le (norm_nonneg A)) hs
      _ = δ := by rw [← mul_add_one, div_mul_cancel₀ δ hC.ne']
  exact ⟨hmem.1, hmem.2, (extChartAt I x).map_target hmem.1⟩

/-- The family read in the chart is smooth on the product of the sphere and `U`. -/
theorem contMDiff_chartSphereCoord {m : WithTop ℕ∞} :
    ContMDiff ((𝓡 n).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) m
      (fun p : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 × U ↦
        chartSphereCoord I x A r p.1 p.2) := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (n + 1))
  simp only [chartSphereCoord_def]
  refine (contMDiff_const.add (A.contMDiff.comp
    ((contDiff_const_smul r).contMDiff.comp (contMDiff_coe_sphere.comp contMDiff_fst)))).add
    (contMDiff_subtypeVal.comp contMDiff_snd)

/-- Where the family read in the chart lies in the target of the extended chart at `x`, the chart
at `x` sends the family back to it. -/
theorem extChartAt_chartSphereFamily {p : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 × U}
    (hp : chartSphereCoord I x A r p.1 p.2 ∈ (extChartAt I x).target) :
    extChartAt I x (chartSphereFamily I x A r U p) = chartSphereCoord I x A r p.1 p.2 := by
  rw [chartSphereFamily_def, (extChartAt I x).right_inv hp]

/-- For `A` injective and `r ≠ 0`, each slice `y ↦ chartSphereCoord I x A r y s` of the family read
in the chart is injective. -/
theorem injective_chartSphereCoord (hA : Function.Injective A) (hr : r ≠ 0) (s : E) :
    Function.Injective fun y ↦ chartSphereCoord I x A r y s := by
  intro y y' h
  simp only [chartSphereCoord_def, add_left_inj, add_right_inj] at h
  exact Subtype.ext (smul_right_injective _ hr (hA h))

variable [I.Boundaryless]

/-- **The family is `C^m` at a point.** On a `C^m` manifold without boundary, the family is `C^m`
at each point `p` of the product of the sphere and `U` at which the family read in the chart lies in
the target of the extended chart at `x`. -/
theorem contMDiffAt_chartSphereFamily {m : WithTop ℕ∞} [IsManifold I m M]
    {p : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 × U}
    (hp : chartSphereCoord I x A r p.1 p.2 ∈ (extChartAt I x).target) :
    ContMDiffAt ((𝓡 n).prod 𝓘(ℝ, E)) I m (chartSphereFamily I x A r U) p :=
  (contMDiffAt_extChartAt_symm hp).comp p (contMDiff_chartSphereCoord p)

/-- **The family is `C^m`.** On a `C^m` manifold without boundary, where the family read in the
chart lies in the target of the extended chart at `x`, the family is `C^m` on the product of the
sphere and `U`. -/
theorem contMDiff_chartSphereFamily {m : WithTop ℕ∞} [IsManifold I m M]
    (h : ∀ y, ∀ s ∈ U, chartSphereCoord I x A r y s ∈ (extChartAt I x).target) :
    ContMDiff ((𝓡 n).prod 𝓘(ℝ, E)) I m (chartSphereFamily I x A r U) := fun p ↦
  contMDiffAt_chartSphereFamily (h p.1 p.2 p.2.property)

/-- **The derivative of the family in its second factor.** Where the family read in the chart
lies in the target of the extended chart at `x`, the derivative of
`s ↦ chartSphereFamily I x A r U (y, s)` at `s` is that of the inverse chart at the point
`chartSphereCoord I x A r y s`. -/
theorem mfderiv_chartSphereFamily_snd_apply [IsManifold I 1 M]
    (y : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (s : U) (hs : chartSphereCoord I x A r y s ∈ (extChartAt I x).target) (v : E) :
    mfderiv 𝓘(ℝ, E) I (fun s' : U ↦ chartSphereFamily I x A r U (y, s')) s v =
      mfderiv 𝓘(ℝ, E) I (extChartAt I x).symm (chartSphereCoord I x A r y s) v := by
  set c := extChartAt I x x + A (r • (y : EuclideanSpace ℝ (Fin (n + 1))))
  have hc : chartSphereCoord I x A r y s = c + s := chartSphereCoord_def I x A r y s
  have hT : MDifferentiableAt 𝓘(ℝ, E) I (extChartAt I x).symm (c + s) :=
    mdifferentiableAt_extChartAt_symm (hc ▸ hs)
  have htr : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (c + ·) (s : E) :=
    (differentiableAt_const_add_iff c).2 differentiableAt_id |>.mdifferentiableAt
  have htv : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (c + ·) (s : E) v = v := by
    rw [mfderiv_eq_fderiv, fderiv_const_add, fderiv_fun_id]
    -- `NormedSpace.fromTangentSpace` is the identity of `E` by definition.
    rfl
  -- The slice is this composition by definition of `chartSphereFamily`, and `v` is a tangent
  -- vector at `s` and at `c + s` because both tangent spaces are `E`; `rw` cannot see through
  -- either, since the type of the derivative depends on the function and the point.
  exact (TauCeti.Manifold.mfderiv_comp_subtype_val_apply (I := I) (J := 𝓘(ℝ, E)) (U := U)
    (f := (extChartAt I x).symm ∘ (c + ·)) (x := s) v).trans
    ((mfderiv_comp_apply_of_eq (s : E) (hc ▸ hT) htr hc.symm v).trans (congrArg _ htv))


/-- **The family is a submersion in its second factor.** Where the family read in the chart lies
in the target of the extended chart at `x`, the slice `s ↦ chartSphereFamily I x A r U (y, s)` is
regular at `s`: its derivative there is surjective. -/
theorem isRegularPoint_chartSphereFamily_snd [IsManifold I 1 M]
    (y : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (s : U)
    (hs : chartSphereCoord I x A r y s ∈ (extChartAt I x).target) :
    IsRegularPoint 𝓘(ℝ, E) I (fun s' : U ↦ chartSphereFamily I x A r U (y, s')) s := by
  refine isRegularPoint_iff.2 fun w ↦ ?_
  obtain ⟨v, hv⟩ := (TauCeti.isInvertible_mfderiv_extChartAt_symm (I := I) hs).surjective w
  exact ⟨v, (mfderiv_chartSphereFamily_snd_apply y s hs v).trans hv⟩

/-- **The family is a submersion.** On a `C^1` manifold without boundary, the family is regular,
that is, has surjective derivative, at each point `p` of the product of the sphere and `U` at
which the family read in the chart lies in the target of the extended chart at `x`. -/
theorem isRegularPoint_chartSphereFamily [IsManifold I 1 M]
    {p : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 × U}
    (hp : chartSphereCoord I x A r p.1 p.2 ∈ (extChartAt I x).target) :
    IsRegularPoint ((𝓡 n).prod 𝓘(ℝ, E)) I (chartSphereFamily I x A r U) p := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (n + 1))
  have hG : MDifferentiableAt ((𝓡 n).prod 𝓘(ℝ, E)) I (chartSphereFamily I x A r U) p :=
    (contMDiffAt_chartSphereFamily (m := 1) hp).mdifferentiableAt one_ne_zero
  have hi : MDifferentiableAt 𝓘(ℝ, E) ((𝓡 n).prod 𝓘(ℝ, E)) (fun s : U ↦ (p.1, s)) p.2 :=
    mdifferentiableAt_const.prodMk mdifferentiableAt_id
  exact IsRegularPoint.of_comp (g := fun s : U ↦ (p.1, s))
    (isRegularPoint_chartSphereFamily_snd p.1 p.2 hp) hG hi

/-- **A smooth submersive family of small spheres near `x`.** For every neighbourhood `W` of `x`
on a manifold without boundary, there are `r > 0` and `ρ > 0` such that, on the product of the
unit sphere with the ball `ball 0 ρ` of `E`, the family read in the chart lies in the target of the
extended chart at `x`, the family takes its values in `W` and in the source of that chart, and the
family is smooth and regular at every point. -/
theorem exists_pos_chartSphereFamily_ball [IsManifold I ∞ M] (x : M)
    (A : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] E)
    {W : Set M} (hW : W ∈ 𝓝 x) :
    ∃ r > 0, ∃ ρ > 0,
      (∀ y : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, ∀ s ∈ ball (0 : E) ρ,
        chartSphereCoord I x A r y s ∈ (extChartAt I x).target ∧
          (extChartAt I x).symm (chartSphereCoord I x A r y s) ∈ W ∩ (extChartAt I x).source) ∧
      ContMDiff ((𝓡 n).prod 𝓘(ℝ, E)) I ∞ (chartSphereFamily I x A r ⟨ball 0 ρ, isOpen_ball⟩) ∧
      ∀ p, IsRegularPoint ((𝓡 n).prod 𝓘(ℝ, E)) I
        (chartSphereFamily I x A r ⟨ball 0 ρ, isOpen_ball⟩) p := by
  obtain ⟨ε, hε, h⟩ := exists_pos_forall_chartSphereCoord_mem (I := I) x A hW
  have hr : |ε / 2| < ε := by rw [abs_of_pos (half_pos hε)]; exact half_lt_self hε
  have hmem (y : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (s : E) (hs : s ∈ ball (0 : E) ε) :=
    h (ε / 2) hr y s (mem_ball_zero_iff.1 hs)
  have htarget : ∀ y, ∀ s ∈ (⟨ball (0 : E) ε, isOpen_ball⟩ : TopologicalSpace.Opens E),
      chartSphereCoord I x A (ε / 2) y s ∈ (extChartAt I x).target := fun y s hs ↦
    (hmem y s hs).1
  exact ⟨ε / 2, half_pos hε, ε, hε, hmem, contMDiff_chartSphereFamily htarget,
    fun p ↦ isRegularPoint_chartSphereFamily (htarget _ _ p.2.property)⟩

/-! ### Each sphere of the family -/

/-- **The derivative of a sphere of the family.** Where the family read in the chart lies in the
target of the extended chart at `x`, the derivative of `y ↦ chartSphereFamily I x A r U (y, s)`
at `y` sends a tangent vector `v` of the sphere to the image under the derivative of the inverse
chart, at `chartSphereCoord I x A r y s`, of `r • A v`, where `v` is read in
`EuclideanSpace ℝ (Fin (n + 1))` by the derivative of the inclusion of the sphere. -/
theorem mfderiv_chartSphereFamily_fst_apply [IsManifold I 1 M]
    (y : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (s : U)
    (hs : chartSphereCoord I x A r y s ∈ (extChartAt I x).target) (v : TangentSpace (𝓡 n) y) :
    mfderiv (𝓡 n) I (fun y' ↦ chartSphereFamily I x A r U (y', s)) y v =
      mfderiv 𝓘(ℝ, E) I (extChartAt I x).symm (chartSphereCoord I x A r y s)
        (r • A (mvfderiv (𝓡 n) ((↑) : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
          EuclideanSpace ℝ (Fin (n + 1))) y v)) := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (n + 1))
  set g : EuclideanSpace ℝ (Fin (n + 1)) → E := fun e ↦ extChartAt I x x + A (r • e) + s
  have hg : HasFDerivAt g (r • A) (y : EuclideanSpace ℝ (Fin (n + 1))) := by
    have := ((r • A).hasFDerivAt (x := (y : EuclideanSpace ℝ (Fin (n + 1))))).const_add
      (extChartAt I x x) |>.add_const (s : E)
    simpa [g, map_smul] using this
  have hT : MDifferentiableAt 𝓘(ℝ, E) I (extChartAt I x).symm (g y) :=
    mdifferentiableAt_extChartAt_symm hs
  have hgm : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) 𝓘(ℝ, E) g y :=
    hg.differentiableAt.mdifferentiableAt
  have hc : MDifferentiableAt (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
      ((↑) : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → EuclideanSpace ℝ (Fin (n + 1))) y :=
    (contMDiff_coe_sphere y).mdifferentiableAt one_ne_zero
  have key : mfderiv (𝓡 n) I ((extChartAt I x).symm ∘ g ∘ (↑)) y v =
      mfderiv 𝓘(ℝ, E) I (extChartAt I x).symm (g y) (r • A (mvfderiv (𝓡 n)
        ((↑) : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → EuclideanSpace ℝ (Fin (n + 1)))
          y v)) := by
    rw [mfderiv_comp_apply y hT (hgm.comp y hc), mfderiv_comp_apply y hgm hc,
      mfderiv_eq_fderiv, hg.fderiv]
    -- `NormedSpace.fromTangentSpace` is the identity of each tangent space of a vector space by
    -- definition, and `mvfderiv` is `mfderiv` followed by it.
    rfl
  -- The slice is this composition by definition of `chartSphereFamily`; `rw` cannot see through
  -- it, since the type of the derivative depends on the function.
  exact key

/-- **Each sphere of the family is immersed.** For `A` injective and `r ≠ 0`, where the family read
in the chart lies in the target of the extended chart at `x`, the derivative of
`y ↦ chartSphereFamily I x A r U (y, s)` at `y` is injective. -/
theorem injective_mfderiv_chartSphereFamily_fst [IsManifold I 1 M] (hA : Function.Injective A)
    (hr : r ≠ 0) (y : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (s : U)
    (hs : chartSphereCoord I x A r y s ∈ (extChartAt I x).target) :
    Function.Injective (mfderiv (𝓡 n) I (fun y' ↦ chartSphereFamily I x A r U (y', s)) y) := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (n + 1))
  intro v w h
  rw [mfderiv_chartSphereFamily_fst_apply y s hs, mfderiv_chartSphereFamily_fst_apply y s hs] at h
  exact injective_mvfderiv_subtypeVal_sphere y
    (hA (smul_right_injective E hr ((isInvertible_mfderiv_extChartAt_symm hs).injective h)))

/-- **The tangent space of a sphere of the family.** For `r ≠ 0`, where the family read in the chart
lies in the target of the extended chart at `x`, the range of the derivative of
`y ↦ chartSphereFamily I x A r U (y, s)` at `y` is the image of the orthogonal complement of `y`,
the tangent space of the sphere at `y`, under `A` followed by the derivative of the inverse chart at
`chartSphereCoord I x A r y s`. -/
theorem range_mfderiv_chartSphereFamily_fst [IsManifold I 1 M] (hr : r ≠ 0)
    (y : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (s : U)
    (hs : chartSphereCoord I x A r y s ∈ (extChartAt I x).target) :
    LinearMap.range
        (mfderiv (𝓡 n) I (fun y' ↦ chartSphereFamily I x A r U (y', s)) y).toLinearMap =
      ((ℝ ∙ (y : EuclideanSpace ℝ (Fin (n + 1))))ᗮ).map
        ((mfderiv 𝓘(ℝ, E) I (extChartAt I x).symm (chartSphereCoord I x A r y s)).comp
          A).toLinearMap := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (n + 1))
  rw [← range_mvfderiv_subtypeVal (n := n) y]
  ext w
  simp only [LinearMap.mem_range]
  constructor
  · rintro ⟨v, rfl⟩
    refine ⟨_, ⟨r • v, map_smul _ _ _⟩, ?_⟩
    refine Eq.trans ?_ (mfderiv_chartSphereFamily_fst_apply y s hs v).symm
    exact congrArg (mfderiv 𝓘(ℝ, E) I (extChartAt I x).symm _) (map_smul A r _)
  · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
    refine ⟨r⁻¹ • v, (mfderiv_chartSphereFamily_fst_apply y s hs _).trans ?_⟩
    refine congrArg (mfderiv 𝓘(ℝ, E) I (extChartAt I x).symm _) ?_
    rw [map_smul, map_smul, smul_smul, mul_inv_cancel₀ hr, one_smul]
    -- The right side reads `A` as a map into the tangent space of `E` at the point, which is `E`
    -- by definition.
    rfl

/-- **Each sphere of the family is a smooth embedding.** Let `E` be finite-dimensional, `1 ≤ m`, and
`M` a boundaryless `C^m` manifold. For `A` injective and `r ≠ 0`, if the sphere
`y ↦ chartSphereCoord I x A r y s` lies in the target of the extended chart at `x`, then
`y ↦ chartSphereFamily I x A r U (y, s)` is a `C^m` embedding of the unit sphere into `M`. No
separation axiom on `M` is needed. -/
theorem isSmoothEmbedding_chartSphereFamily_fst [FiniteDimensional ℝ E] {m : WithTop ℕ∞}
    [IsManifold I m M] (hm : 1 ≤ m) (hA : Function.Injective A) (hr : r ≠ 0) (s : U)
    (hs : ∀ y, chartSphereCoord I x A r y s ∈ (extChartAt I x).target) :
    Manifold.IsSmoothEmbedding (𝓡 n) I m (fun y ↦ chartSphereFamily I x A r U (y, s)) := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (n + 1))
  have : IsManifold I 1 M := .of_le hm
  have hG : ContMDiff (𝓡 n) I m (fun y ↦ chartSphereFamily I x A r U (y, s)) := fun y ↦
    (contMDiffAt_chartSphereFamily (p := (y, s)) (hs y)).comp (f := fun y' ↦ (y', s)) y
      (contMDiffAt_id.prodMk contMDiffAt_const)
  refine ⟨hG.isImmersion_of_injective_mfderiv hm fun y ↦
    injective_mfderiv_chartSphereFamily_fst hA hr y s (hs y), ?_⟩
  -- The sphere read in the chart is a closed embedding into `E` with values in the chart's target,
  -- on which the inverse chart is an embedding.
  have hcoord : Continuous fun y ↦ chartSphereCoord I x A r y s :=
    (contMDiff_chartSphereCoord (I := I) (x := x) (A := A) (r := r) (U := U)
      (m := 0)).continuous.comp (continuous_id.prodMk continuous_const)
  let P : TopologicalSpace.Opens E := ⟨_, isOpen_extChartAt_target (I := I) x⟩
  exact (isSmoothEmbedding_extChartAt_symm (n := m) x (P := P) subset_rfl).isEmbedding.comp
    ((hcoord.isClosedEmbedding (injective_chartSphereCoord hA hr s)).isEmbedding.codRestrict P hs)

/-- **A sphere of the family through `x` with a tangent space complementary to a subspace.** Let
`M` be a boundaryless `C¹` manifold modelled on a finite-dimensional `E`, and `T` a nonzero
subspace of the tangent space `E` of `M` at `x` with `dim T + n = dim E`. For every
neighbourhood `W` of `x` there are an injective `A`, a radius `r ≠ 0` and an open set `U` of
translations such that every sphere of the family with parameter in `U` lies, read in the chart,
in the target of the extended chart at `x`, and in `M` in `W`; and some sphere of the family
passes through `x`, at a point `y₀` where its tangent space and `T` span the tangent space of
`M`. -/
theorem exists_chartSphereFamily_eq_sup_range_mfderiv_eq_top [FiniteDimensional ℝ E]
    [IsManifold I 1 M] (x : M) {T : Submodule ℝ E} (hT : T ≠ ⊥)
    (hTn : finrank ℝ T + n = finrank ℝ E) {W : Set M} (hW : W ∈ 𝓝 x) :
    ∃ A : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] E, Function.Injective A ∧ ∃ r ≠ 0,
      ∃ U : TopologicalSpace.Opens E,
        (∀ y, ∀ s ∈ U, chartSphereCoord I x A r y s ∈ (extChartAt I x).target) ∧
        (∀ y s, chartSphereFamily I x A r U (y, s) ∈ W) ∧
        ∃ y₀ s₀, chartSphereFamily I x A r U (y₀, s₀) = x ∧
          T ⊔ LinearMap.range (mfderiv (𝓡 n) I (fun y ↦ chartSphereFamily I x A r U (y, s₀)) y₀ :
            EuclideanSpace ℝ (Fin n) →L[ℝ] E).toLinearMap = ⊤ := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (n + 1))
  -- The derivative of the inverse chart at the chart point of `x` is invertible.
  obtain ⟨L₀, hL⟩ := isInvertible_mfderiv_extChartAt_symm (I := I) (mem_extChartAt_target x)
  set L : E ≃L[ℝ] E := L₀
  obtain ⟨y₀, hy₀⟩ : ∃ y : EuclideanSpace ℝ (Fin (n + 1)), ‖y‖ = 1 :=
    ⟨EuclideanSpace.single 0 1, by simp⟩
  have hy₀0 : y₀ ≠ 0 := norm_ne_zero_iff.1 (hy₀.symm ▸ one_ne_zero)
  -- `A₀` sends the tangent space `y₀ᗮ` of the sphere at `y₀` onto a complement of `T`.
  obtain ⟨A₀, hA₀, hcompl⟩ := Submodule.exists_injective_isCompl_map
    (ℝ ∙ y₀).isCompl_orthogonal (t := T)
    (by rw [finrank_span_singleton hy₀0]; exact Submodule.one_le_finrank_iff.2 hT)
    (by rw [Submodule.finrank_orthogonal_span_singleton (n := n) hy₀0, add_comm, hTn])
  set A : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] E :=
    (L.symm : E →L[ℝ] E).comp (LinearMap.toContinuousLinearMap A₀)
  have hA : Function.Injective A := L.symm.injective.comp hA₀
  -- The radius and the set of translations.
  obtain ⟨ε, hε, hεmem⟩ := exists_pos_forall_chartSphereCoord_mem (I := I) x A hW
  set r := ε / (‖A‖ + 2)
  have hA2 : 0 < ‖A‖ + 2 := by positivity
  have hr : 0 < r := div_pos hε hA2
  have hrA : r * ‖A‖ < ε := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hA2]
    nlinarith [norm_nonneg A]
  have hrε : |r| < ε := by
    rw [abs_of_pos hr, div_lt_iff₀ hA2]
    nlinarith [norm_nonneg A]
  set U : TopologicalSpace.Opens E := ⟨ball 0 ε, isOpen_ball⟩
  have hU : ∀ y, ∀ s ∈ U, chartSphereCoord I x A r y s ∈ (extChartAt I x).target :=
    fun y s hs ↦ (hεmem r hrε y s (mem_ball_zero_iff.1 hs)).1
  have hW' : ∀ y s, chartSphereFamily I x A r U (y, s) ∈ W := fun y s ↦
    (hεmem r hrε y s (mem_ball_zero_iff.1 s.property)).2.1
  -- The sphere through `x`.
  set y₀' : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := ⟨y₀, by simp [hy₀]⟩
  set s₀ : U := ⟨-A (r • y₀), by
    -- membership in `U` is membership in the ball by definition
    change _ ∈ ball (0 : E) ε
    rw [mem_ball_zero_iff, norm_neg]
    calc ‖A (r • y₀)‖ ≤ ‖A‖ * ‖r • y₀‖ := A.le_opNorm _
      _ = r * ‖A‖ := by rw [norm_smul, hy₀, Real.norm_of_nonneg hr.le]; ring
      _ < ε := hrA⟩
  have hcoord : chartSphereCoord I x A r y₀' s₀ = extChartAt I x x := by
    simp [chartSphereCoord_def, s₀, y₀']
  refine ⟨A, hA, r, hr.ne', U, hU, hW', y₀', s₀, ?_, ?_⟩
  · rw [chartSphereFamily_def, hcoord]
    exact (extChartAt I x).left_inv (mem_extChartAt_source x)
  · have hrange := range_mfderiv_chartSphereFamily_fst hr.ne' y₀' s₀ (hU _ _ s₀.property)
    rw [hcoord, ← hL] at hrange
    have hLA : (L : E →L[ℝ] E).comp A = LinearMap.toContinuousLinearMap A₀ := by
      ext v
      simp [A]
    have hmap : (ℝ ∙ y₀)ᗮ.map ((L : E →L[ℝ] E).comp A).toLinearMap =
        (ℝ ∙ y₀)ᗮ.map A₀ := by
      rw [hLA]
      rfl
    exact (congrArg (T ⊔ ·) (hrange.trans hmap)).trans hcompl.sup_eq_top

/-! ### Generic spheres of the family -/

section Generic

variable [FiniteDimensional ℝ E]

/-- **Generic spheres of the family are transverse to a map.** Let `M` be a boundaryless `C^k`
manifold modelled on a finite-dimensional `E`, and let `g : Z → M` be a `C^k` map from a second
countable boundaryless manifold modelled on a finite-dimensional space, with
`k ≥ n + dim Z - dim E + 1`. Where the family read in the chart lies in the target of the
extended chart at `x`, the parameters `s ∈ U` for which the sphere
`y ↦ chartSphereFamily I x A r U (y, s)` meets `g` at a pair of points `(y, z)` at which the
tangent images of `g` and of the sphere do not span the tangent space of `M` form a null set
of `U`.

This is Tau Ceti's parametric transversality theorem
(`ContMDiff.isNullSet_setOf_exists_not_transverse_of_secondCountableTopology`) applied to the
family, which is a submersion and hence transverse to every map. -/
theorem isNullSet_setOf_exists_not_transverse_chartSphereFamily
    {EZ HZ Z : Type*} [NormedAddCommGroup EZ] [NormedSpace ℝ EZ] [FiniteDimensional ℝ EZ]
    [TopologicalSpace HZ] {IZ : ModelWithCorners ℝ EZ HZ} [IZ.Boundaryless] [TopologicalSpace Z]
    [ChartedSpace HZ Z] [SecondCountableTopology Z] {k : WithTop ℕ∞} [IsManifold IZ k Z]
    [IsManifold I k M] [MeasurableSpace E] [BorelSpace E]
    (h : ∀ y, ∀ s ∈ U, chartSphereCoord I x A r y s ∈ (extChartAt I x).target)
    {g : Z → M} (hg : ContMDiff IZ I k g)
    (hk : ((n + finrank ℝ EZ - finrank ℝ E + 1 : ℕ) : WithTop ℕ∞) ≤ k) :
    IsNullSet 𝓘(ℝ, E) {s : U | ∃ (y : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (z : Z),
      chartSphereFamily I x A r U (y, s) = g z ∧
        (mfderiv IZ I g z).range ⊔
          (mfderiv (𝓡 n) I (fun y' ↦ chartSphereFamily I x A r U (y', s)) y).range ≠ ⊤} := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (n + 1))
  have : IsManifold I 1 M := .of_le (le_trans (by exact_mod_cast Nat.le_add_left 1 _) hk)
  have hk' : ((finrank ℝ (EuclideanSpace ℝ (Fin n)) + finrank ℝ EZ - finrank ℝ E + 1 : ℕ) :
      WithTop ℕ∞) ≤ k := by rwa [finrank_euclideanSpace_fin]
  refine (ContMDiff.isNullSet_setOf_exists_not_transverse_of_secondCountableTopology
    (contMDiff_chartSphereFamily h) hg hk' fun p _ ↦
      (isRegularPoint_chartSphereFamily (h _ _ p.1.2.property)).range_mfderiv_sup_eq_top _).mono ?_
  rintro s ⟨y, z, hyz, hne⟩
  refine ⟨(y, z), hyz, fun htop ↦ hne ?_⟩
  rw [range_tangentSpaceCast_comp] at htop
  exact (sup_comm _ _).trans htop

/-- **Generic spheres of the family miss a countable set.** Let `M` be a boundaryless `C^1`
manifold modelled on a finite-dimensional `E` with `n < dim E`. Where the family read in the
chart lies in the target of the extended chart at `x`, the parameters `s ∈ U` for which the sphere
`y ↦ chartSphereFamily I x A r U (y, s)` meets a countable set `P` of `M` form a null set of `U`.
For `P` the image of a countable set `C` under a map `u`, these are the parameters whose sphere
meets `u` at a point of `C`.

This is `ContMDiff.isNullSet_setOf_exists_mem_of_finrank_lt` applied to the family, which is a
submersion. -/
theorem isNullSet_setOf_exists_chartSphereFamily_mem [IsManifold I 1 M] [MeasurableSpace E]
    [BorelSpace E] (h : ∀ y, ∀ s ∈ U, chartSphereCoord I x A r y s ∈ (extChartAt I x).target)
    (hn : n < finrank ℝ E) {P : Set M} (hP : P.Countable) :
    IsNullSet 𝓘(ℝ, E) {s : U | ∃ y : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      chartSphereFamily I x A r U (y, s) ∈ P} := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (n + 1))
  exact (contMDiff_chartSphereFamily (m := 1) h).isNullSet_setOf_exists_mem_of_finrank_lt le_rfl
    (by simpa using hn) (fun p _ ↦ isRegularPoint_chartSphereFamily (h _ _ p.2.property)) hP

/-- **Generic spheres of the family are transverse to a map and miss a countable set.** Under the
hypotheses of `isNullSet_setOf_exists_not_transverse_chartSphereFamily` and
`isNullSet_setOf_exists_chartSphereFamily_mem`, the parameters `s ∈ U` for which the sphere
`y ↦ chartSphereFamily I x A r U (y, s)` misses `P`, and at each point `(y, z)` where it meets `g`
has a tangent image that spans the tangent space of `M` together with that of `g`, are dense
in `U`. -/
theorem dense_setOf_transverse_chartSphereFamily
    {EZ HZ Z : Type*} [NormedAddCommGroup EZ] [NormedSpace ℝ EZ] [FiniteDimensional ℝ EZ]
    [TopologicalSpace HZ] {IZ : ModelWithCorners ℝ EZ HZ} [IZ.Boundaryless] [TopologicalSpace Z]
    [ChartedSpace HZ Z] [SecondCountableTopology Z] {k : WithTop ℕ∞} [IsManifold IZ k Z]
    [IsManifold I k M] (h : ∀ y, ∀ s ∈ U, chartSphereCoord I x A r y s ∈ (extChartAt I x).target)
    {g : Z → M} (hg : ContMDiff IZ I k g)
    (hk : ((n + finrank ℝ EZ - finrank ℝ E + 1 : ℕ) : WithTop ℕ∞) ≤ k) (hn : n < finrank ℝ E)
    {P : Set M} (hP : P.Countable) :
    Dense {s : U | (∀ (y : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (z : Z),
      chartSphereFamily I x A r U (y, s) = g z →
        (mfderiv IZ I g z).range ⊔
          (mfderiv (𝓡 n) I (fun y' ↦ chartSphereFamily I x A r U (y', s)) y).range = ⊤) ∧
      ∀ y, chartSphereFamily I x A r U (y, s) ∉ P} := by
  borelize E
  have : IsManifold I 1 M := .of_le (le_trans (by exact_mod_cast Nat.le_add_left 1 _) hk)
  convert ((isNullSet_setOf_exists_not_transverse_chartSphereFamily h hg hk).union
    (isNullSet_setOf_exists_chartSphereFamily_mem h hn hP)).dense_compl using 1
  ext s
  simp

end Generic

/-! ### Persistence of an intersection with a sphere of the family -/

/-- **A transverse intersection with a sphere of the family persists under translation.** Let `M`
be a boundaryless `C¹` manifold modelled on a finite-dimensional `E`, let `A` be injective and
`r ≠ 0`, and let `s₀ ∈ U` be such that the sphere `y ↦ chartSphereCoord I x A r y s₀` lies in the
target of the extended chart at `x`. Let `u : X → M` be `C¹` at an interior point `z₀`, with
`u z₀ = chartSphereFamily I x A r U (y₀, s₀)`, such that the ranges of the differentials of `u` at
`z₀` and of `y ↦ chartSphereFamily I x A r U (y, s₀)` at `y₀` span the tangent space of `M`, and
`dim X + n = dim M`. Then for every neighbourhood `V` of `z₀`, every `s ∈ U` near `s₀` has a
point `z ∈ V` at which `u` meets the sphere `y ↦ chartSphereFamily I x A r U (y, s)`. -/
theorem eventually_exists_eq_chartSphereFamily [FiniteDimensional ℝ E] [IsManifold I 1 M]
    {EX HX X : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [FiniteDimensional ℝ EX]
    [TopologicalSpace HX] {IX : ModelWithCorners ℝ EX HX} [TopologicalSpace X]
    [ChartedSpace HX X] [IsManifold IX 1 X] {u : X → M} {z₀ : X}
    (hu : ContMDiffAt IX I 1 u z₀) (hz₀ : IX.IsInteriorPoint z₀)
    (hA : Function.Injective A) (hr : r ≠ 0) {s₀ : U}
    (hs₀ : ∀ y, chartSphereCoord I x A r y s₀ ∈ (extChartAt I x).target)
    {y₀ : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1}
    (hy₀ : chartSphereFamily I x A r U (y₀, s₀) = u z₀)
    (htr : LinearMap.range (mfderiv IX I u z₀ : EX →L[ℝ] E).toLinearMap ⊔
      LinearMap.range (mfderiv (𝓡 n) I (fun y ↦ chartSphereFamily I x A r U (y, s₀)) y₀ :
        EuclideanSpace ℝ (Fin n) →L[ℝ] E).toLinearMap = ⊤)
    (hdim : Module.finrank ℝ EX + n = Module.finrank ℝ E) :
    ∀ V ∈ 𝓝 z₀, ∀ᶠ s in 𝓝 s₀, ∃ z ∈ V, ∃ y, u z = chartSphereFamily I x A r U (y, s) := by
  -- Read in the chart at `x`, `u z` lies on the sphere of parameter `s` exactly when `u z`
  -- translated by `s₀ - s` lies on the sphere of parameter `s₀`. So we apply
  -- `exists_continuousOn_mem_range_continuation_of_contMDiffAt` to the family
  -- `(s, z) ↦ φ.symm (φ (u z) - s + s₀)` over `E` and to the sphere of parameter `s₀`, which is a
  -- smooth embedding.
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (n + 1))
  set φ := extChartAt I x
  set f : E × X → M := fun q ↦ φ.symm (φ (u q.2) - q.1 + s₀)
  have hemb := isSmoothEmbedding_chartSphereFamily_fst (m := 1) le_rfl hA hr s₀ hs₀
  have hux : u z₀ ∈ φ.source := hy₀ ▸ φ.map_target (hs₀ y₀)
  have hsrc : ∀ᶠ z in 𝓝 z₀, u z ∈ φ.source :=
    hu.continuousAt.eventually_mem (extChartAt_source_mem_nhds' hux)
  have hfs : (fun z ↦ f ((s₀ : E), z)) =ᶠ[𝓝 z₀] u :=
    hsrc.mono fun z hz ↦ by simp [f, φ.left_inv hz]
  have hfy : f ((s₀ : E), z₀) = chartSphereFamily I x A r U (y₀, s₀) := by
    simp [f, φ.left_inv hux, hy₀]
  -- The family `f` is `C¹` at the base point.
  have hg : ContMDiffAt (𝓘(ℝ, E).prod IX) 𝓘(ℝ, E) 1
      (fun q : E × X ↦ φ (u q.2) - q.1 + s₀) ((s₀ : E), z₀) :=
    (((contMDiffAt_extChartAt' (by simpa [φ] using hux)).comp _
      (hu.comp _ contMDiffAt_snd)).sub contMDiffAt_fst).add contMDiffAt_const
  have hf : ContMDiffAt (𝓘(ℝ, E).prod IX) I 1 f ((s₀ : E), z₀) :=
    (contMDiffAt_extChartAt_symm (by
      simp only [sub_add_cancel]; exact φ.map_source hux)).comp _ hg
  obtain ⟨P, hPo, hP₀, -, _W, -, ζ, hζ₀, hζc, hζ⟩ :=
    exists_continuousOn_mem_range_continuation_of_contMDiffAt hemb.isEmbedding.isInducing
      hemb.contMDiff.contMDiffAt hfy hf le_rfl hz₀ BoundarylessManifold.isInteriorPoint
      (by rwa [hfs.mfderiv_eq]) (by simpa using hdim) univ univ_mem
  intro V hV
  -- Near the base point, the translated point lies in `V` and in the chart.
  have hgood : ∀ᶠ q in 𝓝 ((s₀ : E), z₀),
      q.2 ∈ V ∧ u q.2 ∈ φ.source ∧ φ (u q.2) - q.1 + s₀ ∈ φ.target := by
    have hc : ContinuousAt (fun q : E × X ↦ φ (u q.2) - q.1 + s₀) ((s₀ : E), z₀) :=
      hg.continuousAt
    refine (continuousAt_snd.eventually_mem hV).and
      ((continuousAt_snd.eventually (hu.continuousAt.eventually_mem
        (extChartAt_source_mem_nhds' hux))).and (hc.eventually_mem ?_))
    simp only [sub_add_cancel]
    exact extChartAt_target_mem_nhds' (φ.map_source hux)
  have hζt : Tendsto (fun p ↦ (p, ζ p)) (𝓝 (s₀ : E)) (𝓝 ((s₀ : E), z₀)) := by
    simpa [hζ₀] using (continuousAt_id.prodMk (hζc.continuousAt (hPo.mem_nhds hP₀))).tendsto
  have key : ∀ᶠ p in 𝓝 (s₀ : E), ∃ z ∈ V, ∃ y, u z = φ.symm (chartSphereCoord I x A r y p) := by
    filter_upwards [hζt.eventually hgood, hPo.mem_nhds hP₀] with p ⟨hpV, hsrc, htgt⟩ hpP
    obtain ⟨-, ⟨y, hy⟩, -⟩ := hζ p hpP
    have h : chartSphereCoord I x A r y s₀ = φ (u (ζ p)) - p + s₀ :=
      φ.symm.injOn (hs₀ y) htgt hy
    refine ⟨ζ p, hpV, y, ?_⟩
    rw [← φ.left_inv hsrc]
    congr 1
    calc φ (u (ζ p)) = (φ (u (ζ p)) - p + s₀) - s₀ + p := by abel
      _ = chartSphereCoord I x A r y p := by
        rw [← h, chartSphereCoord_def, chartSphereCoord_def]; abel
  exact (continuous_subtypeVal.tendsto s₀).eventually key

end SymplecticGeometry
