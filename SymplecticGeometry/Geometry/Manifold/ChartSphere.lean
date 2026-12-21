/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.Instances.Sphere
public import TauCeti.Geometry.Manifold.RegularValue
import SymplecticGeometry.Geometry.Manifold.ContMDiff.Atlas
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Atlas
import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.Geometry.Manifold.MFDeriv.IsInvertible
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

In this library the family supplies small divisors for the stabilization of stable maps
([Pardon2016], Lemma 9.2.7): a member of the family that is transverse to a given map is picked by
parametric transversality, for which the family must be a smooth submersion. Neither the
injectivity of `A` nor a relation between `n` and the dimension of `E` is needed here.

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

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Lemma 9.2.7.
-/

public section

noncomputable section

open Set Filter Metric TauCeti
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

end SymplecticGeometry
