/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Relabel
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.UniversalCurve

/-!
# The relabelling actions are smooth

A permutation `γ` of the labels `L` acts on the space `Moduli L` of stable genus-zero curves and on
its universal curve `Moduli (Option L)` by relabelling the marks (`StableCurve/Relabel.lean`).
This file shows that these actions are smooth, for the smooth structures of `Smooth/Moduli.lean`
and `Smooth/UniversalCurve.lean`.

On the base, `γ • w` is `forgetHomeomorph γ⁻¹ _ w`, which is smooth
(`contMDiff_forgetHomeomorph`).

On the universal curve the action keeps the node locus (`smul_mem_nodeLocus_iff`), so it acts on
the smooth locus `curveSmoothLocus L`. In the product chart of `Smooth/UniversalCurve.lean` for a
triple `t` at `γ • y`, the base coordinate of `γ • y` is `γ • proj y` (`proj_smul`), smooth by the
case of the base, and its fibre coordinate is the value of `y` at the quadruple of the relabelled
triple, a finite cross ratio with the new mark, which is smooth on the smooth locus
(`contMDiffAt_affineChart_apply_curveSmoothLocus_of_none_mem`).

For labels `N ⊕ M`, a permutation of `M` acts as the permutation `Equiv.sumCongr (Equiv.refl N) γ`
of `N ⊕ M`, so its actions are smooth too.

## Main definitions

* `SymplecticGeometry.StableCurve.instMulActionPermCurveSmoothLocus`: the action of
  `Equiv.Perm L` on the smooth locus `curveSmoothLocus L` of the universal curve.
* `SymplecticGeometry.StableCurve.instMulActionPermCurveSmoothLocusSum`: the action of
  `Equiv.Perm M` on `curveSmoothLocus (N ⊕ M)`.

## Main results

* `SymplecticGeometry.StableCurve.Moduli.contMDiff_const_smul`,
  `SymplecticGeometry.StableCurve.Moduli.contMDiff_const_smul_sum`: the relabelling actions on
  the base are smooth.
* `SymplecticGeometry.StableCurve.contMDiff_const_smul_curveSmoothLocus`,
  `SymplecticGeometry.StableCurve.contMDiff_const_smul_curveSmoothLocus_sum`: the relabelling
  actions on the smooth locus of the universal curve are smooth.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix D.
-/

public section

namespace SymplecticGeometry.StableCurve

open Function Filter Topology
open scoped Manifold ContDiff Moduli

variable {L : Type*} [Fintype L]

/-! ### The base -/

/-- **Relabelling is smooth on the base.** For a permutation `γ` of the labels, the map
`w ↦ γ • w` of `Moduli L` is smooth. -/
theorem Moduli.contMDiff_const_smul (γ : Equiv.Perm L) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))) ∞ fun w : Moduli L ↦ γ • w := by
  intro w
  have h := Moduli.nonempty_iff.1 ⟨w⟩
  have heq : (fun w : Moduli L ↦ γ • w) = forgetHomeomorph (γ⁻¹ : Equiv.Perm L) h :=
    funext fun w ↦ smul_def γ w
  rw [heq]
  exact contMDiff_forgetHomeomorph _ h w

/-! ### The smooth locus of the universal curve -/

/-- **Relabelling the smooth locus.** A permutation `γ` of the labels acts on the smooth locus
`curveSmoothLocus L` of the universal curve as on `Moduli (Option L)`, which it may do since the
relabelling keeps the node locus (`smul_mem_nodeLocus_iff`). -/
instance instMulActionPermCurveSmoothLocus : MulAction (Equiv.Perm L) (curveSmoothLocus L) where
  smul γ y := ⟨γ • (y : Moduli (Option L)), fun h ↦ y.property (smul_mem_nodeLocus_iff.1 h)⟩
  one_smul y := Subtype.ext (one_smul _ (y : Moduli (Option L)))
  mul_smul γ δ y := Subtype.ext (mul_smul γ δ (y : Moduli (Option L)))

/-- The relabelling of a point of the smooth locus is its relabelling in `Moduli (Option L)`. -/
@[simp, norm_cast]
theorem coe_smul_curveSmoothLocus (γ : Equiv.Perm L) (y : curveSmoothLocus L) :
    ((γ • y : curveSmoothLocus L) : Moduli (Option L)) = γ • (y : Moduli (Option L)) :=
  (rfl)

instance : ContinuousConstSMul (Equiv.Perm L) (curveSmoothLocus L) where
  continuous_const_smul γ :=
    ((continuous_const_smul γ).comp continuous_subtypeVal).subtype_mk
      fun y : curveSmoothLocus L ↦ (γ • y).property

variable [hL : Fact (3 ≤ Fintype.card L)]

/-- **Relabelling is smooth on the smooth locus of the universal curve.** For a permutation `γ`
of the labels, the map `y ↦ γ • y` of `curveSmoothLocus L` is smooth. In the product chart for a
triple `t` at `γ • y`, its base coordinate is `γ • proj y` (`proj_smul`), and its fibre coordinate
is the value of `y` at the quadruple of `t` relabelled by `γ⁻¹`, a finite cross ratio with the new
mark. -/
theorem contMDiff_const_smul_curveSmoothLocus (γ : Equiv.Perm L) :
    ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))).prod 𝓘(ℝ, ℂ))
      (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))).prod 𝓘(ℝ, ℂ)) ∞
      fun y : curveSmoothLocus L ↦ γ • y := by
  intro y
  have ht := mem_fibreCoordChart_curveSmoothLocusTriple_source (γ • y)
  rw [← contMDiffWithinAt_univ]
  refine contMDiffWithinAt_curveSmoothLocus_of_fibreCoordChart ?_ ?_ ?_
  · rw [nhdsWithin_univ]
    exact ((continuous_const_smul γ).continuousAt (x := y)).preimage_mem_nhds
      (((fibreCoordChart hL.out _).open_source.preimage continuous_subtypeVal).mem_nhds ht)
  · have h : (fun z : curveSmoothLocus L ↦ proj hL.out ((γ • z : curveSmoothLocus L) :
        Moduli (Option L))) = (fun w : Moduli L ↦ γ • w) ∘
          (proj hL.out ∘ ((↑) : curveSmoothLocus L → Moduli (Option L))) :=
      funext fun z ↦ by simp [proj_smul]
    rw [h]
    exact ((Moduli.contMDiff_const_smul γ).comp
      (isSubmersion_proj_curveSmoothLocus L).contMDiff).contMDiffAt.contMDiffWithinAt
  · -- The fibre coordinate of `γ • z` is the value of `z` at the relabelled quadruple.
    refine (contMDiffAt_affineChart_apply_curveSmoothLocus_of_none_mem y
      (q := (curveSmoothLocusTriple (γ • y)).snocNone.trans
        (Equiv.optionCongr (γ⁻¹ : Equiv.Perm L)).toEmbedding) ?_
      ⟨3, by simp⟩).contMDiffWithinAt.congr (fun z _ ↦ by simp [fibreCoordChart_apply])
      (by simp [fibreCoordChart_apply])
    simpa using ((mem_fibreCoordChart_source_iff hL.out _).1 ht).2

/-! ### Relabelling a summand of the labels -/

variable {N M : Type*} [Fintype N] [Fintype M]

/-- **Relabelling a summand is smooth on the base.** For a permutation `γ` of `M`, the map
`w ↦ γ • w` of `Moduli (N ⊕ M)` is smooth: it is the relabelling by
`Equiv.sumCongr (Equiv.refl N) γ` (`smul_eq_sumCongr_smul`). -/
theorem Moduli.contMDiff_const_smul_sum (γ : Equiv.Perm M) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card (N ⊕ M) - 6)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card (N ⊕ M) - 6))) ∞
      fun w : Moduli (N ⊕ M) ↦ γ • w := by
  simpa only [smul_eq_sumCongr_smul] using
    Moduli.contMDiff_const_smul (Equiv.sumCongr (Equiv.refl N) γ)

/-- A permutation `γ` of `M` acts on the smooth locus `curveSmoothLocus (N ⊕ M)` as the
permutation `Equiv.sumCongr (Equiv.refl N) γ` of `N ⊕ M` (`smul_curveSmoothLocus_eq_sumCongr_smul`),
compatibly with its action on `Moduli (Option (N ⊕ M))` (`coe_smul_curveSmoothLocus_sum`). -/
instance instMulActionPermCurveSmoothLocusSum :
    MulAction (Equiv.Perm M) (curveSmoothLocus (N ⊕ M)) :=
  MulAction.compHom _ ((Equiv.Perm.sumCongrHom N M).comp (MonoidHom.inr _ _))

theorem smul_curveSmoothLocus_eq_sumCongr_smul (γ : Equiv.Perm M)
    (y : curveSmoothLocus (N ⊕ M)) :
    γ • y = (Equiv.sumCongr (Equiv.refl N) γ : Equiv.Perm (N ⊕ M)) • y :=
  (rfl)

/-- The relabelling of a point of `curveSmoothLocus (N ⊕ M)` by a permutation of `M` is its
relabelling in `Moduli (Option (N ⊕ M))`. -/
@[simp, norm_cast]
theorem coe_smul_curveSmoothLocus_sum (γ : Equiv.Perm M) (y : curveSmoothLocus (N ⊕ M)) :
    ((γ • y : curveSmoothLocus (N ⊕ M)) : Moduli (Option (N ⊕ M))) =
      γ • (y : Moduli (Option (N ⊕ M))) := by
  rw [smul_curveSmoothLocus_eq_sumCongr_smul, coe_smul_curveSmoothLocus,
    smul_option_eq_sumCongr_smul]

instance : ContinuousConstSMul (Equiv.Perm M) (curveSmoothLocus (N ⊕ M)) where
  continuous_const_smul γ := by
    simpa only [smul_curveSmoothLocus_eq_sumCongr_smul] using
      continuous_const_smul (Equiv.sumCongr (Equiv.refl N) γ : Equiv.Perm (N ⊕ M))

/-- **Relabelling a summand is smooth on the smooth locus of the universal curve.** For a
permutation `γ` of `M`, the map `y ↦ γ • y` of `curveSmoothLocus (N ⊕ M)` is smooth: it is the
relabelling by `Equiv.sumCongr (Equiv.refl N) γ` (`smul_curveSmoothLocus_eq_sumCongr_smul`). -/
theorem contMDiff_const_smul_curveSmoothLocus_sum [Fact (3 ≤ Fintype.card (N ⊕ M))]
    (γ : Equiv.Perm M) :
    ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card (N ⊕ M) - 6))).prod 𝓘(ℝ, ℂ))
      (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card (N ⊕ M) - 6))).prod 𝓘(ℝ, ℂ)) ∞
      fun y : curveSmoothLocus (N ⊕ M) ↦ γ • y := by
  simpa only [smul_curveSmoothLocus_eq_sumCongr_smul] using
    contMDiff_const_smul_curveSmoothLocus (Equiv.sumCongr (Equiv.refl N) γ)

end SymplecticGeometry.StableCurve

end
