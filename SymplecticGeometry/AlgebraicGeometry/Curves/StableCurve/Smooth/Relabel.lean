/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Relabel
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.UniversalCurve.Basic
public import Mathlib.Geometry.Manifold.Algebra.SMul

/-!
# The relabelling actions are smooth

A permutation `γ` of the labels `L` acts on the space `Moduli L` of stable genus-zero curves and on
its universal curve `Moduli (Option L)` by relabelling the marks (`StableCurve/Relabel.lean`).
This file shows that these actions are smooth, for the smooth structures of `Smooth/Moduli.lean`
and `Smooth/UniversalCurve/Basic.lean`.

On the base, `γ • w` is `forgetHomeomorph γ⁻¹ _ w`, which is smooth
(`contMDiff_forgetHomeomorph`).

On the universal curve the action keeps the node locus (`smul_mem_nodeLocus_iff`), so it acts on
the smooth locus `curveSmoothLocus L`. In the product chart of
`Smooth/UniversalCurve/Basic.lean` for a triple `t` at `γ • y`, the base coordinate of `γ • y` is
`γ • proj y` (`proj_smul`), smooth by the case of the base, and its fibre coordinate is the value
of `y` at the quadruple of the relabelled triple, a finite cross ratio with the new mark, which is
smooth on the smooth locus (`contMDiffAt_affineChart_apply_curveSmoothLocus_of_none_mem`).

For labels `N ⊕ M`, a permutation of `M` acts as the permutation `Equiv.sumCongr (Equiv.refl N) γ`
of `N ⊕ M`, so its actions are smooth too.

The smoothness of each action is an instance of Mathlib's `ContMDiffConstSMul`, so that
`contMDiff_const_smul γ` and the API of that class apply to it.

## Main definitions

* `SymplecticGeometry.StableCurve.curveSmoothLocusSubMulAction`: the smooth locus of the universal
  curve, as a `SubMulAction` of the relabelling action on `Moduli (Option L)`; it gives the action
  of `Equiv.Perm L` on `curveSmoothLocus L`.
* `SymplecticGeometry.StableCurve.instMulActionPermCurveSmoothLocusSum`: the action of
  `Equiv.Perm M` on `curveSmoothLocus (N ⊕ M)`.

## Main results

* `SymplecticGeometry.StableCurve.instContMDiffConstSMulPermModuli`,
  `SymplecticGeometry.StableCurve.instContMDiffConstSMulPermModuliSum`: the relabelling actions on
  the base are smooth.
* `SymplecticGeometry.StableCurve.instContMDiffConstSMulPermCurveSmoothLocus`,
  `SymplecticGeometry.StableCurve.instContMDiffConstSMulPermCurveSmoothLocusSum`: the relabelling
  actions on the smooth locus of the universal curve are smooth.
* `SymplecticGeometry.StableCurve.smul_markSectionSmoothLocus`: relabelling moves the sections of
  the marks into the smooth locus.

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

/-- **Relabelling is smooth on the base.** For each permutation `γ` of the labels, the map
`w ↦ γ • w` of `Moduli L` is smooth. -/
instance instContMDiffConstSMulPermModuli :
    ContMDiffConstSMul 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))) ∞ (Equiv.Perm L)
      (Moduli L) where
  contMDiff_const_smul γ w := by
    have h := Moduli.nonempty_iff.1 ⟨w⟩
    have heq : (fun w : Moduli L ↦ γ • w) = forgetHomeomorph (γ⁻¹ : Equiv.Perm L) h :=
      funext fun w ↦ smul_def γ w
    rw [heq]
    exact contMDiff_forgetHomeomorph _ h w

/-! ### The smooth locus of the universal curve -/

variable (L) in
/-- **Relabelling the smooth locus.** The smooth locus of the universal curve, the complement of
the node locus, as a `SubMulAction` of the relabelling action of `Equiv.Perm L` on
`Moduli (Option L)`: relabelling keeps the node locus (`smul_mem_nodeLocus_iff`). -/
def curveSmoothLocusSubMulAction : SubMulAction (Equiv.Perm L) (Moduli (Option L)) where
  carrier := (nodeLocus L)ᶜ
  smul_mem' _ _ hx h := hx (smul_mem_nodeLocus_iff.1 h)

@[simp]
theorem mem_curveSmoothLocusSubMulAction_iff {x : Moduli (Option L)} :
    x ∈ curveSmoothLocusSubMulAction L ↔ x ∉ nodeLocus L :=
  Iff.rfl

/-- A permutation `γ` of the labels acts on the smooth locus `curveSmoothLocus L` of the universal
curve as on `Moduli (Option L)` (`curveSmoothLocusSubMulAction`). -/
instance instMulActionPermCurveSmoothLocus : MulAction (Equiv.Perm L) (curveSmoothLocus L) :=
  inferInstanceAs (MulAction (Equiv.Perm L) (curveSmoothLocusSubMulAction L))

/-- The relabelling of a point of the smooth locus is its relabelling in `Moduli (Option L)`. -/
@[simp, norm_cast]
theorem coe_smul_curveSmoothLocus (γ : Equiv.Perm L) (y : curveSmoothLocus L) :
    ((γ • y : curveSmoothLocus L) : Moduli (Option L)) = γ • (y : Moduli (Option L)) :=
  (rfl)

instance : ContinuousConstSMul (Equiv.Perm L) (curveSmoothLocus L) :=
  inferInstanceAs (ContinuousConstSMul (Equiv.Perm L) (curveSmoothLocusSubMulAction L))

/-- **Relabelling moves the sections of the marks in the smooth locus.** The relabelling by `γ`
takes the section of the mark `i` over `w` to the section of the mark `γ i` over `γ • w`. -/
theorem smul_markSectionSmoothLocus (γ : Equiv.Perm L) (i : L) (w : Moduli L) :
    γ • markSectionSmoothLocus i w = markSectionSmoothLocus (γ i) (γ • w) := by
  ext1
  simp [smul_markSection]

variable [hL : Fact (3 ≤ Fintype.card L)]

/-- **Relabelling is smooth on the smooth locus of the universal curve.** For each permutation `γ`
of the labels, the map `y ↦ γ • y` of `curveSmoothLocus L` is smooth. In the product chart for a
triple `t` at `γ • y`, its base coordinate is `γ • proj y` (`proj_smul`), and its fibre coordinate
is the value of `y` at the quadruple of `t` relabelled by `γ⁻¹`, a finite cross ratio with the new
mark. -/
instance instContMDiffConstSMulPermCurveSmoothLocus :
    ContMDiffConstSMul (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))).prod 𝓘(ℝ, ℂ)) ∞
      (Equiv.Perm L) (curveSmoothLocus L) where
  contMDiff_const_smul γ y := by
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
      exact ((contMDiff_const_smul γ).comp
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

/-- **Relabelling a summand is smooth on the base.** For each permutation `γ` of `M`, the map
`w ↦ γ • w` of `Moduli (N ⊕ M)` is smooth: it is the relabelling by
`Equiv.sumCongr (Equiv.refl N) γ` (`smul_eq_sumCongr_smul`). -/
instance instContMDiffConstSMulPermModuliSum :
    ContMDiffConstSMul 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card (N ⊕ M) - 6))) ∞
      (Equiv.Perm M) (Moduli (N ⊕ M)) :=
  MulAction.contMDiffConstSMul_compHom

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

/-- **Relabelling a summand is smooth on the smooth locus of the universal curve.** For each
permutation `γ` of `M`, the map `y ↦ γ • y` of `curveSmoothLocus (N ⊕ M)` is smooth: it is the
relabelling by `Equiv.sumCongr (Equiv.refl N) γ` (`smul_curveSmoothLocus_eq_sumCongr_smul`). -/
instance instContMDiffConstSMulPermCurveSmoothLocusSum [Fact (3 ≤ Fintype.card (N ⊕ M))] :
    ContMDiffConstSMul (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card (N ⊕ M) - 6))).prod 𝓘(ℝ, ℂ))
      ∞ (Equiv.Perm M) (curveSmoothLocus (N ⊕ M)) :=
  MulAction.contMDiffConstSMul_compHom

end SymplecticGeometry.StableCurve

end
