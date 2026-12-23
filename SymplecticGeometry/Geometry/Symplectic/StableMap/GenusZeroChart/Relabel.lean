/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Relabel
public import SymplecticGeometry.Geometry.Symplectic.StableMap.GenusZeroChart.Model

/-!
# Relabelling the auxiliary marks on the remodelled genus-zero spaces

The group `Equiv.Perm (Fin r)` acts on `Moduli (Fin 2 ⊕ Fin r)`, on the universal curve
`Moduli (Option (Fin 2 ⊕ Fin r))` and on its smooth locus `curveSmoothLocus (Fin 2 ⊕ Fin r)` by
relabelling the auxiliary marks (`StableCurve/Relabel.lean`, `Smooth/Relabel.lean`). Through the
type synonym `SymplecticGeometry.Remodel`, the first and the last act on `GenusZeroBase r` and
`GenusZeroSmoothLocus r` by the same maps. This file shows that these actions are smooth for the
models `CurveChartModel 0 2 r` and `ModelProd (CurveChartModel 0 2 r) ℂ`, as `Remodel` carries
an action by smooth maps over to its copy, and that the projection
and the inclusion of the smooth locus of `genusZeroNodalCurveFamily r` are equivariant. These are
what a curve chart (`SymplecticGeometry.CurveChart`) asks of its group, here
`Equiv.Perm (Fin r)`: an action on the base by smooth maps, a lift to the total space that covers
it, and smooth maps of the smooth locus that the lift restricts to.

## Main results

* `SymplecticGeometry.instContMDiffConstSMulGenusZeroBase`: relabelling the auxiliary marks is
  smooth on `GenusZeroBase r`.
* `SymplecticGeometry.instContMDiffConstSMulGenusZeroSmoothLocus`: relabelling the auxiliary
  marks is smooth on `GenusZeroSmoothLocus r`, for `1 ≤ r`.
* `SymplecticGeometry.genusZeroNodalCurveFamily_proj_smul`: the projection of
  `genusZeroNodalCurveFamily r` is equivariant.
* `SymplecticGeometry.genusZeroNodalCurveFamily_incl_smul`: the inclusion of its smooth locus is
  equivariant.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix D.
* [J. W. Robbin, D. A. Salamon, *A construction of the Deligne–Mumford orbifold*,
  J. Eur. Math. Soc. 8 (2006)][RobbinSalamon2006], §4.
-/

public section

open scoped Manifold ContDiff

namespace SymplecticGeometry

open StableCurve

variable {r : ℕ}

open scoped Moduli in
/-- **Relabelling the auxiliary marks is smooth on the base.** Each permutation of `Fin r` acts
on `GenusZeroBase r` by a smooth map, since it does so on `Moduli (Fin 2 ⊕ Fin r)`. Unlike the
atlas of `Moduli`, this instance is not scoped. -/
instance instContMDiffConstSMulGenusZeroBase :
    ContMDiffConstSMul 𝓘(ℝ, CurveChartModel 0 2 r) ∞ (Equiv.Perm (Fin r)) (GenusZeroBase r) :=
  inferInstance

open scoped Moduli in
/-- **Relabelling the auxiliary marks is smooth on the smooth locus.** Each permutation of `Fin r`
acts on `GenusZeroSmoothLocus r` by a smooth map, since it does so on
`curveSmoothLocus (Fin 2 ⊕ Fin r)`. -/
instance instContMDiffConstSMulGenusZeroSmoothLocus [Fact (3 ≤ Fintype.card (Fin 2 ⊕ Fin r))] :
    ContMDiffConstSMul (𝓘(ℝ, CurveChartModel 0 2 r).prod 𝓘(ℝ, ℂ)) ∞ (Equiv.Perm (Fin r))
      (GenusZeroSmoothLocus r) :=
  inferInstance

variable [Fact (3 ≤ Fintype.card (Fin 2 ⊕ Fin r))]

/-- **The projection of the genus-zero family is equivariant.** Relabelling a point of the total
space `Moduli (Option (Fin 2 ⊕ Fin r))` by `γ` relabels its image in `GenusZeroBase r` by `γ`. -/
theorem genusZeroNodalCurveFamily_proj_smul (γ : Equiv.Perm (Fin r))
    (x : Moduli (Option (Fin 2 ⊕ Fin r))) :
    (genusZeroNodalCurveFamily r).proj (γ • x) = γ • (genusZeroNodalCurveFamily r).proj x := by
  rw [genusZeroNodalCurveFamily_proj, Function.comp_apply, Function.comp_apply, proj_smul_sum,
    remodelHomeomorph_smul]

/-- **The inclusion of the smooth locus of the genus-zero family is equivariant.** The inclusion
of `GenusZeroSmoothLocus r` into `Moduli (Option (Fin 2 ⊕ Fin r))` takes the relabelling by `γ`
to the relabelling by `γ`. -/
theorem genusZeroNodalCurveFamily_incl_smul (γ : Equiv.Perm (Fin r)) (y : GenusZeroSmoothLocus r) :
    (genusZeroNodalCurveFamily r).incl (γ • y) = γ • (genusZeroNodalCurveFamily r).incl y := by
  rw [genusZeroNodalCurveFamily_incl, Function.comp_apply, Function.comp_apply,
    remodelHomeomorph_symm_smul, coe_smul_curveSmoothLocus_sum]

end SymplecticGeometry

end
