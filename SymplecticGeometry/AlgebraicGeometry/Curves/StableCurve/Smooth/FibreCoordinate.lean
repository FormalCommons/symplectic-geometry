/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Moduli
import Mathlib.Analysis.Complex.Polynomial.Basic
import SymplecticGeometry.Geometry.Manifold.Instances.OnePoint.Quadruple.AffineChart
import SymplecticGeometry.Geometry.Manifold.Instances.OnePoint.Quadruple.Coincidence

/-!
# Smoothness of the change of fibre coordinate of the universal curve

For triples `t`, `t'` of labels in `L`, the fibre coordinates of the universal curve over
`Moduli L` for `t` and for `t'` are related by a Möbius map
(`normalizedCoords_none_eq_crossRatio_normalizedCoords_proj`, in
`StableCurve/FibreCoordinate.lean`): over a base point `b`, the coordinate `ζ` for `t` goes to
`crossRatio (z 0 b) (z 1 b) (z 2 b) ζ`, where `z k b := normalizedCoords b t (t' k)` is the
coordinate of the mark `t' k` of `b` with respect to the marks of `t`.

This file shows that this change of coordinate is smooth in the base point and the fibre
coordinate together, with the manifold structure of `Moduli L` of `Smooth/Moduli.lean`: read in
`ℂ` by the affine chart, the map `(b, ζ) ↦ crossRatio (z 0 b) (z 1 b) (z 2 b) ζ` is smooth on the
set of `Moduli L × ℂ` where it is finite
(`Moduli.contMDiffOn_affineChart_crossRatio_normalizedCoords`), and this set is open
(`Moduli.isOpen_setOf_crossRatio_normalizedCoords_ne_infty`). The cross ratio is `∞` when two of
its first three points coincide (`OnePoint.crossRatio_of_not_pairwise_ne`), so on this set the
`z k b` are pairwise distinct. For a fixed base point, the map is holomorphic in `ζ` where it is
finite: that is `OnePoint.differentiableAt_affineChart_crossRatio` for the points `z k b`.

The proof does not split cases on which `z k b` is `∞`, which would not be stable under moving
`b`. Each `z k` is a smooth map to the Riemann sphere (`Moduli.contMDiff_normalizedCoords`), and
the affine reading of a cross ratio of points that move smoothly is smooth where it is finite
(`OnePoint.contMDiffAt_affineChart_crossRatio`).

## Main results

* `SymplecticGeometry.StableCurve.Moduli.isOpen_setOf_crossRatio_normalizedCoords_ne_infty`: the
  set where the change of fibre coordinate is finite is open.
* `SymplecticGeometry.StableCurve.Moduli.contMDiffOn_affineChart_crossRatio_normalizedCoords`: the
  change of fibre coordinate, read in `ℂ`, is smooth on that set.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix D.
-/

public section

open Set Filter Topology
open scoped ContDiff Manifold

namespace SymplecticGeometry

namespace StableCurve

namespace Moduli

variable {L : Type*} [Fintype L]

/-- **The change of fibre coordinate is finite on an open set.** For a triple `t` of labels and
labels `t' 0`, `t' 1`, `t' 2`, the set of pairs `(b, ζ)` in `Moduli L × ℂ` at which the cross
ratio of the normalized coordinates `normalizedCoords b t (t' k)` and of `ζ` is finite is open. On
this set these three coordinates are pairwise distinct (`OnePoint.crossRatio_of_not_pairwise_ne`).
-/
theorem isOpen_setOf_crossRatio_normalizedCoords_ne_infty (t : Fin 3 ↪ L) (t' : Fin 3 → L) :
    IsOpen {p : Moduli L × ℂ | OnePoint.crossRatio (normalizedCoords p.1 t (t' 0))
      (normalizedCoords p.1 t (t' 1)) (normalizedCoords p.1 t (t' 2)) p.2 ≠ OnePoint.infty} := by
  refine isOpen_iff_mem_nhds.2 fun p hp ↦ ?_
  have hne := not_not.1 (mt (OnePoint.crossRatio_of_not_pairwise_ne _) hp)
  have hz (k : Fin 3) : Continuous fun p : Moduli L × ℂ ↦ normalizedCoords p.1 t (t' k) :=
    (contMDiff_normalizedCoords t (t' k)).continuous.comp continuous_fst
  let F : Moduli L × ℂ → Fin 4 → OnePoint ℂ := fun p ↦
    ![normalizedCoords p.1 t (t' 0), normalizedCoords p.1 t (t' 1),
      normalizedCoords p.1 t (t' 2), (p.2 : OnePoint ℂ)]
  have hF : Continuous F := continuous_pi fun k ↦ by
    fin_cases k
    exacts [hz 0, hz 1, hz 2, OnePoint.continuous_coe.comp continuous_snd]
  exact ((OnePoint.continuousAt_crossRatio_of_pairwise_ne (p := F p) hne.1 hne.2.1 hne.2.2).comp
    hF.continuousAt).eventually_ne hp

/-- **The change of fibre coordinate is smooth.** For a triple `t` of labels and labels `t' 0`,
`t' 1`, `t' 2`, let `z k b := normalizedCoords b t (t' k)` for `b : Moduli L`. Then the map
`(b, ζ) ↦ crossRatio (z 0 b) (z 1 b) (z 2 b) ζ` on `Moduli L × ℂ`, read in `ℂ` by the affine
chart, is smooth on the set where it is finite, which is open
(`isOpen_setOf_crossRatio_normalizedCoords_ne_infty`). On this set the `z k b` are pairwise
distinct, since the cross ratio is `∞` otherwise (`OnePoint.crossRatio_of_not_pairwise_ne`).

For fixed `b`, the same map is holomorphic in `ζ` where it is finite: that is
`OnePoint.differentiableAt_affineChart_crossRatio` for the points `z k b`. -/
theorem contMDiffOn_affineChart_crossRatio_normalizedCoords (t : Fin 3 ↪ L) (t' : Fin 3 → L) :
    ContMDiffOn (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
      (fun p : Moduli L × ℂ ↦ OnePoint.affineChart (OnePoint.crossRatio
        (normalizedCoords p.1 t (t' 0)) (normalizedCoords p.1 t (t' 1))
        (normalizedCoords p.1 t (t' 2)) p.2))
      {p : Moduli L × ℂ | OnePoint.crossRatio (normalizedCoords p.1 t (t' 0))
        (normalizedCoords p.1 t (t' 1)) (normalizedCoords p.1 t (t' 2)) p.2 ≠ OnePoint.infty} := by
  intro p hp
  have hz (k : Fin 3) : ContMDiffAt
      (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
      (fun p : Moduli L × ℂ ↦ normalizedCoords p.1 t (t' k)) p :=
    ((contMDiff_normalizedCoords t (t' k)).comp contMDiff_fst).contMDiffAt
  exact (OnePoint.contMDiffAt_affineChart_crossRatio hp (hz 0) (hz 1) (hz 2)
    contMDiffAt_snd).contMDiffWithinAt

end Moduli

end StableCurve

end SymplecticGeometry

end
