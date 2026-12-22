/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Moduli
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.NormalizedCoords

/-!
# Change of the fibre coordinate of the universal curve

The universal curve over `Moduli L` is `Moduli (Option L)`, with the moving point labelled `none`
and the projection `proj h` that forgets it. Over a point `w` of the universal curve, a triple
`t` of labels in `L` gives a fibre coordinate, the normalized coordinate
`normalizedCoords w (t.trans .some) none` of the moving point with respect to the marks of `t`.
This file shows that the fibre coordinates of two triples `t` and `t'` differ by a Möbius map
whose coefficients are read off the base point `proj h w`.

The normalized coordinates of the base point `proj h w` with respect to `t` are those of `w` at
the labels of `L` (`normalizedCoords_proj`, in `StableCurve/Moduli.lean`). With the change of the
normalizing triple on `moduliSet` (`normalizedCoords_eq_crossRatio_normalizedCoords`), this gives
the change of fibre coordinate (`normalizedCoords_none_eq_crossRatio_normalizedCoords_proj`): if
the coordinates of the marks of `t'` with respect to `t` on the base are distinct, the fibre
coordinate for `t'` is the cross ratio of these three coordinates with the fibre coordinate for
`t`.

## Main results

* `SymplecticGeometry.StableCurve.normalizedCoords_none_eq_crossRatio_normalizedCoords_proj`: the
  change of fibre coordinate between two triples of labels is a Möbius map.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix D.
-/

public section

open Function Set OnePoint

namespace SymplecticGeometry

namespace StableCurve

variable {L : Type*} [Fintype L]

/-- **The change of fibre coordinate of the universal curve is a Möbius map.** Let `w` be a point
of the universal curve over `Moduli L`, and let `t`, `t'` be triples of labels in `L` such that
the normalized coordinates `z k` of the marks `t' 0`, `t' 1`, `t' 2` of the base point `proj h w`
with respect to `t` are distinct. Then the fibre coordinate of `w` for `t'`, the normalized
coordinate of the moving point `none` with respect to the marks of `t'`, is the image of its
fibre coordinate for `t` under the Möbius map that sends `z 0`, `z 1`, `z 2` to `0`, `1`, `∞`.

The base point may be a curve with nodes: the hypothesis asks only that the marks of `t'` lie
apart on the component of the base where the marks of `t` lie apart. It cannot be dropped: when
two of the `z k` coincide, the right side is `∞` whatever the fibre coordinate for `t`
(`OnePoint.crossRatio_of_not_pairwise_ne`), while the fibre coordinate for `t'` takes every value
as `w` moves in its fibre. -/
theorem normalizedCoords_none_eq_crossRatio_normalizedCoords_proj (h : 3 ≤ Fintype.card L)
    (w : Moduli (Option L)) {t t' : Fin 3 ↪ L}
    (ht : Injective fun k ↦ normalizedCoords (proj h w) t (t' k)) :
    normalizedCoords w.val (t'.trans .some) none =
      crossRatio (normalizedCoords (proj h w) t (t' 0)) (normalizedCoords (proj h w) t (t' 1))
        (normalizedCoords (proj h w) t (t' 2)) (normalizedCoords w.val (t.trans .some) none) := by
  simp only [normalizedCoords_proj] at ht ⊢
  exact normalizedCoords_eq_crossRatio_normalizedCoords w.property ht none

end StableCurve

end SymplecticGeometry

end
