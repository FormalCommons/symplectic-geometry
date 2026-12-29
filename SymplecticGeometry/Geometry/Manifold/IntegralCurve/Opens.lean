/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.IntegralCurve.Maximal
public import Mathlib.Geometry.Manifold.VectorField.Pullback
import SymplecticGeometry.Geometry.Manifold.VectorField.Pullback

/-!
# Maximal integral curves of a field restricted to an open set

Let `v` be a vector field on a boundaryless manifold `M`, `C¹` at the points of an open set
`U : Opens M`. Its restriction `VectorField.mpullback I I Subtype.val v` to the open submanifold
`U` is a `C¹` field on `U` (`VectorField.contMDiff_mpullback_subtypeVal`), so it has maximal
integral curves there. This file carries them back to `M`:

* `isMIntegralCurveOn_subtypeVal_comp_maximalIntegralCurve_mpullback`: read in `M`, the maximal
  integral curve of the restriction through `x ∈ U` is an integral curve of `v` on its maximal
  interval, by `VectorField.isMIntegralCurveOn_mpullback_subtypeVal_iff`;
* `mem_maximalIntegralCurveInterval_mpullback_subtypeVal_of_isCompact_of_mapsTo_Ico` and its
  backward analogue `…_of_mapsTo_Ioc`: if, read in `M`, that curve stays in a compact set
  `K ⊆ U` for the times of its interval in `[0, c)` (or `(c, 0]`), then it is defined at time
  `c`. These are Tau Ceti's escape criteria
  `mem_maximalIntegralCurveInterval_of_isCompact_of_mapsTo_Ico` and `…_Ioc` on `U`, applied to
  the preimage of `K` in `U`, which is compact because `K ⊆ U`.

So a proof that needs a field `C¹` only on `U` can follow its curves on `U` and read them in `M`
without restricting the field by hand.

## References

* [M. W. Hirsch, *Differential Topology*][Hirsch1976], on maximal flows of vector fields
  and the uniqueness of their integral curves.
-/

public section

open Set TopologicalSpace
open scoped Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I 1 M] [BoundarylessManifold I M]
  {U : Opens M} {v : (x : M) → TangentSpace I x}

omit [BoundarylessManifold I M] in
/-- **The maximal integral curve of a restriction, read in `M`.** Let `v` be `C¹` on an open set
`U`. The maximal integral curve through `x ∈ U` of the restriction of `v` to `U`, composed with
the inclusion of `U`, is an integral curve of `v` on the maximal interval of that curve. -/
theorem isMIntegralCurveOn_subtypeVal_comp_maximalIntegralCurve_mpullback
    (hv : ContMDiffOn I I.tangent 1 (T% v) U) (x : U) :
    IsMIntegralCurveOn
      (Subtype.val ∘ maximalIntegralCurve (VectorField.mpullback I I Subtype.val v) x) v
      (maximalIntegralCurveInterval (VectorField.mpullback I I Subtype.val v) x) :=
  VectorField.isMIntegralCurveOn_mpullback_subtypeVal_iff.1
    (isMIntegralCurveOn_maximalIntegralCurve (VectorField.contMDiff_mpullback_subtypeVal hv))

/-- **Escape criterion in an open set, forward in time.** Let `v` be `C¹` on an open set `U`,
`K ⊆ U` compact and `c ≥ 0`. If, read in `M`, the maximal integral curve through `x ∈ U` of the
restriction of `v` to `U` lies in `K` at the times of its interval in `[0, c)`, then that curve
is defined at time `c`. -/
theorem mem_maximalIntegralCurveInterval_mpullback_subtypeVal_of_isCompact_of_mapsTo_Ico
    (hv : ContMDiffOn I I.tangent 1 (T% v) U) {K : Set M} (hK : IsCompact K) (hKU : K ⊆ U)
    {x : U} {c : ℝ} (hc : 0 ≤ c)
    (hmem : MapsTo (Subtype.val ∘ maximalIntegralCurve (VectorField.mpullback I I Subtype.val v) x)
      (maximalIntegralCurveInterval (VectorField.mpullback I I Subtype.val v) x ∩ Ico 0 c) K) :
    c ∈ maximalIntegralCurveInterval (VectorField.mpullback I I Subtype.val v) x :=
  mem_maximalIntegralCurveInterval_of_isCompact_of_mapsTo_Ico
    (VectorField.contMDiff_mpullback_subtypeVal hv)
    (Topology.IsInducing.subtypeVal.isCompact_preimage' hK (by simpa using hKU)) hc hmem

/-- **Escape criterion in an open set, backward in time.** Let `v` be `C¹` on an open set `U`,
`K ⊆ U` compact and `c ≤ 0`. If, read in `M`, the maximal integral curve through `x ∈ U` of the
restriction of `v` to `U` lies in `K` at the times of its interval in `(c, 0]`, then that curve
is defined at time `c`. -/
theorem mem_maximalIntegralCurveInterval_mpullback_subtypeVal_of_isCompact_of_mapsTo_Ioc
    (hv : ContMDiffOn I I.tangent 1 (T% v) U) {K : Set M} (hK : IsCompact K) (hKU : K ⊆ U)
    {x : U} {c : ℝ} (hc : c ≤ 0)
    (hmem : MapsTo (Subtype.val ∘ maximalIntegralCurve (VectorField.mpullback I I Subtype.val v) x)
      (maximalIntegralCurveInterval (VectorField.mpullback I I Subtype.val v) x ∩ Ioc c 0) K) :
    c ∈ maximalIntegralCurveInterval (VectorField.mpullback I I Subtype.val v) x :=
  mem_maximalIntegralCurveInterval_of_isCompact_of_mapsTo_Ioc
    (VectorField.contMDiff_mpullback_subtypeVal hv)
    (Topology.IsInducing.subtypeVal.isCompact_preimage' hK (by simpa using hKU)) hc hmem

end
