/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.RegularValue.Scalar.Sublevel.Basic
public import TauCeti.Geometry.Manifold.Boundary.Interior
public import Mathlib.Geometry.Manifold.VectorField.Pullback
public import SymplecticGeometry.Topology.Order.Sublevel
import SymplecticGeometry.Geometry.Manifold.Boundary.Interior
import SymplecticGeometry.Geometry.Manifold.VectorField.Pullback
import TauCeti.Geometry.Manifold.VectorField.LocalDiffeomorph

/-!
# The interior of a regular sublevel is a local diffeomorphism onto its image

Let `f : M → ℝ` be a `C^m` function, `1 ≤ m`, on a boundaryless manifold modelled on a real space
`E` of dimension `n + 1`, and let `a` be a regular value of `f`. Tau Ceti gives the sublevel
`{x | f x ≤ a}` the atlas `TauCeti.scalarRegularSublevelChartedSpace`, modelled on
`EuclideanHalfSpace (n + 1)`, for which its charted interior is the strict sublevel `{x | f x < a}`
(`TauCeti.interior_scalarRegularSublevel`). In the library's terms, this charted interior is the
range of the inclusion of `{x | f x < a}`
(`TauCeti.interior_scalarRegularSublevel_eq_range_inclusion`).

This file shows that the inclusion of the sublevel into `M` is a `C^m` local diffeomorphism at
each point of the strict sublevel
(`TauCeti.isLocalDiffeomorphAt_subtypeVal_scalarRegularSublevel`). The inclusion is `C^m` and has
invertible differential everywhere (`TauCeti.contMDiff_subtypeVal_scalarRegularSublevel`,
`TauCeti.isInvertible_mfderiv_subtypeVal_scalarRegularSublevel`), so at an interior point the
inverse function theorem for manifolds, `TauCeti.isLocalDiffeomorphAt_of_mfderiv_eq`, applies.

Composing with the inclusion of the charted interior into the sublevel, a local diffeomorphism by
`ModelWithCorners.isLocalDiffeomorph_subtypeVal_interior`, the inclusion into `M` of the charted
interior `(𝓡∂ (n + 1)).interior {x | f x ≤ a}`, with its boundaryless charts modelled on
`EuclideanSpace ℝ (Fin (n + 1))`, is a `C^m` local diffeomorphism
(`TauCeti.isLocalDiffeomorph_coe_interior_scalarRegularSublevel`). Its differential sends the
pullback of a vector field `X` on `M`, taken first to the sublevel and then to its interior, back
to `X` (`TauCeti.mfderiv_coe_interior_scalarRegularSublevel_mpullback`).

For a function defined only on an open subset `U` of `M`, composing instead with the inclusion of
`U` into `M`, a local diffeomorphism by Tau Ceti's `TauCeti.isLocalDiffeomorph_subtype_val`, the
inclusion of the sublevel into `M` is a `C^m` local diffeomorphism at each point of its charted
interior (`TauCeti.isLocalDiffeomorphAt_coe_coe_scalarRegularSublevel`).

## References

* [J. M. Lee, *Introduction to Smooth Manifolds*][Lee2013], 2nd ed., Graduate Texts in Mathematics
  218, Springer, 2013, Theorem 4.5 (the inverse function theorem for manifolds) and Proposition 5.47
  (regular sublevel sets are regular domains).
-/

public section

open Module Set
open scoped ContDiff Manifold

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] {f : M → ℝ} {a : ℝ}
  {n : ℕ} [I.Boundaryless] [FiniteDimensional ℝ E] {m : ℕ∞ω} [IsManifold I m M]
  (hreg : IsRegularValue I 𝓘(ℝ) f a) (hn : finrank ℝ E = n + 1) (hm : 1 ≤ m)
  (hfm : ContMDiff I 𝓘(ℝ) m f)

/-- For Tau Ceti's atlas `TauCeti.scalarRegularSublevelChartedSpace` of the sublevel `{f ≤ a}` at
a regular value `a` of a `C^m` function, `1 ≤ m`, the manifold interior of `{f ≤ a}` is the range
of the inclusion of the open sublevel `{f < a}`. -/
theorem interior_scalarRegularSublevel_eq_range_inclusion :
    letI := scalarRegularSublevelChartedSpace (hfm.of_le hm) hreg hn
    (𝓡∂ (n + 1)).interior {x | f x ≤ a} =
      range (inclusion (s := (hfm.continuous.sublevelOpens a : Set M)) (t := {x | f x ≤ a})
        fun _ hx ↦ (hfm.continuous.mem_sublevelOpens.1 hx).le) := by
  rw [interior_scalarRegularSublevel hreg hn hm hfm]
  ext x
  simp [Subtype.ext_iff]

include hreg hn hm hfm in
/-- Let `a` be a regular value of a `C^m` function `f : M → ℝ`, `1 ≤ m`. At each point `x` of the
sublevel `{x | f x ≤ a}` with `f x < a`, that is at each point of its charted interior, the
inclusion of the sublevel, with its preferred atlas modelled on `EuclideanHalfSpace (n + 1)`, into
`M` is a `C^m` local diffeomorphism. -/
theorem isLocalDiffeomorphAt_subtypeVal_scalarRegularSublevel {x : {x | f x ≤ a}}
    (hx : f x < a) :
    letI := scalarRegularSublevelChartedSpace (hfm.of_le hm) hreg hn
    IsLocalDiffeomorphAt (𝓡∂ (n + 1)) I m (Subtype.val : {x | f x ≤ a} → M) x := by
  have : IsManifold I 1 M := .of_le hm
  let := scalarRegularSublevelChartedSpace (hfm.of_le hm) hreg hn
  have := isManifold_scalarRegularSublevel hreg hn hm hfm
  have hint : x ∈ (𝓡∂ (n + 1)).interior {x | f x ≤ a} := by
    rw [interior_scalarRegularSublevel hreg hn hm hfm]
    exact hx
  obtain ⟨e, he⟩ := isInvertible_mfderiv_subtypeVal_scalarRegularSublevel (hfm.of_le hm) hreg hn x
  exact isLocalDiffeomorphAt_of_mfderiv_eq
    (contMDiff_subtypeVal_scalarRegularSublevel hreg hn hm hfm).contMDiffOn isOpen_univ
    (mem_univ _) hint hm he

include hreg hn hm hfm in
/-- **The charted interior of a regular sublevel is a local diffeomorphism into the manifold.**
Let `a` be a regular value of a `C^m` function `f : M → ℝ`, `1 ≤ m`. The inclusion into `M` of the
charted interior `(𝓡∂ (n + 1)).interior {x | f x ≤ a}` of the sublevel, for the preferred atlas of
the sublevel and the boundaryless charts of the interior modelled on
`EuclideanSpace ℝ (Fin (n + 1))`, is a `C^m` local diffeomorphism. -/
theorem isLocalDiffeomorph_coe_interior_scalarRegularSublevel :
    letI := scalarRegularSublevelChartedSpace (hfm.of_le hm) hreg hn
    IsLocalDiffeomorph (𝓡 (n + 1)) I m
      (fun z : (𝓡∂ (n + 1)).interior {x | f x ≤ a} ↦ ((z : {x | f x ≤ a}) : M)) := by
  let := scalarRegularSublevelChartedSpace (hfm.of_le hm) hreg hn
  have := isManifold_scalarRegularSublevel hreg hn hm hfm
  have : IsManifold (𝓡∂ (n + 1)) 1 {x | f x ≤ a} := .of_le hm
  intro z
  have hz : f (z : {x | f x ≤ a}) < a :=
    (Set.ext_iff.1 (interior_scalarRegularSublevel hreg hn hm hfm) z).1 z.property
  exact ((𝓡∂ (n + 1)).isLocalDiffeomorph_subtypeVal_interior z).comp
    (hg := isLocalDiffeomorphAt_subtypeVal_scalarRegularSublevel hreg hn hm hfm hz)

include hreg hn hm hfm in
/-- Let `a` be a regular value of a `C^m` function `f : M → ℝ`, `1 ≤ m`, and `X` a vector field
on `M`. Pull `X` back to the sublevel `{x | f x ≤ a}`, with its preferred atlas, and then to the
charted interior of the sublevel. The differential of the inclusion of the charted interior into
`M` sends this field back to `X`. -/
theorem mfderiv_coe_interior_scalarRegularSublevel_mpullback (X : Π x : M, TangentSpace I x)
    (z : letI := scalarRegularSublevelChartedSpace (hfm.of_le hm) hreg hn
      (𝓡∂ (n + 1)).interior {x | f x ≤ a}) :
    letI := scalarRegularSublevelChartedSpace (hfm.of_le hm) hreg hn
    mfderiv (𝓡 (n + 1)) I
        (fun z : (𝓡∂ (n + 1)).interior {x | f x ≤ a} ↦ ((z : {x | f x ≤ a}) : M)) z
      (VectorField.mpullback (𝓡 (n + 1)) (𝓡∂ (n + 1)) Subtype.val
        (VectorField.mpullback (𝓡∂ (n + 1)) I Subtype.val X) z) = X z := by
  let := scalarRegularSublevelChartedSpace (hfm.of_le hm) hreg hn
  have := isManifold_scalarRegularSublevel hreg hn hm hfm
  have : IsManifold (𝓡∂ (n + 1)) 1 {x | f x ≤ a} := .of_le hm
  have : IsManifold I 1 M := .of_le hm
  have hval := (𝓡∂ (n + 1)).isLocalDiffeomorph_subtypeVal_interior
    (M := {x | f x ≤ a}) (n := m) z
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm
  rw [show (fun z : (𝓡∂ (n + 1)).interior {x | f x ≤ a} ↦ ((z : {x | f x ≤ a}) : M)) =
      Subtype.val ∘ Subtype.val from rfl,
    mfderiv_comp_apply z
      ((contMDiff_subtypeVal_scalarRegularSublevel hreg hn hm hfm).mdifferentiableAt hm0)
      (hval.mdifferentiableAt hm0),
    hval.mfderiv_mpullback_apply hm0,
    VectorField.mfderiv_apply_mpullback
      (isInvertible_mfderiv_subtypeVal_scalarRegularSublevel (hfm.of_le hm) hreg hn _)]

/-- Let `U` be an open subset of `M` and `a` a regular value of a `C^m` function `f : U → ℝ`,
`1 ≤ m`. At each point of the charted interior of the sublevel `{x | f x ≤ a}`, for its preferred
atlas modelled on `EuclideanHalfSpace (n + 1)`, the inclusion of the sublevel into `M` is a `C^m`
local diffeomorphism. -/
theorem isLocalDiffeomorphAt_coe_coe_scalarRegularSublevel {U : TopologicalSpace.Opens M}
    {f : U → ℝ} (hreg : IsRegularValue I 𝓘(ℝ) f a) (hn : finrank ℝ E = n + 1) (hm : 1 ≤ m)
    (hfm : ContMDiff I 𝓘(ℝ) m f) :
    letI := scalarRegularSublevelChartedSpace (hfm.of_le hm) hreg hn
    ∀ x ∈ (𝓡∂ (n + 1)).interior {x | f x ≤ a},
      IsLocalDiffeomorphAt (𝓡∂ (n + 1)) I m (fun x : {x | f x ≤ a} ↦ ((x : U) : M)) x := by
  let := scalarRegularSublevelChartedSpace (hfm.of_le hm) hreg hn
  intro x hx
  rw [interior_scalarRegularSublevel hreg hn hm hfm] at hx
  exact (isLocalDiffeomorphAt_subtypeVal_scalarRegularSublevel hreg hn hm hfm hx).comp
    (hg := isLocalDiffeomorph_subtype_val (x : U))

end TauCeti

end
