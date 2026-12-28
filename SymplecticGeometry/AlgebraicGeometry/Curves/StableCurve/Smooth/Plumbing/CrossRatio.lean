/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.MarkAtPoint
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Plumbing.Matrix
public import TauCeti.Topology.Compactification.OnePoint.Division
import Mathlib.Analysis.Complex.Polynomial.Basic
import SymplecticGeometry.Data.Fin.Tuple.Injective
import SymplecticGeometry.LinearAlgebra.Matrix.Determinant.Basic
import SymplecticGeometry.Topology.Compactification.OnePoint.CrossRatio
import SymplecticGeometry.Topology.Constructions.Pi
public import SymplecticGeometry.Topology.Compactification.OnePoint.ProjectiveLine
public import SymplecticGeometry.Topology.Constructions.Subtype

/-!
# The plumbing of a stable tree of spheres

This file defines the plumbing of a stable tree of spheres `C : TreeCurve L`, as in
McDuff–Salamon's Appendix D, from the parameters along the stratum of
`Smooth/Plumbing/Stratum.lean` and the gluing parameters, through the vectors of the marks of
`Smooth/Plumbing/Matrix.lean`, and the point `TreeCurve.toModuli C hC` of the space of stable
curves of `C`.

For any branch matrices `M` and homogeneous coordinates `m` of the marks, a component `w` and a
quadruple `q` of labels, `TreeCurve.crossRatioNum C M m w q` and `TreeCurve.crossRatioDen C M m w q`
are the numerator and the denominator of the cross ratio of the vectors of the marks of `q` on
`w`, as below; they commute with ring homomorphisms (`TreeCurve.map_crossRatioNum`,
`TreeCurve.map_crossRatioDen`). The plumbing uses them for the plumbing matrices.

For branch matrices `M p` and homogeneous coordinates `m p` of the marks that depend continuously
on a parameter `p` in any topological space, the vectors of the marks depend continuously on `p`
(`TreeCurve.continuous_markVector`, in `Smooth/Plumbing/Matrix.lean`), and so do the numerators
and the denominators of their cross ratios (`TreeCurve.continuous_crossRatioNum`,
`TreeCurve.continuous_crossRatioDen`); for fixed complex branch matrices, these are `C^n` in a `C^n`
family of coordinates of the marks (`TreeCurve.contDiff_crossRatioNum`,
`TreeCurve.contDiff_crossRatioDen`). Since `projDiv ↑a ↑b` is `OnePoint.ofHomogeneous ![a, b]`,
which is continuous away from `0`, the quotient `projDiv` of the numerator by the denominator is
continuous at every parameter where they do not both vanish
(`TreeCurve.continuousAt_projDiv_crossRatioNum_of_ne_zero`,
`TreeCurve.eventually_continuousAt_projDiv_crossRatioNum_of_ne_zero`), even where two marks of
the quadruple have dependent vectors. Where the vectors of the marks of `q 0`, `q 1`, `q 2` on
`w` are pairwise independent and that of `q 3` is nonzero, the numerator and the denominator do
not vanish together (`TreeCurve.crossRatioNum_ne_zero_or_crossRatioDen_ne_zero`), and their
quotient is the cross ratio of the points `OnePoint.ofHomogeneous` of the four vectors
(`TreeCurve.projDiv_crossRatioNum_crossRatioDen`, from `OnePoint.crossRatio_eq_det`); so it is
continuous in `p` near a parameter where these conditions hold
(`TreeCurve.continuousAt_projDiv_crossRatioNum`,
`TreeCurve.eventually_continuousAt_projDiv_crossRatioNum`). Where moreover the matrices of a
branch and of its reverse multiply to a nonzero scalar at their node, the vectors of the marks on
one component are related to those on any other by an invertible matrix, so the cross ratios are
those of a configuration (`TreeCurve.projDiv_crossRatioNum_mem_range`). If near `p₀` every
parameter is a limit of such parameters, and at `p₀` the numerators and the denominators do not
both vanish, the cross ratios lie in the closed set `moduliSet L` near `p₀`
(`TreeCurve.eventually_projDiv_crossRatioNum_mem_moduliSet_of_ne_zero`); in particular this holds
where the conditions above hold at `p₀` and the parameters at which the matrices compose up to
nonzero scalars are dense near `p₀` (`TreeCurve.eventually_projDiv_crossRatioNum_mem_moduliSet`).

For a quadruple `q` of labels, `TreeCurve.plumbComponent C q` is the median of `q 0`, `q 1`,
`q 2` (`TreeCurve.median`, of `StableCurve/Tree/PointToward.lean`): the only component onto which
the projections of the marks of `q 0`, `q 1`, `q 2` are distinct (`TreeCurve.eq_plumbComponent_iff`,
from `TreeCurve.eq_median_iff`). With `v k` the vectors of the marks of `q k` on it, over the
polynomial ring of the parameters, and `[u, w]` the determinant of the
matrix with rows `u` and `w`, the cross ratio `TreeCurve.plumbCrossRatios C s t q` is the
quotient of `TreeCurve.plumbNum C q = [v₂, v₁] [v₀, v₃]` by `TreeCurve.plumbDen C q =
[v₀, v₁] [v₂, v₃]` at `(s, t)`, taken in `OnePoint ℂ` by Tau Ceti's `OnePoint.projDiv`: the quotient
of `TreeCurve.crossRatioNum` by `TreeCurve.crossRatioDen` for the plumbing matrices
(`TreeCurve.plumbCrossRatios_eq_projDiv`). The plumbing matrices depend continuously on the
parameters (`TreeCurve.continuous_plumbingMatrix_stratumCoord_add`), and near `(0, 0)` the first
three vectors span distinct lines, so the results above apply, and no power of the `t f` has to
be divided out. At `(0, 0)` it is `C.crossRatios` (`TreeCurve.plumbCrossRatios_zero`), so
where the cross ratio of the tree is finite the denominator does not vanish near `(0, 0)`
(`TreeCurve.eventually_eval_plumbDen_ne_zero`). The cross ratios of the plumbing are continuous
near `(0, 0)`
(`TreeCurve.eventually_continuousAt_plumbCrossRatios`), and, since the parameters where no `t f`
vanishes are dense and there the plumbing matrices of a branch and of its reverse multiply to
`t f`, they lie in `moduliSet L` near `(0, 0)`
(`TreeCurve.eventually_plumbCrossRatios_mem_moduliSet`). At `(0, 0)`
this says that the cross ratios of a stable tree lie in `moduliSet L`
(`TreeCurve.crossRatios_mem_moduliSet`), so a stable tree `C` defines a point
`TreeCurve.toModuli C hC` of `Moduli L`. It depends only on the isomorphism class of `C`
(`TreeCurve.toModuli_eq_of_iso`), and for the curve with one component it is the cross-ratio
vector of the configuration (`TreeCurve.toModuli_ofConfig`). The plumbing
`TreeCurve.plumb C hC s t` of a stable tree is the point with the cross ratios
`TreeCurve.plumbCrossRatios C s t`, so near `(0, 0)` its cross ratios are quotients of polynomials
in `(s, t)` that do not vanish together (`TreeCurve.crossRatios_plumb`), and at `(0, 0)` it is
`C.toModuli hC` (`TreeCurve.plumb_zero`). More generally, at gluing parameters `0` and any `s`
along the stratum, the vectors of the marks span the projections in the deformation along the
stratum, so the cross ratios of the plumbing are those of `TreeCurve.stratumDeform C s hs`
(`TreeCurve.plumbCrossRatios_eq_crossRatios_stratumDeform`) and the plumbing is the point of that
stable tree (`TreeCurve.plumb_eq_toModuli_stratumDeform`).

For the tree `C.markAt v z hz` with a new mark at a point `z` of `v` that is not special
(`StableCurve/MarkAtPoint.lean`), the vectors of the marks do not depend on `z`
(`TreeCurve.markVector_markAt_congr`), and neither do the numerators and denominators of their
cross ratios. Moving `z` changes no comparison between the projections of the marks, so it does
not change `plumbComponent` either (`TreeCurve.plumbComponent_markAt_congr`, from
`TreeCurve.plumbComponent_withMarking_congr` for any two markings with the same comparisons).
Moving the new mark from `v` to the other end `v'` of a branch keeps its projection onto every
other component, since such a component sees `v` and `v'` in the same direction
(`TreeCurve.flagPointToward_tgt_of_ne`); so it keeps the projections of all the marks onto that
component (`TreeCurve.pointToward_markAt_eq_of_ne`). If the matrix `M e` of the branch sends the
coordinates `w'` of the new mark on `v'` to a nonzero multiple of its coordinates `w` on `v`, and
`M e * M e.rev` is a nonzero scalar, then moving the new mark scales the vector of each mark on a
fixed component by a nonzero factor (`TreeCurve.exists_markVector_markAt_eq_smul`), and `M e`
carries the vectors on `v'` to nonzero multiples of the vectors on `v`
(`TreeCurve.exists_mulVec_markVector_markAt_eq_smul`). `Smooth/Plumbing/Branch.lean` goes on from
there: through the tree with a new sphere at the node of the branch, `plumbComponent` stays the
same unless it is `v` for the new mark on `v` and `v'` for the new mark on `v'`
(`TreeCurve.plumbComponent_markAt_eq_or`).

## Main definitions

* `SymplecticGeometry.StableCurve.TreeCurve.crossRatioNum`,
  `SymplecticGeometry.StableCurve.TreeCurve.crossRatioDen`: the numerator and the denominator of
  the cross ratio of four marks, for any branch matrices.
* `SymplecticGeometry.StableCurve.TreeCurve.plumbCrossRatios`: the cross ratios of the plumbing,
  quotients of the polynomials `SymplecticGeometry.StableCurve.TreeCurve.plumbNum` and
  `SymplecticGeometry.StableCurve.TreeCurve.plumbDen`.
* `SymplecticGeometry.StableCurve.TreeCurve.toModuli`: the point of the space of stable curves of
  a stable tree of spheres.
* `SymplecticGeometry.StableCurve.TreeCurve.plumb`: the plumbing of a stable tree of spheres.

## Main results

* `SymplecticGeometry.StableCurve.TreeCurve.continuousAt_projDiv_crossRatioNum`,
  `SymplecticGeometry.StableCurve.TreeCurve.eventually_continuousAt_projDiv_crossRatioNum`: the
  cross ratios of the marks are continuous for continuous families of branch matrices and mark
  coordinates.
* `SymplecticGeometry.StableCurve.TreeCurve.continuousAt_projDiv_crossRatioNum_of_ne_zero`,
  `TreeCurve.eventually_continuousAt_projDiv_crossRatioNum_of_ne_zero`:
  the same where only the numerator or the denominator is known to be nonzero.
* `SymplecticGeometry.StableCurve.TreeCurve.eventually_projDiv_crossRatioNum_mem_moduliSet`:
  they lie in the space of stable curves where the branch matrices compose up to nonzero scalars
  on a dense set of parameters.
* `TreeCurve.eventually_projDiv_crossRatioNum_mem_moduliSet_of_ne_zero`:
  they lie in the space of stable curves near `p₀` if, at `p₀`, the numerator or the denominator
  of each cross ratio is nonzero, and if near `p₀` every parameter is a limit of parameters where
  the branch matrices compose up to nonzero scalars, the vectors of the marks are nonzero, those
  of the first three marks of each quadruple are pairwise independent, and those of two distinct
  marks on the component of the first are independent.
* `SymplecticGeometry.StableCurve.TreeCurve.eventually_plumbCrossRatios_mem_moduliSet`: near
  `(0, 0)` the cross ratios of the plumbing lie in the space of stable curves.
* `SymplecticGeometry.StableCurve.TreeCurve.crossRatios_mem_moduliSet`: the cross ratios of a
  stable tree of spheres lie in the space of stable curves.
* `SymplecticGeometry.StableCurve.TreeCurve.toModuli_eq_of_iso`: isomorphic stable trees give the
  same point.
* `SymplecticGeometry.StableCurve.TreeCurve.crossRatios_plumb`: near `(0, 0)` the cross ratios of
  the plumbing are quotients of polynomials in the parameters.
* `SymplecticGeometry.StableCurve.TreeCurve.eventually_continuousAt_plumb`: the plumbing is
  continuous near `(0, 0)`.
* `SymplecticGeometry.StableCurve.TreeCurve.plumb_zero`: the plumbing of a stable tree at
  parameters `(0, 0)` is its point.
* `SymplecticGeometry.StableCurve.TreeCurve.plumbCrossRatios_eq_crossRatios_stratumDeform`,
  `SymplecticGeometry.StableCurve.TreeCurve.plumb_eq_toModuli_stratumDeform`: at gluing
  parameters `0` the plumbing is the point of the deformation along the stratum.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix D.
-/

public noncomputable section

open Set Filter Topology TauCeti NodalGluing OnePoint
open scoped MatrixGroups

namespace SymplecticGeometry.StableCurve

universe u

namespace TreeCurve

variable {L : Type u} (C : TreeCurve L)

/-! ### Cross ratios of the vectors of the marks -/

section CrossRatio

open Matrix

variable {R S : Type*} [CommRing R] [CommRing S]

/-- **The numerator of the cross ratio of four marks on a component**, for any branch matrices
`M` and homogeneous coordinates `m` of the marks: `[v₂, v₁] [v₀, v₃]` for the vectors `v k` of
the marks of `q k` on `w`, writing `[u, u']` for the determinant of the matrix with rows `u`
and `u'`. -/
def crossRatioNum (M : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) R) (m : L → Fin 2 → R)
    (w : C.V) (q : Fin 4 ↪ L) : R :=
  (of ![C.markVector M m w (q 2), C.markVector M m w (q 1)]).det *
    (of ![C.markVector M m w (q 0), C.markVector M m w (q 3)]).det

/-- The definition of the numerator of the cross ratio of four marks. -/
theorem crossRatioNum_def (M : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) R)
    (m : L → Fin 2 → R) (w : C.V) (q : Fin 4 ↪ L) :
    C.crossRatioNum M m w q = (of ![C.markVector M m w (q 2), C.markVector M m w (q 1)]).det *
      (of ![C.markVector M m w (q 0), C.markVector M m w (q 3)]).det :=
  (rfl)

/-- **The denominator of the cross ratio of four marks on a component**, for any branch matrices
`M` and homogeneous coordinates `m` of the marks: `[v₀, v₁] [v₂, v₃]` for the vectors `v k` of
the marks of `q k` on `w`. -/
def crossRatioDen (M : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) R) (m : L → Fin 2 → R)
    (w : C.V) (q : Fin 4 ↪ L) : R :=
  (of ![C.markVector M m w (q 0), C.markVector M m w (q 1)]).det *
    (of ![C.markVector M m w (q 2), C.markVector M m w (q 3)]).det

/-- The definition of the denominator of the cross ratio of four marks. -/
theorem crossRatioDen_def (M : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) R)
    (m : L → Fin 2 → R) (w : C.V) (q : Fin 4 ↪ L) :
    C.crossRatioDen M m w q = (of ![C.markVector M m w (q 0), C.markVector M m w (q 1)]).det *
      (of ![C.markVector M m w (q 2), C.markVector M m w (q 3)]).det :=
  (rfl)

/-- A ring homomorphism carries the determinant of the vectors of two marks to that for the
images of the branch matrices and of the homogeneous coordinates of the marks. -/
theorem map_det_markVector (φ : R →+* S) (M : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) R)
    (m : L → Fin 2 → R) (w : C.V) (i j : L) :
    φ (of ![C.markVector M m w i, C.markVector M m w j]).det =
      (of ![C.markVector (fun e ↦ φ.mapMatrix (M e)) (fun k ↦ φ ∘ m k) w i,
        C.markVector (fun e ↦ φ.mapMatrix (M e)) (fun k ↦ φ ∘ m k) w j]).det := by
  rw [← map_markVector, ← map_markVector]
  simp [det_fin_two]

/-- A ring homomorphism carries the numerator of the cross ratio of four marks to the numerator
for the images of the branch matrices and of the homogeneous coordinates of the marks. -/
theorem map_crossRatioNum (φ : R →+* S) (M : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) R)
    (m : L → Fin 2 → R) (w : C.V) (q : Fin 4 ↪ L) :
    φ (C.crossRatioNum M m w q) =
      C.crossRatioNum (fun e ↦ φ.mapMatrix (M e)) (fun k ↦ φ ∘ m k) w q := by
  rw [crossRatioNum_def, crossRatioNum_def, map_mul, map_det_markVector, map_det_markVector]

/-- A ring homomorphism carries the denominator of the cross ratio of four marks to the
denominator for the images of the branch matrices and of the homogeneous coordinates of the
marks. -/
theorem map_crossRatioDen (φ : R →+* S) (M : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) R)
    (m : L → Fin 2 → R) (w : C.V) (q : Fin 4 ↪ L) :
    φ (C.crossRatioDen M m w q) =
      C.crossRatioDen (fun e ↦ φ.mapMatrix (M e)) (fun k ↦ φ ∘ m k) w q := by
  rw [crossRatioDen_def, crossRatioDen_def, map_mul, map_det_markVector, map_det_markVector]

end CrossRatio

/-! ### Cross ratios for continuous families of branch matrices -/

section Family

open Matrix

section Pointwise

variable {K : Type*} [Field K] [DecidableEq K]
  {M : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) K} {m : L → Fin 2 → K} {w : C.V}
  {q : Fin 4 ↪ L}

omit [DecidableEq K] in
/-- If the vectors of the marks of `q 0`, `q 1`, `q 2` on `w` are pairwise independent and that of
`q 3` is nonzero, the four vectors are nonzero. -/
theorem markVector_ne_zero_of_det_ne_zero (h3 : C.markVector M m w (q 3) ≠ 0)
    (h01 : (of ![C.markVector M m w (q 0), C.markVector M m w (q 1)]).det ≠ 0)
    (h02 : (of ![C.markVector M m w (q 0), C.markVector M m w (q 2)]).det ≠ 0) (k : Fin 4) :
    C.markVector M m w (q k) ≠ 0 := by
  fin_cases k
  exacts [left_ne_zero_of_det_ne_zero h01, right_ne_zero_of_det_ne_zero h01,
    right_ne_zero_of_det_ne_zero h02, h3]

/-- **The cross ratio of four marks in homogeneous coordinates.** If the vectors of the marks of
`q 0`, `q 1`, `q 2` on `w` are pairwise independent and that of `q 3` is nonzero, the quotient
`projDiv` of `TreeCurve.crossRatioNum C M m w q` by `TreeCurve.crossRatioDen C M m w q` is the
cross ratio of the points `ofHomogeneous` of the four vectors. -/
theorem projDiv_crossRatioNum_crossRatioDen (h3 : C.markVector M m w (q 3) ≠ 0)
    (h01 : (of ![C.markVector M m w (q 0), C.markVector M m w (q 1)]).det ≠ 0)
    (h02 : (of ![C.markVector M m w (q 0), C.markVector M m w (q 2)]).det ≠ 0)
    (h12 : (of ![C.markVector M m w (q 1), C.markVector M m w (q 2)]).det ≠ 0) :
    projDiv ↑(C.crossRatioNum M m w q) ↑(C.crossRatioDen M m w q) =
      crossRatio (ofHomogeneous (C.markVector M m w (q 0)))
        (ofHomogeneous (C.markVector M m w (q 1))) (ofHomogeneous (C.markVector M m w (q 2)))
        (ofHomogeneous (C.markVector M m w (q 3))) := by
  have hv := C.markVector_ne_zero_of_det_ne_zero h3 h01 h02
  have hne {k l : Fin 4} (h : (of ![C.markVector M m w (q k), C.markVector M m w (q l)]).det ≠ 0) :
      ofHomogeneous (C.markVector M m w (q k)) ≠ ofHomogeneous (C.markVector M m w (q l)) :=
    (ofHomogeneous_eq_ofHomogeneous_iff (hv k) (hv l)).not.2 h
  rw [crossRatio_eq_det (p := fun k ↦ ofHomogeneous (C.markVector M m w (q k))) hv
    (fun k ↦ equivProjectivization_ofHomogeneous (hv k)) (hne h01) (hne h02) (hne h12),
    crossRatioNum_def, crossRatioDen_def]

omit [DecidableEq K] in
/-- **The numerator and the denominator of the cross ratio of four marks do not vanish together**
where the vectors of the marks of `q 0`, `q 1`, `q 2` on `w` are pairwise independent and that of
`q 3` is nonzero: otherwise the point of the mark of `q 3` would be both that of `q 0` and that
of `q 2`. -/
theorem crossRatioNum_ne_zero_or_crossRatioDen_ne_zero (h3 : C.markVector M m w (q 3) ≠ 0)
    (h01 : (of ![C.markVector M m w (q 0), C.markVector M m w (q 1)]).det ≠ 0)
    (h02 : (of ![C.markVector M m w (q 0), C.markVector M m w (q 2)]).det ≠ 0)
    (h12 : (of ![C.markVector M m w (q 1), C.markVector M m w (q 2)]).det ≠ 0) :
    C.crossRatioNum M m w q ≠ 0 ∨ C.crossRatioDen M m w q ≠ 0 := by
  classical
  have hv0 := C.markVector_ne_zero_of_det_ne_zero h3 h01 h02 0
  have hv1 := C.markVector_ne_zero_of_det_ne_zero h3 h01 h02 1
  have hv2 := C.markVector_ne_zero_of_det_ne_zero h3 h01 h02 2
  rw [crossRatioNum_def, crossRatioDen_def]
  by_contra! h
  obtain ⟨hP, hQ⟩ := h
  have h23 := (ofHomogeneous_eq_ofHomogeneous_iff hv2 h3).2 ((mul_eq_zero.1 hQ).resolve_left h01)
  have h21 : (of ![C.markVector M m w (q 2), C.markVector M m w (q 1)]).det ≠ 0 := fun h ↦
    h12 ((ofHomogeneous_eq_ofHomogeneous_iff hv1 hv2).1
      ((ofHomogeneous_eq_ofHomogeneous_iff hv2 hv1).2 h).symm)
  have h03 := (ofHomogeneous_eq_ofHomogeneous_iff hv0 h3).2 ((mul_eq_zero.1 hP).resolve_left h21)
  exact h02 ((ofHomogeneous_eq_ofHomogeneous_iff hv0 hv2).1 (h03.trans h23.symm))

end Pointwise

section Range

variable {M : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ} {m : L → Fin 2 → ℂ}

/-- **Where the branch matrices compose up to nonzero scalars, the cross ratios of the marks are
those of a configuration.** Let `w q` be a component for each quadruple `q`. If the matrices of a
branch and of its reverse multiply to a nonzero scalar at their node, the vectors of the marks
are nonzero, those of `q 0`, `q 1`, `q 2` on `w q` are pairwise independent, and the vectors of
two distinct marks on the component of the first are independent, then the quotients `projDiv`
of `TreeCurve.crossRatioNum C M m (w q) q` by `TreeCurve.crossRatioDen C M m (w q) q` are the
cross ratios of an injective map `L ↪ OnePoint ℂ`. -/
theorem projDiv_crossRatioNum_mem_range {c : C.Flag → ℂ} (hc : ∀ f, c f ≠ 0)
    (hM : ∀ e, M e * M ((serreGraph C.data).rev e) = c e.1 • 1) (w : (Fin 4 ↪ L) → C.V)
    (hv : ∀ v i, C.markVector M m v i ≠ 0)
    (hq : ∀ q : Fin 4 ↪ L,
      (of ![C.markVector M m (w q) (q 0), C.markVector M m (w q) (q 1)]).det ≠ 0 ∧
      (of ![C.markVector M m (w q) (q 0), C.markVector M m (w q) (q 2)]).det ≠ 0 ∧
      (of ![C.markVector M m (w q) (q 1), C.markVector M m (w q) (q 2)]).det ≠ 0)
    (hij : ∀ i j, i ≠ j →
      (of ![C.markVector M m (C.marking.point i).1 i,
        C.markVector M m (C.marking.point i).1 j]).det ≠ 0) :
    (fun q ↦ projDiv ↑(C.crossRatioNum M m (w q) q) ↑(C.crossRatioDen M m (w q) q)) ∈
      range (StableCurve.crossRatios (L := L)) := by
  obtain ⟨w₀⟩ := (inferInstance : Nonempty C.V)
  -- The vectors of a mark on two components correspond under the transition matrix.
  have hT (v v' : C.V) (i : L) := C.exists_markVector_eq_smul_mulVec hc hM m v v' i
  have hdetT (v v' : C.V) :=
    C.det_transitionMatrix_ne_zero (C.det_ne_zero_of_mul_rev_eq_smul hc hM) v v'
  have hinj : Function.Injective fun i ↦ ofHomogeneous (C.markVector M m w₀ i) := by
    intro i j hpij
    by_contra hne
    exact C.det_markVector_ne_zero_of_det_markVector_ne_zero hc hM m w₀ (hij i j hne)
      ((ofHomogeneous_eq_ofHomogeneous_iff (hv w₀ i) (hv w₀ j)).1 hpij)
  refine ⟨⟨_, hinj⟩, funext fun q ↦ ?_⟩
  obtain ⟨h01, h02, h12⟩ := hq q
  rw [StableCurve.crossRatios_apply, C.projDiv_crossRatioNum_crossRatioDen (hv _ _) h01 h02 h12]
  -- The points of the marks on `w q` are the images of those on `w₀` under the transition
  -- matrix.
  obtain ⟨g, hgT⟩ := (Matrix.isUnit_iff_isUnit_det _).2 (hdetT (w q) w₀).isUnit
  have hg (i : L) : ofHomogeneous (C.markVector M m (w q) i) =
      g • ofHomogeneous (C.markVector M m w₀ i) := by
    obtain ⟨a, ha, hai⟩ := hT (w q) w₀ i
    rw [← ofHomogeneous_gl_smul g (hv w₀ i), Units.smul_def, hgT, Matrix.smul_eq_mulVec, hai,
      ofHomogeneous_smul_of_ne_zero ha]
  simp only [hg, crossRatio_gl_smul, Function.Embedding.coeFn_mk]

end Range

end Family

/-! ### Continuity of the numerator and the denominator -/

section Continuity

variable {R : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] {P : Type*}
  [TopologicalSpace P] {M : P → (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) R}
  {m : P → L → Fin 2 → R}

/-- The numerator of the cross ratio of four marks depends continuously on continuous branch
matrices and homogeneous coordinates of the marks. -/
theorem continuous_crossRatioNum (hM : Continuous M) (hm : Continuous m) (w : C.V)
    (q : Fin 4 ↪ L) : Continuous fun p ↦ C.crossRatioNum (M p) (m p) w q := by
  simp only [crossRatioNum_def]
  exact (C.continuous_det_markVector hM hm w _ _).mul (C.continuous_det_markVector hM hm w _ _)

/-- The denominator of the cross ratio of four marks depends continuously on continuous branch
matrices and homogeneous coordinates of the marks. -/
theorem continuous_crossRatioDen (hM : Continuous M) (hm : Continuous m) (w : C.V)
    (q : Fin 4 ↪ L) : Continuous fun p ↦ C.crossRatioDen (M p) (m p) w q := by
  simp only [crossRatioDen_def]
  exact (C.continuous_det_markVector hM hm w _ _).mul (C.continuous_det_markVector hM hm w _ _)

end Continuity

/-! ### Smoothness of the numerator and the denominator in the coordinates of the marks -/

section ContDiff

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ] {E : Type*}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] {n : WithTop ℕ∞}
  (M : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ) {m : E → L → Fin 2 → ℂ}

/-- For fixed branch matrices `M`, the numerator of the cross ratio of four marks on a component
is `C^n` in a family `m` of homogeneous coordinates of the marks that is `C^n` at every mark. -/
theorem contDiff_crossRatioNum (hm : ∀ i, ContDiff 𝕜 n fun x ↦ m x i) (w : C.V)
    (q : Fin 4 ↪ L) : ContDiff 𝕜 n fun x ↦ C.crossRatioNum M (m x) w q := by
  simp only [crossRatioNum_def]
  exact (C.contDiff_det_markVector M hm w _ _).mul (C.contDiff_det_markVector M hm w _ _)

/-- For fixed branch matrices `M`, the denominator of the cross ratio of four marks on a component
is `C^n` in a family `m` of homogeneous coordinates of the marks that is `C^n` at every mark. -/
theorem contDiff_crossRatioDen (hm : ∀ i, ContDiff 𝕜 n fun x ↦ m x i) (w : C.V)
    (q : Fin 4 ↪ L) : ContDiff 𝕜 n fun x ↦ C.crossRatioDen M (m x) w q := by
  simp only [crossRatioDen_def]
  exact (C.contDiff_det_markVector M hm w _ _).mul (C.contDiff_det_markVector M hm w _ _)

end ContDiff

/-! ### Continuity and moduli-set membership of the cross ratios for continuous families -/

section ContinuousFamily

open Matrix

variable {P : Type*} [TopologicalSpace P]
  {M : P → (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ} {m : P → L → Fin 2 → ℂ}

/-- **The cross ratio of four marks is continuous where the numerator and the denominator do not
both vanish.** For branch matrices `M p` and homogeneous coordinates `m p` of the marks that
depend continuously on `p`, if at `p₀` the numerator or the denominator of the cross ratio of `q`
on `w` is nonzero, then their quotient `projDiv` is continuous at `p₀`. Two of the vectors of the
marks of `q` may be dependent at `p₀`. -/
theorem continuousAt_projDiv_crossRatioNum_of_ne_zero (hM : Continuous M) (hm : Continuous m)
    {w : C.V} {q : Fin 4 ↪ L} {p₀ : P}
    (h : C.crossRatioNum (M p₀) (m p₀) w q ≠ 0 ∨ C.crossRatioDen (M p₀) (m p₀) w q ≠ 0) :
    ContinuousAt (fun p ↦ (projDiv ↑(C.crossRatioNum (M p) (m p) w q)
      ↑(C.crossRatioDen (M p) (m p) w q) : OnePoint ℂ)) p₀ := by
  have hu : Continuous fun p ↦
      ![C.crossRatioNum (M p) (m p) w q, C.crossRatioDen (M p) (m p) w q] :=
    continuous_pi fun k ↦ by
      fin_cases k
      exacts [C.continuous_crossRatioNum hM hm w q, C.continuous_crossRatioDen hM hm w q]
  have h0 : ![C.crossRatioNum (M p₀) (m p₀) w q, C.crossRatioDen (M p₀) (m p₀) w q] ≠ 0 := by
    rcases h with h | h <;> intro h0
    exacts [h (congrFun h0 0), h (congrFun h0 1)]
  simpa [Function.comp_def, ofHomogeneous_def] using
    (continuousAt_ofHomogeneous h0).comp (f := fun p ↦
      ![C.crossRatioNum (M p) (m p) w q, C.crossRatioDen (M p) (m p) w q]) hu.continuousAt

/-- **The cross ratios of the marks are continuous near `p₀` where the numerators and the
denominators do not both vanish.** For a component `w q` for each quadruple `q`, if at `p₀` the
numerator or the denominator of the cross ratio of `q` on `w q` is nonzero, for every `q`, then
at every parameter near `p₀` the cross ratios are continuous. -/
theorem eventually_continuousAt_projDiv_crossRatioNum_of_ne_zero [Finite L] (hM : Continuous M)
    (hm : Continuous m) (w : (Fin 4 ↪ L) → C.V) {p₀ : P}
    (h : ∀ q : Fin 4 ↪ L, C.crossRatioNum (M p₀) (m p₀) (w q) q ≠ 0 ∨
      C.crossRatioDen (M p₀) (m p₀) (w q) q ≠ 0) :
    ∀ᶠ p in 𝓝 p₀, ContinuousAt (fun p' q ↦ (projDiv ↑(C.crossRatioNum (M p') (m p') (w q) q)
      ↑(C.crossRatioDen (M p') (m p') (w q) q) : OnePoint ℂ)) p := by
  have : Finite (Fin 4 ↪ L) := .of_injective _ DFunLike.coe_injective
  have hev (q : Fin 4 ↪ L) : ∀ᶠ p in 𝓝 p₀, C.crossRatioNum (M p) (m p) (w q) q ≠ 0 ∨
      C.crossRatioDen (M p) (m p) (w q) q ≠ 0 :=
    (h q).elim
      (fun h ↦ ((C.continuous_crossRatioNum hM hm _ q).continuousAt.eventually_ne h).mono
        fun _ ↦ Or.inl)
      (fun h ↦ ((C.continuous_crossRatioDen hM hm _ q).continuousAt.eventually_ne h).mono
        fun _ ↦ Or.inr)
  filter_upwards [eventually_all.2 hev] with p hp
  exact continuousAt_pi.2 fun q ↦ C.continuousAt_projDiv_crossRatioNum_of_ne_zero hM hm (hp q)

/-- **The cross ratio of four marks is continuous for continuous families.** For branch matrices
`M p` and homogeneous coordinates `m p` of the marks that depend continuously on `p`, if at `p₀`
the vectors of the marks of `q 0`, `q 1`, `q 2` on `w` are pairwise independent and that of `q 3`
is nonzero, then the quotient `projDiv` of the numerator by the denominator of the cross ratio of
`q` on `w` is continuous at `p₀`, and near `p₀` it is the cross ratio of the points
`ofHomogeneous` of the four vectors. -/
theorem continuousAt_projDiv_crossRatioNum (hM : Continuous M) (hm : Continuous m) {w : C.V}
    {q : Fin 4 ↪ L} {p₀ : P} (h3 : C.markVector (M p₀) (m p₀) w (q 3) ≠ 0)
    (h01 : (of ![C.markVector (M p₀) (m p₀) w (q 0), C.markVector (M p₀) (m p₀) w (q 1)]).det ≠ 0)
    (h02 : (of ![C.markVector (M p₀) (m p₀) w (q 0), C.markVector (M p₀) (m p₀) w (q 2)]).det ≠ 0)
    (h12 : (of ![C.markVector (M p₀) (m p₀) w (q 1), C.markVector (M p₀) (m p₀) w (q 2)]).det ≠ 0) :
    ContinuousAt (fun p ↦ (projDiv ↑(C.crossRatioNum (M p) (m p) w q)
        ↑(C.crossRatioDen (M p) (m p) w q) : OnePoint ℂ)) p₀ ∧
      ∀ᶠ p in 𝓝 p₀, projDiv ↑(C.crossRatioNum (M p) (m p) w q) ↑(C.crossRatioDen (M p) (m p) w q) =
        crossRatio (ofHomogeneous (C.markVector (M p) (m p) w (q 0)))
          (ofHomogeneous (C.markVector (M p) (m p) w (q 1)))
          (ofHomogeneous (C.markVector (M p) (m p) w (q 2)))
          (ofHomogeneous (C.markVector (M p) (m p) w (q 3))) := by
  have heq : ∀ᶠ p in 𝓝 p₀, projDiv ↑(C.crossRatioNum (M p) (m p) w q)
      ↑(C.crossRatioDen (M p) (m p) w q) =
        crossRatio (ofHomogeneous (C.markVector (M p) (m p) w (q 0)))
          (ofHomogeneous (C.markVector (M p) (m p) w (q 1)))
          (ofHomogeneous (C.markVector (M p) (m p) w (q 2)))
          (ofHomogeneous (C.markVector (M p) (m p) w (q 3))) := by
    filter_upwards [C.eventually_markVector_ne_zero hM hm h3,
      C.eventually_det_markVector_ne_zero hM hm h01, C.eventually_det_markVector_ne_zero hM hm h02,
      C.eventually_det_markVector_ne_zero hM hm h12] with p h3' h01' h02' h12'
    exact C.projDiv_crossRatioNum_crossRatioDen h3' h01' h02' h12'
  exact ⟨C.continuousAt_projDiv_crossRatioNum_of_ne_zero hM hm
    (C.crossRatioNum_ne_zero_or_crossRatioDen_ne_zero h3 h01 h02 h12), heq⟩

/-- **The cross ratios of the marks are continuous near `p₀` for continuous families.** For a
component `w q` for each quadruple `q`, if at `p₀` the vectors of the marks of `q 0`, `q 1`,
`q 2` on `w q` are pairwise independent and that of `q 3` is nonzero, for every `q`, then at every
parameter near `p₀` the cross ratios are continuous. -/
theorem eventually_continuousAt_projDiv_crossRatioNum [Finite L] (hM : Continuous M)
    (hm : Continuous m) (w : (Fin 4 ↪ L) → C.V) {p₀ : P}
    (h3 : ∀ q : Fin 4 ↪ L, C.markVector (M p₀) (m p₀) (w q) (q 3) ≠ 0)
    (hq : ∀ q : Fin 4 ↪ L,
      (of ![C.markVector (M p₀) (m p₀) (w q) (q 0),
        C.markVector (M p₀) (m p₀) (w q) (q 1)]).det ≠ 0 ∧
      (of ![C.markVector (M p₀) (m p₀) (w q) (q 0),
        C.markVector (M p₀) (m p₀) (w q) (q 2)]).det ≠ 0 ∧
      (of ![C.markVector (M p₀) (m p₀) (w q) (q 1),
        C.markVector (M p₀) (m p₀) (w q) (q 2)]).det ≠ 0) :
    ∀ᶠ p in 𝓝 p₀, ContinuousAt (fun p' q ↦ (projDiv ↑(C.crossRatioNum (M p') (m p') (w q) q)
      ↑(C.crossRatioDen (M p') (m p') (w q) q) : OnePoint ℂ)) p :=
  C.eventually_continuousAt_projDiv_crossRatioNum_of_ne_zero hM hm w fun q ↦
    C.crossRatioNum_ne_zero_or_crossRatioDen_ne_zero (h3 q) (hq q).1 (hq q).2.1 (hq q).2.2

/-- **The cross ratios of the marks lie in the space of stable curves near `p₀`, where at `p₀`
two marks of a quadruple may have dependent vectors.** For branch matrices `M p` and homogeneous
coordinates `m p` of the marks that depend continuously on `p`, and a component `w q` for each
quadruple `q`, suppose that at `p₀` the numerator or the denominator of the cross ratio of `q` on
`w q` is nonzero, for every `q`; and that near `p₀` every parameter is a limit of parameters `p'`
at which the matrices of a branch and of its reverse multiply to a nonzero scalar at their node,
the vectors of the marks are nonzero, those of `q 0`, `q 1`, `q 2` on `w q` are pairwise
independent for every `q`, and the vectors of two distinct marks on the component of the first
are independent. Then, for at least three labels, near `p₀` the cross ratios lie in
`moduliSet L`: they are limits of the cross ratios of configurations. -/
theorem eventually_projDiv_crossRatioNum_mem_moduliSet_of_ne_zero [Fintype L]
    (hL : 3 ≤ Fintype.card L) (hM : Continuous M) (hm : Continuous m) (w : (Fin 4 ↪ L) → C.V)
    {p₀ : P} (h : ∀ q : Fin 4 ↪ L, C.crossRatioNum (M p₀) (m p₀) (w q) q ≠ 0 ∨
      C.crossRatioDen (M p₀) (m p₀) (w q) q ≠ 0)
    (hD : ∀ᶠ p in 𝓝 p₀, p ∈ closure {p' | (∃ c : C.Flag → ℂ, (∀ f, c f ≠ 0) ∧
      ∀ e, M p' e * M p' ((serreGraph C.data).rev e) = c e.1 • 1) ∧
      (∀ v i, C.markVector (M p') (m p') v i ≠ 0) ∧
      (∀ q : Fin 4 ↪ L,
        (of ![C.markVector (M p') (m p') (w q) (q 0),
          C.markVector (M p') (m p') (w q) (q 1)]).det ≠ 0 ∧
        (of ![C.markVector (M p') (m p') (w q) (q 0),
          C.markVector (M p') (m p') (w q) (q 2)]).det ≠ 0 ∧
        (of ![C.markVector (M p') (m p') (w q) (q 1),
          C.markVector (M p') (m p') (w q) (q 2)]).det ≠ 0) ∧
      ∀ i j, i ≠ j → (of ![C.markVector (M p') (m p') (C.marking.point i).1 i,
        C.markVector (M p') (m p') (C.marking.point i).1 j]).det ≠ 0}) :
    ∀ᶠ p in 𝓝 p₀, (fun q ↦ projDiv ↑(C.crossRatioNum (M p) (m p) (w q) q)
      ↑(C.crossRatioDen (M p) (m p) (w q) q)) ∈ moduliSet L := by
  filter_upwards [C.eventually_continuousAt_projDiv_crossRatioNum_of_ne_zero hM hm w h, hD]
    with p hp hpD
  rw [moduliSet_def, mem_ofPred_eq]
  refine ⟨hL, ?_⟩
  -- Approximate by parameters at which the cross ratios are those of configurations.
  exact hp.continuousWithinAt.mem_closure hpD fun p' ⟨⟨c, hc, hMc⟩, hv, hq, hij⟩ ↦
    C.projDiv_crossRatioNum_mem_range hc hMc w hv hq hij

/-- **The cross ratios of the marks lie in the space of stable curves near `p₀` for continuous
families.** For branch matrices `M p` and homogeneous coordinates `m p` of the marks that depend
continuously on `p`, and a component `w q` for each quadruple `q`, suppose that at `p₀` the
vectors of the marks are nonzero, those of `q 0`, `q 1`, `q 2` on `w q` are pairwise independent,
and the vectors of two distinct marks on the component of the first are independent; and that
near `p₀` every parameter is a limit of parameters at which the matrices of a branch and of its
reverse multiply to a nonzero scalar at their node. Then, for at least three labels, near `p₀`
the cross ratios lie in `moduliSet L`: they are limits of the cross ratios of configurations. -/
theorem eventually_projDiv_crossRatioNum_mem_moduliSet [Fintype L] (hL : 3 ≤ Fintype.card L)
    (hM : Continuous M) (hm : Continuous m) (w : (Fin 4 ↪ L) → C.V) {p₀ : P}
    (hv : ∀ v i, C.markVector (M p₀) (m p₀) v i ≠ 0)
    (hq : ∀ q : Fin 4 ↪ L,
      (of ![C.markVector (M p₀) (m p₀) (w q) (q 0),
        C.markVector (M p₀) (m p₀) (w q) (q 1)]).det ≠ 0 ∧
      (of ![C.markVector (M p₀) (m p₀) (w q) (q 0),
        C.markVector (M p₀) (m p₀) (w q) (q 2)]).det ≠ 0 ∧
      (of ![C.markVector (M p₀) (m p₀) (w q) (q 1),
        C.markVector (M p₀) (m p₀) (w q) (q 2)]).det ≠ 0)
    (hij : ∀ i j, i ≠ j →
      (of ![C.markVector (M p₀) (m p₀) (C.marking.point i).1 i,
        C.markVector (M p₀) (m p₀) (C.marking.point i).1 j]).det ≠ 0)
    (hD : ∀ᶠ p in 𝓝 p₀, p ∈ closure {p' | ∃ c : C.Flag → ℂ, (∀ f, c f ≠ 0) ∧
      ∀ e, M p' e * M p' ((serreGraph C.data).rev e) = c e.1 • 1}) :
    ∀ᶠ p in 𝓝 p₀, (fun q ↦ projDiv ↑(C.crossRatioNum (M p) (m p) (w q) q)
      ↑(C.crossRatioDen (M p) (m p) (w q) q)) ∈ moduliSet L := by
  -- The conditions at `p₀` hold near `p₀`.
  have hgood : ∀ᶠ p in 𝓝 p₀, (∀ v i, C.markVector (M p) (m p) v i ≠ 0) ∧
      (∀ q : Fin 4 ↪ L,
        (of ![C.markVector (M p) (m p) (w q) (q 0), C.markVector (M p) (m p) (w q) (q 1)]).det ≠ 0 ∧
        (of ![C.markVector (M p) (m p) (w q) (q 0), C.markVector (M p) (m p) (w q) (q 2)]).det ≠ 0 ∧
        (of ![C.markVector (M p) (m p) (w q) (q 1),
          C.markVector (M p) (m p) (w q) (q 2)]).det ≠ 0) ∧
      ∀ i j, i ≠ j → (of ![C.markVector (M p) (m p) (C.marking.point i).1 i,
        C.markVector (M p) (m p) (C.marking.point i).1 j]).det ≠ 0 := by
    refine (eventually_all.2 fun v ↦ eventually_all.2 fun i ↦
      C.eventually_markVector_ne_zero hM hm (hv v i)).and
      ((eventually_all.2 fun q ↦ ?_).and
        (eventually_all.2 fun i ↦ eventually_all.2 fun j ↦ ?_))
    · exact (C.eventually_det_markVector_ne_zero hM hm (hq q).1).and
        ((C.eventually_det_markVector_ne_zero hM hm (hq q).2.1).and
          (C.eventually_det_markVector_ne_zero hM hm (hq q).2.2))
    · by_cases hij' : i = j
      · exact Eventually.of_forall fun _ h ↦ absurd hij' h
      exact (C.eventually_det_markVector_ne_zero hM hm (hij i j hij')).mono fun _ h _ ↦ h
  refine C.eventually_projDiv_crossRatioNum_mem_moduliSet_of_ne_zero hL hM hm w (fun q ↦
    C.crossRatioNum_ne_zero_or_crossRatioDen_ne_zero (hv _ _) (hq q).1 (hq q).2.1 (hq q).2.2) ?_
  -- Near `p₀` the conditions hold near every parameter, so they cut no parameter off the
  -- closure.
  filter_upwards [hgood.eventually_nhds, hD] with p hp hpD
  refine mem_closure_iff_nhds.2 fun t ht ↦ ?_
  obtain ⟨x, ⟨hxt, hxg⟩, hxD⟩ := mem_closure_iff_nhds.1 hpD _ (inter_mem ht hp)
  exact ⟨x, hxt, hxD, hxg⟩

end ContinuousFamily

/-! ### The plumbing -/

section Plumb

variable [Fintype L]

open MvPolynomial Matrix

/-- **The component on which the cross ratio of a quadruple is computed**: the component
`C.median` seen by the first three labels `q 0`, `q 1`, `q 2`, onto which the projections of
their marks are pairwise distinct. -/
def plumbComponent (q : Fin 4 ↪ L) : C.V :=
  C.median (Fin.Embedding.init q)

omit [Fintype L] in
/-- The component on which the cross ratio of a quadruple is computed is the median of its first
three labels. -/
theorem plumbComponent_def (q : Fin 4 ↪ L) :
    C.plumbComponent q = C.median (Fin.Embedding.init q) :=
  (rfl)

omit [Fintype L] in
/-- **`plumbComponent C q` is the only component seen by `q 0`, `q 1`, `q 2`.** A component is
`plumbComponent C q` exactly when the projections of the marks of `q 0`, `q 1`, `q 2` onto it
are pairwise distinct. -/
theorem eq_plumbComponent_iff {q : Fin 4 ↪ L} {v : C.V} :
    v = C.plumbComponent q ↔ C.pointToward v (q 0) ≠ C.pointToward v (q 1) ∧
      C.pointToward v (q 0) ≠ C.pointToward v (q 2) ∧
      C.pointToward v (q 1) ≠ C.pointToward v (q 2) := by
  rw [plumbComponent_def, eq_median_iff, Fin.injective_three_iff]
  simp only [Fin.Embedding.init_apply, Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceCastSucc]

omit [Fintype L] in
/-- The projections of the marks of `q 0`, `q 1`, `q 2` onto `plumbComponent C q` are pairwise
distinct. -/
theorem pairwise_ne_pointToward_plumbComponent (q : Fin 4 ↪ L) :
    C.pointToward (C.plumbComponent q) (q 0) ≠ C.pointToward (C.plumbComponent q) (q 1) ∧
      C.pointToward (C.plumbComponent q) (q 0) ≠ C.pointToward (C.plumbComponent q) (q 2) ∧
      C.pointToward (C.plumbComponent q) (q 1) ≠ C.pointToward (C.plumbComponent q) (q 2) :=
  C.eq_plumbComponent_iff.1 rfl

omit [Fintype L] in
/-- Where the cross ratio of the tree at a quadruple `q` is finite, the projections of the marks
of `q 0` and `q 1`, and those of `q 2` and `q 3`, onto `plumbComponent C q` are distinct. -/
theorem pointToward_plumbComponent_ne_of_crossRatios_ne {q : Fin 4 ↪ L}
    (hq : C.crossRatios q ≠ ∞) :
    C.pointToward (C.plumbComponent q) (q 0) ≠ C.pointToward (C.plumbComponent q) (q 1) ∧
      C.pointToward (C.plumbComponent q) (q 2) ≠ C.pointToward (C.plumbComponent q) (q 3) := by
  obtain ⟨h01, h02, h12⟩ := C.pairwise_ne_pointToward_plumbComponent q
  refine ⟨h01, fun h ↦ hq ?_⟩
  rw [crossRatios_eq_crossRatio h01 h02 h12, OnePoint.crossRatio_eq_infty_iff, h]
  exact Or.inr rfl

/-- The vector of the mark of `q k` on `plumbComponent C q`, over the polynomial ring whose
variables are the parameters `(s, t)`. -/
def plumbVector (q : Fin 4 ↪ L) (k : Fin 4) :
    Fin 2 → MvPolynomial ((C.Flag × Bool ⊕ L) ⊕ C.Flag) ℂ :=
  C.markVector (C.plumbingMatrix C.stratumCoordPoly (fun f ↦ X (.inr f)))
    (fun j ↦ ![C.stratumCoordPoly (.inr j), 1]) (C.plumbComponent q) (q k)

/-- The definition of the polynomial vectors of a quadruple. -/
theorem plumbVector_def (q : Fin 4 ↪ L) (k : Fin 4) :
    C.plumbVector q k =
      C.markVector (C.plumbingMatrix C.stratumCoordPoly (fun f ↦ X (.inr f)))
        (fun j ↦ ![C.stratumCoordPoly (.inr j), 1]) (C.plumbComponent q) (q k) :=
  (rfl)

/-- The numerator `[v₂, v₁] [v₀, v₃]` of the cross ratio of the quadruple `q` in the plumbing,
for the polynomial vectors `v k` of its marks, writing `[u, w]` for the determinant of the matrix
with rows `u` and `w`: the numerator `TreeCurve.crossRatioNum` for the plumbing matrices over
the polynomial ring of the parameters, on `plumbComponent C q`. -/
def plumbNum (q : Fin 4 ↪ L) : MvPolynomial ((C.Flag × Bool ⊕ L) ⊕ C.Flag) ℂ :=
  C.crossRatioNum (C.plumbingMatrix C.stratumCoordPoly (fun f ↦ X (.inr f)))
    (fun j ↦ ![C.stratumCoordPoly (.inr j), 1]) (C.plumbComponent q) q

/-- The definition of the numerator. -/
theorem plumbNum_def (q : Fin 4 ↪ L) :
    C.plumbNum q = (of ![C.plumbVector q 2, C.plumbVector q 1]).det *
      (of ![C.plumbVector q 0, C.plumbVector q 3]).det :=
  C.crossRatioNum_def _ _ _ q

/-- The denominator `[v₀, v₁] [v₂, v₃]` of the cross ratio of the quadruple `q` in the plumbing,
for the polynomial vectors `v k` of its marks: the denominator `TreeCurve.crossRatioDen` for the
plumbing matrices over the polynomial ring of the parameters, on `plumbComponent C q`. -/
def plumbDen (q : Fin 4 ↪ L) : MvPolynomial ((C.Flag × Bool ⊕ L) ⊕ C.Flag) ℂ :=
  C.crossRatioDen (C.plumbingMatrix C.stratumCoordPoly (fun f ↦ X (.inr f)))
    (fun j ↦ ![C.stratumCoordPoly (.inr j), 1]) (C.plumbComponent q) q

/-- The definition of the denominator. -/
theorem plumbDen_def (q : Fin 4 ↪ L) :
    C.plumbDen q = (of ![C.plumbVector q 0, C.plumbVector q 1]).det *
      (of ![C.plumbVector q 2, C.plumbVector q 3]).det :=
  C.crossRatioDen_def _ _ _ q

/-- Evaluated at `(s, t)`, a determinant of two polynomial vectors of a quadruple is the
determinant of the vectors of the marks for the positions `stratumCoord C p + s p`. -/
theorem eval_det_plumbVector (s : C.Flag × Bool ⊕ L → ℂ) (t : C.Flag → ℂ) (q : Fin 4 ↪ L)
    (k l : Fin 4) :
    eval (Sum.elim s t) (of ![C.plumbVector q k, C.plumbVector q l]).det =
      (of ![C.markVector (C.plumbingMatrix (fun p ↦ C.stratumCoord p + s p) t)
          (fun j ↦ ![C.stratumCoord (.inr j) + s (.inr j), 1]) (C.plumbComponent q) (q k),
        C.markVector (C.plumbingMatrix (fun p ↦ C.stratumCoord p + s p) t)
          (fun j ↦ ![C.stratumCoord (.inr j) + s (.inr j), 1]) (C.plumbComponent q)
          (q l)]).det := by
  simp [det_fin_two, plumbVector_def, markVector_eq_eval_comp]

/-- **The cross ratios of the plumbing.** At the parameters `(s, t)`, the value at the quadruple
`q` is the quotient `projDiv` in `OnePoint ℂ` of the numerator `TreeCurve.plumbNum C q` by the
denominator `TreeCurve.plumbDen C q`, evaluated at `(s, t)`: `∞` where the denominator
vanishes. -/
def plumbCrossRatios (s : C.Flag × Bool ⊕ L → ℂ) (t : C.Flag → ℂ) (q : Fin 4 ↪ L) :
    OnePoint ℂ :=
  projDiv ↑(eval (Sum.elim s t) (C.plumbNum q)) ↑(eval (Sum.elim s t) (C.plumbDen q))

/-- The definition of the cross ratios of the plumbing. -/
theorem plumbCrossRatios_def (s : C.Flag × Bool ⊕ L → ℂ) (t : C.Flag → ℂ) (q : Fin 4 ↪ L) :
    C.plumbCrossRatios s t q =
      projDiv ↑(eval (Sum.elim s t) (C.plumbNum q)) ↑(eval (Sum.elim s t) (C.plumbDen q)) :=
  (rfl)

/-- **At gluing parameters `0` the cross ratios of the plumbing are those of the deformation
along the stratum**: for a parameter `s` along the stratum, the vectors of the marks on a
component span their projections onto it in the deformation, in the coordinate of the
component. -/
theorem plumbCrossRatios_eq_crossRatios_stratumDeform (s : C.Flag × Bool ⊕ L → ℂ)
    (hs : s ∈ C.stratumParams) : C.plumbCrossRatios s 0 = (C.stratumDeform s hs).crossRatios := by
  ext q
  obtain ⟨h01, h02, h12⟩ := C.pairwise_ne_pointToward_plumbComponent q
  set w := C.plumbComponent q
  have hs' := C.mem_stratumParams_iff.1 hs
  set x : C.Flag × Bool ⊕ L → ℂ := fun p ↦ C.stratumCoord p + s p
  choose r hr c _ hm using fun k ↦ C.exists_markVector_zero_eq_smul x hs' w (q k)
  have hfst (k : Fin 4) : (C.marking.specialPoint (r k)).1 = w := congrArg Sigma.fst (hr k)
  -- In the coordinate of `w`, the projection of the mark of `q k` in the deformation is at
  -- `x (r k)`.
  have hpt (k : Fin 4) :
      C.stratumChart w • (C.stratumDeform s hs).pointToward w (q k) = (x (r k) : OnePoint ℂ) := by
    rw [pointToward_stratumDeform s hs (hr k), ← hfst k, stratumChart_smul_stratumPoint]
  have hv (k : Fin 4) :
      C.markVector (C.plumbingMatrix x 0) (fun j ↦ ![x (.inr j), 1]) w (q k) ≠ 0 :=
    C.markVector_zero_ne_zero x hs' w (q k)
  have hmk (k : Fin 4) : equivProjectivization ℂ (x (r k) : OnePoint ℂ) =
      Projectivization.mk ℂ
        (C.markVector (C.plumbingMatrix x 0) (fun j ↦ ![x (.inr j), 1]) w (q k)) (hv k) := by
    rw [equivProjectivization_apply_coe, eq_comm, Projectivization.mk_eq_mk_iff']
    exact ⟨c k, (hm k).symm⟩
  have hne {k l : Fin 4} (h : C.pointToward w (q k) ≠ C.pointToward w (q l)) :
      (x (r k) : OnePoint ℂ) ≠ x (r l) := fun he ↦ h <| by
    have hrl := hs' _ _ ((hfst k).trans (hfst l).symm) (OnePoint.coe_injective he)
    exact (congrArg Sigma.snd (hr k)).symm.trans
      (congrArg Sigma.snd ((congrArg _ hrl).trans (hr l)))
  have hA := crossRatio_eq_det (p := fun k ↦ (x (r k) : OnePoint ℂ)) hv hmk (hne h01) (hne h02)
    (hne h12)
  have hD (k l : Fin 4) (h : C.pointToward w (q k) ≠ C.pointToward w (q l)) :
      (C.stratumDeform s hs).pointToward w (q k) ≠ (C.stratumDeform s hs).pointToward w (q l) :=
    fun he ↦ hne h (by rw [← hpt, ← hpt, he])
  rw [crossRatios_eq_crossRatio (hD 0 1 h01) (hD 0 2 h02) (hD 1 2 h12),
    ← crossRatio_psl_smul (C.stratumChart w), hpt, hpt, hpt, hpt, hA, plumbCrossRatios_def,
    plumbNum_def, plumbDen_def, map_mul, map_mul]
  simp only [eval_det_plumbVector]
  -- The two sides differ only by the local abbreviations `w` and `x`.
  rfl

/-- **At `(0, 0)` the cross ratios of the plumbing are those of the tree**: there the vectors of
the marks on a component span their projections onto it, in the coordinate of the component. -/
theorem plumbCrossRatios_zero : C.plumbCrossRatios 0 0 = C.crossRatios := by
  simpa only [stratumDeform_zero] using
    C.plumbCrossRatios_eq_crossRatios_stratumDeform 0 C.zero_mem_stratumParams

/-- **The denominator of a finite cross ratio does not vanish near `(0, 0)`.** If the cross ratio
of the tree at the quadruple `q` is finite, the denominator `TreeCurve.plumbDen C q` of the
plumbing cross ratio does not vanish at `(0, 0)`, where the plumbing cross ratio is that of the
tree, so it does not vanish near `(0, 0)`. -/
theorem eventually_eval_plumbDen_ne_zero {q : Fin 4 ↪ L} (hq : C.crossRatios q ≠ ∞) :
    ∀ᶠ st : (C.Flag × Bool ⊕ L → ℂ) × (C.Flag → ℂ) in 𝓝 0,
      eval (Sum.elim st.1 st.2) (C.plumbDen q) ≠ 0 := by
  have hc : Continuous fun st : (C.Flag × Bool ⊕ L → ℂ) × (C.Flag → ℂ) ↦
      eval (Sum.elim st.1 st.2) (C.plumbDen q) :=
    (MvPolynomial.continuous_eval _).comp Homeomorph.sumArrowHomeomorphProdArrow.symm.continuous
  refine hc.continuousAt.eventually_ne ?_
  rw [Prod.fst_zero, Prod.snd_zero]
  rw [← congrFun C.plumbCrossRatios_zero q, plumbCrossRatios_def] at hq
  exact ne_zero_of_coe_projDiv_coe_ne_infty hq

/-- Evaluated at `(s, t)`, the numerator of the plumbing cross ratio is the numerator
`TreeCurve.crossRatioNum` for the plumbing matrices at the positions `stratumCoord C p + s p`. -/
theorem eval_plumbNum (s : C.Flag × Bool ⊕ L → ℂ) (t : C.Flag → ℂ) (q : Fin 4 ↪ L) :
    eval (Sum.elim s t) (C.plumbNum q) =
      C.crossRatioNum (C.plumbingMatrix (fun p ↦ C.stratumCoord p + s p) t)
        (fun j ↦ ![C.stratumCoord (.inr j) + s (.inr j), 1]) (C.plumbComponent q) q := by
  rw [plumbNum_def, map_mul, eval_det_plumbVector, eval_det_plumbVector, crossRatioNum_def]

/-- Evaluated at `(s, t)`, the denominator of the plumbing cross ratio is the denominator
`TreeCurve.crossRatioDen` for the plumbing matrices at the positions `stratumCoord C p + s p`. -/
theorem eval_plumbDen (s : C.Flag × Bool ⊕ L → ℂ) (t : C.Flag → ℂ) (q : Fin 4 ↪ L) :
    eval (Sum.elim s t) (C.plumbDen q) =
      C.crossRatioDen (C.plumbingMatrix (fun p ↦ C.stratumCoord p + s p) t)
        (fun j ↦ ![C.stratumCoord (.inr j) + s (.inr j), 1]) (C.plumbComponent q) q := by
  rw [plumbDen_def, map_mul, eval_det_plumbVector, eval_det_plumbVector, crossRatioDen_def]

/-- The cross ratios of the plumbing are the quotients `projDiv` of `TreeCurve.crossRatioNum` by
`TreeCurve.crossRatioDen` for the plumbing matrices at the positions `stratumCoord C p + s p`, on
`plumbComponent C q`. -/
theorem plumbCrossRatios_eq_projDiv (s : C.Flag × Bool ⊕ L → ℂ) (t : C.Flag → ℂ)
    (q : Fin 4 ↪ L) :
    C.plumbCrossRatios s t q =
      projDiv ↑(C.crossRatioNum (C.plumbingMatrix (fun p ↦ C.stratumCoord p + s p) t)
          (fun j ↦ ![C.stratumCoord (.inr j) + s (.inr j), 1]) (C.plumbComponent q) q)
        ↑(C.crossRatioDen (C.plumbingMatrix (fun p ↦ C.stratumCoord p + s p) t)
          (fun j ↦ ![C.stratumCoord (.inr j) + s (.inr j), 1]) (C.plumbComponent q) q) := by
  rw [plumbCrossRatios_def, eval_plumbNum, eval_plumbDen]

omit [Fintype L] in
/-- Near `(0, 0)`, the vectors of the marks of `q 0`, `q 1`, `q 2` on `plumbComponent C q` are
pairwise independent, as their projections onto it are distinct. -/
theorem eventually_det_markVector_plumbComponent_ne_zero [Finite L] (q : Fin 4 ↪ L) :
    ∀ᶠ st : (C.Flag × Bool ⊕ L → ℂ) × (C.Flag → ℂ) in 𝓝 0,
      (of ![C.markVector (C.plumbingMatrix (fun p ↦ C.stratumCoord p + st.1 p) st.2)
          (fun j ↦ ![C.stratumCoord (.inr j) + st.1 (.inr j), 1]) (C.plumbComponent q) (q 0),
        C.markVector (C.plumbingMatrix (fun p ↦ C.stratumCoord p + st.1 p) st.2)
          (fun j ↦ ![C.stratumCoord (.inr j) + st.1 (.inr j), 1]) (C.plumbComponent q)
          (q 1)]).det ≠ 0 ∧
      (of ![C.markVector (C.plumbingMatrix (fun p ↦ C.stratumCoord p + st.1 p) st.2)
          (fun j ↦ ![C.stratumCoord (.inr j) + st.1 (.inr j), 1]) (C.plumbComponent q) (q 0),
        C.markVector (C.plumbingMatrix (fun p ↦ C.stratumCoord p + st.1 p) st.2)
          (fun j ↦ ![C.stratumCoord (.inr j) + st.1 (.inr j), 1]) (C.plumbComponent q)
          (q 2)]).det ≠ 0 ∧
      (of ![C.markVector (C.plumbingMatrix (fun p ↦ C.stratumCoord p + st.1 p) st.2)
          (fun j ↦ ![C.stratumCoord (.inr j) + st.1 (.inr j), 1]) (C.plumbComponent q) (q 1),
        C.markVector (C.plumbingMatrix (fun p ↦ C.stratumCoord p + st.1 p) st.2)
          (fun j ↦ ![C.stratumCoord (.inr j) + st.1 (.inr j), 1]) (C.plumbComponent q)
          (q 2)]).det ≠ 0 := by
  have hM := C.continuous_plumbingMatrix_stratumCoord_add
  have hm : Continuous fun st : (C.Flag × Bool ⊕ L → ℂ) × (C.Flag → ℂ) ↦
      fun j : L ↦ ![C.stratumCoord (.inr j) + st.1 (.inr j), 1] := by fun_prop
  obtain ⟨h01, h02, h12⟩ := C.pairwise_ne_pointToward_plumbComponent q
  have h0 {k l : Fin 4} (h : C.pointToward (C.plumbComponent q) (q k) ≠
      C.pointToward (C.plumbComponent q) (q l)) := C.eventually_det_markVector_ne_zero hM hm
    (p₀ := 0) (v := C.plumbComponent q) (i := q k) (j := q l)
    (by simpa using C.det_markVector_stratumCoord_zero_ne_zero h)
  exact (h0 h01).and ((h0 h02).and (h0 h12))

/-- **The plumbing cross ratios are continuous near `(0, 0)`**: they are the cross ratios of the
marks for the plumbing matrices, which depend continuously on the parameters
(`TreeCurve.eventually_continuousAt_projDiv_crossRatioNum`). -/
theorem eventually_continuousAt_plumbCrossRatios :
    ∀ᶠ st : (C.Flag × Bool ⊕ L → ℂ) × (C.Flag → ℂ) in 𝓝 0,
      ContinuousAt (fun st : (C.Flag × Bool ⊕ L → ℂ) × (C.Flag → ℂ) ↦
        C.plumbCrossRatios st.1 st.2) st := by
  have h := C.eventually_continuousAt_projDiv_crossRatioNum
    C.continuous_plumbingMatrix_stratumCoord_add
    (m := fun st j ↦ ![C.stratumCoord (.inr j) + st.1 (.inr j), 1]) (by fun_prop) C.plumbComponent
    (p₀ := 0)
    (fun q ↦ (C.eventually_markVector_plumbingMatrix_ne_zero _ (q 3)).self_of_nhds)
    (fun q ↦ (C.eventually_det_markVector_plumbComponent_ne_zero q).self_of_nhds)
  simpa only [← plumbCrossRatios_eq_projDiv] using h

/-- **The plumbing cross ratios lie in the space of stable curves** near `(0, 0)`, for a stable
tree: they are limits of the cross ratios of configurations, at parameters where no gluing
parameter vanishes (`TreeCurve.eventually_projDiv_crossRatioNum_mem_moduliSet`). -/
theorem eventually_plumbCrossRatios_mem_moduliSet (hC : C.IsStable) :
    ∀ᶠ st : (C.Flag × Bool ⊕ L → ℂ) × (C.Flag → ℂ) in 𝓝 0,
      C.plumbCrossRatios st.1 st.2 ∈ moduliSet L := by
  -- Parameters with no gluing parameter zero are dense.
  have hD : Dense {st' : (C.Flag × Bool ⊕ L → ℂ) × (C.Flag → ℂ) | ∀ f, st'.2 f ≠ 0} := by
    simpa using (dense_setOf_forall_ne (0 : C.Flag → ℂ)).preimage isOpenMap_snd
  -- There the plumbing matrices of a branch and of its reverse multiply to a nonzero scalar.
  have hM (st : (C.Flag × Bool ⊕ L → ℂ) × (C.Flag → ℂ)) : st ∈ closure {st' |
      ∃ c : C.Flag → ℂ, (∀ f, c f ≠ 0) ∧ ∀ e,
        C.plumbingMatrix (fun p ↦ C.stratumCoord p + st'.1 p) st'.2 e *
          C.plumbingMatrix (fun p ↦ C.stratumCoord p + st'.1 p) st'.2 ((serreGraph C.data).rev e) =
        c e.1 • 1} := by
    refine closure_mono (fun st' h ↦ ?_) (hD st)
    exact ⟨st'.2, h, C.plumbingMatrix_mul_plumbingMatrix_rev _ _⟩
  have h := C.eventually_projDiv_crossRatioNum_mem_moduliSet (C.three_le_card_of_isStable hC)
    C.continuous_plumbingMatrix_stratumCoord_add
    (m := fun st j ↦ ![C.stratumCoord (.inr j) + st.1 (.inr j), 1]) (by fun_prop) C.plumbComponent
    (p₀ := 0)
    (fun v i ↦ (C.eventually_markVector_plumbingMatrix_ne_zero v i).self_of_nhds)
    (fun q ↦ by exact (C.eventually_det_markVector_plumbComponent_ne_zero q).self_of_nhds)
    (fun i j hij ↦ by
      simpa only [Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, add_zero] using
        C.det_markVector_stratumCoord_zero_ne_zero (pointToward_fst_ne hij))
    (Eventually.of_forall hM)
  filter_upwards [h] with st hst
  convert hst using 1
  exact funext (C.plumbCrossRatios_eq_projDiv st.1 st.2)

/-- **The cross ratios of a stable tree of spheres lie in the space of stable curves**: they are
the plumbing cross ratios at `(0, 0)`. -/
theorem crossRatios_mem_moduliSet (hC : C.IsStable) : C.crossRatios ∈ moduliSet L := by
  have h := (C.eventually_plumbCrossRatios_mem_moduliSet hC).self_of_nhds
  rwa [Prod.fst_zero, Prod.snd_zero, plumbCrossRatios_zero] at h

/-- **The point of the space of stable curves of a stable tree of spheres**: its cross
ratios. -/
def toModuli (hC : C.IsStable) : Moduli L :=
  ⟨C.crossRatios, C.crossRatios_mem_moduliSet hC⟩

/-- The coordinates of the point of a stable tree of spheres are its cross ratios. -/
@[simp]
theorem coe_toModuli (hC : C.IsStable) :
    (C.toModuli hC : (Fin 4 ↪ L) → OnePoint ℂ) = C.crossRatios :=
  (rfl)

/-- Isomorphic stable trees of spheres give the same point of the space of stable curves. -/
theorem toModuli_eq_of_iso {C' : TreeCurve L} (e : C.Iso C') (hC : C.IsStable)
    (hC' : C'.IsStable) : C.toModuli hC = C'.toModuli hC' :=
  Subtype.ext (crossRatios_eq_of_iso e)

/-- The point of the space of stable curves of the curve of a configuration is the cross-ratio
vector of the configuration. -/
@[simp]
theorem toModuli_ofConfig (p : L ↪ OnePoint ℂ) (hC : (ofConfig p).IsStable) :
    (ofConfig p).toModuli hC =
      ⟨StableCurve.crossRatios p,
        StableCurve.crossRatios_mem_moduliSet ((isStable_ofConfig_iff p).1 hC) p⟩ :=
  Subtype.ext (crossRatios_ofConfig p)

/-- **The plumbing of a stable tree of spheres** with stratum parameters `s` and gluing
parameters `t`, one for each node: the point of the space of stable curves whose cross ratios
are `TreeCurve.plumbCrossRatios C s t`, for `(s, t)` near `0`
(`TreeCurve.eventually_coe_plumb`), and the point `C.toModuli hC` of the tree where
`TreeCurve.plumbCrossRatios C s t` is not in `moduliSet L`. -/
def plumb (hC : C.IsStable) (s : C.Flag × Bool ⊕ L → ℂ) (t : C.Flag → ℂ) : Moduli L :=
  Subtype.mkD (C.plumbCrossRatios s t) (C.toModuli hC)

/-- The definition of the plumbing of a stable tree of spheres. -/
theorem plumb_def (hC : C.IsStable) (s : C.Flag × Bool ⊕ L → ℂ) (t : C.Flag → ℂ) :
    C.plumb hC s t = Subtype.mkD (C.plumbCrossRatios s t) (C.toModuli hC) :=
  (rfl)

/-- Near `(0, 0)` the cross ratios of the plumbing are `TreeCurve.plumbCrossRatios`. -/
theorem eventually_coe_plumb (hC : C.IsStable) :
    ∀ᶠ st : (C.Flag × Bool ⊕ L → ℂ) × (C.Flag → ℂ) in 𝓝 0,
      (C.plumb hC st.1 st.2 : (Fin 4 ↪ L) → OnePoint ℂ) = C.plumbCrossRatios st.1 st.2 := by
  filter_upwards [C.eventually_plumbCrossRatios_mem_moduliSet hC] with st h
  rw [plumb_def, Subtype.coe_mkD_of_pos h]

/-- **At gluing parameters `0` the plumbing of a stable tree is the point of its deformation
along the stratum**, for every parameter `s` along the stratum. -/
theorem plumb_eq_toModuli_stratumDeform (hC : C.IsStable) (s : C.Flag × Bool ⊕ L → ℂ)
    (hs : s ∈ C.stratumParams) :
    C.plumb hC s 0 = (C.stratumDeform s hs).toModuli ((isStable_stratumDeform_iff s hs).2 hC) := by
  have h : C.plumbCrossRatios s 0 ∈ moduliSet L := by
    rw [C.plumbCrossRatios_eq_crossRatios_stratumDeform s hs]
    exact crossRatios_mem_moduliSet _ ((isStable_stratumDeform_iff s hs).2 hC)
  refine Subtype.ext ?_
  rw [plumb_def, Subtype.coe_mkD_of_pos h, coe_toModuli]
  exact C.plumbCrossRatios_eq_crossRatios_stratumDeform s hs
/-- **The plumbing is continuous near `(0, 0)`**: on a neighbourhood of `0`, its cross ratios
are the quotients `TreeCurve.plumbCrossRatios` of polynomials in the parameters, which are
continuous there. -/
theorem eventually_continuousAt_plumb (hC : C.IsStable) :
    ∀ᶠ st : (C.Flag × Bool ⊕ L → ℂ) × (C.Flag → ℂ) in 𝓝 0,
      ContinuousAt (fun st : (C.Flag × Bool ⊕ L → ℂ) × (C.Flag → ℂ) ↦ C.plumb hC st.1 st.2)
        st := by
  filter_upwards [C.eventually_continuousAt_plumbCrossRatios,
    (C.eventually_plumbCrossRatios_mem_moduliSet hC).eventually_nhds] with st hc hmem
  simp only [plumb_def]
  exact hc.subtype_mkD hmem _

/-- **At `(0, 0)` the plumbing of a stable tree is its point** of the space of stable curves. -/
theorem plumb_zero (hC : C.IsStable) : C.plumb hC 0 0 = C.toModuli hC := by
  rw [C.plumb_eq_toModuli_stratumDeform hC 0 C.zero_mem_stratumParams]
  congr 1
  simp [stratumDeform_zero]

/-- **The cross ratios of the plumbing are rational in the parameters.** For each quadruple `q`
of labels there are polynomials `P` and `Q` in the parameters `(s, t)` such that, on a
neighbourhood of `0`, they do not vanish together and the cross ratio of `plumb C hC s t` at `q`
is their quotient `projDiv` in `OnePoint ℂ`, which is `∞` where `Q` vanishes; at `(0, 0)` this
quotient is `C.crossRatios q`. -/
theorem crossRatios_plumb (hC : C.IsStable) (q : Fin 4 ↪ L) :
    ∃ P Q : MvPolynomial ((C.Flag × Bool ⊕ L) ⊕ C.Flag) ℂ,
      (∀ᶠ st : (C.Flag × Bool ⊕ L → ℂ) × (C.Flag → ℂ) in 𝓝 0,
        (eval (Sum.elim st.1 st.2) P ≠ 0 ∨ eval (Sum.elim st.1 st.2) Q ≠ 0) ∧
        (C.plumb hC st.1 st.2 : (Fin 4 ↪ L) → OnePoint ℂ) q =
          projDiv ↑(eval (Sum.elim st.1 st.2) P) ↑(eval (Sum.elim st.1 st.2) Q)) ∧
      projDiv ↑(eval (Sum.elim 0 0) P) ↑(eval (Sum.elim 0 0) Q) = C.crossRatios q := by
  refine ⟨C.plumbNum q, C.plumbDen q, ?_, by
    rw [← plumbCrossRatios_def, plumbCrossRatios_zero]⟩
  filter_upwards [C.eventually_coe_plumb hC, C.eventually_markVector_plumbingMatrix_ne_zero _ (q 3),
    C.eventually_det_markVector_plumbComponent_ne_zero q] with st hcoe h3 h
  refine ⟨?_, by rw [hcoe, plumbCrossRatios_def]⟩
  rw [eval_plumbNum, eval_plumbDen]
  exact C.crossRatioNum_ne_zero_or_crossRatioDen_ne_zero h3 h.1 h.2.1 h.2.2

end Plumb

/-! ### A new mark at a point that is not special -/

section MarkAt

open Matrix

variable {L' : Type*}

/-- **Trees with the same comparisons of projections have the same `plumbComponent`.** For two
markings of the gluing data of `C`, if two projections of marks onto a component agree for one
marking exactly when they agree for the other, the component on which the cross ratio of a
quadruple is computed is the same for both trees. -/
theorem plumbComponent_withMarking_congr {mk mk' : Marking C.data L'}
    (h : ∀ w a b, (C.withMarking mk).pointToward w a = (C.withMarking mk).pointToward w b ↔
      (C.withMarking mk').pointToward w a = (C.withMarking mk').pointToward w b)
    (q : Fin 4 ↪ L') :
    (C.withMarking mk).plumbComponent q = (C.withMarking mk').plumbComponent q := by
  rw [plumbComponent_def, plumbComponent_def]
  exact C.median_withMarking_congr h _

variable (v : C.V) {z z' : OnePoint ℂ} (hz : z ∉ C.marking.specialPoints v)
  (hz' : z' ∉ C.marking.specialPoints v) {R : Type*} [CommRing R]
  (M : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) R)

/-- The vector of an old mark `some l` of the tree with a new mark is that of the mark `l`
of `C`. -/
@[simp]
theorem markVector_markAt_some (m : Option L → Fin 2 → R) (u : C.V) (l : L) :
    (C.markAt v z hz).markVector M m u (.some l) = C.markVector M (fun l ↦ m (.some l)) u l := by
  rw [markVector_withMarking, Marking.point_optionElim_some, markVector_def]

/-- The vector of the new mark `none` on a component `u` is its coordinates carried from the
component `v` that carries it by the transition matrix. -/
@[simp]
theorem markVector_markAt_none (m : Option L → Fin 2 → R) (u : C.V) :
    (C.markAt v z hz).markVector M m u none = C.transitionMatrix M u v *ᵥ m none := by
  rw [markVector_withMarking, Marking.point_optionElim_none]

include hz' in
/-- The vectors of the marks of the tree with a new mark on `v` do not depend on where on `v`
the new mark is. -/
theorem markVector_markAt_congr (m : Option L → Fin 2 → R) (u : C.V) (o : Option L) :
    (C.markAt v z hz).markVector M m u o = (C.markAt v z' hz').markVector M m u o := by
  rcases o with _ | l <;> simp only [markVector_markAt_none, markVector_markAt_some]

include hz' in
/-- The numerators of the cross ratios of the tree with a new mark on `v` do not depend on where
on `v` the new mark is. -/
theorem crossRatioNum_markAt_congr (m : Option L → Fin 2 → R) (u : C.V)
    (q : Fin 4 ↪ Option L) :
    (C.markAt v z hz).crossRatioNum M m u q = (C.markAt v z' hz').crossRatioNum M m u q := by
  simp only [crossRatioNum_def, C.markVector_markAt_congr v hz hz' M]

include hz' in
/-- The denominators of the cross ratios of the tree with a new mark on `v` do not depend on
where on `v` the new mark is. -/
theorem crossRatioDen_markAt_congr (m : Option L → Fin 2 → R) (u : C.V)
    (q : Fin 4 ↪ Option L) :
    (C.markAt v z hz).crossRatioDen M m u q = (C.markAt v z' hz').crossRatioDen M m u q := by
  simp only [crossRatioDen_def, C.markVector_markAt_congr v hz hz' M]

/-- The component on which the cross ratio of a quadruple of the tree with a new mark on `v` is
computed does not depend on where on `v` the new mark is. -/
theorem plumbComponent_markAt_congr (q : Fin 4 ↪ Option L) :
    (C.markAt v z hz).plumbComponent q = (C.markAt v z' hz').plumbComponent q :=
  C.plumbComponent_withMarking_congr (C.pointToward_markAt_eq_iff_congr v z hz hz') q

end MarkAt

/-! ### Moving the new mark across a branch -/

section MarkAtBranch

variable {e : (serreGraph C.data).E} {v v' : C.V} (hv : (serreGraph C.data).src e = v)
  (hv' : (serreGraph C.data).tgt e = v') {z z' : OnePoint ℂ} (hz : z ∉ C.marking.specialPoints v)
  (hz' : z' ∉ C.marking.specialPoints v')

include hv hv' in
/-- **Moving the new mark across a branch keeps the projections away from the branch.** Let the
branch `e` join `v` to `v'`. Onto a component `u` other than `v` and `v'`, every mark projects to
the same point whether the new mark is on `v` or on `v'`. -/
theorem pointToward_markAt_eq_of_ne {u : C.V} (huv : u ≠ v) (huv' : u ≠ v') (o : Option L) :
    (C.markAt v z hz).pointToward u o = (C.markAt v' z' hz').pointToward u o := by
  rcases o with _ | l
  · rw [C.pointToward_markAt_none_of_ne _ _ hz huv, C.pointToward_markAt_none_of_ne _ _ hz' huv',
      ← hv, ← hv', flagPointToward_tgt_of_ne (hv ▸ huv) (hv' ▸ huv')]
  · rw [pointToward_markAt_some, pointToward_markAt_some]

section Field

open Matrix

variable {K : Type*} [Field K] {M : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) K}
  {w w' : Fin 2 → K} {c k : K}

include hv hv' in
/-- **Moving the new mark across a branch, on a common component.** Let the branch `e` join `v`
to `v'`, with `M e *ᵥ w' = c • w` and `M e * M e.rev = k • 1` for `c, k ≠ 0`. Give the new
mark the coordinates `w` on `v` and `w'` on `v'`, and the old marks the coordinates `m`. Then
on every component `u`, the vector of each mark for the new mark on `v'` is a nonzero multiple of
its vector for the new mark on `v`. -/
theorem exists_markVector_markAt_eq_smul (hc : c ≠ 0) (hk : k ≠ 0)
    (hw : M e *ᵥ w' = c • w) (hM : M e * M ((serreGraph C.data).rev e) = k • 1)
    (m : L → Fin 2 → K) (u : C.V) (a : Option L) :
    ∃ d : K, d ≠ 0 ∧ (C.markAt v' z' hz').markVector M (fun o ↦ o.elim w' m) u a =
      d • (C.markAt v z hz).markVector M (fun o ↦ o.elim w m) u a := by
  rcases a with _ | l
  · simp only [markVector_markAt_none, Option.elim_none]
    subst hv hv'
    exact C.exists_transitionMatrix_tgt_mulVec_eq_smul hc hk hw hM u
  · refine ⟨1, one_ne_zero, ?_⟩
    simp only [one_smul, markVector_markAt_some, Option.elim_some]

include hv hv' in
/-- **Moving the new mark across a branch, on its two ends.** Let the branch `e` join `v` to `v'`,
with `M e *ᵥ w' = c • w` and `M e * M e.rev = k • 1` for `c, k ≠ 0`. Give the new mark the
coordinates `w` on `v` and `w'` on `v'`, and the old marks the coordinates `m`. Then `M e`
sends the vector of each mark on `v'`, for the new mark on `v'`, to a nonzero multiple of its
vector on `v`, for the new mark on `v`. -/
theorem exists_mulVec_markVector_markAt_eq_smul (hc : c ≠ 0) (hk : k ≠ 0)
    (hw : M e *ᵥ w' = c • w) (hM : M e * M ((serreGraph C.data).rev e) = k • 1)
    (m : L → Fin 2 → K) (a : Option L) :
    ∃ d : K, d ≠ 0 ∧ M e *ᵥ (C.markAt v' z' hz').markVector M (fun o ↦ o.elim w' m) v' a =
      d • (C.markAt v z hz).markVector M (fun o ↦ o.elim w m) v a := by
  rcases a with _ | l
  · refine ⟨c, hc, ?_⟩
    simp only [markVector_markAt_none, transitionMatrix_self, one_mulVec, Option.elim_none, hw]
  · rw [markVector_markAt_some, markVector_markAt_some, markVector_def, markVector_def,
      mulVec_mulVec]
    subst hv hv'
    obtain ⟨d, hd, hdp⟩ := C.exists_transitionMatrix_tgt_eq_smul_mul hk hM (C.marking.point l).1
    refine ⟨d * k, mul_ne_zero hd hk, ?_⟩
    rw [hdp, Matrix.mul_smul, ← Matrix.mul_assoc, hM, Matrix.smul_mul, Matrix.one_mul,
      smul_smul, smul_mulVec, Option.elim_some, Option.elim_some]

end Field

end MarkAtBranch

end TreeCurve

end SymplecticGeometry.StableCurve

end
