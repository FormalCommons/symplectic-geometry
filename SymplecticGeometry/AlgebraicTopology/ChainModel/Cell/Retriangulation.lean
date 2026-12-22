/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.Basic
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Realization.ImageComplex
public import SymplecticGeometry.Topology.PL.Triangulation.Basic
public import TauCeti.Analysis.Convex.SimplicialComplex.Restrict
import TauCeti.Analysis.Convex.SimplicialComplex.Relative

/-!
# Retriangulations of a cell compatible with its strata

A retriangulation `r` of the triangulation of a cell `X`
(`SymplecticGeometry.OrderedTriangulation.Retriangulation`) is a finite subdivision of the
coordinate complex of `X.triangulation.K`, a geometric complex in the coordinate space
`X.triangulation.ι → ℝ`. In these coordinates the closed stratum of `s` is the underlying space of
the **stratum complex** `SymplecticGeometry.PLCell.stratumComplex X s`: the coordinate subcomplex
(`AbstractSimplicialComplex.coordSubcomplex`) spanned by the subcomplex of `s`, whose points are
the barycentric coordinate vectors supported on a face of that subcomplex.

The retriangulation `r` is **compatible with the strata** (`SymplecticGeometry.PLCell.IsCompatible`)
when, for every stratum `s`, the simplices of `r` whose closed simplices lie in the closed stratum
of `s` subdivide the stratum complex of `s`; in particular each closed stratum is a union of
closed simplices of `r`. These are the triangulations of cells that the proof of Pardon's
Lemma 8.7.4 uses to build fundamental chains. Nothing here is specific to circle actions.

The trivial retriangulation is compatible, compatibility passes to subdivisions (by Tau Ceti's
`Geometry.SimplicialComplex.IsSubdivision.restrictConvexHull`), and so a compatible
retriangulation and any other have a compatible common refinement
(`SymplecticGeometry.OrderedTriangulation.Retriangulation.exists_isSubdivision_isSubdivision`).

## Main definitions

* `SymplecticGeometry.PLCell.stratumComplex`: the closed stratum of `s` as a subcomplex of the
  coordinate complex.
* `SymplecticGeometry.PLCell.IsCompatible`: a retriangulation compatible with the strata.

## Main results

* `SymplecticGeometry.PLCell.coe_e_symm_mem_space_stratumComplex_iff`: a point of the cell lies
  in the closed stratum of `s` exactly when its barycentric coordinate vector lies in the stratum
  complex of `s`.
* `SymplecticGeometry.PLCell.space_stratumComplex_eq_image_preimage_Iic`: the underlying space of
  the stratum complex of `s` is the closed stratum of `s` in barycentric coordinates.
* `SymplecticGeometry.PLCell.isCompatible_default`: the trivial retriangulation is compatible.
* `SymplecticGeometry.PLCell.IsCompatible.of_isSubdivision`: a subdivision of a compatible
  retriangulation is compatible.
* `SymplecticGeometry.PLCell.IsCompatible.exists_isSubdivision_isSubdivision`: a compatible
  retriangulation and any other have a compatible common refinement.

## Implementation notes

Compatibility keeps the simplices of `r` whose closed simplices lie in the closed stratum
(`Geometry.SimplicialComplex.restrictConvexHull`), not those whose vertices do
(`Geometry.SimplicialComplex.restrict`). A closed stratum need not be convex, and the second
choice does not pass to subdivisions: if a triangle of `r` meets a closed stratum in two of its
edges, a subdivision of `r` may have the segment joining the midpoints of these edges as a
simplex, whose vertices lie in the stratum and whose interior does not.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), §8.7, proof of Lemma 8.7.4][Pardon2016]
* [C. P. Rourke, B. J. Sanderson,
  *Introduction to Piecewise-Linear Topology*][RourkeSanderson1972], Chapter 2
-/

public section

open Set

namespace SymplecticGeometry

namespace PLCell

universe u

variable (X : PLCell.{u})

/-! ### The stratum complexes -/

/-- The **stratum complex** of a cell `X` at a stratum `s`: the subcomplex of the coordinate
complex of `X.triangulation.K`, in `X.triangulation.ι → ℝ`, spanned by the faces of the
subcomplex of `s`. Its underlying space is the closed stratum of `s` in barycentric coordinates
(`PLCell.space_stratumComplex_eq_image_preimage_Iic`). -/
noncomputable def stratumComplex (s : X.Idx) :
    Geometry.SimplicialComplex ℝ (X.triangulation.ι → ℝ) :=
  X.triangulation.K.coordSubcomplex (X.subcomplex s)

variable {X}

theorem stratumComplex_def (s : X.Idx) :
    X.stratumComplex s = X.triangulation.K.coordSubcomplex (X.subcomplex s) :=
  (rfl)

/-- The simplices of the stratum complex of `s` are the images of the faces of the subcomplex of
`s` under `v ↦ Pi.single v 1`. -/
@[simp]
theorem mem_stratumComplex_faces {s : X.Idx} {t : Finset (X.triangulation.ι → ℝ)} :
    t ∈ (X.stratumComplex s).faces ↔
      ∃ σ ∈ X.subcomplex s, (fun v => Pi.single v (1 : ℝ)) '' (σ : Set X.triangulation.ι) = t := by
  rw [stratumComplex_def, AbstractSimplicialComplex.mem_coordSubcomplex_faces]
  exact ⟨fun ⟨σ, hσ, _, hσt⟩ => ⟨σ, hσ, hσt⟩,
    fun ⟨σ, hσ, hσt⟩ => ⟨σ, hσ, X.subcomplex_le s hσ, hσt⟩⟩

/-- The stratum complex of `s` is a subcomplex of the coordinate complex. -/
theorem stratumComplex_le (s : X.Idx) : X.stratumComplex s ≤ X.triangulation.K.coordComplex :=
  AbstractSimplicialComplex.coordSubcomplex_le _

/-- The stratum complexes are monotone in the stratum. -/
theorem stratumComplex_mono {s t : X.Idx} (hst : s ≤ t) :
    X.stratumComplex s ≤ X.stratumComplex t :=
  AbstractSimplicialComplex.coordSubcomplex_mono (X.subcomplex_mono hst)

/-- The stratum complex of the greatest stratum is the coordinate complex. -/
@[simp]
theorem stratumComplex_top : X.stratumComplex ⊤ = X.triangulation.K.coordComplex :=
  AbstractSimplicialComplex.coordSubcomplex_eq_coordComplex X.subcomplex_top.ge

/-- The underlying space of the stratum complex of `s` is the set of barycentric coordinate
vectors of the polyhedron of the subcomplex of `s`. -/
theorem space_stratumComplex (s : X.Idx) :
    (X.stratumComplex s).space =
      (fun y : AbstractSimplicialComplex.Realization X.triangulation.K =>
        (y.val : X.triangulation.ι → ℝ)) ''
        X.triangulation.K.realizationPolyhedron (X.subcomplex s) :=
  AbstractSimplicialComplex.space_coordSubcomplex _

/-- A point of a cell lies in the closed stratum of `s` exactly when its barycentric coordinate
vector lies in the stratum complex of `s`. -/
theorem coe_e_symm_mem_space_stratumComplex_iff (x : X) (s : X.Idx) :
    ⇑(X.triangulation.e.symm x).val ∈ (X.stratumComplex s).space ↔ X.stratum x ≤ s :=
  (AbstractSimplicialComplex.coe_mem_space_coordSubcomplex_iff _).trans (X.stratum_le_iff x s).symm

/-- The underlying space of the stratum complex of `s` is the closed stratum of `s` in barycentric
coordinates. -/
theorem space_stratumComplex_eq_image_preimage_Iic (s : X.Idx) :
    (X.stratumComplex s).space =
      (fun x => ⇑(X.triangulation.e.symm x).val) '' (X.stratum ⁻¹' Iic s) := by
  rw [space_stratumComplex, preimage_Iic, image_image]
  simp only [Homeomorph.symm_apply_apply]

/-! ### Compatible retriangulations -/

variable (X) in
/-- A retriangulation `r` of the triangulation of a cell `X` is **compatible with the strata**
when, for every stratum `s`, the simplices of `r` whose closed simplices lie in the closed
stratum of `s` subdivide the stratum complex of `s`. Then each closed stratum is a union of
closed simplices of `r`. -/
def IsCompatible (r : X.triangulation.Retriangulation) : Prop :=
  ∀ s, (r.complex.restrictConvexHull (X.stratumComplex s).space).IsSubdivision (X.stratumComplex s)

theorem isCompatible_iff (r : X.triangulation.Retriangulation) :
    X.IsCompatible r ↔ ∀ s,
      (r.complex.restrictConvexHull (X.stratumComplex s).space).IsSubdivision
        (X.stratumComplex s) :=
  Iff.rfl

/-- The trivial retriangulation, the coordinate complex itself, is compatible with the strata. -/
theorem isCompatible_default : X.IsCompatible default := fun s => by
  rw [OrderedTriangulation.Retriangulation.default_complex]
  exact (Geometry.SimplicialComplex.IsSubdivision.refl _).restrictConvexHull
    (stratumComplex_le s)

/-- A retriangulation that subdivides a retriangulation compatible with the strata is compatible
with the strata. -/
theorem IsCompatible.of_isSubdivision {r r' : X.triangulation.Retriangulation}
    (hr : X.IsCompatible r) (h : r'.complex.IsSubdivision r.complex) : X.IsCompatible r' :=
  fun s => by
    have hA := (h.restrictConvexHull (A := r.complex.restrictConvexHull (X.stratumComplex s).space)
      Geometry.SimplicialComplex.restrictConvexHull_le)
    rw [(hr s).space_eq] at hA
    exact hA.trans (hr s)

/-- A retriangulation compatible with the strata and any other retriangulation have a common
subdivision which is a retriangulation compatible with the strata. In particular, so do two
compatible retriangulations. -/
theorem IsCompatible.exists_isSubdivision_isSubdivision {r₁ : X.triangulation.Retriangulation}
    (h₁ : X.IsCompatible r₁) (r₂ : X.triangulation.Retriangulation) :
    ∃ r : X.triangulation.Retriangulation, X.IsCompatible r ∧
      r.complex.IsSubdivision r₁.complex ∧ r.complex.IsSubdivision r₂.complex := by
  obtain ⟨r, hr₁, hr₂⟩ := r₁.exists_isSubdivision_isSubdivision r₂
  exact ⟨r, h₁.of_isSubdivision hr₁, hr₁, hr₂⟩

end PLCell

end SymplecticGeometry

end
