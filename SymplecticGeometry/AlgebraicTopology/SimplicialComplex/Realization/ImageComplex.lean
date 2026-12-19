/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.ImageComplex

/-!
# The coordinate complex of an abstract simplicial complex

For an abstract simplicial complex `K` on `ι`, sending each vertex `v` to the standard basis
vector `Pi.single v 1` of `ι → ℝ` has an injective linear extension over the realization of `K`:
it sends a point to its vector of barycentric coordinates. So Tau Ceti's image complex of these
vectors is a geometric simplicial complex in `ι → ℝ`, the **coordinate complex**
`AbstractSimplicialComplex.coordComplex K`, whose underlying space is the set of barycentric
coordinate vectors of the realization of `K`. It lets statements about the realization, read in
barycentric coordinates, use the theory of geometric simplicial complexes and their subdivisions.

## Main definitions

* `AbstractSimplicialComplex.coordComplex`: the geometric complex in `ι → ℝ` spanned by the
  standard basis vectors of the vertices of the simplices of `K`.

## Main results

* `AbstractSimplicialComplex.linearExtension_piSingle_apply`: the linear extension of the standard
  basis vectors sends a point of the realization to its barycentric coordinates.
* `AbstractSimplicialComplex.space_coordComplex`: the underlying space of the coordinate complex
  is the set of barycentric coordinate vectors of the realization.
* `AbstractSimplicialComplex.finite_faces_coordComplex`: for a finite vertex type it has finitely
  many simplices.

## Implementation notes

`linearExtension_piSingle_apply` and `injective_linearExtension_piSingle` state two steps of the
proof of Tau Ceti's `AbstractSimplicialComplex.exists_space_eq_range_coe`, and `coordComplex`
names the complex that this proof constructs. Tau Ceti states that result only as an existence
statement.
-/

public section

noncomputable section

open Set

namespace AbstractSimplicialComplex

variable {ι : Type*} [DecidableEq ι] (K : AbstractSimplicialComplex ι)

/-- The linear extension of the standard basis vectors `Pi.single v 1` over the realization of
`K` sends a point to its vector of barycentric coordinates. -/
theorem linearExtension_piSingle_apply (y : Realization K) :
    K.linearExtension (fun v : ι => Pi.single v (1 : ℝ)) y = (y.val : ι → ℝ) := by
  ext w
  simp [linearExtension_apply, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply,
    Pi.single_apply, eq_comm]

/-- The linear extension of the standard basis vectors over the realization of `K` is
injective. -/
theorem injective_linearExtension_piSingle :
    Function.Injective (K.linearExtension fun v : ι => Pi.single v (1 : ℝ)) := fun y y' h =>
  Subtype.ext (DFunLike.coe_injective (by
    rwa [linearExtension_piSingle_apply, linearExtension_piSingle_apply] at h))

/-- The **coordinate complex** of `K`: the geometric simplicial complex in the coordinate space
`ι → ℝ` whose simplices are spanned by the standard basis vectors `Pi.single v 1` of the vertices
`v` of the simplices of `K`. Its underlying space is the set of barycentric coordinate vectors of
the realization of `K` (`AbstractSimplicialComplex.space_coordComplex`). -/
def coordComplex : Geometry.SimplicialComplex ℝ (ι → ℝ) :=
  K.imageComplex (fun v => Pi.single v 1) K.injective_linearExtension_piSingle

/-- The coordinate complex is the image complex of the standard basis vectors. -/
theorem coordComplex_def :
    K.coordComplex = K.imageComplex (fun v => Pi.single v 1) K.injective_linearExtension_piSingle :=
  (rfl)

variable {K} in
/-- The simplices of the coordinate complex are the images of the simplices of `K` under
`v ↦ Pi.single v 1`. -/
@[simp]
theorem mem_coordComplex_faces {t : Finset (ι → ℝ)} :
    t ∈ K.coordComplex.faces ↔ ∃ σ ∈ K, (fun v => Pi.single v (1 : ℝ)) '' (σ : Set ι) = t := by
  rw [coordComplex_def, mem_imageComplex_faces]

/-- The underlying space of the coordinate complex is the set of barycentric coordinate vectors
of the realization of `K`. -/
@[simp]
theorem space_coordComplex :
    K.coordComplex.space = range fun y : Realization K => (y.val : ι → ℝ) := by
  rw [coordComplex_def, space_imageComplex]
  exact congrArg range (funext K.linearExtension_piSingle_apply)

/-- The vertices of the coordinate complex are the standard basis vectors `Pi.single v 1`. -/
@[simp]
theorem vertices_coordComplex :
    K.coordComplex.vertices = range fun v : ι => Pi.single v (1 : ℝ) := by
  rw [coordComplex_def, vertices_imageComplex]

/-- For a finite vertex type, the coordinate complex has finitely many simplices. -/
theorem finite_faces_coordComplex [Finite ι] : K.coordComplex.faces.Finite := by
  rw [coordComplex_def, finite_faces_imageComplex_iff]
  exact K.toPreAbstractSimplicialComplex.finite_faces

end AbstractSimplicialComplex
