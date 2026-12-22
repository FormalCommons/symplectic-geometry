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

* `AbstractSimplicialComplex.space_coordComplex`: the underlying space of the coordinate complex
  is the set of barycentric coordinate vectors of the realization.
* `AbstractSimplicialComplex.finite_faces_coordComplex`: for a finite vertex type it has finitely
  many simplices.

## Implementation notes

`coordComplex` names the complex that the proof of Tau Ceti's
`AbstractSimplicialComplex.exists_space_eq_range_coe` constructs, which Tau Ceti states only as an
existence statement. That the standard basis vectors have an injective linear extension is Tau
Ceti's `AbstractSimplicialComplex.injective_linearExtension_single`.
-/

public section

noncomputable section

open Set

namespace AbstractSimplicialComplex

variable {ι : Type*} [DecidableEq ι] (K : AbstractSimplicialComplex ι)

/-- The **coordinate complex** of `K`: the geometric simplicial complex in the coordinate space
`ι → ℝ` whose simplices are spanned by the standard basis vectors `Pi.single v 1` of the vertices
`v` of the simplices of `K`. Its underlying space is the set of barycentric coordinate vectors of
the realization of `K` (`AbstractSimplicialComplex.space_coordComplex`). -/
def coordComplex : Geometry.SimplicialComplex ℝ (ι → ℝ) :=
  K.imageComplex (fun v => Pi.single v 1) (injective_linearExtension_single K)

/-- The coordinate complex is the image complex of the standard basis vectors. -/
theorem coordComplex_def :
    K.coordComplex = K.imageComplex (fun v => Pi.single v 1) (injective_linearExtension_single K) :=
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
  exact congrArg range (funext linearExtension_single_apply)

/-- The vertices of the coordinate complex are the standard basis vectors `Pi.single v 1`. -/
@[simp]
theorem vertices_coordComplex :
    K.coordComplex.vertices = range fun v : ι => Pi.single v (1 : ℝ) := by
  rw [coordComplex_def, vertices_imageComplex]

/-- For a finite vertex type, the coordinate complex has finitely many simplices. -/
theorem finite_faces_coordComplex [Finite ι] : K.coordComplex.faces.Finite := by
  rw [coordComplex_def, finite_faces_imageComplex_iff]
  exact K.toPreAbstractSimplicialComplex.finite_faces

variable {K} in
/-- The **coordinate subcomplex** of `K` spanned by a precomplex `M`: the simplices of the
coordinate complex of `K` spanned by the standard basis vectors `Pi.single v 1` of the vertices
of the faces of `K` that are faces of `M`. Its underlying space is the set of barycentric
coordinate vectors of the points of the realization of `K` whose support is a face of `M`
(`AbstractSimplicialComplex.coe_mem_space_coordSubcomplex_iff`). -/
def coordSubcomplex (M : PreAbstractSimplicialComplex ι) :
    Geometry.SimplicialComplex ℝ (ι → ℝ) where
  faces := {t | t ∈ K.coordComplex.faces ∧
    ∃ σ ∈ M, (fun v => Pi.single v (1 : ℝ)) '' (σ : Set ι) = t}
  isRelLowerSet_faces := by
    classical
    rintro t ⟨ht, σ, hσ, hσt⟩
    refine ⟨K.coordComplex.nonempty_of_mem_faces ht, fun t' ht't ht' =>
      ⟨K.coordComplex.down_closed ht ht't ht', σ.filter (fun v => Pi.single v 1 ∈ t'), ?_⟩⟩
    have himage : (fun v => Pi.single v (1 : ℝ)) '' ↑(σ.filter fun v => Pi.single v 1 ∈ t') =
        (t' : Set (ι → ℝ)) := by
      ext w
      simp only [Finset.coe_filter, mem_image, mem_ofPred_eq, Finset.mem_coe]
      refine ⟨fun ⟨_, ⟨_, hv⟩, hvw⟩ => hvw ▸ hv, fun hw => ?_⟩
      obtain ⟨v, hv, rfl⟩ := hσt.symm.subset (Finset.mem_coe.mpr (ht't hw))
      exact ⟨v, ⟨hv, hw⟩, rfl⟩
    refine ⟨M.isRelLowerSet_faces.mem_of_le hσ (Finset.filter_subset _ _) ?_, himage⟩
    obtain ⟨w, hw⟩ := ht'
    obtain ⟨v, hv, -⟩ := himage.symm.subset (Finset.mem_coe.mpr hw)
    exact ⟨v, hv⟩
  indep hs := K.coordComplex.indep hs.1
  inter_subset_convexHull hs ht := K.coordComplex.inter_subset_convexHull hs.1 ht.1

variable {K}

/-- The simplices of the coordinate subcomplex of `K` spanned by `M` are the images of the faces
of `K` that are faces of `M` under `v ↦ Pi.single v 1`. -/
theorem mem_coordSubcomplex_faces {M : PreAbstractSimplicialComplex ι} {t : Finset (ι → ℝ)} :
    t ∈ (K.coordSubcomplex M).faces ↔
      ∃ σ ∈ M, σ ∈ K ∧ (fun v => Pi.single v (1 : ℝ)) '' (σ : Set ι) = t := by
  have hinj : Function.Injective fun v : ι => Pi.single v (1 : ℝ) :=
    Pi.single_left_injective one_ne_zero
  refine ⟨fun ⟨ht, σ, hσ, hσt⟩ => ?_, fun ⟨σ, hσ, hσK, hσt⟩ =>
    ⟨mem_coordComplex_faces.mpr ⟨σ, hσK, hσt⟩, σ, hσ, hσt⟩⟩
  obtain ⟨τ, hτ, hτt⟩ := mem_coordComplex_faces.mp ht
  rw [← hτt, hinj.image_injective.eq_iff, Finset.coe_inj] at hσt
  exact ⟨σ, hσ, hσt ▸ hτ, by rw [hσt, hτt]⟩

/-- The coordinate subcomplex spanned by `M` is a subcomplex of the coordinate complex. -/
theorem coordSubcomplex_le (M : PreAbstractSimplicialComplex ι) :
    K.coordSubcomplex M ≤ K.coordComplex :=
  fun _ ht => ht.1

/-- The coordinate subcomplex is monotone in the precomplex that spans it. -/
theorem coordSubcomplex_mono {M M' : PreAbstractSimplicialComplex ι} (h : M ≤ M') :
    K.coordSubcomplex M ≤ K.coordSubcomplex M' :=
  fun _ ⟨ht, σ, hσ, hσt⟩ => ⟨ht, σ, h hσ, hσt⟩

/-- The coordinate subcomplex spanned by a precomplex containing `K` is the coordinate complex
of `K`. -/
theorem coordSubcomplex_eq_coordComplex {M : PreAbstractSimplicialComplex ι}
    (h : K.toPreAbstractSimplicialComplex ≤ M) : K.coordSubcomplex M = K.coordComplex := by
  refine le_antisymm (coordSubcomplex_le M) fun t ht => ?_
  obtain ⟨σ, hσ, hσt⟩ := mem_coordComplex_faces.mp ht
  exact mem_coordSubcomplex_faces.mpr ⟨σ, h hσ, hσ, hσt⟩

/-- A point of the realization of `K` has its barycentric coordinate vector in the coordinate
subcomplex spanned by `M` exactly when its support is a face of `M`. -/
theorem coe_mem_space_coordSubcomplex_iff {M : PreAbstractSimplicialComplex ι}
    (y : Realization K) : ⇑y.val ∈ (K.coordSubcomplex M).space ↔ y.val.support ∈ M := by
  constructor
  · intro hy
    obtain ⟨t, ⟨-, σ, hσ, hσt⟩, hyt⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hy
    rw [← hσt] at hyt
    -- The coordinates outside `σ` vanish on the convex hull of the basis vectors of `σ`.
    have hconv : Convex ℝ {g : ι → ℝ | ∀ w ∉ σ, g w = 0} := fun g hg g' hg' a b _ _ _ =>
      fun w hw => by simp [hg w hw, hg' w hw]
    have hsupp := convexHull_min (fun g hg => by
      obtain ⟨v, hv, rfl⟩ := hg
      exact fun w hw => Pi.single_eq_of_ne (by rintro rfl; exact hw hv) _) hconv hyt
    refine M.isRelLowerSet_faces.mem_of_le hσ (fun w hw => ?_) (support_nonempty K y)
    by_contra hwσ
    exact Finsupp.mem_support_iff.mp hw (hsupp w hwσ)
  · intro hy
    classical
    refine Geometry.SimplicialComplex.mem_space_iff.mpr
      ⟨y.val.support.image fun v => Pi.single v (1 : ℝ),
        mem_coordSubcomplex_faces.mpr ⟨_, hy, support_mem K y, Finset.coe_image.symm⟩, ?_⟩
    have h := mem_image_of_mem (Finsupp.lcoeFun (R := ℝ)) (mem_convexHull_carrier K y)
    have hf : (⇑(Finsupp.lcoeFun (R := ℝ)) ∘ fun v : ι => Finsupp.single v (1 : ℝ)) =
        fun v => Pi.single v 1 :=
      funext fun v => by simp [Finsupp.coe_single]
    simp only [LinearMap.image_convexHull, carrier_val, Finset.coe_image, ← image_comp, hf] at h
    simpa using h

/-- The underlying space of the coordinate subcomplex spanned by `M` is the set of barycentric
coordinate vectors of the points of the realization of `K` whose support is a face of `M`. -/
theorem space_coordSubcomplex (M : PreAbstractSimplicialComplex ι) :
    (K.coordSubcomplex M).space =
      (fun y : Realization K => (y.val : ι → ℝ)) '' {y | y.val.support ∈ M} := by
  ext x
  refine ⟨fun hx => ?_, fun ⟨y, hy, hyx⟩ => hyx ▸ (coe_mem_space_coordSubcomplex_iff y).mpr hy⟩
  have hx' := Geometry.SimplicialComplex.space_mono (coordSubcomplex_le M) hx
  rw [space_coordComplex] at hx'
  obtain ⟨y, rfl⟩ := hx'
  exact ⟨y, (coe_mem_space_coordSubcomplex_iff y).mp hx, rfl⟩

end AbstractSimplicialComplex
