/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Basic
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Pseudomanifold
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Realization.Support
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.ImageComplex
public import TauCeti.AlgebraicTopology.SimplicialComplex.VertexScheme
public import TauCeti.AlgebraicTopology.SimplicialComplex.Pure
public import SymplecticGeometry.Analysis.Convex.SimplicialComplex.Map
import SymplecticGeometry.Analysis.Convex.SimplicialComplex.Basic
import SymplecticGeometry.Analysis.Convex.SimplicialComplex.Pure

/-!
# The coordinate complex of an abstract simplicial complex and its subcomplexes

For an abstract simplicial complex `K` on `ι`, sending each vertex `v` to the standard basis
vector `Pi.single v 1` of `ι → ℝ` has an injective linear extension over the realization of `K`:
it sends a point to its vector of barycentric coordinates. So Tau Ceti's image complex of these
vectors is a geometric simplicial complex in `ι → ℝ`, the **coordinate complex**
`AbstractSimplicialComplex.coordComplex K`, whose underlying space is the set of barycentric
coordinate vectors of the realization of `K`. It lets statements about the realization, read in
barycentric coordinates, use the theory of geometric simplicial complexes and their subdivisions.

A precomplex `M` spans a subcomplex of the coordinate complex, the **coordinate subcomplex**
`AbstractSimplicialComplex.coordSubcomplex K M`, whose simplices come from the faces of `K` that
are faces of `M`. Its underlying space is the polyhedron of `M` in the realization
(`AbstractSimplicialComplex.realizationPolyhedron`) read in barycentric coordinates, so a
subpolyhedron of the realization that a subcomplex spans, such as a closed stratum, becomes a
geometric complex to which subdivisions of the coordinate complex can be restricted.

Image complexes are natural: a map that carries the vertex data of `K` to that of a complex `K'`
onto which a map of vertices sends the faces of `K` carries the image complex of `K` onto that of
`K'` (`AbstractSimplicialComplex.map_imageComplex_of_map_eq`). In particular a linear map of
coordinates along an equivalence of vertices carries coordinate complexes to coordinate complexes.

## Main definitions

* `AbstractSimplicialComplex.coordComplex`: the geometric complex in `ι → ℝ` spanned by the
  standard basis vectors of the vertices of the simplices of `K`.
* `AbstractSimplicialComplex.coordComplexVerticesEquiv`: the bijection `v ↦ Pi.single v 1` from
  `ι` onto the vertices of the coordinate complex.
* `AbstractSimplicialComplex.coordSubcomplex`: the subcomplex of the coordinate complex spanned
  by the faces of `K` that are faces of a precomplex `M`.
* `AbstractSimplicialComplex.coordSubcomplexVerticesEquiv`: for `M` below `K`, the bijection
  `v ↦ Pi.single v 1` from the vertices of `M` onto those of the coordinate subcomplex.

## Main results

* `AbstractSimplicialComplex.map_imageComplex_of_map_eq`,
  `AbstractSimplicialComplex.mapAffineEquiv_imageComplex_of_map_eq`: naturality of image
  complexes. If the vertex map `e` sends the faces of `K` onto those of `K'` and
  `Φ ∘ p = q ∘ e`, then `Φ` carries the image complex of `p` onto the image complex of `q`.
* `AbstractSimplicialComplex.mapAffineEquiv_funCongrLeft_coordComplex`: the linear map of
  coordinates along an equivalence of vertices that carries `K` onto `L` carries the coordinate
  complex of `K` onto that of `L`.
* `AbstractSimplicialComplex.space_coordComplex`: the underlying space of the coordinate complex
  is the set of barycentric coordinate vectors of the realization.
* `AbstractSimplicialComplex.finite_faces_coordComplex`: for a finite vertex type it has finitely
  many simplices.
* `AbstractSimplicialComplex.coe_mem_space_coordSubcomplex_iff`,
  `AbstractSimplicialComplex.space_coordSubcomplex`: the underlying space of the coordinate
  subcomplex spanned by `M` is the set of barycentric coordinate vectors of the polyhedron of `M`.
* `AbstractSimplicialComplex.vertices_coordSubcomplex_of_le`: for `M` below `K`, the vertices of
  the coordinate subcomplex are the points `Pi.single v 1` for the vertices `v` of `M`.
* `AbstractSimplicialComplex.map_coordSubcomplexVerticesEquiv_restrict`: the bijection of vertices
  carries the faces of the restriction of `M` to its vertices onto those of Tau Ceti's vertex
  scheme of the coordinate subcomplex.
* `AbstractSimplicialComplex.isPure_coordSubcomplex_iff`,
  `AbstractSimplicialComplex.pseudomanifoldBoundary_coordSubcomplex`: for `M` below `K`, purity
  and the boundary subcomplex pass along `v ↦ Pi.single v 1` to the coordinate subcomplex.

## Implementation notes

`coordComplex` names the complex that the proof of Tau Ceti's
`AbstractSimplicialComplex.exists_space_eq_range_coe` constructs, which Tau Ceti states only as an
existence statement. That the standard basis vectors have an injective linear extension is Tau
Ceti's `AbstractSimplicialComplex.injective_linearExtension_single`.

`coordSubcomplex` is Mathlib's `Geometry.SimplicialComplex.ofAffineIndependent` applied to the
image of `K ⊓ M` under `v ↦ Pi.single v 1`; the proof that the standard basis vectors are affinely
independent follows that of Mathlib's `Geometry.SimplicialComplex.onFinsupp`, with `ι → ℝ` in
place of `ι →₀ ℝ`. `toPreAbstractSimplicialComplex_coordSubcomplex` states its faces for any
decidable equality on `ι → ℝ`, as Tau Ceti's
`AbstractSimplicialComplex.toPreAbstractSimplicialComplex_imageComplex` does for image complexes.

`map_imageComplex_of_map_eq` generalizes Tau Ceti's `AbstractSimplicialComplex.map_imageComplex`,
which keeps the complex `K` and asks `Φ` to be linear: here the complex may be sent along any map
of vertices, and `Φ` is any map for which Tau Ceti's `Geometry.SimplicialComplex.map` is defined.

## References

* [C. P. Rourke, B. J. Sanderson,
  *Introduction to Piecewise-Linear Topology*][RourkeSanderson1972], Chapter 2
-/

public section

noncomputable section

open Set

namespace AbstractSimplicialComplex

/-! ### Naturality of image complexes -/

section Naturality

variable {ι ι' E F : Type*} [DecidableEq ι'] [AddCommGroup E] [Module ℝ E] [AddCommGroup F]
  [Module ℝ F] {K : AbstractSimplicialComplex ι} {K' : AbstractSimplicialComplex ι'}
  {e : ι → ι'} {p : ι → E} {q : ι' → F} {hp : Function.Injective (K.linearExtension p)}
  {Φ : E → F}

/-- **Naturality of image complexes.** Let the vertex map `e` send the faces of `K` onto those of
`K'`, and let `Φ` carry the vertex data `p` of `K` to the vertex data `q ∘ e`. Then any image
under `Φ` of the image complex of `p` is the image complex of `q`. -/
theorem map_imageComplex_of_map_eq
    (he : K.toPreAbstractSimplicialComplex.map e = K'.toPreAbstractSimplicialComplex)
    (hq : Function.Injective (K'.linearExtension q)) (hΦ : Φ ∘ p = q ∘ e)
    {hΦA : InjOn Φ (K.imageComplex p hp).space}
    {haff : ∀ s ∈ (K.imageComplex p hp).faces,
      ∃ g : E →ᵃ[ℝ] F, EqOn Φ g (convexHull ℝ (s : Set E))} :
    (K.imageComplex p hp).map Φ hΦA haff = K'.imageComplex q hq := by
  classical
  ext t
  simp only [Geometry.SimplicialComplex.mem_map_faces, mem_imageComplex_faces]
  have himage (σ : Finset ι) : Φ '' (p '' (σ : Set ι)) = q '' ((σ.image e : Finset ι') : Set ι') :=
    by rw [image_image, Finset.coe_image, image_image]; exact image_congr fun v _ => congrFun hΦ v
  constructor
  · rintro ⟨s, ⟨σ, hσ, hσs⟩, hst⟩
    refine ⟨σ.image e, ?_, by rw [← himage, hσs, hst]⟩
    rw [← mem_toPreAbstractSimplicialComplex, ← he]
    exact ⟨σ, hσ, rfl⟩
  · rintro ⟨τ, hτ, hτt⟩
    rw [← mem_toPreAbstractSimplicialComplex, ← he] at hτ
    obtain ⟨σ, hσ, rfl⟩ := hτ
    exact ⟨σ.image p, ⟨σ, hσ, Finset.coe_image.symm⟩, by rw [Finset.coe_image, himage, hτt]⟩

/-- **Naturality of image complexes under an affine equivalence.** Let the vertex map `e` send
the faces of `K` onto those of `K'`, and let the affine equivalence `Φ` carry the vertex data `p`
of `K` to the vertex data `q ∘ e`. Then `Φ` carries the image complex of `p` onto the image
complex of `q`. -/
theorem mapAffineEquiv_imageComplex_of_map_eq {Φ : E ≃ᵃ[ℝ] F}
    (he : K.toPreAbstractSimplicialComplex.map e = K'.toPreAbstractSimplicialComplex)
    (hq : Function.Injective (K'.linearExtension q)) (hΦ : Φ ∘ p = q ∘ e) :
    (K.imageComplex p hp).mapAffineEquiv Φ = K'.imageComplex q hq := by
  rw [← Geometry.SimplicialComplex.map_eq_mapAffineEquiv (hf := Φ.injective.injOn)
    (haff := fun _ _ => ⟨Φ.toAffineMap, fun _ _ => rfl⟩)]
  exact map_imageComplex_of_map_eq he hq hΦ

end Naturality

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

/-- The bijection `v ↦ Pi.single v 1` from the vertex type `ι` onto the vertices of the
coordinate complex. -/
def coordComplexVerticesEquiv : ι ≃ K.coordComplex.vertices :=
  (Equiv.ofInjective _ (Pi.single_left_injective (one_ne_zero (α := ℝ)))).trans
    (Set.equivOfEq K.vertices_coordComplex.symm)

@[simp]
theorem coe_coordComplexVerticesEquiv_apply (v : ι) :
    (K.coordComplexVerticesEquiv v : ι → ℝ) = Pi.single v 1 := by
  simp only [coordComplexVerticesEquiv, Equiv.trans_apply, Set.equivOfEq_apply,
    Equiv.ofInjective_apply]

/-- The inverse of `coordComplexVerticesEquiv` sends the vertex `Pi.single v 1` back to `v`. -/
@[simp]
theorem coordComplexVerticesEquiv_symm_mk_single (v : ι)
    (hv : Pi.single v (1 : ℝ) ∈ K.coordComplex.vertices) :
    K.coordComplexVerticesEquiv.symm ⟨Pi.single v 1, hv⟩ = v :=
  K.coordComplexVerticesEquiv.symm_apply_eq.mpr <|
    Subtype.ext (K.coe_coordComplexVerticesEquiv_apply v).symm

/-- For a finite vertex type, the coordinate complex has finitely many simplices. -/
theorem finite_faces_coordComplex [Finite ι] : K.coordComplex.faces.Finite := by
  rw [coordComplex_def, finite_faces_imageComplex_iff]
  exact K.toPreAbstractSimplicialComplex.finite_faces

variable {K} in
/-- The linear map of coordinates along an equivalence of vertices `e` that maps the faces of `K`
onto those of `L` carries the coordinate complex of `K` onto that of `L`. -/
theorem mapAffineEquiv_funCongrLeft_coordComplex {κ : Type*} [DecidableEq κ]
    {L : AbstractSimplicialComplex κ} {e : ι ≃ κ}
    (h : K.toPreAbstractSimplicialComplex.map e.toEmbedding = L.toPreAbstractSimplicialComplex) :
    K.coordComplex.mapAffineEquiv (LinearEquiv.funCongrLeft ℝ ℝ e.symm).toAffineEquiv =
      L.coordComplex := by
  rw [coordComplex_def, coordComplex_def]
  refine mapAffineEquiv_imageComplex_of_map_eq h _ (funext fun v => ?_)
  ext w
  simp [LinearEquiv.funCongrLeft_apply, Pi.single_apply, Equiv.symm_apply_eq]

variable {K} in
/-- The **coordinate subcomplex** of `K` spanned by a precomplex `M`: the simplices of the
coordinate complex of `K` spanned by the standard basis vectors `Pi.single v 1` of the vertices
of the faces of `K` that are faces of `M`. Its underlying space is the set of barycentric
coordinate vectors of the points of the polyhedron of `M` in the realization of `K`
(`AbstractSimplicialComplex.space_coordSubcomplex`). -/
def coordSubcomplex (M : PreAbstractSimplicialComplex ι) :
    Geometry.SimplicialComplex ℝ (ι → ℝ) :=
  open Classical in
  Geometry.SimplicialComplex.ofAffineIndependent
    ((K.toPreAbstractSimplicialComplex ⊓ M).map fun v => Pi.single v (1 : ℝ)) <| by
      classical
      refine (Pi.linearIndependent_single_one ι ℝ).affineIndependent.range.mono fun x hx => ?_
      simp only [mem_iUnion, Finset.mem_coe] at hx
      obtain ⟨_, ⟨σ, -, rfl⟩, hx⟩ := hx
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hx
      exact mem_range_self v

variable {K}

open Classical in
/-- The coordinate subcomplex spanned by `M` is Mathlib's geometric complex of the affinely
independent precomplex that is the image of `K ⊓ M` under `v ↦ Pi.single v 1`. -/
theorem coordSubcomplex_def (M : PreAbstractSimplicialComplex ι) (h) :
    K.coordSubcomplex M = Geometry.SimplicialComplex.ofAffineIndependent
      ((K.toPreAbstractSimplicialComplex ⊓ M).map fun v => Pi.single v (1 : ℝ)) h :=
  (rfl)

/-- The faces of the coordinate subcomplex spanned by `M` are the images of the faces of `K ⊓ M`
under `v ↦ Pi.single v 1`. -/
theorem toPreAbstractSimplicialComplex_coordSubcomplex [inst : DecidableEq (ι → ℝ)]
    (M : PreAbstractSimplicialComplex ι) :
    (K.coordSubcomplex M).toPreAbstractSimplicialComplex =
      (K.toPreAbstractSimplicialComplex ⊓ M).map fun v => Pi.single v (1 : ℝ) := by
  obtain rfl : inst = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  rfl

/-- For a precomplex `M` below `K`, the faces of the coordinate subcomplex spanned by `M` are the
images of the faces of `M` under `v ↦ Pi.single v 1`. -/
theorem toPreAbstractSimplicialComplex_coordSubcomplex_of_le [DecidableEq (ι → ℝ)]
    {M : PreAbstractSimplicialComplex ι} (hM : M ≤ K.toPreAbstractSimplicialComplex) :
    (K.coordSubcomplex M).toPreAbstractSimplicialComplex =
      M.map fun v => Pi.single v (1 : ℝ) := by
  rw [toPreAbstractSimplicialComplex_coordSubcomplex, inf_eq_right.2 hM]

/-- For a precomplex `M` below `K`, the coordinate subcomplex spanned by `M` is pure of
dimension `k` exactly when `M` is. -/
theorem isPure_coordSubcomplex_iff {M : PreAbstractSimplicialComplex ι}
    (hM : M ≤ K.toPreAbstractSimplicialComplex) {k : ℕ} :
    (K.coordSubcomplex M).IsPure k ↔ M.IsPure k := by
  classical
  rw [toPreAbstractSimplicialComplex_coordSubcomplex_of_le hM,
    PreAbstractSimplicialComplex.isPure_map_iff _ (Pi.single_left_injective (one_ne_zero (α := ℝ)))]

/-- For a precomplex `M` below `K`, the boundary subcomplex of the coordinate subcomplex spanned
by `M`, as a pseudomanifold of dimension `k`, is the image of the boundary subcomplex of `M` under
`v ↦ Pi.single v 1`. -/
theorem pseudomanifoldBoundary_coordSubcomplex [DecidableEq (ι → ℝ)]
    {M : PreAbstractSimplicialComplex ι} (hM : M ≤ K.toPreAbstractSimplicialComplex) (k : ℕ) :
    (K.coordSubcomplex M).pseudomanifoldBoundary k =
      (M.pseudomanifoldBoundary k).map fun v => Pi.single v (1 : ℝ) := by
  rw [toPreAbstractSimplicialComplex_coordSubcomplex_of_le hM,
    PreAbstractSimplicialComplex.pseudomanifoldBoundary_map
      (Pi.single_left_injective (one_ne_zero (α := ℝ)))]

/-- The simplices of the coordinate subcomplex of `K` spanned by `M` are the images of the faces
of `K` that are faces of `M` under `v ↦ Pi.single v 1`. -/
@[simp]
theorem mem_coordSubcomplex_faces {M : PreAbstractSimplicialComplex ι} {t : Finset (ι → ℝ)} :
    t ∈ (K.coordSubcomplex M).faces ↔
      ∃ σ ∈ M, σ ∈ K ∧ (fun v => Pi.single v (1 : ℝ)) '' (σ : Set ι) = t := by
  classical
  rw [PreAbstractSimplicialComplex.mem_faces, toPreAbstractSimplicialComplex_coordSubcomplex]
  simp only [PreAbstractSimplicialComplex.mem_map_iff, PreAbstractSimplicialComplex.mem_inf,
    ← Finset.coe_image, Finset.coe_inj]
  exact ⟨fun ⟨σ, ⟨hσK, hσ⟩, h⟩ => ⟨σ, hσ, hσK, h⟩, fun ⟨σ, hσ, hσK, h⟩ => ⟨σ, ⟨hσK, hσ⟩, h⟩⟩

/-- The coordinate subcomplex spanned by `M` is a subcomplex of the coordinate complex. -/
theorem coordSubcomplex_le (M : PreAbstractSimplicialComplex ι) :
    K.coordSubcomplex M ≤ K.coordComplex := fun _ ht => by
  obtain ⟨σ, -, hσK, hσt⟩ := mem_coordSubcomplex_faces.mp ht
  exact mem_coordComplex_faces.mpr ⟨σ, hσK, hσt⟩

/-- The coordinate subcomplex is monotone in the precomplex that spans it. -/
theorem coordSubcomplex_mono {M M' : PreAbstractSimplicialComplex ι} (h : M ≤ M') :
    K.coordSubcomplex M ≤ K.coordSubcomplex M' := fun _ ht => by
  obtain ⟨σ, hσ, hσK, hσt⟩ := mem_coordSubcomplex_faces.mp ht
  exact mem_coordSubcomplex_faces.mpr ⟨σ, h hσ, hσK, hσt⟩

/-- The coordinate subcomplex spanned by a precomplex containing `K` is the coordinate complex
of `K`. -/
theorem coordSubcomplex_eq_coordComplex {M : PreAbstractSimplicialComplex ι}
    (h : K.toPreAbstractSimplicialComplex ≤ M) : K.coordSubcomplex M = K.coordComplex := by
  refine le_antisymm (coordSubcomplex_le M) fun t ht => ?_
  obtain ⟨σ, hσ, hσt⟩ := mem_coordComplex_faces.mp ht
  exact mem_coordSubcomplex_faces.mpr ⟨σ, h hσ, hσ, hσt⟩

/-- A point of the realization of `K` has its barycentric coordinate vector in the coordinate
subcomplex spanned by `M` exactly when it lies in the polyhedron of `M`, that is, when its
support is a face of `M`. -/
theorem coe_mem_space_coordSubcomplex_iff {M : PreAbstractSimplicialComplex ι}
    (y : Realization K) :
    ⇑y.val ∈ (K.coordSubcomplex M).space ↔ y ∈ K.realizationPolyhedron M := by
  rw [mem_realizationPolyhedron]
  constructor
  · intro hy
    obtain ⟨t, ht, hyt⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hy
    obtain ⟨σ, hσ, -, hσt⟩ := mem_coordSubcomplex_faces.mp ht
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
coordinate vectors of the points of the polyhedron of `M` in the realization of `K`. -/
theorem space_coordSubcomplex (M : PreAbstractSimplicialComplex ι) :
    (K.coordSubcomplex M).space =
      (fun y : Realization K => (y.val : ι → ℝ)) '' K.realizationPolyhedron M := by
  ext x
  refine ⟨fun hx => ?_, fun ⟨y, hy, hyx⟩ => hyx ▸ (coe_mem_space_coordSubcomplex_iff y).mpr hy⟩
  have hx' := Geometry.SimplicialComplex.space_mono (coordSubcomplex_le M) hx
  rw [space_coordComplex] at hx'
  obtain ⟨y, rfl⟩ := hx'
  exact ⟨y, (coe_mem_space_coordSubcomplex_iff y).mp hx, rfl⟩

/-! ### The vertices of a coordinate subcomplex -/

section Vertices

variable {M : PreAbstractSimplicialComplex ι}

/-- For a precomplex `M` below `K`, the vertices of the coordinate subcomplex spanned by `M` are
the points `Pi.single v 1` for the vertices `v` of `M`. -/
theorem vertices_coordSubcomplex_of_le (hM : M ≤ K.toPreAbstractSimplicialComplex) :
    (K.coordSubcomplex M).vertices = (fun v => Pi.single v (1 : ℝ)) '' M.vertices := by
  classical
  rw [← Geometry.SimplicialComplex.vertices_toPreAbstractSimplicialComplex,
    toPreAbstractSimplicialComplex_coordSubcomplex_of_le hM,
    PreAbstractSimplicialComplex.vertices_map]

/-- For a precomplex `M` below `K`, the bijection `v ↦ Pi.single v 1` from the vertices of `M`
onto the vertices of the coordinate subcomplex spanned by `M`. -/
def coordSubcomplexVerticesEquiv (hM : M ≤ K.toPreAbstractSimplicialComplex) :
    M.vertices ≃ (K.coordSubcomplex M).vertices :=
  (Equiv.Set.image _ _ (Pi.single_left_injective (one_ne_zero (α := ℝ)))).trans
    (Set.equivOfEq (vertices_coordSubcomplex_of_le hM).symm)

/-- The bijection `coordSubcomplexVerticesEquiv` sends a vertex `v` to the point
`Pi.single v 1`. -/
@[simp]
theorem coe_coordSubcomplexVerticesEquiv_apply (hM : M ≤ K.toPreAbstractSimplicialComplex)
    (v : M.vertices) :
    (coordSubcomplexVerticesEquiv hM v : ι → ℝ) = Pi.single (v : ι) 1 := by
  simp only [coordSubcomplexVerticesEquiv, Equiv.trans_apply, Set.equivOfEq_apply,
    Equiv.Set.image_apply]

/-- The inverse of `coordSubcomplexVerticesEquiv` sends the vertex `Pi.single v 1` back to `v`. -/
@[simp]
theorem coordSubcomplexVerticesEquiv_symm_mk_single (hM : M ≤ K.toPreAbstractSimplicialComplex)
    (v : M.vertices) (hv : Pi.single (v : ι) (1 : ℝ) ∈ (K.coordSubcomplex M).vertices) :
    (coordSubcomplexVerticesEquiv hM).symm ⟨Pi.single (v : ι) 1, hv⟩ = v :=
  (coordSubcomplexVerticesEquiv hM).symm_apply_eq.mpr <|
    Subtype.ext (coe_coordSubcomplexVerticesEquiv_apply hM v).symm

/-- The bijection `coordSubcomplexVerticesEquiv`, followed by the inclusion of the vertices of the
coordinate subcomplex, is `v ↦ Pi.single v 1` on the vertices of `M`. -/
theorem val_comp_coordSubcomplexVerticesEquiv (hM : M ≤ K.toPreAbstractSimplicialComplex) :
    Subtype.val ∘ coordSubcomplexVerticesEquiv hM = (fun v => Pi.single v (1 : ℝ)) ∘ Subtype.val :=
  funext (coe_coordSubcomplexVerticesEquiv_apply hM)

/-- For a precomplex `M` below `K`, the bijection `coordSubcomplexVerticesEquiv` carries the faces
of the restriction of `M` to its vertices onto the faces of Tau Ceti's vertex scheme of the
coordinate subcomplex spanned by `M`. -/
theorem map_coordSubcomplexVerticesEquiv_restrict (hM : M ≤ K.toPreAbstractSimplicialComplex)
    [DecidableEq (K.coordSubcomplex M).vertices] :
    (M.restrict M.vertices).map (coordSubcomplexVerticesEquiv hM) =
      (K.coordSubcomplex M).vertexScheme.toPreAbstractSimplicialComplex := by
  classical
  apply PreAbstractSimplicialComplex.map_injective
    (Subtype.val_injective (p := (· ∈ (K.coordSubcomplex M).vertices)))
  dsimp only
  rw [PreAbstractSimplicialComplex.map_map, val_comp_coordSubcomplexVerticesEquiv,
    ← PreAbstractSimplicialComplex.map_map,
    PreAbstractSimplicialComplex.map_val_restrict_of_vertices_subset subset_rfl,
    ← toPreAbstractSimplicialComplex_coordSubcomplex_of_le hM,
    Geometry.SimplicialComplex.map_val_vertexScheme]

end Vertices

end AbstractSimplicialComplex
