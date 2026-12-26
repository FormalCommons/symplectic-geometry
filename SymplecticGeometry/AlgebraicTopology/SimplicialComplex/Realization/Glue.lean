/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Glue
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Realization.Support
import SymplecticGeometry.Topology.Homeomorph.Subtype.Basic
import TauCeti.Topology.ContinuousMap.Glue.ClosedEmbeddings

/-!
# The realization of a glued complex

Let `K` be an abstract simplicial complex on `ι` and `L` one on `κ`, glued along an equivalence
`φ : P.vertices ≃ Q.vertices` of the vertices of precomplexes `P ≤ K` and `Q ≤ L` into
`AbstractSimplicialComplex.glue K L φ`. This file describes the realization of the glued complex
through its two pieces, the images `K.map inl` and `L.map (inr φ)`.

The polyhedra (`AbstractSimplicialComplex.realizationPolyhedron`) of the two pieces are closed
and cover the realization of the glued complex, and when `φ` sends faces of `P` to faces of `Q`
and `P` is full in `K`, they meet in the polyhedron of the image of `P`. The realization of `K`
is homeomorphic to the polyhedron of its piece, by pushing barycentric coordinates forward along
`inl`, and the same holds for `L` and `inr φ`. These two homeomorphisms agree up to `φ`: the
point of `|K|` with coordinates `w` on the vertices of `P` and the point of `|L|` with the
coordinates `w` pushed forward along `φ` go to the same point of the glued realization.

Hence continuous maps `f : |K| → X` and `g : |L| → X` that agree in this sense glue to a unique
continuous map on the realization of the glued complex: the maps onto the two pieces are closed
embeddings whose ranges cover it, so Tau Ceti's `ContinuousMap.glueClosedEmbeddings` applies.
Fullness of `P` cannot be dropped there: glue two edges along their endpoints, with no edge in
`P` or `Q`; both pieces are then the edge on the two glued vertices, and maps that agree only at
its endpoints do not glue.

## Main definitions

* `AbstractSimplicialComplex.realizationGlueInl`, `AbstractSimplicialComplex.realizationGlueInr`:
  the homeomorphisms from the realizations of `K` and `L` onto the polyhedra of the two pieces.
* `AbstractSimplicialComplex.realizationGlueLift`: the continuous map on the glued realization
  glued from maps on the realizations of `K` and `L` that agree up to `φ`.

## Main results

* `AbstractSimplicialComplex.realizationPolyhedron_map_inl_union_map_inr`: the polyhedra of the
  two pieces cover the glued realization; they are closed by `isClosed_realizationPolyhedron`.
* `AbstractSimplicialComplex.realizationPolyhedron_map_inl_inter_map_inr`: for `P` full in `K`,
  they meet in the polyhedron of the image of `P`.
* `AbstractSimplicialComplex.range_realizationGlueInl`,
  `AbstractSimplicialComplex.range_realizationGlueInr`: the maps from the realizations of `K`
  and `L` have the polyhedra of the two pieces as ranges.
* `AbstractSimplicialComplex.isClosedEmbedding_realizationGlueInl`,
  `AbstractSimplicialComplex.isClosedEmbedding_realizationGlueInr`,
  `AbstractSimplicialComplex.range_realizationGlueInl_union_range_realizationGlueInr`: the maps
  onto the two pieces are closed embeddings into the glued realization whose ranges cover it.
* `AbstractSimplicialComplex.realizationGlueInl_eq_realizationGlueInr`: the two homeomorphisms
  agree up to `φ`.
* `AbstractSimplicialComplex.realizationGlueLift_realizationGlueInl`,
  `AbstractSimplicialComplex.realizationGlueLift_realizationGlueInr`,
  `AbstractSimplicialComplex.eq_realizationGlueLift`: the glued map restricts to the given maps
  on the two pieces, and is the only map that does.

## Implementation notes

`realizationGlueInl` and `realizationGlueInr` are
`AbstractSimplicialComplex.realizationHomeomorphPolyhedronMap` for the embeddings `inl` and
`inr φ` of vertices, and `realizationGlueLift` is Tau Ceti's
`ContinuousMap.glueClosedEmbeddings` for the closed embeddings onto the two pieces.

## References

* [C. P. Rourke, B. J. Sanderson,
  *Introduction to Piecewise-Linear Topology*][RourkeSanderson1972], Chapters 1–2
-/

public section

noncomputable section

open Set Topology PreAbstractSimplicialComplex

namespace AbstractSimplicialComplex

open GlueVertex

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (K : AbstractSimplicialComplex ι)
  (L : AbstractSimplicialComplex κ) {P : PreAbstractSimplicialComplex ι}
  {Q : PreAbstractSimplicialComplex κ} (φ : P.vertices ≃ Q.vertices)

/-! ### The two pieces of the glued realization -/

/-- The polyhedra of the two pieces `K.map inl` and `L.map (inr φ)` cover the realization of the
glued complex. -/
theorem realizationPolyhedron_map_inl_union_map_inr :
    realizationPolyhedron (glue K L φ) (K.toPreAbstractSimplicialComplex.map inl) ∪
        realizationPolyhedron (glue K L φ) (L.toPreAbstractSimplicialComplex.map (inr φ)) =
      univ := by
  rw [← realizationPolyhedron_sup, ← toPreAbstractSimplicialComplex_glue,
    realizationPolyhedron_self]

variable {K L}

/-- For `P ≤ K`, `Q ≤ L`, `φ` sending faces of `P` to faces of `Q`, and `P` full in `K` (a face
of `K` whose vertices are vertices of `P` is a face of `P`), the polyhedra of the two pieces of
the glued complex meet in the polyhedron of the image of `P`. -/
theorem realizationPolyhedron_map_inl_inter_map_inr (hP : P ≤ K.toPreAbstractSimplicialComplex)
    (hQ : Q ≤ L.toPreAbstractSimplicialComplex)
    (hφ : P.toComplexOnVertices.toPreAbstractSimplicialComplex.map φ ≤
      Q.toComplexOnVertices.toPreAbstractSimplicialComplex)
    (hfull : P.IsFull K.toPreAbstractSimplicialComplex) :
    realizationPolyhedron (glue K L φ) (K.toPreAbstractSimplicialComplex.map inl) ∩
        realizationPolyhedron (glue K L φ) (L.toPreAbstractSimplicialComplex.map (inr φ)) =
      realizationPolyhedron (glue K L φ) (P.map inl) := by
  rw [← realizationPolyhedron_inf, map_inl_inf_map_inr φ hP hQ hφ hfull]

/-! ### The realizations of `K` and `L` as the two pieces -/

variable (K L)

/-- The homeomorphism from the realization of `K` onto the polyhedron of the piece `K.map inl`
in the realization of the glued complex. It pushes barycentric coordinates forward along `inl`
(`AbstractSimplicialComplex.coe_realizationGlueInl_apply_val`). -/
def realizationGlueInl :
    Realization K ≃ₜ
      realizationPolyhedron (glue K L φ) (K.toPreAbstractSimplicialComplex.map inl) :=
  realizationHomeomorphPolyhedronMap K ⟨inl, inl_injective⟩ (map_inl_le_glue K L φ)

/-- The homeomorphism from the realization of `L` onto the polyhedron of the piece
`L.map (inr φ)` in the realization of the glued complex. It pushes barycentric coordinates
forward along `inr φ` (`AbstractSimplicialComplex.coe_realizationGlueInr_apply_val`). -/
def realizationGlueInr :
    Realization L ≃ₜ
      realizationPolyhedron (glue K L φ) (L.toPreAbstractSimplicialComplex.map (inr φ)) :=
  realizationHomeomorphPolyhedronMap L ⟨inr φ, inr_injective φ⟩ (map_inr_le_glue K L φ)

/-- `realizationGlueInl` pushes barycentric coordinates forward along `inl`. -/
@[simp]
theorem coe_realizationGlueInl_apply_val (x : Realization K) :
    ((realizationGlueInl K L φ x : Realization (glue K L φ)) : GlueVertex ι Q →₀ ℝ) =
      Finsupp.mapDomain inl x.val := by
  rw [realizationGlueInl, coe_realizationHomeomorphPolyhedronMap_apply_val,
    Function.Embedding.coeFn_mk]

/-- `realizationGlueInl` sends the vertex `v` of `K` to the vertex `inl v` of the glued
complex. -/
@[simp]
theorem realizationGlueInl_vertex (v : ι) :
    (realizationGlueInl K L φ (vertex K v) : Realization (glue K L φ)) =
      vertex (glue K L φ) (inl v) :=
  Subtype.ext <| by
    rw [coe_realizationGlueInl_apply_val, vertex_val, vertex_val, Finsupp.mapDomain_single]

/-- The inverse of `realizationGlueInl` pulls barycentric coordinates back along `inl`. -/
@[simp]
theorem realizationGlueInl_symm_apply_val
    (z : realizationPolyhedron (glue K L φ) (K.toPreAbstractSimplicialComplex.map inl)) :
    ((realizationGlueInl K L φ).symm z).val =
      Finsupp.comapDomain inl (z : Realization (glue K L φ)).val inl_injective.injOn := by
  rw [realizationGlueInl, realizationHomeomorphPolyhedronMap_symm_apply_val]
  simp only [Function.Embedding.coeFn_mk]

/-- `realizationGlueInr` pushes barycentric coordinates forward along `inr φ`. -/
@[simp]
theorem coe_realizationGlueInr_apply_val (y : Realization L) :
    ((realizationGlueInr K L φ y : Realization (glue K L φ)) : GlueVertex ι Q →₀ ℝ) =
      Finsupp.mapDomain (inr φ) y.val := by
  rw [realizationGlueInr, coe_realizationHomeomorphPolyhedronMap_apply_val,
    Function.Embedding.coeFn_mk]

/-- `realizationGlueInr` sends the vertex `w` of `L` to the vertex `inr φ w` of the glued
complex. -/
@[simp]
theorem realizationGlueInr_vertex (w : κ) :
    (realizationGlueInr K L φ (vertex L w) : Realization (glue K L φ)) =
      vertex (glue K L φ) (inr φ w) :=
  Subtype.ext <| by
    rw [coe_realizationGlueInr_apply_val, vertex_val, vertex_val, Finsupp.mapDomain_single]

/-- The inverse of `realizationGlueInr` pulls barycentric coordinates back along `inr φ`. -/
@[simp]
theorem realizationGlueInr_symm_apply_val
    (z : realizationPolyhedron (glue K L φ) (L.toPreAbstractSimplicialComplex.map (inr φ))) :
    ((realizationGlueInr K L φ).symm z).val =
      Finsupp.comapDomain (inr φ) (z : Realization (glue K L φ)).val (inr_injective φ).injOn := by
  rw [realizationGlueInr, realizationHomeomorphPolyhedronMap_symm_apply_val]
  simp only [Function.Embedding.coeFn_mk]

/-- The range of the map from the realization of `K` into the realization of the glued complex
is the polyhedron of the piece `K.map inl`. -/
theorem range_realizationGlueInl :
    range (fun x ↦ (realizationGlueInl K L φ x : Realization (glue K L φ))) =
      realizationPolyhedron (glue K L φ) (K.toPreAbstractSimplicialComplex.map inl) :=
  (realizationGlueInl K L φ).range_coe_subtype

/-- The range of the map from the realization of `L` into the realization of the glued complex
is the polyhedron of the piece `L.map (inr φ)`. -/
theorem range_realizationGlueInr :
    range (fun y ↦ (realizationGlueInr K L φ y : Realization (glue K L φ))) =
      realizationPolyhedron (glue K L φ) (L.toPreAbstractSimplicialComplex.map (inr φ)) :=
  (realizationGlueInr K L φ).range_coe_subtype

/-- The ranges of the maps from the realizations of `K` and `L` onto the two pieces cover the
realization of the glued complex. -/
theorem range_realizationGlueInl_union_range_realizationGlueInr :
    range (fun x ↦ (realizationGlueInl K L φ x : Realization (glue K L φ))) ∪
        range (fun y ↦ (realizationGlueInr K L φ y : Realization (glue K L φ))) = univ := by
  rw [range_realizationGlueInl, range_realizationGlueInr,
    realizationPolyhedron_map_inl_union_map_inr K L φ]

/-- The map from the realization of `K` onto its piece is a closed embedding into the
realization of the glued complex. -/
theorem isClosedEmbedding_realizationGlueInl :
    IsClosedEmbedding (fun x ↦ (realizationGlueInl K L φ x : Realization (glue K L φ))) :=
  (realizationGlueInl K L φ).isClosedEmbedding_coe_subtype (isClosed_realizationPolyhedron _ _)

/-- The map from the realization of `L` onto its piece is a closed embedding into the
realization of the glued complex. -/
theorem isClosedEmbedding_realizationGlueInr :
    IsClosedEmbedding (fun y ↦ (realizationGlueInr K L φ y : Realization (glue K L φ))) :=
  (realizationGlueInr K L φ).isClosedEmbedding_coe_subtype (isClosed_realizationPolyhedron _ _)

variable {K L φ}

/-- The homeomorphisms `realizationGlueInl` and `realizationGlueInr` agree up to `φ`: the point
of `|K|` with barycentric coordinates `w` on the vertices of `P` and the point of `|L|` with the
coordinates `w` pushed forward along `φ` go to the same point of the glued realization. -/
theorem realizationGlueInl_eq_realizationGlueInr {w : P.vertices →₀ ℝ} {x : Realization K}
    {y : Realization L} (hx : x.val = Finsupp.mapDomain Subtype.val w)
    (hy : y.val = Finsupp.mapDomain (fun v ↦ (φ v : κ)) w) :
    (realizationGlueInl K L φ x : Realization (glue K L φ)) = realizationGlueInr K L φ y := by
  refine Subtype.ext ?_
  rw [coe_realizationGlueInl_apply_val, coe_realizationGlueInr_apply_val, hx, hy,
    ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
  exact congrArg (Finsupp.mapDomain · w) (funext fun v ↦ (inr_coe_apply φ v).symm)

/-- Conversely, for `P ≤ K`, `Q ≤ L` and `φ` sending faces of `P` to faces of `Q`, every point of
the polyhedron of the image of `P` in the glued realization is the image of a point of `|K|` with
barycentric coordinates `w` on the vertices of `P` and of the point of `|L|` with the coordinates
`w` pushed forward along `φ`. -/
theorem exists_realizationGlueInl_eq_and_realizationGlueInr_eq
    (hP : P ≤ K.toPreAbstractSimplicialComplex) (hQ : Q ≤ L.toPreAbstractSimplicialComplex)
    (hφ : P.toComplexOnVertices.toPreAbstractSimplicialComplex.map φ ≤
      Q.toComplexOnVertices.toPreAbstractSimplicialComplex)
    {z : Realization (glue K L φ)} (hz : z ∈ realizationPolyhedron (glue K L φ) (P.map inl)) :
    ∃ (w : P.vertices →₀ ℝ) (x : Realization K) (y : Realization L),
      x.val = Finsupp.mapDomain Subtype.val w ∧
        y.val = Finsupp.mapDomain (fun v ↦ (φ v : κ)) w ∧
          (realizationGlueInl K L φ x : Realization (glue K L φ)) = z ∧
            (realizationGlueInr K L φ y : Realization (glue K L φ)) = z := by
  have hzKL := realizationPolyhedron_mono (map_inl_le_map_inl_inf_map_inr φ hP hQ hφ) hz
  rw [realizationPolyhedron_inf] at hzKL
  set x := (realizationGlueInl K L φ).symm ⟨z, hzKL.1⟩
  set y := (realizationGlueInr K L φ).symm ⟨z, hzKL.2⟩
  have hxz : (realizationGlueInl K L φ x : Realization (glue K L φ)) = z := by
    rw [Homeomorph.apply_symm_apply]
  have hyz : (realizationGlueInr K L φ y : Realization (glue K L φ)) = z := by
    rw [Homeomorph.apply_symm_apply]
  -- The coordinates of `x` are supported on the vertices of `P`.
  have hxP : (x.val.support : Set ι) ⊆ range (Subtype.val : P.vertices → ι) := by
    intro u hu
    obtain ⟨τ, hτ, hτz⟩ := mem_map_iff.mp (mem_realizationPolyhedron.mp hz)
    have hu' : inl u ∈ z.val.support := by
      rw [← hxz, coe_realizationGlueInl_apply_val,
        Finsupp.mapDomain_support_of_injective inl_injective]
      exact Finset.mem_image_of_mem _ (Finset.mem_coe.mp hu)
    rw [← hτz, Finset.mem_image] at hu'
    obtain ⟨u', hu', huu'⟩ := hu'
    exact ⟨⟨u, inl_injective huu' ▸ coe_subset_vertices hτ hu'⟩, rfl⟩
  refine ⟨Finsupp.comapDomain Subtype.val x.val Subtype.val_injective.injOn, x, y,
    (Finsupp.mapDomain_comapDomain _ Subtype.val_injective _ hxP).symm, ?_, hxz, hyz⟩
  -- Both sides are sent to the coordinates of `z` by the injective `mapDomain (inr φ)`.
  refine Finsupp.mapDomain_injective (inr_injective φ) ?_
  rw [← coe_realizationGlueInr_apply_val, hyz, ← Finsupp.mapDomain_comp,
    show inr φ ∘ (fun v : P.vertices ↦ (φ v : κ)) = inl ∘ Subtype.val from
      funext fun v ↦ inr_coe_apply φ v,
    Finsupp.mapDomain_comp, Finsupp.mapDomain_comapDomain _ Subtype.val_injective _ hxP,
    ← coe_realizationGlueInl_apply_val, hxz]

/-! ### Gluing continuous maps -/

section Lift

variable {X : Type*} [TopologicalSpace X] (hP : P ≤ K.toPreAbstractSimplicialComplex)
  (hQ : Q ≤ L.toPreAbstractSimplicialComplex)
  (hφ : P.toComplexOnVertices.toPreAbstractSimplicialComplex.map φ ≤
    Q.toComplexOnVertices.toPreAbstractSimplicialComplex)
  (hfull : P.IsFull K.toPreAbstractSimplicialComplex)
  (f : C(Realization K, X)) (g : C(Realization L, X))
  (hfg : ∀ (w : P.vertices →₀ ℝ) (x : Realization K) (y : Realization L),
    x.val = Finsupp.mapDomain Subtype.val w →
      y.val = Finsupp.mapDomain (fun v ↦ (φ v : κ)) w → f x = g y)

include hP hQ hφ hfull hfg in
/-- For `P ≤ K`, `Q ≤ L`, `φ` sending faces of `P` to faces of `Q`, `P` full in `K`, and maps
`f : |K| → X` and `g : |L| → X` that agree up to `φ`, `f` and `g` agree at points of `|K|` and
of `|L|` that go to the same point of the glued realization. -/
theorem apply_eq_apply_of_realizationGlueInl_eq_realizationGlueInr {x : Realization K}
    {y : Realization L}
    (h : (realizationGlueInl K L φ x : Realization (glue K L φ)) = realizationGlueInr K L φ y) :
    f x = g y := by
  have hz : (realizationGlueInl K L φ x : Realization (glue K L φ)) ∈
      realizationPolyhedron (glue K L φ) (P.map inl) := by
    rw [← realizationPolyhedron_map_inl_inter_map_inr φ hP hQ hφ hfull]
    exact ⟨(realizationGlueInl K L φ x).property, h ▸ (realizationGlueInr K L φ y).property⟩
  obtain ⟨w, x', y', hx, hy, hxz, hyz⟩ :=
    exists_realizationGlueInl_eq_and_realizationGlueInr_eq hP hQ hφ hz
  obtain rfl := (isClosedEmbedding_realizationGlueInl K L φ).injective hxz
  obtain rfl := (isClosedEmbedding_realizationGlueInr K L φ).injective (hyz.trans h)
  exact hfg w x' y' hx hy

/-- For `P ≤ K`, `Q ≤ L`, `φ` sending faces of `P` to faces of `Q`, and `P` full in `K`, the
continuous map on the realization of the glued complex glued from continuous maps
`f : |K| → X` and `g : |L| → X` that agree up to `φ`: `f` at the point with barycentric
coordinates `w` on the vertices of `P` is `g` at the point with the coordinates `w` pushed
forward along `φ`. It is `f` on the piece of `K` and `g` on the piece of `L`
(`realizationGlueLift_realizationGlueInl`, `realizationGlueLift_realizationGlueInr`). -/
def realizationGlueLift : C(Realization (glue K L φ), X) :=
  ContinuousMap.glueClosedEmbeddings f g (isClosedEmbedding_realizationGlueInl K L φ)
    (isClosedEmbedding_realizationGlueInr K L φ)
    (range_realizationGlueInl_union_range_realizationGlueInr K L φ)
    fun _ _ ↦ apply_eq_apply_of_realizationGlueInl_eq_realizationGlueInr hP hQ hφ hfull f g hfg

/-- The glued map `realizationGlueLift` is `f` on the piece of `K`. -/
@[simp]
theorem realizationGlueLift_realizationGlueInl (x : Realization K) :
    realizationGlueLift hP hQ hφ hfull f g hfg (realizationGlueInl K L φ x) = f x :=
  ContinuousMap.glueClosedEmbeddings_apply_left _ _ _ _ _ _ x

/-- The glued map `realizationGlueLift` is `g` on the piece of `L`. -/
@[simp]
theorem realizationGlueLift_realizationGlueInr (y : Realization L) :
    realizationGlueLift hP hQ hφ hfull f g hfg (realizationGlueInr K L φ y) = g y :=
  ContinuousMap.glueClosedEmbeddings_apply_right _ _ _ _ _ _ y

/-- The glued map `realizationGlueLift` is the only map on the realization of the glued complex
that is `f` on the piece of `K` and `g` on the piece of `L`. -/
theorem eq_realizationGlueLift {h : Realization (glue K L φ) → X}
    (hhf : ∀ x, h (realizationGlueInl K L φ x) = f x)
    (hhg : ∀ y, h (realizationGlueInr K L φ y) = g y) :
    h = realizationGlueLift hP hQ hφ hfull f g hfg := by
  funext z
  obtain ⟨x, rfl⟩ | ⟨y, rfl⟩ :=
    (range_realizationGlueInl_union_range_realizationGlueInr K L φ).symm ▸ mem_univ z
  · rw [hhf, realizationGlueLift_realizationGlueInl]
  · rw [hhg, realizationGlueLift_realizationGlueInr]

end Lift

end AbstractSimplicialComplex

end

end
