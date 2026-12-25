/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Glue
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Realization.Support
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Relabel.Basic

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
continuous map on the realization of the glued complex, by the gluing of continuous maps along a
cover by two closed sets (Mathlib's `ContinuousOn.union_of_isClosed`). Fullness of `P` cannot be
dropped there: glue two edges along their endpoints, with no edge in `P` or `Q`; both pieces are
then the edge on the two glued vertices, and maps that agree only at its endpoints do not glue.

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
* `AbstractSimplicialComplex.realizationGlueInl_eq_realizationGlueInr`: the two homeomorphisms
  agree up to `φ`.
* `AbstractSimplicialComplex.realizationGlueLift_realizationGlueInl`,
  `AbstractSimplicialComplex.realizationGlueLift_realizationGlueInr`,
  `AbstractSimplicialComplex.eq_realizationGlueLift`: the glued map restricts to the given maps
  on the two pieces, and is the only map that does.

## Implementation notes

`realizationGlueInl` and `realizationGlueInr` are Tau Ceti's
`PreAbstractSimplicialComplex.realizationRelabelingHomeomorph` for the injective maps `inl` and
`inr φ` of vertices, as in `PreAbstractSimplicialComplex.realizationHomeomorphPolyhedron`.

## References

* [C. P. Rourke, B. J. Sanderson,
  *Introduction to Piecewise-Linear Topology*][RourkeSanderson1972], Chapters 1–2
-/

public section

noncomputable section

open Set PreAbstractSimplicialComplex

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
    (hfull : ∀ τ ∈ K, (τ : Set ι) ⊆ P.vertices → τ ∈ P) :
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
  (K.toPreAbstractSimplicialComplex.realizationRelabelingHomeomorph ⟨inl, inl_injective⟩
    (R := K.toPreAbstractSimplicialComplex.map inl) rfl rfl
    (map_inl_le_glue K L φ)).trans (Homeomorph.setCongr
      (realizationPolyhedron_def (glue K L φ) (K.toPreAbstractSimplicialComplex.map inl)).symm)

/-- The homeomorphism from the realization of `L` onto the polyhedron of the piece
`L.map (inr φ)` in the realization of the glued complex. It pushes barycentric coordinates
forward along `inr φ` (`AbstractSimplicialComplex.coe_realizationGlueInr_apply_val`). -/
def realizationGlueInr :
    Realization L ≃ₜ
      realizationPolyhedron (glue K L φ) (L.toPreAbstractSimplicialComplex.map (inr φ)) :=
  (L.toPreAbstractSimplicialComplex.realizationRelabelingHomeomorph ⟨inr φ, inr_injective φ⟩
    (R := L.toPreAbstractSimplicialComplex.map (inr φ)) rfl
    rfl (map_inr_le_glue K L φ)).trans
    (Homeomorph.setCongr
      (realizationPolyhedron_def (glue K L φ) (L.toPreAbstractSimplicialComplex.map (inr φ))).symm)

/-- `realizationGlueInl` pushes barycentric coordinates forward along `inl`. -/
@[simp]
theorem coe_realizationGlueInl_apply_val (x : Realization K) :
    ((realizationGlueInl K L φ x : Realization (glue K L φ)) : GlueVertex ι Q →₀ ℝ) =
      Finsupp.mapDomain inl x.val := by
  rw [realizationGlueInl, Homeomorph.trans_apply, Homeomorph.setCongr_apply]
  exact K.toPreAbstractSimplicialComplex.realizationRelabelingHomeomorph_val _ rfl rfl _ x

/-- The inverse of `realizationGlueInl` pulls barycentric coordinates back along `inl`. -/
@[simp]
theorem realizationGlueInl_symm_apply_val
    (z : realizationPolyhedron (glue K L φ) (K.toPreAbstractSimplicialComplex.map inl)) :
    ((realizationGlueInl K L φ).symm z).val =
      Finsupp.comapDomain inl (z : Realization (glue K L φ)).val inl_injective.injOn := by
  rw [realizationGlueInl, Homeomorph.symm_trans_apply, Homeomorph.setCongr_symm_apply]
  exact K.toPreAbstractSimplicialComplex.realizationRelabelingHomeomorph_symm_val _ rfl rfl _ _

/-- `realizationGlueInr` pushes barycentric coordinates forward along `inr φ`. -/
@[simp]
theorem coe_realizationGlueInr_apply_val (y : Realization L) :
    ((realizationGlueInr K L φ y : Realization (glue K L φ)) : GlueVertex ι Q →₀ ℝ) =
      Finsupp.mapDomain (inr φ) y.val := by
  rw [realizationGlueInr, Homeomorph.trans_apply, Homeomorph.setCongr_apply]
  exact L.toPreAbstractSimplicialComplex.realizationRelabelingHomeomorph_val _ rfl rfl _ y

/-- The inverse of `realizationGlueInr` pulls barycentric coordinates back along `inr φ`. -/
@[simp]
theorem realizationGlueInr_symm_apply_val
    (z : realizationPolyhedron (glue K L φ) (L.toPreAbstractSimplicialComplex.map (inr φ))) :
    ((realizationGlueInr K L φ).symm z).val =
      Finsupp.comapDomain (inr φ) (z : Realization (glue K L φ)).val (inr_injective φ).injOn := by
  rw [realizationGlueInr, Homeomorph.symm_trans_apply, Homeomorph.setCongr_symm_apply]
  exact L.toPreAbstractSimplicialComplex.realizationRelabelingHomeomorph_symm_val _ rfl rfl _ _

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
  (hfull : ∀ τ ∈ K, (τ : Set ι) ⊆ P.vertices → τ ∈ P)
  (f : C(Realization K, X)) (g : C(Realization L, X))
  (hfg : ∀ (w : P.vertices →₀ ℝ) (x : Realization K) (y : Realization L),
    x.val = Finsupp.mapDomain Subtype.val w →
      y.val = Finsupp.mapDomain (fun v ↦ (φ v : κ)) w → f x = g y)

include hP hQ hφ hfull hfg in
/-- For `P ≤ K`, `Q ≤ L`, `φ` sending faces of `P` to faces of `Q`, `P` full in `K`, and maps
`f : |K| → X` and `g : |L| → X` that agree up to `φ`, `f` and `g` agree at the preimages in `|K|`
and in `|L|` of a point that lies in both pieces of the glued realization. -/
theorem apply_realizationGlueInl_symm_eq_apply_realizationGlueInr_symm
    {z : Realization (glue K L φ)}
    (hzK : z ∈ realizationPolyhedron (glue K L φ) (K.toPreAbstractSimplicialComplex.map inl))
    (hzL : z ∈ realizationPolyhedron (glue K L φ) (L.toPreAbstractSimplicialComplex.map (inr φ))) :
    f ((realizationGlueInl K L φ).symm ⟨z, hzK⟩) =
      g ((realizationGlueInr K L φ).symm ⟨z, hzL⟩) := by
  have hz : z ∈ realizationPolyhedron (glue K L φ) (P.map inl) := by
    rw [← realizationPolyhedron_map_inl_inter_map_inr φ hP hQ hφ hfull]
    exact ⟨hzK, hzL⟩
  obtain ⟨w, x, y, hx, hy, hxz, hyz⟩ :=
    exists_realizationGlueInl_eq_and_realizationGlueInr_eq hP hQ hφ hz
  have hx' : (realizationGlueInl K L φ).symm ⟨z, hzK⟩ = x :=
    (realizationGlueInl K L φ).symm_apply_eq.mpr (Subtype.ext hxz.symm)
  have hy' : (realizationGlueInr K L φ).symm ⟨z, hzL⟩ = y :=
    (realizationGlueInr K L φ).symm_apply_eq.mpr (Subtype.ext hyz.symm)
  rw [hx', hy']
  exact hfg w x y hx hy

open scoped Classical in
/-- For `P ≤ K`, `Q ≤ L`, `φ` sending faces of `P` to faces of `Q`, and `P` full in `K`, the
continuous map on the realization of the glued complex glued from continuous maps
`f : |K| → X` and `g : |L| → X` that agree up to `φ`: `f` at the point with barycentric
coordinates `w` on the vertices of `P` is `g` at the point with the coordinates `w` pushed
forward along `φ`. It is `f` on the piece of `K` and `g` on the piece of `L`
(`realizationGlueLift_realizationGlueInl`, `realizationGlueLift_realizationGlueInr`). -/
def realizationGlueLift : C(Realization (glue K L φ), X) where
  toFun z :=
    if hz : z ∈ realizationPolyhedron (glue K L φ) (K.toPreAbstractSimplicialComplex.map inl) then
      f ((realizationGlueInl K L φ).symm ⟨z, hz⟩)
    else
      g ((realizationGlueInr K L φ).symm ⟨z,
        ((realizationPolyhedron_map_inl_union_map_inr K L φ).ge (mem_univ z)).resolve_left hz⟩)
  continuous_toFun := by
    refine continuousOn_univ.mp <| (ContinuousOn.union_of_isClosed ?_ ?_
      (isClosed_realizationPolyhedron _ _) (isClosed_realizationPolyhedron _ _)).mono
      (realizationPolyhedron_map_inl_union_map_inr K L φ).ge
    · rw [continuousOn_iff_continuous_domRestrict]
      refine (f.continuous.comp (realizationGlueInl K L φ).symm.continuous).congr fun z ↦ ?_
      simp only [Function.comp_apply, domRestrict_apply, dite_eq_left z.property]
    · rw [continuousOn_iff_continuous_domRestrict]
      refine (g.continuous.comp (realizationGlueInr K L φ).symm.continuous).congr fun z ↦ ?_
      simp only [Function.comp_apply, domRestrict_apply]
      split_ifs with hz
      · exact (apply_realizationGlueInl_symm_eq_apply_realizationGlueInr_symm hP hQ hφ hfull f g
          hfg hz z.property).symm
      · rfl

/-- The glued map `realizationGlueLift` is `f` on the piece of `K`. -/
@[simp]
theorem realizationGlueLift_realizationGlueInl (x : Realization K) :
    realizationGlueLift hP hQ hφ hfull f g hfg (realizationGlueInl K L φ x) = f x := by
  rw [realizationGlueLift, ContinuousMap.coe_mk, dite_eq_left (realizationGlueInl K L φ x).property,
    Subtype.coe_eta, Homeomorph.symm_apply_apply]

/-- The glued map `realizationGlueLift` is `g` on the piece of `L`. -/
@[simp]
theorem realizationGlueLift_realizationGlueInr (y : Realization L) :
    realizationGlueLift hP hQ hφ hfull f g hfg (realizationGlueInr K L φ y) = g y := by
  rw [realizationGlueLift, ContinuousMap.coe_mk]
  split_ifs with hy
  · rw [apply_realizationGlueInl_symm_eq_apply_realizationGlueInr_symm hP hQ hφ hfull f g hfg
      hy
      (realizationGlueInr K L φ y).property, Subtype.coe_eta, Homeomorph.symm_apply_apply]
  · rw [Subtype.coe_eta, Homeomorph.symm_apply_apply]

/-- The glued map `realizationGlueLift` is the only map on the realization of the glued complex
that is `f` on the piece of `K` and `g` on the piece of `L`. -/
theorem eq_realizationGlueLift {h : Realization (glue K L φ) → X}
    (hhf : ∀ x, h (realizationGlueInl K L φ x) = f x)
    (hhg : ∀ y, h (realizationGlueInr K L φ y) = g y) :
    h = realizationGlueLift hP hQ hφ hfull f g hfg := by
  funext z
  obtain hz | hz := (realizationPolyhedron_map_inl_union_map_inr K L φ).ge (mem_univ z)
  · obtain ⟨x, hx⟩ := (realizationGlueInl K L φ).surjective ⟨z, hz⟩
    obtain rfl := congrArg Subtype.val hx
    rw [hhf, realizationGlueLift_realizationGlueInl]
  · obtain ⟨y, hy⟩ := (realizationGlueInr K L φ).surjective ⟨z, hz⟩
    obtain rfl := congrArg Subtype.val hy
    rw [hhg, realizationGlueLift_realizationGlueInr]

end Lift

end AbstractSimplicialComplex

end

end
