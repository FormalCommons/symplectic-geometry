/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.Sphere.Equator
public import TauCeti.Analysis.InnerProductSpace.LinearIsometry
public import TauCeti.Geometry.Sphere.LinearIsometry
import SymplecticGeometry.Data.Set.Function

/-!
# The projection onto the equator along a linear isometry

Let `f : E →ₗᵢ[R] F` be a linear isometry of normed spaces taking a unit vector `p` to a unit
vector `q`. The map `f.unitSphereMap` of unit spheres takes the complement of `p` to that of `q`
(`LinearIsometry.mapsTo_unitSphereMap_compl_singleton`), and so the sphere minus `± p` to the
sphere minus `± q` (`LinearIsometry.mapsTo_unitSphereMap_compl_singleton_inter`). When `f` is a
real linear isometry of inner product spaces, on these complements the radial projection onto
the equator of Tau Ceti's `TauCeti.equatorHomotopyEquiv` commutes with `f`: projecting onto the
equator of `p` and then applying the restriction `f.orthogonalComplementSingletonMap` of `f` to
the orthogonal complements is applying `f` and then projecting onto the equator of `q`
(`TauCeti.equatorHomotopyEquiv_comp_restrict_unitSphereMap`).

The proof of the last statement is the computation that Tau Ceti carries out inside the proof of
`TauCeti.reducedSingularHomologySphereSuccIso_hom_naturality`, and the proofs of the first two are
the maps-to statements proved there.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 2.2, the deformation
  retraction of a sphere minus two antipodal points onto the equator.
-/

public section

open Metric

namespace LinearIsometry

variable {R E F : Type*} [Semiring R] [NormedAddCommGroup E] [NormedAddCommGroup F] [Module R E]
  [Module R F]

/-- A linear isometry taking the unit vector `p` to the unit vector `q` maps the unit sphere minus
`p` to the unit sphere minus `q`. -/
lemma mapsTo_unitSphereMap_compl_singleton (f : E →ₗᵢ[R] F) {p : sphere (0 : E) 1}
    {q : sphere (0 : F) 1} (hpq : f p = q) :
    Set.MapsTo f.unitSphereMap ({p}ᶜ : Set (sphere (0 : E) 1)) {q}ᶜ := by
  have hq : f.unitSphereMap p = q := Subtype.ext ((f.coe_unitSphereMap_apply p).trans hpq)
  exact hq ▸ f.isometry_unitSphereMap.injective.mapsTo_compl_singleton p

/-- A linear isometry taking the unit vector `p` to the unit vector `q` maps the unit sphere minus
`p` and `-p` to the unit sphere minus `q` and `-q`. -/
lemma mapsTo_unitSphereMap_compl_singleton_inter (f : E →ₗᵢ[R] F) {p : sphere (0 : E) 1}
    {q : sphere (0 : F) 1} (hpq : f p = q) :
    Set.MapsTo f.unitSphereMap ({p}ᶜ ∩ {-p}ᶜ : Set (sphere (0 : E) 1)) ({q}ᶜ ∩ {-q}ᶜ) :=
  (f.mapsTo_unitSphereMap_compl_singleton hpq).inter_inter
    (f.mapsTo_unitSphereMap_compl_singleton (by simp [hpq]))

end LinearIsometry

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F]
  [InnerProductSpace ℝ F]

/-- The projection onto the equator commutes with a linear isometry `f` taking the pole `p` to the
pole `q`: on the complement of `± p`, the restriction of `f` followed by the projection onto the
equator of `q` is the projection onto the equator of `p` followed by the restriction
`f.orthogonalComplementSingletonMap` of `f` to the orthogonal complements of the poles. -/
lemma equatorHomotopyEquiv_comp_restrict_unitSphereMap (f : E →ₗᵢ[ℝ] F) {p : sphere (0 : E) 1}
    {q : sphere (0 : F) 1} (hpq : f p = q) :
    (equatorHomotopyEquiv q).toFun.comp
        ⟨(f.mapsTo_unitSphereMap_compl_singleton_inter hpq).restrict,
          f.continuous_unitSphereMap.restrict (f.mapsTo_unitSphereMap_compl_singleton_inter hpq)⟩ =
      (⟨(f.orthogonalComplementSingletonMap hpq).unitSphereMap,
          (f.orthogonalComplementSingletonMap hpq).continuous_unitSphereMap⟩ :
          C(sphere (0 : (ℝ ∙ (p : E))ᗮ) 1, sphere (0 : (ℝ ∙ (q : F))ᗮ) 1)).comp
        (equatorHomotopyEquiv p).toFun := by
  ext x
  -- The orthogonal projection away from a unit vector, and normalization, commute with `f`.
  simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, coe_equatorHomotopyEquiv_apply,
    NormedSpace.normalize, ← hpq, Set.MapsTo.val_restrict_apply,
    LinearIsometry.coe_unitSphereMap_apply, Submodule.starProjection_orthogonal_val,
    Submodule.starProjection_singleton, LinearIsometry.inner_map_map, LinearIsometry.norm_map,
    norm_eq_of_mem_sphere, one_pow, RCLike.ofReal_real_eq_id, id_eq, div_one,
    LinearIsometry.coe_orthogonalComplementSingletonMap_apply, map_smul, map_sub]
  rw [← f.map_smul, ← f.map_sub, f.norm_map]

end TauCeti
