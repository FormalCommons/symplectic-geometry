/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.BoundaryClass
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Orientation.Collar
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Boundary.Orientation
public import TauCeti.Geometry.Manifold.Boundary.Collar.Topological
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Boundary.Suspension
import TauCeti.Geometry.Manifold.Boundary.Collar.Existence
import TauCeti.Geometry.Manifold.Boundary.Interior

/-!
# The homological boundary orientation against the smooth one

Let `S` be a compact manifold modelled on the half-space `𝓡∂ (m + 2)`, oriented by `o`. Its
boundary carries two orientations:

* Tau Ceti's smooth, outward-first orientation `TauCeti.boundaryOrientation o` of
  `(𝓡∂ (m + 2)).boundary S`, read homologically through
  `TauCeti.Manifold.Orientation.toHomologicalOrientation`;
* Tau Ceti's homological boundary orientation `TauCeti.HomologicalOrientation.boundary` of the
  complement `∂S` of the range of the inclusion of the interior, built from the homological
  orientation of the interior (the restriction of `o`, re-modelled on `ℝ^(m + 2)`): its local
  orientation at `z` is the local image of `∂[S, ∂S]`, and its fundamental class is `∂[S, ∂S]`.

This file shows that they differ by the sign `(-1) ^ m`, through the identification of `∂S` with
`(𝓡∂ (m + 2)).boundary S` (`ModelWithCorners.compl_range_subtypeVal_interior`). So they agree on a
surface (`m = 0`).

The proof is local. At a point `z` of `∂S`, take a smooth collar `c`. By
`TauCeti.SmoothCollar.localHomologyRestriction_fundamentalClassRel_eq_collarCrossDepthClass`, the
restriction of `[S, ∂S]` to the local homology at `c.complCollar (z, 1 / 2)` is the image under the
collar of the local cross product `a × [τ]` of the smooth boundary orientation `a` at `z` with the
class of a path `τ` of increasing depth. By
`TauCeti.IsCollar.singularHomologyToLocalHomology_singularHomologyδ_of_eq_collarCrossDepthClass`,
the local image of `∂[S, ∂S]` at `z` is then `(-1) ^ (m + 2) • a = (-1) ^ m • a`.
The comparison of `∂[S, ∂S]` with the fundamental class of the smooth boundary orientation follows,
since a top-dimensional class of the compact manifold `(𝓡∂ (m + 2)).boundary S` is determined by
its local images (`TauCeti.singularHomology_ext_of_singularHomologyToLocalHomology`).

## Main results

* `TauCeti.SmoothCollar.singularHomologyToLocalHomology_boundaryClass`: for any smooth collar of
  `S`, the local image of `∂[S, ∂S]` at `z ∈ ∂S` is `(-1) ^ m` times the local orientation of the
  smooth boundary orientation, carried to `∂S`.
* `TauCeti.SmoothCollar.coe_boundary_apply_eq_neg_one_pow_smul`,
  `TauCeti.Manifold.Orientation.coe_boundary_apply_eq_neg_one_pow_smul`: so the local orientation
  of `HomologicalOrientation.boundary` at `z` is `(-1) ^ m` times that of the smooth boundary
  orientation, given a smooth collar, or on a smooth manifold, where one exists.
* `TauCeti.SmoothCollar.boundaryClass_eq_neg_one_pow_smul_mapFundamentalClass`,
  `TauCeti.Manifold.Orientation.boundaryClass_eq_neg_one_pow_smul_mapFundamentalClass`: the
  boundary class `∂[S, ∂S]` (`TauCeti.HomologicalOrientation.boundaryClass`) is `(-1) ^ m` times
  the image in `∂S` of the fundamental class of the smooth boundary orientation
  (`TauCeti.HomologicalOrientation.mapFundamentalClass`), given a smooth collar, or on a smooth
  manifold.
* `TauCeti.Manifold.Orientation.coe_boundary_apply_eq_of_surface`,
  `TauCeti.Manifold.Orientation.boundaryClass_eq_mapFundamentalClass_of_surface`: on a surface the
  sign is `+1`, stated for the collar of the boundary and the homological orientation of the
  interior that `TauCeti.Manifold.Orientation.boundaryMaslovIndex` uses.

The statements about `HomologicalOrientation.boundary` hold for every charted structure on `∂S`:
a local orientation depends only on the topology, and `HomologicalOrientation.boundary` asks for a
charted structure on `∂S` only to make its value a homological orientation.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 3.3 (local orientations and
  the fundamental class) and Section 3.B (the boundary formula for the cross product).
* [J. M. Lee, *Introduction to Smooth Manifolds*][Lee2013], second edition, Springer GTM 218, 2013,
  Chapter 15 (the outward-first boundary orientation).
-/

public section

noncomputable section

open CategoryTheory Manifold Set Topology unitInterval
open scoped ContDiff

namespace TauCeti.SmoothCollar

open SymplecticGeometry

variable {m : ℕ} {k : WithTop ℕ∞} {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace (m + 1 + 1)) S] [IsManifold (𝓡∂ (m + 1 + 1)) 1 S] [T2Space S]
  [CompactSpace S] (c : SmoothCollar (m + 1) k S)
  (o : Manifold.Orientation (𝓡∂ (m + 1 + 1)) S (Fin (m + 1 + 1)))

include c in
/-- **The local image of `∂[S, ∂S]`.** Let `S` be a compact manifold modelled on `𝓡∂ (m + 2)`,
oriented by `o`, with a `C^k` collar `c`, `k ≠ 0`. Orient the interior by the restriction of `o`,
read homologically, and let `∂S` be the complement of the interior, collared by `hf`. Then at each
`z ∈ ∂S` the image of the boundary class `∂[S, ∂S] ∈ H_{m+1}(∂S)` in the local homology of `∂S`
at `z` is `(-1) ^ m` times the local orientation of the smooth boundary orientation
`boundaryOrientation o` at the corresponding point of `(𝓡∂ (m + 2)).boundary S`, carried to
`∂S`. -/
theorem singularHomologyToLocalHomology_boundaryClass (hk : k ≠ 0)
    (hf : IsCollared (Subtype.val : (𝓡∂ (m + 1 + 1)).boundary S → S))
    (z : ↥((range (Subtype.val : (𝓡∂ (m + 1 + 1)).interior S → S))ᶜ)) :
    singularHomologyToLocalHomology (ModuleCat.of ℤ (ULift.{0} ℤ)) z (m + 1)
        (((o.restrict ((𝓡∂ (m + 1 + 1)).interiorOpens S)).toInterior.toHomologicalOrientation
          finrank_euclideanSpace_fin).boundaryClass finrank_euclideanSpace_fin
          ((𝓡∂ (m + 1 + 1)).isOpen_interior_of_finiteDimensional S).isOpenEmbedding_subtypeVal
          (𝓡∂ (m + 1 + 1)).range_subtypeVal_interior hf) =
      (-1 : ℤ) ^ m • localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ))
        (ContinuousMap.inclusion (𝓡∂ (m + 1 + 1)).compl_range_subtypeVal_interior.symm.subset)
        (S := {Set.inclusion (𝓡∂ (m + 1 + 1)).compl_range_subtypeVal_interior.subset z})
        (T := {z})
        (fun _ hw ↦ Subtype.ext (congrArg Subtype.val (mem_singleton_iff.1 hw) :)) (m + 1)
        ((boundaryOrientation o).toHomologicalOrientation finrank_euclideanSpace_fin
          (Set.inclusion (𝓡∂ (m + 1 + 1)).compl_range_subtypeVal_interior.subset z)).val := by
  -- A path of depths through `1 / 2`, increasing from `1 / 4` to `3 / 4`.
  have hτ (t : I) : 1 / 4 + (t : ℝ) / 2 ∈ Ico (0 : ℝ) 1 := by
    constructor <;> linarith [unitInterval.nonneg t, unitInterval.le_one t]
  let τ : C(I, Ico (0 : ℝ) 1) :=
    { toFun t := ⟨1 / 4 + (t : ℝ) / 2, hτ t⟩
      continuous_toFun := by fun_prop }
  have h₀ : (τ 0 : ℝ) < 1 / 2 := by
    norm_num [τ]
  have h₁ : 1 / 2 < (τ 1 : ℝ) := by
    norm_num [τ]
  rw [HomologicalOrientation.boundaryClass_def,
    IsCollar.singularHomologyToLocalHomology_singularHomologyδ_of_eq_collarCrossDepthClass
      c.isCollar_complCollar z (m + 1) τ h₀ h₁ _ _
      (c.localHomologyRestriction_fundamentalClassRel_eq_collarCrossDepthClass o hk z τ h₀ h₁)]
  simp [pow_succ]

include c in
/-- **The homological boundary orientation against the smooth one.** Let `S` be a compact manifold
modelled on `𝓡∂ (m + 2)`, oriented by `o`, with a `C^k` collar `c`, `k ≠ 0`. Orient the interior
by the restriction of `o`, read homologically, and give the complement `∂S` of the interior Tau
Ceti's homological boundary orientation `HomologicalOrientation.boundary`, for any charted
structure on `∂S` and any collar `hf` of the boundary. Then at each `z ∈ ∂S` its local orientation
is `(-1) ^ m` times the local orientation of the smooth boundary orientation `boundaryOrientation o`
at the corresponding point of `(𝓡∂ (m + 2)).boundary S`, carried to `∂S`. -/
theorem coe_boundary_apply_eq_neg_one_pow_smul {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [ChartedSpace F ↥((range (Subtype.val : (𝓡∂ (m + 1 + 1)).interior S → S))ᶜ)] (hk : k ≠ 0)
    (hf : IsCollared (Subtype.val : (𝓡∂ (m + 1 + 1)).boundary S → S))
    (z : ↥((range (Subtype.val : (𝓡∂ (m + 1 + 1)).interior S → S))ᶜ)) :
    ((((o.restrict ((𝓡∂ (m + 1 + 1)).interiorOpens S)).toInterior.toHomologicalOrientation
        finrank_euclideanSpace_fin).boundary (F := F) finrank_euclideanSpace_fin
        ((𝓡∂ (m + 1 + 1)).isOpen_interior_of_finiteDimensional S).isOpenEmbedding_subtypeVal
        (𝓡∂ (m + 1 + 1)).range_subtypeVal_interior hf rfl) z).val =
      (-1 : ℤ) ^ m • localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ))
        (ContinuousMap.inclusion (𝓡∂ (m + 1 + 1)).compl_range_subtypeVal_interior.symm.subset)
        (S := {Set.inclusion (𝓡∂ (m + 1 + 1)).compl_range_subtypeVal_interior.subset z})
        (T := {z})
        (fun _ hw ↦ Subtype.ext (congrArg Subtype.val (mem_singleton_iff.1 hw) :)) (m + 1)
        ((boundaryOrientation o).toHomologicalOrientation finrank_euclideanSpace_fin
          (Set.inclusion (𝓡∂ (m + 1 + 1)).compl_range_subtypeVal_interior.subset z)).val := by
  rw [HomologicalOrientation.coe_boundary_apply, ← HomologicalOrientation.boundaryClass_def]
  exact c.singularHomologyToLocalHomology_boundaryClass o hk hf z

include c in
/-- **The boundary class against the smooth fundamental class of the boundary.** Let `S` be a
compact manifold modelled on `𝓡∂ (m + 2)`, oriented by `o`, with a `C^k` collar `c`, `k ≠ 0`.
Orient the interior by the restriction of `o`, read homologically, and let `∂S` be the complement
of the interior, collared by `hf`. Then the boundary class `∂[S, ∂S] ∈ H_{m+1}(∂S)` is `(-1) ^ m`
times the image in `∂S` of the fundamental class of `(𝓡∂ (m + 2)).boundary S` for the smooth
boundary orientation `boundaryOrientation o`. -/
theorem boundaryClass_eq_neg_one_pow_smul_mapFundamentalClass (hk : k ≠ 0)
    (hf : IsCollared (Subtype.val : (𝓡∂ (m + 1 + 1)).boundary S → S)) :
    ((o.restrict ((𝓡∂ (m + 1 + 1)).interiorOpens S)).toInterior.toHomologicalOrientation
        finrank_euclideanSpace_fin).boundaryClass finrank_euclideanSpace_fin
        ((𝓡∂ (m + 1 + 1)).isOpen_interior_of_finiteDimensional S).isOpenEmbedding_subtypeVal
        (𝓡∂ (m + 1 + 1)).range_subtypeVal_interior hf =
      (-1 : ℤ) ^ m • ((boundaryOrientation o).toHomologicalOrientation
        finrank_euclideanSpace_fin).mapFundamentalClass finrank_euclideanSpace_fin
        (ContinuousMap.inclusion (𝓡∂ (m + 1 + 1)).compl_range_subtypeVal_interior.symm.subset) := by
  set i := ContinuousMap.inclusion
    ((𝓡∂ (m + 1 + 1)).compl_range_subtypeVal_interior (M := S)).subset
  set j := ContinuousMap.inclusion
    ((𝓡∂ (m + 1 + 1)).compl_range_subtypeVal_interior (M := S)).symm.subset
  set H := (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) (m + 1)).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))
  set oS := (o.restrict ((𝓡∂ (m + 1 + 1)).interiorOpens S)).toInterior.toHomologicalOrientation
    finrank_euclideanSpace_fin
  set oB := (boundaryOrientation o).toHomologicalOrientation finrank_euclideanSpace_fin
  -- The image of the boundary class in `(𝓡∂ (m + 2)).boundary S` is `(-1) ^ m • [∂S]`: compare
  -- the local images at every point.
  have key : (H.map (TopCat.ofHom i)).hom (oS.boundaryClass finrank_euclideanSpace_fin
      ((𝓡∂ (m + 1 + 1)).isOpen_interior_of_finiteDimensional S).isOpenEmbedding_subtypeVal
      (𝓡∂ (m + 1 + 1)).range_subtypeVal_interior hf) =
      (-1 : ℤ) ^ m • oB.fundamentalClass finrank_euclideanSpace_fin := by
    refine singularHomology_ext_of_singularHomologyToLocalHomology (ModuleCat.of ℤ (ULift.{0} ℤ))
      finrank_euclideanSpace_fin (D := univ) (fun y ↦ ⟨y, trivial, Joined.refl y⟩)
      fun y _ ↦ ?_
    rw [map_zsmul, HomologicalOrientation.singularHomologyToLocalHomology_fundamentalClass]
    refine (singularHomologyToLocalHomology_singularHomologyMap _ i (x := j y)
      (fun _ hw ↦ Subtype.ext (congrArg Subtype.val (mem_singleton_iff.1 hw) :)) _).trans ?_
    rw [c.singularHomologyToLocalHomology_boundaryClass o hk hf (j y), map_zsmul]
    congr 1
    -- `i ∘ j` is the identity of `(𝓡∂ (m + 2)).boundary S`.
    have hid := localHomologyMap_comp (ModuleCat.of ℤ (ULift.{0} ℤ)) i
      (fun _ hw ↦ Subtype.ext (congrArg Subtype.val (mem_singleton_iff.1 hw) :))
      (fun _ hw ↦ Subtype.ext (congrArg Subtype.val (mem_singleton_iff.1 hw) :)) (m + 1)
      (j := j) (S := {y}) (T := {j y}) (W := {y})
    rw [localHomologyMap_eq_id (ModuleCat.of ℤ (ULift.{0} ℤ)) (j := i.comp j)
      (ContinuousMap.ext fun _ ↦ rfl)] at hid
    exact (ConcreteCategory.comp_apply _ _ _).symm.trans (ConcreteCategory.congr_hom hid _)
  have hji : (H.map (TopCat.ofHom j)).hom ((H.map (TopCat.ofHom i)).hom
      (oS.boundaryClass finrank_euclideanSpace_fin
        ((𝓡∂ (m + 1 + 1)).isOpen_interior_of_finiteDimensional S).isOpenEmbedding_subtypeVal
        (𝓡∂ (m + 1 + 1)).range_subtypeVal_interior hf)) =
      oS.boundaryClass finrank_euclideanSpace_fin
        ((𝓡∂ (m + 1 + 1)).isOpen_interior_of_finiteDimensional S).isOpenEmbedding_subtypeVal
        (𝓡∂ (m + 1 + 1)).range_subtypeVal_interior hf := by
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
    -- `j ∘ i` is the identity of `∂S`.
    have : TopCat.ofHom i ≫ TopCat.ofHom j = 𝟙 (TopCat.of _) :=
      ConcreteCategory.hom_ext _ _ fun _ ↦ rfl
    rw [this, CategoryTheory.Functor.map_id, ConcreteCategory.id_apply]
  rw [← hji, key, HomologicalOrientation.mapFundamentalClass_def]
  exact map_zsmul _ _ _

end TauCeti.SmoothCollar

namespace TauCeti.Manifold.Orientation

open SymplecticGeometry

variable {m : ℕ} {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace (m + 1 + 1)) S] [IsManifold (𝓡∂ (m + 1 + 1)) ∞ S] [T2Space S]
  [CompactSpace S]

/-- **The homological boundary orientation against the smooth one.** Let `S` be a compact smooth
manifold modelled on `𝓡∂ (m + 2)`, oriented by `o`. Orient the interior by the restriction of `o`,
read homologically, and give the complement `∂S` of the interior Tau Ceti's homological boundary
orientation `HomologicalOrientation.boundary`, for any charted structure on `∂S` and any collar
`hf` of the boundary. Then at each `z ∈ ∂S` its local orientation is `(-1) ^ m` times the local
orientation of the smooth boundary orientation `boundaryOrientation o` at the corresponding point
of `(𝓡∂ (m + 2)).boundary S`, carried to `∂S`. -/
theorem coe_boundary_apply_eq_neg_one_pow_smul {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [ChartedSpace F ↥((range (Subtype.val : (𝓡∂ (m + 1 + 1)).interior S → S))ᶜ)]
    (o : Manifold.Orientation (𝓡∂ (m + 1 + 1)) S (Fin (m + 1 + 1)))
    (hf : IsCollared (Subtype.val : (𝓡∂ (m + 1 + 1)).boundary S → S))
    (z : ↥((range (Subtype.val : (𝓡∂ (m + 1 + 1)).interior S → S))ᶜ)) :
    ((((o.restrict ((𝓡∂ (m + 1 + 1)).interiorOpens S)).toInterior.toHomologicalOrientation
        finrank_euclideanSpace_fin).boundary (F := F) finrank_euclideanSpace_fin
        ((𝓡∂ (m + 1 + 1)).isOpen_interior_of_finiteDimensional S).isOpenEmbedding_subtypeVal
        (𝓡∂ (m + 1 + 1)).range_subtypeVal_interior hf rfl) z).val =
      (-1 : ℤ) ^ m • localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ))
        (ContinuousMap.inclusion (𝓡∂ (m + 1 + 1)).compl_range_subtypeVal_interior.symm.subset)
        (S := {Set.inclusion (𝓡∂ (m + 1 + 1)).compl_range_subtypeVal_interior.subset z})
        (T := {z})
        (fun _ hw ↦ Subtype.ext (congrArg Subtype.val (mem_singleton_iff.1 hw) :)) (m + 1)
        ((boundaryOrientation o).toHomologicalOrientation finrank_euclideanSpace_fin
          (Set.inclusion (𝓡∂ (m + 1 + 1)).compl_range_subtypeVal_interior.subset z)).val := by
  obtain ⟨c⟩ := nonempty_smoothCollar (n := m + 1) (M := S)
  exact c.coe_boundary_apply_eq_neg_one_pow_smul o (by simp) hf z

/-- **The boundary class against the smooth fundamental class of the boundary.** Let `S` be a
compact smooth manifold modelled on `𝓡∂ (m + 2)`, oriented by `o`. Orient the interior by the
restriction of `o`, read homologically, and let `∂S` be the complement of the interior, collared by
`hf`. Then the boundary class `∂[S, ∂S] ∈ H_{m+1}(∂S)` is `(-1) ^ m` times the image in `∂S` of
the fundamental class of `(𝓡∂ (m + 2)).boundary S` for the smooth boundary orientation
`boundaryOrientation o`. -/
theorem boundaryClass_eq_neg_one_pow_smul_mapFundamentalClass
    (o : Manifold.Orientation (𝓡∂ (m + 1 + 1)) S (Fin (m + 1 + 1)))
    (hf : IsCollared (Subtype.val : (𝓡∂ (m + 1 + 1)).boundary S → S)) :
    ((o.restrict ((𝓡∂ (m + 1 + 1)).interiorOpens S)).toInterior.toHomologicalOrientation
        finrank_euclideanSpace_fin).boundaryClass finrank_euclideanSpace_fin
        ((𝓡∂ (m + 1 + 1)).isOpen_interior_of_finiteDimensional S).isOpenEmbedding_subtypeVal
        (𝓡∂ (m + 1 + 1)).range_subtypeVal_interior hf =
      (-1 : ℤ) ^ m • ((boundaryOrientation o).toHomologicalOrientation
        finrank_euclideanSpace_fin).mapFundamentalClass finrank_euclideanSpace_fin
        (ContinuousMap.inclusion (𝓡∂ (m + 1 + 1)).compl_range_subtypeVal_interior.symm.subset) := by
  obtain ⟨c⟩ := nonempty_smoothCollar (n := m + 1) (M := S)
  exact c.boundaryClass_eq_neg_one_pow_smul_mapFundamentalClass o (by simp) hf

/-- **On a surface, the homological boundary orientation is the smooth one.** Let `S` be a compact
smooth surface with boundary, modelled on the half-plane, oriented by `o`. Orient the interior by
the restriction of `o`, read homologically, and the complement `∂S` of the interior by Tau Ceti's
homological boundary orientation `HomologicalOrientation.boundary`, for the collar
`isCollared_subtypeVal_boundary_of_compactSpace` of the boundary, as
`TauCeti.Manifold.Orientation.boundaryMaslovIndex` does, and for any charted structure on `∂S`.
Then at each `z ∈ ∂S` its local orientation is that of the smooth boundary orientation
`boundaryOrientation o` at the corresponding point of `(𝓡∂ 2).boundary S`, carried to `∂S`. -/
theorem coe_boundary_apply_eq_of_surface {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] [CompactSpace S]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [ChartedSpace F ↥((range (Subtype.val : (𝓡∂ 2).interior S → S))ᶜ)]
    (o : Manifold.Orientation (𝓡∂ 2) S (Fin 2))
    (z : ↥((range (Subtype.val : (𝓡∂ 2).interior S → S))ᶜ)) :
    ((((o.restrict ((𝓡∂ 2).interiorOpens S)).toInterior.toHomologicalOrientation
        finrank_euclideanSpace_fin).boundary (F := F) finrank_euclideanSpace_fin
        ((𝓡∂ 2).isOpen_interior_of_finiteDimensional S).isOpenEmbedding_subtypeVal
        (𝓡∂ 2).range_subtypeVal_interior isCollared_subtypeVal_boundary_of_compactSpace rfl)
        z).val =
      localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ))
        (ContinuousMap.inclusion (𝓡∂ 2).compl_range_subtypeVal_interior.symm.subset)
        (S := {Set.inclusion (𝓡∂ 2).compl_range_subtypeVal_interior.subset z})
        (T := {z})
        (fun _ hw ↦ Subtype.ext (congrArg Subtype.val (mem_singleton_iff.1 hw) :)) 1
        ((boundaryOrientation o).toHomologicalOrientation finrank_euclideanSpace_fin
          (Set.inclusion (𝓡∂ 2).compl_range_subtypeVal_interior.subset z)).val :=
  (coe_boundary_apply_eq_neg_one_pow_smul (m := 0) o _ z).trans (one_smul _ _)

/-- **On a surface, the boundary class is the smooth fundamental class of the boundary.** Let `S`
be a compact smooth surface with boundary, modelled on the half-plane, oriented by `o`. Orient the
interior by the restriction of `o`, read homologically, and collar the boundary by
`isCollared_subtypeVal_boundary_of_compactSpace`, as
`TauCeti.Manifold.Orientation.boundaryMaslovIndex` does. Then the boundary class
`∂[S, ∂S] ∈ H₁(∂S)` is the image in `∂S` of the fundamental class of `(𝓡∂ 2).boundary S` for the
smooth boundary orientation `boundaryOrientation o`. -/
theorem boundaryClass_eq_mapFundamentalClass_of_surface {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] [CompactSpace S]
    (o : Manifold.Orientation (𝓡∂ 2) S (Fin 2)) :
    ((o.restrict ((𝓡∂ 2).interiorOpens S)).toInterior.toHomologicalOrientation
        finrank_euclideanSpace_fin).boundaryClass finrank_euclideanSpace_fin
        ((𝓡∂ 2).isOpen_interior_of_finiteDimensional S).isOpenEmbedding_subtypeVal
        (𝓡∂ 2).range_subtypeVal_interior isCollared_subtypeVal_boundary_of_compactSpace =
      ((boundaryOrientation o).toHomologicalOrientation
        finrank_euclideanSpace_fin).mapFundamentalClass finrank_euclideanSpace_fin
        (ContinuousMap.inclusion (𝓡∂ 2).compl_range_subtypeVal_interior.symm.subset) :=
  (boundaryClass_eq_neg_one_pow_smul_mapFundamentalClass (m := 0) o _).trans (one_smul _ _)

end TauCeti.Manifold.Orientation

end
