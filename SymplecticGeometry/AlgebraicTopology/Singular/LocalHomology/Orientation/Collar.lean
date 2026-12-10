/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Boundary.Collar.Orientation
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Prod.Smooth
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Orientation.HalfLine
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Orientation.Smooth

/-!
# Local orientations along a smooth collar

Let `S` be a manifold modelled on the half-space `𝓡∂ (m + 2)`, so of dimension at least two,
oriented by `o`, and let `c : ∂S × [0, 1) → S` be a smooth collar (`TauCeti.SmoothCollar`).
Tau Ceti's homological orientations need a boundaryless model, so the interior of `S` is oriented
by the restriction of `o` to the charted interior, re-modelled on `ℝ^(m + 2)`:
`(o.restrict ((𝓡∂ (m + 2)).interiorOpens S)).toInterior`. For a surface (`m = 0`) this is an
orientation of the kind that `TauCeti.Manifold.Orientation.boundaryMaslovIndex` takes. The
boundary carries Tau Ceti's outward-first orientation `TauCeti.boundaryOrientation o`, and the
interior `(0, 1)` of the depth interval the restriction of its standard orientation.

This file reads the local orientation of the interior of `S` at a point `c (y, t)` of positive
depth as a local cross product (`TauCeti.localHomologyCross`) of the local orientation of the
boundary at `y` with a generator of the local homology of the depth interval at `t`.

* On the boundaryless models, through the collar on positive depth `c.interiorMap`: the image of
  the cross product of the local orientations of `boundaryOrientation o` at `y` and of the depth
  interval at `t` is **minus** the local orientation of the interior at `c (y, t)`. The sign is the
  collar sign `(-1) ^ (m + 2)` (`TauCeti.SmoothCollar.orientationSign_interiorMap`) times the
  Koszul sign `(-1) ^ (m + 1)` between the smooth product orientation and the product of
  homological orientations
  (`TauCeti.Manifold.Orientation.coe_prod_toHomologicalOrientation_apply`). By this library's
  `EuclideanHalfSpace.toHomologicalOrientation_apply_eq_localOrientationOfCoordinate`,
  the generator used for the depth interval is Tau Ceti's local orientation of the depth
  coordinate.
* In `S` itself, through the collar `c`: the image of the cross product of the local orientation
  of the boundary at `y` with the class of a path of increasing depth through `t` **is** the local
  orientation of the interior at `c (y, t)`, read in `S` through the inclusion of the interior. The
  path class is minus the local orientation of the depth interval
  (`EuclideanHalfSpace.coe_localOrientationEquiv_toHomologicalOrientation_eq_neg_pathPairHom`),
  which cancels the sign above.

## Main results

* `TauCeti.SmoothCollar.localHomologyMap_interiorMap_localHomologyCross_toHomologicalOrientation`:
  the formula on the boundaryless models, with sign `-1`.
* `TauCeti.SmoothCollar.localHomologyMap_localHomologyCross_pathPairHom`: the formula in `S` for
  the class of a path of increasing depth, with sign `+1`.

## References

* A. Hatcher, *Algebraic Topology*, Section 3.3 (local orientations) and Section 3.B (the cross
  product).
* J. M. Lee, *Introduction to Smooth Manifolds*, second edition, Springer GTM 218, 2013,
  Chapter 15 (product and boundary orientations).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory Manifold Module Topology unitInterval

namespace TauCeti.SmoothCollar

open TauCeti.EuclideanHalfSpace SymplecticGeometry.EuclideanHalfSpace Manifold.Orientation

variable {m : ℕ} {k : WithTop ℕ∞} {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace (m + 1 + 1)) S] [IsManifold (𝓡∂ (m + 1 + 1)) 1 S] [T2Space S]
  (c : SmoothCollar (m + 1) k S) (o : Manifold.Orientation (𝓡∂ (m + 1 + 1)) S (Fin (m + 1 + 1)))

/-- **Local orientations along a collar, on the boundaryless models.** Let `c` be a `C^k` collar,
`k ≠ 0`, of a manifold `S` modelled on `𝓡∂ (m + 2)` and oriented by `o`. Orient the boundary by
`boundaryOrientation o`, the interior of the depth interval `[0, 1)` and the interior of `S` by the
restrictions of the standard orientation of `[0, 1)` and of `o`. Then, at a boundary point `y` and
a positive depth `t`, the collar on positive depth carries the local cross product of the local
orientations of the boundary at `y` and of the depth interval at `t` to minus the local orientation
of the interior of `S` at `c (y, t)`. -/
theorem localHomologyMap_interiorMap_localHomologyCross_toHomologicalOrientation (hk : k ≠ 0)
    (y : (𝓡∂ (m + 1 + 1)).boundary S) (t : (𝓡∂ 1).interior (normalIioOpens 1)) :
    localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) c.interiorMap
        (fun _ hq ↦ by rw [c.isOpenEmbedding_interiorMap.injective hq]; exact ⟨rfl, rfl⟩)
        (m + 1 + 1)
      (localHomologyCross {y} {t} (m + 1) 1
        (((boundaryOrientation o).toHomologicalOrientation finrank_euclideanSpace_fin y).val ⊗ₜ
          (((normalIioOpensOrientation 1).restrict
            ((𝓡∂ 1).interiorOpens (normalIioOpens 1))).toInterior.toHomologicalOrientation
              finrank_euclideanSpace_fin t).val)) =
      -((o.restrict ((𝓡∂ (m + 1 + 1)).interiorOpens S)).toInterior.toHomologicalOrientation
          finrank_euclideanSpace_fin (c.interiorMap (y, t))).val := by
  set oB := boundaryOrientation o
  set oI := ((normalIioOpensOrientation 1).restrict
    ((𝓡∂ 1).interiorOpens (normalIioOpens 1))).toInterior
  set oS := (o.restrict ((𝓡∂ (m + 1 + 1)).interiorOpens S)).toInterior
  -- The collar sign `(-1) ^ (m + 2)` and the Koszul sign `(-1) ^ (m + 1)` multiply to `-1`.
  have hsign := c.orientationSign_interiorMap o hk (y, t)
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin (m + 1)) × EuclideanSpace ℝ (Fin 1))
      ((𝓡∂ (m + 1 + 1)).boundary S × (𝓡∂ 1).interior (normalIioOpens 1)) :=
    prodChartedSpace _ _ _ _
  have hinv : (mfderiv ((𝓡 (m + 1)).prod (𝓡 1)) (𝓡 (m + 1 + 1)) c.interiorMap
      (y, t)).IsInvertible := by
    by_contra h
    rw [orientationSign_of_not_isInvertible h] at hsign
    exact pow_ne_zero _ (by norm_num) hsign.symm
  have hfx : c.interiorMap ⁻¹' {c.interiorMap (y, t)} ⊆ {(y, t)} :=
    fun p hp ↦ c.isOpenEmbedding_interiorMap.injective hp
  have h1 := localHomologyMap_toHomologicalOrientation_eq_orientationSign_smul (o := oB.prod oI)
    (o' := oS) (by simp) finrank_euclideanSpace_fin c.interiorMap hfx hinv
  have h2 := coe_prod_toHomologicalOrientation_apply finrank_euclideanSpace_fin
    finrank_euclideanSpace_fin oB oI (y, t)
  simp only [HomologicalOrientation.coe_prod_apply] at h2
  calc _ = localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) c.interiorMap hfx (m + 1 + 1)
        (localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ)) Set.singleton_prod_singleton.ge
          (m + 1 + 1) (localHomologyCross {y} {t} (m + 1) 1
            ((oB.toHomologicalOrientation finrank_euclideanSpace_fin y).val ⊗ₜ
              (oI.toHomologicalOrientation finrank_euclideanSpace_fin t).val))) := by
        symm
        rw [← ConcreteCategory.comp_apply, localHomologyRestriction_comp_localHomologyMap]
    _ = localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) c.interiorMap hfx (m + 1 + 1)
        ((-1 : ℤ) ^ ((m + 1) * (0 + 1)) •
          ((oB.prod oI).toHomologicalOrientation (by simp) (y, t)).val) := by
        rw [← h2]
    _ = _ := by
        rw [map_zsmul, h1, hsign, smul_smul, ← pow_add]
        rw [show (m + 1) * (0 + 1) + (m + 1 + 1) = 2 * (m + 1) + 1 by ring, pow_succ, pow_mul,
          neg_one_sq, one_pow, one_mul]
        exact neg_one_zsmul _

/-- **Local orientations along a collar, on paths.** Let `c` be a `C^k` collar, `k ≠ 0`, of a
manifold `S` modelled on `𝓡∂ (m + 2)` and oriented by `o`, and orient the boundary by
`boundaryOrientation o` and the interior of `S` by the restriction of `o`. Let `y` be a boundary
point, `t` a positive depth and `τ` a path of `[0, 1)` whose depth starts below `t` and ends above
it. Then the collar carries the local cross product of the local orientation of the boundary at
`y` with the class of `τ` in `H₁([0, 1), [0, 1) ∖ {t})` to the local orientation of the interior
at `c (y, t)`, read in the local homology of `S` through the inclusion of the interior. -/
theorem localHomologyMap_localHomologyCross_pathPairHom (hk : k ≠ 0)
    (y : (𝓡∂ (m + 1 + 1)).boundary S) (t : (𝓡∂ 1).interior (normalIioOpens 1))
    (τ : C(I, normalIioOpens 1))
    (h₀ : (τ 0 : EuclideanHalfSpace 1).val 0 <
      ((t : normalIioOpens 1) : EuclideanHalfSpace 1).val 0)
    (h₁ : ((t : normalIioOpens 1) : EuclideanHalfSpace 1).val 0 <
      (τ 1 : EuclideanHalfSpace 1).val 0) :
    localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) ⟨c, c.continuous⟩
        (T := {c (y, (t : normalIioOpens 1))})
        (fun _ hq ↦ by rw [c.isOpenEmbedding.injective hq]; exact ⟨rfl, rfl⟩) (m + 1 + 1)
      (localHomologyCross {y} {(t : normalIioOpens 1)} (m + 1) 1
        (((boundaryOrientation o).toHomologicalOrientation finrank_euclideanSpace_fin y).val ⊗ₜ
          (cubeRelClass (ModuleCat.of ℤ (ULift.{0} ℤ)) ≫ TopPair.singularHomologyMap
            (pathPairHom (X := TopCat.of (normalIioOpens 1)) (B := {(t : normalIioOpens 1)}ᶜ) τ
              (fun h ↦ h₀.ne (congrArg (fun s : normalIioOpens 1 ↦
                (s : EuclideanHalfSpace 1).val 0) h))
              (fun h ↦ h₁.ne' (congrArg (fun s : normalIioOpens 1 ↦
                (s : EuclideanHalfSpace 1).val 0) h))) _ 1).hom (ULift.up 1))) =
      localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) ⟨Subtype.val, continuous_subtypeVal⟩
        (fun _ hq ↦ Subtype.ext ((Set.mem_singleton_iff.1 hq).trans
          (c.coe_interiorMap_apply (y, t)).symm)) (m + 1 + 1)
        ((o.restrict ((𝓡∂ (m + 1 + 1)).interiorOpens S)).toInterior.toHomologicalOrientation
          finrank_euclideanSpace_fin (c.interiorMap (y, t))).val := by
  -- Read in `[0, 1)`, the local orientation of the depth interval at `t` is minus the path class.
  have hI := coe_localOrientationEquiv_toHomologicalOrientation_eq_neg_pathPairHom t τ h₀ h₁
  rw [Topology.IsOpenEmbedding.coe_localOrientationEquiv,
    localHomologyIsoOfIsOpenEmbedding_hom] at hI
  rw [neg_eq_iff_eq_neg.mp hI.symm, TensorProduct.tmul_neg, _root_.map_neg, _root_.map_neg]
  set j : C((𝓡∂ 1).interior (normalIioOpens 1), normalIioOpens 1) :=
    ⟨Subtype.val, continuous_subtypeVal⟩
  have hj : j ⁻¹' {(t : normalIioOpens 1)} ⊆ {t} := fun s hs ↦ Subtype.ext hs
  have hid : ContinuousMap.id ((𝓡∂ (m + 1 + 1)).boundary S) ⁻¹' {y} ⊆ {y} := subset_rfl
  -- Naturality of the local cross product for `id × j`.
  have hnat := ConcreteCategory.congr_hom
    (localHomologyCross_comp_localHomologyMap (ContinuousMap.id _) j hid hj (m + 1) 1)
    (((boundaryOrientation o).toHomologicalOrientation finrank_euclideanSpace_fin y).val ⊗ₜ
      (((normalIioOpensOrientation 1).restrict
        ((𝓡∂ 1).interiorOpens (normalIioOpens 1))).toInterior.toHomologicalOrientation
          finrank_euclideanSpace_fin t).val)
  rw [localHomologyMap_eq_id (ModuleCat.of ℤ (ULift.{0} ℤ)) rfl hid] at hnat
  simp only [ConcreteCategory.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul,
    ModuleCat.hom_id, LinearMap.id_coe, id_eq] at hnat
  have hcomp : (⟨c, c.continuous⟩ : C(_, S)).comp ((ContinuousMap.id _).prodMap j) =
      (⟨Subtype.val, continuous_subtypeVal⟩ : C((𝓡∂ (m + 1 + 1)).interior S, S)).comp
        c.interiorMap :=
    ContinuousMap.ext fun p ↦ (c.coe_interiorMap_apply p).symm
  rw [← hnat, ← ConcreteCategory.comp_apply]
  -- `hnat` comes from Tau Ceti's naturality lemma, and its terms agree with the goal's only up
  -- to unfolding, which `rw` does not do.
  erw [localHomologyMap_comp]
  rw [localHomologyMap_congr _ hcomp]
  refine (congrArg Neg.neg (ConcreteCategory.congr_hom (localHomologyMap_comp
    (ModuleCat.of ℤ (ULift.{0} ℤ)) c.interiorMap ⟨Subtype.val, continuous_subtypeVal⟩
    (T := {c.interiorMap (y, t)})
    (fun _ hq ↦ by rw [c.isOpenEmbedding_interiorMap.injective hq]; exact ⟨rfl, rfl⟩)
    (fun _ hq ↦ Subtype.ext ((Set.mem_singleton_iff.1 hq).trans
      (c.coe_interiorMap_apply (y, t)).symm)) (m + 1 + 1)) _).symm).trans ?_
  rw [ConcreteCategory.comp_apply,
    c.localHomologyMap_interiorMap_localHomologyCross_toHomologicalOrientation o hk y t,
    _root_.map_neg, neg_neg]


end TauCeti.SmoothCollar

end
