/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Boundary.Collar.Orientation
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Orientation.Cross.Basic
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Boundary.FundamentalClass
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Prod.Smooth
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Orientation.HalfLine
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Orientation.Smooth
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Path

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
* For the relative fundamental class, when `S` is compact: Tau Ceti's results on `[S, ∂S]`
  (`TauCeti.HomologicalOrientation.fundamentalClassRel`) and the collar suspension of
  `Boundary/Suspension.lean` take the boundary as the complement `∂S` of the range of the
  inclusion of the interior, with a collar whose depths lie in the real interval `[0, 1)`, here
  `c.complCollar`. The restriction of `[S, ∂S]` to the local homology at
  `c.complCollar (z, 1 / 2)` is the local orientation of the interior there
  (`TauCeti.HomologicalOrientation.localHomologyRestriction_fundamentalClassRel`), and the second
  formula above, carried along the identification of `∂S` with `(𝓡∂ (m + 2)).boundary S` and
  along `homeomorphNormalIioOpens` by naturality of the local cross product
  (`SymplecticGeometry.localHomologyMap_tensorHom_localHomologyMap_localHomologyCrossAt`) and of
  path classes (`TauCeti.singularHomologyMap_pathPairHom_localHomologyMap`), writes it as the image
  under `c.complCollar` of the local cross product `a × [τ]`
  (`SymplecticGeometry.localHomologyCrossAt`) of the boundary orientation `a` at `z` with the class
  of a path `τ` of increasing depth through `1 / 2`. This is the hypothesis of
  `TauCeti.IsCollar.localHomologySuccIso_hom_collarCrossDepthClass` for `[S, ∂S]`.

## Main results

* `TauCeti.SmoothCollar.localHomologyMap_interiorMap_localHomologyCross_toHomologicalOrientation`:
  the formula on the boundaryless models, with sign `-1`.
* `TauCeti.SmoothCollar.localHomologyMap_localHomologyCross_pathPairHom`: the formula in `S` for
  the class of a path of increasing depth, with sign `+1`.
* `TauCeti.SmoothCollar.singularHomologyMap_complCollar_localHomologyCrossAt`: the image under
  `c.complCollar` of a local cross product with the depth direction, as an image under `c`.
* `TauCeti.SmoothCollar.localHomologyRestriction_fundamentalClassRel_eq_localHomologyCrossAt`: the
  restriction of `[S, ∂S]` to the local homology at `c.complCollar (z, 1 / 2)` is the image under
  `c.complCollar` of `a × [τ]`.

## References

* A. Hatcher, *Algebraic Topology*, Section 3.3 (local orientations) and Section 3.B (the cross
  product).
* J. M. Lee, *Introduction to Smooth Manifolds*, second edition, Springer GTM 218, 2013,
  Chapter 15 (product and boundary orientations).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory Manifold Module Set Topology unitInterval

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
          TopPair.singularHomologyMap
            (pathPairHom (X := TopCat.of (normalIioOpens 1)) (B := {(t : normalIioOpens 1)}ᶜ) τ
              (fun h ↦ h₀.ne (congrArg (fun s : normalIioOpens 1 ↦
                (s : EuclideanHalfSpace 1).val 0) h))
              (fun h ↦ h₁.ne' (congrArg (fun s : normalIioOpens 1 ↦
                (s : EuclideanHalfSpace 1).val 0) h)))
            (ModuleCat.of ℤ (ULift.{0} ℤ)) 1
            (cubeRelClass (ModuleCat.of ℤ (ULift.{0} ℤ)) 1))) =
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


omit [IsManifold (𝓡∂ (m + 1 + 1)) 1 S] [T2Space S] in
open SymplecticGeometry in
/-- **The collar of the complement on a local cross product with the depth direction.** Read the
boundary of `S` as the complement `∂S` of the range of the inclusion of the interior, with the
collar `c.complCollar : ∂S × [0, 1) → S`. Let `z ∈ ∂S`, let `y` be `z` as a point of
`(𝓡∂ (m + 2)).boundary S`, `b` a local homology class of the boundary at `y`, and `τ` a path of
depths in `[0, 1)` with `τ 0 < 1 / 2 < τ 1`. Then the image under `c.complCollar` of the local
cross product of `b`, carried to `∂S`, with the class `[τ]` is the image under `c` of the local
cross product of `b` with the class of the path `τ` read in `normalIioOpens 1`. -/
theorem singularHomologyMap_complCollar_localHomologyCrossAt (p : ℕ)
    (z : ↥((range (Subtype.val : (𝓡∂ (m + 1 + 1)).interior S → S))ᶜ))
    (τ : C(I, Ico (0 : ℝ) 1)) (h₀ : (τ 0 : ℝ) < 1 / 2) (h₁ : 1 / 2 < (τ 1 : ℝ))
    (b : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ))
      ({Set.inclusion (𝓡∂ (m + 1 + 1)).compl_range_subtypeVal_interior.subset z} :
        Set ((𝓡∂ (m + 1 + 1)).boundary S)) p) :
    TopPair.singularHomologyMap
        (TopPair.ofSubsetMap
          (X := TopCat.of (↥((range (Subtype.val : (𝓡∂ (m + 1 + 1)).interior S → S))ᶜ) ×
            Ico (0 : ℝ) 1)) (Y := TopCat.of S)
          (B := ({(z, CollarModel.half)}ᶜ : Set (_ × Ico (0 : ℝ) 1)))
          (B' := {c.complCollar (z, CollarModel.half)}ᶜ)
          (TopCat.ofHom ⟨c.complCollar, c.isCollar_complCollar.isOpenEmbedding.continuous⟩)
          (fun _ hq h ↦ hq (c.isCollar_complCollar.isOpenEmbedding.injective h)))
        (ModuleCat.of ℤ (ULift.{0} ℤ)) (p + 1)
        (localHomologyCrossAt z CollarModel.half p 1 (p + 1) rfl
          (localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ))
              (ContinuousMap.inclusion (𝓡∂ (m + 1 + 1)).compl_range_subtypeVal_interior.symm.subset)
              (S := {Set.inclusion (𝓡∂ (m + 1 + 1)).compl_range_subtypeVal_interior.subset z})
              (T := {z}) (fun _ hw ↦ Subtype.ext (congrArg Subtype.val (mem_singleton_iff.1 hw) :))
              p b ⊗ₜ
            TopPair.singularHomologyMap (pathPairHom (X := TopCat.of (Ico (0 : ℝ) 1))
                (B := {CollarModel.half}ᶜ) τ
                (mem_compl_singleton_iff.2
                  fun h ↦ h₀.ne ((congrArg Subtype.val h).trans CollarModel.coe_half))
                (mem_compl_singleton_iff.2
                  fun h ↦ h₁.ne' ((congrArg Subtype.val h).trans CollarModel.coe_half)))
              (ModuleCat.of ℤ (ULift.{0} ℤ)) 1
              (cubeRelClass (ModuleCat.of ℤ (ULift.{0} ℤ)) 1))) =
      localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) ⟨c, c.continuous⟩
        (T := {c.complCollar (z, CollarModel.half)})
        (fun q hq ↦ by
          rw [mem_preimage, mem_singleton_iff, c.complCollar_apply] at hq
          rw [c.isOpenEmbedding.injective hq]; exact ⟨rfl, rfl⟩) (p + 1)
        (localHomologyCross
          {Set.inclusion (𝓡∂ (m + 1 + 1)).compl_range_subtypeVal_interior.subset z}
          {(homeomorphNormalIioOpens 1).symm CollarModel.half} p 1
          (b ⊗ₜ TopPair.singularHomologyMap (pathPairHom (X := TopCat.of (normalIioOpens 1))
              (B := {(homeomorphNormalIioOpens 1).symm CollarModel.half}ᶜ)
              ((homeomorphNormalIioOpens 1).symm.toContinuousMap.comp τ)
              (fun h ↦ h₀.ne ((congrArg Subtype.val
                ((homeomorphNormalIioOpens 1).symm.injective h)).trans CollarModel.coe_half))
              (fun h ↦ h₁.ne' ((congrArg Subtype.val
                ((homeomorphNormalIioOpens 1).symm.injective h)).trans CollarModel.coe_half)))
            (ModuleCat.of ℤ (ULift.{0} ℤ)) 1 (cubeRelClass (ModuleCat.of ℤ (ULift.{0} ℤ)) 1))) := by
  set s := (homeomorphNormalIioOpens 1).symm CollarModel.half
  -- `c.complCollar` is `c` after the change of coordinates `Φ`.
  set Φ := (ContinuousMap.inclusion
      (𝓡∂ (m + 1 + 1)).compl_range_subtypeVal_interior.subset (α := S)).prodMap
    (homeomorphNormalIioOpens 1).symm.toContinuousMap
  have hΦ : (⟨c.complCollar, c.isCollar_complCollar.isOpenEmbedding.continuous⟩ : C(_, S)) =
      (⟨c, c.continuous⟩ : C(_, S)).comp Φ :=
    ContinuousMap.ext fun q ↦ c.complCollar_apply q.1 q.2
  have hsplit : TopPair.singularHomologyMap
      (TopPair.ofSubsetMap
        (X := TopCat.of (↥((range (Subtype.val : (𝓡∂ (m + 1 + 1)).interior S → S))ᶜ) ×
          Ico (0 : ℝ) 1)) (Y := TopCat.of S)
        (B := ({(z, CollarModel.half)}ᶜ : Set (_ × Ico (0 : ℝ) 1)))
        (B' := {c.complCollar (z, CollarModel.half)}ᶜ)
        (TopCat.ofHom ⟨c.complCollar, c.isCollar_complCollar.isOpenEmbedding.continuous⟩)
        (fun _ hq h ↦ hq (c.isCollar_complCollar.isOpenEmbedding.injective h)))
      (ModuleCat.of ℤ (ULift.{0} ℤ)) (p + 1) =
      localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) Φ (S := {(z, CollarModel.half)})
          (T := {(Set.inclusion (𝓡∂ (m + 1 + 1)).compl_range_subtypeVal_interior.subset z,
            s)})
        (fun q hq ↦ mem_singleton_iff.2 (Prod.ext
          (Subtype.ext (congrArg (fun w ↦ (w.1 : S)) (mem_singleton_iff.1 hq) :))
          ((homeomorphNormalIioOpens 1).symm.injective
            (congrArg Prod.snd (mem_singleton_iff.1 hq))))) (p + 1) ≫
        localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) ⟨c, c.continuous⟩
          (fun q hq ↦ by
            rw [mem_preimage, mem_singleton_iff, c.complCollar_apply] at hq
            exact c.isOpenEmbedding.injective hq) (p + 1) := by
    -- Term-mode steps: `rw` does not find these maps of local homology in the goal, whose
    -- instance arguments agree with the lemmas' only up to unfolding.
    refine Eq.trans ?_ (localHomologyMap_comp _ Φ ⟨c, c.continuous⟩ _ _ _).symm
    refine Eq.trans ?_ (localHomologyMap_def _ _ _ _).symm
    exact congrArg (TopPair.singularHomologyMap · _ _) (TopPair.hom_ext_of_fst _
      ((TopPair.ofSubsetMap_fst _ _).trans
        ((congrArg TopCat.ofHom hΦ).trans (TopPair.ofSubsetMap_fst _ _).symm)))
  rw [hsplit]
  refine Eq.trans (ConcreteCategory.comp_apply _ _ _) ?_
  -- Naturality of the local cross product along `Φ`.
  have hf : ⇑(ContinuousMap.inclusion (α := S)
      (𝓡∂ (m + 1 + 1)).compl_range_subtypeVal_interior.subset) ⁻¹'
        {Set.inclusion (𝓡∂ (m + 1 + 1)).compl_range_subtypeVal_interior.subset z} ⊆ {z} :=
    fun w hw ↦ Subtype.ext (congrArg Subtype.val (mem_singleton_iff.1 hw) :)
  have hg : ⇑(homeomorphNormalIioOpens 1).symm.toContinuousMap ⁻¹' {s} ⊆ {CollarModel.half} :=
    fun w hw ↦ (homeomorphNormalIioOpens 1).symm.injective hw
  refine Eq.trans (congrArg _
    (localHomologyMap_tensorHom_localHomologyMap_localHomologyCrossAt_apply _ _ hf hg
      p 1 (p + 1) rfl _).symm) ?_
  rw [ModuleCat.MonoidalCategory.tensorHom_tmul]
  -- The two inclusions between `∂S` and `(𝓡∂ (m + 2)).boundary S` are inverse to each other, and
  -- the inverse of `homeomorphNormalIioOpens` carries `[τ]` to the class of the path it reads.
  have ha := ConcreteCategory.congr_hom ((localHomologyMap_comp (ModuleCat.of ℤ (ULift.{0} ℤ))
    (ContinuousMap.inclusion (α := S) (𝓡∂ (m + 1 + 1)).compl_range_subtypeVal_interior.symm.subset)
    (ContinuousMap.inclusion (α := S) (𝓡∂ (m + 1 + 1)).compl_range_subtypeVal_interior.subset)
    (S := {Set.inclusion (𝓡∂ (m + 1 + 1)).compl_range_subtypeVal_interior.subset z})
    (T := {z})
    (fun _ hw ↦ Subtype.ext (congrArg Subtype.val (mem_singleton_iff.1 hw) :)) hf p).trans
    (localHomologyMap_eq_id _ (ContinuousMap.ext fun _ ↦ rfl) _ _)) b
  have hb := ConcreteCategory.congr_hom (singularHomologyMap_pathPairHom_localHomologyMap
    (ModuleCat.of ℤ (ULift.{0} ℤ)) (homeomorphNormalIioOpens 1).symm.toContinuousMap hg τ
    (mem_compl_singleton_iff.2
      fun h ↦ h₀.ne ((congrArg Subtype.val h).trans CollarModel.coe_half))
    (mem_compl_singleton_iff.2
      fun h ↦ h₁.ne' ((congrArg Subtype.val h).trans CollarModel.coe_half)))
    (cubeRelClass (ModuleCat.of ℤ (ULift.{0} ℤ)) 1)
  simp only [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] at ha hb
  rw [ha, hb, localHomologyCrossAt_eq_localHomologyCross_comp_localHomologyRestriction_apply]
  refine Eq.trans (ConcreteCategory.comp_apply _ _ _).symm ?_
  exact ConcreteCategory.congr_hom
    (localHomologyRestriction_comp_localHomologyMap _ _ _ _ _) _

open SymplecticGeometry in
/-- **The relative fundamental class at a collar point.** Let `S` be a compact manifold modelled
on `𝓡∂ (m + 2)`, oriented by `o`, with a `C^k` collar `c`, `k ≠ 0`. Orient the interior by the
restriction of `o` and the boundary by `boundaryOrientation o`, and read the boundary as the
complement `∂S` of the range of the inclusion of the interior, with the collar
`c.complCollar : ∂S × [0, 1) → S`. Let `z ∈ ∂S` and let `τ` be a path of depths in `[0, 1)` with
`τ 0 < 1 / 2 < τ 1`. Then the restriction of the relative fundamental class `[S, ∂S]` to the local
homology of `S` at `c.complCollar (z, 1 / 2)` is the image under `c.complCollar` of the local cross
product `a × [τ]`, where `a` is the local orientation of the boundary at `z`, carried to the local
homology of `∂S` at `z`, and `[τ]` is the class of `τ` in `H₁([0, 1), [0, 1) ∖ {1 / 2})`. -/
theorem localHomologyRestriction_fundamentalClassRel_eq_localHomologyCrossAt [CompactSpace S]
    (hk : k ≠ 0) (z : ↥((range (Subtype.val : (𝓡∂ (m + 1 + 1)).interior S → S))ᶜ))
    (τ : C(I, Ico (0 : ℝ) 1)) (h₀ : (τ 0 : ℝ) < 1 / 2) (h₁ : 1 / 2 < (τ 1 : ℝ)) :
    localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ))
        (singleton_subset_iff.2 (notMem_compl_iff.1 (c.isCollar_complCollar.apply_half_notMem z)))
        (m + 1 + 1)
      (((o.restrict ((𝓡∂ (m + 1 + 1)).interiorOpens S)).toInterior.toHomologicalOrientation
          finrank_euclideanSpace_fin).fundamentalClassRel finrank_euclideanSpace_fin
        ((𝓡∂ (m + 1 + 1)).isOpen_interior_of_finiteDimensional S).isOpenEmbedding_subtypeVal
        (𝓡∂ (m + 1 + 1)).range_subtypeVal_interior c.isCollared) =
      TopPair.singularHomologyMap
        (TopPair.ofSubsetMap
          (X := TopCat.of (↥((range (Subtype.val : (𝓡∂ (m + 1 + 1)).interior S → S))ᶜ) ×
            Ico (0 : ℝ) 1)) (Y := TopCat.of S)
          (B := ({(z, CollarModel.half)}ᶜ : Set (_ × Ico (0 : ℝ) 1)))
          (B' := {c.complCollar (z, CollarModel.half)}ᶜ)
          (TopCat.ofHom ⟨c.complCollar, c.isCollar_complCollar.isOpenEmbedding.continuous⟩)
          (fun _ hq h ↦ hq (c.isCollar_complCollar.isOpenEmbedding.injective h)))
        (ModuleCat.of ℤ (ULift.{0} ℤ)) (m + 1 + 1)
        (localHomologyCrossAt z CollarModel.half (m + 1) 1 (m + 1 + 1) rfl
          (localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ))
              (ContinuousMap.inclusion (𝓡∂ (m + 1 + 1)).compl_range_subtypeVal_interior.symm.subset)
              (S := {Set.inclusion (𝓡∂ (m + 1 + 1)).compl_range_subtypeVal_interior.subset z})
              (T := {z})
              (fun _ hw ↦ Subtype.ext (congrArg Subtype.val (mem_singleton_iff.1 hw) :)) (m + 1)
              ((boundaryOrientation o).toHomologicalOrientation finrank_euclideanSpace_fin
                (Set.inclusion (𝓡∂ (m + 1 + 1)).compl_range_subtypeVal_interior.subset z)).val ⊗ₜ
            TopPair.singularHomologyMap (pathPairHom (X := TopCat.of (Ico (0 : ℝ) 1))
                (B := {CollarModel.half}ᶜ) τ
                (mem_compl_singleton_iff.2
                  fun h ↦ h₀.ne ((congrArg Subtype.val h).trans CollarModel.coe_half))
                (mem_compl_singleton_iff.2
                  fun h ↦ h₁.ne' ((congrArg Subtype.val h).trans CollarModel.coe_half)))
              (ModuleCat.of ℤ (ULift.{0} ℤ)) 1
              (cubeRelClass (ModuleCat.of ℤ (ULift.{0} ℤ)) 1))) := by
  set y := Set.inclusion (𝓡∂ (m + 1 + 1)).compl_range_subtypeVal_interior.subset z
  set s := (homeomorphNormalIioOpens 1).symm CollarModel.half
  have hs₀ : (s : EuclideanHalfSpace 1).val 0 = 1 / 2 :=
    (congrArg (·.val 0) (coe_homeomorphNormalIioOpens_symm _)).trans
      ((normalRay_coe_apply_of_nonneg CollarModel.half.property.1).trans CollarModel.coe_half)
  have hs : 0 < (s : EuclideanHalfSpace 1).val 0 := hs₀ ▸ one_half_pos
  set t : (𝓡∂ 1).interior (normalIioOpens 1) :=
    ⟨s, TauCeti.EuclideanHalfSpace.mem_interior_opens_iff.2 hs⟩
  set τ' : C(I, normalIioOpens 1) := (homeomorphNormalIioOpens 1).symm.toContinuousMap.comp τ
  have h₀' : (τ' 0 : EuclideanHalfSpace 1).val 0 <
      ((t : normalIioOpens 1) : EuclideanHalfSpace 1).val 0 :=
    ((congrArg (·.val 0) (coe_homeomorphNormalIioOpens_symm (τ 0))).trans
      (normalRay_coe_apply_of_nonneg (τ 0).property.1)).trans_lt (h₀.trans_eq hs₀.symm)
  have h₁' : ((t : normalIioOpens 1) : EuclideanHalfSpace 1).val 0 <
      (τ' 1 : EuclideanHalfSpace 1).val 0 :=
    hs₀.trans_lt (h₁.trans_eq ((congrArg (·.val 0) (coe_homeomorphNormalIioOpens_symm (τ 1))).trans
      (normalRay_coe_apply_of_nonneg (τ 1).property.1)).symm)
  have hC := c.localHomologyMap_localHomologyCross_pathPairHom o hk y t τ' h₀' h₁'
  -- The collar point `c.complCollar (z, 1 / 2)` is `c (y, t)`.
  have hp : c (y, (t : normalIioOpens 1)) = c.complCollar (z, CollarModel.half) :=
    (c.complCollar_apply z _).symm
  -- Stated for any name `p` of the collar point, so that it applies at `c.complCollar (z, 1 / 2)`.
  have hC' : ∀ (p : S) (hpq : c (y, (t : normalIioOpens 1)) = p),
      localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) ⟨c, c.continuous⟩ (T := {p})
          (fun _ hq ↦ by
            rw [← hpq] at hq; rw [c.isOpenEmbedding.injective hq]; exact ⟨rfl, rfl⟩) (m + 1 + 1)
        (localHomologyCross {y} {(t : normalIioOpens 1)} (m + 1) 1
          (((boundaryOrientation o).toHomologicalOrientation finrank_euclideanSpace_fin y).val ⊗ₜ
            TopPair.singularHomologyMap
              (pathPairHom (X := TopCat.of (normalIioOpens 1)) (B := {(t : normalIioOpens 1)}ᶜ) τ'
                (fun h ↦ h₀'.ne (congrArg (fun s : normalIioOpens 1 ↦
                  (s : EuclideanHalfSpace 1).val 0) h))
                (fun h ↦ h₁'.ne' (congrArg (fun s : normalIioOpens 1 ↦
                  (s : EuclideanHalfSpace 1).val 0) h)))
              (ModuleCat.of ℤ (ULift.{0} ℤ)) 1
              (cubeRelClass (ModuleCat.of ℤ (ULift.{0} ℤ)) 1))) =
      localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) ⟨Subtype.val, continuous_subtypeVal⟩
        (fun _ hq ↦ Subtype.ext ((mem_singleton_iff.1 hq).trans
          ((c.coe_interiorMap_apply (y, t)).trans hpq).symm)) (m + 1 + 1)
        ((o.restrict ((𝓡∂ (m + 1 + 1)).interiorOpens S)).toInterior.toHomologicalOrientation
          finrank_euclideanSpace_fin (c.interiorMap (y, t))).val := by
    rintro _ rfl
    exact hC
  -- The relative fundamental class restricts to the local orientation of the interior.
  have hL : ∀ (p : S) (hpx : (c.interiorMap (y, t) : S) = p)
      (hp' : ({p} : Set S) ⊆ range (Subtype.val : (𝓡∂ (m + 1 + 1)).interior S → S)),
      localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ)) hp' (m + 1 + 1)
        (((o.restrict ((𝓡∂ (m + 1 + 1)).interiorOpens S)).toInterior.toHomologicalOrientation
          finrank_euclideanSpace_fin).fundamentalClassRel finrank_euclideanSpace_fin
        ((𝓡∂ (m + 1 + 1)).isOpen_interior_of_finiteDimensional S).isOpenEmbedding_subtypeVal
        (𝓡∂ (m + 1 + 1)).range_subtypeVal_interior c.isCollared) =
      localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) ⟨Subtype.val, continuous_subtypeVal⟩
        (T := {p})
        (fun _ hq ↦ Subtype.ext ((mem_singleton_iff.1 hq).trans hpx.symm)) (m + 1 + 1)
        ((o.restrict ((𝓡∂ (m + 1 + 1)).interiorOpens S)).toInterior.toHomologicalOrientation
          finrank_euclideanSpace_fin (c.interiorMap (y, t))).val := by
    rintro _ rfl hp'
    rw [HomologicalOrientation.localHomologyRestriction_fundamentalClassRel,
      localHomologyIsoOfIsOpenEmbedding_hom]
  rw [hL _ ((c.coe_interiorMap_apply (y, t)).trans hp), ← hC' _ hp]
  rw [c.singularHomologyMap_complCollar_localHomologyCrossAt (m + 1) z τ h₀ h₁]

end TauCeti.SmoothCollar

end
