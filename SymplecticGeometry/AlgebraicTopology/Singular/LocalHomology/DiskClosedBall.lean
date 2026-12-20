/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.DiskSphere.Basic
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.BoundaryClass
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.DiskBoundarySphere
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Orientation.Euclidean
public import SymplecticGeometry.Analysis.Normed.Module.Ball.Collar
public import SymplecticGeometry.Topology.MetricSpace.Ball
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.RelativeFundamentalClass
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Orientation.DiskGenerator
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Orientation.StandardGenerator
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.RelativeFundamentalClass

/-!
# The disc generator and the sphere orientation on the closed unit ball

Tau Ceti's disc pair `TauCeti.diskBoundaryPair.{0} n` is the closed unit ball
`B = closedBall (0 : EuclideanSpace ℝ (Fin n)) 1`, wrapped in `ULift`, relative to its boundary
sphere. The open unit ball `U` is an open subset of `ℝⁿ`, and its inclusion `ι : U → B` is an open
embedding whose range is the complement of the sphere (`Metric.range_inclusion_ball_eq_compl`), so
the pair `(B, B ∖ range ι)` is the local homology pair of `B` along `range ι`. Forgetting the
`ULift` is an isomorphism of pairs `TauCeti.diskBoundaryPairIsoClosedBall n` from the disc pair to
`(B, B ∖ range ι)`, and carries the fixed generator `TauCeti.diskFundamentalClass.{0} n` to a class
of `Hₙ(B, B ∖ range ι; ℤ)`.

For `n = m + 1`, this file shows that the restriction of that class to the centre of `B` is the
local orientation at the centre of the standard orientation of `ℝᵐ⁺¹`
(`TauCeti.HomologicalOrientation.euclideanSpace`), pulled back to `U` and carried to `B` by `ι`
(`TauCeti.localHomologyRestriction_diskBoundaryPairIsoClosedBall_hom_diskFundamentalClass`). The
proof pushes both sides forward to `Hₘ₊₁(ℝᵐ⁺¹, ℝᵐ⁺¹ ∖ {0}; ℤ)` by the inclusion `B → ℝᵐ⁺¹`,
which is injective on local homology at the centre since `U` is open in both. There, the disc
pair followed by the inclusion is Tau Ceti's inclusion `TauCeti.diskBoundaryPairToComplZero`
followed by the relabelling of the coordinates
`EuclideanSpace ℝ (ULift (Fin (m + 1))) ≃ EuclideanSpace ℝ (Fin (m + 1))`; the disc generator
goes to Tau Ceti's standard generator
(`TauCeti.singularHomologyMap_diskBoundaryPairToComplZero_diskFundamentalClass_succ`), and the
relabelled standard generator is the standard local orientation at `0`
(`TauCeti.HomologicalOrientation.coe_euclideanSpace_succ_apply_zero`). The passage between `B`,
`U` and `ℝᵐ⁺¹` follows `SymplecticGeometry.localHomologyMap_fundamentalClassRel_closedBall`, which
does the same for the closed unit disc of `ℂ`.

Since the open ball is connected and the boundary sphere is collared
(`Metric.isCollared_inclusion_sphere_closedBall`), agreement at the centre is enough: the carried
disc generator is the relative fundamental class of `B` for that orientation of `U`
(`TauCeti.singularHomologyMap_diskBoundaryPairIsoClosedBall_hom_diskFundamentalClass`), by
`TauCeti.HomologicalOrientation.eq_fundamentalClassRel_of_localHomologyRestriction_eq`.

The boundary orientation of `B` then follows by naturality. On the boundary sphere, the isomorphism
of pairs is the identification of `ULift S` with `S`, for the unit sphere `S`, followed by the
homeomorphism `Metric.sphereHomeomorphComplRangeInclusionBall` of `S` with `B ∖ range ι`. The
connecting morphisms of the two pairs commute with these maps, so that homeomorphism carries the
boundary of the disc generator, `TauCeti.diskBoundarySphereClass m`, to the boundary class of `B`
(`TauCeti.map_sphereHomeomorphComplRangeInclusionBall_diskBoundarySphereClass`). The boundary class
is the fundamental class of Tau Ceti's boundary orientation
(`TauCeti.HomologicalOrientation.boundaryClass_eq_fundamentalClass_boundary`), and pulling that
orientation back along the homeomorphism carries fundamental classes along
(`TauCeti.HomologicalOrientation.mapFundamentalClass_comap`). So the pulled-back orientation has
fundamental class `TauCeti.diskBoundarySphereClass m`, and an orientation of the compact sphere is
determined by its fundamental class: it is `TauCeti.diskBoundarySphereOrientation m`
(`TauCeti.diskBoundarySphereOrientation_eq_comap_boundary`), for every `m`, `m = 0` included.

## Main declarations

* `TauCeti.diskBoundaryPairIsoClosedBall`: the disc pair is isomorphic to the closed unit ball
  relative to the complement of the open unit ball.
* `TauCeti.localHomologyRestriction_diskBoundaryPairIsoClosedBall_hom_diskFundamentalClass`:
  the disc generator, carried to the closed unit ball and restricted to the centre, is the
  standard local orientation there, for every `m`.
* `TauCeti.singularHomologyMap_diskBoundaryPairIsoClosedBall_hom_diskFundamentalClass`: the disc
  generator, carried to the closed unit ball, is its relative fundamental class, for every `m`.
* `TauCeti.map_sphereHomeomorphComplRangeInclusionBall_diskBoundarySphereClass`: the sphere
  class, carried to the complement of the open ball, is the boundary class of the closed unit ball.
* `TauCeti.diskBoundarySphereOrientation_eq_comap_boundary`: the orientation of the sphere from the
  disc pair is the boundary orientation of the closed unit ball, for every `m`.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 2.2 (local homology of
  `ℝⁿ` and of the disc) and Section 3.3 (local orientations, the fundamental class of a
  compact manifold with boundary, and its image in the homology of the boundary).
-/

public section

noncomputable section

open CategoryTheory Metric Set Topology AlgebraicTopology

namespace TauCeti

/-- **The disc pair as the closed unit ball.** The isomorphism of pairs from Tau Ceti's disc pair
`(Dⁿ, ∂Dⁿ)` to the closed unit ball `B` of `EuclideanSpace ℝ (Fin n)` relative to the complement
of the open unit ball, which forgets the `ULift` of `Dⁿ = ULift B`. -/
def diskBoundaryPairIsoClosedBall (n : ℕ) :
    diskBoundaryPair.{0} n ≅ TopPair.ofSubset
      ((range (inclusion (ball_subset_closedBall :
        ball (0 : EuclideanSpace ℝ (Fin n)) 1 ⊆ closedBall 0 1)))ᶜ :
          Set (TopCat.of (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1))) :=
  TopPair.isoOfSubsetRange _ ≪≫ TopPair.ofSubsetIso Homeomorph.ulift fun x ↦ by
    rw [← Subtype.range_coe (s := (range _)ᶜ),
      ← (sphereHomeomorphComplRangeInclusionBall _ _).surjective.range_comp]
    -- `Homeomorph.ulift` has no evaluation lemma: it is `ULift.down` by definition, and so is the
    -- inclusion `TopCat.diskBoundaryInclusion` on the underlying points.
    refine ⟨fun ⟨s, hs⟩ ↦ ⟨s.down, ?_⟩, fun ⟨s, hs⟩ ↦ ⟨ULift.up s, ULift.ext ?_⟩⟩
    · rw [← hs]
      exact Subtype.ext (coe_coe_sphereHomeomorphComplRangeInclusionBall_apply _ _ _)
    · exact (Subtype.ext (coe_coe_sphereHomeomorphComplRangeInclusionBall_apply _ _ _)).symm.trans
        hs

/-- The ambient map of `TauCeti.diskBoundaryPairIsoClosedBall` forgets the `ULift`. -/
lemma diskBoundaryPairIsoClosedBall_hom_fst_apply (n : ℕ) (x : (diskBoundaryPair.{0} n).fst) :
    TopPair.Hom.fst (diskBoundaryPairIsoClosedBall n).hom x =
      (x : ULift.{0} (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)).down := by
  rw [diskBoundaryPairIsoClosedBall, Iso.trans_hom, TopPair.Hom.fst_comp,
    ConcreteCategory.comp_apply, TopPair.isoOfSubsetRange_hom_fst_apply]
  -- `erw` is needed, as in Tau Ceti's `TauCeti.sigmaDiskBoundaryPairIso_hom_fst_apply`: the
  -- homeomorphism `Homeomorph.ulift` is typed by `ULift B` and `B`, which match the ambient spaces
  -- of the two pairs only after unfolding `TopCat.disk` and `TopPair.ofSubset`.
  erw [TopPair.ofSubsetIso_hom, TopPair.ofSubsetMap_fst_apply]
  -- `Homeomorph.ulift x` is `x.down` by definition, and Mathlib states no lemma for it.
  rfl

/-- **The disc generator on the closed unit ball, at the centre.** Let
`B = closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1`, let `U` be the open unit ball, oriented
as an open subset of `ℝᵐ⁺¹` by the standard orientation
`TauCeti.HomologicalOrientation.euclideanSpace (m + 1)`, and let `ι : U → B` be the inclusion.
The fixed generator `TauCeti.diskFundamentalClass (m + 1)` of the disc pair, carried by
`(TauCeti.diskBoundaryPairIsoClosedBall (m + 1)).hom` to `Hₘ₊₁(B, B ∖ range ι; ℤ)` and
restricted to the centre of `B`, is the local orientation of `U` at its centre, carried to `B`
by `ι`. -/
theorem localHomologyRestriction_diskBoundaryPairIsoClosedBall_hom_diskFundamentalClass (m : ℕ) :
    localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ))
        (singleton_subset_iff.2 (mem_range_self (f := inclusion (ball_subset_closedBall :
          ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ⊆ closedBall 0 1))
          ⟨0, mem_ball_self one_pos⟩)) (m + 1)
        (TopPair.singularHomologyMap (diskBoundaryPairIsoClosedBall (m + 1)).hom
          (ModuleCat.of ℤ (ULift.{0} ℤ)) (m + 1) (diskFundamentalClass.{0} (m + 1))) =
      (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℤ (ULift.{0} ℤ))
          (M := (⟨ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1, isOpen_ball⟩ :
            TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (m + 1)))))
          (.inclusion ball_subset_closedBall (isOpen_ball.preimage continuous_subtypeVal))
          ⟨0, mem_ball_self one_pos⟩ (m + 1)).hom
        ((HomologicalOrientation.euclideanSpace (m + 1)).comap
          (TopologicalSpace.Opens.isOpenEmbedding' _) ⟨0, mem_ball_self one_pos⟩).val := by
  set R := ModuleCat.of ℤ (ULift.{0} ℤ)
  set U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (m + 1))) := ⟨ball 0 1, isOpen_ball⟩
  set c : U := ⟨0, mem_ball_self one_pos⟩
  have hι : IsOpenEmbedding (inclusion ball_subset_closedBall : U → closedBall _ 1) :=
    .inclusion ball_subset_closedBall (isOpen_ball.preimage continuous_subtypeVal)
  set j : C(closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1, EuclideanSpace ℝ (Fin (m + 1))) :=
    ⟨Subtype.val, continuous_subtypeVal⟩
  have hpre : j ⁻¹' {0} ⊆ {inclusion ball_subset_closedBall c} := fun _ hw ↦ Subtype.ext hw
  have h1 : (localHomologyIsoOfIsOpenEmbedding R hι c (m + 1)).hom ≫
      localHomologyMap R j hpre (m + 1) =
      (localHomologyIsoOfIsOpenEmbedding R U.isOpenEmbedding' c (m + 1)).hom := by
    rw [localHomologyIsoOfIsOpenEmbedding_hom, localHomologyIsoOfIsOpenEmbedding_hom,
      localHomologyMap_comp]
    exact localHomologyMap_congr R rfl _ _
  have hpair : (diskBoundaryPairIsoClosedBall (m + 1)).hom ≫
      TopPair.ofSubsetMap (TopCat.ofHom j) (B' := ({0} : Set (EuclideanSpace ℝ (Fin (m + 1))))ᶜ)
        ((mapsTo_preimage _ _).mono_left (compl_subset_compl.2
          (hpre.trans (singleton_subset_iff.2 (mem_range_self c))))) =
      diskBoundaryPairToComplZero.{0} (m + 1) ≫
        (ContinuousLinearEquiv.complZeroPairIso (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
          (Equiv.ulift : ULift.{0} (Fin (m + 1)) ≃ Fin (m + 1))).toContinuousLinearEquiv).hom := by
    refine TopPair.hom_ext_of_fst _ ?_
    ext x : 2
    refine PiLp.ext fun i ↦ ?_
    simp only [TopPair.Hom.fst_comp, ConcreteCategory.comp_apply, TopPair.ofSubsetMap_fst_apply,
      ContinuousLinearEquiv.complZeroPairIso_hom_fst_apply, TopCat.hom_ofHom, j,
      ContinuousMap.coe_mk, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply]
    rw [diskBoundaryPairIsoClosedBall_hom_fst_apply, diskBoundaryPairToComplZero_fst_apply_ofLp,
      Equiv.ulift_symm_down]
  have h2 : localHomologyMap R j hpre (m + 1)
      (localHomologyRestriction R (singleton_subset_iff.2 (mem_range_self c)) (m + 1)
        (TopPair.singularHomologyMap (diskBoundaryPairIsoClosedBall (m + 1)).hom R (m + 1)
          (diskFundamentalClass.{0} (m + 1)))) =
      (HomologicalOrientation.euclideanSpace (m + 1) 0).val := by
    rw [← ConcreteCategory.comp_apply, localHomologyRestriction_comp_localHomologyMap,
      localHomologyMap_def, ← ConcreteCategory.comp_apply, ← TopPair.singularHomologyMap_comp,
      hpair, TopPair.singularHomologyMap_comp, ConcreteCategory.comp_apply,
      singularHomologyMap_diskBoundaryPairToComplZero_diskFundamentalClass_succ,
      HomologicalOrientation.coe_euclideanSpace_succ_apply_zero]
    -- The generator `ULift.up 1` of the coefficients is `1 : ULift ℤ` by definition.
    rfl
  -- The inclusion `B → ℝᵐ⁺¹` is injective on local homology at the centre, since `U` is open in
  -- both.
  have hinj : Function.Injective (localHomologyMap R j hpre (m + 1)) := by
    have := isIso_localHomologyMap_singleton_of_isOpenEmbedding_comp R
      (j := ⟨_, hι.continuous⟩) hι j U.isOpenEmbedding' c hpre (m + 1)
    exact (ModuleCat.mono_iff_injective _).1 inferInstance
  refine hinj (h2.trans ?_)
  rw [HomologicalOrientation.comap_apply, IsOpenEmbedding.coe_localOrientationEquiv_symm,
    ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, h1]
  simp only [R, Iso.inv_hom_id, ConcreteCategory.id_apply]
  -- The centre `c` of `U` is `⟨0, _⟩`, so its value in `ℝᵐ⁺¹` is `0` by definition; the local
  -- orientations at `c` and at `0` cannot be rewritten into each other, as their types differ.
  rfl

/-- **The disc generator is the relative fundamental class of the closed unit ball.** Let
`B = closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1`, let `U` be the open unit ball, oriented
as an open subset of `ℝᵐ⁺¹` by the standard orientation
`TauCeti.HomologicalOrientation.euclideanSpace (m + 1)`, and let `ι : U → B` be the inclusion,
whose range is the complement of the collared unit sphere. The fixed generator
`TauCeti.diskFundamentalClass (m + 1)` of the disc pair, carried by
`(TauCeti.diskBoundaryPairIsoClosedBall (m + 1)).hom` to `Hₘ₊₁(B, B ∖ range ι; ℤ)`, is the
relative fundamental class `TauCeti.HomologicalOrientation.fundamentalClassRel` of `B` for this
orientation of `U`. -/
theorem singularHomologyMap_diskBoundaryPairIsoClosedBall_hom_diskFundamentalClass (m : ℕ) :
    TopPair.singularHomologyMap (diskBoundaryPairIsoClosedBall (m + 1)).hom
        (ModuleCat.of ℤ (ULift.{0} ℤ)) (m + 1) (diskFundamentalClass.{0} (m + 1)) =
      ((HomologicalOrientation.euclideanSpace (m + 1)).comap
          (TopologicalSpace.Opens.isOpenEmbedding'
            (⟨ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1, isOpen_ball⟩ :
              TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (m + 1)))))).fundamentalClassRel
        finrank_euclideanSpace_fin
        (.inclusion ball_subset_closedBall (isOpen_ball.preimage continuous_subtypeVal))
        (range_inclusion_ball_eq_compl 0 1) isCollared_inclusion_sphere_closedBall := by
  have : PreconnectedSpace (⟨ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1, isOpen_ball⟩ :
      TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (m + 1)))) :=
    Subtype.preconnectedSpace (convex_ball 0 1).isPreconnected
  exact HomologicalOrientation.eq_fundamentalClassRel_of_localHomologyRestriction_eq
    (M := (⟨ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1, isOpen_ball⟩ :
      TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (m + 1))))) _ _ _ _ _ _
    (localHomologyRestriction_diskBoundaryPairIsoClosedBall_hom_diskFundamentalClass m)


/-- **The sphere class is the boundary class of the closed unit ball.** In the setting of
`TauCeti.singularHomologyMap_diskBoundaryPairIsoClosedBall_hom_diskFundamentalClass`, the
homeomorphism `Metric.sphereHomeomorphComplRangeInclusionBall` from the unit sphere
`S ⊆ EuclideanSpace ℝ (Fin (m + 1))` to the complement `B ∖ range ι` carries the class
`TauCeti.diskBoundarySphereClass m` to the boundary class
`TauCeti.HomologicalOrientation.boundaryClass` of `B`, the image of its relative fundamental class
under the connecting morphism of the pair `(B, B ∖ range ι)`. -/
theorem map_sphereHomeomorphComplRangeInclusionBall_diskBoundarySphereClass (m : ℕ) :
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) m).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
      (TopCat.ofHom (sphereHomeomorphComplRangeInclusionBall
        (0 : EuclideanSpace ℝ (Fin (m + 1))) 1).toContinuousMap)).hom
        (diskBoundarySphereClass m) =
      ((HomologicalOrientation.euclideanSpace (m + 1)).comap
          (TopologicalSpace.Opens.isOpenEmbedding'
            (⟨ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1, isOpen_ball⟩ :
              TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (m + 1)))))).boundaryClass
        finrank_euclideanSpace_fin
        (.inclusion ball_subset_closedBall (isOpen_ball.preimage continuous_subtypeVal))
        (range_inclusion_ball_eq_compl 0 1) isCollared_inclusion_sphere_closedBall := by
  set φ := diskBoundaryPairIsoClosedBall (m + 1)
  -- On the boundary sphere, `φ` forgets the `ULift` and then includes `S` in `B ∖ range ι`.
  have hsnd : TopPair.Hom.snd φ.hom =
      TopCat.ofHom (Homeomorph.ulift.{0, 0}
        (X := sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)).toContinuousMap ≫
      TopCat.ofHom (sphereHomeomorphComplRangeInclusionBall
        (0 : EuclideanSpace ℝ (Fin (m + 1))) 1).toContinuousMap := by
    ext z
    refine Subtype.ext ((TopPair.Hom.w_apply φ.hom z).trans (Subtype.ext ?_))
    rw [diskBoundaryPairIsoClosedBall_hom_fst_apply]
    -- The two sides are those of the lemmas below up to unfolding: the subspace of the disc pair is
    -- `ULift S`, its embedding is `TopCat.diskBoundaryInclusion` (`TauCeti.diskBoundaryPair_map`),
    -- and `Homeomorph.ulift` is `ULift.down`, for which Mathlib states no evaluation lemma.
    exact (TopCat.coe_diskBoundaryInclusion_apply_down _ z).trans
      (coe_coe_sphereHomeomorphComplRangeInclusionBall_apply _ _ _).symm
  have hnat := ConcreteCategory.congr_hom
    (TopPair.singularHomologyδ_naturality (ModuleCat.of ℤ (ULift.{0} ℤ)) φ.hom (m + 1) m rfl)
    (diskFundamentalClass.{0} (m + 1))
  rw [hsnd] at hnat
  have hcomp := ConcreteCategory.congr_hom
    ((((singularHomologyFunctor (ModuleCat.{0} ℤ) m).obj (ModuleCat.of ℤ (ULift.{0} ℤ)))).map_comp
      (TopCat.ofHom (Homeomorph.ulift.{0, 0}
        (X := sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)).toContinuousMap)
      (TopCat.ofHom (sphereHomeomorphComplRangeInclusionBall
        (0 : EuclideanSpace ℝ (Fin (m + 1))) 1).toContinuousMap))
    (((diskBoundaryPair.{0} (m + 1)).singularHomologyδ (ModuleCat.of ℤ (ULift.{0} ℤ))
      (m + 1) m).hom (diskFundamentalClass.{0} (m + 1)))
  rw [HomologicalOrientation.boundaryClass_def,
    ← singularHomologyMap_diskBoundaryPairIsoClosedBall_hom_diskFundamentalClass,
    diskBoundarySphereClass_def]
  -- `hnat` states the naturality with `SSet.homologyMap` for the singular homology functor and
  -- with the subspace of the disc pair for `ULift S`; both agree with the goal by unfolding.
  exact hcomp.symm.trans hnat

/-- **The disc-pair orientation of the sphere is the boundary orientation of the closed unit
ball.** Let `B = closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1`, let the open unit ball be
oriented by the standard orientation `TauCeti.HomologicalOrientation.euclideanSpace (m + 1)`, and
let the range of its inclusion `ι` in `B` have as complement the collared unit sphere. For any
charted-space structure on `B ∖ range ι` modelled on `EuclideanSpace ℝ (Fin m)`, the orientation
`TauCeti.diskBoundarySphereOrientation m` of the unit sphere `S` is Tau Ceti's boundary orientation
`TauCeti.HomologicalOrientation.boundary` of `B ∖ range ι`, pulled back to `S` along the
homeomorphism `Metric.sphereHomeomorphComplRangeInclusionBall`: their local orientations agree at
every point of `S`. This holds for every `m`, including `m = 0`, where `S` is two points. -/
theorem diskBoundarySphereOrientation_eq_comap_boundary (m : ℕ)
    [ChartedSpace (EuclideanSpace ℝ (Fin m))
      ((range (inclusion (ball_subset_closedBall :
        ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ⊆ closedBall 0 1)))ᶜ :
          Set (closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1))] :
    diskBoundarySphereOrientation m =
      (((HomologicalOrientation.euclideanSpace (m + 1)).comap
          (TopologicalSpace.Opens.isOpenEmbedding'
            (⟨ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1, isOpen_ball⟩ :
              TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (m + 1)))))).boundary
        (F := EuclideanSpace ℝ (Fin m)) finrank_euclideanSpace_fin
        (.inclusion ball_subset_closedBall (isOpen_ball.preimage continuous_subtypeVal))
        (range_inclusion_ball_eq_compl 0 1) isCollared_inclusion_sphere_closedBall rfl).comap
        (sphereHomeomorphComplRangeInclusionBall
          (0 : EuclideanSpace ℝ (Fin (m + 1))) 1).isOpenEmbedding := by
  set e := sphereHomeomorphComplRangeInclusionBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1
  set ob := ((HomologicalOrientation.euclideanSpace (m + 1)).comap
    (TopologicalSpace.Opens.isOpenEmbedding'
      (⟨ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1, isOpen_ball⟩ :
        TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (m + 1)))))).boundary
    (F := EuclideanSpace ℝ (Fin m)) finrank_euclideanSpace_fin
    (.inclusion ball_subset_closedBall (isOpen_ball.preimage continuous_subtypeVal))
    (range_inclusion_ball_eq_compl 0 1) isCollared_inclusion_sphere_closedBall rfl
  have : CompactSpace ((range (inclusion (ball_subset_closedBall :
      ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ⊆ closedBall 0 1)))ᶜ :
        Set (closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)) :=
    e.compactSpace
  have : IsIso (TopCat.ofHom e.toContinuousMap) :=
    (TopCat.isIso_iff_isHomeomorph _).2 e.isHomeomorph
  -- The fundamental class of the pulled-back boundary orientation is the sphere class, since `e`
  -- carries both to the boundary class and is an isomorphism on homology.
  have hfc : (ob.comap e.isOpenEmbedding).fundamentalClass finrank_euclideanSpace_fin =
      diskBoundarySphereClass m := by
    refine (ConcreteCategory.bijective_of_isIso
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) m).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom e.toContinuousMap))).1 ?_
    have h := ob.mapFundamentalClass_comap finrank_euclideanSpace_fin e
    rw [HomologicalOrientation.mapFundamentalClass_def] at h
    rw [h, map_sphereHomeomorphComplRangeInclusionBall_diskBoundarySphereClass]
    exact (HomologicalOrientation.boundaryClass_eq_fundamentalClass_boundary
      (M := (⟨ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1, isOpen_ball⟩ :
        TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (m + 1))))) _ _ _ _ _ _).symm
  refine HomologicalOrientation.ext fun x ↦ Subtype.ext ?_
  rw [coe_diskBoundarySphereOrientation_apply, ← hfc,
    HomologicalOrientation.singularHomologyToLocalHomology_fundamentalClass]

end TauCeti

end
