/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.DiskSphere.Basic
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Orientation.Euclidean
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.OpenEmbedding
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Orientation.DiskGenerator
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Orientation.StandardGenerator
import SymplecticGeometry.Analysis.Normed.Module.Ball.Collar

/-!
# The disc generator on the closed unit ball, at the centre

Tau Ceti's disc pair `TauCeti.diskBoundaryPair.{0} n` is the closed unit ball
`B = closedBall (0 : EuclideanSpace ℝ (Fin n)) 1`, wrapped in `ULift`, relative to its boundary
sphere. The open unit ball `U` is an open subset of `ℝⁿ`, and its inclusion `ι : U → B` is an open
embedding whose range is the complement of the sphere (`Metric.range_inclusion_ball_eq_compl`), so
the pair `(B, B ∖ range ι)` is the local homology pair of `B` along `range ι`. Forgetting the
`ULift` is a homeomorphism of pairs `TauCeti.diskBoundaryPairToClosedBall n` from the disc pair to
`(B, B ∖ range ι)`, and carries the fixed generator `TauCeti.diskFundamentalClass.{0} n` to a class
of `Hₙ(B, B ∖ range ι; ℤ)`.

For `n = m + 1`, this file shows that the restriction of that class to the centre of `B` is the
local orientation at the centre of the standard orientation of `ℝᵐ⁺¹`
(`TauCeti.HomologicalOrientation.euclideanSpace`), pulled back to `U` and carried to `B` by `ι`
(`TauCeti.localHomologyRestriction_diskBoundaryPairToClosedBall_diskFundamentalClass`). The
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

## Main declarations

* `TauCeti.diskBoundaryPairToClosedBall`: the disc pair as the closed unit ball relative to the
  complement of the open unit ball, an isomorphism of pairs
  (`TauCeti.isIso_diskBoundaryPairToClosedBall`).
* `TauCeti.localHomologyRestriction_diskBoundaryPairToClosedBall_diskFundamentalClass`:
  the disc generator, carried to the closed unit ball and restricted to the centre, is the
  standard local orientation there, for every `m`.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 2.2 (local homology of
  `ℝⁿ` and of the disc) and Section 3.3 (local orientations).
-/

public section

noncomputable section

open CategoryTheory Metric Set Topology

namespace TauCeti

/-- **The disc pair as the closed unit ball.** The map of pairs from Tau Ceti's disc pair
`(Dⁿ, ∂Dⁿ)` to the closed unit ball `B` of `EuclideanSpace ℝ (Fin n)` relative to the complement
of the open unit ball, which forgets the `ULift` of `Dⁿ = ULift B`. -/
def diskBoundaryPairToClosedBall (n : ℕ) :
    diskBoundaryPair.{0} n ⟶ TopPair.ofSubset
      ((range (inclusion (ball_subset_closedBall :
        ball (0 : EuclideanSpace ℝ (Fin n)) 1 ⊆ closedBall 0 1)))ᶜ :
          Set (TopCat.of (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1))) :=
  TopPair.ofHom (TopCat.isoOfHomeo Homeomorph.ulift).hom
    (TopCat.ofHom ⟨fun s ↦ ⟨inclusion sphere_subset_closedBall s.down, by
        rw [range_inclusion_ball_eq_compl, compl_compl]
        exact mem_range_self _⟩, by fun_prop⟩)
    (by ext ⟨⟨p, hp⟩⟩; rfl)

/-- The ambient map of `TauCeti.diskBoundaryPairToClosedBall` forgets the `ULift`. -/
@[simp]
lemma diskBoundaryPairToClosedBall_fst_apply (n : ℕ) (x : (diskBoundaryPair.{0} n).fst) :
    TopPair.Hom.fst (diskBoundaryPairToClosedBall n) x =
      (x : ULift.{0} (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)).down :=
  (rfl)

/-- The disc pair is isomorphic to the closed unit ball relative to the complement of the open
unit ball. -/
instance isIso_diskBoundaryPairToClosedBall (n : ℕ) :
    IsIso (diskBoundaryPairToClosedBall n) := by
  have : IsIso (TopPair.Hom.fst (diskBoundaryPairToClosedBall n)) :=
    inferInstanceAs (IsIso (TopCat.isoOfHomeo _).hom)
  refine TopPair.isIso_of_isIso_fst_of_surjective_snd _ fun z ↦ ?_
  have hz : z.val ∈ range (inclusion (sphere_subset_closedBall :
      sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ⊆ closedBall 0 1)) := by
    by_contra h
    exact z.property ((Set.ext_iff.1 (range_inclusion_ball_eq_compl _ _) z.val).2 h)
  obtain ⟨s, hs⟩ := hz
  exact ⟨ULift.up s, Subtype.ext hs⟩

/-- **The disc generator on the closed unit ball, at the centre.** Let
`B = closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1`, let `U` be the open unit ball, oriented
as an open subset of `ℝᵐ⁺¹` by the standard orientation
`TauCeti.HomologicalOrientation.euclideanSpace (m + 1)`, and let `ι : U → B` be the inclusion.
The fixed generator `TauCeti.diskFundamentalClass (m + 1)` of the disc pair, carried by
`TauCeti.diskBoundaryPairToClosedBall` to `Hₘ₊₁(B, B ∖ range ι; ℤ)` and restricted to the centre
of `B`, is the local orientation of `U` at its centre, carried to `B` by `ι`. -/
theorem localHomologyRestriction_diskBoundaryPairToClosedBall_diskFundamentalClass (m : ℕ) :
    localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ))
        (singleton_subset_iff.2 (mem_range_self (f := inclusion (ball_subset_closedBall :
          ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ⊆ closedBall 0 1))
          ⟨0, mem_ball_self one_pos⟩)) (m + 1)
        (TopPair.singularHomologyMap (diskBoundaryPairToClosedBall (m + 1))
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
  have hpair : diskBoundaryPairToClosedBall (m + 1) ≫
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
    rw [diskBoundaryPairToClosedBall_fst_apply, diskBoundaryPairToComplZero_fst_apply_ofLp,
      Equiv.ulift_symm_down]
  have h2 : localHomologyMap R j hpre (m + 1)
      (localHomologyRestriction R (singleton_subset_iff.2 (mem_range_self c)) (m + 1)
        (TopPair.singularHomologyMap (diskBoundaryPairToClosedBall (m + 1)) R (m + 1)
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
    have : IsIso (localHomologyMap R j hpre (m + 1)) := by
      rw [← Iso.inv_hom_id_assoc (localHomologyIsoOfIsOpenEmbedding R hι c (m + 1))
        (localHomologyMap R j hpre (m + 1)), h1]
      infer_instance
    exact (ModuleCat.mono_iff_injective _).1 inferInstance
  refine hinj (h2.trans ?_)
  rw [HomologicalOrientation.comap_apply, IsOpenEmbedding.coe_localOrientationEquiv_symm,
    ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, h1]
  simp only [R, Iso.inv_hom_id, ConcreteCategory.id_apply]
  -- The centre `c` of `U` is `⟨0, _⟩`, so its value in `ℝᵐ⁺¹` is `0` by definition; the local
  -- orientations at `c` and at `0` cannot be rewritten into each other, as their types differ.
  rfl

end TauCeti

end
