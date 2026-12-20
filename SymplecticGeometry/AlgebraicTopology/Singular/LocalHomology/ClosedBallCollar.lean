/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Boundary.Suspension
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Orientation.Euclidean
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.RadialCollar
public import SymplecticGeometry.Analysis.Normed.Module.Ball.Collar
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.RelativeFundamentalClass
public import TauCeti.Topology.Homeomorph.Action
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Orientation.Smooth

/-!
# The relative fundamental class of the closed ball at a point of the radial collar

Let `B` be the closed unit ball of `E = ℝⁿ⁺²`, `U` the open unit ball, oriented by the standard
orientation of `E`, and `ι : U → B` the inclusion, whose range has as complement `∂B`, the points
of the unit sphere. Let `[B, ∂B]` be Tau Ceti's relative fundamental class
(`TauCeti.HomologicalOrientation.fundamentalClassRel`) for this orientation, the class that
`TauCeti.diskBoundarySphereOrientation_eq_comap_boundary` uses. The complement `∂B` is collared by
`c = Metric.closedBallComplCollar`, `(z, t) ↦ (1 - t) • z`.

This file proves that, at a point `w` of the unit sphere and its image `z` in `∂B` under
`Metric.sphereHomeomorphComplRangeInclusionBall`, the restriction of `[B, ∂B]` to the local
homology of `B` at `c (z, 1 / 2)` is the image under `c` of the local cross product `a' × [τ]`
(`TauCeti.IsCollar.collarCrossDepthClass`), where `a'` is the local orientation of the sphere at
`w` selected by the oriented stereographic chart, carried to `∂B`, and `[τ]` is the class of a
path of depths crossing `1 / 2` upwards
(`TauCeti.localHomologyRestriction_fundamentalClassRel_closedBall_eq_collarCrossDepthClass`). This
is the hypothesis of
`TauCeti.IsCollar.singularHomologyToLocalHomology_singularHomologyδ_of_eq_collarCrossDepthClass`
for `[B, ∂B]` and this collar.

Both sides are compared after the inclusion `j : B → E`, which is injective on local homology at
a point of the open ball, since `U` is open in both (Tau Ceti's
`TauCeti.isIso_localHomologyMap_singleton_of_isOpenEmbedding_comp`).

* On the left, `[B, ∂B]` restricts to the local orientation of `U` at the point
  (`TauCeti.HomologicalOrientation.localHomologyRestriction_fundamentalClassRel`), and `j` carries
  it to the local orientation of `E` selected by its standard orientation in the identity chart
  (`TauCeti.localHomologyMap_subtypeVal_localHomologyRestriction_fundamentalClassRel_closedBall`).
* On the right, naturality of the local cross product
  (`SymplecticGeometry.localHomologyMap_tensorHom_localHomologyMap_localHomologyCrossAt`) along
  the homeomorphism of the sphere with `∂B` turns the image under `j ∘ c` into the image of
  `a × [τ]` under the radial collar `TauCeti.sphereRadialCollar`
  (`TauCeti.localHomologyMap_subtypeVal_collarCrossDepthClass_closedBallComplCollar`), which
  `TauCeti.localHomologyMap_sphereRadialCollar_localHomologyCrossAt_pathPairHom` computes.

The argument follows
`TauCeti.SmoothCollar.localHomologyRestriction_fundamentalClassRel_eq_collarCrossDepthClass`,
its analogue for a smooth collar of a compact manifold, and the comparison in `E` follows
`TauCeti.localHomologyRestriction_diskBoundaryPairIsoClosedBall_hom_diskFundamentalClass`.

## Main declarations

* `TauCeti.localHomologyMap_subtypeVal_localHomologyRestriction_fundamentalClassRel_closedBall`:
  `[B, ∂B]`, restricted to a point of the open ball and carried to `E`, is the standard local
  orientation there.
* `TauCeti.localHomologyMap_subtypeVal_collarCrossDepthClass_closedBallComplCollar`: the image of
  a local cross product under `c`, carried to `E`, is its image under the radial collar.
* `TauCeti.localHomologyRestriction_fundamentalClassRel_closedBall_eq_collarCrossDepthClass`: the
  restriction of `[B, ∂B]` at `c (z, 1 / 2)` is the image under `c` of `a' × [τ]`.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 3.3 (local orientations
  and the fundamental class of a manifold with boundary) and Section 3.B (the cross product).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory Module Set Topology Metric SymplecticGeometry

namespace TauCeti

section ClosedBall

variable {n : ℕ}

/-- **The relative fundamental class of the closed ball at an interior point, in `ℝⁿ⁺¹`.** Let
`B` be the closed unit ball of `ℝⁿ⁺¹`, with the open unit ball oriented by the standard
orientation `TauCeti.HomologicalOrientation.euclideanSpace (n + 1)`. At a point `q` of the open
ball, the restriction of the relative fundamental class `[B, ∂B]` to `Hₙ₊₁(B, B ∖ {q})`, carried
to `Hₙ₊₁(ℝⁿ⁺¹, ℝⁿ⁺¹ ∖ {q})` by the inclusion, is the local orientation at `q` selected by the
standard orientation of `ℝⁿ⁺¹` in the identity chart. -/
theorem localHomologyMap_subtypeVal_localHomologyRestriction_fundamentalClassRel_closedBall
    {q : closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1}
    (hq : ({q} : Set (closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) ⊆
      range (inclusion (ball_subset_closedBall :
        ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ⊆ closedBall 0 1))) :
    localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ))
        (⟨Subtype.val, continuous_subtypeVal⟩ :
          C(closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, EuclideanSpace ℝ (Fin (n + 1))))
        (S := {q}) (T := {(q : EuclideanSpace ℝ (Fin (n + 1)))}) (fun _ h ↦ Subtype.ext h)
        (n + 1)
      (localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ)) hq (n + 1)
        (((HomologicalOrientation.euclideanSpace (n + 1)).comap
            (TopologicalSpace.Opens.isOpenEmbedding'
              (⟨ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, isOpen_ball⟩ :
                TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n + 1)))))).fundamentalClassRel
          finrank_euclideanSpace_fin
          (.inclusion ball_subset_closedBall (isOpen_ball.preimage continuous_subtypeVal))
          (range_inclusion_ball_eq_compl 0 1) isCollared_inclusion_sphere_closedBall)) =
      ((OpenPartialHomeomorph.refl _).localOrientationOfOrientedChart
          (OpenPartialHomeomorph.mem_refl_source (q : EuclideanSpace ℝ (Fin (n + 1))))
          (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.orientation
          finrank_euclideanSpace_fin).val := by
  set R := ModuleCat.of ℤ (ULift.{0} ℤ)
  set U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨ball 0 1, isOpen_ball⟩
  have hι : IsOpenEmbedding (inclusion ball_subset_closedBall : U → closedBall _ 1) :=
    .inclusion ball_subset_closedBall (isOpen_ball.preimage continuous_subtypeVal)
  set j : C(closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, EuclideanSpace ℝ (Fin (n + 1))) :=
    ⟨Subtype.val, continuous_subtypeVal⟩
  -- Stated for a point `x` of `U` as an open set, whose orientation is the pulled-back one.
  have key : ∀ (x : U) (q : closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
      (_ : inclusion ball_subset_closedBall x = q)
      (hq : ({q} : Set (closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) ⊆
        range (inclusion ball_subset_closedBall)) (hpre : j ⁻¹' {j q} ⊆ {q}),
      localHomologyMap R j hpre (n + 1) (localHomologyRestriction R hq (n + 1)
        (((HomologicalOrientation.euclideanSpace (n + 1)).comap
          U.isOpenEmbedding').fundamentalClassRel finrank_euclideanSpace_fin hι
          (range_inclusion_ball_eq_compl 0 1) isCollared_inclusion_sphere_closedBall)) =
        ((OpenPartialHomeomorph.refl _).localOrientationOfOrientedChart
          (OpenPartialHomeomorph.mem_refl_source (j q))
          (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.orientation
          finrank_euclideanSpace_fin).val := by
    rintro x _ rfl hq hpre
    have h1 : (localHomologyIsoOfIsOpenEmbedding R hι x (n + 1)).hom ≫
        localHomologyMap R j hpre (n + 1) =
        (localHomologyIsoOfIsOpenEmbedding R U.isOpenEmbedding' x (n + 1)).hom := by
      rw [localHomologyIsoOfIsOpenEmbedding_hom, localHomologyIsoOfIsOpenEmbedding_hom,
        localHomologyMap_comp]
      exact localHomologyMap_congr R rfl _ _
    rw [HomologicalOrientation.localHomologyRestriction_fundamentalClassRel,
      HomologicalOrientation.comap_apply, IsOpenEmbedding.coe_localOrientationEquiv_symm,
      ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, h1]
    simp only [R, Iso.inv_hom_id, ConcreteCategory.id_apply]
    -- The rewrite closes the goal: `x` and `j (ι x)` are the same point of `ℝⁿ⁺¹`.
    rw [HomologicalOrientation.euclideanSpace_succ, Manifold.Orientation.euclideanSpace_eq_model,
      Manifold.Orientation.toHomologicalOrientation_model_apply]
  obtain ⟨x, hx⟩ := hq rfl
  exact key x q hx hq _

end ClosedBall

section RadialCollar

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The complement collar of the closed ball, read in `E`.** Let `w` be a point of the unit
sphere of a real normed space `E`, `z` its image in the complement `∂B` of the open unit ball in
the closed unit ball `B` (`Metric.sphereHomeomorphComplRangeInclusionBall`), `a` a local
homology class of the sphere at `w`, and `τ` a path of depths with `τ 0 < 1 / 2 < τ 1`. Then the
image under the collar `Metric.closedBallComplCollar` of the local cross product of `a`, carried
to `∂B`, with `[τ]` (`TauCeti.IsCollar.collarCrossDepthClass`), carried to `E` by the inclusion,
is the image under the radial collar `TauCeti.sphereRadialCollar` of the local cross product
`a × [τ]`. -/
theorem localHomologyMap_subtypeVal_collarCrossDepthClass_closedBallComplCollar
    (w : sphere (0 : E) 1) (k : ℕ) (τ : C(unitInterval, Ico (0 : ℝ) 1))
    (h₀ : (τ 0 : ℝ) < 1 / 2) (h₁ : 1 / 2 < (τ 1 : ℝ))
    (a : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({w} : Set _) k) :
    localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ))
        (⟨Subtype.val, continuous_subtypeVal⟩ : C(closedBall (0 : E) 1, E))
        (S := {closedBallComplCollar (sphereHomeomorphComplRangeInclusionBall _ 1 w,
          CollarModel.half)})
        (T := {(closedBallComplCollar (sphereHomeomorphComplRangeInclusionBall _ 1 w,
          CollarModel.half) : E)}) (fun _ h ↦ Subtype.ext h) (k + 1)
      (isCollar_closedBallComplCollar.collarCrossDepthClass
        (sphereHomeomorphComplRangeInclusionBall _ 1 w) k τ h₀ h₁
        (localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ))
          (sphereHomeomorphComplRangeInclusionBall (0 : E) 1).toContinuousMap
          (Homeomorph.preimage_singleton_subset_of_apply_eq rfl) k a)) =
      localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) (sphereRadialCollar E)
        (S := {(w, CollarModel.half)})
        (fun p hp ↦ sphereRadialCollar_injective ((mem_singleton_iff.1 hp).trans (by simp)))
        (k + 1)
        (localHomologyCrossAt w CollarModel.half k 1 (k + 1) rfl
          (a ⊗ₜ TopPair.singularHomologyMap
            (pathPairHom (X := TopCat.of (Ico (0 : ℝ) 1)) (B := {CollarModel.half}ᶜ) τ
              (fun h ↦ h₀.ne ((congrArg Subtype.val (mem_singleton_iff.1 h)).trans
                CollarModel.coe_half))
              (fun h ↦ h₁.ne' ((congrArg Subtype.val (mem_singleton_iff.1 h)).trans
                CollarModel.coe_half)))
            (ModuleCat.of ℤ (ULift.{0} ℤ)) 1
            (cubeRelClass (ModuleCat.of ℤ (ULift.{0} ℤ)) 1))) := by
  have hc := isCollar_closedBallComplCollar (E := E)
  rw [IsCollar.collarCrossDepthClass_apply]
  have hcpre : (⟨closedBallComplCollar, hc.isOpenEmbedding.continuous⟩ :
      C(_, closedBall (0 : E) 1)) ⁻¹'
        {closedBallComplCollar (sphereHomeomorphComplRangeInclusionBall 0 1 w, CollarModel.half)} ⊆
        {(sphereHomeomorphComplRangeInclusionBall 0 1 w, CollarModel.half)} :=
    fun _ h ↦ hc.isOpenEmbedding.injective h
  rw [← localHomologyMap_def _ _ hcpre]
  -- Naturality of the local cross product along the product of the homeomorphism of the sphere
  -- with `∂B` and the identity of `[0, 1)`.
  have hg : ⇑(ContinuousMap.id (Ico (0 : ℝ) 1)) ⁻¹' {CollarModel.half} ⊆ {CollarModel.half} := by
    simp
  have hnat := fun b ↦ localHomologyMap_tensorHom_localHomologyMap_localHomologyCrossAt_apply
    (sphereHomeomorphComplRangeInclusionBall (0 : E) 1).toContinuousMap
    (ContinuousMap.id (Ico (0 : ℝ) 1)) (Homeomorph.preimage_singleton_subset_of_apply_eq rfl) hg
    k 1 (k + 1) rfl (a ⊗ₜ b)
  have hid : ∀ b, localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ))
      (ContinuousMap.id (Ico (0 : ℝ) 1)) hg 1 b = b := fun b ↦
    (ConcreteCategory.congr_hom (localHomologyMap_eq_id _ rfl _ 1) b).trans
      (ConcreteCategory.id_apply b)
  simp only [ModuleCat.MonoidalCategory.tensorHom_tmul, hid] at hnat
  rw [hnat, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply]
  have hcomp : ((⟨Subtype.val, continuous_subtypeVal⟩ : C(closedBall (0 : E) 1, E)).comp
      (⟨closedBallComplCollar, hc.isOpenEmbedding.continuous⟩ :
        C(_, closedBall (0 : E) 1))).comp
      ((sphereHomeomorphComplRangeInclusionBall (0 : E) 1).toContinuousMap.prodMap
        (ContinuousMap.id _)) =
      sphereRadialCollar E := by
    ext p
    simp
  -- Term-mode steps: `rw` does not find these maps of local homology in the goal, whose
  -- preimage proofs agree with the lemma's only up to unfolding.
  refine ConcreteCategory.congr_hom ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (localHomologyMap_comp _ _ _ _ _ _)).trans
      ((localHomologyMap_comp _ _ _ _ _ _).trans (localHomologyMap_congr _ hcomp _ _)))) _

end RadialCollar

variable {n : ℕ}

attribute [local instance] finrank_euclideanSpace_fin_succ_fact

/-- **The relative fundamental class of the closed ball at a collar point.** Let `B` be the
closed unit ball of `ℝⁿ⁺²`, with the open unit ball `U` oriented by the standard orientation
`TauCeti.HomologicalOrientation.euclideanSpace (n + 2)`, and `[B, ∂B]` its relative fundamental
class, where `∂B` is the complement of the range of the inclusion `U → B`, collared by
`c = Metric.closedBallComplCollar`, `(z, t) ↦ (1 - t) • z`. Let `w` be a point of the unit
sphere, `z` its image in `∂B` (`Metric.sphereHomeomorphComplRangeInclusionBall`), and `τ` a path
of depths with `τ 0 < 1 / 2 < τ 1`. Then the restriction of `[B, ∂B]` to the local homology of
`B` at `c (z, 1 / 2)` is the image under `c` of the local cross product `a' × [τ]`
(`TauCeti.IsCollar.collarCrossDepthClass`), where `a'` is the local orientation of the sphere at
`w` selected by the oriented stereographic chart `SymplecticGeometry.orientedStereographic o w`,
for the standard orientation `o` of `ℝⁿ⁺²`, and the standard orientation of `ℝⁿ⁺¹`, carried to
`∂B` at `z`. -/
theorem localHomologyRestriction_fundamentalClassRel_closedBall_eq_collarCrossDepthClass
    (w : sphere (0 : EuclideanSpace ℝ (Fin (n + 1 + 1))) 1) (τ : C(unitInterval, Ico (0 : ℝ) 1))
    (h₀ : (τ 0 : ℝ) < 1 / 2) (h₁ : 1 / 2 < (τ 1 : ℝ)) :
    localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ))
        (singleton_subset_iff.2 (notMem_compl_iff.1
          (isCollar_closedBallComplCollar.apply_half_notMem
            (sphereHomeomorphComplRangeInclusionBall (0 : EuclideanSpace ℝ (Fin (n + 1 + 1))) 1
              w))))
        (n + 1 + 1)
      (((HomologicalOrientation.euclideanSpace (n + 1 + 1)).comap
          (TopologicalSpace.Opens.isOpenEmbedding'
            (⟨ball (0 : EuclideanSpace ℝ (Fin (n + 1 + 1))) 1, isOpen_ball⟩ :
              TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n + 1 + 1)))))).fundamentalClassRel
        finrank_euclideanSpace_fin
        (.inclusion ball_subset_closedBall (isOpen_ball.preimage continuous_subtypeVal))
        (range_inclusion_ball_eq_compl 0 1) isCollared_inclusion_sphere_closedBall) =
      isCollar_closedBallComplCollar.collarCrossDepthClass
        (sphereHomeomorphComplRangeInclusionBall _ 1 w) (n + 1) τ h₀ h₁
        (localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ))
          (sphereHomeomorphComplRangeInclusionBall
            (0 : EuclideanSpace ℝ (Fin (n + 1 + 1))) 1).toContinuousMap
          (Homeomorph.preimage_singleton_subset_of_apply_eq rfl) (n + 1)
          ((orientedStereographic
              (EuclideanSpace.basisFun (Fin (n + 1 + 1)) ℝ).toBasis.orientation
              w).localOrientationOfOrientedChart (mem_orientedStereographic_source _ w)
            (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.orientation
            finrank_euclideanSpace_fin).val) := by
  set E := EuclideanSpace ℝ (Fin (n + 1 + 1))
  have hq : ({closedBallComplCollar (sphereHomeomorphComplRangeInclusionBall (0 : E) 1 w,
      CollarModel.half)} : Set (closedBall (0 : E) 1)) ⊆
      range (inclusion (ball_subset_closedBall : ball (0 : E) 1 ⊆ closedBall 0 1)) :=
    singleton_subset_iff.2 (notMem_compl_iff.1
      (isCollar_closedBallComplCollar.apply_half_notMem _))
  -- The inclusion `B → E` is injective on local homology at a point of the open ball, since the
  -- open ball is open in both.
  have hinj : ∀ (q : closedBall (0 : E) 1)
      (_ : ({q} : Set (closedBall (0 : E) 1)) ⊆
        range (inclusion (ball_subset_closedBall : ball (0 : E) 1 ⊆ closedBall 0 1))),
      Function.Injective (localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ))
        (⟨Subtype.val, continuous_subtypeVal⟩ : C(closedBall (0 : E) 1, E))
        (S := {q}) (T := {(q : E)}) (fun _ h ↦ Subtype.ext h) (n + 1 + 1)) := by
    intro q hq
    obtain ⟨x, rfl⟩ := hq rfl
    have hι : IsOpenEmbedding (inclusion (ball_subset_closedBall :
        ball (0 : E) 1 ⊆ closedBall 0 1)) :=
      .inclusion ball_subset_closedBall (isOpen_ball.preimage continuous_subtypeVal)
    have := isIso_localHomologyMap_singleton_of_isOpenEmbedding_comp
      (ModuleCat.of ℤ (ULift.{0} ℤ)) (j := ⟨_, hι.continuous⟩) hι
      ⟨Subtype.val, continuous_subtypeVal⟩ isOpen_ball.isOpenEmbedding_subtypeVal x
      (fun _ h ↦ Subtype.ext h) (n + 1 + 1)
    exact (ModuleCat.mono_iff_injective _).1 inferInstance
  refine hinj _ hq
    ((localHomologyMap_subtypeVal_localHomologyRestriction_fundamentalClassRel_closedBall
      hq).trans ?_)
  rw [localHomologyMap_subtypeVal_collarCrossDepthClass_closedBallComplCollar]
  -- The radial collar computation, at any name `p` of the point `(1 / 2) • w`.
  have hrad : ∀ (p : E) (_ : (1 / 2 : ℝ) • (w : E) = p)
      (h : sphereRadialCollar E ⁻¹' {p} ⊆ {(w, CollarModel.half)}),
      ((OpenPartialHomeomorph.refl E).localOrientationOfOrientedChart
          (OpenPartialHomeomorph.mem_refl_source p)
          (EuclideanSpace.basisFun (Fin (n + 1 + 1)) ℝ).toBasis.orientation
          finrank_euclideanSpace_fin).val =
      localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) (sphereRadialCollar E) h (n + 1 + 1)
        (localHomologyCrossAt w CollarModel.half (n + 1) 1 (n + 1 + 1) rfl
          (((orientedStereographic
              (EuclideanSpace.basisFun (Fin (n + 1 + 1)) ℝ).toBasis.orientation
              w).localOrientationOfOrientedChart (mem_orientedStereographic_source _ w)
            (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.orientation
            finrank_euclideanSpace_fin).val ⊗ₜ
          TopPair.singularHomologyMap
            (pathPairHom (X := TopCat.of (Ico (0 : ℝ) 1)) (B := {CollarModel.half}ᶜ) τ
              (fun h ↦ h₀.ne ((congrArg Subtype.val (mem_singleton_iff.1 h)).trans
                CollarModel.coe_half))
              (fun h ↦ h₁.ne' ((congrArg Subtype.val (mem_singleton_iff.1 h)).trans
                CollarModel.coe_half)))
            (ModuleCat.of ℤ (ULift.{0} ℤ)) 1
            (cubeRelClass (ModuleCat.of ℤ (ULift.{0} ℤ)) 1))) := by
    rintro _ rfl _
    exact (localHomologyMap_sphereRadialCollar_localHomologyCrossAt_pathPairHom w τ h₀ h₁).symm
  exact hrad _ (by simp [CollarModel.coe_half]; norm_num) _

end TauCeti

end
