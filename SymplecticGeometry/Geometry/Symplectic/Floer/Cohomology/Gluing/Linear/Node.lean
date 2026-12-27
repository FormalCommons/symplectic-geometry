/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.Weighted.Realization
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Sobolev.PointValues
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.Parent
import TauCeti.LinearAlgebra.Dimension.Pi

/-!
# The node conditions of the weighted domain are independent

The domain `ThickenedTrajectory.sobolevDomain Φ 𝒜 κ p` of the weighted realization of the
linearization of a thickened Floer trajectory `x` is cut out of the product of the weighted spaces
by the vanishing of the node differences `ThickenedTrajectory.sobolevNodeDiffL Φ 𝒜 κ p`, one
vector of the model space `E` of `M` for each node of the punctured domain, and by a condition on
the directions of the flow lines. This file shows that the node differences are onto, so that
the node conditions are independent and cut out `dim M` dimensions for each sphere of the domain.

The nodes of the punctured domain are in bijection with the spheres
(`TrajectoryDomain.parentFlagEquiv`): each sphere has exactly one node towards the cylinders,
along its branch `TrajectoryDomain.parentDart` towards the cylinder to which it is attached, and
every node of the punctured domain is of this form. To reach a given family of differences, take
the zero section on the cylinders, and on each sphere a Sobolev section that takes the wanted
difference, with its sign, at the point of its node towards the cylinders, and vanishes at the
other nodes on that sphere (`TauCeti.SobolevSection.exists_forall_toSection_eq_of_finite`). At a
node, the side farther from the cylinders then carries the wanted difference and the other side
the value `0`.

## Main results

* `ThickenedTrajectory.sobolevNodeDiffL_surjective`: the node differences are onto.
* `ThickenedTrajectory.finrank_range_sobolevNodeDiffL`: their rank is `dim M` times the number of
  spheres.

## The model space

Unlike `Gluing/Linear/Grading.lean` and `Moduli/Thickening/Stratum.lean`, which allow any model
space `H`, this file takes `I : ModelWithCorners ℝ E E`: its statements are about the thickened
trajectories of `Moduli/Thickening/Basic.lean` (`ThickenedTrajectory`), which are defined only over
such a model. So they apply to what `Grading.lean` gives only when `H = E`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10 and Appendix C.
-/

public noncomputable section

open Set TauCeti

namespace SymplecticGeometry

namespace Floer

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E E} {M : Type} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {n : ℕ}
  [I.Boundaryless] [CompactSpace M] [T2Space M] {hω : ω.IsSymplectic}
  {R : ReferenceLoops I ω} {c : ZerothHomotopy C(AddCircle (1 : ℝ), M)}

open scoped ENNReal

namespace ThickenedTrajectory

variable {σ : JHSimplex ω n} {p : LoopCappedOrbit R (σ.vertexH 0) c}
  {q : LoopCappedOrbit R (σ.vertexH (Fin.last n)) c}
  {β : CylinderClass (periodicSolutionLoop q.solution) (periodicSolutionLoop p.solution)}
  {h} {𝔰 : Stratum (trajectoryTriple hω σ p q h)}
  {A : Finset (Stratum.atlasIndex (fun t ↦ ThickeningDatum ω t.n) 𝔰)}
  {x : ThickenedTrajectory σ p q β h 𝔰 A}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

open MeasureTheory NodalGluing Module
open scoped ContDiff Manifold TauCeti.ComplexManifold VectorBundle.ComplexToReal

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (Module.finrank ℝ E = 2 * Module.finrank ℂ G)]
  {f : ∀ _ : {a : x.domain.V // a ∉ range x.domain.cylinders}, C^∞⟮𝓘(ℝ, ℂ), OnePoint ℂ; I, M⟯}
  (Φ : ∀ i, x.CylinderFrame i F)
  (𝒜 : ∀ a, FiniteBundleAtlas ℂ (OnePoint ℂ) G
    ((σ.J ((x.flowLine (x.domain.attachedIndex a.val)).curve
      (OnePoint.cylinderCoord (x.domain.attachmentPoint a.val)).1)).pullbackComplexStructure
        (f a)).Fiber)
  (κ : ℝ → ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (2 < p)]

/-- **The node differences are onto.** For `2 < p`, every family of vectors of `E`, one for each
node of the punctured domain, is the family of differences
`ThickenedTrajectory.sobolevNodeDiffL Φ 𝒜 κ p` of the values at the two points of each node of
some element of the product of the weighted spaces. -/
theorem sobolevNodeDiffL_surjective : Function.Surjective (sobolevNodeDiffL Φ 𝒜 κ p) := by
  classical
  intro y
  -- The wanted value on the sphere `a` at the point of its node towards the cylinders.
  let g : {a // a ∉ range x.domain.cylinders} → E := fun a ↦
    if (x.domain.parentDart a).2 then -y (x.domain.parentFlagEquiv a)
    else y (x.domain.parentFlagEquiv a)
  -- The section on each sphere: `g a` there, read in its fibre, and `0` at its other nodes.
  have hξ : ∀ a : {a // a ∉ range x.domain.cylinders}, ∃ ξ : SobolevSection (𝒜 a) volume p 1,
      ∀ z ∈ Sigma.mk a.val ⁻¹' range (flagPoint x.domain.data),
        SobolevSection.toSection ξ z =
          if z = (flagPoint x.domain.data (x.domain.parentDart a)).2 then
            ((σ.J ((x.flowLine (x.domain.attachedIndex a.val)).curve
              (OnePoint.cylinderCoord (x.domain.attachmentPoint a.val)).1)).pullbackFiberEquivModel
                (f a) z).symm (g a)
          else 0 := fun a ↦ by
    have : IsManifold 𝓘(ℝ, ℂ) ((1 : ℕ) : WithTop ℕ∞) (OnePoint ℂ) := by
      rw [Nat.cast_one]; infer_instance
    obtain ⟨ξ, hξ⟩ := SobolevSection.exists_forall_toSection_eq_of_finite (A := 𝒜 a)
      (μ := volume) (p := p) (k := 1)
      ((Set.finite_range (flagPoint x.domain.data)).preimage
        (f := Sigma.mk (β := fun _ : x.domain.V ↦ OnePoint ℂ) a.val) sigma_mk_injective.injOn)
      fun z ↦ if z = (flagPoint x.domain.data (x.domain.parentDart a)).2 then
        ((σ.J ((x.flowLine (x.domain.attachedIndex a.val)).curve
          (OnePoint.cylinderCoord (x.domain.attachmentPoint a.val)).1)).pullbackFiberEquivModel
            (f a) z).symm (g a)
      else 0
    exact ⟨ξ, hξ⟩
  choose ξ hξ using hξ
  -- The value at a point of a sphere.
  have hval : ∀ (a : {a // a ∉ range x.domain.cylinders}) (z : OnePoint ℂ),
      sobolevEvalL Φ 𝒜 κ p ⟨a.val, z⟩ ((0, ξ, 0, 0) : SobolevProduct F 𝒜 p) =
        (σ.J ((x.flowLine (x.domain.attachedIndex a.val)).curve
          (OnePoint.cylinderCoord (x.domain.attachmentPoint a.val)).1)).pullbackFiberEquivModel
            (f a) z (SobolevSection.toSection (ξ a) z) := fun a z ↦
    sobolevEvalL_of_notMem_range Φ 𝒜 κ p (z := ⟨a.val, z⟩) a.property _
  -- At the node of a sphere towards the cylinders, the value is `g` of that sphere.
  have hparent : ∀ a, sobolevEvalL Φ 𝒜 κ p (flagPoint x.domain.data (x.domain.parentDart a))
      ((0, ξ, 0, 0) : SobolevProduct F 𝒜 p) = g a := fun a ↦ by
    have hfp : flagPoint x.domain.data (x.domain.parentDart a) =
        ⟨a.val, (flagPoint x.domain.data (x.domain.parentDart a)).2⟩ :=
      Sigma.ext (TrajectoryDomain.src_parentDart a) HEq.rfl
    rw [hfp, hval, hξ a _ (by rw [mem_preimage, ← hfp]; exact mem_range_self _), ite_eq_left rfl,
      ContinuousLinearEquiv.apply_symm_apply]
  -- At a flag point that is no sphere's node towards the cylinders, the value is `0`.
  have hzero : ∀ e : x.domain.Flag × Bool, (∀ a, x.domain.parentDart a ≠ e) →
      sobolevEvalL Φ 𝒜 κ p (flagPoint x.domain.data e) ((0, ξ, 0, 0) : SobolevProduct F 𝒜 p) =
        0 := by
    intro e he
    by_cases hc : (flagPoint x.domain.data e).1 ∈ range x.domain.cylinders
    · rw [sobolevEvalL_apply_of_mem_range Φ 𝒜 κ p hc]
      simp
    · have hfp : flagPoint x.domain.data e =
          ⟨(⟨_, hc⟩ : {a // a ∉ range x.domain.cylinders}).val, (flagPoint x.domain.data e).2⟩ :=
        rfl
      rw [hfp, hval, hξ _ _ (by rw [mem_preimage, ← hfp]; exact mem_range_self _), ite_eq_right,
        map_zero]
      intro hz
      refine he ⟨_, hc⟩ (flagPoint_injective x.domain.data ?_).symm
      exact Sigma.ext (TrajectoryDomain.src_parentDart ⟨_, hc⟩).symm (heq_of_eq hz)
  refine ⟨(0, ξ, 0, 0), funext fun e ↦ ?_⟩
  -- The node `e` is that of the sphere `a`, on the side `b` of its flag pair.
  obtain ⟨a, rfl⟩ := x.domain.parentFlagEquiv.surjective e
  obtain ⟨b, hb⟩ : ∃ b, (x.domain.parentDart a).2 = b := ⟨_, rfl⟩
  have hpd : x.domain.parentDart a = ((x.domain.parentFlagEquiv a : x.domain.Flag), b) :=
    Prod.ext (TrajectoryDomain.coe_parentFlagEquiv a).symm hb
  have hrev : ∀ v, x.domain.parentDart v ≠ ((x.domain.parentFlagEquiv a : x.domain.Flag), !b) :=
    fun v hv ↦ TrajectoryDomain.parentDart_ne_rev_parentDart a v (by rw [hv, hpd]; rfl)
  have hga : g a = if b then -y (x.domain.parentFlagEquiv a) else y (x.domain.parentFlagEquiv a) :=
    by rw [← hb]
  rw [sobolevNodeDiffL_apply]
  cases b
  · rw [← hpd, hparent, hzero (_, true) hrev, hga, ite_eq_right Bool.false_ne_true, sub_zero]
  · rw [← hpd, hparent, hzero (_, false) hrev, hga, ite_eq_left rfl, zero_sub, neg_neg]

/-- **The rank of the node differences.** For `2 < p`, the node differences
`ThickenedTrajectory.sobolevNodeDiffL Φ 𝒜 κ p` have rank `dim M` times the number of spheres of
the domain: they are onto (`sobolevNodeDiffL_surjective`), and there is one node of the punctured
domain for each sphere (`TrajectoryDomain.parentFlagEquiv`). -/
theorem finrank_range_sobolevNodeDiffL :
    finrank ℝ (sobolevNodeDiffL Φ 𝒜 κ p).range =
      finrank ℝ E * Nat.card {a : x.domain.V // a ∉ range x.domain.cylinders} := by
  rw [LinearMap.range_eq_top.2 (sobolevNodeDiffL_surjective Φ 𝒜 κ p), finrank_top,
    Module.finrank_fun_eq_nat_card_mul, Nat.card_congr x.domain.parentFlagEquiv.symm, mul_comm]

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
