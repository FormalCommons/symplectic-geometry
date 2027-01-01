/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubblingLimit.Basic
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.TrivialComponent
import SymplecticGeometry.Geometry.Manifold.Instances.OnePoint.AffineChart
import TauCeti.SetTheory.Cardinal.Finite

/-!
# The trajectory of a bubbling limit is stable

The data `L` of a bubbling limit of type `(σ, γx, γy, β)` assemble into a Floer trajectory
`SymplecticGeometry.Floer.BubblingLimit.toTrajectory`. This file shows that this trajectory is
stable, so that its isomorphism class is a point of `trajectoryModuli σ γx γy β`.

The proof goes through the criterion
`SymplecticGeometry.Floer.Trajectory.isStable_iff_forall_trivial`: every trivial component of the
domain must carry at least three special points.

* A trivial component that is the level `a` of the tree at `x` has a constant sphere, so by the
  clause `isStable` of the field `isStablePseudoholomorphic` the level `a` has two distinct
  children `b₁`, `b₂`. Their points `w b₁`, `w b₂` are distinct (`BubbleLevelTree.injOn_w`) and
  finite, and with `∞` they are three special points of the sphere
  (`BubbleLevelTree.specialPoints_treeCurve`).
* A trivial cylinder `i` has a constant flow line and a map that does not depend on `s`, so by
  the field `nonempty_of_cylinderMap_eq` some tree is attached to it at a point `p ∈ Z i`; the
  points `0`, `∞` and `e^{2π(s + i t)}` for `p = (s, t)` are three special points of the cylinder
  (`TrajectoryDomain.specialPoints_chainAttachTreesEquiv_inl`).

## Main results

* `SymplecticGeometry.Floer.BubblingLimit.two_lt_encard_specialPoints_componentEquiv_inr`,
  `SymplecticGeometry.Floer.BubblingLimit.two_lt_encard_specialPoints_componentEquiv_inl`: a
  trivial sphere, and a trivial cylinder, of the trajectory carry three special points or more.
* `SymplecticGeometry.Floer.BubblingLimit.isStable_toTrajectory`: the trajectory of a bubbling
  limit is stable; `ObjectProperty.IsoClasses.mk L.toTrajectory L.isStable_toTrajectory` is then
  its point of `trajectoryModuli σ γx γy β`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10, for Floer trajectories and their limits.
* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Section 5.3, for bubble trees.
-/

public section

open Set TauCeti
open scoped OnePoint
open Complex (equivRealProdCLM)

namespace SymplecticGeometry.Floer

namespace BubblingLimit

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {n : ℕ}
  {σ : JHSimplex ω n}
  {γx : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1}
  {γy : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1}
  {β : CylinderClass (periodicSolutionLoop γy) (periodicSolutionLoop γx)}
  (L : BubblingLimit σ γx γy β)

/-- **A trivial sphere of the trajectory of a bubbling limit has three special points or more**:
if the component of the level `a` of the tree at `x` is trivial, its sphere is constant, so `a`
has two children or more, whose points and `∞` are special points of that sphere. -/
theorem two_lt_encard_specialPoints_componentEquiv_inr (x : (i : Fin (L.k + 1)) × L.Z i)
    (a : (L.tree x).ι) (h : L.toTrajectory.IsTrivialComponent (L.componentEquiv (.inr ⟨x, a⟩))) :
    2 < (L.domain.marking.specialPoints (L.componentEquiv (.inr ⟨x, a⟩))).encard := by
  have hv := L.componentEquiv_inr_notMem_range_cylinders x a
  have hc := (L.toPreTrajectory.isTrivialComponent_iff_of_notMem_range hv).1 h
  rw [coe_sphereMap_toPreTrajectory] at hc
  have h2 := (L.isStablePseudoholomorphic x).isStable.two_le_natCard a hc
  have : Nontrivial {b // (L.tree x).parent b = some a} :=
    Finite.one_lt_card_iff_nontrivial.1 h2
  obtain ⟨⟨b₁, hb₁⟩, ⟨b₂, hb₂⟩, hne⟩ := exists_pair_ne {b // (L.tree x).parent b = some a}
  rw [TrajectoryDomain.specialPoints_chainAttachTreesEquiv_inr,
    BubbleLevelTree.specialPoints_treeCurve]
  set f : (L.tree x).ι → OnePoint ℂ := fun b ↦ ((equivRealProdCLM.symm ((L.tree x).w b) : ℂ))
  have hf : f b₁ ≠ f b₂ := fun h ↦ hne (Subtype.ext ((L.tree x).injOn_w a hb₁ hb₂
    (OnePoint.isOpenEmbedding_coe_equivRealProdCLM_symm.injective h)))
  refine (by norm_num : (2 : ℕ∞) < 3).trans_le ?_
  rw [← ENat.card_coe_set_eq]
  exact ENat.three_le_card_of_ne (a := ⟨∞, mem_insert _ _⟩)
    (b := ⟨f b₁, .inr (mem_image_of_mem f hb₁)⟩) (c := ⟨f b₂, .inr (mem_image_of_mem f hb₂)⟩)
    (fun h ↦ OnePoint.coe_ne_infty _ (congrArg Subtype.val h).symm)
    (fun h ↦ OnePoint.coe_ne_infty _ (congrArg Subtype.val h).symm)
    (fun h ↦ hf (congrArg Subtype.val h))

/-- **A trivial cylinder of the trajectory of a bubbling limit has three special points or
more**: if the cylinder of the level `i` is trivial, a tree is attached to it at a point of
coordinates `p ∈ Z i`, and that point, `0` and `∞` are special points of the cylinder. -/
theorem two_lt_encard_specialPoints_componentEquiv_inl (i : Fin (L.k + 1))
    (h : L.toTrajectory.IsTrivialComponent (L.componentEquiv (.inl i))) :
    2 < (L.domain.marking.specialPoints (L.componentEquiv (.inl i))).encard := by
  rw [← L.cylinders_domain i] at h
  obtain ⟨hℓ, hu⟩ := (L.toPreTrajectory.isTrivialComponent_cylinders_iff _).1 h
  -- The reading lemmas are used as terms: `rw` cannot see that the domain of `L.toPreTrajectory`
  -- is `L.domain`. The flow line needs none, since `flowLine_toPreTrajectory` is `rfl`; and
  -- `Fin.cast _ (Fin.cast _ i)` is `i` by eta for `Fin`.
  obtain ⟨p, hp⟩ := L.nonempty_of_cylinderMap_eq i hℓ fun s s' t ↦
    (congrFun (L.cylinderMap_toPreTrajectory _) (s, t)).symm.trans
      ((hu s s' t).trans (congrFun (L.cylinderMap_toPreTrajectory _) (s', t)))
  rw [TrajectoryDomain.specialPoints_chainAttachTreesEquiv_inl]
  refine (by norm_num : (2 : ℕ∞) < 3).trans_le ?_
  rw [← ENat.card_coe_set_eq]
  exact ENat.three_le_card_of_ne (a := ⟨((0 : ℂ) : OnePoint ℂ), .inl (.inl rfl)⟩)
    (b := ⟨∞, .inl (.inr rfl)⟩) (c := ⟨_, .inr ⟨p, hp, rfl⟩⟩)
    (fun h ↦ OnePoint.coe_ne_infty _ (congrArg Subtype.val h))
    (fun h ↦ Complex.cylinderExp_ne_zero p (OnePoint.coe_injective (congrArg Subtype.val h)).symm)
    (fun h ↦ OnePoint.coe_ne_infty _ (congrArg Subtype.val h).symm)

/-- **The trajectory of a bubbling limit is stable**: every trivial component of its domain
carries three special points or more. -/
theorem isStable_toTrajectory [I.Boundaryless] : L.toTrajectory.IsStable := by
  rw [Trajectory.isStable_iff_forall_trivial]
  intro v hv
  rw [StableCurve.TreeCurve.specialPoints_markingSumEmpty]
  obtain ⟨c | ⟨x, a⟩, rfl⟩ := L.componentEquiv.surjective v
  · exact L.two_lt_encard_specialPoints_componentEquiv_inl c hv
  · exact L.two_lt_encard_specialPoints_componentEquiv_inr x a hv

end BubblingLimit

end SymplecticGeometry.Floer

end
