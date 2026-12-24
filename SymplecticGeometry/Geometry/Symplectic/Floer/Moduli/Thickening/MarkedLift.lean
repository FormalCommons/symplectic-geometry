/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.GromovTopology
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.ExtraMarks
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.ExtraMark

/-!
# Every stable thickened trajectory can be marked

A stable thickened Floer trajectory is the thickened trajectory of a marked thickened trajectory
(`SymplecticGeometry.Floer.MarkedThickenedTrajectory.exists_toThickenedTrajectory_eq`). Its marks
are built on the domain in one step
(`TauCeti.NodalGluing.Marking.exists_reindex_inl_eq_subset_range_le_encard_specialPoints`): the
extra marks of all data, carried into the domain by the inclusions of their segments, are among
the new marks, and three new marks on every component make the domain stable. Each extra mark of
a datum lies in the punctured domain
(`Floer.ThickenedTrajectory.mk_segmentIncl_marking_point_inr_mem_punctured`), so it is not a mark
of the domain, and it is not a node of the domain
(`Floer.TrajectoryDomain.segmentIncl_notMem_flagPointSet`), as the marking requires. Two data may
have an extra mark at the same point, and then the labels `pos` of both are the same mark.

So every class of the thickened space is in the range of some
`SymplecticGeometry.Floer.thickenedModuli.forgetMarks r'`
(`SymplecticGeometry.Floer.thickenedModuli.exists_forgetMarks_eq`).

The proofs follow those of `SymplecticGeometry.Floer.MarkedTrajectory.exists_toTrajectory_eq` and
`SymplecticGeometry.Floer.exists_forgetMarks_eq` for Floer trajectories, with the extra marks of the
data added.

## Main results

* `SymplecticGeometry.Floer.MarkedThickenedTrajectory.exists_toThickenedTrajectory_eq`: every
  stable thickened trajectory is the thickened trajectory of a marked one.
* `SymplecticGeometry.Floer.thickenedModuli.exists_forgetMarks_eq`: every class of the thickened
  space is the image of a class of marked thickened trajectories under forgetting the marks.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Definition 10.3.2, the thickened Floer trajectories and
  the extra marks of their data.
-/

public section

open AlgebraicTopology CategoryTheory HomotopyGroup TauCeti TauCeti.NodalGluing Set

namespace SymplecticGeometry.Floer

open StableCurve

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E E} {M : Type} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {n : ℕ}
  [I.Boundaryless] [CompactSpace M] [T2Space M] {hω : ω.IsSymplectic}
  {area : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {harea : ∀ y a, area (hurewiczIntHom M y 1 a) =
    sphereIntegralHom y (SmoothForm.isSmoothForm_of_leInfty ω 1)
      ((SmoothForm.isClosed_def ω).1 hω.isClosed) a}
  {chern : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {hc : ∀ y a, chern (hurewiczIntHom M y 1 a) = hω.isNondegenerate.firstChernHom y a}
  {σ : JHSimplex ω n} {p : DiscCappedOrbit ω (σ.vertexH 0)}
  {q : DiscCappedOrbit ω (σ.vertexH (Fin.last n))}
  {β : CylinderClass (periodicSolutionLoop q.solution) (periodicSolutionLoop p.solution)}
  {h : TrajectoryActionLT hω harea σ p q}
  {𝔰 : Stratum (trajectoryTriple hω harea hc σ p q h)}
  {A : Finset (Stratum.atlasIndex (fun t ↦ ThickeningDatum ω t.n) 𝔰)}

namespace MarkedThickenedTrajectory

/-- **Every stable thickened trajectory can be marked.** A stable thickened trajectory is the
thickened trajectory of a marked thickened trajectory with some number `r'` of extra marks: the
extra marks of all data, carried into the domain by the inclusions of their segments, and three
new marks on every component of the domain, away from its special points. -/
theorem exists_toThickenedTrajectory_eq {x : ThickenedTrajectory σ p q β h 𝔰 A} (hx : x.IsStable) :
    ∃ (r' : ℕ) (y : MarkedThickenedTrajectory σ p q β h 𝔰 A r'), y.toThickenedTrajectory = x := by
  -- The extra marks of the data, as points of the normalization of the domain.
  let g : (Σ α : A, Fin α.val.2.r) → Σ _ : x.domain.V, OnePoint ℂ := fun l ↦
    x.domain.segmentIncl (x.start l.1) (x.stop l.1) (x.start_lt_stop l.1)
      ((x.marking l.1).point (.inr l.2))
  have hg (l : Σ α : A, Fin α.val.2.r) :
      g l ∉ flagPointSet x.domain.data ∧ ∀ l', g l ≠ x.domain.marking.point l' := by
    have hp := x.mk_segmentIncl_marking_point_inr_mem_punctured l.1 l.2
    refine ⟨TrajectoryDomain.segmentIncl_notMem_flagPointSet _
      ((x.marking l.1).point_notMem_flagPointSet _) hp, fun l' hl' ↦ ?_⟩
    exact x.domain.mk_marking_point_notMem_punctured l' (hl' ▸ hp)
  obtain ⟨r', m, hm, hS, h3⟩ :=
    x.domain.marking.exists_reindex_inl_eq_subset_range_le_encard_specialPoints (finite_range g)
      (fun _ ⟨l, hl⟩ ↦ hl ▸ hg l) 3
  choose pos hpos using fun l ↦ hS (mem_range_self (f := g) l)
  refine ⟨r', ⟨x, hx, m, fun l ↦ ?_, (TreeCurve.isStable_iff_forall_two_lt_encard _).2 fun v ↦
    lt_of_lt_of_le (by norm_num) (h3 v), pos, fun α k ↦ hpos ⟨α, k⟩⟩, rfl⟩
  rw [← hm, Marking.point_reindex, Function.Embedding.inl_apply]

end MarkedThickenedTrajectory

namespace thickenedModuli

/-- **Every class of the thickened space is in the range of forgetting the marks** of the classes
of marked thickened trajectories with some number `r'` of extra marks. -/
theorem exists_forgetMarks_eq (c : thickenedModuli σ p q β h 𝔰 A) :
    ∃ (r' : ℕ) (d : markedThickenedModuli σ p q β h 𝔰 A r'), forgetMarks r' d = c := by
  induction c using ObjectProperty.IsoClasses.ind with | h x hx => ?_
  obtain ⟨r', y, rfl⟩ := MarkedThickenedTrajectory.exists_toThickenedTrajectory_eq hx
  exact ⟨r', Groupoid.IsoClasses.mk y, forgetMarks_mk y⟩

end thickenedModuli

end SymplecticGeometry.Floer

end
