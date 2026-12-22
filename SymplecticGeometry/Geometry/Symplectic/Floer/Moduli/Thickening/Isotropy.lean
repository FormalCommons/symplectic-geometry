/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Basic
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.SegmentSymmetry
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.Isotropy

/-!
# Stability of thickened trajectories from the symmetries of each component

A thickened trajectory `x` is stable when it has finitely many automorphisms
(`SymplecticGeometry.Floer.ThickenedTrajectory.IsStable`). An automorphism of `x` is an
automorphism of the domain that intertwines the map `w` of the pre-trajectory, so it lies in the
isotropy group of `w` extended to the normalization
(`SymplecticGeometry.Floer.PreTrajectory.normalizationMap`), and that also fixes each extra mark
of each datum (`SymplecticGeometry.Floer.ThickenedTrajectory.KeepsThickening`). On a component in
the segment of a datum, the isotropy group of `w` alone may be infinite: only the extra marks
make the symmetries there finitely many. So the stability of `x` is checked here one component at
a time, for the diffeomorphisms of the component that fix its special points, preserve `w` and fix
the extra marks on it.

From this follows a criterion in terms of special points, the thickened analogue of
`SymplecticGeometry.Floer.Trajectory.isStable_of_forall_two_lt_encard_specialPoints`, whose proof
it follows. On a component in the segment of a datum, only the identity fixes the special points
and the extra marks of the datum
(`SymplecticGeometry.Floer.ThickenedTrajectory.finite_setOf_forall_marking_point_inr`). On a
component in no segment the perturbation terms vanish, so the map solves the unperturbed equations
there, and the cases of the trajectory criterion apply: a trivial component by the hypothesis
(Tau Ceti's `Diffeomorph.finite_fixingSubgroup_iff_two_lt_encard`), a cylinder that is not
trivial by `SymplecticGeometry.Floer.PreTrajectory.eq_one_of_normalizationMap_eq`, and a sphere
that is not trivial by
`PreTrajectory.finite_setOf_normalizationMap_eq_of_not_isTrivialComponent`, since that sphere is
pseudoholomorphic
(`SymplecticGeometry.Floer.ThickenedTrajectory.isPseudoholomorphic_sphere_of_forall_notMem`).

## Main results

* `SymplecticGeometry.Floer.ThickenedTrajectory.isStable_of_forall_finite_setOf`: if on every
  component of the domain only finitely many diffeomorphisms fixing the special points preserve
  the map `w` and fix every extra mark on that component, the thickened trajectory is stable.
* `SymplecticGeometry.Floer.ThickenedTrajectory.isStable_of_forall_two_lt_encard_specialPoints`:
  if every component of the domain that lies in the segment of no datum, and on which the data
  are trivial (`SymplecticGeometry.Floer.PreTrajectory.IsTrivialComponent`), carries more than
  two special points, the thickened trajectory is stable.

## Implementation notes

The proof applies Tau Ceti's
`TauCeti.NodalGluing.AuxiliaryAut.finite_isotropy_of_forall_finite_setOf` to the map that
sends a point of the normalization to its value under `w` together with the set of labels
`(α, k)` of the extra marks at that point. An automorphism of the domain preserves this map
exactly when it preserves `w` and fixes every extra mark, so the automorphisms of the thickened
trajectory embed in its isotropy group, and on each component its symmetries are among those of
the hypothesis.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Definition 10.3.2.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory HomotopyGroup TauCeti TauCeti.NodalGluing Set
open scoped Manifold TauCeti.ComplexManifold

namespace SymplecticGeometry

namespace Floer

namespace ThickenedTrajectory

open SemiSSet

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
  {h} {𝔰 : Stratum (trajectoryTriple hω harea hc σ p q h)}
  {A : Finset (Stratum.atlasIndex (fun t ↦ ThickeningDatum ω t.n) 𝔰)}
  (x : ThickenedTrajectory σ p q h 𝔰 A)

open scoped ContDiff

/-- **Stability of a thickened trajectory, one component at a time.** Let `y₀` be any value. If
on every component `v` of the domain only finitely many diffeomorphisms `φ` fixing the special
points of `v` both preserve the map `w` of the pre-trajectory on `v`, extended to the
normalization by `y₀` (`PreTrajectory.normalizationMap`), and fix every extra mark of every
datum that lies on `v`, then the thickened trajectory is stable. -/
theorem isStable_of_forall_finite_setOf (y₀ : M × AddCircle (1 : ℝ) × orderPolytope (Fin n))
    (hfin : ∀ v, {φ : Diffeomorph.fixingSubgroup (I := 𝓘(ℂ)) (n := ∞)
        (x.domain.toTreeCurve.markingSumEmpty.specialPoints v) |
      (∀ z, x.normalizationMap y₀ ⟨v, (φ : OnePoint ℂ ≃ₘ^∞⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ) z⟩ =
          x.normalizationMap y₀ ⟨v, z⟩) ∧
        ∀ (α : A) k z, x.domain.segmentIncl (x.start α) (x.stop α) (x.start_lt_stop α)
            ((x.marking α).point (.inr k)) = ⟨v, z⟩ →
          (φ : OnePoint ℂ ≃ₘ^∞⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ) z = z}.Finite) :
    x.IsStable := by
  -- The extra mark of label `k` of the datum `α`, a point of the normalization.
  let P (l : Σ α : A, Fin α.val.2.r) : Σ _ : x.domain.V, OnePoint ℂ :=
    x.domain.segmentIncl (x.start l.1) (x.stop l.1) (x.start_lt_stop l.1)
      ((x.marking l.1).point (.inr l.2))
  -- The map `w`, together with the labels of the extra marks at each point.
  let F (w : Σ _ : x.domain.V, OnePoint ℂ) := (x.normalizationMap y₀ w, {l | P l = w})
  have hF : Finite (AuxiliaryAut.isotropy 𝓘(ℂ) ∞ x.domain.toTreeCurve.markingSumEmpty F) :=
    AuxiliaryAut.finite_isotropy_of_forall_finite_setOf fun v ↦ (hfin v).subset fun φ hφ ↦
      ⟨fun z ↦ congrArg Prod.fst (hφ z), fun α k z hz ↦ by
        have hl : P ⟨α, k⟩ = ⟨v, _⟩ := (Set.ext_iff.1 (congrArg Prod.snd (hφ z)) ⟨α, k⟩).2 hz
        exact eq_of_heq (Sigma.mk.inj_iff.1 (hz.symm.trans hl)).2.symm⟩
  rw [isStable_iff_finite_iso]
  refine Finite.of_injective (β := AuxiliaryAut.isotropy 𝓘(ℂ) ∞
      x.domain.toTreeCurve.markingSumEmpty F)
    (fun e ↦ ⟨PreTrajectory.Iso.domainIso e.val.hom,
      AuxiliaryAut.mem_isotropy_iff_forall.2 fun w ↦ Prod.ext ?_ ?_⟩)
    fun e e' hee' ↦ Subtype.ext <| InducedCategory.hom_ext <| PreTrajectory.hom_ext <|
      congrArg Subtype.val hee'
  · exact AuxiliaryAut.mem_isotropy_iff_forall.1 ((x.mem_isotropy_normalizationMap_iff y₀ _).2
      (PreTrajectory.Iso.map_puncturedHomeomorph e.val.hom)) w
  · refine Set.ext fun l ↦ ?_
    simp only [F, P, mem_ofPred_eq]
    conv_lhs => rw [← (Iso.keepsThickening e).domainIso_segmentIncl_marking_point_inr l.1 l.2]
    exact (EquivLike.injective (PreTrajectory.Iso.domainIso e.val.hom)).eq_iff

/-- **A thickened trajectory whose trivial components off the segments carry three or more
special points is stable.** If every component `v` of the domain that lies in the segment of no
datum, and on which the data of `x` are trivial (`IsTrivialComponent`), has more than two special
points, then `x` has finitely many automorphisms. -/
theorem isStable_of_forall_two_lt_encard_specialPoints
    (hx : ∀ v, (∀ α : A, v ∉ x.domain.segmentSet (x.start α) (x.stop α)) →
      x.IsTrivialComponent v →
        2 < (x.domain.toTreeCurve.markingSumEmpty.specialPoints v).encard) :
    x.IsStable := by
  refine x.isStable_of_forall_finite_setOf
    (x.map ⟨_, x.domain.mk_coe_mem_punctured (x.domain.cylinders 0) one_ne_zero⟩) fun v ↦ ?_
  by_cases hseg : ∃ α : A, v ∈ x.domain.segmentSet (x.start α) (x.stop α)
  · obtain ⟨α, hα⟩ := hseg
    exact (x.finite_setOf_forall_marking_point_inr α hα).subset fun φ hφ ↦ hφ.2 α
  push Not at hseg
  by_cases hvt : x.IsTrivialComponent v
  · have := (Diffeomorph.finite_fixingSubgroup_iff_two_lt_encard
      (Diffeomorph.refl 𝓘(ℂ) (OnePoint ℂ) ∞) (by simp)).2 (hx v hseg hvt)
    exact Set.toFinite _
  by_cases hcyl : v ∈ range x.domain.cylinders
  · obtain ⟨i, rfl⟩ := hcyl
    exact (Set.finite_singleton 1).subset fun φ hφ ↦
      x.toPreTrajectory.eq_one_of_normalizationMap_eq _ hvt φ hφ.1
  · have hJ := x.isPseudoholomorphic_sphere_of_forall_notMem hcyl hseg
    simp only [← PreTrajectory.sphereMap_apply] at hJ
    exact (x.toPreTrajectory.finite_setOf_normalizationMap_eq_of_not_isTrivialComponent _ hcyl
      hJ hvt).subset fun φ hφ ↦ hφ.1

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
