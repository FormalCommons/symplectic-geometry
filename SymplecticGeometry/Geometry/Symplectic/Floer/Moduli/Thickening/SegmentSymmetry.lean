/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Basic
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.Iso.SpecialPoints
import SymplecticGeometry.AlgebraicTopology.Singular.SurfaceGenus
import SymplecticGeometry.Geometry.Symplectic.StableMap.PrestableDomain
import TauCeti.Geometry.Manifold.Instances.OnePoint.Automorphism

/-!
# Symmetries of a thickened trajectory on the segment of a datum

For a thickened trajectory `x` and a datum `α`, the identification `x.φ α` of the marked segment
`x.markedSegment α` with a fibre of the chart of `α` carries each component onto a component of
that fibre, keeping its special points
(`TauCeti.NodalGluing.AuxiliaryIso.encard_specialPoints_vertexEquiv`). The fibre is a stable curve
of genus zero (`SymplecticGeometry.CurveChart.isStableDomainCurve_fibre`), so each of its
components, a sphere, carries at least three special points. Hence so does each component of the
marked segment: the marked segment is a stable tree.

On a component `v` of the domain that lies in the segment of `α`, the special points of the
marked segment are special points of `v` in the domain or extra marks of `α`: the nodes of the
segment are nodes of the domain, and its two marks are the point `0` of a cylinder and the point
`∞` of a cylinder. So a diffeomorphism of `v` that fixes the special points of `v` in the domain
and the extra marks of `α` on `v` fixes at least three points of a sphere, and is the identity
(Tau Ceti's `Diffeomorph.fixingSubgroup_eq_bot_of_two_lt_encard`). An automorphism of `x` fixes
the extra marks of `α` (`ThickenedTrajectory.KeepsThickening`), so on `v` it acts by the
identity as soon as it acts by a diffeomorphism fixing the special points of `v`. This is the
bound on each such component that Tau Ceti's
`TauCeti.NodalGluing.AuxiliaryAut.finite_isotropy_of_forall_finite_setOf` takes, as in
`SymplecticGeometry.Floer.Trajectory.isStable_of_forall_two_lt_encard_specialPoints`.

## Main results

* `SymplecticGeometry.Floer.ThickenedTrajectory.two_lt_encard_specialPoints_marking` and
  `SymplecticGeometry.Floer.ThickenedTrajectory.isStable_markedSegment`: each component of the
  marked segment of a datum carries at least three special points, so the marked segment is a
  stable tree.
* `SymplecticGeometry.Floer.ThickenedTrajectory.two_lt_encard_specialPoints_union`: on a
  component of the domain in the segment of a datum, the special points together with the extra
  marks of the datum are at least three.
* `SymplecticGeometry.Floer.ThickenedTrajectory.eq_one_of_forall_marking_point_inr` and
  `SymplecticGeometry.Floer.ThickenedTrajectory.finite_setOf_forall_marking_point_inr`: on such a
  component, the only diffeomorphism that fixes the special points and the extra marks is the
  identity.
* `SymplecticGeometry.Floer.ThickenedTrajectory.eq_one_of_mk_apply_eq_domainIso`: an
  automorphism of a thickened trajectory acts by the identity on such a component, whenever it
  acts there by a diffeomorphism fixing its special points.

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

/-! ### The marked segments are stable -/

/-- **Each component of the marked segment of a datum carries at least three special points**,
its nodes and the marks of `marking α`: the identification `φ α` carries it onto a component of
a fibre of the chart of `α`, with as many special points
(`AuxiliaryIso.encard_specialPoints_vertexEquiv`), and that fibre is a stable curve
(`CurveChart.isStableDomainCurve_fibre`) whose components have genus zero, like the spheres of the
segment (`NodalGluing.Iso.surfaceGenus_vertexEquiv`). -/
theorem two_lt_encard_specialPoints_marking (α : A)
    (v : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V) :
    2 < ((x.marking α).specialPoints v).encard := by
  have hF := α.val.2.chart.isStableDomainCurve_fibre (x.b α)
  obtain ⟨_, _, _, _, _, _, _, _, _, -⟩ := isPrestableDomain_iff.mp hF.isPrestableDomain
  have hpos := hF.two_mul_surfaceGenus_sub_two_add_ncard_pos ((x.φ α).toIso.vertexEquiv v)
  rw [(x.φ α).toIso.surfaceGenus_vertexEquiv v, surfaceGenus_onePoint_complex] at hpos
  rw [← (x.φ α).encard_specialPoints_vertexEquiv v,
    ← (finite_of_ncard_pos (by omega)).cast_ncard_eq]
  exact_mod_cast (by omega)

/-- **The marked segment of a datum is a stable tree**: each of its components carries at least
three special points (`two_lt_encard_specialPoints_marking`). -/
theorem isStable_markedSegment (α : A) : (x.markedSegment α).IsStable :=
  (StableCurve.TreeCurve.isStable_iff_forall_two_lt_encard _).2
    (x.two_lt_encard_specialPoints_marking α)

/-! ### Symmetries on the components of a segment -/

/-- **On a component of the domain in the segment of a datum, the special points and the extra
marks are at least three.** The special points of the component in the marked segment
(`two_lt_encard_specialPoints_marking`) are special points of the component in the domain, its
nodes in the segment and the points `0` and `∞` of the cylinders at the ends of the segment, or
extra marks of the datum. -/
theorem two_lt_encard_specialPoints_union (α : A) {v : x.domain.V}
    (hv : v ∈ x.domain.segmentSet (x.start α) (x.stop α)) :
    2 < (x.domain.toTreeCurve.markingSumEmpty.specialPoints v ∪
      {z | ∃ k, x.domain.segmentIncl (x.start α) (x.stop α) (x.start_lt_stop α)
        ((x.marking α).point (.inr k)) = ⟨v, z⟩}).encard := by
  refine (x.two_lt_encard_specialPoints_marking α ⟨v, hv⟩).trans_le
    (encard_le_encard fun z hz ↦ ?_)
  rw [StableCurve.TreeCurve.specialPoints_markingSumEmpty]
  rcases Marking.mem_specialPoints_iff.1 hz with hf | ⟨l | k, hl⟩
  · rw [flagPointSet_eq_range] at hf
    obtain ⟨e, he⟩ := hf
    refine .inl (Marking.mem_specialPoints_iff.2 (.inl ?_))
    rw [flagPointSet_eq_range]
    refine ⟨(e.1.val, e.2), ?_⟩
    rw [← x.domain.restrictIncl_flagPoint (S := x.domain.segmentSet (x.start α) (x.stop α)) e]
    exact (congrArg (x.domain.restrictIncl _) he).trans (x.domain.restrictIncl_mk _ _)
  · have hz' := congrArg (x.domain.segmentIncl (x.start α) (x.stop α) (x.start_lt_stop α)) hl
    rw [x.marking_point_inl, TrajectoryDomain.segmentIncl_mk] at hz'
    refine .inl ?_
    obtain rfl | rfl : l = 0 ∨ l = 1 := by fin_cases l <;> simp
    · rw [TrajectoryDomain.segmentIncl_marking_point_zero] at hz'
      obtain ⟨rfl, h0⟩ := Sigma.mk.inj_iff.1 hz'
      rw [← eq_of_heq h0]
      exact x.domain.zero_mem_specialPoints_cylinders _
    · rw [TrajectoryDomain.segmentIncl_marking_point_one] at hz'
      obtain ⟨rfl, h0⟩ := Sigma.mk.inj_iff.1 hz'
      rw [← eq_of_heq h0]
      exact x.domain.infty_mem_specialPoints_cylinders _
  · exact .inr ⟨k, by rw [hl, TrajectoryDomain.segmentIncl_mk]⟩

/-- **On a component of the domain in the segment of a datum, a diffeomorphism that fixes the
special points and the extra marks of the datum is the identity**: it fixes at least three points
of the sphere (`two_lt_encard_specialPoints_union`), and a biholomorphism of the sphere fixing
three points is the identity (Tau Ceti's `Diffeomorph.fixingSubgroup_eq_bot_of_two_lt_encard`). -/
theorem eq_one_of_forall_marking_point_inr (α : A) {v : x.domain.V}
    (hv : v ∈ x.domain.segmentSet (x.start α) (x.stop α))
    (φ : Diffeomorph.fixingSubgroup (I := 𝓘(ℂ)) (n := ∞)
      (x.domain.toTreeCurve.markingSumEmpty.specialPoints v))
    (hφ : ∀ k z, x.domain.segmentIncl (x.start α) (x.stop α) (x.start_lt_stop α)
        ((x.marking α).point (.inr k)) = ⟨v, z⟩ →
      (φ : OnePoint ℂ ≃ₘ^∞⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ) z = z) :
    φ = 1 := by
  have hmem := Diffeomorph.mem_fixingSubgroup_of_forall (I := 𝓘(ℂ)) (n := ∞)
    (f := (φ : OnePoint ℂ ≃ₘ^∞⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ))
    (s := x.domain.toTreeCurve.markingSumEmpty.specialPoints v ∪
      {z | ∃ k, x.domain.segmentIncl (x.start α) (x.stop α) (x.start_lt_stop α)
        ((x.marking α).point (.inr k)) = ⟨v, z⟩})
    fun z hz ↦ hz.elim (Diffeomorph.apply_eq_of_mem_fixingSubgroup φ.property)
      fun ⟨k, hk⟩ ↦ hφ k z hk
  rw [Diffeomorph.fixingSubgroup_eq_bot_of_two_lt_encard (Diffeomorph.refl 𝓘(ℂ) (OnePoint ℂ) ∞)
    (by simp) (x.two_lt_encard_specialPoints_union α hv)] at hmem
  exact Subtype.ext (Subgroup.mem_bot.1 hmem)

/-- **On a component of the domain in the segment of a datum, finitely many diffeomorphisms fix
the special points and the extra marks of the datum**: only the identity does
(`eq_one_of_forall_marking_point_inr`). This is the bound on a component that Tau Ceti's
`NodalGluing.AuxiliaryAut.finite_isotropy_of_forall_finite_setOf` takes. -/
theorem finite_setOf_forall_marking_point_inr (α : A) {v : x.domain.V}
    (hv : v ∈ x.domain.segmentSet (x.start α) (x.stop α)) :
    {φ : Diffeomorph.fixingSubgroup (I := 𝓘(ℂ)) (n := ∞)
        (x.domain.toTreeCurve.markingSumEmpty.specialPoints v) |
      ∀ k z, x.domain.segmentIncl (x.start α) (x.stop α) (x.start_lt_stop α)
          ((x.marking α).point (.inr k)) = ⟨v, z⟩ →
        (φ : OnePoint ℂ ≃ₘ^∞⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ) z = z}.Finite :=
  (finite_singleton 1).subset fun φ hφ ↦ x.eq_one_of_forall_marking_point_inr α hv φ hφ

/-- **An automorphism of a thickened trajectory acts by the identity on each component of the
segment of a datum** where it acts by a diffeomorphism `φ` fixing the special points: the
automorphism fixes the extra marks of the datum (`KeepsThickening`), so `φ` does, and it is the
identity (`eq_one_of_forall_marking_point_inr`). -/
theorem eq_one_of_mk_apply_eq_domainIso (e : x ⟶ x) (α : A) {v : x.domain.V}
    (hv : v ∈ x.domain.segmentSet (x.start α) (x.stop α))
    (φ : Diffeomorph.fixingSubgroup (I := 𝓘(ℂ)) (n := ∞)
      (x.domain.toTreeCurve.markingSumEmpty.specialPoints v))
    (hφ : ∀ z, (⟨v, (φ : OnePoint ℂ ≃ₘ^∞⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ) z⟩ :
        Σ _ : x.domain.V, OnePoint ℂ) = PreTrajectory.Iso.domainIso e.val.hom ⟨v, z⟩) :
    φ = 1 :=
  x.eq_one_of_forall_marking_point_inr α hv φ fun k z hz ↦ by
    have hk := (Iso.keepsThickening e).domainIso_segmentIncl_marking_point_inr α k
    rw [hz, ← hφ] at hk
    exact eq_of_heq (Sigma.mk.inj_iff.1 hk).2

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
