/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Basic
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.Iso.MFDeriv

/-!
# The frozen perturbation terms under an isomorphism of thickened trajectories

Let `f : x ⟶ y` be an isomorphism of thickened Floer trajectories, with isomorphism of domains
`ε = PreTrajectory.Iso.domainIso f.val.hom` and homeomorphism of punctured domains
`ι = TrajectoryDomain.puncturedHomeomorph ε`. This file compares the perturbation terms of a
datum `α` along `x.φ α`, for a map `u ∘ ι`, with those along `y.φ α`, for `u`, a step towards the
invariance of the regular locus under isomorphisms ([Pardon2016], §10 and Appendix C). The terms
are stated for any vector `e` of the obstruction space; for the frozen terms of `x` and `y`, the
vectors `x.e α` and `y.e α` agree (`ThickenedTrajectory.e_eq_of_hom`).

* `SymplecticGeometry.Floer.ThickenedTrajectory.Iso.pullback_φ_apply`: the pullback of a relative
  form along `x.φ α` at a point `z` of the segment of `α` is the pullback along `y.φ α` at the
  image of `z` under the restriction `Iso.markingIso f α` of `f` to the segment, after the
  differential of that restriction. The isomorphisms `x.φ α` and `y.φ α` land in the fibres over
  `x.b α` and `y.b α`, which agree only propositionally: by `Iso.φ_markingIso_apply`,
  `Iso.markingIso f α` followed by `y.φ α` is `x.φ α` followed by an `eqToHom` between the fibres,
  which `CurveChart.pullback_comp_eqToHom` drops, and `CurveChart.pullback_trans_apply` splits off
  the differential.
* `SymplecticGeometry.Floer.ThickenedTrajectory.Iso.mfderiv_markingIso_mk`: on a component `v`
  of the segment, the differential of the restriction of `f` is that of
  `ε.toIso.componentDiffeomorph v`, by `TauCeti.NodalGluing.Iso.realMFDeriv_mk` and
  `SymplecticGeometry.Floer.ThickenedTrajectory.Iso.markingIso_mk`.
* `SymplecticGeometry.Floer.ThickenedTrajectory.spherePerturbation_comp_puncturedHomeomorph`: the
  term of `x` on a sphere `v` at `z` is the term of `y` on the sphere `ε.toIso.vertexEquiv v` at
  `ε.toIso.componentDiffeomorph v z`, composed with the real differential of
  `ε.toIso.componentDiffeomorph v` at `z`. Here
  `SymplecticGeometry.Floer.TrajectoryDomain.puncturedHomeomorph_spherePoint` says where `ι`
  sends the point `z` of `v`.
* `SymplecticGeometry.Floer.ThickenedTrajectory.cylinderPerturbation_comp_puncturedHomeomorph`:
  the term of `x` on the cylinder `i` at the coordinates `(s, t)` is the term of `y` on the
  cylinder `i` at `(s + PreTrajectory.Iso.cylinderShift f.val.hom i, t)`. On the cylinder, `ε` is
  the translation by the shift in `s`, and so is its differential in the coordinates
  (`PreTrajectory.Iso.componentDiffeomorph_cylinders_cylinderExp`,
  `PreTrajectory.Iso.mfderiv_componentDiffeomorph_cylinders_cylinderExp`); the cylinder `i` lies in
  the segment of `α` in `x` exactly when that of `y` does
  (`ThickenedTrajectory.Iso.cylinders_mem_segmentSet_iff`).
* In both, `CurveChart.pullback_const_congr` compares the pullbacks along `y.φ α` at points and
  vectors that agree only propositionally.

The proofs adapt `SymplecticGeometry.StableMap.ThickenedMap.pullback_comp_hom`, the same step for
thickened stable maps, to the segments of thickened trajectories and to the reading of the
pullbacks on the cylinders and spheres of the domain.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10 and Appendix C.
-/

public noncomputable section

open AlgebraicTopology HomotopyGroup Set TauCeti TauCeti.NodalGluing
open scoped Manifold

namespace SymplecticGeometry.Floer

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

namespace ThickenedTrajectory

variable {σ : JHSimplex ω n} {p : DiscCappedOrbit ω (σ.vertexH 0)}
  {q : DiscCappedOrbit ω (σ.vertexH (Fin.last n))}
  {h} {𝔰 : Stratum (trajectoryTriple hω harea hc σ p q h)}
  {A : Finset (Stratum.atlasIndex (fun t ↦ ThickeningDatum ω t.n) 𝔰)}
  {x y : ThickenedTrajectory σ p q h 𝔰 A}

namespace Iso

/-- **The differential of the restriction to a segment on a component** at the point `z` of a
component `v` of the segment of `x` is the real differential at `z` of the restriction
`componentDiffeomorph v` of the isomorphism of domains of `e` to that component. -/
theorem mfderiv_markingIso_mk (e : x.Iso y) (α : A)
    (v : x.domain.segmentSet (x.start α) (x.stop α)) (z : OnePoint ℂ) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (e.markingIso α) ⟨v, z⟩ =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ)
        ((PreTrajectory.Iso.domainIso e.val.hom).toIso.componentDiffeomorph v.val) z := by
  -- The restriction of `e.markingIso α` to the component `v` is that of the isomorphism of
  -- domains, by `Iso.markingIso_mk`.
  have hc : ⇑((e.markingIso α).toIso.componentDiffeomorph v) =
      (PreTrajectory.Iso.domainIso e.val.hom).toIso.componentDiffeomorph v.val :=
    funext fun z' ↦ eq_of_heq (Sigma.mk.inj_iff.1
      (((e.markingIso α).toIso.mk_componentDiffeomorph_apply v z').trans
        (e.markingIso_mk α v z'))).2
  rw [← AuxiliaryIso.coe_toIso, ← NodalGluing.Iso.realMFDeriv_def]
  refine (NodalGluing.Iso.realMFDeriv_mk (e.markingIso α).toIso v z).trans ?_
  rw [hc]

/-- **The pullback along `x.φ α` through an isomorphism**: for an isomorphism `e : x ⟶ y` of
thickened trajectories, a relative form `η` of the chart of `α`, a map `w` on the normalization of
the segment of `α` in `x` and a point `z` there, the pullback of `η` along `x.φ α` for `w` at `z`
is the pullback along `y.φ α`, for the constant map with value `w z`, at the image of `z` under
the restriction `e.markingIso α` of `e` to the segment, composed with the differential of that
restriction at `z`. -/
theorem pullback_φ_apply (e : x.Iso y) (α : A) (η : α.val.2.chart.family.RelativeForms I M)
    (w : (Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V, OnePoint ℂ) → M)
    (z : Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V, OnePoint ℂ)
    (V : TangentSpace 𝓘(ℝ, ℂ) z.2) :
    α.val.2.chart.pullback η (x.φ α) w z V =
      α.val.2.chart.pullback η (y.φ α) (fun _ ↦ w z) (e.markingIso α z)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (e.markingIso α) z V) := by
  -- `e.markingIso α` followed by `y.φ α` is `x.φ α` followed by the arrow `eqToHom` of
  -- `x.b α = y.b α` (`Iso.φ_markingIso_apply`), which does not change the pullback
  -- (`CurveChart.pullback_comp_eqToHom`).
  have hc := α.val.2.chart.pullback_comp_eqToHom η (e.b_eq α).symm
    (D := ⟨_, _, _, _, x.marking α⟩) (x.φ α) w z
  rw [AuxiliaryMarkedCurve.comp_def] at hc
  have h : (e.markingIso α).trans (y.φ α) = (x.φ α).trans
      (CategoryTheory.eqToHom (congrArg α.val.2.chart.fibre (e.b_eq α).symm)) :=
    AuxiliaryIso.ext fun z ↦ by
      rw [AuxiliaryIso.trans_apply, φ_markingIso_apply e α, AuxiliaryIso.trans_apply]
  rw [← LinearMap.congr_fun hc V, ← h]
  exact α.val.2.chart.pullback_trans_apply η _ _ w z V

end Iso

/-- **The frozen term on a sphere under an isomorphism.** For an isomorphism `f : x ⟶ y` of
thickened trajectories, with isomorphism of domains `ε` and homeomorphism of punctured domains
`ι`, a datum `α`, a vector `e` of its obstruction space and a map `u` on the punctured domain of
`y`, the perturbation term of `α` along `x.φ α` for `u ∘ ι` at the point `z` of a component `v` of
the domain of `x` that is not a cylinder is the one along `y.φ α` for `u` at the point
`ε.toIso.componentDiffeomorph v z` of the component `ε.toIso.vertexEquiv v`, composed with the
real differential at `z` of the restriction `ε.toIso.componentDiffeomorph v` of `ε` to `v`. -/
theorem spherePerturbation_comp_puncturedHomeomorph (f : x ⟶ y) (α : A) (e : α.val.2.E)
    (u : y.domain.punctured → M) {v : x.domain.V} (hv : v ∉ range x.domain.cylinders)
    (z : OnePoint ℂ) :
    α.val.2.spherePerturbation (x.start_lt_stop α) (x.marking α) e (x.φ α)
        (u ∘ TrajectoryDomain.puncturedHomeomorph (PreTrajectory.Iso.domainIso f.val.hom)) hv z =
      (α.val.2.spherePerturbation (y.start_lt_stop α) (y.marking α) e (y.φ α) u
          (mt (TrajectoryDomain.vertexEquiv_mem_range_cylinders_iff
            (PreTrajectory.Iso.domainIso f.val.hom)).1 hv)
          ((PreTrajectory.Iso.domainIso f.val.hom).toIso.componentDiffeomorph v z)).comp
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ)
            ((PreTrajectory.Iso.domainIso f.val.hom).toIso.componentDiffeomorph v) z :
          TangentSpace 𝓘(ℝ, ℂ) z →ₗ[ℝ] TangentSpace 𝓘(ℝ, ℂ)
            ((PreTrajectory.Iso.domainIso f.val.hom).toIso.componentDiffeomorph v z)) := by
  set ε := PreTrajectory.Iso.domainIso f.val.hom
  have hv' := mt (TrajectoryDomain.vertexEquiv_mem_range_cylinders_iff ε).1 hv
  by_cases hvs : v ∈ x.domain.segmentSet (x.start α) (x.stop α)
  · have hvs' := (Iso.vertexEquiv_mem_segmentSet_iff f α).2 hvs
    ext V
    rw [ThickeningDatum.spherePerturbation_def, ThickeningDatum.spherePerturbation_def,
      TrajectoryDomain.segmentSphereTerm_of_mem _ hvs,
      TrajectoryDomain.segmentSphereTerm_of_mem _ hvs', Iso.pullback_φ_apply f α]
    refine α.val.2.chart.pullback_const_congr _ _ ?_ (Iso.markingIso_mk f α ⟨v, hvs⟩ z) ?_
    · rw [Function.comp_apply, TrajectoryDomain.puncturedHomeomorph_spherePoint]
    · rw [Iso.mfderiv_markingIso_mk, ContinuousLinearMap.coe_coe]
      -- the component is `Subtype.val ⟨v, hvs⟩`, which is `v` by projection
      rfl
  · have hvs' := mt (Iso.vertexEquiv_mem_segmentSet_iff f α).1 hvs
    rw [ThickeningDatum.spherePerturbation_of_notMem _ _ _ _ _ hv hvs,
      ThickeningDatum.spherePerturbation_of_notMem _ _ _ _ _ hv' hvs']
    -- the zero on the right is typed by the tangent space at the image point, not `ℂ`
    exact (LinearMap.zero_comp _).symm

/-- **The frozen term on a cylinder under an isomorphism.** For an isomorphism `f : x ⟶ y` of
thickened trajectories, with homeomorphism of punctured domains `ι`, a datum `α`, a vector `e` of
its obstruction space and a map `u` on the punctured domain of `y`, the perturbation term of `α`
along `x.φ α` for `u ∘ ι` on the cylinder `i` of `x` at the point with coordinates `(s, t)` is the
one along `y.φ α` for `u` on the cylinder `i` of `y` at `(s + cylinderShift f i, t)`: on each
cylinder, `f` is the translation by `cylinderShift f i` in `s`. -/
theorem cylinderPerturbation_comp_puncturedHomeomorph (f : x ⟶ y) (α : A) (e : α.val.2.E)
    (u : y.domain.punctured → M) (i : Fin (x.domain.length + 1)) (p : ℝ × ℝ) :
    α.val.2.cylinderPerturbation (x.start_lt_stop α) (x.marking α) e (x.φ α)
        (u ∘ TrajectoryDomain.puncturedHomeomorph (PreTrajectory.Iso.domainIso f.val.hom)) i p =
      α.val.2.cylinderPerturbation (y.start_lt_stop α) (y.marking α) e (y.φ α) u
        (Fin.cast (congrArg (· + 1)
          (TrajectoryDomain.length_eq_of_iso (PreTrajectory.Iso.domainIso f.val.hom))) i)
        (p.1 + PreTrajectory.Iso.cylinderShift f.val.hom i, p.2) := by
  set ε := PreTrajectory.Iso.domainIso f.val.hom
  by_cases hi : x.domain.cylinders i ∈ x.domain.segmentSet (x.start α) (x.stop α)
  · have hi' := (Iso.cylinders_mem_segmentSet_iff f α i).2 hi
    refine LinearMap.ext fun V ↦ ?_
    rw [ThickeningDatum.cylinderPerturbation_def, ThickeningDatum.cylinderPerturbation_def,
      TrajectoryDomain.segmentCylinderTerm_of_mem _ hi,
      TrajectoryDomain.segmentCylinderTerm_of_mem _ hi']
    refine (LinearMap.comp_apply _ _ V).trans <| (Iso.pullback_φ_apply f α _ _ _ _).trans <|
      Eq.trans ?_ (LinearMap.comp_apply _ _ V).symm
    refine α.val.2.chart.pullback_const_congr _ _ ?_
      ((Iso.markingIso_mk f α ⟨_, hi⟩ _).trans ?_) ?_
    · rw [Function.comp_apply, PreTrajectory.Iso.puncturedHomeomorph_cylinderPoint]
    · exact Sigma.ext (Subtype.ext (TrajectoryDomain.vertexEquiv_cylinders ε i))
        (heq_of_eq (PreTrajectory.Iso.componentDiffeomorph_cylinders_cylinderExp f.val.hom i p))
    · rw [Iso.mfderiv_markingIso_mk]
      exact PreTrajectory.Iso.mfderiv_componentDiffeomorph_cylinders_cylinderExp f.val.hom i p V
  · have hi' := mt (Iso.cylinders_mem_segmentSet_iff f α i).1 hi
    rw [ThickeningDatum.cylinderPerturbation_of_notMem _ _ _ _ _ hi,
      ThickeningDatum.cylinderPerturbation_of_notMem _ _ _ _ _ hi']
    -- the two zeros are typed by the tangent spaces of `M` at two points that agree only
    -- propositionally; both are `E`
    rfl

end ThickenedTrajectory

end SymplecticGeometry.Floer

end
