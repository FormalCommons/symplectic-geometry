/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.MarkTerm
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.Iso.MFDeriv
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Hom.Frozen
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Hom.MarkCorrection

/-!
# The mark terms and the regular terms under an isomorphism of thickened trajectories

Let `f : x ⟶ y` be an isomorphism of thickened Floer trajectories, with isomorphism of domains
`ε = PreTrajectory.Iso.domainIso f.val.hom` and homeomorphism of punctured domains
`ι = TrajectoryDomain.puncturedHomeomorph ε`, and let `w` be a family of unfoldings at the points
`y.b α`. Since `f` keeps the points of the charts (`ThickenedTrajectory.Iso.b_eq`), the plain
transport `Iso.b_eq f α ▸ w α` is an unfolding at `x.b α`; as for thickened stable maps
(`StableMap/Thickening/RegularHom/Marks.lean`), no named transport is introduced. This file shows
that the mark terms and the regular terms of `x`, for this family and for a map `u ∘ ι` and a
simplex coordinate `s ∘ ι`, are those of `y` for `w`, `u` and `s`, read through `f`: a step
towards the invariance of the regular locus under isomorphisms ([Pardon2016], §10 and
Appendix C).

## Main results

* `SymplecticGeometry.Floer.ThickenedTrajectory.Iso.pullbackIsoDeriv_φ`: the derivative in the
  marks of the pullback (`CurveChart.pullbackIsoDeriv`) for the transported unfolding at
  `x.φ α z` is the one for `w α` at `y.φ α` of the image of `z` under the restriction
  `Iso.markingIso f α` of `f` to the segment of `α`. After generalizing the base point and
  substituting the equality `Iso.sigma_mk_b_trans_φ`, the transport is the identity. This plays
  the part that `CurveChart.pullbackIsoDeriv_eqRec` plays in
  `SymplecticGeometry.StableMap.ThickenedMap.pullbackIsoDeriv_φ_hom`.
* `SymplecticGeometry.Floer.ThickenedTrajectory.markTerm_comp_puncturedHomeomorph`: the mark
  term of `x` at `z` is that of `y` at `Iso.markingIso f α z`, composed with the real derivative
  of `Iso.markingIso f α` at `z`. The motions of the marks agree
  (`Iso.markDirection_comp_puncturedHomeomorph`) and the derivative of `x.φ α` factors through
  `Iso.markingIso f α` (`Iso.mfderiv_φ_eq_comp_markingIso`).
* `SymplecticGeometry.Floer.ThickenedTrajectory.regSphereTerm_comp_puncturedHomeomorph`: the
  regular term of `x` on a component `v` that is not a cylinder, at `z`, is that of `y` on
  `ε.toIso.vertexEquiv v` at `ε.toIso.componentDiffeomorph v z`, composed with the real derivative
  of `ε.toIso.componentDiffeomorph v` at `z`, as for the frozen terms
  (`spherePerturbation_comp_puncturedHomeomorph`).
* `SymplecticGeometry.Floer.ThickenedTrajectory.regCylinderTerm_comp_puncturedHomeomorph`: the
  regular term of `x` on the cylinder `i` at `(s, t)` is that of `y` on the cylinder of the same
  index at `(s + PreTrajectory.Iso.cylinderShift f.val.hom i, t)`, as for the frozen terms
  (`cylinderPerturbation_comp_puncturedHomeomorph`); the restriction of `f` to the segment is
  there a translation in `s` (`Iso.mfderiv_markingIso_cylinderExpDeriv`).

The proofs adapt `SymplecticGeometry.StableMap.ThickenedMap.pullbackIsoDeriv_φ_hom`,
`SymplecticGeometry.StableMap.ThickenedMap.markTerm_comp_hom` and
`SymplecticGeometry.StableMap.ThickenedMap.regPerturbation_toFun_comp_hom` to thickened
trajectories, where the isomorphism keeps every label, so that no permutation of the marks
enters, and where the terms are read on the cylinders and spheres of the domain. Unlike there, no
antilinear part is taken in the terms.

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

/-- **The derivative in the marks through an isomorphism.** For an isomorphism `e : x.Iso y` of
thickened trajectories, a datum `α`, a relative form `η` of the chart of `α` and an unfolding `w`
at `y.b α`, the derivative in the marks of the pullback of `η` for the unfolding at `x.b α`
transported from `w` along `Iso.b_eq`, at `x.φ α z`, is the one for `w` at `y.φ α` of the image
of `z` under the restriction `e.markingIso α` of `e` to the segment of `α`. -/
theorem Iso.pullbackIsoDeriv_φ (e : x.Iso y) (α : A) (η : α.val.2.chart.family.RelativeForms I M)
    (w : α.val.2.chart.Unfolding (y.b α))
    (z : Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V, OnePoint ℂ)
    (q : M) :
    α.val.2.chart.pullbackIsoDeriv η (e.b_eq α ▸ w) (x.φ α z) q =
      α.val.2.chart.pullbackIsoDeriv η w (y.φ α (e.markingIso α z)) q := by
  -- `x.φ α` is `e.markingIso α` followed by `y.φ α`, over the same point of the base
  -- (`sigma_mk_b_trans_φ`); generalize that point, with the unfolding at it, and substitute.
  have key : ∀ {b} (ψ : AuxiliaryIso 𝓘(ℂ) (⊤ : ℕ∞) (y.marking α)
      (α.val.2.chart.fibre b).marking) (w' : α.val.2.chart.Unfolding b) (hb : b = x.b α),
      (⟨b, (e.markingIso α).trans ψ⟩ :
        Σ b, AuxiliaryIso 𝓘(ℂ) (⊤ : ℕ∞) (x.marking α) (α.val.2.chart.fibre b).marking) =
        ⟨x.b α, x.φ α⟩ →
      α.val.2.chart.pullbackIsoDeriv η (hb ▸ w') (x.φ α z) q =
        α.val.2.chart.pullbackIsoDeriv η w' (ψ (e.markingIso α z)) q := by
    intro b ψ w' hb hψ
    subst hb
    rw [← eq_of_heq (Sigma.mk.inj_iff.1 hψ).2, AuxiliaryIso.trans_apply]
  exact key (y.φ α) w (e.b_eq α) (e.sigma_mk_b_trans_φ α)

/-- **The mark term under an isomorphism.** For an isomorphism `f : x ⟶ y` of thickened
trajectories, with homeomorphism of punctured domains `ι`, a family `w` of unfoldings at the points
`y.b α`, transported along `Iso.b_eq` to the points `x.b α`, a datum `α`, a vector `e` of its
obstruction space, a map `u` and a simplex coordinate `s` on the punctured domain of `y`, the mark
term of `x` for `u ∘ ι` and `s ∘ ι` at a point `z` of the segment of `α`, for a target point `q`,
is the mark term of `y` for `u` and `s` at the image of `z` under the restriction
`Iso.markingIso f α` of `f` to the segment, composed with the real derivative of that restriction
at `z`. -/
theorem markTerm_comp_puncturedHomeomorph (f : x ⟶ y)
    (w : ∀ α : A, α.val.2.chart.Unfolding (y.b α)) (α : A) (e : α.val.2.E)
    (u : y.domain.punctured → M) (s : y.domain.punctured → Fin n → ℝ)
    (z : Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V, OnePoint ℂ)
    (q : M) :
    x.markTerm (fun α ↦ Iso.b_eq f α ▸ w α) α e
        (u ∘ TrajectoryDomain.puncturedHomeomorph (PreTrajectory.Iso.domainIso f.val.hom))
        (s ∘ TrajectoryDomain.puncturedHomeomorph (PreTrajectory.Iso.domainIso f.val.hom)) z q =
      (y.markTerm w α e u s (Iso.markingIso f α z) q).comp
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Iso.markingIso f α) z) := by
  rw [markTerm_def, markTerm_def, Iso.markDirection_comp_puncturedHomeomorph f α u s,
    Iso.pullbackIsoDeriv_φ f α, Iso.mfderiv_φ_eq_comp_markingIso f α z, Iso.realMFDeriv_def,
    AuxiliaryIso.coe_toIso]
  -- `ContinuousLinearMap.comp_assoc`, whose instance arguments, on tangent spaces at the points,
  -- `rw` does not match
  rfl

/-- **The regular term on a sphere under an isomorphism.** For an isomorphism `f : x ⟶ y` of
thickened trajectories, with isomorphism of domains `ε` and homeomorphism of punctured domains
`ι`, a family `w` of unfoldings at the points `y.b α`, transported along `Iso.b_eq` to the points
`x.b α`, a datum `α`, a vector `e` of its obstruction space, a map `u` and a simplex coordinate
`s` on the punctured domain of `y`, the regular term of `x` for `u ∘ ι` and `s ∘ ι` at the point
`z` of a component `v` that is not a cylinder is the regular term of `y` for `u` and `s` at the
point `ε.toIso.componentDiffeomorph v z` of the component `ε.toIso.vertexEquiv v`, composed with
the real differential at `z` of `ε.toIso.componentDiffeomorph v`. -/
theorem regSphereTerm_comp_puncturedHomeomorph (f : x ⟶ y)
    (w : ∀ α : A, α.val.2.chart.Unfolding (y.b α)) (α : A) (e : α.val.2.E)
    (u : y.domain.punctured → M) (s : y.domain.punctured → Fin n → ℝ) {v : x.domain.V}
    (hv : v ∉ range x.domain.cylinders) (z : OnePoint ℂ) :
    x.regSphereTerm (fun α ↦ Iso.b_eq f α ▸ w α) α e
        (u ∘ TrajectoryDomain.puncturedHomeomorph (PreTrajectory.Iso.domainIso f.val.hom))
        (s ∘ TrajectoryDomain.puncturedHomeomorph (PreTrajectory.Iso.domainIso f.val.hom)) hv z =
      (y.regSphereTerm w α e u s
          (mt (TrajectoryDomain.vertexEquiv_mem_range_cylinders_iff
            (PreTrajectory.Iso.domainIso f.val.hom)).1 hv)
          ((PreTrajectory.Iso.domainIso f.val.hom).toIso.componentDiffeomorph v z)).comp
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ)
            ((PreTrajectory.Iso.domainIso f.val.hom).toIso.componentDiffeomorph v) z :
          TangentSpace 𝓘(ℝ, ℂ) z →ₗ[ℝ] TangentSpace 𝓘(ℝ, ℂ)
            ((PreTrajectory.Iso.domainIso f.val.hom).toIso.componentDiffeomorph v z)) := by
  rw [regSphereTerm_def, regSphereTerm_def, LinearMap.add_comp,
    spherePerturbation_comp_puncturedHomeomorph f α e u hv z]
  congr 1
  by_cases hvs : v ∈ x.domain.segmentSet (x.start α) (x.stop α)
  · have hvs' := (Iso.vertexEquiv_mem_segmentSet_iff f α).2 hvs
    rw [TrajectoryDomain.segmentSphereTerm_of_mem _ hvs,
      TrajectoryDomain.segmentSphereTerm_of_mem _ hvs']
    ext V
    rw [ContinuousLinearMap.coe_coe, markTerm_comp_puncturedHomeomorph f w α e u s,
      Iso.mfderiv_markingIso_mk]
    -- the points of the segment of `y` and the target points agree only propositionally; the
    -- composite on each side is applied to `V` by `ContinuousLinearMap.comp_apply`
    exact y.markTerm_apply_congr w α e u s (Iso.markingIso_mk f α ⟨v, hvs⟩ z)
      (by rw [Function.comp_apply, TrajectoryDomain.puncturedHomeomorph_spherePoint]) _
  · have hvs' := mt (Iso.vertexEquiv_mem_segmentSet_iff f α).1 hvs
    rw [TrajectoryDomain.segmentSphereTerm_of_notMem _ hvs,
      TrajectoryDomain.segmentSphereTerm_of_notMem _ hvs']
    -- the zero on the right is typed by the tangent space at the image point, not `ℂ`
    exact (LinearMap.zero_comp _).symm

/-- **The regular term on a cylinder under an isomorphism.** For an isomorphism `f : x ⟶ y` of
thickened trajectories, with homeomorphism of punctured domains `ι`, a family `w` of unfoldings at
the points `y.b α`, transported along `Iso.b_eq` to the points `x.b α`, a datum `α`, a vector `e`
of its obstruction space, a map `u` and a simplex coordinate `s` on the punctured domain of `y`,
the regular term of `x` for `u ∘ ι` and `s ∘ ι` on the cylinder `i` of `x` at the point with
coordinates `(s, t)` is the regular term of `y` for `u` and `s` on the cylinder of `y` of the same
index at `(s + cylinderShift f i, t)`: on each cylinder, `f` is the translation by
`cylinderShift f i` in `s`. -/
theorem regCylinderTerm_comp_puncturedHomeomorph (f : x ⟶ y)
    (w : ∀ α : A, α.val.2.chart.Unfolding (y.b α)) (α : A) (e : α.val.2.E)
    (u : y.domain.punctured → M) (s : y.domain.punctured → Fin n → ℝ)
    (i : Fin (x.domain.length + 1)) (p : ℝ × ℝ) :
    x.regCylinderTerm (fun α ↦ Iso.b_eq f α ▸ w α) α e
        (u ∘ TrajectoryDomain.puncturedHomeomorph (PreTrajectory.Iso.domainIso f.val.hom))
        (s ∘ TrajectoryDomain.puncturedHomeomorph (PreTrajectory.Iso.domainIso f.val.hom)) i p =
      y.regCylinderTerm w α e u s
        (Fin.cast (congrArg (· + 1)
          (TrajectoryDomain.length_eq_of_iso (PreTrajectory.Iso.domainIso f.val.hom))) i)
        (p.1 + PreTrajectory.Iso.cylinderShift f.val.hom i, p.2) := by
  set ε := PreTrajectory.Iso.domainIso f.val.hom
  set i' := Fin.cast (congrArg (· + 1) (TrajectoryDomain.length_eq_of_iso ε)) i
  rw [regCylinderTerm_def, regCylinderTerm_def,
    cylinderPerturbation_comp_puncturedHomeomorph f α e u i p]
  congr 1
  have hi_iff : y.domain.cylinders i' ∈ y.domain.segmentSet (y.start α) (y.stop α) ↔
      x.domain.cylinders i ∈ x.domain.segmentSet (x.start α) (x.stop α) := by
    rw [← TrajectoryDomain.vertexEquiv_cylinders ε i]
    exact Iso.vertexEquiv_mem_segmentSet_iff f α
  by_cases hi : x.domain.cylinders i ∈ x.domain.segmentSet (x.start α) (x.stop α)
  · have hi' := hi_iff.2 hi
    rw [TrajectoryDomain.segmentCylinderTerm_of_mem _ hi,
      TrajectoryDomain.segmentCylinderTerm_of_mem _ hi']
    refine LinearMap.ext fun V ↦ ?_
    rw [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_coe,
      markTerm_comp_puncturedHomeomorph f w α e u s]
    refine (congrArg _ (Iso.mfderiv_markingIso_cylinderExpDeriv f α (i := i) rfl rfl V)).trans ?_
    -- the points of the segment of `y` and the target points agree only propositionally
    exact y.markTerm_apply_congr w α e u s ((Iso.markingIso_mk f α ⟨_, hi⟩ _).trans
      (Sigma.ext (Subtype.ext (TrajectoryDomain.vertexEquiv_cylinders ε i))
        (heq_of_eq (PreTrajectory.Iso.componentDiffeomorph_cylinders_cylinderExp f.val.hom i p))))
      (by rw [Function.comp_apply, PreTrajectory.Iso.puncturedHomeomorph_cylinderPoint]) _
  · have hi' := mt hi_iff.1 hi
    rw [TrajectoryDomain.segmentCylinderTerm_of_notMem _ hi,
      TrajectoryDomain.segmentCylinderTerm_of_notMem _ hi']
    -- the two zeros are typed by the tangent spaces of `M` at two points that agree only
    -- propositionally; both are `E`
    rfl

end ThickenedTrajectory

end SymplecticGeometry.Floer

end
