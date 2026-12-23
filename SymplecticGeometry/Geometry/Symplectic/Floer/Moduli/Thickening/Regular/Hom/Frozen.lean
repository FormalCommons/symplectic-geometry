/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Basic
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.Iso.MFDeriv
import SymplecticGeometry.Geometry.Manifold.ContMDiff.RestrictScalars
import SymplecticGeometry.Geometry.Manifold.Instances.OnePoint.CylinderExp
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Sigma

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
  `x.b α` and `y.b α`, which agree only propositionally; `Iso.sigma_mk_b_trans_φ` identifies
  `x.φ α` with `Iso.markingIso f α` followed by `y.φ α`, as a dependent pair with its point of the
  base, and `CurveChart.pullback_trans_apply` splits off the differential.
* `SymplecticGeometry.Floer.ThickenedTrajectory.Iso.markingIso_mk` and
  `SymplecticGeometry.Floer.ThickenedTrajectory.Iso.mfderiv_markingIso_mk`: on a component `v` of
  the segment, the restriction of `f` acts as `ε.toIso.componentDiffeomorph v`, and so does its
  differential (`TauCeti.mfderiv_sigma`, `TauCeti.mfderiv_sigmaMk`).
* `SymplecticGeometry.Floer.ThickenedTrajectory.spherePerturbation_comp_puncturedHomeomorph`: the
  term of `x` on a sphere `v` at `z` is the term of `y` on the sphere `ε.toIso.vertexEquiv v` at
  `ε.toIso.componentDiffeomorph v z`, composed with the real differential of
  `ε.toIso.componentDiffeomorph v` at `z`. Here
  `SymplecticGeometry.Floer.TrajectoryDomain.puncturedHomeomorph_spherePoint` says where `ι`
  sends the point `z` of `v`.
* `SymplecticGeometry.Floer.ThickenedTrajectory.cylinderPerturbation_comp_puncturedHomeomorph`:
  the term of `x` on the cylinder `i` at the coordinates `(s, t)` is the term of `y` on the
  cylinder `i` at `(s + PreTrajectory.Iso.cylinderShift f.val.hom i, t)`. On the cylinder, `ε` is
  the multiplication by `e^{2π c}`, `c` the shift, so it carries the coordinates `q` to
  `q + (c, 0)`, and by the chain rule its differential after that of the coordinates at `q` is
  the differential of the coordinates at `q + (c, 0)`.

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

namespace TrajectoryDomain

variable {D D' : TrajectoryDomain}

/-- **On a sphere, the homeomorphism of punctured domains is the restriction to the component.**
It carries the point `z` of a component `v` of `D` that is not a cylinder to the point
`e.toIso.componentDiffeomorph v z` of the component `e.toIso.vertexEquiv v` of `D'`, which is not
a cylinder either (`vertexEquiv_mem_range_cylinders_iff`). -/
theorem puncturedHomeomorph_spherePoint (e : D.toTreeCurve.Iso D'.toTreeCurve) {v : D.V}
    (hv : v ∉ range D.cylinders) (z : OnePoint ℂ) :
    puncturedHomeomorph e (D.spherePoint hv z) =
      D'.spherePoint (mt (vertexEquiv_mem_range_cylinders_iff e).1 hv)
        (e.toIso.componentDiffeomorph v z) := by
  ext1
  rw [coe_puncturedHomeomorph_apply, coe_spherePoint, coe_spherePoint,
    NodalGluing.Iso.gluedCurveHomeomorph_mk, ← NodalGluing.Iso.mk_componentDiffeomorph_apply]

end TrajectoryDomain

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

/-- **The restriction to a segment on a component.** The restriction `e.markingIso α` of an
isomorphism of thickened trajectories to the segment of `α` carries the point `z` of a component
`v` of the segment of `x` to the point `componentDiffeomorph v z` of the component
`vertexEquiv v` of the segment of `y`, for the isomorphism of domains of `e`. -/
theorem markingIso_mk (e : x.Iso y) (α : A)
    (v : x.domain.segmentSet (x.start α) (x.stop α)) (z : OnePoint ℂ)
    (hv : (PreTrajectory.Iso.domainIso e.val.hom).toIso.vertexEquiv v.val ∈
      y.domain.segmentSet (y.start α) (y.stop α)) :
    e.markingIso α ⟨v, z⟩ =
      ⟨(⟨_, hv⟩ : y.domain.segmentSet (y.start α) (y.stop α)),
        (PreTrajectory.Iso.domainIso e.val.hom).toIso.componentDiffeomorph v.val z⟩ :=
  y.domain.injective_segmentIncl (y.start_lt_stop α) <| by
    rw [segmentIncl_markingIso_apply, TrajectoryDomain.segmentIncl_mk,
      TrajectoryDomain.segmentIncl_mk, ← AuxiliaryIso.coe_toIso,
      ← NodalGluing.Iso.mk_componentDiffeomorph_apply]

/-- **The differential of the restriction to a segment on a component** at the point `z` of a
component `v` of the segment of `x` is the real differential at `z` of the restriction
`componentDiffeomorph v` of the isomorphism of domains of `e` to that component. -/
theorem mfderiv_markingIso_mk (e : x.Iso y) (α : A)
    (v : x.domain.segmentSet (x.start α) (x.stop α)) (z : OnePoint ℂ) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (e.markingIso α) ⟨v, z⟩ =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ)
        ((PreTrajectory.Iso.domainIso e.val.hom).toIso.componentDiffeomorph v.val) z := by
  set c := (PreTrajectory.Iso.domainIso e.val.hom).toIso.componentDiffeomorph v.val
  have hv : (PreTrajectory.Iso.domainIso e.val.hom).toIso.vertexEquiv v.val ∈
      y.domain.segmentSet (y.start α) (y.stop α) := by
    rw [TrajectoryDomain.vertexEquiv_mem_segmentSet_iff, e.keepsThickening.val_start α,
      e.keepsThickening.val_stop α]
    exact TrajectoryDomain.mem_segmentSet_iff.1 v.property
  obtain ⟨w, hw⟩ : ∃ w : (y.domain.segment _ _ (y.start_lt_stop α)).V,
      ∀ z', e.markingIso α ⟨v, z'⟩ = ⟨w, c z'⟩ :=
    ⟨⟨_, hv⟩, fun z' ↦ e.markingIso_mk α v z' hv⟩
  have hc : ⇑(e.markingIso α) ∘
        Sigma.mk (β := fun _ : (x.domain.segment _ _ (x.start_lt_stop α)).V ↦ OnePoint ℂ) v =
      Sigma.mk w ∘ c :=
    funext hw
  refine (mfderiv_sigma (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℂ)) (e.markingIso α) z).trans ?_
  rw [hc]
  refine (mfderiv_comp z ((contMDiff_sigmaMk (n := 1) _).mdifferentiableAt one_ne_zero)
    ((c.contMDiff.restrictScalars' ℝ).mdifferentiableAt (by simp))).trans ?_
  rw [mfderiv_sigmaMk]
  exact ContinuousLinearMap.id_comp _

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
  -- `x.φ α` is `e.markingIso α` followed by `y.φ α`, over the same point of the base
  -- (`sigma_mk_b_trans_φ`); generalize the point to compare the two pullbacks.
  have key : ∀ s : Σ b, AuxiliaryIso 𝓘(ℂ) (⊤ : ℕ∞) (x.marking α)
      (α.val.2.chart.fibre b).marking, s = ⟨x.b α, x.φ α⟩ →
      α.val.2.chart.pullback η s.2 w z V = α.val.2.chart.pullback η (x.φ α) w z V := by
    rintro _ rfl
    rfl
  rw [← key _ (e.sigma_mk_b_trans_φ α)]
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
  · have hvs' : ε.toIso.vertexEquiv v ∈ y.domain.segmentSet (y.start α) (y.stop α) := by
      rw [TrajectoryDomain.vertexEquiv_mem_segmentSet_iff, (Iso.keepsThickening f).val_start α,
        (Iso.keepsThickening f).val_stop α]
      exact TrajectoryDomain.mem_segmentSet_iff.1 hvs
    ext V
    rw [ThickeningDatum.spherePerturbation_def, ThickeningDatum.spherePerturbation_def,
      TrajectoryDomain.segmentSphereTerm_of_mem _ hvs,
      TrajectoryDomain.segmentSphereTerm_of_mem _ hvs', Iso.pullback_φ_apply f α]
    -- Generalize the value of the constant map, the point and the vector, which the dependent
    -- types fix, to compare the two pullbacks along `y.φ α`.
    have key : ∀ c : M, c = u (y.domain.spherePoint hv' (ε.toIso.componentDiffeomorph v z)) →
        ∀ P : Σ _ : (y.domain.segment (y.start α) (y.stop α) (y.start_lt_stop α)).V,
          OnePoint ℂ, P = ⟨⟨_, hvs'⟩, ε.toIso.componentDiffeomorph v z⟩ →
        ∀ W : TangentSpace 𝓘(ℝ, ℂ) P.2,
          W = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (ε.toIso.componentDiffeomorph v) z V →
        α.val.2.chart.pullback (α.val.2.perturbation e).val (y.φ α) (fun _ ↦ c) P W =
          α.val.2.chart.pullback (α.val.2.perturbation e).val (y.φ α)
            (fun _ ↦ u (y.domain.spherePoint hv' (ε.toIso.componentDiffeomorph v z)))
            ⟨⟨_, hvs'⟩, ε.toIso.componentDiffeomorph v z⟩
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (ε.toIso.componentDiffeomorph v) z V) := by
      rintro _ rfl _ rfl _ rfl
      rfl
    refine key _ ?_ _ (Iso.markingIso_mk f α ⟨v, hvs⟩ z hvs') _ ?_
    · rw [Function.comp_apply, TrajectoryDomain.puncturedHomeomorph_spherePoint]
    · rw [Iso.mfderiv_markingIso_mk]
      rfl
  · have hvs' : ε.toIso.vertexEquiv v ∉ y.domain.segmentSet (y.start α) (y.stop α) := by
      rw [TrajectoryDomain.vertexEquiv_mem_segmentSet_iff, (Iso.keepsThickening f).val_start α,
        (Iso.keepsThickening f).val_stop α]
      exact mt TrajectoryDomain.mem_segmentSet_iff.2 hvs
    rw [ThickeningDatum.spherePerturbation_of_notMem _ _ _ _ _ hv hvs,
      ThickeningDatum.spherePerturbation_of_notMem _ _ _ _ _ hv' hvs']
    -- the zero on the right is typed by the tangent space at the image point, not `ℂ`
    exact (LinearMap.zero_comp _).symm

/-- On the cylinder `i`, where an isomorphism of trajectory domains is the translation by `c` in
the coordinates `(s, t)`, its real differential at the point with coordinates `p`, after the
differential of the coordinates at `p`, is the differential of the coordinates at `p + (c, 0)`. A
step of `cylinderPerturbation_comp_puncturedHomeomorph`. -/
private theorem mfderiv_componentDiffeomorph_cylinders_apply {D D' : TrajectoryDomain}
    (ε : D.toTreeCurve.Iso D'.toTreeCurve) (i : Fin (D.length + 1)) (c : ℝ)
    (hcd : ∀ q : ℝ × ℝ,
      ε.toIso.componentDiffeomorph (D.cylinders i)
          ((Complex.cylinderExp (q.1, (q.2 : AddCircle (1 : ℝ))) : ℂ) : OnePoint ℂ) =
        ((Complex.cylinderExp (q.1 + c, (q.2 : AddCircle (1 : ℝ))) : ℂ) : OnePoint ℂ))
    (p V : ℝ × ℝ) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (ε.toIso.componentDiffeomorph (D.cylinders i))
        ((Complex.cylinderExp (p.1, (p.2 : AddCircle (1 : ℝ))) : ℂ) : OnePoint ℂ)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ)
          (fun q : ℝ × ℝ ↦ ((Complex.cylinderExp (q.1, (q.2 : AddCircle (1 : ℝ))) : ℂ) :
            OnePoint ℂ)) p V) =
      mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ)
        (fun q : ℝ × ℝ ↦ ((Complex.cylinderExp (q.1, (q.2 : AddCircle (1 : ℝ))) : ℂ) :
          OnePoint ℂ)) (p.1 + c, p.2) V := by
  set g := fun q : ℝ × ℝ ↦ ((Complex.cylinderExp (q.1, (q.2 : AddCircle (1 : ℝ))) : ℂ) :
    OnePoint ℂ)
  set φ := ε.toIso.componentDiffeomorph (D.cylinders i)
  have hg : ∀ q, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) g q := fun q ↦
    (OnePoint.contMDiff_coe_cylinderExp_mk (n := 1)).mdifferentiableAt one_ne_zero
  have hφ : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ (g p) :=
    (φ.contMDiff.restrictScalars' ℝ).mdifferentiableAt (by simp)
  have hτ : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun q : ℝ × ℝ ↦ q + (c, 0)) p
      (ContinuousLinearMap.id ℝ (ℝ × ℝ)) :=
    ((hasFDerivAt_id p).add_const (c, 0)).hasMFDerivAt
  have hcomp : ⇑φ ∘ g = g ∘ fun q : ℝ × ℝ ↦ q + (c, 0) := by
    funext q
    simp only [Function.comp_apply, g, hcd, Prod.fst_add, Prod.snd_add, add_zero]
  have h1 := mfderiv_comp p hφ (hg p)
  have h2 := ((hg (p + (c, 0))).hasMFDerivAt.comp p hτ).mfderiv
  rw [hcomp] at h1
  have hp : p + (c, 0) = (p.1 + c, p.2) := Prod.ext rfl (add_zero _)
  rw [hp] at h2
  exact (DFunLike.congr_fun h1 V).symm.trans (DFunLike.congr_fun h2 V)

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
  set i' := Fin.cast (congrArg (· + 1) (TrajectoryDomain.length_eq_of_iso ε)) i
  set c := PreTrajectory.Iso.cylinderShift f.val.hom i
  have hi_iff : y.domain.cylinders i' ∈ y.domain.segmentSet (y.start α) (y.stop α) ↔
      x.domain.cylinders i ∈ x.domain.segmentSet (x.start α) (x.stop α) := by
    rw [TrajectoryDomain.cylinders_mem_segmentSet_iff,
      TrajectoryDomain.cylinders_mem_segmentSet_iff, Fin.val_cast,
      (Iso.keepsThickening f).val_start α, (Iso.keepsThickening f).val_stop α]
  by_cases hi : x.domain.cylinders i ∈ x.domain.segmentSet (x.start α) (x.stop α)
  · have hi' := hi_iff.2 hi
    have hi₀ : ε.toIso.vertexEquiv (x.domain.cylinders i) ∈
        y.domain.segmentSet (y.start α) (y.stop α) := by
      rw [TrajectoryDomain.vertexEquiv_cylinders]
      exact hi'
    refine LinearMap.ext fun V ↦ ?_
    rw [ThickeningDatum.cylinderPerturbation_def, ThickeningDatum.cylinderPerturbation_def,
      TrajectoryDomain.segmentCylinderTerm_of_mem _ hi,
      TrajectoryDomain.segmentCylinderTerm_of_mem _ hi']
    refine (LinearMap.comp_apply _ _ V).trans <| (Iso.pullback_φ_apply f α _ _ _ _).trans <|
      Eq.trans ?_ (LinearMap.comp_apply _ _ V).symm
    -- Generalize the value of the constant map, the point and the vector, which the dependent
    -- types fix, to compare the two pullbacks along `y.φ α`.
    have key : ∀ c' : M, c' = u (y.domain.cylinderPoint i' (p.1 + c, p.2)) →
        ∀ P : Σ _ : (y.domain.segment (y.start α) (y.stop α) (y.start_lt_stop α)).V,
          OnePoint ℂ, P = ⟨⟨_, hi'⟩,
            ((Complex.cylinderExp (p.1 + c, (p.2 : AddCircle (1 : ℝ))) : ℂ) : OnePoint ℂ)⟩ →
        ∀ W : TangentSpace 𝓘(ℝ, ℂ) P.2,
          W = mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ)
            (fun q : ℝ × ℝ ↦ ((Complex.cylinderExp (q.1, (q.2 : AddCircle (1 : ℝ))) : ℂ) :
              OnePoint ℂ)) (p.1 + c, p.2) V →
        α.val.2.chart.pullback (α.val.2.perturbation e).val (y.φ α) (fun _ ↦ c') P W =
          α.val.2.chart.pullback (α.val.2.perturbation e).val (y.φ α)
            (fun _ ↦ u (y.domain.cylinderPoint i' (p.1 + c, p.2))) ⟨⟨_, hi'⟩,
              ((Complex.cylinderExp (p.1 + c, (p.2 : AddCircle (1 : ℝ))) : ℂ) : OnePoint ℂ)⟩
            (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ)
              (fun q : ℝ × ℝ ↦ ((Complex.cylinderExp (q.1, (q.2 : AddCircle (1 : ℝ))) : ℂ) :
                OnePoint ℂ)) (p.1 + c, p.2) V) := by
      rintro _ rfl _ rfl _ rfl
      rfl
    -- On the cylinder `i`, `ε` is the multiplication by `e^{2π c}`.
    have hcd : ∀ q : ℝ × ℝ,
        ε.toIso.componentDiffeomorph (x.domain.cylinders i)
            ((Complex.cylinderExp (q.1, (q.2 : AddCircle (1 : ℝ))) : ℂ) : OnePoint ℂ) =
          ((Complex.cylinderExp (q.1 + c, (q.2 : AddCircle (1 : ℝ))) : ℂ) : OnePoint ℂ) := by
      intro q
      have ha : (TrajectoryDomain.cylinderScaling ε i : ℂ) = Complex.cylinderExp (c, 0) := by
        rw [← PreTrajectory.Iso.cylinderCoord_cylinderScaling,
          Complex.cylinderExp_cylinderCoord (Units.ne_zero _)]
      rw [TrajectoryDomain.componentDiffeomorph_cylinders_coe, ha, ← Complex.cylinderExp_add,
        Prod.mk_add_mk, zero_add, add_comm c]
    refine key _ ?_ _ ((Iso.markingIso_mk f α ⟨_, hi⟩ _ hi₀).trans ?_) _ ?_
    · rw [Function.comp_apply, PreTrajectory.Iso.puncturedHomeomorph_cylinderPoint]
    · exact Sigma.ext (Subtype.ext (TrajectoryDomain.vertexEquiv_cylinders ε i))
        (heq_of_eq (hcd p))
    · rw [Iso.mfderiv_markingIso_mk]
      exact mfderiv_componentDiffeomorph_cylinders_apply ε i c hcd p V
  · have hi' := mt hi_iff.1 hi
    rw [ThickeningDatum.cylinderPerturbation_of_notMem _ _ _ _ _ hi,
      ThickeningDatum.cylinderPerturbation_of_notMem _ _ _ _ _ hi']
    -- the two zeros are typed by the tangent spaces of `M` at two points that agree only
    -- propositionally; both are `E`
    rfl

end ThickenedTrajectory

end SymplecticGeometry.Floer

end
