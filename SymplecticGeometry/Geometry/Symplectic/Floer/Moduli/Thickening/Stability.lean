/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Basic
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.Isotropy
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.ExtraMark

/-!
# Stability of thickened trajectories and their trivial components

A thickened Floer trajectory `x` is stable when it has finitely many automorphisms
(`SymplecticGeometry.Floer.ThickenedTrajectory.IsStable`). As for Floer trajectories
(`SymplecticGeometry.Floer.Trajectory.IsStable.two_lt_encard_specialPoints`), stability forces
each trivial component of the domain (`SymplecticGeometry.Floer.PreTrajectory.IsTrivialComponent`)
to carry at least three special points.

An automorphism of the domain that lies in the isotropy group of the map `w` and is the identity
off a trivial component `v` is an automorphism of the pre-trajectory
(`SymplecticGeometry.Floer.PreTrajectory.isoOfIsotropy`). It keeps the punctures `start α` and
`stop α` and the vectors `e α` of the data, since it is an automorphism of `x` itself, and it fixes
each extra mark, since no extra mark lies on a trivial component
(`SymplecticGeometry.Floer.ThickenedTrajectory.not_isTrivialComponent_marking_inr`). So it keeps
the thickening data, and is an automorphism of `x`. With at most two special points on `v`,
there are infinitely many such automorphisms of the domain
(`PreTrajectory.IsTrivialComponent.infinite_setOf_ofComponent_mem_isotropy`).

## Main results

* `SymplecticGeometry.Floer.ThickenedTrajectory.keepsThickening_isoOfIsotropy_ofComponent`: a
  symmetry of `w` supported on a trivial component keeps the thickening data.
* `SymplecticGeometry.Floer.ThickenedTrajectory.IsStable.two_lt_encard_specialPoints`: on a
  stable thickened trajectory, each trivial component carries more than two special points.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Definition 10.3.2, for thickened Floer trajectories
  and their isomorphisms.
-/

public section

open AlgebraicTopology CategoryTheory HomotopyGroup TauCeti Set
open scoped Manifold

namespace SymplecticGeometry.Floer

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E E} {M : Type} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {n : ℕ}

variable [I.Boundaryless] [CompactSpace M] [T2Space M] {hω : ω.IsSymplectic}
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
  (x : ThickenedTrajectory σ p q h 𝔰 A)

open scoped ContDiff

/-- **A symmetry of `w` supported on a trivial component keeps the thickening data.** Let `v` be a
trivial component of the domain, and `φ` a diffeomorphism of `v` fixing its special points whose
extension by the identity to the other components lies in the isotropy group of `w`, extended to
the normalization by any value `y₀`. Then the automorphism of the pre-trajectory that it gives
(`PreTrajectory.isoOfIsotropy`) keeps the thickening data: no extra mark lies on `v`
(`not_isTrivialComponent_marking_inr`), so it fixes each of them. -/
theorem keepsThickening_isoOfIsotropy_ofComponent {v : x.domain.V} (hv : x.IsTrivialComponent v)
    (y₀ : M × AddCircle (1 : ℝ) × orderPolytope (Fin n))
    (φ : Diffeomorph.fixingSubgroup (I := 𝓘(ℂ)) (n := ∞)
      (x.domain.toTreeCurve.markingSumEmpty.specialPoints v))
    (hφ : (NodalGluing.AuxiliaryAut.ofComponent (m := x.domain.toTreeCurve.markingSumEmpty) v
        φ).val ∈ NodalGluing.AuxiliaryAut.isotropy 𝓘(ℂ) ∞ x.domain.toTreeCurve.markingSumEmpty
          (x.normalizationMap y₀)) :
    KeepsThickening x x (x.isoOfIsotropy y₀ ⟨_, hφ⟩) where
  val_start _ := rfl
  val_stop _ := rfl
  e_eq _ := rfl
  domainIso_segmentIncl_marking_point_inr α k := by
    rw [PreTrajectory.domainIso_isoOfIsotropy]
    refine NodalGluing.AuxiliaryAut.ofComponent_apply_mk_of_ne
      (m := x.domain.toTreeCurve.markingSumEmpty) (i := v) (fun he ↦ ?_) φ _
    exact x.not_isTrivialComponent_marking_inr α k (he ▸ hv)

/-- **On a stable thickened trajectory, every trivial component carries three or more special
points.** If `x` is stable, each component `v` of its domain on which its data are trivial
(`PreTrajectory.IsTrivialComponent`), sphere or cylinder, has more than two special points.
Otherwise infinitely many diffeomorphisms of `v`, extended by the identity off `v`, preserve `w`
(`PreTrajectory.IsTrivialComponent.infinite_setOf_ofComponent_mem_isotropy`), and each gives an
automorphism of `x` (`keepsThickening_isoOfIsotropy_ofComponent`), distinct ones for distinct
diffeomorphisms. No extra mark of a datum lies on such a component
(`not_isTrivialComponent_marking_inr`), so the theorem needs no hypothesis on the marks. -/
theorem IsStable.two_lt_encard_specialPoints (hx : x.IsStable) {v : x.domain.V}
    (hv : x.IsTrivialComponent v) :
    2 < (x.domain.toTreeCurve.markingSumEmpty.specialPoints v).encard := by
  refine lt_of_not_ge fun hs ↦ ?_
  let y₀ := x.map ⟨_, x.domain.mk_coe_mem_punctured (x.domain.cylinders 0) one_ne_zero⟩
  have := (hv.infinite_setOf_ofComponent_mem_isotropy y₀ hs).to_subtype
  have hfin : Finite (x.Iso x) := (x.isStable_iff_finite_iso).1 hx
  refine not_finite_iff_infinite.2 (@Infinite.of_injective _ _ this
    (fun φ ↦ (⟨InducedCategory.homMk (x.isoOfIsotropy y₀ ⟨_, φ.property⟩),
      mem_isoSubgroupoid_arrows_iff.2 <|
        x.keepsThickening_isoOfIsotropy_ofComponent hv y₀ φ.val φ.property⟩ : x.Iso x))
    fun φ ψ he ↦ Subtype.ext (NodalGluing.AuxiliaryAut.ofComponent_injective
      (m := x.domain.toTreeCurve.markingSumEmpty) v (Subtype.ext ?_))) hfin
  simpa using congrArg (fun f : x.Iso x ↦ PreTrajectory.Iso.domainIso f.val.hom) he

end ThickenedTrajectory

end SymplecticGeometry.Floer

end
