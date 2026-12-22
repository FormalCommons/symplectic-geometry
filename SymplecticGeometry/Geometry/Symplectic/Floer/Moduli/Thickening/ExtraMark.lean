/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Basic
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.MFDeriv.Prod

/-!
# The extra marks of a thickened trajectory lie on no trivial component

For a thickened Floer trajectory `x` and a datum `α`, each extra mark `k` of `α` is a point of the
segment of `α` that does not lie over a puncture
(`Floer.ThickenedTrajectory.mk_segmentIncl_marking_point_inr_mem_punctured`), and the map of `x`,
read through the face of the place of `α` (`Floer.PreTrajectory.faceMap`), sends it into the
divisor of `α` (`Floer.ThickenedTrajectory.faceMap_mem_divisor`). There the map is transverse to
the divisor, so the derivative there of any map transverse to the divisor that takes this value
has rank at least two (`Floer.ThickenedTrajectory.not_rank_mfderiv_le_one_of_isTransverseAt`, by
`Floer.not_isTransverseAt_of_rank_mfderiv_le_one`). The map read through a face takes the same
value at two points where the map `w` does (`Floer.PreTrajectory.faceMap_eq_of_map_eq`).

The component that carries the mark is therefore not trivial in the sense of
`Floer.Trajectory.IsTrivialComponent`:

* on a sphere where `u` is constant, the map read through the face is constant, since on a tree of
  spheres the other two coordinates are those of the point of attachment
  (`Floer.ThickenedTrajectory.not_forall_sphereMap_eq_of_marking_inr`);
* on a cylinder whose flow line is constant and whose map does not depend on `s`, the map read
  through the face depends only on `t`, so its derivative has rank at most one
  (Tau Ceti's `TauCeti.mfderiv_comp_snd`,
  `Floer.ThickenedTrajectory.not_trivial_cylinder_of_marking_inr`).

`Floer.ThickenedTrajectory.not_trivial_component_marking_inr` puts the two cases together, with
the condition of `Floer.Trajectory.IsTrivialComponent` written out for the pre-trajectory of `x`,
since that predicate is stated for trajectories.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Definition 10.3.2, the transversality of a thickened
  Floer trajectory to the divisor of a thickening datum.
-/

public section

open AlgebraicTopology CategoryTheory HomotopyGroup TauCeti TauCeti.NodalGluing Set
open scoped Manifold

namespace SymplecticGeometry.Floer

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E E} {M : Type} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {n : ℕ}

namespace PreTrajectory

variable {σ : JHSimplex ω n} {p : DiscCappedOrbit ω (σ.vertexH 0)}
  {q : DiscCappedOrbit ω (σ.vertexH (Fin.last n))} (x : PreTrajectory σ p q)

/-- The map of a pre-trajectory read through a face takes the same value at two points where the
map `w` does: it is `w` with its simplex coordinate read in the face. -/
theorem faceMap_eq_of_map_eq {k : ℕ} (e : Fin (k + 1) → Fin (n + 1)) {z z' : x.domain.punctured}
    (h : x.map z = x.map z') : x.faceMap e z = x.faceMap e z' := by
  rw [faceMap_def, faceMap_def, ← fst_map, ← fst_map, h]

end PreTrajectory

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

/-- **An extra mark lies over no puncture.** The extra mark `k` of a datum `α`, carried into the
normalization of the domain by `segmentIncl`, lies in the punctured domain: it is neither of the
two marks of the segment, which are its marks `inl`. -/
theorem mk_segmentIncl_marking_point_inr_mem_punctured (α : A) (k : Fin α.val.2.r) :
    Quotient.mk (gluedRelSetoid x.domain.data)
        (x.domain.segmentIncl (x.start α) (x.stop α) (x.start_lt_stop α)
          ((x.marking α).point (.inr k))) ∈ x.domain.punctured :=
  TrajectoryDomain.mk_segmentIncl_mem_punctured (x.start_lt_stop α) <|
    (x.domain.segment _ _ (x.start_lt_stop α)).mk_point_mem_punctured (x.marking α) fun l hl ↦ by
      rw [← x.marking_point_inl] at hl
      exact Sum.inr_ne_inl ((x.marking α).point_injective hl)

/-- **The map sends each extra mark into the divisor.** At the extra mark `k` of a datum `α`, the
map of `x` read through the face of the place of `α` takes a value in the divisor of `α`. -/
theorem faceMap_mem_divisor (α : A) (k : Fin α.val.2.r) :
    x.faceMap α.val.fst.val.e ⟨_, x.mk_segmentIncl_marking_point_inr_mem_punctured α k⟩ ∈
      simplexIncl M _ '' α.val.2.divisor :=
  (x.mem_divisor_iff α _ ⟨_, mem_range_self _, rfl⟩).2 ⟨k, rfl⟩

/-- **The map has rank at least two at an extra mark.** If a map `f` from a manifold takes at `z`
the value of the map of `x`, read through the face of the place of `α`, at the extra mark `k` of
`α`, and is transverse there to the divisor of `α`, then its derivative at `z` does not have rank
at most one. -/
theorem not_rank_mfderiv_le_one_of_isTransverseAt {E_S H_S : Type*} [NormedAddCommGroup E_S]
    [NormedSpace ℝ E_S] [TopologicalSpace H_S] {I_S : ModelWithCorners ℝ E_S H_S} {S : Type*}
    [TopologicalSpace S] [ChartedSpace H_S S] (α : A) (k : Fin α.val.2.r)
    {f : S → M × AddCircle (1 : ℝ) × (Fin α.val.fst.val.k → ℝ)} {z : S}
    (hf : f z = x.faceMap α.val.fst.val.e
      ⟨_, x.mk_segmentIncl_marking_point_inr_mem_punctured α k⟩)
    (ht : IsTransverseAt I_S I α.val.2.divisor f z) :
    ¬(mfderiv I_S (I.prod (𝓘(ℝ).prod 𝓘(ℝ, Fin α.val.fst.val.k → ℝ))) f z).toLinearMap.rank ≤
      1 := by
  intro hr
  have hD := x.faceMap_mem_divisor α k
  rw [← hf] at hD
  obtain ⟨q, hq, hqf⟩ := hD
  have c := (isDivisorModel_iff.1 α.val.2.isDivisorModel_divisor q hq).some
  exact not_isTransverseAt_of_rank_mfderiv_le_one ⟨q, hq, hqf⟩ c (hqf ▸ c.mem_source) hr ht

/-- **No extra mark lies on a sphere where `u` is constant.** If the extra mark `k` of a datum `α`
lies on a component `v` that is not a cylinder, then the map of the sphere `v` is not constant:
otherwise the map read through the face would be constant on `v`, and could not be transverse to
the divisor at the mark. -/
theorem not_forall_sphereMap_eq_of_marking_inr (α : A) (k : Fin α.val.2.r) {v : x.domain.V}
    (hv : v ∉ range x.domain.cylinders)
    (hk : (x.domain.segmentIncl (x.start α) (x.stop α) (x.start_lt_stop α)
      ((x.marking α).point (.inr k))).1 = v) :
    ¬∀ z z', x.sphereMap hv z = x.sphereMap hv z' := by
  intro hconst
  set P := x.domain.segmentIncl (x.start α) (x.stop α) (x.start_lt_stop α)
    ((x.marking α).point (.inr k))
  have hy : (⟨_, x.mk_segmentIncl_marking_point_inr_mem_punctured α k⟩ : x.domain.punctured) =
      x.domain.spherePoint hv P.2 :=
    Subtype.ext ((congrArg (Quotient.mk _) (Sigma.ext hk HEq.rfl : P = ⟨v, P.2⟩)).trans
      (TrajectoryDomain.coe_spherePoint _ hv _).symm)
  set f := fun z ↦ x.faceMap α.val.fst.val.e (x.domain.spherePoint hv z)
  have hfc : f = fun _ ↦ f P.2 := funext fun z ↦
    x.faceMap_eq_of_map_eq _ <| by
      rw [PreTrajectory.map_spherePoint, PreTrajectory.map_spherePoint,
        ← PreTrajectory.sphereMap_apply, ← PreTrajectory.sphereMap_apply, hconst z P.2]
  have hs := TrajectoryDomain.fst_segmentIncl_mem_segmentSet (x.start_lt_stop α)
    ((x.marking α).point (.inr k))
  refine x.not_rank_mfderiv_le_one_of_isTransverseAt α k (f := f) (z := P.2) (congrArg _ hy.symm)
    ((x.isTransverse_sphere α v hv (hk ▸ hs)).isTransverseAt P.2) ?_
  rw [hfc, mfderiv_const, ContinuousLinearMap.toLinearMap_zero, LinearMap.rank_zero]
  exact zero_le_one

/-- **No extra mark lies on a cylinder where the flow line is constant and the map does not depend
on `s`.** If the extra mark `k` of a datum `α` lies on the cylinder `i`, then the flow line of the
cylinder is not constant or its map depends on `s`: otherwise the map read through the face would
depend only on `t` on the cylinder, so that its derivative would have rank at most one, and it
could not be transverse to the divisor at the mark. -/
theorem not_trivial_cylinder_of_marking_inr (α : A) (k : Fin α.val.2.r)
    {i : Fin (x.domain.length + 1)}
    (hk : (x.domain.segmentIncl (x.start α) (x.stop α) (x.start_lt_stop α)
      ((x.marking α).point (.inr k))).1 = x.domain.cylinders i) :
    ¬((∀ s s', x.flowLine i s = x.flowLine i s') ∧
      ∀ s s' t, x.cylinderMap i (s, t) = x.cylinderMap i (s', t)) := by
  rintro ⟨hℓ, hu⟩
  have hp := x.mk_segmentIncl_marking_point_inr_mem_punctured α k
  set P := x.domain.segmentIncl (x.start α) (x.stop α) (x.start_lt_stop α)
    ((x.marking α).point (.inr k))
  have hPeq : P = ⟨x.domain.cylinders i, P.2⟩ := Sigma.ext hk .rfl
  have h0 := x.domain.mk_mem_punctured_iff.1 hp i
  obtain ⟨ζ, hζ⟩ := OnePoint.ne_infty_iff_exists.1 fun h ↦
    h0.2 (hPeq.trans (congrArg (Sigma.mk _) h))
  have hζ0 : ζ ≠ 0 := by
    rintro rfl
    exact h0.1 (hPeq.trans (congrArg (Sigma.mk _) hζ.symm))
  obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective (Complex.cylinderCoord ζ).2
  have hy : x.domain.cylinderPoint i ((Complex.cylinderCoord ζ).1, t) = ⟨_, hp⟩ := by
    refine Subtype.ext ?_
    rw [TrajectoryDomain.coe_cylinderPoint]
    refine congrArg _ (hPeq.trans (congrArg (Sigma.mk _) (hζ.symm.trans ?_))).symm
    rw [show ((t : ℝ) : AddCircle (1 : ℝ)) = (Complex.cylinderCoord ζ).2 from ht,
      Prod.mk.eta, Complex.cylinderExp_cylinderCoord hζ0]
  set f := fun z ↦ x.faceMap α.val.fst.val.e (x.domain.cylinderPoint i z)
  have hfs : f = (fun t ↦ f (0, t)) ∘ Prod.snd := funext fun z ↦
    x.faceMap_eq_of_map_eq _ <| by
      rw [PreTrajectory.map_cylinderPoint, PreTrajectory.map_cylinderPoint,
        ← PreTrajectory.cylinderMap_apply, ← PreTrajectory.cylinderMap_apply, hu z.1 0 z.2]
      exact congrArg _ (congrArg _ (Subtype.ext (by
        rw [SimplexFlowLine.coe_curve_apply, SimplexFlowLine.coe_curve_apply, hℓ z.1 0])))
  have hs := TrajectoryDomain.fst_segmentIncl_mem_segmentSet (x.start_lt_stop α)
    ((x.marking α).point (.inr k))
  refine x.not_rank_mfderiv_le_one_of_isTransverseAt α k (f := f)
    (z := ((Complex.cylinderCoord ζ).1, t)) (congrArg _ hy)
    ((x.isTransverse_cylinder α i (hk ▸ hs)).isTransverseAt _) ?_
  rw [← mfderiv_prod_modelWithCornersSelf_source, hfs, TauCeti.mfderiv_comp_snd,
    ContinuousLinearMap.toLinearMap_comp]
  exact (LinearMap.rank_comp_le_left _ _).trans
    ((LinearMap.rank_le_domain _).trans_eq (Module.rank_self ℝ))

/-- **No extra mark lies on a trivial component.** The component of the domain that carries the
extra mark `k` of a datum `α` is not trivial in the sense of `Trajectory.IsTrivialComponent`,
whose condition is written out here for the pre-trajectory of `x`: it is not a cylinder whose
flow line is constant and whose map does not depend on `s`
(`not_trivial_cylinder_of_marking_inr`), nor a sphere where `u` is constant
(`not_forall_sphereMap_eq_of_marking_inr`). -/
theorem not_trivial_component_marking_inr (α : A) (k : Fin α.val.2.r) :
    ¬((∀ i, x.domain.cylinders i = (x.domain.segmentIncl (x.start α) (x.stop α)
          (x.start_lt_stop α) ((x.marking α).point (.inr k))).1 →
        (∀ s s', x.flowLine i s = x.flowLine i s') ∧
          ∀ s s' t, x.cylinderMap i (s, t) = x.cylinderMap i (s', t)) ∧
      ∀ hv : (x.domain.segmentIncl (x.start α) (x.stop α) (x.start_lt_stop α)
          ((x.marking α).point (.inr k))).1 ∉ range x.domain.cylinders,
        ∀ z z', x.sphereMap hv z = x.sphereMap hv z') := by
  rintro ⟨hcyl, hsph⟩
  by_cases hv : (x.domain.segmentIncl (x.start α) (x.stop α) (x.start_lt_stop α)
      ((x.marking α).point (.inr k))).1 ∈ range x.domain.cylinders
  · obtain ⟨i, hi⟩ := hv
    exact x.not_trivial_cylinder_of_marking_inr α k hi.symm (hcyl i hi)
  · exact x.not_forall_sphereMap_eq_of_marking_inr α k hv rfl (hsph hv)

end ThickenedTrajectory

end SymplecticGeometry.Floer

end
