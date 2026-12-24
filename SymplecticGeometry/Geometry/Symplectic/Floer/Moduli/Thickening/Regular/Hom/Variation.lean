/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Variation
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.Iso.MFDeriv

/-!
# Variations of a thickened Floer trajectory along an isomorphism

An isomorphism `f : x ⟶ y` of thickened Floer trajectories acts on each cylinder by a translation
in `s` (`PreTrajectory.Iso.puncturedHomeomorph_cylinderPoint`), on each sphere component by a
biholomorphism (`TrajectoryDomain.puncturedHomeomorph_spherePoint`), and keeps the vectors of the
obstruction spaces (`ThickenedTrajectory.e_eq_of_hom`). This file carries a variation of `x`
(`Floer.ThickenedTrajectory.Variation`) along `f` to a variation of `y`: the maps are composed with
the inverse of the homeomorphism of punctured domains, the vectors are kept, and the point at time
`0` of the flow line of each cylinder is moved by the flow on the simplex (`simplexFlow`) for the
time by which the inverse of `f` translates that cylinder, so that the flow lines are translated
as those of `x` and `y` are (`PreTrajectory.Iso.cylinderShift_vadd_flowLine`). This is the step,
on the side of the variations, of the invariance of the regular locus under isomorphisms
([Pardon2016], §10 and Appendix C); it follows the stable-map case, where an isomorphism of nodal
curves carries smooth families to smooth families (`StableMap.IsSmoothFamily.comp_iso`).

## Main definitions and results

* `Floer.ThickenedTrajectory.Variation.map f v`: the variation of `y` carried from the variation
  `v` of `x` along `f : x ⟶ y`.
* `Variation.map_u_puncturedHomeomorph`, `Variation.map_u_cylinderPoint`, `Variation.map_e`,
  `Variation.map_c`: its maps, vectors and points of the simplex.
* `Variation.cylinderShift_vadd_flowLine_map`: its flow lines are those of `v`, translated by the
  translation of `f` on each cylinder.
* `Variation.mapVariation_map`: its variation of the map at the image under `f` of a point is
  that of `v` at that point.
* `Variation.cylinderVariation_map`: its variation of the map at `(s + cylinderShift f i, t)` on
  the cylinder `i` is that of `v` at `(s, t)`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10, the regular loci of thickened moduli spaces of
  Floer trajectories, and Appendix C, the regular locus of the setup for gluing.
-/

public noncomputable section

open AlgebraicTopology Bundle CategoryTheory Filter HomotopyGroup Set TauCeti
open scoped Manifold Topology TauCeti.ComplexManifold

namespace SymplecticGeometry

namespace Floer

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
  {β : CylinderClass (periodicSolutionLoop q.solution) (periodicSolutionLoop p.solution)}
  {h} {𝔰 : Stratum (trajectoryTriple hω harea hc σ p q h)}
  {A : Finset (Stratum.atlasIndex (fun t ↦ ThickeningDatum ω t.n) 𝔰)}

namespace Variation

variable {x y : ThickenedTrajectory σ p q β h 𝔰 A}

/-- **A variation carried along an isomorphism** `f : x ⟶ y` of thickened trajectories: the
variation of `y` whose maps are those of `v` composed with the homeomorphism of punctured domains
of the inverse of `f`, whose vectors of the obstruction spaces are those of `v`
(`e_eq_of_hom`), and whose point at time `0` on the cylinder `j` of `y` is that of `v` on the
corresponding cylinder of `x`, moved by `simplexFlow` for the time
`PreTrajectory.Iso.cylinderShift` by which the inverse of `f` translates the cylinder `j`. -/
def map (f : x ⟶ y) (v : x.Variation) : y.Variation where
  u τ := v.u τ ∘ TrajectoryDomain.puncturedHomeomorph (inv f.val.hom).domainIso
  u_zero := funext fun w ↦ by
    rw [Function.comp_apply, v.u_zero, PreTrajectory.Iso.u_puncturedHomeomorph]
  contMDiff_cylinder j := by
    refine ((v.contMDiff_cylinder
      (TrajectoryDomain.cylinderIndexEquiv (inv f.val.hom).domainIso j)).comp
      (contMDiff_fst.prodMk (((contDiff_fst.add
        (contDiff_const (c := (inv f.val.hom).cylinderShift j))).prodMk contDiff_snd).contMDiff.comp
          contMDiff_snd))).congr fun p ↦ ?_
    exact congrArg (v.u p.1) (PreTrajectory.Iso.puncturedHomeomorph_cylinderPoint _ j p.2)
  isSmoothFamily_sphere := StableMap.isSmoothFamily_iff.2 fun w ↦ by
    have hw := (TrajectoryDomain.vertexEquiv_mem_range_cylinders_iff
      (inv f.val.hom).domainIso).not.2 w.prop
    refine ((StableMap.isSmoothFamily_iff.1 v.isSmoothFamily_sphere ⟨_, hw⟩).comp
      (contMDiff_fst.prodMk
      (((inv f.val.hom).domainIso.toIso.contMDiff_componentDiffeomorph_real w.val).comp
        contMDiff_snd))).congr fun p ↦ ?_
    simp only [Function.comp_apply, TrajectoryDomain.puncturedHomeomorph_spherePoint]
  e := v.e
  contDiff_e := v.contDiff_e
  e_zero := by rw [v.e_zero, e_eq_of_hom f]
  c τ j := simplexFlow n ((inv f.val.hom).cylinderShift j)
    (v.c τ (TrajectoryDomain.cylinderIndexEquiv (inv f.val.hom).domainIso j))
  contDiff_c := contDiff_pi.2 fun j ↦ contDiffOn_univ.1 <|
    contDiffOn_simplexFlow_comp contDiffOn_const (contDiff_pi.1 v.contDiff_c _).contDiffOn
      fun τ _ ↦ v.mem_orderPolytope τ _
  c_zero := funext fun j ↦ by
    rw [v.c_zero, ← PreTrajectory.Iso.cylinderShift_vadd_flowLine (inv f.val.hom) j,
      SimplexFlowLine.vadd_apply_zero, SimplexFlowLine.apply_eq_simplexFlow]
  mem_orderPolytope τ j := simplexFlow_mem_orderPolytope _ (v.mem_orderPolytope τ _)
  startVertex_through τ j := by
    rw [← SimplexFlowLine.vadd_through _ _ (v.mem_orderPolytope τ _),
      SimplexFlowLine.startVertex_vadd, v.startVertex_through,
      ← PreTrajectory.Iso.cylinderShift_vadd_flowLine (inv f.val.hom) j,
      SimplexFlowLine.startVertex_vadd]
  endVertex_through τ j := by
    rw [← SimplexFlowLine.vadd_through _ _ (v.mem_orderPolytope τ _),
      SimplexFlowLine.endVertex_vadd, v.endVertex_through,
      ← PreTrajectory.Iso.cylinderShift_vadd_flowLine (inv f.val.hom) j,
      SimplexFlowLine.endVertex_vadd]
  tendsto_cylinder j := by
    set b := (inv f.val.hom).cylinderShift j
    have hT : Tendsto (fun z : ℝ × ℝ ↦ (z.1 + b, z.2)) (comap (fun z : ℝ × ℝ ↦ |z.1|) atTop)
        (comap (fun z : ℝ × ℝ ↦ |z.1|) atTop) :=
      tendsto_comap_iff.2 <| tendsto_atTop_mono (fun z ↦ by
          have := abs_sub_abs_le_abs_sub z.1 (-b)
          rw [sub_neg_eq_add] at this
          simp only [Function.comp_apply, abs_neg] at this ⊢
          linarith)
        (tendsto_atTop_add_const_right _ (-|b|) tendsto_comap)
    refine ((v.tendsto_cylinder
      (TrajectoryDomain.cylinderIndexEquiv (inv f.val.hom).domainIso j)).comp hT).congr fun z ↦ ?_
    simp only [Function.comp_apply, familyVariationField_apply]
    rw [← PreTrajectory.Iso.u_puncturedHomeomorph (inv f.val.hom),
      PreTrajectory.Iso.puncturedHomeomorph_cylinderPoint]

variable (f : x ⟶ y) (v : x.Variation)

/-- The maps of a variation carried along `f` are those of the variation composed with the
homeomorphism of punctured domains of the inverse of `f`. -/
theorem map_u (τ : ℝ) :
    (v.map f).u τ = v.u τ ∘ TrajectoryDomain.puncturedHomeomorph (inv f.val.hom).domainIso :=
  (rfl)

/-- The maps of a variation carried along `f`, at the image under `f` of a point of the punctured
domain of `x`, are those of the variation at that point. -/
@[simp]
theorem map_u_puncturedHomeomorph (τ : ℝ) (w : x.domain.punctured) :
    (v.map f).u τ (TrajectoryDomain.puncturedHomeomorph f.val.hom.domainIso w) = v.u τ w := by
  rw [map_u, Function.comp_apply, PreTrajectory.domainIso_inv,
    TrajectoryDomain.puncturedHomeomorph_symm, Homeomorph.symm_apply_apply]

/-- **On a cylinder, a variation carried along `f` is translated in `s`**: its maps at the point
`(s + cylinderShift f i, t)` of the cylinder `i` of `y` are those of the variation at the point
`(s, t)` of the cylinder `i` of `x`. -/
@[simp]
theorem map_u_cylinderPoint (τ : ℝ) (i : Fin (x.domain.length + 1)) (s t : ℝ) :
    (v.map f).u τ (y.domain.cylinderPoint
        (TrajectoryDomain.cylinderIndexEquiv f.val.hom.domainIso i)
        (s + f.val.hom.cylinderShift i, t)) =
      v.u τ (x.domain.cylinderPoint i (s, t)) := by
  rw [← PreTrajectory.Iso.puncturedHomeomorph_cylinderPoint f.val.hom i (s, t),
    map_u_puncturedHomeomorph]

/-- The vectors of the obstruction spaces of a variation carried along `f` are those of the
variation. -/
@[simp]
theorem map_e (τ : ℝ) : (v.map f).e τ = v.e τ :=
  (rfl)

/-- The point at time `0` on the cylinder `j` of a variation carried along `f` is that of the
variation on the corresponding cylinder of `x`, moved by the flow on the simplex for the time by
which the inverse of `f` translates the cylinder `j`. -/
theorem map_c (τ : ℝ) (j : Fin (y.domain.length + 1)) :
    (v.map f).c τ j = simplexFlow n ((inv f.val.hom).cylinderShift j)
      (v.c τ (TrajectoryDomain.cylinderIndexEquiv (inv f.val.hom).domainIso j)) :=
  (rfl)

/-- **The flow lines of a variation carried along `f` are translated**: the flow line of the
cylinder `i` of `y`, translated by `cylinderShift f i`, is that of the variation on the cylinder
`i` of `x`, as for the flow lines of `y` and `x` themselves
(`PreTrajectory.Iso.cylinderShift_vadd_flowLine`). -/
@[simp]
theorem cylinderShift_vadd_flowLine_map (τ : ℝ) (i : Fin (x.domain.length + 1)) :
    f.val.hom.cylinderShift i +ᵥ (v.map f).flowLine τ
        (TrajectoryDomain.cylinderIndexEquiv f.val.hom.domainIso i) =
      v.flowLine τ i := by
  rw [SimplexFlowLine.ext_apply_zero_iff, SimplexFlowLine.vadd_apply_zero,
    SimplexFlowLine.apply_eq_simplexFlow, flowLine_apply_zero, flowLine_apply_zero, map_c,
    simplexFlow_simplexFlow _ _ (v.mem_orderPolytope τ _), PreTrajectory.Iso.cylinderShift_inv]
  simp [simplexFlow_zero (v.mem_orderPolytope τ i)]

/-- **The variation of the map of a variation carried along `f`** at the image under `f` of a
point of the punctured domain of `x` is that of the variation at that point. -/
@[simp]
theorem mapVariation_map (w : x.domain.punctured) :
    (v.map f).mapVariation (TrajectoryDomain.puncturedHomeomorph f.val.hom.domainIso w) =
      v.mapVariation w := by
  rw [mapVariation_apply, mapVariation_apply]
  congr 1
  funext τ
  exact map_u_puncturedHomeomorph f v τ w

/-- **The variation of the map of a variation carried along `f` on a cylinder** at the point
`(s + cylinderShift f i, t)` of the cylinder `i` of `y` is that of the variation at the point
`(s, t)` of the cylinder `i` of `x`. -/
@[simp]
theorem cylinderVariation_map (i : Fin (x.domain.length + 1)) (s t : ℝ) :
    (v.map f).cylinderVariation
        (TrajectoryDomain.cylinderIndexEquiv f.val.hom.domainIso i)
        (s + f.val.hom.cylinderShift i, t) =
      v.cylinderVariation i (s, t) := by
  rw [cylinderVariation_def, cylinderVariation_def,
    ← PreTrajectory.Iso.puncturedHomeomorph_cylinderPoint f.val.hom i (s, t), mapVariation_map]

end Variation

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
