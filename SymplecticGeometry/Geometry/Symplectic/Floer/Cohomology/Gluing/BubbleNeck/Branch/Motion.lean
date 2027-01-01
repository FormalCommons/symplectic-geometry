/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Cohomology.Gluing.BubbleNeck.Branch.Basic
public import SymplecticGeometry.Geometry.Symplectic.Floer.Cohomology.Gluing.Motion

/-!
# The branch maps at a bubble node, read through the domain motion

Let `x` be a thickened trajectory, `ρ = x.motionRadius` its motion radius, and `g` a gluing
parameter of `x` that is a small motion, `hy : g.IsSmallMotion`. Each branch `e` of `x.domain`
has its flag point `a` on the component `v`, and in the moved domain `g.deformDomain` the flag
point of `e` is `g.domainMotion hy v a` (`GluingParam.domainMotion_flagPoint`). This file shows
that the coordinate centred at the moved flag point, pulled back by the domain motion, is the
coordinate centred at `a`, on the disc of radius `ρ` about `0`
(`GluingParam.domainMotion_symm_centeredPoint_deformDomain`):

* for a finite flag point `a`, the moved one is `a + d`, the centred coordinates are the
  translations `w ↦ w + a + d` and `w ↦ w + a` (`TreeCurve.snd_centeredPoint_of_eq_coe`), and
  the inverse of the motion is the translation by `-d` on the closed disc of radius `ρ` about
  `a + d` (`GluingParam.domainMotion_symm_eq_sub`);
* for a flag point at `∞`, the slice keeps it at `∞`, both centred coordinates are `w ↦ 1 / w`
  (`TreeCurve.snd_centeredPoint_of_eq_infty`), and for `‖w‖ ≤ ρ` the norm of `1 / w` is at least
  `1 / (2 ρ)`, where the inverse of the motion is the identity
  (`GluingParam.domainMotion_symm_eq_self_of_le_norm`).

So the branch maps of `x` at a bubble node (`Floer.PreTrajectory.branchMap`) read `x.u` through
the domain motion in the moved centred coordinate: for `‖w‖ ≤ ρ` the branch map at `w` is the
chart image of `x.u` at `(v, (g.domainMotion hy v)⁻¹ w')`, where `w'` is the point of the moved
centred coordinate `w`; on a disc whose radius does not depend on `g`, that point lies in the
punctured domain and its value in the source of the chart. Following Pardon [Pardon2016], §C.1
and §C.6, this is the form in which the pregluing compares the branch maps with the moved domain.

## Main results

* `Floer.ThickenedTrajectory.GluingParam.domainMotion_symm_centeredPoint_deformDomain`:
  on the disc of radius `ρ`, the inverse of the domain motion carries the point of the moved
  centred coordinate `w` to the point of the centred coordinate `w` of `x.domain`.
* `Floer.ThickenedTrajectory.GluingParam.branchMap_eq_normalizationMap_domainMotion_symm`:
  on that disc, the branch map is `x.u` read through the domain motion in the moved centred
  coordinate.
* `Floer.ThickenedTrajectory.exists_pos_branchMap_eq_extChartAt_domainMotion_symm`:
  some `r > 0` such that, for every small motion `g`, on the disc of radius `r` both branch maps
  read `x.u` through the domain motion at points of the punctured domain whose values lie in the
  source of the chart.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C, §C.1, §C.3 and §C.6.
-/

public noncomputable section

open Set Metric TauCeti NodalGluing
open scoped OnePoint Matrix

namespace SymplecticGeometry

namespace Floer

namespace ThickenedTrajectory

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E E} {M : Type} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {n : ℕ}
  [I.Boundaryless] [CompactSpace M] [T2Space M] {hω : ω.IsSymplectic}
  {R : ReferenceLoops I ω} {c : ZerothHomotopy C(AddCircle (1 : ℝ), M)}
  {σ : JHSimplex ω n} {p : LoopCappedOrbit R (σ.vertexH 0) c}
  {q : LoopCappedOrbit R (σ.vertexH (Fin.last n)) c}
  {β : CylinderClass (periodicSolutionLoop q.solution) (periodicSolutionLoop p.solution)}
  {h} {𝔰 : Stratum (trajectoryTriple hω σ p q h)}
  {A : Finset (Stratum.atlasIndex (fun t ↦ ThickeningDatum ω t.n) 𝔰)}
  {x : ThickenedTrajectory σ p q β h 𝔰 A}

namespace GluingParam

variable {g : x.GluingParam} (hy : g.IsSmallMotion)

/-- **The domain motion carries the centred coordinate of `x.domain` to the moved one.** For a
branch `e` of `x.domain` with flag point on the component `v`, and `‖w‖ ≤ ρ` for
`ρ = x.motionRadius`, the inverse of the domain motion of `v` carries the point of the coordinate
`w` centred at the moved flag point of `e` in `g.deformDomain` to the point of the coordinate `w`
centred at the flag point of `e` in `x.domain`. -/
theorem domainMotion_symm_centeredPoint_deformDomain (e : x.domain.Flag × Bool) {w : ℂ}
    (hw : ‖w‖ ≤ x.motionRadius) :
    (⟨(flagPoint x.domain.data e).1, (g.domainMotion hy (flagPoint x.domain.data e).1).symm
        (g.deformDomain.centeredPoint e w).2⟩ : Σ _ : x.domain.V, OnePoint ℂ) =
      x.domain.centeredPoint e w := by
  refine Sigma.ext (StableCurve.TreeCurve.fst_centeredPoint _ e w).symm (heq_of_eq ?_)
  have hm' : (flagPoint g.deformDomain.data e).2 =
      g.domainMotion hy (flagPoint x.domain.data e).1 (flagPoint x.domain.data e).2 := by
    rw [g.domainMotion_flagPoint hy e]
  generalize ha : (flagPoint x.domain.data e).2 = a at hm'
  induction a using OnePoint.rec with
  | infty =>
    rw [domainMotion_infty] at hm'
    rcases eq_or_ne w 0 with rfl | hw0
    · have h₀ : (g.deformDomain.centeredPoint e 0).2 = ∞ :=
        (congrArg Sigma.snd
          (StableCurve.TreeCurve.centeredPoint_zero g.deformDomain.toTreeCurve e)).trans hm'
      rw [h₀, domainMotion_symm_infty, StableCurve.TreeCurve.centeredPoint_zero, ha]
    have hinf : ∞ ∈ x.domain.marking.specialPoints (flagPoint x.domain.data e).1 :=
      (Marking.mem_specialPoints_iff_exists_specialPoint _).2
        ⟨.inl e, by rw [Marking.specialPoint_inl], by rw [Marking.specialPoint_inl, ha]⟩
    have h₁ : (g.deformDomain.centeredPoint e w).2 = ↑(1 / w) :=
      StableCurve.TreeCurve.snd_centeredPoint_of_eq_infty _ hm' hw0
    have h₂ : (x.domain.centeredPoint e w).2 = ↑(1 / w) :=
      StableCurve.TreeCurve.snd_centeredPoint_of_eq_infty _ ha hw0
    have hρ := x.motionRadius_pos
    rw [h₁, h₂, domainMotion_symm_eq_self_of_le_norm hy hinf]
    rw [norm_div, norm_one]
    exact one_div_le_one_div_of_le (norm_pos_iff.2 hw0) (by linarith)
  | coe a =>
    have hi : (.inl e : x.domain.Flag × Bool ⊕ Fin 2) ∈
        x.motionIndices (flagPoint x.domain.data e).1 :=
      mem_motionIndices_iff.2 ⟨by rw [Marking.specialPoint_inl],
        by rw [Marking.specialPoint_inl, ha]; exact OnePoint.coe_ne_infty a⟩
    have hc : x.motionCenter _ ⟨_, hi⟩ = a := by
      have h := congrArg Sigma.snd (specialPoint_eq_motionCenter ⟨_, hi⟩)
      rw [Marking.specialPoint_inl, ha] at h
      exact (OnePoint.coe_injective h).symm
    rw [← hc, domainMotion_motionCenter] at hm'
    have h₁ : (g.deformDomain.centeredPoint e w).2 = ↑(w + (x.motionCenter _ ⟨_, hi⟩ +
        x.motionDisplacement g.y _ ⟨_, hi⟩)) :=
      StableCurve.TreeCurve.snd_centeredPoint_of_eq_coe _ hm' w
    have h₂ : (x.domain.centeredPoint e w).2 = ↑(w + a) :=
      StableCurve.TreeCurve.snd_centeredPoint_of_eq_coe _ ha w
    rw [h₁, h₂, domainMotion_symm_eq_sub hy (i := ⟨_, hi⟩) (by simpa using hw), ← hc]
    dsimp only
    congr 1
    ring

/-- **A point of the moved domain read back through the domain motion.** For a branch `e` and
`‖w‖ ≤ x.motionRadius`, let `(v, w')` be the point of the coordinate `w` centred at the moved
flag point of `e` in `g.deformDomain`. Then `(v, (g.domainMotion hy v)⁻¹ w')` is the point of the
coordinate `w` centred at the flag point of `e` in `x.domain`. This is
`domainMotion_symm_centeredPoint_deformDomain` with the component written as that of the point of
the moved domain. -/
theorem mk_domainMotion_symm_centeredPoint_deformDomain (e : x.domain.Flag × Bool) {w : ℂ}
    (hw : ‖w‖ ≤ x.motionRadius) :
    (⟨(g.deformDomain.centeredPoint e w).1, (g.domainMotion hy
        (g.deformDomain.centeredPoint e w).1).symm (g.deformDomain.centeredPoint e w).2⟩ :
        Σ _ : x.domain.V, OnePoint ℂ) =
      x.domain.centeredPoint e w := by
  have hv : (g.deformDomain.centeredPoint e w).1 = (flagPoint x.domain.data e).1 := by
    have h := congrArg Sigma.fst (g.domainMotion_flagPoint hy e)
    exact (g.deformDomain.fst_centeredPoint _ w).trans h
  rw [hv]
  exact g.domainMotion_symm_centeredPoint_deformDomain hy e hw

variable (x) in
/-- **The branch maps read through the domain motion.** For a small motion `g`, a bubble node `f`
of `x.domain`, a side `b`, and `‖w‖ ≤ ρ` for `ρ = x.motionRadius`, the branch map of `x` at
`(f, b)` at `w` is the chart image of `x.u` at the point `(v, (g.domainMotion hy v)⁻¹ w')` of
the component `v` of the flag point, where `w'` is the point of the coordinate `w` centred at the
moved flag point of `(f, b)` in `g.deformDomain` (through `TrajectoryDomain.normalizationMap`,
which takes the chart image of the value at the node where that point leaves the punctured
domain). -/
theorem branchMap_eq_normalizationMap_domainMotion_symm
    (f : {f : x.domain.Flag // f ∉ range x.domain.breakNode}) (b : Bool) {w : ℂ}
    (hw : ‖w‖ ≤ x.motionRadius) :
    x.branchMap f b w =
      x.domain.normalizationMap (extChartAt I (x.u (x.domain.nodePoint f)) ∘ x.u)
        (extChartAt I (x.u (x.domain.nodePoint f)) (x.u (x.domain.nodePoint f)))
        ⟨(flagPoint x.domain.data (f.val, b)).1,
          (g.domainMotion hy (flagPoint x.domain.data (f.val, b)).1).symm
            (g.deformDomain.centeredPoint ((f.val, b) : x.domain.Flag × Bool) w).2⟩ := by
  rw [PreTrajectory.branchMap_def, domainMotion_symm_centeredPoint_deformDomain hy _ hw]

end GluingParam

variable (x) in
/-- **A disc on which the branch maps read `x.u` through the domain motion.** For a bubble node
`f` of `x.domain`, some `r > 0` (a property of `x` and `f`, not data, and the same for every
gluing parameter) is such that for every small motion `g`, every `w` with `‖w‖ < r` and both
sides `b`: with `v` the component of the flag point of `(f, b)` and `w'` the point of the
coordinate `w` centred at the moved flag point in `g.deformDomain`, the point
`(v, (g.domainMotion hy v)⁻¹ w')` lies in the punctured domain of `x`, the value of `x.u` there
lies in the source of the extended chart at the value at the node, and the branch map at `w` is
the chart image of that value. -/
theorem exists_pos_branchMap_eq_extChartAt_domainMotion_symm
    (f : {f : x.domain.Flag // f ∉ range x.domain.breakNode}) :
    ∃ r > 0, ∀ (g : x.GluingParam) (hy : g.IsSmallMotion), ∀ w ∈ ball (0 : ℂ) r, ∀ b,
      ∃ h : Quotient.mk (gluedRelSetoid x.domain.data)
          ⟨(flagPoint x.domain.data (f.val, b)).1,
            (g.domainMotion hy (flagPoint x.domain.data (f.val, b)).1).symm
              (g.deformDomain.centeredPoint ((f.val, b) : x.domain.Flag × Bool) w).2⟩ ∈
            x.domain.punctured,
        x.u ⟨_, h⟩ ∈ (extChartAt I (x.u (x.domain.nodePoint f))).source ∧
          x.branchMap f b w = extChartAt I (x.u (x.domain.nodePoint f)) (x.u ⟨_, h⟩) := by
  obtain ⟨r, hr, hb⟩ := x.exists_pos_branchMap_eq_extChartAt f
  refine ⟨min r x.motionRadius, lt_min hr x.motionRadius_pos, fun g hy w hw b ↦ ?_⟩
  have hw' : ‖w‖ ≤ x.motionRadius := by
    rw [mem_ball, dist_zero_right] at hw
    exact (hw.trans_le (min_le_right _ _)).le
  rw [g.domainMotion_symm_centeredPoint_deformDomain hy _ hw']
  exact hb w (ball_subset_ball (min_le_left _ _) hw) b

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
