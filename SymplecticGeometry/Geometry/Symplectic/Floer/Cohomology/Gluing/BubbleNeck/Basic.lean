/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Analysis.Calculus.BumpFunction.Flattening
public import SymplecticGeometry.Geometry.Symplectic.Floer.Cohomology.Gluing.BubbleNeck.Branch.Motion
public import TauCeti.Analysis.SpecialFunctions.LinearCutoff
import SymplecticGeometry.Analysis.SpecialFunctions.SmoothTransition.Basic

/-!
# The neck map of a bubble node

Let `x` be a thickened trajectory, `f` a bubble node of its domain (a node that is not a break),
and `g` a gluing parameter of `x` with node parameter `τ = g.nodeParam f`. The two branch maps
`x.branchMap f b` (`Gluing/BubbleNeck/Branch/Basic.lean`) read `x.u` near the node on its two
sides, in the coordinates centred at the two flag points and in the extended chart of `M` at the
value `c` of `x.u` at the node. Following Pardon [Pardon2016], §C.6, the map on the neck of the
plumbing `w w' = τ` flattens both: it is the two-sided flattening
`annulusFlatten χ (x.branchMap f b) (x.branchMap f !b) τ ρ`
(`Analysis/Calculus/BumpFunction/Flattening.lean`), with Tau Ceti's cut-off
`χ = linearCutoff (.id ℝ ℝ) 1 1`, that is `t ↦ Real.smoothTransition (t - 1)`, carried back to
`M` by the inverse of the chart, `GluingParam.bubbleNeckMap`. Here `b` is the side whose
coordinate `w` the map is read in, and the other side has the coordinate `τ / w`.

The scale `ρ > 0` is a parameter, so that the assembly of the preglued map may let it depend on
`τ`. The lemmas below read the branch maps on the disc of radius `4 r`, where
`r = x.bubbleNeckRadius f` is a radius fixed by `x` and `f`
(`ThickenedTrajectory.bubbleNeckRadius`):
`4 r` is at most `x.motionRadius`, and on that disc both branch maps are smooth, read `x.u` in the
chart through the domain motion of every small motion
(`exists_pos_branchMap_eq_extChartAt_domainMotion_symm`), and stay so close to `c` that the
flattening stays in the target of the chart. For `ρ ≤ r` the outer ends of the neck meet this
disc.

The coordinate `w` is read as the coordinate centred at the moved flag point of `(f, b)` in
`g.deformDomain`. There the domain motion is a translation (`GluingParam.domainMotion_eq_add`),
so the lemmas below hold for every small motion, not only for `g.y = 0`: the points of attachment
may move while the node stays a node.

## Main definitions

* `SymplecticGeometry.Floer.ThickenedTrajectory.IsBubbleNeckRadius`: the properties of a radius
  at which the bubble node can be flattened, as a structure with one field for each.
* `SymplecticGeometry.Floer.ThickenedTrajectory.bubbleNeckRadius`: the radius below which the
  scale of the flattening is taken.
* `SymplecticGeometry.Floer.ThickenedTrajectory.GluingParam.bubbleNeckMap`: the neck map.

## Main results

* `GluingParam.bubbleNeckMap_eq_of_two_mul_le_norm`: on the outer end `2 ρ ≤ ‖w‖` of the neck,
  with `‖τ‖ ≤ ρ ‖w‖`, the neck map is `x.u (v, (g.domainMotion hy v)⁻¹ w')`, where `w'` is the
  point of the coordinate `w` centred at the moved flag point; so it matches the map off the
  necks.
* `GluingParam.bubbleNeckMap_eq_of_two_mul_le_norm_div`: the same at the other end, read from the
  other side at `τ / w`.
* `GluingParam.bubbleNeckMap_not_div`: for `τ ≠ 0` the value read from the two sides agrees
  under the plumbing `w w' = τ`.
* `GluingParam.bubbleNeckMap_eq_of_norm_le`: in the middle of the neck the neck map is the
  value of `x.u` at the node.
* `GluingParam.contMDiffOn_bubbleNeckMap`: the neck map is smooth on the punctured annulus where
  both `‖w‖` and `‖τ / w‖` are less than four times the radius.
* `GluingParam.bubbleNeckMap_of_nodeParam_eq_zero`: for `τ = 0` the neck map is the one-sided
  flattening of the branch map of the side `b`, which is `x.u` read through the domain motion on
  the outer end.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C, §C.6.
-/

public noncomputable section

open Set Metric Filter Topology TauCeti NodalGluing
open scoped Manifold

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
  (x : ThickenedTrajectory σ p q β h 𝔰 A)
  (f : {f : x.domain.Flag // f ∉ range x.domain.breakNode})

/-- The properties of a radius `r` at which the bubble node `f` can be flattened at every scale
`ρ ≤ r`: `4 r` is at most the motion radius, and on the disc of radius `4 r` the two branch maps
read `x.u` in the chart through the domain motion of every small motion, are smooth, and stay
so close to the centre of the chart that every point `c + s (v₁ - c) + t (v₂ - c)` with
`s, t ∈ [0, 1]` and values `v₁`, `v₂` of the two branch maps there lies in its target. -/
structure IsBubbleNeckRadius (r : ℝ) : Prop where
  /-- Four times the radius is at most the motion radius. -/
  four_mul_le_motionRadius : 4 * r ≤ x.motionRadius
  /-- On the disc of radius `4 r`, each branch map reads `x.u` in the chart through the domain
  motion of every small motion. -/
  branchMap_eq_extChartAt : ∀ (g : x.GluingParam) (hy : g.IsSmallMotion),
    ∀ w ∈ ball (0 : ℂ) (4 * r), ∀ b,
      ∃ h : Quotient.mk (gluedRelSetoid x.domain.data)
          ⟨(flagPoint x.domain.data (f.val, b)).1,
            (g.domainMotion hy (flagPoint x.domain.data (f.val, b)).1).symm
              (g.deformDomain.centeredPoint ((f.val, b) : x.domain.Flag × Bool) w).2⟩ ∈
            x.domain.punctured,
        x.u ⟨_, h⟩ ∈ (extChartAt I (x.u (x.domain.nodePoint f))).source ∧
          x.branchMap f b w = extChartAt I (x.u (x.domain.nodePoint f)) (x.u ⟨_, h⟩)
  /-- Both branch maps are smooth on the disc of radius `4 r`. -/
  contDiffOn_branchMap : ∀ b, ContDiffOn ℝ (⊤ : ℕ∞) (x.branchMap f b) (ball (0 : ℂ) (4 * r))
  /-- Every point `c + s (v₁ - c) + t (v₂ - c)` with `s, t ∈ [0, 1]`, `c` the centre of the chart
  and `v₁`, `v₂` values of the two branch maps on the disc of radius `4 r`, lies in the target
  of the chart. -/
  add_smul_mem_target : ∀ w₁ ∈ ball (0 : ℂ) (4 * r), ∀ w₂ ∈ ball (0 : ℂ) (4 * r), ∀ b,
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      extChartAt I (x.u (x.domain.nodePoint f)) (x.u (x.domain.nodePoint f)) +
          s • (x.branchMap f b w₁ -
            extChartAt I (x.u (x.domain.nodePoint f)) (x.u (x.domain.nodePoint f))) +
          t • (x.branchMap f (!b) w₂ -
            extChartAt I (x.u (x.domain.nodePoint f)) (x.u (x.domain.nodePoint f))) ∈
        (extChartAt I (x.u (x.domain.nodePoint f))).target

/-- Some `r > 0` is a radius at which the bubble node `f` can be flattened. -/
theorem exists_pos_isBubbleNeckRadius : ∃ r > 0, x.IsBubbleNeckRadius f r := by
  set φ := extChartAt I (x.u (x.domain.nodePoint f))
  set c₀ := φ (x.u (x.domain.nodePoint f))
  obtain ⟨r₁, hr₁, hb₁⟩ := x.exists_pos_branchMap_eq_extChartAt_domainMotion_symm f
  obtain ⟨r₂, hr₂, -, hc₂⟩ := x.exists_pos_contDiffOn_branchMap f
  -- A ball about `c₀` of radius `4 ε` lies in the target of the chart.
  obtain ⟨ε₂, hε₂, hball⟩ := Metric.isOpen_iff.1 (isOpen_extChartAt_target (I := I)
    (x.u (x.domain.nodePoint f))) c₀ (mem_extChartAt_target _)
  set ε := ε₂ / 4
  have hε : 0 < ε := by positivity
  -- Near `0`, both branch maps are within `ε` of `c₀`.
  have hnear : ∀ᶠ w in 𝓝 (0 : ℂ), ∀ b, dist (x.branchMap f b w) c₀ < ε := by
    refine eventually_all.2 fun b ↦ ?_
    have hcont : ContinuousAt (x.branchMap f b) 0 :=
      ((hc₂ b).continuousOn.continuousAt (ball_mem_nhds _ hr₂))
    have h0 : x.branchMap f b 0 = c₀ := x.branchMap_zero f b
    exact h0 ▸ hcont.eventually (ball_mem_nhds _ hε)
  obtain ⟨r₃, hr₃, hb₃⟩ := Metric.eventually_nhds_iff_ball.1 hnear
  set r := min (min x.motionRadius r₁) (min r₂ r₃) / 4
  have hr : 0 < r := by
    have := x.motionRadius_pos
    positivity
  have h4r : 4 * r = min (min x.motionRadius r₁) (min r₂ r₃) := by ring
  refine ⟨r, hr, ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [h4r]
    exact (min_le_left _ _).trans (min_le_left _ _)
  · refine fun g hy w hw b ↦ hb₁ g hy w (ball_subset_ball ?_ hw) b
    rw [h4r]
    exact (min_le_left _ _).trans (min_le_right _ _)
  · refine fun b ↦ (hc₂ b).mono (ball_subset_ball ?_)
    rw [h4r]
    exact (min_le_right _ _).trans (min_le_left _ _)
  · intro w₁ hw₁ w₂ hw₂ b s hs t ht
    have hsub : ball (0 : ℂ) (4 * r) ⊆ ball 0 r₃ := ball_subset_ball (by
      rw [h4r]
      exact (min_le_right _ _).trans (min_le_right _ _))
    have h₁ := hb₃ _ (hsub hw₁) b
    have h₂ := hb₃ _ (hsub hw₂) (!b)
    refine hball (mem_ball.2 ?_)
    rw [dist_eq_norm, show ∀ a a' : E, c₀ + a + a' - c₀ = a + a' from fun _ _ ↦ by abel]
    calc ‖s • (x.branchMap f b w₁ - c₀) + t • (x.branchMap f (!b) w₂ - c₀)‖
        ≤ ‖s • (x.branchMap f b w₁ - c₀)‖ + ‖t • (x.branchMap f (!b) w₂ - c₀)‖ :=
          norm_add_le _ _
      _ ≤ 1 * ε + 1 * ε := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hs.1, Real.norm_of_nonneg ht.1,
            ← dist_eq_norm, ← dist_eq_norm]
          exact add_le_add (mul_le_mul hs.2 h₁.le dist_nonneg zero_le_one)
            (mul_le_mul ht.2 h₂.le dist_nonneg zero_le_one)
      _ < ε₂ := by
          simp only [ε]
          linarith

/-- **The radius of the neck of a bubble node**: a radius `r > 0` at which the bubble node `f`
can be flattened (`ThickenedTrajectory.IsBubbleNeckRadius`), fixed by `x` and `f`. The scale of
the flattening is taken in `(0, r]`. -/
def bubbleNeckRadius : ℝ :=
  (x.exists_pos_isBubbleNeckRadius f).choose

theorem bubbleNeckRadius_pos : 0 < x.bubbleNeckRadius f :=
  (x.exists_pos_isBubbleNeckRadius f).choose_spec.1

theorem isBubbleNeckRadius_bubbleNeckRadius : x.IsBubbleNeckRadius f (x.bubbleNeckRadius f) :=
  (x.exists_pos_isBubbleNeckRadius f).choose_spec.2

/-- Four times the radius of the neck of a bubble node is at most the motion radius. -/
theorem four_mul_bubbleNeckRadius_le : 4 * x.bubbleNeckRadius f ≤ x.motionRadius :=
  (x.isBubbleNeckRadius_bubbleNeckRadius f).four_mul_le_motionRadius

/-- On the disc of four times the radius of the neck, each branch map reads `x.u` in the chart
through the domain motion of every small motion. -/
theorem branchMap_eq_extChartAt_of_norm_lt_four_mul_bubbleNeckRadius (g : x.GluingParam)
    (hy : g.IsSmallMotion) {w : ℂ} (hw : ‖w‖ < 4 * x.bubbleNeckRadius f) (b : Bool) :
    ∃ h : Quotient.mk (gluedRelSetoid x.domain.data)
        ⟨(flagPoint x.domain.data (f.val, b)).1,
          (g.domainMotion hy (flagPoint x.domain.data (f.val, b)).1).symm
            (g.deformDomain.centeredPoint ((f.val, b) : x.domain.Flag × Bool) w).2⟩ ∈
          x.domain.punctured,
      x.u ⟨_, h⟩ ∈ (extChartAt I (x.u (x.domain.nodePoint f))).source ∧
        x.branchMap f b w = extChartAt I (x.u (x.domain.nodePoint f)) (x.u ⟨_, h⟩) :=
  (x.isBubbleNeckRadius_bubbleNeckRadius f).branchMap_eq_extChartAt g hy w
    (mem_ball_zero_iff.2 hw) b

/-- Both branch maps are smooth on the disc of four times the radius of the neck. -/
theorem contDiffOn_branchMap_ball_four_mul_bubbleNeckRadius (b : Bool) :
    ContDiffOn ℝ (⊤ : ℕ∞) (x.branchMap f b) (ball (0 : ℂ) (4 * x.bubbleNeckRadius f)) :=
  (x.isBubbleNeckRadius_bubbleNeckRadius f).contDiffOn_branchMap b

/-- On the disc of four times the radius of the neck, every point `c + s (v₁ - c) + t (v₂ - c)`
with `s, t ∈ [0, 1]`, `c` the centre of the chart and `v₁`, `v₂` values of the two branch
maps, lies in the target of the chart. -/
theorem add_smul_branchMap_mem_target {w₁ w₂ : ℂ} (hw₁ : ‖w₁‖ < 4 * x.bubbleNeckRadius f)
    (hw₂ : ‖w₂‖ < 4 * x.bubbleNeckRadius f) (b : Bool) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    extChartAt I (x.u (x.domain.nodePoint f)) (x.u (x.domain.nodePoint f)) +
        s • (x.branchMap f b w₁ -
          extChartAt I (x.u (x.domain.nodePoint f)) (x.u (x.domain.nodePoint f))) +
        t • (x.branchMap f (!b) w₂ -
          extChartAt I (x.u (x.domain.nodePoint f)) (x.u (x.domain.nodePoint f))) ∈
      (extChartAt I (x.u (x.domain.nodePoint f))).target :=
  (x.isBubbleNeckRadius_bubbleNeckRadius f).add_smul_mem_target w₁ (mem_ball_zero_iff.2 hw₁) w₂
    (mem_ball_zero_iff.2 hw₂) b s hs t ht

namespace GluingParam

variable {x} (g : x.GluingParam)

/-- **The neck map of a bubble node.** For the bubble node `f`, a side `b` and a scale `ρ`, the
two-sided flattening at the node parameter `τ = g.nodeParam f` of the branch map of the side `b`,
in the coordinate `w`, and of that of the other side, in the coordinate `τ / w`, carried back to
`M` by the inverse of the extended chart at the value of `x.u` at the node. The scale is meant to
lie in `(0, x.bubbleNeckRadius f]`. -/
def bubbleNeckMap (b : Bool) (ρ : ℝ) (w : ℂ) : M :=
  (extChartAt I (x.u (x.domain.nodePoint f))).symm
    (annulusFlatten (linearCutoff (.id ℝ ℝ) 1 1) (x.branchMap f b) (x.branchMap f !b)
      (g.nodeParam f.val) ρ w)

theorem bubbleNeckMap_def (b : Bool) (ρ : ℝ) (w : ℂ) :
    g.bubbleNeckMap f b ρ w = (extChartAt I (x.u (x.domain.nodePoint f))).symm
      (annulusFlatten (linearCutoff (.id ℝ ℝ) 1 1) (x.branchMap f b) (x.branchMap f !b)
        (g.nodeParam f.val) ρ w) :=
  (rfl)

variable {f} {ρ : ℝ}

/-- **The neck map is `x.u` on the outer end of the neck.** Let `hy` be a small motion and
`0 < ρ`. For `w` with `2 ρ ≤ ‖w‖ < 4 x.bubbleNeckRadius f` and
`‖τ‖ ≤ ρ ‖w‖`, `τ = g.nodeParam f`: with `v` the component of the flag point of `(f, b)` and
`w'` the point of the coordinate `w` centred at the moved flag point in `g.deformDomain`, the
point `(v, (g.domainMotion hy v)⁻¹ w')` lies in the punctured domain, and the neck map at `w` is
the value of `x.u` there. So on this end the neck map agrees with `x.u` read through the domain
motion, as off the necks. Since the coordinate is centred at the moved flag point, this holds for
every small motion, not only for `g.y = 0`. -/
theorem bubbleNeckMap_eq_of_two_mul_le_norm (hy : g.IsSmallMotion) (b : Bool) (hρ : 0 < ρ)
    {w : ℂ} (hw : 2 * ρ ≤ ‖w‖) (hw' : ‖w‖ < 4 * x.bubbleNeckRadius f)
    (hτ : ‖g.nodeParam f.val‖ ≤ ρ * ‖w‖) :
    ∃ h : Quotient.mk (gluedRelSetoid x.domain.data)
        ⟨(flagPoint x.domain.data (f.val, b)).1,
          (g.domainMotion hy (flagPoint x.domain.data (f.val, b)).1).symm
            (g.deformDomain.centeredPoint ((f.val, b) : x.domain.Flag × Bool) w).2⟩ ∈
          x.domain.punctured,
      g.bubbleNeckMap f b ρ w = x.u ⟨_, h⟩ := by
  obtain ⟨h, hs, heq⟩ :=
    x.branchMap_eq_extChartAt_of_norm_lt_four_mul_bubbleNeckRadius f g hy hw' b
  refine ⟨h, ?_⟩
  rw [bubbleNeckMap_def, annulusFlatten_eq_left hρ
    (fun _ ht ↦ linearCutoff_eq_zero_of_le zero_le_one (by simpa using ht))
    (fun _ ht ↦ linearCutoff_eq_one (by simp; linarith)) hw hτ, heq,
    PartialEquiv.left_inv _ hs]

/-- **The neck map is `x.u` on the other end of the neck**, read from the other side: for
`0 < ρ`, `‖w‖ ≤ ρ` and `2 ρ ≤ ‖τ / w‖ < 4 x.bubbleNeckRadius f`, `τ = g.nodeParam f`, the neck
map of the side `b` at `w` is the value of `x.u` at `(v, (g.domainMotion hy v)⁻¹ w')`, where `v`
is the component of the flag point of `(f, !b)` and `w'` the point of the coordinate `τ / w`
centred at its moved flag point. This holds for every small motion. -/
theorem bubbleNeckMap_eq_of_two_mul_le_norm_div (hy : g.IsSmallMotion) (b : Bool) (hρ : 0 < ρ)
    {w : ℂ} (hw : ‖w‖ ≤ ρ) (hτw : 2 * ρ ≤ ‖g.nodeParam f.val / w‖)
    (hτw' : ‖g.nodeParam f.val / w‖ < 4 * x.bubbleNeckRadius f) :
    ∃ h : Quotient.mk (gluedRelSetoid x.domain.data)
        ⟨(flagPoint x.domain.data (f.val, !b)).1,
          (g.domainMotion hy (flagPoint x.domain.data (f.val, !b)).1).symm
            (g.deformDomain.centeredPoint ((f.val, !b) : x.domain.Flag × Bool)
              (g.nodeParam f.val / w)).2⟩ ∈
          x.domain.punctured,
      g.bubbleNeckMap f b ρ w = x.u ⟨_, h⟩ := by
  obtain ⟨h, hs, heq⟩ :=
    x.branchMap_eq_extChartAt_of_norm_lt_four_mul_bubbleNeckRadius f g hy hτw' (!b)
  refine ⟨h, ?_⟩
  rw [bubbleNeckMap_def, annulusFlatten_eq_right (x.branchMap_zero_eq f b (!b)) hρ
    (fun _ ht ↦ linearCutoff_eq_zero_of_le zero_le_one (by simpa using ht))
    (fun _ ht ↦ linearCutoff_eq_one (by simp; linarith)) hw hτw, heq,
    PartialEquiv.left_inv _ hs]

/-- **The two sides of the neck agree under the plumbing.** For `τ = g.nodeParam f ≠ 0`, the
neck map of the other side `!b` at `τ / w` is the neck map of the side `b` at `w`: the points
`w` and `w' = τ / w` of the two branches, with `w w' = τ`, have the same value. -/
theorem bubbleNeckMap_not_div (hτ : g.nodeParam f.val ≠ 0) (b : Bool) (w : ℂ) :
    g.bubbleNeckMap f (!b) ρ (g.nodeParam f.val / w) = g.bubbleNeckMap f b ρ w := by
  rw [bubbleNeckMap_def, bubbleNeckMap_def, Bool.not_not,
    annulusFlatten_div_swap hτ (x.branchMap_zero_eq f b (!b))]

/-- **The neck map is constant in the middle of the neck**: for `0 < ρ`, `‖w‖ ≤ ρ` and
`‖τ‖ ≤ ρ ‖w‖`, `τ = g.nodeParam f`, it is the value of `x.u` at the node. -/
theorem bubbleNeckMap_eq_of_norm_le (b : Bool) (hρ : 0 < ρ) {w : ℂ} (hw : ‖w‖ ≤ ρ)
    (hτ : ‖g.nodeParam f.val‖ ≤ ρ * ‖w‖) :
    g.bubbleNeckMap f b ρ w = x.u (x.domain.nodePoint f) := by
  rw [bubbleNeckMap_def, annulusFlatten_eq_of_norm_le hρ
    (fun _ ht ↦ linearCutoff_eq_zero_of_le zero_le_one (by simpa using ht)) hw hτ,
    x.branchMap_zero, extChartAt_to_inv]

/-- The neck map at a node with `τ = g.nodeParam f = 0` is the one-sided flattening of the branch
map of the side `b`, carried back to `M`: at that node the other side adds nothing. -/
theorem bubbleNeckMap_of_nodeParam_eq_zero (hτ : g.nodeParam f.val = 0) (b : Bool) (ρ : ℝ)
    (w : ℂ) :
    g.bubbleNeckMap f b ρ w = (extChartAt I (x.u (x.domain.nodePoint f))).symm
      (cutoffFlatten (linearCutoff (.id ℝ ℝ) 1 1) (x.branchMap f b) ρ w) := by
  rw [bubbleNeckMap_def, annulusFlatten_def, hτ]
  simp only [zero_div]
  rw [cutoffFlatten_apply _ _ _ 0,
    norm_zero, zero_div, linearCutoff_eq_zero_of_le zero_le_one (by simp), zero_smul, add_zero,
    sub_self, add_zero]

/-- **The neck map is smooth on the punctured annulus.** For every scale `ρ`, the
neck map is smooth on the set of nonzero `w` with `‖w‖ < 4 x.bubbleNeckRadius f` and
`‖τ / w‖ < 4 x.bubbleNeckRadius f`, `τ = g.nodeParam f`: both branch maps are smooth where they
are read, and the flattening stays in the target of the chart. -/
theorem contMDiffOn_bubbleNeckMap (b : Bool) :
    ContMDiffOn 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) (g.bubbleNeckMap f b ρ)
      {w | w ≠ 0 ∧ ‖w‖ < 4 * x.bubbleNeckRadius f ∧
        ‖g.nodeParam f.val / w‖ < 4 * x.bubbleNeckRadius f} := by
  have hsmooth := x.contDiffOn_branchMap_ball_four_mul_bubbleNeckRadius f
  set U := {w : ℂ | w ≠ 0 ∧ ‖w‖ < 4 * x.bubbleNeckRadius f ∧
    ‖g.nodeParam f.val / w‖ < 4 * x.bubbleNeckRadius f}
  have hF : ContDiffOn ℝ (⊤ : ℕ∞) (annulusFlatten (linearCutoff (.id ℝ ℝ) 1 1)
      (x.branchMap f b) (x.branchMap f !b) (g.nodeParam f.val) ρ) U := by
    refine contDiffOn_annulusFlatten
      (fun _ ht ↦ linearCutoff_eq_zero_of_le zero_le_one (by simpa using ht))
      (contDiff_linearCutoff _ _ _) (fun w hw ↦ hw.1)
      ((hsmooth b).mono fun w hw ↦ ?_)
      ((hsmooth (!b)).mono ?_)
    · exact mem_ball_zero_iff.2 hw.2.1
    · rintro _ ⟨w, hw, rfl⟩
      exact mem_ball_zero_iff.2 hw.2.2
  have hmaps : MapsTo (annulusFlatten (linearCutoff (.id ℝ ℝ) 1 1) (x.branchMap f b)
      (x.branchMap f !b) (g.nodeParam f.val) ρ) U
      (extChartAt I (x.u (x.domain.nodePoint f))).target := by
    intro w hw
    rw [annulusFlatten_apply, x.branchMap_zero, x.branchMap_zero]
    exact x.add_smul_branchMap_mem_target f hw.2.1 hw.2.2 b
      ⟨linearCutoff_nonneg _ _ _ _, linearCutoff_le_one _ _ _ _⟩
      ⟨linearCutoff_nonneg _ _ _ _, linearCutoff_le_one _ _ _ _⟩
  rw [show g.bubbleNeckMap f b ρ = _ from funext (g.bubbleNeckMap_def f b ρ)]
  exact (contMDiffOn_extChartAt_symm _).comp hF.contMDiffOn hmaps

end GluingParam

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
