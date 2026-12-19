/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.SublevelBoundary.TrajectoryPoints
public import TauCeti.Geometry.Manifold.TangentCone.Basic
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import SymplecticGeometry.Geometry.Manifold.Morse.Stable.LevelSlice
import TauCeti.Geometry.Manifold.Morse.Bott.LevelCrossing
import TauCeti.Geometry.Manifold.Morse.Stable.Transversality
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.LinearAlgebra.Dimension.RankNullity

/-!
# The tangent spaces of the pushed-down attaching sphere

Let `X` be a pseudo-gradient adapted to `f` on a compact boundaryless manifold `M`, `φ` a Morse
chart of `f` at a critical point `p` of index `k` in which `X` is linear, `ψ` its normalized chart
and `ε > 0` such that the closed disc of radius `√ε` in the first `k` coordinates lies in the
target of `ψ`, as in `SymplecticGeometry.Geometry.Manifold.Morse.SublevelBoundary.TrajectoryPoints`.
For a level `d ≤ f p - ε` with no critical value of `f` in `[d, f p - ε]`, pushing the attaching
sphere down to the level `d` is the map

`F w = hX.levelPoint d (ψ⁻¹(√ε • (w, 0)))`

on the unit sphere of `ℝᵏ`. We show that it is an immersion of the sphere whose differential at
each point `w` maps the tangent space `(ℝ ∙ w)ᗮ` of the sphere onto the tangent space of the slice
`W^u(p) ∩ {f = d}` at `F w`, that is onto the intersection of the span of the tangent cone of
`W^u(p)` with the kernel of `df`, a space of dimension `k - 1` when `f` is Morse.

The cell `w ↦ ψ⁻¹(√ε • (w, 0))` is the inverse of the partial diffeomorphism `ψ` after an injective
linear map, so it is smooth with injective differential near the closed disc. On the closed disc
`f` takes the value `f p - ε ‖w‖²` along the cell, and since the closed disc is convex with nonempty
interior, the differential of `f` along the cell is that of `f p - ε ‖w‖²`, which vanishes on
`(ℝ ∙ w)ᗮ` when `‖w‖ = 1`. The level point is smooth at the cell point, with kernel the line of `X`
(`TauCeti.IsAdaptedPseudoGradient.ker_mfderiv_levelPoint`), which meets the kernel of `df` only in
`0` since `df (X) < 0` off the critical points; so the composite is injective on `(ℝ ∙ w)ᗮ`. It
maps the closed disc into `W^u(p)`, so its differential maps into the span of the tangent cone of
`W^u(p)` (`TauCeti.HasMFDerivWithinAt.map_span_mtangentConeAt_le`), and it takes values in the
level `d`. The span of the tangent cone has dimension `k`
(`TauCeti.IsAdaptedPseudoGradient.finrank_span_mtangentConeAt_unstableSet`) and contains `X`, which
is not in the kernel of `df`, so its intersection with that kernel has dimension `k - 1`
(`TauCeti.IsBottAdaptedPseudoGradient.finrank_span_mtangentConeAt_inf_ker_add_one_of_isInvariant`),
the dimension of the image of `(ℝ ∙ w)ᗮ`.

## Main results

* `PartialDiffeomorph.morseCellMap_eq_symm_comp`, `PartialDiffeomorph.hasMFDerivAt_morseCellMap`,
  `PartialDiffeomorph.contMDiffAt_morseCellMap` and
  `PartialDiffeomorph.injective_mfderiv_morseCellMap`: the cell of a partial diffeomorphism
  onto an open subset of `ℝⁿ` is smooth with injective differential where it is defined.
* `OpenPartialHomeomorph.smul_piLpExtendByZero_mem_target_of_norm_le`: the points `√ε • (w, 0)`
  with `‖w‖ ≤ 1` lie in the target of a chart containing the negative-coordinate disc.
* `TauCeti.IsAdaptedPseudoGradient.exists_morseCellMap_mem_unstableSet_inter_stableSet`: each point
  of the attaching sphere lies on a trajectory from `p` to a point below the level `d`.
* `TauCeti.IsAdaptedPseudoGradient.contMDiffAt_levelPoint_morseCellMap`: the pushed-down
  attaching sphere is smooth near each point of the unit sphere.
* `TauCeti.IsAdaptedPseudoGradient.mfderiv_levelPoint_morseCellMap`: its differential is that of
  the level point after that of the cell.
* `TauCeti.IsAdaptedPseudoGradient.injOn_mfderiv_levelPoint_morseCellMap`: its differential is
  injective on the tangent space `(ℝ ∙ w)ᗮ` of the sphere.
* `TauCeti.IsAdaptedPseudoGradient.map_mfderiv_levelPoint_morseCellMap_orthogonal` and
  `TauCeti.IsAdaptedPseudoGradient.finrank_map_mfderiv_levelPoint_morseCellMap_orthogonal`: it maps
  that tangent space onto the tangent space of the slice `W^u(p) ∩ {f = d}`, of dimension `k - 1`.

## References

* J. Milnor, *Lectures on the h-cobordism theorem*, Princeton University Press, 1965, §§5 and 7.
-/

public section

open Function Metric Set Filter Topology
open LinearIsometry (piLpExtendByZero)
open scoped ContDiff Manifold RealInnerProductSpace

namespace OpenPartialHomeomorph

/-- A point `√ε • (w, 0)` with `w` in the closed unit disc lies in the target of a chart `ψ` whose
target contains the closed negative-coordinate disc of radius `√ε`. -/
theorem smul_piLpExtendByZero_mem_target_of_norm_le {M : Type*} [TopologicalSpace M] {n k : ℕ}
    {ψ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))} {ε : ℝ}
    (hdisc : closedBall 0 √ε ∩ {y | ∀ j : Fin n, k ≤ j.val → y j = 0} ⊆ ψ.target) (hk : k ≤ n)
    {w : EuclideanSpace ℝ (Fin k)} (hw : ‖w‖ ≤ 1) :
    √ε • piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb hk) w ∈ ψ.target := by
  have h := ψ.map_source (morseCellMap_mem_source hdisc hk hw)
  rwa [apply_morseCellMap hdisc hk hw] at h

end OpenPartialHomeomorph

namespace PartialDiffeomorph

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {n k : ℕ} {r : WithTop ℕ∞}
  (Ψ : PartialDiffeomorph I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M (EuclideanSpace ℝ (Fin n)) r)
  (hk : k ≤ n) {ε : ℝ} {w : EuclideanSpace ℝ (Fin k)}

/-- The cell of a partial diffeomorphism `Ψ` onto an open subset of `ℝⁿ` is `Ψ⁻¹` after the linear
map `w ↦ √ε • (w, 0)`. -/
theorem morseCellMap_eq_symm_comp :
    Ψ.toOpenPartialHomeomorph.morseCellMap hk ε =
      Ψ.symm ∘ (√ε • (piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb hk)).toContinuousLinearMap) :=
  funext fun w ↦ by simp [OpenPartialHomeomorph.morseCellMap_def]

/-- **The differential of a Morse cell.** If `Ψ` is a partial diffeomorphism onto an open subset
of `ℝⁿ` and `√ε • (w, 0)` lies in its target, then the differential at `w` of the cell
`w ↦ Ψ⁻¹(√ε • (w, 0))` sends `u` to the differential of `Ψ⁻¹` at `√ε • (w, 0)` applied to
`√ε • (u, 0)`. -/
theorem hasMFDerivAt_morseCellMap (hr : r ≠ 0)
    (hw : √ε • piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb hk) w ∈ Ψ.target) :
    HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) I (Ψ.toOpenPartialHomeomorph.morseCellMap hk ε) w
      ((mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I Ψ.symm
        (√ε • piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb hk) w)).comp
          (√ε • (piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb hk)).toContinuousLinearMap)) := by
  rw [morseCellMap_eq_symm_comp]
  exact (Ψ.symm.mdifferentiableAt hr hw).hasMFDerivAt.comp w
    (ContinuousLinearMap.hasMFDerivAt _)

/-- **A Morse cell is smooth.** If `Ψ` is a `C^r` partial diffeomorphism onto an open subset of
`ℝⁿ` and `√ε • (w, 0)` lies in its target, then the cell `w ↦ Ψ⁻¹(√ε • (w, 0))` is `C^r` at
`w`. -/
theorem contMDiffAt_morseCellMap
    (hw : √ε • piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb hk) w ∈ Ψ.target) :
    ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) I r
      (Ψ.toOpenPartialHomeomorph.morseCellMap hk ε) w := by
  rw [morseCellMap_eq_symm_comp]
  exact ((Ψ.symm.contMDiffOn _ hw).contMDiffAt (Ψ.open_target.mem_nhds hw)).comp w
    (ContinuousLinearMap.contMDiff _).contMDiffAt

/-- **A Morse cell is an immersion.** If `Ψ` is a partial diffeomorphism onto an open subset of
`ℝⁿ`, `0 < ε` and `√ε • (w, 0)` lies in its target, then the differential at `w` of the cell
`w ↦ Ψ⁻¹(√ε • (w, 0))` is injective. -/
theorem injective_mfderiv_morseCellMap (hr : r ≠ 0) (hε : 0 < ε)
    (hw : √ε • piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb hk) w ∈ Ψ.target) :
    Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) I
      (Ψ.toOpenPartialHomeomorph.morseCellMap hk ε) w) := by
  rw [(Ψ.hasMFDerivAt_morseCellMap hk hr hw).mfderiv]
  intro u v huv
  have h : √ε • piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb hk) u =
      √ε • piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb hk) v :=
    ((PartialDiffeomorph.isLocalDiffeomorphAt _ _ _ Ψ.symm hw).isInvertible_mfderiv hr).injective
      huv
  -- `u` and `v` are tangent vectors at `w`, that is vectors of `ℝᵏ`.
  have huv : (u : EuclideanSpace ℝ (Fin k)) = v :=
    (piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb hk)).injective
      (smul_right_injective (EuclideanSpace ℝ (Fin n)) (Real.sqrt_pos.2 hε).ne' h)
  exact huv

end PartialDiffeomorph

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

variable [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace IsAdaptedPseudoGradient

variable (hX : IsAdaptedPseudoGradient f X)

variable {p : M} (φ : MorseChart E f p)
  (hφ : ∀ y ∈ φ.toChart.source, φ.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart y (X y)) =
    fun i ↦ -(φ.weight i * φ.coord (φ.toChart y) i))
  {k : ℕ} (hk : k ≤ Module.finrank ℝ E) (hkp : manifoldMorseIndex 𝓘(ℝ, E) f p = k) {ε : ℝ}
  (hε : 0 < ε)
  (hdisc : closedBall 0 √ε ∩ {y | ∀ j : Fin (Module.finrank ℝ E), k ≤ j.val → y j = 0} ⊆
    φ.normalizedChart.toOpenPartialHomeomorph.target)
  {d : ℝ} (hd : d ≤ f p - ε)
  (hgap : ∀ q ∈ criticalPoints 𝓘(ℝ, E) f, f q ∉ Icc d (f p - ε))
  {w : EuclideanSpace ℝ (Fin k)}

include hφ hkp hε hdisc hgap in
/-- **The attaching sphere lies on connecting trajectories.** Under the hypotheses of
`TauCeti.IsAdaptedPseudoGradient.bijOn_morseCellMap_sphere_unstableSet_inter_level`, if no critical
value of `f` lies in `[d, f p - ε]`, then for `w` on the unit sphere the point `ψ⁻¹(√ε • (w, 0))`,
where `ψ` is the normalized chart of `φ`, lies on a trajectory from `p` to a point `b ≠ p` with
`f b < d`. -/
theorem exists_morseCellMap_mem_unstableSet_inter_stableSet (hw : ‖w‖ = 1) :
    ∃ b, p ≠ b ∧ φ.normalizedChart.toOpenPartialHomeomorph.morseCellMap hk ε w ∈
      hX.flow.unstableSet p ∩ hX.flow.stableSet b ∧ f b < d := by
  obtain ⟨hx, hxc⟩ := hX.bijOn_morseCellMap_sphere_unstableSet_inter_level φ hφ hk hkp hε hdisc
    |>.mapsTo (mem_sphere_zero_iff_norm.2 hw)
  obtain ⟨b, hpb, hxb, hbd⟩ :=
    hX.exists_mem_unstableSet_inter_stableSet_lt_of_forall_notMem_Icc (by linarith) hgap hx hxc
  exact ⟨b, hpb, hxb, hbd⟩

include hφ hkp hε hdisc hd hgap in
/-- **The pushed-down attaching sphere is smooth.** Under the hypotheses of
`TauCeti.IsAdaptedPseudoGradient.bijOn_morseCellMap_sphere_unstableSet_inter_level`, let `f` be
Morse and `d ≤ f p - ε` a level such that no critical value of `f` lies in `[d, f p - ε]`. Then
the map sending `w` to the point on the level `d` of the orbit of `ψ⁻¹(√ε • (w, 0))`, where `ψ` is
the normalized chart of `φ`, is smooth at each point of the unit sphere of `ℝᵏ`. -/
theorem contMDiffAt_levelPoint_morseCellMap (hf : IsMorse 𝓘(ℝ, E) f) (hw : ‖w‖ = 1) :
    ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, E) ∞
      (fun w ↦ hX.levelPoint d (φ.normalizedChart.toOpenPartialHomeomorph.morseCellMap hk ε w))
      w := by
  obtain ⟨b, -, hxb, hbd⟩ :=
    hX.exists_morseCellMap_mem_unstableSet_inter_stableSet φ hφ hk hkp hε hdisc hgap hw
  exact (hX.contMDiffAt_levelPoint hxb hbd (by linarith) (n := ⊤) le_top
    hf.contMDiff.contMDiffAt).comp w
    (φ.normalizedChart.contMDiffAt_morseCellMap hk
      (OpenPartialHomeomorph.smul_piLpExtendByZero_mem_target_of_norm_le hdisc hk hw.le))

omit [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] in
include hkp hε hdisc in
/-- Along the cell, the derivative of `f` vanishes on the tangent space `(ℝ ∙ w)ᗮ` of the unit
sphere: on the closed disc `f` is `f p - ε ‖w‖²`, and the closed disc is a set of unique
differentiability. -/
private theorem mvfderiv_mfderiv_morseCellMap_eq_zero (hf : IsMorse 𝓘(ℝ, E) f) (hw : ‖w‖ = 1)
    {u : EuclideanSpace ℝ (Fin k)}
    (hu : u ∈ (ℝ ∙ w)ᗮ) :
    mvfderiv 𝓘(ℝ, E) f (φ.normalizedChart.toOpenPartialHomeomorph.morseCellMap hk ε w)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, E)
        (φ.normalizedChart.toOpenPartialHomeomorph.morseCellMap hk ε) w u) = 0 := by
  set ψ := φ.normalizedChart.toOpenPartialHomeomorph
  have hquad : ∀ y ∈ ψ.source, f y = f p + ∑ j, (if j.val < k then -1 else 1) * ψ y j ^ 2 :=
    fun y hy ↦ by
      rw [← hkp]
      exact φ.eq_quadratic_normalizedChart (φ.normalizedChart_source ▸ hy)
  have hc : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, E) (ψ.morseCellMap hk ε) w :=
    (φ.normalizedChart.contMDiffAt_morseCellMap hk
      (OpenPartialHomeomorph.smul_piLpExtendByZero_mem_target_of_norm_le hdisc hk
        hw.le)).mdifferentiableAt (by simp)
  have hfx := hf.contMDiff.mdifferentiable (by simp) (ψ.morseCellMap hk ε w)
  have hD := (mdifferentiableAt_iff_differentiableAt.1 (hfx.comp w hc)).hasFDerivAt
  have hg := (((hasFDerivAt_id w).norm_sq).const_mul ε).const_sub (f p)
  have hD' : HasFDerivWithinAt (f ∘ ψ.morseCellMap hk ε) _ (closedBall 0 1) w :=
    hg.hasFDerivWithinAt.congr
      (fun v hv ↦ OpenPartialHomeomorph.apply_morseCellMap_eq_sub_mul_norm_sq hdisc hquad hk
        hε.le (mem_closedBall_zero_iff.1 hv))
      (OpenPartialHomeomorph.apply_morseCellMap_eq_sub_mul_norm_sq hdisc hquad hk hε.le hw.le)
  have hint : (interior (closedBall (0 : EuclideanSpace ℝ (Fin k)) 1)).Nonempty :=
    ⟨0, by rw [interior_closedBall _ one_ne_zero]; simp⟩
  have heq := (uniqueDiffWithinAt_convex (convex_closedBall 0 1) hint
    (subset_closure (mem_closedBall_zero_iff.2 hw.le))).eq hD.hasFDerivWithinAt hD'
  have h1 : mvfderiv 𝓘(ℝ, E) f (ψ.morseCellMap hk ε w)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, E) (ψ.morseCellMap hk ε) w u) =
        fderiv ℝ (f ∘ ψ.morseCellMap hk ε) w u :=
    (mvfderiv_comp_apply w hfx hc u).symm.trans (mvfderiv_eq_fderiv_apply _ w u)
  rw [h1, heq]
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hu
  simp [hu]

include hφ hkp hε hdisc hd hgap in
/-- **The differential of the pushed-down attaching sphere.** Under the hypotheses of
`TauCeti.IsAdaptedPseudoGradient.contMDiffAt_levelPoint_morseCellMap`, the differential at a point
`w` of the unit sphere of the map sending `w` to the point on the level `d` of the orbit of
`ψ⁻¹(√ε • (w, 0))` is the differential of the level point after that of the cell. -/
theorem mfderiv_levelPoint_morseCellMap (hf : IsMorse 𝓘(ℝ, E) f) (hw : ‖w‖ = 1) :
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, E)
        (fun w ↦ hX.levelPoint d (φ.normalizedChart.toOpenPartialHomeomorph.morseCellMap hk ε w))
        w =
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (hX.levelPoint d)
        (φ.normalizedChart.toOpenPartialHomeomorph.morseCellMap hk ε w)).comp
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, E)
        (φ.normalizedChart.toOpenPartialHomeomorph.morseCellMap hk ε) w) := by
  obtain ⟨b, -, hxb, hbd⟩ :=
    hX.exists_morseCellMap_mem_unstableSet_inter_stableSet φ hφ hk hkp hε hdisc hgap hw
  exact mfderiv_comp w ((hX.contMDiffAt_levelPoint hxb hbd (by linarith) (n := 1) le_rfl
      (hf.contMDiff.contMDiffAt.of_le (by simp))).mdifferentiableAt one_ne_zero)
    ((φ.normalizedChart.contMDiffAt_morseCellMap hk
      (OpenPartialHomeomorph.smul_piLpExtendByZero_mem_target_of_norm_le hdisc hk
        hw.le)).mdifferentiableAt (by simp))

include hφ hkp hε hdisc hd hgap in
/-- **The kernel of the differential of the pushed-down attaching sphere.** Under the hypotheses
of `TauCeti.IsAdaptedPseudoGradient.contMDiffAt_levelPoint_morseCellMap`, the differential at a
point `w` of the unit sphere of the map sending `w` to the point on the level `d` of the orbit of
`ψ⁻¹(√ε • (w, 0))` vanishes on no nonzero vector of `(ℝ ∙ w)ᗮ`. -/
theorem eq_zero_of_mfderiv_levelPoint_morseCellMap_eq_zero (hf : IsMorse 𝓘(ℝ, E) f)
    (hw : ‖w‖ = 1) {u : EuclideanSpace ℝ (Fin k)} (hu : u ∈ (ℝ ∙ w)ᗮ)
    (h0 : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, E)
      (fun w ↦ hX.levelPoint d (φ.normalizedChart.toOpenPartialHomeomorph.morseCellMap hk ε w))
      w u = 0) : u = 0 := by
  set ψ := φ.normalizedChart.toOpenPartialHomeomorph
  obtain ⟨b, hpb, hxb, hbd⟩ :=
    hX.exists_morseCellMap_mem_unstableSet_inter_stableSet φ hφ hk hkp hε hdisc hgap hw
  rw [hX.mfderiv_levelPoint_morseCellMap φ hφ hk hkp hε hdisc hd hgap hf hw] at h0
  -- The image of `u` under the differential of the cell is a multiple of `X`, and is tangent to
  -- the level of `f`, which `X` is not.
  have hker : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, E) (ψ.morseCellMap hk ε) w u ∈
      ℝ ∙ X (ψ.morseCellMap hk ε w) := by
    rw [← hX.ker_mfderiv_levelPoint hxb hbd (by linarith)
      (hf.contMDiff.contMDiffAt.of_le (by simp))]
    exact h0
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 hker
  have hlevel := mvfderiv_mfderiv_morseCellMap_eq_zero φ hk hkp hε hdisc hf hw hu
  rw [← ht, map_smul, smul_eq_zero] at hlevel
  have hX0 := (hX.mvfderiv_apply_lt_zero _
    (hX.mfderiv_ne_zero_of_mem_unstableSet_inter_stableSet hpb hxb)).ne
  have hDu : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, E) (ψ.morseCellMap hk ε) w u = 0 := by
    rw [← ht, hlevel.resolve_right hX0, zero_smul]
  exact (map_eq_zero_iff _ (φ.normalizedChart.injective_mfderiv_morseCellMap hk (by simp) hε
    (OpenPartialHomeomorph.smul_piLpExtendByZero_mem_target_of_norm_le hdisc hk hw.le))).1 hDu

include hφ hkp hε hdisc hd hgap in
/-- **The pushed-down attaching sphere is immersed.** Under the hypotheses of
`TauCeti.IsAdaptedPseudoGradient.contMDiffAt_levelPoint_morseCellMap`, the differential at a point
`w` of the unit sphere of the map sending `w` to the point on the level `d` of the orbit of
`ψ⁻¹(√ε • (w, 0))` is injective on the tangent space `(ℝ ∙ w)ᗮ` of the sphere. -/
theorem injOn_mfderiv_levelPoint_morseCellMap (hf : IsMorse 𝓘(ℝ, E) f) (hw : ‖w‖ = 1) :
    InjOn (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, E)
      (fun w ↦ hX.levelPoint d (φ.normalizedChart.toOpenPartialHomeomorph.morseCellMap hk ε w))
      w) (((ℝ ∙ w)ᗮ : Submodule ℝ (EuclideanSpace ℝ (Fin k))) :
        Set (EuclideanSpace ℝ (Fin k))) := by
  intro u hu v hv huv
  exact sub_eq_zero.1 (hX.eq_zero_of_mfderiv_levelPoint_morseCellMap_eq_zero φ hφ hk hkp hε hdisc
    hd hgap hf hw (sub_mem hu hv) ((map_sub _ u v).trans (by rw [huv, sub_self])))

include hφ hkp hε hdisc hd hgap in
/-- **The image of the tangent space of the sphere has dimension `k - 1`.** Under the hypotheses of
`TauCeti.IsAdaptedPseudoGradient.contMDiffAt_levelPoint_morseCellMap`, the differential at a point
`w` of the unit sphere of the map sending `w` to the point on the level `d` of the orbit of
`ψ⁻¹(√ε • (w, 0))` maps the tangent space `(ℝ ∙ w)ᗮ` of the sphere onto a space of dimension
`k - 1`. -/
theorem finrank_map_mfderiv_levelPoint_morseCellMap_orthogonal (hf : IsMorse 𝓘(ℝ, E) f)
    (hw : ‖w‖ = 1) :
    Module.finrank ℝ ((ℝ ∙ w)ᗮ.map ((mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, E)
      (fun w ↦ hX.levelPoint d (φ.normalizedChart.toOpenPartialHomeomorph.morseCellMap hk ε w))
      w).toLinearMap : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] E)) + 1 = k := by
  -- A copy of the differential typed as a map `ℝᵏ → E`, for instance search.
  let D : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] E := (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, E)
    (fun w ↦ hX.levelPoint d (φ.normalizedChart.toOpenPartialHomeomorph.morseCellMap hk ε w))
    w).toLinearMap
  have hker : (ℝ ∙ w)ᗮ ⊓ LinearMap.ker D = ⊥ :=
    eq_bot_iff.2 fun u ⟨hu, h0⟩ ↦ (Submodule.mem_bot ℝ).2
      (hX.eq_zero_of_mfderiv_levelPoint_morseCellMap_eq_zero φ hφ hk hkp hε hdisc hd hgap hf hw
        hu h0)
  have hmap := LinearMap.finrank_map_add_finrank_inf_ker D (ℝ ∙ w)ᗮ
  rw [hker, finrank_bot, add_zero] at hmap
  have horth := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ w)
  rw [finrank_span_singleton (norm_ne_zero_iff.1 (by rw [hw]; exact one_ne_zero)),
    finrank_euclideanSpace_fin] at horth
  change Module.finrank ℝ ((ℝ ∙ w)ᗮ.map D) + 1 = k
  omega

include hφ hkp hε hdisc hd hgap in
/-- **The pushed-down attaching sphere is tangent to the level slice of the unstable manifold.**
Under the hypotheses of `TauCeti.IsAdaptedPseudoGradient.contMDiffAt_levelPoint_morseCellMap`,
let `F` send `w` to the point on the level `d` of the orbit of `ψ⁻¹(√ε • (w, 0))`. At a point `w`
of the unit sphere, the differential of `F` maps the tangent space `(ℝ ∙ w)ᗮ` of the sphere onto
the intersection of the span of the tangent cone of `W^u(p)` at `F w` with the kernel of
`df (F w)`, the tangent space of the slice `W^u(p) ∩ {f = d}`, a space of dimension `k - 1`
(`TauCeti.IsAdaptedPseudoGradient.finrank_map_mfderiv_levelPoint_morseCellMap_orthogonal`). -/
theorem map_mfderiv_levelPoint_morseCellMap_orthogonal (hf : IsMorse 𝓘(ℝ, E) f)
    (hw : ‖w‖ = 1) :
    (ℝ ∙ w)ᗮ.map ((mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, E)
      (fun w ↦ hX.levelPoint d (φ.normalizedChart.toOpenPartialHomeomorph.morseCellMap hk ε w))
      w).toLinearMap : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] E) =
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX.flow.unstableSet p)
        (hX.levelPoint d (φ.normalizedChart.toOpenPartialHomeomorph.morseCellMap hk ε w))) ⊓
      (mvfderiv 𝓘(ℝ, E) f
        (hX.levelPoint d (φ.normalizedChart.toOpenPartialHomeomorph.morseCellMap hk ε w))).ker := by
  set ψ := φ.normalizedChart.toOpenPartialHomeomorph
  set F := fun w ↦ hX.levelPoint d (ψ.morseCellMap hk ε w)
  obtain ⟨b, hpb, hxb, hbd⟩ :=
    hX.exists_morseCellMap_mem_unstableSet_inter_stableSet φ hφ hk hkp hε hdisc hgap hw
  have hdp : d < f p := by linarith
  have hFD := ((hX.contMDiffAt_levelPoint_morseCellMap φ hφ hk hkp hε hdisc hd hgap hf
    hw).mdifferentiableAt (by simp)).hasMFDerivAt
  have hFu : MapsTo F (closedBall 0 1) (hX.flow.unstableSet p) := fun v hv ↦
    (hX.levelPoint_mem_unstableSet_iff d).2
      (hX.mapsTo_morseCellMap_closedBall_unstableSet φ hφ hk hkp hε hdisc hv)
  have hy := hX.mapsTo_levelPoint hpb hbd hdp hxb
  -- The image lies in the tangent space of `W^u(p)` and in the kernel of `df`.
  have hle : (ℝ ∙ w)ᗮ.map ((mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, E) F w).toLinearMap :
      EuclideanSpace ℝ (Fin k) →ₗ[ℝ] E) ≤
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX.flow.unstableSet p) (F w)) ⊓
        (mvfderiv 𝓘(ℝ, E) f (F w)).ker := by
    rintro _ ⟨u, -, rfl⟩
    refine ⟨?_, ?_⟩
    · have hint : (interior (closedBall (0 : EuclideanSpace ℝ (Fin k)) 1)).Nonempty :=
        ⟨0, by rw [interior_closedBall _ one_ne_zero]; simp⟩
      have hspan : Submodule.span ℝ
          (mtangentConeAt 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) (closedBall 0 1) w) = ⊤ := by
        rw [mtangentConeAt_eq_tangentConeAt]
        exact (convex_closedBall 0 1).span_tangentConeAt hint
          (subset_closure (mem_closedBall_zero_iff.2 hw.le))
      refine Submodule.span_mono (mtangentConeAt_mono (mapsTo_iff_image_subset.1 hFu) _)
        ((hFD.hasMFDerivWithinAt (s := closedBall 0 1)).map_span_mtangentConeAt_le ?_)
      exact ⟨u, by rw [hspan]; trivial, rfl⟩
    · have heq : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, E) F w = _ :=
        hX.mfderiv_levelPoint_morseCellMap φ hφ hk hkp hε hdisc hd hgap hf hw
      -- Membership in the kernel of `mvfderiv`, read as the vanishing of `mvfderiv`.
      change mvfderiv 𝓘(ℝ, E) f (F w) (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, E) F w u) = 0
      rw [heq]
      exact hX.range_mfderiv_levelPoint_le_ker hxb hbd hdp ⟨_, rfl⟩
  -- The instance argument is given by hand: the kernel of `mvfderiv` is a submodule of the tangent
  -- space, which instance search does not identify with `E`.
  refine @Submodule.eq_of_le_of_finrank_le ℝ E _ _ _ _ _
    (FiniteDimensional.finiteDimensional_submodule _) hle ?_
  -- Both sides have dimension `k - 1`.
  have hS :=
    hX.isBottAdaptedPseudoGradient.finrank_span_mtangentConeAt_inf_ker_add_one_of_isInvariant
      (by rw [hX.isBottAdaptedPseudoGradient_flow]; exact hX.flow.isInvariant_unstableSet p) hy.1.1
      (hX.mfderiv_ne_zero_of_mem_unstableSet_inter_stableSet hpb hy.1)
  rw [hX.finrank_span_mtangentConeAt_unstableSet hf hy.1.1, hkp] at hS
  exact Nat.le_of_add_le_add_right (hS.trans
    (hX.finrank_map_mfderiv_levelPoint_morseCellMap_orthogonal φ hφ hk hkp hε hdisc hd hgap hf
      hw).symm).le

end IsAdaptedPseudoGradient

end TauCeti

end
