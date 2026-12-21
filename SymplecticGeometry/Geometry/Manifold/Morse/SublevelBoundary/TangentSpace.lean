/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.SublevelBoundary.TrajectoryPoints
public import TauCeti.Geometry.Manifold.TangentCone.Basic
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import SymplecticGeometry.Geometry.Manifold.Morse.CellMap
import SymplecticGeometry.Geometry.Manifold.Morse.Stable.LevelSlice
import TauCeti.Geometry.Manifold.Morse.Bott.LevelCrossing
import TauCeti.Geometry.Manifold.Morse.Stable.Transversality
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

(`TauCeti.IsAdaptedPseudoGradient.pushedMorseCellMap`) on the unit sphere of `ℝᵏ`. We show that it
is an immersion of the sphere whose differential at each point `w` maps the tangent space
`(ℝ ∙ w)ᗮ` of the sphere onto the tangent space of the slice `W^u(p) ∩ {f = d}` at `F w`, that
is onto the intersection of the span of the tangent cone of `W^u(p)` with the kernel of `df`, a
space of dimension `k - 1` when `f` is Morse.

The cell `w ↦ ψ⁻¹(√ε • (w, 0))` is smooth with injective differential near the closed disc, and
the differential of `f` along it vanishes on `(ℝ ∙ w)ᗮ` when `‖w‖ = 1`
(`SymplecticGeometry.Geometry.Manifold.Morse.CellMap`). The level point is smooth at the cell
point, with kernel the line of `X`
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

* `TauCeti.IsAdaptedPseudoGradient.exists_morseCellMap_mem_unstableSet_inter_stableSet`: each point
  of the attaching sphere lies on a trajectory from `p` to a point below the level `d`.
* `TauCeti.IsAdaptedPseudoGradient.morseCellMap_mem_unstableSet_inter_stableSet_of_mem_stableSet`:
  that point is `q` when the pushed-down point lies in `W^s(q)`.
* `TauCeti.IsAdaptedPseudoGradient.contMDiffAt_pushedMorseCellMap`: the pushed-down
  attaching sphere is smooth near each point of the unit sphere.
* `TauCeti.IsAdaptedPseudoGradient.mfderiv_pushedMorseCellMap`: its differential is that of
  the level point after that of the cell.
* `TauCeti.IsAdaptedPseudoGradient.injOn_mfderiv_pushedMorseCellMap`: its differential is
  injective on the tangent space `(ℝ ∙ w)ᗮ` of the sphere.
* `TauCeti.IsAdaptedPseudoGradient.map_mfderiv_pushedMorseCellMap_orthogonal` and
  `TauCeti.IsAdaptedPseudoGradient.finrank_map_mfderiv_pushedMorseCellMap_orthogonal_add_one`:
  it maps that tangent space onto the tangent space of the slice `W^u(p) ∩ {f = d}`, of
  dimension `k - 1`.

## References

* [J. Milnor, *Lectures on the h-cobordism theorem*][Milnor1965],
  Princeton University Press, 1965, §§5 and 7.
-/

public section

open Function Metric Set Filter Topology
open LinearIsometry (piLpExtendByZero)
open scoped ContDiff Manifold RealInnerProductSpace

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

include hφ hkp hε hdisc hgap in
/-- **The cell point of a pushed-down point on `W^s(q)` flows from `p` to `q`.**
Under the hypotheses of
`TauCeti.IsAdaptedPseudoGradient.exists_morseCellMap_mem_unstableSet_inter_stableSet`, if the
point where the orbit of `x = ψ⁻¹(√ε • (w, 0))` crosses the level `d` lies in `W^s(q)`, for `w`
on the unit sphere, then `x ∈ W^u(p) ∩ W^s(q)`, `p ≠ q` and `f q < d`. -/
theorem morseCellMap_mem_unstableSet_inter_stableSet_of_mem_stableSet (hw : ‖w‖ = 1) {q : M}
    (hq : hX.pushedMorseCellMap φ hk ε d w ∈ hX.flow.stableSet q) :
    φ.normalizedChart.toOpenPartialHomeomorph.morseCellMap hk ε w ∈
      hX.flow.unstableSet p ∩ hX.flow.stableSet q ∧ p ≠ q ∧ f q < d := by
  obtain ⟨b, hpb, hxb, hbd⟩ :=
    hX.exists_morseCellMap_mem_unstableSet_inter_stableSet φ hφ hk hkp hε hdisc hgap hw
  rw [pushedMorseCellMap_apply, levelPoint_mem_stableSet_iff] at hq
  obtain rfl : b = q := by
    by_contra hbq
    exact disjoint_left.1 (Flow.disjoint_stableSet hbq) hxb.2 hq
  exact ⟨hxb, hpb, hbd⟩

include hφ hkp hε hdisc hd hgap in
/-- **The pushed-down attaching sphere is smooth.** Under the hypotheses of
`TauCeti.IsAdaptedPseudoGradient.bijOn_morseCellMap_sphere_unstableSet_inter_level`, let `f` be
Morse and `d ≤ f p - ε` a level such that no critical value of `f` lies in `[d, f p - ε]`. Then
the map sending `w` to the point on the level `d` of the orbit of `ψ⁻¹(√ε • (w, 0))`, where `ψ` is
the normalized chart of `φ`, is smooth at each point of the unit sphere of `ℝᵏ`. -/
theorem contMDiffAt_pushedMorseCellMap (hf : IsMorse 𝓘(ℝ, E) f) (hw : ‖w‖ = 1) :
    ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, E) ∞ (hX.pushedMorseCellMap φ hk ε d) w := by
  obtain ⟨b, -, hxb, hbd⟩ :=
    hX.exists_morseCellMap_mem_unstableSet_inter_stableSet φ hφ hk hkp hε hdisc hgap hw
  rw [pushedMorseCellMap_def]
  exact (hX.contMDiffAt_levelPoint hxb hbd (by linarith) (n := ⊤) le_top
    hf.contMDiff.contMDiffAt).comp w
    (φ.normalizedChart.contMDiffAt_morseCellMap hk
      (OpenPartialHomeomorph.smul_piLpExtendByZero_mem_target_of_norm_le hdisc hk hw.le))

include hφ hkp hε hdisc hd hgap in
/-- **The differential of the pushed-down attaching sphere.** Under the hypotheses of
`TauCeti.IsAdaptedPseudoGradient.contMDiffAt_pushedMorseCellMap`, the differential at a point
`w` of the unit sphere of the map sending `w` to the point on the level `d` of the orbit of
`ψ⁻¹(√ε • (w, 0))` is the differential of the level point after that of the cell. -/
theorem mfderiv_pushedMorseCellMap (hf : IsMorse 𝓘(ℝ, E) f) (hw : ‖w‖ = 1) :
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, E) (hX.pushedMorseCellMap φ hk ε d) w =
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (hX.levelPoint d)
        (φ.normalizedChart.toOpenPartialHomeomorph.morseCellMap hk ε w)).comp
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, E)
        (φ.normalizedChart.toOpenPartialHomeomorph.morseCellMap hk ε) w) := by
  obtain ⟨b, -, hxb, hbd⟩ :=
    hX.exists_morseCellMap_mem_unstableSet_inter_stableSet φ hφ hk hkp hε hdisc hgap hw
  rw [pushedMorseCellMap_def]
  exact mfderiv_comp w ((hX.contMDiffAt_levelPoint hxb hbd (by linarith) (n := 1) le_rfl
      (hf.contMDiff.contMDiffAt.of_le (by simp))).mdifferentiableAt one_ne_zero)
    ((φ.normalizedChart.contMDiffAt_morseCellMap hk
      (OpenPartialHomeomorph.smul_piLpExtendByZero_mem_target_of_norm_le hdisc hk
        hw.le)).mdifferentiableAt (by simp))

include hφ hkp hε hdisc hd hgap in
/-- **The kernel of the differential of the pushed-down attaching sphere.** Under the hypotheses
of `TauCeti.IsAdaptedPseudoGradient.contMDiffAt_pushedMorseCellMap`, the differential at a
point `w` of the unit sphere of the map sending `w` to the point on the level `d` of the orbit of
`ψ⁻¹(√ε • (w, 0))` vanishes on no nonzero vector of `(ℝ ∙ w)ᗮ`. -/
theorem eq_zero_of_mfderiv_pushedMorseCellMap_eq_zero (hf : IsMorse 𝓘(ℝ, E) f)
    (hw : ‖w‖ = 1) {u : EuclideanSpace ℝ (Fin k)} (hu : u ∈ (ℝ ∙ w)ᗮ)
    (h0 : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, E)
      (hX.pushedMorseCellMap φ hk ε d)
      w u = 0) : u = 0 := by
  set ψ := φ.normalizedChart.toOpenPartialHomeomorph
  obtain ⟨b, hpb, hxb, hbd⟩ :=
    hX.exists_morseCellMap_mem_unstableSet_inter_stableSet φ hφ hk hkp hε hdisc hgap hw
  rw [hX.mfderiv_pushedMorseCellMap φ hφ hk hkp hε hdisc hd hgap hf hw] at h0
  -- The image of `u` under the differential of the cell is a multiple of `X`, and is tangent to
  -- the level of `f`, which `X` is not.
  have hker : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, E) (ψ.morseCellMap hk ε) w u ∈
      ℝ ∙ X (ψ.morseCellMap hk ε w) := by
    rw [← hX.ker_mfderiv_levelPoint hxb hbd (by linarith)
      (hf.contMDiff.contMDiffAt.of_le (by simp))]
    exact h0
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 hker
  have hlevel := φ.mvfderiv_mfderiv_morseCellMap_eq_zero hk hkp hε hdisc hw.le hu
  rw [← ht, map_smul, smul_eq_zero] at hlevel
  have hX0 := (hX.mvfderiv_apply_lt_zero _
    (hX.mfderiv_ne_zero_of_mem_unstableSet_inter_stableSet hpb hxb)).ne
  have hDu : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, E) (ψ.morseCellMap hk ε) w u = 0 := by
    rw [← ht, hlevel.resolve_right hX0, zero_smul]
  exact (map_eq_zero_iff _ (φ.normalizedChart.injective_mfderiv_morseCellMap hk (by simp) hε
    (OpenPartialHomeomorph.smul_piLpExtendByZero_mem_target_of_norm_le hdisc hk hw.le))).1 hDu

include hφ hkp hε hdisc hd hgap in
/-- **The pushed-down attaching sphere is immersed.** Under the hypotheses of
`TauCeti.IsAdaptedPseudoGradient.contMDiffAt_pushedMorseCellMap`, the differential at a point
`w` of the unit sphere of the map sending `w` to the point on the level `d` of the orbit of
`ψ⁻¹(√ε • (w, 0))` is injective on the tangent space `(ℝ ∙ w)ᗮ` of the sphere. -/
theorem injOn_mfderiv_pushedMorseCellMap (hf : IsMorse 𝓘(ℝ, E) f) (hw : ‖w‖ = 1) :
    InjOn (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, E)
      (hX.pushedMorseCellMap φ hk ε d)
      w) (((ℝ ∙ w)ᗮ : Submodule ℝ (EuclideanSpace ℝ (Fin k))) :
        Set (EuclideanSpace ℝ (Fin k))) := by
  intro u hu v hv huv
  exact sub_eq_zero.1 (hX.eq_zero_of_mfderiv_pushedMorseCellMap_eq_zero φ hφ hk hkp hε hdisc
    hd hgap hf hw (sub_mem hu hv) ((map_sub _ u v).trans (by rw [huv, sub_self])))

include hφ hkp hε hdisc hd hgap in
/-- **The image of the tangent space of the sphere has dimension `k - 1`.** Under the hypotheses of
`TauCeti.IsAdaptedPseudoGradient.contMDiffAt_pushedMorseCellMap`, the differential at a point
`w` of the unit sphere of the map sending `w` to the point on the level `d` of the orbit of
`ψ⁻¹(√ε • (w, 0))` maps the tangent space `(ℝ ∙ w)ᗮ` of the sphere onto a space of dimension
`k - 1`. -/
theorem finrank_map_mfderiv_pushedMorseCellMap_orthogonal_add_one
    (hf : IsMorse 𝓘(ℝ, E) f) (hw : ‖w‖ = 1) :
    Module.finrank ℝ ((ℝ ∙ w)ᗮ.map ((mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, E)
      (hX.pushedMorseCellMap φ hk ε d)
      w).toLinearMap : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] E)) + 1 = k := by
  -- A copy of the differential typed as a map `ℝᵏ → E`, for instance search.
  let D : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] E := (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, E)
    (hX.pushedMorseCellMap φ hk ε d)
    w).toLinearMap
  have hker : (ℝ ∙ w)ᗮ ⊓ LinearMap.ker D = ⊥ :=
    eq_bot_iff.2 fun u ⟨hu, h0⟩ ↦ (Submodule.mem_bot ℝ).2
      (hX.eq_zero_of_mfderiv_pushedMorseCellMap_eq_zero φ hφ hk hkp hε hdisc hd hgap hf hw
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
Under the hypotheses of `TauCeti.IsAdaptedPseudoGradient.contMDiffAt_pushedMorseCellMap`,
let `F` send `w` to the point on the level `d` of the orbit of `ψ⁻¹(√ε • (w, 0))`. At a point `w`
of the unit sphere, the differential of `F` maps the tangent space `(ℝ ∙ w)ᗮ` of the sphere onto
the intersection of the span of the tangent cone of `W^u(p)` at `F w` with the kernel of
`df (F w)`, the tangent space of the slice `W^u(p) ∩ {f = d}`, a space of dimension `k - 1`
(`TauCeti.IsAdaptedPseudoGradient.finrank_map_mfderiv_pushedMorseCellMap_orthogonal_add_one`).
-/
theorem map_mfderiv_pushedMorseCellMap_orthogonal (hf : IsMorse 𝓘(ℝ, E) f)
    (hw : ‖w‖ = 1) :
    (ℝ ∙ w)ᗮ.map ((mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, E) (hX.pushedMorseCellMap φ hk ε d)
      w).toLinearMap : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] E) =
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX.flow.unstableSet p)
        (hX.pushedMorseCellMap φ hk ε d w)) ⊓
      (mvfderiv 𝓘(ℝ, E) f
        (hX.pushedMorseCellMap φ hk ε d w)).ker := by
  set ψ := φ.normalizedChart.toOpenPartialHomeomorph
  set F := hX.pushedMorseCellMap φ hk ε d
  have hF (v) : F v = hX.levelPoint d (ψ.morseCellMap hk ε v) :=
    hX.pushedMorseCellMap_apply φ hk ε d v
  obtain ⟨b, hpb, hxb, hbd⟩ :=
    hX.exists_morseCellMap_mem_unstableSet_inter_stableSet φ hφ hk hkp hε hdisc hgap hw
  have hdp : d < f p := by linarith
  have hFD := ((hX.contMDiffAt_pushedMorseCellMap φ hφ hk hkp hε hdisc hd hgap hf
    hw).mdifferentiableAt (by simp)).hasMFDerivAt
  have hFu := hX.mapsTo_pushedMorseCellMap_closedBall_unstableSet φ hφ hk hkp hε hdisc d
  have hy := hX.mapsTo_levelPoint hpb hbd hdp hxb
  rw [← hF] at hy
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
        hX.mfderiv_pushedMorseCellMap φ hφ hk hkp hε hdisc hd hgap hf hw
      -- Membership in the kernel of `mvfderiv`, read as the vanishing of `mvfderiv`.
      change mvfderiv 𝓘(ℝ, E) f (F w) (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, E) F w u) = 0
      rw [heq, hF]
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
    (hX.finrank_map_mfderiv_pushedMorseCellMap_orthogonal_add_one φ hφ hk hkp hε hdisc hd
      hgap hf hw).symm).le

end IsAdaptedPseudoGradient

end TauCeti

end
