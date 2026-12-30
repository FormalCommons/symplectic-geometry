/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Orientation.BoxBroken
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Orientation.Trajectory
import SymplecticGeometry.Geometry.Manifold.MFDeriv.NormedSpace
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Regularity
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Trajectory
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Transversality

/-!
# The gluing vector shortens the time to the level

Near a once-broken trajectory `y₀ → z₀` of the negative gradient flow `φ` of `f`, through a
critical point `r`, let `yₙ ∈ W^u(p) ∩ W^s(q)` tend to `y₀` and `zₙ = φ_{Tₙ} yₙ` tend to `z₀`,
with `Tₙ → ∞` and every `zₙ` on the level `f z₀`. Write `t` for the time the orbit of a point
takes to reach that level (`Flow.levelCrossingTime`). This file shows that `t (yₙ) = Tₙ`, so
that `t` tends to `∞` along `yₙ`, and that the derivative of `t` at `yₙ` along the projected
gluing vector of
`eventually_basis_orientation_eq_unstableSetInterStableSetLevelOrientation_of_broken`
(namespace `SymplecticGeometry.IsMorseSmaleGradient`, in `Orientation/Broken/Level.lean`) is
eventually negative: moving along that vector, the orbit
reaches the level sooner, away from the broken end.

## Main results

* `ContMDiffAt.tendsto_mvfderiv_apply_of_tendsto_mfderiv_chart_apply`: if `f` is `C¹` at `z₀`,
  `yₐ → z₀`, and the readings in a chart at `z₀` of tangent vectors `Xₐ` at `yₐ` tend to that of
  `X₀`, then `df_{yₐ} Xₐ → df_{z₀} X₀`.
* `SymplecticGeometry.levelCrossingTime_negGradientFlow_eq`: on a trajectory between two distinct
  points, the time to a level is the time at which the orbit lies on it.
* `SymplecticGeometry.IsMorseSmaleGradient.levelCrossingTime_eq_and_tendsto_atTop_of_broken`:
  `t (yₙ) = Tₙ`, and `t (yₙ) → ∞`.
* `SymplecticGeometry.IsMorseSmaleGradient.eventually_mvfderiv_levelCrossingTime_lt_zero_of_broken`:
  eventually `dt_{yₙ} (πₙ (τ n (jC (γg n)))) < 0`, where `πₙ` is the projection onto the kernel
  of `df_{yₙ}` along `-∇f(yₙ)`.

The derivative of `t` along a vector `v` is `-df_{zₙ}(Dφ_{Tₙ} v) / df_{zₙ}(-∇f zₙ)`
(`mvfderiv_levelCrossingTime_negGradientFlow_apply`), and `dt(-∇f) = -1`
(`mvfderiv_levelCrossingTime_negGradientFlow_apply_neg_mgradient`), so
`dt_{yₙ}(πₙ v) = dt_{yₙ} v + df_{yₙ} v / df_{yₙ}(-∇f yₙ)`. Along the gluing vectors the first
term tends to `-df_{z₀} w / df_{z₀}(-∇f z₀) < 0`, while `df_{yₙ} v → 0`, since the gluing vectors
themselves tend to `0` in a chart at `y₀`
(`NegGradientBoxChart.tendsto_zero_of_isBoundedUnder_norm_mfderiv_negGradientFlow_of_broken`).

This is the counterpart, for any metric and with the time to a level in place of a coordinate
of a box chart, of Tau Ceti's theorem
`eventually_apply_negativeCoord_mvfderiv_unstableFrame_lt_zero_of_trajectoryComparison_eq`
(namespace `TauCeti.IsAdaptedPseudoGradient`, in
`TauCeti/Geometry/Manifold/Morse/Boundary/Broken/Direction.lean`), for
an adapted pseudo-gradient, which reads the gluing direction in the negative coordinates of a
linearizing chart at `r`; the proof here does not follow it, and uses the decay of the gluing
vectors past `r` in place of that linear model.

## References

* [J. Weber, *The Morse–Witten complex via dynamical systems*, Expo. Math. 24 (2006),
  127–159][Weber2006], §3.4 (orientations of the connecting manifolds).
-/

public section

open Bundle Filter Set TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

section ChartReading

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {q : OpenPartialHomeomorph M E} {f : M → F}

/-- Let `f` be `C¹` at a point `z₀` of the source of a chart `q` of the maximal `C¹` atlas of a
manifold modelled on `E`. If `y a → z₀` and the readings through the differential of `q` of
tangent vectors `X a` at `y a` tend to the reading of a tangent vector `X₀` at `z₀`, then
`df_{y a} (X a)` tends to `df_{z₀} X₀`. -/
theorem ContMDiffAt.tendsto_mvfderiv_apply_of_tendsto_mfderiv_chart_apply {z₀ : M}
    (hf : ContMDiffAt 𝓘(𝕜, E) 𝓘(𝕜, F) 1 f z₀) (hq : q ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) 1 M)
    (hz₀ : z₀ ∈ q.source) {α : Type*} {l : Filter α} {y : α → M}
    (hy : Tendsto y l (𝓝 z₀)) {X : ∀ a, TangentSpace 𝓘(𝕜, E) (y a)}
    {X₀ : TangentSpace 𝓘(𝕜, E) z₀}
    (hX : Tendsto (fun a ↦ mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E) q (y a) (X a)) l
      (𝓝 (mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E) q z₀ X₀))) :
    Tendsto (fun a ↦ mvfderiv 𝓘(𝕜, E) f (y a) (X a)) l (𝓝 (mvfderiv 𝓘(𝕜, E) f z₀ X₀)) := by
  -- On the source of `q`, `df_z v` is `df_z ∘ dq_z⁻¹` applied to the reading `dq_z v`.
  have hread {z : M} (hz : z ∈ q.source) (v : TangentSpace 𝓘(𝕜, E) z) :
      (mfderiv 𝓘(𝕜, E) 𝓘(𝕜, F) f z ∘L (mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E) q z).inverse : E →L[𝕜] F)
        (mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E) q z v) = mvfderiv 𝓘(𝕜, E) f z v := by
    rw [mvfderiv_eq_mfderiv_apply]
    exact congrArg (mfderiv 𝓘(𝕜, E) 𝓘(𝕜, F) f z)
      ((TauCeti.isInvertible_mfderiv_chart hq hz).inverse_apply_self v)
  have hlim := (isBoundedBilinearMap_apply.continuous.tendsto _).comp
    (((hf.continuousAt_mfderiv_comp_inverse_mfderiv_chart hq hz₀).tendsto.comp hy).prodMk_nhds hX)
  rw [hread hz₀] at hlim
  exact hlim.congr' ((hy.eventually (q.open_source.mem_nhds hz₀)).mono fun a ha ↦ hread ha (X a))

end ChartReading

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)}
  {f : M → ℝ}

variable (g) in
/-- **The time to a level on a trajectory.** On the orbit of a point `z` that runs from `a` to
`b ≠ a` under the negative gradient flow `φ` of `f`, if `f (φ_T z) = c` then the time
`Flow.levelCrossingTime φ f c z` the orbit takes to reach the level `{f = c}` is `T`. -/
theorem levelCrossingTime_negGradientFlow_eq (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {a b z : M}
    (hab : a ≠ b)
    (hz : z ∈ (negGradientFlow g hf).unstableSet a ∩ (negGradientFlow g hf).stableSet b)
    {T c : ℝ} (hT : f (negGradientFlow g hf T z) = c) :
    Flow.levelCrossingTime (negGradientFlow g hf) f c z = T :=
  ((Flow.eq_levelCrossingTime_iff
    (strictAnti_negGradientFlow_of_mem_unstableSet_inter_stableSet g hf hab hz) ⟨T, hT⟩).2
      hT).symm

namespace IsMorseSmaleGradient

variable {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f}

/-- **Near a once-broken trajectory, the time to the level tends to `∞`.** Let `p ≠ q`, let
`yₙ ∈ W^u(p) ∩ W^s(q)`, and let `Tₙ → ∞` with every `φ_{Tₙ} yₙ` on the level `{f = c}`. Then the
time `Flow.levelCrossingTime φ f c` that the orbit of `yₙ` takes to reach that level is `Tₙ`,
and it tends to `∞`. -/
theorem levelCrossingTime_eq_and_tendsto_atTop_of_broken {p q : M} (hpq : p ≠ q) {c : ℝ}
    {y : ℕ → M} {T : ℕ → ℝ}
    (hyn : ∀ n, y n ∈ (negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q)
    (hT : Tendsto T atTop atTop) (hTf : ∀ n, f (negGradientFlow g hf (T n) (y n)) = c) :
    (∀ n, Flow.levelCrossingTime (negGradientFlow g hf) f c (y n) = T n) ∧
      Tendsto (fun n ↦ Flow.levelCrossingTime (negGradientFlow g hf) f c (y n)) atTop atTop := by
  have ht n := levelCrossingTime_negGradientFlow_eq g hf hpq (hyn n) (hTf n)
  exact ⟨ht, hT.congr fun n ↦ (ht n).symm⟩

/-- **Near a once-broken trajectory, the gluing vector shortens the time to the level.** Take the
setting of
`eventually_basis_orientation_eq_unstableSetInterStableSetLevelOrientation_of_broken`: `p`, `r`,
`q` nondegenerate critical points with `ind p = m₁ + 1 + ind r` and `ind r = m₂ + 1 + ind q`,
`yₙ ∈ W^u(p) ∩ W^s(q)` tending to `y₀ ∈ W^u(p) ∩ W^s(r)` and `zₙ = φ_{Tₙ} yₙ` tending to
`z₀ ∈ W^u(r) ∩ W^s(q)` with `Tₙ → ∞`, the identifications `τ₀`, `τ n` of `T W^u(p)` read in the
chart `e₀` at `y₀` through `F`, a complement `jC : C → T W^u(p)` of the vectors mapped into
`T W^s(r)` at `y₀`, and gluing vectors `γg n ∈ C` whose images under `Dφ_{Tₙ}`, read in the chart
`e` at `z₀`, tend to a vector `w` with `df_{z₀} w < 0`; none of the orientations or other vectors
of that theorem is needed. Assume moreover that every `zₙ` lies on the level `f z₀`, and write
`t = Flow.levelCrossingTime φ f (f z₀)`. Then eventually the derivative of `t` at `yₙ` along
`πₙ (τ n (jC (γg n)))` is negative, where
`πₙ x = x - (df_{yₙ} x / df_{yₙ} (-∇f(yₙ))) • (-∇f(yₙ))` is the projection onto the kernel of
`df_{yₙ}` along `-∇f(yₙ)`. By `levelCrossingTime_eq_and_tendsto_atTop_of_broken`, `t (yₙ) = Tₙ`
tends to `∞`. -/
theorem eventually_mvfderiv_levelCrossingTime_lt_zero_of_broken (h : IsMorseSmaleGradient g f)
    {p r q : M} (B : NegGradientBoxChart g hf r)
    (hp : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p)
    (hr : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f r) {m₁ m₂ : ℕ}
    (hk₁ : manifoldMorseIndex 𝓘(ℝ, E) f p = m₁ + 1 + manifoldMorseIndex 𝓘(ℝ, E) f r)
    (hk₂ : manifoldMorseIndex 𝓘(ℝ, E) f r = m₂ + 1 + manifoldMorseIndex 𝓘(ℝ, E) f q)
    {ρ : ℝ} (hρ : 0 < ρ) (hB : B.ReadsInvariantSets B ρ ρ) {y₀ z₀ : M}
    (hy₀ : y₀ ∈ (negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet r)
    (hz₀ : z₀ ∈ (negGradientFlow g hf).unstableSet r ∩ (negGradientFlow g hf).stableSet q)
    {y : ℕ → M} {T : ℕ → ℝ}
    (hyn : ∀ n, y n ∈ (negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q)
    (hy : Tendsto y atTop (𝓝 y₀)) (hT : Tendsto T atTop atTop)
    (hyz : Tendsto (fun n ↦ negGradientFlow g hf (T n) (y n)) atTop (𝓝 z₀))
    (hTf : ∀ n, f (negGradientFlow g hf (T n) (y n)) = f z₀)
    (τ₀ : unstableTangent g hf p ≃ₗ[ℝ]
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet p) y₀))
    (τ : ∀ n, unstableTangent g hf p ≃ₗ[ℝ]
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet p) (y n)))
    {e₀ : OpenPartialHomeomorph M E} (he₀ : e₀ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M)
    (hy₀e : y₀ ∈ e₀.source) {F : M → (unstableTangent g hf p →L[ℝ] E)} (hF : ContinuousAt F y₀)
    (hFτ₀ : ∀ v, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e₀ y₀ (τ₀ v : E) = F y₀ v)
    (hFτ : ∀ᶠ n in atTop, ∀ v, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e₀ (y n) (τ n v : E) = F (y n) v)
    {C : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C] (jC : C →ₗ[ℝ] unstableTangent g hf p)
    (hjC : Function.Injective jC)
    (hC : IsCompl (LinearMap.ker
      (((Submodule.span ℝ
        (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).stableSet r) y₀)).mkQ ∘ₗ
        (Submodule.span ℝ
          (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet p) y₀)).subtype) ∘ₗ
        τ₀.toLinearMap)) (LinearMap.range jC))
    {e : OpenPartialHomeomorph M E} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M)
    (hz₀e : z₀ ∈ e.source) {w : TangentSpace 𝓘(ℝ, E) z₀}
    (hwf : mvfderiv 𝓘(ℝ, E) f z₀ w < 0) {γg : ℕ → C}
    (hγg : Tendsto (fun n ↦ mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (negGradientFlow g hf (T n) (y n))
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (negGradientFlow g hf (T n)) (y n) (τ n (jC (γg n)) : E)))
      atTop (𝓝 (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e z₀ w))) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ∀ᶠ n in atTop,
      mvfderiv 𝓘(ℝ, E) (Flow.levelCrossingTime (negGradientFlow g hf) f (f z₀)) (y n)
        ((τ n (jC (γg n))).val -
          (mvfderiv 𝓘(ℝ, E) f (y n) (τ n (jC (γg n))).val /
            mvfderiv 𝓘(ℝ, E) f (y n) (-mgradient 𝓘(ℝ, E) f (y n))) •
            -- `show` gives the vector the type `E` of the other term of the difference.
            (show E from -mgradient 𝓘(ℝ, E) f (y n))) < 0 := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  have : FiniteDimensional ℝ C := Module.Finite.of_injective jC hjC
  have hpr : p ≠ r := ne_of_manifoldMorseIndex_eq_add_one_add hk₁
  have hrq : r ≠ q := ne_of_manifoldMorseIndex_eq_add_one_add hk₂
  have hpq : p ≠ q := ne_of_manifoldMorseIndex_eq_add_one_add (E := E) (f := f) (p := p)
    (q := q) (k := m₁ + 1 + m₂) (by omega)
  -- The level `f z₀` lies strictly between `f q` and `f p`.
  have hy₀f := mem_Ioo_of_mem_unstableSet_inter_stableSet_negGradientFlow
      g hf hpr hy₀
  have hz₀f := mem_Ioo_of_mem_unstableSet_inter_stableSet_negGradientFlow
      g hf hrq hz₀
  have hc : f q < f z₀ ∧ f z₀ < f p :=
    ⟨hz₀f.1, hz₀f.2.trans (hy₀f.1.trans hy₀f.2)⟩
  have ht n := levelCrossingTime_negGradientFlow_eq g hf hpq (hyn n) (hTf n)
  set X : ∀ n, TangentSpace 𝓘(ℝ, E) (y n) := fun n ↦ (τ n (jC (γg n)) : E)
  -- The derivative along the projected vector, in terms of `df` at `zₙ` and at `yₙ`.
  have hformula (n : ℕ) :
      mvfderiv 𝓘(ℝ, E) (Flow.levelCrossingTime (negGradientFlow g hf) f (f z₀)) (y n)
        (X n - (mvfderiv 𝓘(ℝ, E) f (y n) (X n) /
          mvfderiv 𝓘(ℝ, E) f (y n) (-mgradient 𝓘(ℝ, E) f (y n))) •
            -mgradient 𝓘(ℝ, E) f (y n)) =
      -mvfderiv 𝓘(ℝ, E) f (negGradientFlow g hf (T n) (y n))
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (negGradientFlow g hf (T n)) (y n) (X n)) /
        mvfderiv 𝓘(ℝ, E) f (negGradientFlow g hf (T n) (y n))
          (-mgradient 𝓘(ℝ, E) f (negGradientFlow g hf (T n) (y n))) +
      mvfderiv 𝓘(ℝ, E) f (y n) (X n) /
        mvfderiv 𝓘(ℝ, E) f (y n) (-mgradient 𝓘(ℝ, E) f (y n)) := by
    rw [map_sub, map_smul, smul_eq_mul,
      mvfderiv_levelCrossingTime_negGradientFlow_apply_neg_mgradient g hf hpq (hyn n) hc,
      mvfderiv_levelCrossingTime_negGradientFlow_apply g hf hpq (hyn n) hc, ht n]
    ring
  -- The limits of the four terms.
  have hcont (x : M) : ContinuousAt
      (fun x ↦ mvfderiv 𝓘(ℝ, E) f x (-mgradient 𝓘(ℝ, E) f x)) x :=
    ((hf.of_le one_le_two) x).continuousAt_mvfderiv_apply (g := id)
      (V := fun x ↦ -mgradient 𝓘(ℝ, E) f x)
      (((contMDiff_neg_mgradient_one hf) x).of_le zero_le_one) le_rfl
  have hA : Tendsto (fun n ↦ mvfderiv 𝓘(ℝ, E) f (negGradientFlow g hf (T n) (y n))
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (negGradientFlow g hf (T n)) (y n) (X n))) atTop
      (𝓝 (mvfderiv 𝓘(ℝ, E) f z₀ w)) :=
    ((hf.of_le one_le_two) z₀).tendsto_mvfderiv_apply_of_tendsto_mfderiv_chart_apply he hz₀e
      hyz hγg
  have hB₀ := (hcont z₀).tendsto.comp hyz
  have hD₀ := (hcont y₀).tendsto.comp hy
  -- The gluing vectors tend to `0` in the chart `e₀`, so `df_{yₙ}` of them tends to `0`.
  have hfinW := finrank_unstableTangent (g := g) (hf := hf) hp
  have hind : 0 < manifoldMorseIndex 𝓘(ℝ, E) f r := by omega
  have hind' : manifoldMorseIndex 𝓘(ℝ, E) f r < Module.finrank ℝ E := by
    have h1 : Module.finrank ℝ (unstableTangent g hf p) ≤ Module.finrank ℝ E :=
      Submodule.finrank_le (unstableTangent g hf p)
    omega
  set π₀ := ((Submodule.span ℝ
    (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).stableSet r) y₀)).mkQ ∘ₗ
      (Submodule.span ℝ
        (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet p) y₀)).subtype) ∘ₗ
      τ₀.toLinearMap
  have hπ₀s : Function.Surjective π₀ :=
    (h.surjective_mkQ_comp_subtype_unstableSet hf
      (mem_criticalPoints_iff_mfderiv_eq_zero.1 hp.mem_criticalPoints)
      (mem_criticalPoints_iff_mfderiv_eq_zero.1 hr.mem_criticalPoints) hy₀).comp
      τ₀.surjective
  let ι : ∀ n, C →L[ℝ] TangentSpace 𝓘(ℝ, E) (y n) := fun n ↦ LinearMap.toContinuousLinearMap
    ((Submodule.span ℝ
      (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet p) (y n))).subtype ∘ₗ
        (τ n).toLinearMap ∘ₗ jC)
  let ι₀ : C →L[ℝ] TangentSpace 𝓘(ℝ, E) y₀ := LinearMap.toContinuousLinearMap
    ((Submodule.span ℝ
      (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet p) y₀)).subtype ∘ₗ
        τ₀.toLinearMap ∘ₗ jC)
  have hι₀ : Function.Bijective ((Submodule.span ℝ
      (mtangentConeAt 𝓘(ℝ, E) (Flow.stableSet (negGradientFlow g hf) r) y₀)).mkQ ∘ₗ
        (ι₀ : C →ₗ[ℝ] TangentSpace 𝓘(ℝ, E) y₀)) := by
    -- The composite is `π₀ ∘ jC`, by unfolding `ι₀`.
    change Function.Bijective (π₀ ∘ₗ jC)
    exact ((LinearEquiv.ofInjective jC hjC).trans ((π₀.kerComplementEquivRange hC.symm).trans
      (LinearEquiv.ofTop _ (LinearMap.range_eq_top.2 hπ₀s)))).bijective
  have hι : Tendsto (fun n ↦ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e₀ (y n) ∘L ι n : C →L[ℝ] E)) atTop
      (𝓝 (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e₀ y₀ ∘L ι₀ : C →L[ℝ] E)) := by
    let jL : C →L[ℝ] unstableTangent g hf p := LinearMap.toContinuousLinearMap jC
    have h0 : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e₀ y₀ ∘L ι₀ : C →L[ℝ] E) = F y₀ ∘L jL :=
      ContinuousLinearMap.ext fun c ↦ hFτ₀ (jC c)
    rw [h0]
    have h3 : Tendsto (fun n ↦ F (y n) ∘L jL) atTop (𝓝 (F y₀ ∘L jL)) :=
      ((ContinuousLinearMap.precomp E jL).continuous.tendsto _).comp (hF.tendsto.comp hy)
    refine Tendsto.congr' ?_ h3
    filter_upwards [hFτ] with n hn
    exact ContinuousLinearMap.ext fun c ↦ (hn (jC c)).symm
  obtain ⟨-, hdec⟩ := B.tendsto_zero_of_isBoundedUnder_norm_mfderiv_negGradientFlow_of_broken hr
    hind hind' hρ hB hy₀.2 hz₀.1 hy hT hyz ι₀ hι₀ he₀ hy₀e hι he hz₀e (c := γg)
    hγg.norm.isBoundedUnder_le
  have hC₀ : Tendsto (fun n ↦ mvfderiv 𝓘(ℝ, E) f (y n) (X n)) atTop
      (𝓝 (mvfderiv 𝓘(ℝ, E) f y₀ 0)) :=
    ((hf.of_le one_le_two) y₀).tendsto_mvfderiv_apply_of_tendsto_mfderiv_chart_apply he₀ hy₀e
      hy (by rwa [map_zero])
  rw [map_zero] at hC₀
  have hB0 :=
    mvfderiv_apply_neg_mgradient_lt_zero_of_mem_unstableSet_inter_stableSet_negGradientFlow
      g hf hrq hz₀
  have hD0 :=
    mvfderiv_apply_neg_mgradient_lt_zero_of_mem_unstableSet_inter_stableSet_negGradientFlow
      g hf hpr hy₀
  have hlim := ((hA.neg).div hB₀ hB0.ne).add (hC₀.div hD₀ hD0.ne)
  have hneg : -mvfderiv 𝓘(ℝ, E) f z₀ w / mvfderiv 𝓘(ℝ, E) f z₀ (-mgradient 𝓘(ℝ, E) f z₀) +
      0 / mvfderiv 𝓘(ℝ, E) f y₀ (-mgradient 𝓘(ℝ, E) f y₀) < 0 := by
    rw [zero_div, add_zero]
    exact div_neg_of_pos_of_neg (neg_pos.2 hwf) hB0
  filter_upwards [hlim.eventually (gt_mem_nhds hneg)] with n hn
  exact (hformula n).trans_lt hn

end IsMorseSmaleGradient

end SymplecticGeometry

end
