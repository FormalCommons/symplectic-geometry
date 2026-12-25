/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereComponentLimits
import TauCeti.MeasureTheory.Measure.BubblingSet

/-!
# The limit along moving points, off the bubbling points

Sequences of maps that converge locally uniformly off finitely many bubbling points also converge
along points that move: if `yₙ → y` and `y` is not a bubbling point, then `uₙ (yₙ)` tends to the
value of the limit at `y`. This file reads this off for the two kinds of limits of the bubble tree
and for the limit of the shifted cylinders, in the form in which later steps locate a component
attached at a moving point.

The convergence is locally uniform after an embedding `e : M → F`, so the maps are compared
through `e`, which is assumed to be inducing, so that convergence after `e` is convergence in `M`.
On a compact `M`, a continuous injective `e` is one (`Continuous.isClosedEmbedding`). For the
cylinders, `e` is only continuous, and the conclusion is read after `e`.

## Main definitions

* `TauCeti.SmoothTwoForm.BubbleTreeLevels.levelCoord`: the reading `κₙ⁻¹ • (y - cₙ)` of a point
  `y` of the plane at a level of a tree of levels with composed centres `cₙ` and scales `κₙ`.

## Main results

* `TauCeti.SmoothTwoForm.IsBubbleLevel.tendsto_apply_add_smul`: at a level of a bubble tree, the
  composed rescalings, read at points `wₙ → w` off the bubbling points of the level, tend to the
  map of the level at `w`.
* `SymplecticGeometry.Floer.ChartBubbleTreeLimit.tendsto_apply`: the readings of sphere
  components in one chart, at points `yₙ → y` of the disc of radius `2` off the bubbling points,
  tend to the value of the limit `w` at `y`.
* `TauCeti.SmoothTwoForm.BubbleTreeSpheres.tendsto_apply_sphere`: for a level `i` of a tree of
  spheres, with composed centres `cₙ` and scales `κₙ`, if `κₙ⁻¹ (yₙ - cₙ) → q` and `q` is not a
  bubbling point of the level, then `uₙ (yₙ)` tends to the sphere of the level at `q`.
* `TendstoLocallyUniformlyOn.tendsto_comp_apply_of_fract_snd_notMem`: the same for maps of the
  plane that converge, after a continuous `e`, off the integer translates of a finite set, as the
  shifted cylinders do, at points `yₙ → y` off those translates.

All of them come from Mathlib's `TendstoLocallyUniformlyOn.tendsto_comp`, the one in a chart
through `SymplecticGeometry.TendstoLocallyC1On.tendsto_comp`.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  the proof of Theorem 5.3.1 (the bubble tree).
-/

public section

open Filter Metric Set Topology TauCeti
open Complex (equivRealProdCLM)

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [NormedAddCommGroup F]

namespace TauCeti.SmoothTwoForm

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  {ω : SmoothTwoForm I M} {e : M → F} {u : ℕ → ℝ × ℝ → M}

/-- **A level of a bubble tree along moving points.** For a level of the maps `uₙ`, with an
inducing `e`, and points `wₙ → w` of the rescaled plane with `w` not a bubbling point of the
level, the composed rescalings `uₙ (sₙ + εₙ s'ₙ + εₙ ε'ₙ wₙ)` tend to the map `v` of the level at
`w`. -/
theorem IsBubbleLevel.tendsto_apply_add_smul {Ks Kt : ℕ → ℝ × ℝ → M → ℝ}
    {J₀ : SmoothAlmostComplexStructure I M} {s s' : ℕ → ℝ × ℝ} {ε ε' : ℕ → ℝ} {w₀ : ℝ × ℝ}
    {Z : Finset (ℝ × ℝ)} {v : ℝ × ℝ → M} {q : M} {m' : ℝ × ℝ → ℝ} {a : ℝ}
    (h : IsBubbleLevel ω Ks Kt J₀ e u s ε w₀ ε' s' Z v q m' a) (he : IsInducing e)
    {w : ℕ → ℝ × ℝ} {w' : ℝ × ℝ} (hw : Tendsto w atTop (𝓝 w')) (hw' : w' ∉ Z) :
    Tendsto (fun n ↦ u n (s n + ε n • s' n + (ε n * ε' n) • w n)) atTop (𝓝 (v w')) := by
  rw [he.tendsto_nhds_iff]
  exact h.tendstoLocallyUniformlyOn.tendsto_comp
    (he.continuous.comp h.contMDiff.continuous).continuousWithinAt hw'
    (by rwa [Z.finite_toSet.isClosed.isOpen_compl.nhdsWithin_eq hw'])

section BubbleTree

variable {Ks Kt : ℕ → ℝ × ℝ → M → ℝ} {J₀ : SmoothAlmostComplexStructure I M}
  {P : (ℕ → ℝ × ℝ) → (ℕ → ℝ) → ℝ × ℝ → Prop} {s₀ : ℕ → ℝ × ℝ} {ε₀ : ℕ → ℝ} {w₀ : ℝ × ℝ} {m : ℝ}

namespace BubbleTreeLevels

variable (T : BubbleTreeLevels ω Ks Kt J₀ e u P s₀ ε₀ w₀ m)

/-- **The reading of a point of the plane at a level.** For a level `i` of `T`, with composed
centres `cₙ = T.s i n + T.ε i n • T.s' i n` and composed scales `κₙ = T.ε i n * T.ε' i n`, the
point `y` read in the rescaled plane of the level at step `n`, `κₙ⁻¹ • (y - cₙ)`. -/
noncomputable def levelCoord (i : T.ι) (n : ℕ) (y : ℝ × ℝ) : ℝ × ℝ :=
  (T.ε i n * T.ε' i n)⁻¹ • (y - (T.s i n + T.ε i n • T.s' i n))

theorem levelCoord_def (i : T.ι) (n : ℕ) (y : ℝ × ℝ) :
    T.levelCoord i n y = (T.ε i n * T.ε' i n)⁻¹ • (y - (T.s i n + T.ε i n • T.s' i n)) :=
  (rfl)

/-- Along a subsequence `χ`, the reading at a level at step `n` is the reading of `T` at step
`χ n`. -/
@[simp]
theorem levelCoord_compStrictMono {χ : ℕ → ℕ} (hχ : StrictMono χ)
    (hP : ∀ ⦃s : ℕ → ℝ × ℝ⦄ ⦃ε : ℕ → ℝ⦄ ⦃w : ℝ × ℝ⦄, P s ε w → P (s ∘ χ) (ε ∘ χ) w)
    (i : T.ι) (n : ℕ) (y : ℝ × ℝ) :
    (T.compStrictMono hχ hP).levelCoord i n y = T.levelCoord i (χ n) y :=
  (rfl)

/-- **The reading at a child level.** If `j` is the child of `i`, and the composed scale of `i`
at step `n` is not zero, the reading of `y` at `j` is the reading at `i`, recentred at `T.s' j n`
and rescaled by `(T.ε' j n)⁻¹`. -/
theorem levelCoord_of_parent_eq_some {i j : T.ι} (h : T.parent j = Option.some i) {n : ℕ}
    (hn : T.ε i n * T.ε' i n ≠ 0) (y : ℝ × ℝ) :
    T.levelCoord j n y = (T.ε' j n)⁻¹ • (T.levelCoord i n y - T.s' j n) := by
  rw [levelCoord_def, levelCoord_def, T.s_eq_of_parent_eq_some h, T.ε_eq_of_parent_eq_some h]
  obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.1 hn
  match_scalars <;> field_simp

end BubbleTreeLevels

/-- **A level of a tree of spheres along moving points.** Let `T` be a tree of spheres of the
maps `uₙ`, with an inducing `e`, and `i` a level of `T` whose scales `T.ε i n` are eventually
nonzero, as they are for a converging root (`SymplecticGeometry.IsConvergentRoot.eventually_pos`).
If points `yₙ`, read at the level (`BubbleTreeLevels.levelCoord`), tend to `q`, and `q` is not a
bubbling point of the level, then `uₙ (yₙ)` tends to the sphere of the level at `q`, read in the
complex coordinate `Complex.equivRealProdCLM`. -/
theorem BubbleTreeSpheres.tendsto_apply_sphere
    (T : BubbleTreeSpheres ω Ks Kt J₀ e u P s₀ ε₀ w₀ m) (he : IsInducing e) (i : T.ι)
    (hε : ∀ᶠ n in atTop, T.ε i n ≠ 0) {y : ℕ → ℝ × ℝ} {q : ℝ × ℝ}
    (hy : Tendsto (fun n ↦ T.levelCoord i n (y n)) atTop (𝓝 q)) (hq : q ∉ T.Z i) :
    Tendsto (fun n ↦ u n (y n)) atTop (𝓝 (T.sphere i (equivRealProdCLM.symm q))) := by
  have hκ : ∀ᶠ n in atTop, T.ε i n * T.ε' i n ≠ 0 :=
    (hε.and ((T.isBubbleLevel i).tendsto_scale.eventually self_mem_nhdsWithin)).mono
      fun _ h ↦ mul_ne_zero h.1 (ne_of_gt h.2)
  simp only [BubbleTreeLevels.levelCoord_def] at hy
  simpa using ((T.isBubbleLevel i).tendsto_apply_add_smul he hy hq).congr' <| hκ.mono fun n h ↦ by
    rw [smul_smul, mul_inv_cancel₀ h, one_smul, add_sub_cancel]

end BubbleTree

end TauCeti.SmoothTwoForm

namespace SymplecticGeometry.Floer

/-- **The limit in one chart along moving points.** For a `ChartBubbleTreeLimit` `L` of maps
`u k`, with an inducing `e`, and points `y k → y` with `y` in the disc of radius `2` and not a
bubbling point, the values `u k (y k)` tend to the value of `w` at `y`. -/
theorem ChartBubbleTreeLimit.tendsto_apply {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {e : M → F} {u : ℕ → ℝ × ℝ → M}
    {J : SmoothAlmostComplexStructure I M} {δ η : ℝ} {w : ℂ → M} {ρ : ℝ}
    (L : ChartBubbleTreeLimit ω J e δ η u w ρ) (he : IsInducing e)
    {y : ℕ → ℝ × ℝ} {y' : ℝ × ℝ} (hy : Tendsto y atTop (𝓝 y'))
    (hy' : equivRealProdCLM.symm y' ∈ ball (0 : ℂ) 2) (hZ : y' ∉ L.Z) :
    Tendsto (fun k ↦ u k (y k)) atTop (𝓝 (w (equivRealProdCLM.symm y'))) :=
  L.tendstoLocallyC1On.tendsto_comp he
    ((isOpen_ball.preimage equivRealProdCLM.symm.continuous).sdiff L.Z.finite_toSet.isClosed)
    ⟨hy', hZ⟩ (L.contMDiffOn.continuousOn _ ⟨hy', hZ⟩) hy

end SymplecticGeometry.Floer

/-- **A limit off the translates of a finite set, along moving points.** Let continuous maps
`u ν` of the plane converge to `w` locally uniformly after a continuous `e`, off the integer
translates `Z + (0, k)` of a finite set `Z`, as the shifted cylinders of Floer trajectories do. If
points `y ν` tend to a point `y'` that is not such a translate, then `e (u ν (y ν))` tends to
`e (w y')`. -/
theorem TendstoLocallyUniformlyOn.tendsto_comp_apply_of_fract_snd_notMem {ι X Y : Type*}
    [TopologicalSpace X] [UniformSpace Y] {l : Filter ι} [l.NeBot] {e : X → Y}
    {u : ι → ℝ × ℝ → X} {w : ℝ × ℝ → X} {Z : Finset (ℝ × ℝ)}
    (hw : TendstoLocallyUniformlyOn (fun ν ↦ e ∘ u ν) (e ∘ w) l
      {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z})
    (hu : ∀ ν, Continuous (u ν)) (he : Continuous e) {y : ι → ℝ × ℝ} {y' : ℝ × ℝ}
    (hy : Tendsto y l (𝓝 y')) (hy' : (y'.1, Int.fract y'.2) ∉ Z) :
    Tendsto (fun ν ↦ e (u ν (y ν))) l (𝓝 (e (w y'))) := by
  have hy'' : y' ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} := hy'
  exact hw.tendsto_comp
    (hw.continuousOn (.of_forall fun ν ↦ (he.comp (hu ν)).continuousOn) _ hy'') hy''
    (by rwa [(isOpen_setOf_fract_snd_notMem Z).nhdsWithin_eq hy''])

end
