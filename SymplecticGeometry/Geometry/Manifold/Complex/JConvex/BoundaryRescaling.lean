/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiffMap
public import TauCeti.Geometry.Manifold.Complex.LeviForm
public import TauCeti.Geometry.Manifold.Morse.CriticalPoints
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Hypersurface
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Smoothing
import SymplecticGeometry.Geometry.Manifold.Complex.LeviForm
import SymplecticGeometry.Geometry.Manifold.MFDeriv.NormedSpace
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Regularity
import SymplecticGeometry.Geometry.Manifold.SmoothedMax
import SymplecticGeometry.Geometry.Symplectic.Weinstein.OfStein
import SymplecticGeometry.Topology.Order.Compact
import TauCeti.Geometry.Manifold.Morse.ScalarComposition

/-!
# A strictly plurisubharmonic function with a prescribed differential along a regular level

Let `φ` be a smooth function on a complex manifold, strictly plurisubharmonic near a compact
sublevel set `K = {φ ≤ v}` whose level `{φ = v}` contains no critical point, and let `w` be a
smooth positive function. We build a smooth function `ψ`, strictly plurisubharmonic near `K`,
with `{ψ ≤ 0} = K`, `{ψ = 0} = {φ = v}`, `dψ = w dφ` at the points of `{φ = v}`, and no
critical point in `K` other than those of `φ`
(`SymplecticGeometry.exists_isManifoldStrictlyPlurisubharmonicAt_mvfderiv_eq_smul`).
This is Lemma 19 of [Giroux2017], corrected as `ERRATA.md` records.

The construction. Put `F = w (φ - v)`. Its Levi form is positive on the complex tangencies of
`{φ = v}`, so by `SymplecticGeometry.exists_isManifoldStrictlyPlurisubharmonicAt_mul_one_add_mul`
(`JConvex/Hypersurface.lean`) there is `C > 0` for which `φ₂ = F (1 + C F)` is strictly
plurisubharmonic at the points of the level; there `dφ₂ = w dφ`. (Giroux takes
`(w + C (φ - v)) (φ - v)`; the variant used here has the same properties near the level and
reduces the Levi-form estimate to
`exists_isManifoldStrictlyPlurisubharmonicAt_comp_of_isCompact`, with `g t = t (1 + C t)`.)
Choose a collar `{v - δ ≤ φ ≤ v}` on which `φ₂` is strictly plurisubharmonic, `1 + C F > 0`,
and `φ₂` and `φ` increase along the Liouville field `X` of `φ`. Then `φ₂ ≤ 2 b < 0` on
`{φ = v - δ}` for some `b`, and `φ₃ = a (φ - v) + b` with `a = -b / (2 δ)` lies above `φ₂`
there and below it on `{φ = v}`. The function `ψ` is the smoothed maximum of `φ₂` and `φ₃` on
`{φ > v - δ}`, glued to `φ₃` below (`SymplecticGeometry.contMDiff_piecewise_smoothedMax`). Its
critical points in `K` are those of `φ₃`, since `dφ₂(X)` and `dφ₃(X)` are positive on the collar
(`SymplecticGeometry.mem_criticalPoints_or_of_mem_criticalPoints_piecewise_smoothedMax`).

## Main declarations

* `SymplecticGeometry.exists_isManifoldStrictlyPlurisubharmonicAt_mvfderiv_eq_smul`: the
  function `ψ` above.

## References

* [E. Giroux, *Remarks on Donaldson's symplectic submanifolds*][Giroux2017], Lemma 19.
* [K. Cieliebak, Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Chapter 3, smoothing of maxima of `J`-convex functions.
-/

public section

open Set Filter Topology
open scoped Manifold ContDiff

namespace SymplecticGeometry

open TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- **Rescaling a strictly plurisubharmonic function along a regular level.** Let `φ` be a smooth
function on a complex manifold, strictly plurisubharmonic on an open set `U` containing the
compact sublevel set `{φ ≤ v}`, with no critical point on `{φ = v}`, and let `w` be a smooth
positive function. Then there are a smooth `ψ` and an open set `U' ⊇ {φ ≤ v}` on which `ψ` is
strictly plurisubharmonic, such that `{ψ ≤ 0} = {φ ≤ v}`, `{ψ = 0} = {φ = v}`,
`dψ = w dφ` at the points of `{φ = v}`, and every critical point of `ψ` in `{φ ≤ v}` is a
critical point of `φ`. This is [Giroux2017], Lemma 19, corrected. -/
theorem exists_isManifoldStrictlyPlurisubharmonicAt_mvfderiv_eq_smul
    {φ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯} {v : ℝ} (hK : IsCompact (φ ⁻¹' Iic v))
    {U : Set M} (hU : IsOpen U) (hKU : φ ⁻¹' Iic v ⊆ U)
    (hφ : ∀ x ∈ U, IsManifoldStrictlyPlurisubharmonicAt E φ x)
    (hv : ∀ x, φ x = v → x ∉ criticalPoints 𝓘(ℝ, E) φ)
    {w : C^∞⟮𝓘(ℝ, E), M; ℝ⟯} (hw : ∀ x, 0 < w x) :
    ∃ (ψ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (U' : Set M), IsOpen U' ∧ φ ⁻¹' Iic v ⊆ U' ∧
      (∀ x ∈ U', IsManifoldStrictlyPlurisubharmonicAt E ψ x) ∧
      (∀ x, ψ x ≤ 0 ↔ φ x ≤ v) ∧ (∀ x, ψ x = 0 ↔ φ x = v) ∧
      (∀ x, φ x = v → mvfderiv 𝓘(ℝ, E) ψ x = w x • mvfderiv 𝓘(ℝ, E) φ x) ∧
      criticalPoints 𝓘(ℝ, E) ψ ∩ φ ⁻¹' Iic v ⊆ criticalPoints 𝓘(ℝ, E) φ := by
  classical
  have : IsManifold 𝓘(ℝ, E) ∞ M := IsManifold.restrictScalars ℝ ‹_›
  have : IsManifold 𝓘(ℝ, E) 1 M := .of_le (n := ∞) (by simp)
  have hφs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ φ := φ.contMDiff
  have hws : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ w := w.contMDiff
  have hmd {f : M → ℝ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f) : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ) f :=
    hf.mdifferentiable (by simp)
  -- The level `L₀ = {φ = v}` is compact.
  have hL₀ : IsCompact (φ ⁻¹' {v}) :=
    hK.of_isClosed_subset (isClosed_singleton.preimage hφs.continuous) fun x hx ↦ le_of_eq hx
  -- `F = w (φ - v)`, and its differential along the level.
  set F : M → ℝ := fun y ↦ w y * (φ y - v)
  have hφv : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ fun y ↦ φ y - v := hφs.sub contMDiff_const
  have hFs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ F := hws.mul hφv
  have hF0 {x : M} (hx : φ x = v) : F x = 0 := by simp [F, hx]
  have hdF {x : M} (hx : φ x = v) (u : TangentSpace 𝓘(ℝ, E) x) :
      mvfderiv 𝓘(ℝ, E) F x u = w x * mvfderiv 𝓘(ℝ, E) φ x u := by
    rw [mvfderiv_fun_mul_apply' (hmd hws x) (hmd hφv x), mvfderiv_sub_const, hx]
    ring
  -- `F` has positive Levi form on the complex tangencies of its level at the points of `L₀`, so
  -- `φ₂ = F (1 + C F)` is strictly plurisubharmonic there for some `C > 0`.
  have hFL : ∀ x ∈ φ ⁻¹' {v}, IsManifoldLeviPosLevelAt E F x := fun x hx ↦
    (isManifoldLeviPosLevelAt_mul_iff_of_eq_zero (a := w) (f := fun y ↦ φ y - v)
      ((hφv x).of_le (by simp)) ((hws x).of_le (by simp)) (by simp [show φ x = v from hx])
      (hw x)).2 ((isManifoldLeviPosLevelAt_sub_const_iff v).2
        (hφ x (hKU (le_of_eq hx))).isManifoldLeviPosLevelAt)
  obtain ⟨C, hCpos, hφ₂L⟩ := exists_isManifoldStrictlyPlurisubharmonicAt_mul_one_add_mul hL₀
    (fun x _ ↦ (hFs x).of_le (by simp)) (fun x hx ↦ hF0 hx) hFL
  set φ₂ : M → ℝ := fun y ↦ F y * (1 + C * F y) with hφ₂
  have hφ₂s : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ φ₂ :=
    hFs.mul (contMDiff_const.add (contMDiff_const.mul hFs))
  have hdφ₂ {x : M} (hx : φ x = v) (u : TangentSpace 𝓘(ℝ, E) x) :
      mvfderiv 𝓘(ℝ, E) φ₂ x u = w x * mvfderiv 𝓘(ℝ, E) φ x u := by
    have h1 : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ) fun y ↦ 1 + C * F y :=
      hmd (contMDiff_const.add (contMDiff_const.mul hFs))
    rw [hφ₂, mvfderiv_fun_mul_apply' (hmd hFs x) (h1 x), hF0 hx, hdF hx]
    ring
  -- The Liouville field `X` of `φ`, along which `φ` increases off its critical points.
  set X := dCLiouvilleField φ
  have hXc {f : M → ℝ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f) {x : M} (hx : x ∈ U) :
      ContinuousAt (fun y ↦ mvfderiv 𝓘(ℝ, E) f y (X y)) x :=
    ContMDiffAt.continuousAt_mvfderiv_apply (g := id) (hf x)
      ((contMDiffAt_dCLiouvilleField
        (isInvertible_flat_mextDerivₗ_covectorComplexStructure (hφ x hx))).of_le (by simp))
      (by simp)
  -- The open set `O` of the points of `U` at which the collar's conditions hold.
  set O : Set M := {x | x ∈ U ∧ IsManifoldStrictlyPlurisubharmonicAt E φ₂ x ∧
    0 < 1 + C * F x ∧ 0 < mvfderiv 𝓘(ℝ, E) φ₂ x (X x) ∧ 0 < mvfderiv 𝓘(ℝ, E) φ x (X x)}
  have hOo : IsOpen O := by
    refine isOpen_iff_mem_nhds.2 fun x ⟨hxU, h1, h2, h3, h4⟩ ↦ ?_
    filter_upwards [hU.mem_nhds hxU,
      (isOpen_setOf_isManifoldStrictlyPlurisubharmonicAt (hφ₂s.of_le (by simp))).mem_nhds h1,
      continuousAt_const.eventually_lt
        (continuous_const.add (continuous_const.mul hFs.continuous)).continuousAt h2,
      continuousAt_const.eventually_lt (hXc hφ₂s hxU) h3,
      continuousAt_const.eventually_lt (hXc hφs hxU) h4] with y h0 h1 h2 h3 h4
    exact ⟨h0, h1, h2, h3, h4⟩
  have hL₀O {x : M} (hx : φ x = v) : x ∈ O := by
    have hxU := hKU (le_of_eq hx)
    have hX0 : X x ≠ 0 := fun h ↦ hv x hx (mem_criticalPoints.2
      (mvfderiv_eq_zero_of_dCLiouvilleField_eq_zero
        (isInvertible_flat_mextDerivₗ_covectorComplexStructure (hφ x hxU)) h))
    have hpos := mvfderiv_dCLiouvilleField_pos (hφ x hxU) hX0
    refine ⟨hxU, hφ₂L x hx, by simp [hF0 hx], ?_, hpos⟩
    rw [hdφ₂ hx]
    exact mul_pos (hw x) hpos
  -- A collar `{v - δ ≤ φ ≤ v}` inside `O`.
  obtain ⟨β, hβ, hβK⟩ := hK.exists_pos_forall_le_abs_sub_of_mem_nhdsSet
    hφs.continuous.continuousOn continuousOn_const (hOo.mem_nhdsSet.2 fun x hx ↦ hL₀O hx.2)
  set δ : ℝ := β / 2 with hδ
  have hδpos : 0 < δ := by positivity
  have hcollar {y : M} (h1 : v - δ ≤ φ y) (h2 : φ y ≤ v) : y ∈ O := by
    by_contra hyO
    have := hβK y ⟨h2, hyO⟩
    rw [abs_of_nonpos (by linarith)] at this
    linarith
  -- `φ₂ ≤ 2 b < 0` on `{φ = v - δ}`.
  have hφ₂neg {y : M} (h1 : v - δ ≤ φ y) (h2 : φ y < v) : φ₂ y < 0 := by
    have hFy : F y < 0 := mul_neg_of_pos_of_neg (hw y) (by linarith)
    exact mul_neg_of_neg_of_pos hFy (hcollar h1 h2.le).2.2.1
  obtain ⟨η, hη, hηS⟩ := IsCompact.exists_pos_forall_add_le_of_forall_lt
    (hK.of_isClosed_subset (isClosed_singleton.preimage hφs.continuous)
      (fun y (hy : φ y = v - δ) ↦ show φ y ≤ v by linarith))
    hφ₂s.continuous.continuousOn continuousOn_const
    fun y (hy : φ y = v - δ) ↦ hφ₂neg hy.ge (by linarith)
  set b : ℝ := -η / 2 with hb
  have hbneg : b < 0 := by linarith
  set a : ℝ := -b / (2 * δ) with ha
  have hapos : 0 < a := div_pos (by linarith) (by positivity)
  have haδ : a * δ = -b / 2 := by rw [ha]; field_simp
  -- `φ₃ = g₃ ∘ φ` for the affine `g₃ t = a (t - v) + b`, of slope `a > 0`.
  set g₃ : ℝ → ℝ := fun t ↦ a * (t - v) + b
  have hg₃d (t : ℝ) : HasDerivAt g₃ a t := by
    convert (((hasDerivAt_id' t).sub_const v).const_mul a).add_const b using 1
    ring
  set φ₃ : M → ℝ := g₃ ∘ φ with hφ₃
  have hφ₃y (y : M) : φ₃ y = a * (φ y - v) + b := by rw [hφ₃, Function.comp_apply]
  have hφ₃s : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ φ₃ :=
    (contDiff_const.mul (contDiff_id.sub contDiff_const)).add contDiff_const
      |>.comp_contMDiff hφs
  have hdφ₃ (y : M) : mvfderiv 𝓘(ℝ, E) φ₃ y = a • mvfderiv 𝓘(ℝ, E) φ y := by
    rw [hφ₃, mvfderiv_scalar_comp (hmd hφs y) (hg₃d _).differentiableAt, (hg₃d _).deriv]
  set ε : ℝ := -b / 4 with hε
  have hεpos : 0 < ε := by linarith
  -- The domain `D' = {φ > v - δ}` of the smoothed maximum, and its frontier.
  set D' : Set M := φ ⁻¹' Ioi (v - δ)
  have hD'o : IsOpen D' := isOpen_Ioi.preimage hφs.continuous
  have hfr : ∀ y ∈ frontier D', φ₂ y + ε < φ₃ y := fun y hy ↦ by
    have hy' : φ y = v - δ := by
      simpa using hφs.continuous.frontier_preimage_subset (Ioi (v - δ)) hy
    have h2 := hηS y hy'
    have h3 : φ₃ y = a * (-δ) + b := by rw [hφ₃y, hy']; ring
    rw [h3]
    nlinarith
  set ψf : M → ℝ := D'.piecewise (fun y ↦ smoothedMax ε (φ₂ y) (φ₃ y)) φ₃ with hψf
  have hψs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ ψf :=
    contMDiff_piecewise_smoothedMax hεpos isOpen_univ hD'o (subset_univ _) hφ₂s.contMDiffOn
      hφ₃s hfr
  have hψD' {y : M} (hy : y ∈ D') : ψf =ᶠ[𝓝 y] fun y ↦ smoothedMax ε (φ₂ y) (φ₃ y) :=
    (piecewise_eqOn _ _ _).eventuallyEq_of_mem (hD'o.mem_nhds hy)
  have hψD'c {y : M} (hy : y ∉ D') : ψf =ᶠ[𝓝 y] φ₃ :=
    piecewise_smoothedMax_eventuallyEq_right hεpos (fun z _ ↦ hφ₂s.continuous.continuousAt)
      (fun z _ ↦ hφ₃s.continuous.continuousAt) hfr hy
  -- The sign of `ψ`.
  have hlev {y : M} (hy : φ y = v) : φ₃ y + ε ≤ φ₂ y := by
    simp only [hφ₃y, hφ₂, hF0 hy, hy]
    linarith
  have hpos {y : M} (hy : v < φ y) : 0 < ψf y := by
    have hyD : y ∈ D' := show v - δ < φ y by linarith
    rw [hψf, piecewise_eq_of_mem _ _ _ hyD]
    have hFy : 0 < F y := mul_pos (hw y) (by linarith)
    exact (mul_pos hFy (by positivity)).trans_le (le_smoothedMax_left hεpos _ _)
  have hzero {y : M} (hy : φ y = v) : ψf y = 0 := by
    have hyD : y ∈ D' := show v - δ < φ y by linarith
    rw [hψf, piecewise_eq_of_mem _ _ _ hyD, smoothedMax_eq_left hεpos (hlev hy)]
    simp [hφ₂, hF0 hy]
  have hneg {y : M} (hy : φ y < v) : ψf y < 0 := by
    have h3 : φ₃ y < b := by
      have := mul_neg_of_pos_of_neg hapos (show φ y - v < 0 by linarith)
      rw [hφ₃y]
      linarith
    by_cases hyD : y ∈ D'
    · rw [hψf, piecewise_eq_of_mem _ _ _ hyD]
      have h2 := hφ₂neg (show v - δ ≤ φ y from le_of_lt hyD) hy
      by_cases h : φ₃ y + ε ≤ φ₂ y
      · rw [smoothedMax_eq_left hεpos h]
        exact h2
      · have := smoothedMax_le_max_add hεpos (φ₂ y) (φ₃ y)
        have hmax : max (φ₂ y) (φ₃ y) < b + ε := max_lt (by linarith) (by linarith)
        linarith
    · rw [hψf, piecewise_eq_of_notMem _ _ _ hyD]
      linarith
  -- Strict plurisubharmonicity on `K`.
  have hφ₃psh {y : M} (hy : y ∈ U) : IsManifoldStrictlyPlurisubharmonicAt E φ₃ y := by
    convert (hφ y hy).const_mul_add (b - a * v) hapos using 2 with z
    rw [hφ₃y]
    ring
  have hψK {y : M} (hy : φ y ≤ v) : IsManifoldStrictlyPlurisubharmonicAt E ψf y := by
    by_cases hyD : y ∈ D'
    · have hyO := hcollar (le_of_lt hyD) hy
      exact (hyO.2.1.smoothedMax hεpos.le (hφ₃psh hyO.1) ((hφ₂s y).of_le (by simp))
        ((hφ₃s y).of_le (by simp))).congr_of_eventuallyEq (hψD' hyD)
    · exact (hφ₃psh (hKU hy)).congr_of_eventuallyEq (hψD'c hyD)
  refine ⟨⟨ψf, hψs⟩, {y | IsManifoldStrictlyPlurisubharmonicAt E ψf y},
    isOpen_setOf_isManifoldStrictlyPlurisubharmonicAt (hψs.of_le (by simp)),
    fun y hy ↦ hψK hy, fun y hy ↦ hy, fun y ↦ ?_, fun y ↦ ?_, fun y hy ↦ ?_, ?_⟩
  · rw [ContMDiffMap.coeFn_mk]
    rcases lt_trichotomy (φ y) v with h | h | h
    · exact ⟨fun _ ↦ h.le, fun _ ↦ (hneg h).le⟩
    · exact ⟨fun _ ↦ h.le, fun _ ↦ (hzero h).le⟩
    · exact ⟨fun h' ↦ absurd h' (not_le.2 (hpos h)), fun h' ↦ absurd h' (not_le.2 h)⟩
  · rw [ContMDiffMap.coeFn_mk]
    rcases lt_trichotomy (φ y) v with h | h | h
    · exact ⟨fun h' ↦ absurd h' (hneg h).ne, fun h' ↦ absurd h' h.ne⟩
    · exact ⟨fun _ ↦ h, fun _ ↦ hzero h⟩
    · exact ⟨fun h' ↦ absurd h' (hpos h).ne', fun h' ↦ absurd h' h.ne'⟩
  · rw [ContMDiffMap.coeFn_mk]
    have hyD : y ∈ D' := show v - δ < φ y by linarith
    rw [(hψD' hyD).mvfderiv_eq, mvfderiv_smoothedMax_eq_left hεpos (hmd hφ₂s y) (hmd hφ₃s y)
      (hlev hy)]
    ext u
    rw [hdφ₂ hy, smul_apply, smul_eq_mul]
  · rintro y ⟨hyc, hy⟩
    have hy : φ y ≤ v := hy
    have hcrit₃ (h : y ∈ criticalPoints 𝓘(ℝ, E) φ₃) : y ∈ criticalPoints 𝓘(ℝ, E) φ :=
      (mem_criticalPoints_scalar_comp_iff (hmd hφs y) ((hg₃d _).deriv.trans_ne hapos.ne')).1 h
    rcases mem_criticalPoints_or_of_mem_criticalPoints_piecewise_smoothedMax hεpos isOpen_univ
      hD'o (subset_univ _) (hmd hφ₂s).mdifferentiableOn (hmd hφ₃s) hfr hyc with
      ⟨-, -, h⟩ | ⟨hyD, ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, μ, hμ, h⟩⟩
    · exact hcrit₃ h
    · have hyO := hcollar (le_of_lt hyD) hy
      have := hyO.2.2.2.1
      rw [mem_criticalPoints.1 h] at this
      exact absurd this (lt_irrefl _)
    · exact hcrit₃ h
    · have hyO := hcollar (le_of_lt hyD) hy
      have h' := congr($h (X y))
      rw [hdφ₃] at h'
      simp only [smul_apply, smul_eq_mul, neg_mul] at h'
      nlinarith [hyO.2.2.2.1, hyO.2.2.2.2]

end SymplecticGeometry

end
