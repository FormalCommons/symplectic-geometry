/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.ContMDiff.Curve
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Disc
import SymplecticGeometry.Analysis.Complex.Circle
import SymplecticGeometry.Geometry.Manifold.ContMDiff.Arg
import SymplecticGeometry.Geometry.Manifold.ContMDiff.ExtendOverDisc
import SymplecticGeometry.Topology.Homotopy.Path
import SymplecticGeometry.Topology.Path

/-!
# Loops that bound smooth discs

A loop `γ : ℝ → B` in a manifold *bounds a smooth disc* (`SymplecticGeometry.BoundsSmoothDisc IB γ`)
when it is the boundary `t ↦ w (exp (2πit))` of a map `w` of the plane that is smooth on the
closed unit disc. Such a loop is smooth and `1`-periodic, and it is the boundary of a smooth disc
in the sense of Tau Ceti (`TauCeti.IsSmoothDisc`): `D (s, t) = w ((1 - φ s) + φ s · exp (2πit))`,
for a smooth profile `φ` from `0` to `1`. Conversely, each loop `t ↦ D (s, t)` of a smooth disc
`D` bounds a smooth disc, namely `z ↦ D (s · ψ ‖z‖, arg z / 2π)`, where `ψ` vanishes near `0` and
is `1` at `1`: the map is constant near the origin, where the polar angle is not smooth, and away
from it smooth by `ContMDiff.contMDiffAt_comp_prodMk_arg`.

In a Hausdorff boundaryless manifold modelled on a finite-dimensional real space, a smooth
`1`-periodic loop bounds a smooth disc as soon as it is null-homotopic. The map
`z ↦ γ (arg z / 2π)` is smooth away from the origin (`ContMDiff.contMDiffAt_comp_arg`), and
agrees with `γ` on the unit circle. Its loop on the unit circle being null-homotopic, the smooth
extension over the disc (`ContMDiffOn.exists_contMDiffOn_ball_eq_of_nullhomotopic`) gives a map
smooth on the disc of radius `2` that still agrees with `γ` on the unit circle.

For the homotopy invariance of a function `f` on smooth loops that is additive and vanishes on
loops bounding discs, let `γ₃` be `γ₂` run backwards. A loop homotopic to `γ₂`, followed by `γ₃`,
is null-homotopic, so it bounds a smooth disc and `f` vanishes on it; by additivity,
`f γ₁ + f γ₃ = 0 = f γ₂ + f γ₃`. The homomorphism on the fundamental group sends a class to the
value of `f` on a smooth representative (`FundamentalGroup.exists_contMDiff_periodic_rep`), which
does not depend on the representative by the homotopy invariance, and is multiplicative by
additivity, since the loop concatenation agrees on `[0, 1]` with `Path.collaredTrans`.

## Main definitions

* `SymplecticGeometry.BoundsSmoothDisc IB γ`: the loop `γ` bounds a smooth disc.
* `SymplecticGeometry.BoundsSmoothDisc.path`: such a loop, as a based loop `Path (γ 0) (γ 0)`.
* `SymplecticGeometry.smoothLoopHom`: a function `f` on smooth `1`-periodic loops at `x`, with
  values in an additive commutative group, that is additive under `SymplecticGeometry.loopConcat`
  and vanishes on loops that bound a smooth disc, as a homomorphism on the fundamental group at
  `x`, with `SymplecticGeometry.smoothLoopHom_apply`, its value on the class of a smooth loop.

## Main results

* `SymplecticGeometry.BoundsSmoothDisc.exists_isSmoothDisc`: a loop that bounds a smooth disc is
  the boundary of a smooth disc in the sense of Tau Ceti.
* `SymplecticGeometry.BoundsSmoothDisc.of_isSmoothDisc_slice`: every loop `t ↦ D (s, t)` of a
  smooth disc `D` bounds a smooth disc.
* `SymplecticGeometry.boundsSmoothDisc_of_nullhomotopic`: a smooth loop given by a null-homotopic
  map from the circle bounds a smooth disc.
* `SymplecticGeometry.boundsSmoothDisc_of_homotopic_refl`: a smooth `1`-periodic loop whose based
  loop on `[0, 1]` is homotopic to the constant loop bounds a smooth disc.
* `SymplecticGeometry.smoothLoop_eq_of_homotopic`: a function `f` as above takes the same value on
  loops that are homotopic as based loops.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., GTM 218, Springer, 2013, Theorem 6.26
  (the relative Whitney approximation theorem, behind the smooth extension).
-/

public section

open Complex Function
open scoped Manifold ContDiff Real unitInterval

namespace SymplecticGeometry

section Disc

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]

variable (IB) in
/-- A loop `γ : ℝ → B` *bounds a smooth disc* when some map `w` of the complex plane to `B`,
smooth on the closed unit disc, has `w (exp (2πit)) = γ t` for every `t`. -/
def BoundsSmoothDisc (γ : ℝ → B) : Prop :=
  ∃ w : ℂ → B, ContMDiffOn 𝓘(ℝ, ℂ) IB ∞ w (Metric.closedBall 0 1) ∧
    ∀ t : ℝ, w (Circle.exp (2 * π * t)) = γ t

theorem boundsSmoothDisc_def (γ : ℝ → B) :
    BoundsSmoothDisc IB γ ↔ ∃ w : ℂ → B, ContMDiffOn 𝓘(ℝ, ℂ) IB ∞ w (Metric.closedBall 0 1) ∧
      ∀ t : ℝ, w (Circle.exp (2 * π * t)) = γ t :=
  Iff.rfl

/-- A constant loop bounds a smooth disc. -/
theorem boundsSmoothDisc_const (b : B) : BoundsSmoothDisc IB fun _ : ℝ ↦ b :=
  ⟨fun _ ↦ b, contMDiffOn_const, fun _ ↦ rfl⟩

namespace BoundsSmoothDisc

variable {γ : ℝ → B}

/-- A loop that bounds a smooth disc is `1`-periodic. -/
theorem periodic (h : BoundsSmoothDisc IB γ) : Periodic γ 1 := by
  obtain ⟨w, -, hw⟩ := h
  intro t
  rw [← hw, ← hw, mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi, mul_one]

/-- A loop that bounds a smooth disc ends where it starts. -/
theorem apply_one (h : BoundsSmoothDisc IB γ) : γ 1 = γ 0 := by
  simpa using h.periodic 0

/-- A loop that bounds a smooth disc is smooth. -/
theorem contMDiff (h : BoundsSmoothDisc IB γ) : ContMDiff 𝓘(ℝ, ℝ) IB ∞ γ := by
  obtain ⟨w, hw, hγ⟩ := h
  have hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun t : ℝ ↦ (Circle.exp (2 * π * t) : ℂ) :=
    (Circle.contDiff_coe_exp.comp (contDiff_const.mul contDiff_id)).contMDiff
  refine (hw.comp_contMDiff hc fun t ↦ ?_).congr fun t ↦ (hγ t).symm
  rw [mem_closedBall_zero_iff, Circle.norm_coe]

/-- A loop that bounds a smooth disc is continuous. -/
theorem continuous (h : BoundsSmoothDisc IB γ) : Continuous γ :=
  h.contMDiff.continuous

/-- A loop `γ` that bounds a smooth disc, as a loop based at `γ 0` parametrized by the unit
interval. -/
def path (h : BoundsSmoothDisc IB γ) : Path (γ 0) (γ 0) :=
  Path.ofLine h.continuous.continuousOn rfl h.apply_one

@[simp]
theorem path_apply (h : BoundsSmoothDisc IB γ) (t : unitInterval) : h.path t = γ t :=
  Path.ofLine_apply _ _ _ t

/-- **A loop that bounds a smooth disc bounds a disc of Tau Ceti.** If `γ` is the boundary of a
map `w` smooth on the closed unit disc, then `(s, t) ↦ w ((1 - φ s) + φ s · exp (2πit))`, for a
smooth profile `φ` from `0` to `1`, is a smooth disc bounding `γ` with centre `γ 0`. -/
theorem exists_isSmoothDisc (h : BoundsSmoothDisc IB γ) :
    ∃ D : ℝ × ℝ → B, TauCeti.IsSmoothDisc IB h.path D := by
  obtain ⟨w, hw, hγ⟩ := id h
  set φ := Real.smoothTransition
  let c : ℝ × ℝ → ℂ := fun z ↦ (1 - φ z.1 : ℝ) + (φ z.1 : ℝ) * Circle.exp (2 * π * z.2)
  have hc : ContDiff ℝ ∞ c := by
    have hφ : ContDiff ℝ ∞ φ := Real.smoothTransition.contDiff (n := ⊤)
    have hof : ContDiff ℝ ∞ fun t : ℝ ↦ (t : ℂ) := ofRealCLM.contDiff
    exact (hof.comp (contDiff_const.sub (hφ.comp contDiff_fst))).add
      ((hof.comp (hφ.comp contDiff_fst)).mul
        (Circle.contDiff_coe_exp.comp (contDiff_const.mul contDiff_snd)))
  have hcmem (z : ℝ × ℝ) : c z ∈ Metric.closedBall (0 : ℂ) 1 := by
    have h0 := Real.smoothTransition.nonneg z.1
    have h1 := Real.smoothTransition.le_one z.1
    rw [mem_closedBall_zero_iff]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (sub_nonneg.2 h1), Real.norm_of_nonneg h0, sub_add_cancel]
  have hc_one (t : ℝ) : c (1, t) = Circle.exp (2 * π * t) := by
    simp [c, φ]
  have hw1 : w 1 = γ 0 := by simpa using hγ 0
  refine ⟨w ∘ c, ⟨hw.comp_contMDiff hc.contMDiff hcmem, fun z ↦ ?_, fun t ↦ ?_, fun t ↦ ?_,
    fun s ↦ ?_⟩⟩
  · simp only [comp_apply, c]
    rw [mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi, mul_one]
  · simp [c, φ, hw1]
  · simp only [comp_apply, hc_one, hγ, path_apply]
  · simp [c, hw1]

/-- **The slices of a smooth disc bound smooth discs.** For a smooth disc `D` and every `s`, the
loop `t ↦ D (s, t)` bounds a smooth disc: `z ↦ D (s · ψ ‖z‖, arg z / 2π)`, with `ψ` vanishing
near `0` and equal to `1` at `1`. -/
theorem of_isSmoothDisc_slice {x : B} {γ' : Path x x} {D : ℝ × ℝ → B}
    (hD : TauCeti.IsSmoothDisc IB γ' D) (s : ℝ) : BoundsSmoothDisc IB fun t ↦ D (s, t) := by
  set ψ : ℝ → ℝ := fun r ↦ Real.smoothTransition (2 * r - 1)
  have hψ : ContDiff ℝ ∞ ψ := Real.smoothTransition.contDiff.comp (by fun_prop)
  refine ⟨fun z ↦ D (s * ψ ‖z‖, arg z / (2 * π)),
    fun z _ ↦ (?_ : ContMDiffAt 𝓘(ℝ, ℂ) IB ∞ _ z).contMDiffWithinAt, fun t ↦ ?_⟩
  · rcases lt_or_ge ‖z‖ (1 / 2) with hz | hz
    · -- Near the origin, the map is the centre of the disc.
      refine (contMDiffAt_const (c := x)).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hz] with y hy
      have : ψ ‖y‖ = 0 := Real.smoothTransition.zero_of_nonpos (by simp at hy; linarith)
      simp only [this, mul_zero]
      exact hD.apply_zero_eq _
    · have hz0 : z ≠ 0 := by rintro rfl; norm_num at hz
      have hr : ContDiffAt ℝ ∞ (fun y : ℂ ↦ s * ψ ‖y‖) z :=
        contDiffAt_const.mul (hψ.contDiffAt.comp z (contDiffAt_norm ℝ hz0))
      -- The disc, as a function of the radius and the angle `2πt`, is `2π`-periodic in the angle.
      exact ContMDiff.contMDiffAt_comp_prodMk_arg (G := fun q : ℝ × ℝ ↦ D (q.1, q.2 / (2 * π)))
        (hD.contMDiff.comp (contDiff_fst.prodMk (contDiff_snd.div_const _)).contMDiff)
        (fun r a ↦ by
          simpa only [one_mul] using
            Function.Periodic.div_const (f := fun t ↦ D (r, t))
              (fun t ↦ hD.apply_add_one (r, t)) (2 * π) a)
        hr hz0
  · have : ψ 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
    simp only [Circle.norm_coe, this, mul_one]
    exact Periodic.apply_arg_circleExp_div (g := fun t ↦ D (s, t))
      (fun t ↦ hD.apply_add_one (s, t)) t

end BoundsSmoothDisc

/-- Each loop `t ↦ Δ (s, t)` of a smooth disc `Δ` is smooth. -/
theorem _root_.TauCeti.IsSmoothDisc.contMDiff_slice {x : B} {γ : Path x x} {Δ : ℝ × ℝ → B}
    (hΔ : TauCeti.IsSmoothDisc IB γ Δ) (s : ℝ) : ContMDiff 𝓘(ℝ, ℝ) IB ∞ fun t ↦ Δ (s, t) :=
  hΔ.contMDiff.comp (contDiff_prodMk_right _).contMDiff

end Disc

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} [IB.Boundaryless]
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B] [T2Space B]

/-- A smooth loop `γ : ℝ → B` bounds a smooth disc if a null-homotopic map `c` from the circle
has `c (exp (2πit)) = γ t` for every `t` (which makes `γ` `1`-periodic). -/
theorem boundsSmoothDisc_of_nullhomotopic {γ : ℝ → B} (hγ : ContMDiff 𝓘(ℝ, ℝ) IB ∞ γ)
    (c : C(Circle, B)) (hc : ∀ t : ℝ, c (Circle.exp (2 * π * t)) = γ t)
    (h : c.Nullhomotopic) : BoundsSmoothDisc IB γ := by
  have hper : Periodic γ 1 := fun t ↦ by
    rw [← hc, ← hc, mul_add, mul_one, Circle.periodic_exp]
  -- `γ` as a function of the angle `2πt` is `2π`-periodic.
  have hper' : Periodic (fun a ↦ γ (a / (2 * π))) (2 * π) := by
    simpa only [one_mul] using hper.div_const (2 * π)
  have hγ' : ContMDiff 𝓘(ℝ, ℝ) IB ∞ fun a ↦ γ (a / (2 * π)) :=
    hγ.comp (contDiff_id.div_const _).contMDiff
  have harg := hper.apply_arg_circleExp_div
  set f : ℂ → B := fun z ↦ γ (arg z / (2 * π))
  have hf : ContMDiffOn 𝓘(ℝ, ℂ) IB ∞ f (annulus ℂ 0 2) := fun z hz ↦
    (hγ'.contMDiffAt_comp_arg hper' (ne_zero_of_mem_annulus le_rfl hz)).contMDiffWithinAt
  have hcf (ζ : Circle) : c ζ = f ζ := by
    obtain ⟨t, rfl⟩ := Circle.exp_surjective ζ
    rw [show t = 2 * π * (t / (2 * π)) by field_simp, hc, ← harg]
  obtain ⟨g, hg, hgf⟩ := hf.exists_contMDiffOn_ball_eq_of_nullhomotopic (n := ⊤) le_rfl
    (a' := 1 / 2) (by norm_num) (by norm_num) (by norm_num) c hcf h
  refine (boundsSmoothDisc_def γ).2
    ⟨g, hg.mono (Metric.closedBall_subset_ball (by norm_num)), fun t ↦ ?_⟩
  have hn : ‖(Circle.exp (2 * π * t) : ℂ)‖ = 1 := Circle.norm_coe _
  rw [hgf _ (by rw [hn]; norm_num) (by rw [hn]; norm_num), ← harg]

/-- A smooth `1`-periodic loop `γ` bounds a smooth disc if its based loop `p` on `[0, 1]`,
`p t = γ t`, is homotopic with fixed ends to the constant loop. -/
theorem boundsSmoothDisc_of_homotopic_refl {γ : ℝ → B} (hγ : ContMDiff 𝓘(ℝ, ℝ) IB ∞ γ)
    (hper : Periodic γ 1) (p : Path (γ 0) (γ 0)) (hp : ∀ t : I, p t = γ t)
    (h : p.Homotopic (Path.refl (γ 0))) : BoundsSmoothDisc IB γ := by
  refine boundsSmoothDisc_of_nullhomotopic hγ p.toCircle (fun t ↦ ?_)
    h.nullhomotopic_toCircle
  -- Both sides only depend on the fractional part `u` of `t`.
  set u : I := ⟨Int.fract t, Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  have ht : t = (u : ℝ) + ⌊t⌋ * 1 := by simp [u]
  have hexp : Circle.exp (2 * π * t) = Circle.exp (2 * π * u) := by
    rw [ht, mul_add, mul_one, mul_comm (2 * π) (⌊t⌋ : ℝ), Circle.periodic_exp.int_mul]
  rw [hexp, Path.toCircle_exp, hp, ht, hper.int_mul]

section LoopHom

open FundamentalGroup (exists_contMDiff_periodic_rep)

variable {G : Type*} [AddCommGroup G] {x : B}
  (f : ∀ γ : ℝ → B, ContMDiff 𝓘(ℝ, ℝ) IB ∞ γ → Periodic γ 1 → G)
  (hadd : ∀ ⦃γ₁ γ₂ : ℝ → B⦄ (hγ₁ : ContMDiff 𝓘(ℝ, ℝ) IB ∞ γ₁) (hγ₁p : Periodic γ₁ 1)
    (hγ₂ : ContMDiff 𝓘(ℝ, ℝ) IB ∞ γ₂) (hγ₂p : Periodic γ₂ 1)
    (hc : ContMDiff 𝓘(ℝ, ℝ) IB ∞ (loopConcat γ₁ γ₂)), γ₁ 0 = x → γ₂ 0 = x →
      f (loopConcat γ₁ γ₂) hc (loopConcat_periodic γ₁ γ₂) = f γ₁ hγ₁ hγ₁p + f γ₂ hγ₂ hγ₂p)
  (hdisc : ∀ ⦃γ : ℝ → B⦄ (hγ : ContMDiff 𝓘(ℝ, ℝ) IB ∞ γ) (hγp : Periodic γ 1), γ 0 = x →
    BoundsSmoothDisc IB γ → f γ hγ hγp = 0)

include hadd hdisc in
/-- **Homotopy invariance from additivity and vanishing on discs.** Let `f` be a function, with
values in an additive commutative group, on smooth `1`-periodic loops at `x` that is additive
under `loopConcat` and vanishes on loops that bound a smooth disc. Let `γ₁` and `γ₂` be smooth
`1`-periodic loops whose restrictions `p₁` and `p₂` to `[0, 1]` are loops at `x` that are
homotopic relative to their endpoints. Then `f γ₁ = f γ₂`. -/
theorem smoothLoop_eq_of_homotopic {γ₁ γ₂ : ℝ → B} (hγ₁ : ContMDiff 𝓘(ℝ, ℝ) IB ∞ γ₁)
    (hγ₂ : ContMDiff 𝓘(ℝ, ℝ) IB ∞ γ₂) (hγ₁p : Periodic γ₁ 1) (hγ₂p : Periodic γ₂ 1)
    {p₁ p₂ : Path x x} (hp₁ : ∀ t : I, p₁ t = γ₁ t) (hp₂ : ∀ t : I, p₂ t = γ₂ t)
    (h : p₁.Homotopic p₂) : f γ₁ hγ₁ hγ₁p = f γ₂ hγ₂ hγ₂p := by
  have hstart {γ : ℝ → B} {p : Path x x} (hp : ∀ t : I, p t = γ t) : γ 0 = x := by
    simpa using (hp 0).symm
  -- `γ₂` run backwards, whose restriction to `[0, 1]` is `p₂.symm`.
  set γ₃ : ℝ → B := fun t ↦ γ₂ (-t)
  have hγ₃ : ContMDiff 𝓘(ℝ, ℝ) IB ∞ γ₃ := hγ₂.comp contDiff_neg.contMDiff
  have hγ₃p : Periodic γ₃ 1 := fun t ↦ by
    simp only [γ₃, neg_add, ← sub_eq_add_neg, hγ₂p.sub_eq]
  have hp₃ (t : I) : p₂.symm t = γ₃ t := by
    rw [Path.symm_apply, Function.comp_apply, hp₂, unitInterval.coe_symm_eq]
    simp only [γ₃]
    rw [← hγ₂p (-(t : ℝ)), neg_add_eq_sub]
  have h₃ : γ₃ 0 = x := hstart hp₃
  -- A loop homotopic to `p₂`, followed by `γ₃`, bounds a disc, so `f` vanishes on it.
  have key {γ : ℝ → B} {p : Path x x} (hγ : ContMDiff 𝓘(ℝ, ℝ) IB ∞ γ) (hγp : Periodic γ 1)
      (hp : ∀ t : I, p t = γ t) (hh : p.Homotopic p₂) : f γ hγ hγp + f γ₃ hγ₃ hγ₃p = 0 := by
    have h₀ := hstart hp
    have hc := hγ.loopConcat hγ₃ (by rw [hγp.eq, h₀, h₃]) (by rw [hγ₃p.eq, h₀, h₃])
    have hq (t : I) : p.collaredTrans p₂.symm t = loopConcat γ γ₃ t :=
      (loopConcat_apply_eq_collaredTrans hp hp₃ t).symm
    have hh' : (p.collaredTrans p₂.symm).Homotopic (Path.refl x) :=
      (Path.Homotopic.collaredTrans _ _).trans
        ((hh.hcomp (Path.Homotopic.refl _)).trans (Path.Homotopic.trans_symm p₂))
    have hc₀ : loopConcat γ γ₃ 0 = x := by rw [loopConcat_zero, h₀]
    rw [← hadd hγ hγp hγ₃ hγ₃p hc h₀ h₃]
    refine hdisc hc _ hc₀ ?_
    -- `boundsSmoothDisc_of_homotopic_refl` takes loops at `γ 0`, so replace `x` by
    -- `loopConcat γ γ₃ 0`; this needs `γ₃` to be a variable rather than a local definition.
    clear_value γ₃
    subst hc₀
    exact boundsSmoothDisc_of_homotopic_refl hc (loopConcat_periodic _ _) _ hq hh'
  exact add_right_cancel ((key hγ₁ hγ₁p hp₁ h).trans
    (key hγ₂ hγ₂p hp₂ (Path.Homotopic.refl _)).symm)

include hadd hdisc in
/-- The value of `f` on the smooth representative chosen by
`FundamentalGroup.exists_contMDiff_periodic_rep` for the class of a loop `q` is its value on any
smooth `1`-periodic curve that agrees with `q` on `[0, 1]`. -/
private theorem smoothLoop_choose_eq {g : FundamentalGroup B x} {γ : ℝ → B}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) IB ∞ γ) (hγp : Periodic γ 1) {q : Path x x}
    (hq : ∀ t : I, q t = γ t) (hg : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q) = g) :
    f _ (exists_contMDiff_periodic_rep (J := IB) ⊤ g).choose_spec.1
        (exists_contMDiff_periodic_rep (J := IB) ⊤ g).choose_spec.2.1 = f γ hγ hγp := by
  obtain ⟨hγ', hγp', q', hq', hg'⟩ := (exists_contMDiff_periodic_rep (J := IB) ⊤ g).choose_spec
  exact smoothLoop_eq_of_homotopic f hadd hdisc hγ' hγ hγp' hγp hq' hq
    (Path.Homotopic.Quotient.eq.1 (congrArg FundamentalGroup.toPath (hg'.trans hg.symm)))

/-- For a function `f`, with values in an additive commutative group `G`, on smooth `1`-periodic
loops at `x` that is additive under `loopConcat` and vanishes on loops that bound a smooth disc,
the homomorphism on the fundamental group at `x` that sends the class of a loop agreeing on
`[0, 1]` with a smooth `1`-periodic curve `γ` to `f γ` (`smoothLoopHom_apply`). -/
noncomputable def smoothLoopHom : FundamentalGroup B x →* Multiplicative G :=
  MonoidHom.mk' (fun g ↦ Multiplicative.ofAdd
    (f _ (exists_contMDiff_periodic_rep (J := IB) ⊤ g).choose_spec.1
      (exists_contMDiff_periodic_rep (J := IB) ⊤ g).choose_spec.2.1)) fun g h ↦ by
    obtain ⟨γ₁, hγ₁, hγ₁p, q₁, hq₁, rfl⟩ := exists_contMDiff_periodic_rep (J := IB) ⊤ g
    obtain ⟨γ₂, hγ₂, hγ₂p, q₂, hq₂, rfl⟩ := exists_contMDiff_periodic_rep (J := IB) ⊤ h
    have h₁ : γ₁ 0 = x := by simpa using (hq₁ 0).symm
    have h₂ : γ₂ 0 = x := by simpa using (hq₂ 0).symm
    have hc := hγ₂.loopConcat hγ₁ (by rw [hγ₂p.eq, h₁, h₂]) (by rw [hγ₁p.eq, h₁, h₂])
    -- The product is the class of `q₂.trans q₁`, hence of `q₂.collaredTrans q₁`.
    have hmul : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q₁) *
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q₂) =
          FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (q₂.collaredTrans q₁)) := by
      simp [FundamentalGroup.mul_def]
    rw [hmul, smoothLoop_choose_eq f hadd hdisc hc (loopConcat_periodic _ _)
        (fun t ↦ (loopConcat_apply_eq_collaredTrans hq₂ hq₁ t).symm) rfl,
      smoothLoop_choose_eq f hadd hdisc hγ₁ hγ₁p hq₁ rfl,
      smoothLoop_choose_eq f hadd hdisc hγ₂ hγ₂p hq₂ rfl, hadd hγ₂ hγ₂p hγ₁ hγ₁p hc h₂ h₁,
      ofAdd_add, mul_comm]

/-- On the class of a loop `q` at `x` that agrees on `[0, 1]` with a smooth `1`-periodic curve
`γ`, the homomorphism `smoothLoopHom f` is `f γ`. -/
theorem smoothLoopHom_apply {γ : ℝ → B} (hγ : ContMDiff 𝓘(ℝ, ℝ) IB ∞ γ) (hγp : Periodic γ 1)
    {q : Path x x} (hq : ∀ t : I, q t = γ t) :
    smoothLoopHom f hadd hdisc (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q)) =
      Multiplicative.ofAdd (f γ hγ hγp) := by
  rw [smoothLoopHom, MonoidHom.mk'_apply, smoothLoop_choose_eq f hadd hdisc hγ hγp hq rfl]

end LoopHom

end SymplecticGeometry

end
