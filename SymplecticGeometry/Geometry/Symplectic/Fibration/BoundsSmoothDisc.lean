/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Fibration.Holonomy
public import SymplecticGeometry.Geometry.Manifold.ContMDiff.Curve
import SymplecticGeometry.Geometry.Manifold.ContMDiff.Arg
import SymplecticGeometry.Geometry.Manifold.ContMDiff.ExtendOverDisc
import SymplecticGeometry.Topology.Homotopy.Path

/-!
# Null-homotopic smooth loops bound smooth discs

A smooth `1`-periodic loop `γ : ℝ → B` in a Hausdorff boundaryless manifold modelled on a
finite-dimensional real space bounds a smooth disc (`SymplecticGeometry.BoundsSmoothDisc`) as soon
as it is null-homotopic.

The map `z ↦ γ (arg z / 2π)` is smooth away from the origin (`ContMDiff.contMDiffAt_comp_arg`),
and agrees with `γ` on the unit circle. Its loop on the unit circle being null-homotopic, the
smooth extension over the disc (`ContMDiffOn.exists_contMDiffOn_ball_eq_of_nullhomotopic`) gives
a map smooth on the disc of radius `2` that still agrees with `γ` on the unit circle.

## Main results

* `SymplecticGeometry.boundsSmoothDisc_of_nullhomotopic`: a smooth loop given by a null-homotopic
  map from the circle bounds a smooth disc.
* `SymplecticGeometry.boundsSmoothDisc_of_homotopic_refl`: a smooth `1`-periodic loop whose based
  loop on `[0, 1]` is homotopic to the constant loop bounds a smooth disc.
* `SymplecticGeometry.smoothLoop_eq_of_homotopic`: a function `f` on smooth `1`-periodic loops at
  `x`, with values in an additive commutative group, that is additive under
  `SymplecticGeometry.loopConcat` and vanishes on loops that bound a smooth disc, takes the same
  value on loops that are homotopic as based loops.
* `SymplecticGeometry.smoothLoopHom`: such an `f` as a homomorphism on the fundamental group at
  `x`, with `SymplecticGeometry.smoothLoopHom_apply`, its value on the class of a smooth loop.

For the homotopy invariance, let `γ₃` be `γ₂` run backwards. A loop homotopic to `γ₂`, followed
by `γ₃`, is null-homotopic, so it bounds a smooth disc and `f` vanishes on it; by additivity,
`f γ₁ + f γ₃ = 0 = f γ₂ + f γ₃`. The homomorphism sends a class to the value of `f` on a smooth
representative (`FundamentalGroup.exists_contMDiff_periodic_rep`), which does not depend on the
representative by the homotopy invariance, and is multiplicative by additivity, since the loop
concatenation agrees on `[0, 1]` with `Path.collaredTrans`.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., GTM 218, Springer, 2013, Theorem 6.26
  (the relative Whitney approximation theorem, behind the smooth extension).
-/

public section

open Complex Function
open scoped Manifold ContDiff Real unitInterval

namespace SymplecticGeometry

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
