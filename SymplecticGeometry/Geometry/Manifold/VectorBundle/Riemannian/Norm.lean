/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Orthogonal
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Geometry.Manifold.ContMDiffMap
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import SymplecticGeometry.Analysis.Normed.Module.Normalize
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Scalar
import TauCeti.Geometry.Manifold.ContMDiff.Log
import TauCeti.Geometry.Manifold.ContMDiff.Sqrt
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Scalar
import TauCeti.Geometry.Manifold.VectorBundle.Trivialization

/-!
# Smoothness of the norm of a section of a Riemannian bundle

For a `C^n` Riemannian metric on a vector bundle `E`, Mathlib's `ContMDiffWithinAt.inner_bundle`
says that the inner product of two `C^n` maps into the total space over a common base map is
`C^n`. This file deduces that the norm `‖v m‖` of such a map is `C^n` where `v` does not vanish
(`ContMDiffWithinAt.norm_bundle` and its variants), as the square root of `⟪v m, v m⟫`.
In the same way, for a `C^1` metric, the norm of a map differentiable at a point where it does
not vanish is differentiable there (`MDifferentiableWithinAt.norm_bundle`,
`MDifferentiableAt.norm_bundle`), by Mathlib's `MDifferentiableWithinAt.inner_bundle`, and
dividing such a map by its norm gives a map differentiable there
(`MDifferentiableWithinAt.normalize_bundle`, `MDifferentiableAt.normalize_bundle`),
by Mathlib's `MDifferentiableWithinAt.inv` and `MDifferentiableWithinAt.smul_totalSpace` from
`SymplecticGeometry.Geometry.Manifold.VectorBundle.Scalar`.
Dividing such a map by its norm, where it does not vanish, gives a `C^n` map
(`ContMDiffWithinAt.normalize_bundle` and its variants), by Tau Ceti's
`ContMDiffWithinAt.smul_totalSpace`.

Near a point where a section `t` is `C^n` and does not vanish, `normalize t` has norm one
(`Bundle.eventually_norm_normalize_eq_one`), a case of
`ContinuousAt.eventually_norm_normalize_eq_one` from
`SymplecticGeometry.Analysis.Normed.Module.Normalize`. For a `C^n` section `t` of such a bundle,
the points where `t` does not vanish form an open set `Bundle.nonzeroOpens ht`, and
`y ↦ log ‖t y‖²` is a `C^n` function on it, `Bundle.logNormSq ht`, since the square norm is
`C^n` (Tau Ceti's `TauCeti.contMDiff_norm_sq_bundle`).

For a `C¹` metric, at a point `⟨b, y⟩` of the total space, the derivative of the squared fibre
norm sends the image of a fibre vector `w` under the derivative of the inclusion of the fibre
`E b` to `2 ⟪y, w⟫` (`Bundle.mfderiv_norm_sq_mfderiv_totalSpaceMk_apply`). So the fibre vectors
that it sends into the kernel of that derivative form `(ℝ ∙ y)ᗮ`
(`Bundle.comap_mfderiv_totalSpaceMk_ker_mfderiv_norm_sq`).

When a point `q` of the total space of a bundle with inner-product fibres equals `⟨b, a⟩` only
propositionally, the fibres `V q.proj` and `V b` are different types, and
`Bundle.orthogonalSpanEquivOfEq` transports `(ℝ ∙ a)ᗮ` to `(ℝ ∙ q.snd)ᗮ`. It is the identity
for `q = ⟨b, a⟩` (`Bundle.orthogonalSpanEquivOfEq_rfl`), it fixes the points of the total space
(`Bundle.totalSpaceMk_orthogonalSpanEquivOfEq_apply`), and the derivatives of the inclusions of
the two fibres agree on it (`Bundle.mfderiv_totalSpaceMk_orthogonalSpanEquivOfEq_apply`).
-/

public section

open Bundle
open scoped Manifold ContDiff InnerProductSpace

/-! ### Orthogonal complements at equal points of the total space -/

namespace Bundle

variable {B F : Type*} {V : B → Type*} [∀ b, NormedAddCommGroup (V b)]
  [∀ b, InnerProductSpace ℝ (V b)]

/-- For a point `q = ⟨b, a⟩` of the total space, the orthogonal complement of `a` in the fibre
`V b` is that of `q.snd` in the fibre `V q.proj`. It helps where `q`, such as the value of a unit
section, equals `⟨b, a⟩` only propositionally, so that the two fibres are not the same type by
definition. -/
noncomputable def orthogonalSpanEquivOfEq {q : TotalSpace F V} {b : B} {a : V b}
    (h : q = ⟨b, a⟩) :
    ((ℝ ∙ a)ᗮ : Submodule ℝ (V b)) ≃L[ℝ] ((ℝ ∙ q.snd)ᗮ : Submodule ℝ (V q.proj)) := by
  subst h
  exact ContinuousLinearEquiv.refl ℝ _

/-- At `q = ⟨b, a⟩` itself, `orthogonalSpanEquivOfEq rfl` is the identity. -/
@[simp]
theorem orthogonalSpanEquivOfEq_rfl {b : B} {a : V b} :
    orthogonalSpanEquivOfEq (rfl : (⟨b, a⟩ : TotalSpace F V) = ⟨b, a⟩) =
      ContinuousLinearEquiv.refl ℝ _ :=
  (rfl)

/-- `orthogonalSpanEquivOfEq h` does not move the vectors: as points of the total space,
`⟨q.proj, orthogonalSpanEquivOfEq h w⟩` is `⟨b, w⟩`. -/
theorem totalSpaceMk_orthogonalSpanEquivOfEq_apply {q : TotalSpace F V} {b : B} {a : V b}
    (h : q = ⟨b, a⟩) (w : ((ℝ ∙ a)ᗮ : Submodule ℝ (V b))) :
    TotalSpace.mk' F q.proj (orthogonalSpanEquivOfEq h w : V q.proj) = ⟨b, (w : V b)⟩ := by
  subst h
  simp

variable [TopologicalSpace B] {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  [TopologicalSpace HB] {I : ModelWithCorners ℝ EB HB} [ChartedSpace HB B] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]

/-- For `q = ⟨b, a⟩`, the derivative at `q.snd` of the inclusion of the fibre `V q.proj` in the
total space sends `orthogonalSpanEquivOfEq h w` to the image of `w` under the derivative at `a`
of the inclusion of the fibre `V b`. -/
@[simp]
theorem mfderiv_totalSpaceMk_orthogonalSpanEquivOfEq_apply {q : TotalSpace F V} {b : B}
    {a : V b} (h : q = ⟨b, a⟩) (w : ((ℝ ∙ a)ᗮ : Submodule ℝ (V b))) :
    mfderiv 𝓘(ℝ, V q.proj) (I.prod 𝓘(ℝ, F))
        (TotalSpace.mk q.proj : V q.proj → TotalSpace F V) q.snd
        (orthogonalSpanEquivOfEq h w : V q.proj) =
      mfderiv 𝓘(ℝ, V b) (I.prod 𝓘(ℝ, F)) (TotalSpace.mk b : V b → TotalSpace F V) a
        (w : V b) := by
  subst h
  simp

end Bundle

variable
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} {n : ℕ∞ω}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [FiberBundle F E] [VectorBundle ℝ F E]
  [IsContMDiffRiemannianBundle IB n F E]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {b : M → B} {v : ∀ x, E (b x)} {s : Set M} {x : M}

/-- The norm of a map into a Riemannian bundle that is `C^n` within a set at a point where it does
not vanish is `C^n` within that set there. -/
theorem ContMDiffWithinAt.norm_bundle
    (hv : ContMDiffWithinAt IM (IB.prod 𝓘(ℝ, F)) n (fun m ↦ (v m : TotalSpace F E)) s x)
    (hx : v x ≠ 0) :
    ContMDiffWithinAt IM 𝓘(ℝ) n (fun m ↦ ‖v m‖) s x :=
  ((hv.inner_bundle hv).sqrt (inner_self_ne_zero.2 hx)).congr
    (fun _ _ ↦ norm_eq_sqrt_real_inner _) (norm_eq_sqrt_real_inner _)

/-- The norm of a map into a Riemannian bundle that is `C^n` at a point where it does not vanish
is `C^n` there. -/
theorem ContMDiffAt.norm_bundle
    (hv : ContMDiffAt IM (IB.prod 𝓘(ℝ, F)) n (fun m ↦ (v m : TotalSpace F E)) x)
    (hx : v x ≠ 0) :
    ContMDiffAt IM 𝓘(ℝ) n (fun m ↦ ‖v m‖) x :=
  ContMDiffWithinAt.norm_bundle hv hx

/-- The norm of a map into a Riemannian bundle that is `C^n` on a set where it does not vanish is
`C^n` there. -/
theorem ContMDiffOn.norm_bundle
    (hv : ContMDiffOn IM (IB.prod 𝓘(ℝ, F)) n (fun m ↦ (v m : TotalSpace F E)) s)
    (hs : ∀ x ∈ s, v x ≠ 0) :
    ContMDiffOn IM 𝓘(ℝ) n (fun m ↦ ‖v m‖) s :=
  fun x hx ↦ (hv x hx).norm_bundle (hs x hx)

/-- The norm of a nowhere-vanishing `C^n` map into a Riemannian bundle is `C^n`. -/
theorem ContMDiff.norm_bundle
    (hv : ContMDiff IM (IB.prod 𝓘(ℝ, F)) n (fun m ↦ (v m : TotalSpace F E)))
    (h : ∀ x, v x ≠ 0) :
    ContMDiff IM 𝓘(ℝ) n (fun m ↦ ‖v m‖) :=
  fun x ↦ (hv x).norm_bundle (h x)

/-- Dividing a map into a Riemannian bundle that is `C^n` within a set at a point where it does
not vanish by its norm gives a map that is `C^n` within that set there. -/
theorem ContMDiffWithinAt.normalize_bundle
    (hv : ContMDiffWithinAt IM (IB.prod 𝓘(ℝ, F)) n (fun m ↦ (v m : TotalSpace F E)) s x)
    (hx : v x ≠ 0) :
    ContMDiffWithinAt IM (IB.prod 𝓘(ℝ, F)) n
      (fun m ↦ ((NormedSpace.normalize (v m) : E (b m)) : TotalSpace F E)) s x := by
  simp_rw [NormedSpace.normalize.eq_1]
  exact ((hv.norm_bundle hx).inv₀ (norm_ne_zero_iff.2 hx)).smul_totalSpace hv

/-- Dividing a map into a Riemannian bundle that is `C^n` at a point where it does not vanish by
its norm gives a map that is `C^n` there. -/
theorem ContMDiffAt.normalize_bundle
    (hv : ContMDiffAt IM (IB.prod 𝓘(ℝ, F)) n (fun m ↦ (v m : TotalSpace F E)) x)
    (hx : v x ≠ 0) :
    ContMDiffAt IM (IB.prod 𝓘(ℝ, F)) n
      (fun m ↦ ((NormedSpace.normalize (v m) : E (b m)) : TotalSpace F E)) x :=
  ContMDiffWithinAt.normalize_bundle hv hx

/-- Dividing a map into a Riemannian bundle that is `C^n` on a set where it does not vanish by
its norm gives a map that is `C^n` there. -/
theorem ContMDiffOn.normalize_bundle
    (hv : ContMDiffOn IM (IB.prod 𝓘(ℝ, F)) n (fun m ↦ (v m : TotalSpace F E)) s)
    (hs : ∀ x ∈ s, v x ≠ 0) :
    ContMDiffOn IM (IB.prod 𝓘(ℝ, F)) n
      (fun m ↦ ((NormedSpace.normalize (v m) : E (b m)) : TotalSpace F E)) s :=
  fun x hx ↦ (hv x hx).normalize_bundle (hs x hx)

/-- Dividing a nowhere-vanishing `C^n` map into a Riemannian bundle by its norm gives a `C^n`
map. -/
theorem ContMDiff.normalize_bundle
    (hv : ContMDiff IM (IB.prod 𝓘(ℝ, F)) n (fun m ↦ (v m : TotalSpace F E)))
    (h : ∀ x, v x ≠ 0) :
    ContMDiff IM (IB.prod 𝓘(ℝ, F)) n
      (fun m ↦ ((NormedSpace.normalize (v m) : E (b m)) : TotalSpace F E)) :=
  fun x ↦ (hv x).normalize_bundle (h x)

section MDifferentiable

variable [IsContMDiffRiemannianBundle IB 1 F E]

/-- The norm of a map into a Riemannian bundle that is differentiable within a set at a point
where it does not vanish is differentiable within that set there. -/
theorem MDifferentiableWithinAt.norm_bundle
    (hv : MDifferentiableWithinAt IM (IB.prod 𝓘(ℝ, F)) (fun m ↦ (v m : TotalSpace F E)) s x)
    (hx : v x ≠ 0) :
    MDifferentiableWithinAt IM 𝓘(ℝ) (fun m ↦ ‖v m‖) s x :=
  ((differentiableAt_id.sqrt (inner_self_ne_zero.2 hx)).mdifferentiableAt
    |>.comp_mdifferentiableWithinAt x (hv.inner_bundle hv)).congr
    (fun _ _ ↦ norm_eq_sqrt_real_inner _) (norm_eq_sqrt_real_inner _)

/-- The norm of a map into a Riemannian bundle that is differentiable at a point where it does
not vanish is differentiable there. -/
theorem MDifferentiableAt.norm_bundle
    (hv : MDifferentiableAt IM (IB.prod 𝓘(ℝ, F)) (fun m ↦ (v m : TotalSpace F E)) x)
    (hx : v x ≠ 0) :
    MDifferentiableAt IM 𝓘(ℝ) (fun m ↦ ‖v m‖) x := by
  rw [← mdifferentiableWithinAt_univ] at hv ⊢
  exact hv.norm_bundle hx

/-- Dividing a map into a Riemannian bundle that is differentiable within a set at a point where
it does not vanish by its norm gives a map that is differentiable within that set there. -/
theorem MDifferentiableWithinAt.normalize_bundle
    (hv : MDifferentiableWithinAt IM (IB.prod 𝓘(ℝ, F)) (fun m ↦ (v m : TotalSpace F E)) s x)
    (hx : v x ≠ 0) :
    MDifferentiableWithinAt IM (IB.prod 𝓘(ℝ, F))
      (fun m ↦ ((NormedSpace.normalize (v m) : E (b m)) : TotalSpace F E)) s x := by
  simp_rw [NormedSpace.normalize.eq_1]
  exact ((hv.norm_bundle hx).inv (norm_ne_zero_iff.2 hx)).smul_totalSpace hv

/-- Dividing a map into a Riemannian bundle that is differentiable at a point where it does not
vanish by its norm gives a map that is differentiable there. -/
theorem MDifferentiableAt.normalize_bundle
    (hv : MDifferentiableAt IM (IB.prod 𝓘(ℝ, F)) (fun m ↦ (v m : TotalSpace F E)) x)
    (hx : v x ≠ 0) :
    MDifferentiableAt IM (IB.prod 𝓘(ℝ, F))
      (fun m ↦ ((NormedSpace.normalize (v m) : E (b m)) : TotalSpace F E)) x := by
  rw [← mdifferentiableWithinAt_univ] at hv ⊢
  exact hv.normalize_bundle hx

/-- In a Riemannian bundle with a `C¹` metric, the derivative of the squared fibre norm at a
point `⟨b, y⟩` of the total space, applied to the image of a fibre vector `w` under the
derivative of the inclusion of the fibre over `b`, is `2 ⟪y, w⟫`. -/
theorem Bundle.mfderiv_norm_sq_mfderiv_totalSpaceMk_apply (b : B) (y w : E b) :
    mfderiv (IB.prod 𝓘(ℝ, F)) 𝓘(ℝ) (fun z : TotalSpace F E ↦ ‖z.snd‖ ^ 2) ⟨b, y⟩
        (mfderiv 𝓘(ℝ, E b) (IB.prod 𝓘(ℝ, F)) (TotalSpace.mk b : E b → TotalSpace F E) y w) =
      (2 * ⟪y, w⟫_ℝ : ℝ) := by
  have hN : MDifferentiableAt (IB.prod 𝓘(ℝ, F)) 𝓘(ℝ) (fun z : TotalSpace F E ↦ ‖z.snd‖ ^ 2)
      ⟨b, y⟩ :=
    (TauCeti.contMDiff_norm_sq_bundle IB 1 F E).mdifferentiableAt one_ne_zero
  have hι : MDifferentiableAt 𝓘(ℝ, E b) (IB.prod 𝓘(ℝ, F))
      (TotalSpace.mk b : E b → TotalSpace F E) y :=
    ((TauCeti.Manifold.contMDiff_totalSpaceMk (n := 1) b).mdifferentiable one_ne_zero) y
  -- Along the fibre over `b`, the squared fibre norm is the squared norm of `E b`.
  have hcomp : (fun z : TotalSpace F E ↦ ‖z.snd‖ ^ 2) ∘ (TotalSpace.mk b : E b → TotalSpace F E) =
      fun v : E b ↦ ‖v‖ ^ 2 :=
    rfl
  have h := mfderiv_comp_apply y hN hι w
  rw [hcomp, (hasStrictFDerivAt_norm_sq y).hasFDerivAt.hasMFDerivAt.mfderiv] at h
  have hval : (2 • innerSL ℝ y : E b →L[ℝ] ℝ) w = 2 * ⟪y, w⟫_ℝ := by simp
  exact h.symm.trans hval

/-- In a Riemannian bundle with a `C¹` metric, the fibre vectors `w` over `b` whose image under
the derivative of the inclusion of the fibre lies in the kernel of the derivative of the squared
fibre norm at `⟨b, y⟩` are those of the orthogonal complement `(ℝ ∙ y)ᗮ`. -/
theorem Bundle.comap_mfderiv_totalSpaceMk_ker_mfderiv_norm_sq (b : B) (y : E b) :
    (mfderiv (IB.prod 𝓘(ℝ, F)) 𝓘(ℝ) (fun z : TotalSpace F E ↦ ‖z.snd‖ ^ 2) ⟨b, y⟩).ker.comap
        (mfderiv 𝓘(ℝ, E b) (IB.prod 𝓘(ℝ, F))
          (TotalSpace.mk b : E b → TotalSpace F E) y).toLinearMap =
      ((ℝ ∙ y)ᗮ : Submodule ℝ (E b)) := by
  -- The tangent space of `E b` at `y` is `E b`; the ascription pairs `w` with `y`.
  refine Submodule.ext fun w : E b ↦ ?_
  exact Submodule.mem_comap.trans <| LinearMap.mem_ker.trans <|
    (Iff.of_eq (congrArg (fun r : ℝ ↦ r = 0)
      (mfderiv_norm_sq_mfderiv_totalSpaceMk_apply b y w))).trans <|
      (mul_eq_zero.trans (or_iff_right two_ne_zero)).trans
        Submodule.mem_orthogonal_singleton_iff_inner_right.symm

end MDifferentiable

namespace Bundle

variable {t : Π y, E y}

/-- The open set of the points where a `C^n` section `t` of a Riemannian bundle does not
vanish. -/
def nonzeroOpens (ht : ContMDiff IB (IB.prod 𝓘(ℝ, F)) n fun y ↦ TotalSpace.mk' F y (t y)) :
    TopologicalSpace.Opens B :=
  ⟨{y | t y ≠ 0}, by
    have h : Continuous fun y ↦ ‖t y‖ ^ 2 :=
      ((TauCeti.contMDiff_norm_sq_bundle IB n F E).comp ht).continuous
    simpa only [ne_eq, pow_eq_zero_iff two_ne_zero, norm_eq_zero] using
      isOpen_ne_fun h (continuous_const (y := (0 : ℝ)))⟩

@[simp]
theorem mem_nonzeroOpens
    {ht : ContMDiff IB (IB.prod 𝓘(ℝ, F)) n fun y ↦ TotalSpace.mk' F y (t y)} {y : B} :
    y ∈ nonzeroOpens ht ↔ t y ≠ 0 :=
  Iff.rfl

@[simp]
theorem coe_nonzeroOpens
    (ht : ContMDiff IB (IB.prod 𝓘(ℝ, F)) n fun y ↦ TotalSpace.mk' F y (t y)) :
    (nonzeroOpens ht : Set B) = {y | t y ≠ 0} :=
  (rfl)

/-- Near a point `y` where a section `t` of a Riemannian bundle is `C^n` and does not vanish,
the section `NormedSpace.normalize t` has norm one. -/
theorem eventually_norm_normalize_eq_one {y : B}
    (ht : ContMDiffAt IB (IB.prod 𝓘(ℝ, F)) n (fun y ↦ TotalSpace.mk' F y (t y)) y)
    (hy : t y ≠ 0) : ∀ᶠ z in nhds y, ‖NormedSpace.normalize (t z)‖ = 1 :=
  (ht.norm_bundle hy).continuousAt.eventually_norm_normalize_eq_one hy

/-- For a `C^n` section `t` of a Riemannian bundle, the function `y ↦ log ‖t y‖²` as a `C^n`
function on the open set `nonzeroOpens ht` where `t` does not vanish. -/
noncomputable def logNormSq
    (ht : ContMDiff IB (IB.prod 𝓘(ℝ, F)) n fun y ↦ TotalSpace.mk' F y (t y)) :
    C^n⟮IB, nonzeroOpens ht; 𝓘(ℝ), ℝ⟯ :=
  ⟨fun y ↦ Real.log (‖t y‖ ^ 2),
    (((TauCeti.contMDiff_norm_sq_bundle IB n F E).comp ht).comp contMDiff_subtypeVal).log
      fun y ↦ pow_ne_zero 2 (norm_ne_zero_iff.2 y.property)⟩

@[simp]
theorem logNormSq_apply
    (ht : ContMDiff IB (IB.prod 𝓘(ℝ, F)) n fun y ↦ TotalSpace.mk' F y (t y))
    (y : nonzeroOpens ht) :
    logNormSq ht y = Real.log (‖t y‖ ^ 2) :=
  (rfl)

/-- `logNormSq ht` is the restriction of `y ↦ log ‖t y‖²` to `nonzeroOpens ht`. -/
theorem coe_logNormSq
    (ht : ContMDiff IB (IB.prod 𝓘(ℝ, F)) n fun y ↦ TotalSpace.mk' F y (t y)) :
    ⇑(logNormSq ht) = (fun y ↦ Real.log (‖t y‖ ^ 2)) ∘ Subtype.val :=
  funext fun y ↦ logNormSq_apply ht y

end Bundle
