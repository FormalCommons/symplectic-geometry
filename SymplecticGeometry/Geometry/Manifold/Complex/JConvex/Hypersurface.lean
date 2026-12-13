/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Analysis.Complex.LeviForm.ComplexTangent
public import SymplecticGeometry.Geometry.Manifold.Complex.Plurisubharmonic
public import TauCeti.Geometry.Symplectic.Liouville.ContactType
import SymplecticGeometry.Analysis.RCLike.Extend
import SymplecticGeometry.Geometry.Manifold.RegularValue.DefiningFunction
import SymplecticGeometry.Geometry.Symplectic.Manifold.Flat
import TauCeti.Geometry.Manifold.RegularValue.NormSq
import SymplecticGeometry.Geometry.Manifold.Complex.LeviForm
import SymplecticGeometry.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Topology.Compactness.Compact
import SymplecticGeometry.Analysis.SpecialFunctions.ConstAddMulExp
import SymplecticGeometry.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Topology.MetricSpace.HausdorffDistance
import TauCeti.LinearAlgebra.Complex.Module

/-!
# J-convex hypersurfaces and their contact structure

Let `M` be a complex manifold modelled on `E`, seen as a real manifold, with the complex structure
`J = ofComplexManifold E M`. For a smooth real function `f`, write `λ_f = -df ∘ J` and
`ω_f = dλ_f`, as in `SymplecticGeometry.Geometry.Manifold.Complex.Plurisubharmonic`.

The level `f ⁻¹' {c}` is a **J-convex level** (`SymplecticGeometry.IsJConvexLevel E f c`) when
`c` is a regular value of `f` (Tau Ceti's `TauCeti.IsRegularValue`) and `f` is strictly
plurisubharmonic at each point of the level. This file proves that such a level carries the
contact structure of its complex tangencies:

* `SymplecticGeometry.IsJConvexLevel.isContactForm_mpullback`: for a smooth immersion `ι : S → M`
  of a manifold of one dimension less, with image in the level, the pullback `ι^* λ_f` is a
  contact form. At each point, `ω_f` is nondegenerate, and the vector `z` with `ι_z ω_f = λ_f`
  satisfies `df(z) = ω_f(z, i z) > 0`, so it is transverse to the level; Tau Ceti's pointwise
  `TauCeti.isContactFormAt_mpullback` concludes.
* `SymplecticGeometry.mem_kerDistribution_mpullback_covectorComplexStructure_iff`: for such an
  immersion that maps a neighbourhood of `s` into a level of `f`, with `ι s` a regular point,
  the kernel of `ι^* λ_f` at `s` consists of the vectors `v` whose image `dι(v)` stays tangent
  after multiplication by `i`: the complex tangencies of the hypersurface. The tangent image of
  `ι` is the kernel of `df`, by Tau Ceti's
  `TauCeti.IsRegularPoint.range_mfderiv_eq_ker_mfderiv`.

On the complex tangencies `ker ∂f` of `{f = 0}` at a point `x` with `f x = 0`, the Levi form of
`a * f` is `a x` times that of `f`
(`SymplecticGeometry.manifoldLeviForm_apply_of_eventuallyEq_mul`), by Tau Ceti's pointwise
product rule `TauCeti.manifoldLeviForm_mul_apply`. Since also `d(a * f)_x = a x • df_x`, the
levels of `a * f` and of `f` have the same complex tangencies at `x`, so for `a x > 0` the Levi
form of `a * f` is positive on them iff that of `f` is
(`SymplecticGeometry.isManifoldLeviPosLevelAt_mul_iff_of_eq_zero`, for `f` and `a` of class
`C²`). Hence the Levi form on these tangencies does not depend on the defining function, up to a
positive factor: if `g` is `C³` and vanishes near `x` where `f` does, `f` is `C³` with
`df_x ≠ 0`, and `dg_x = c • df_x`, then the Levi form of `g` there is `c` times that of `f`
(`SymplecticGeometry.manifoldLeviForm_apply_of_mvfderiv_eq_smul`), since `g = a * f` near `x`
with `a x = c`, by `ContMDiffAt.exists_contMDiffAt_eventuallyEq_mul_of_mvfderiv_eq_smul`. For
`c > 0`, the Levi form of `f` is positive on the complex tangencies of `{f = 0}` at `x` iff that
of `g` is positive on those of `{g = 0}`
(`SymplecticGeometry.isManifoldLeviPosLevelAt_iff_of_mvfderiv_eq_smul`). Adding a constant to
`f`, or subtracting one, changes neither its differential nor its Levi form, so neither this
positivity (`SymplecticGeometry.isManifoldLeviPosLevelAt_add_const_iff`,
`SymplecticGeometry.isManifoldLeviPosLevelAt_const_add_iff`,
`SymplecticGeometry.isManifoldLeviPosLevelAt_sub_const_iff`).

For `f` real `C²` at `x`, this positivity may be checked in any chart `e` at `x` of the
holomorphic `C²` maximal atlas, on the coordinate expression `f ∘ e.symm` at `e x`
(`SymplecticGeometry.isManifoldLeviPosLevelAt_iff_of_mem_maximalAtlas`). The proof adapts that
of Tau Ceti's `TauCeti.isManifoldStrictlyPlurisubharmonicAt_iff_of_mem_maximalAtlas`: the complex
derivative `D` of `e` at `x` carries the Levi form of `f` to that of `f ∘ e.symm`, and, being
also the real derivative of `e`, it carries the conditions `df(v) = df(i v) = 0` to those for
`f ∘ e.symm` on `D v`, since `D (i v) = i D v`.

If `f` is `C²` at each point of a compact set `K`, and at each of them the Levi form of `f` is
positive on the nonzero vectors `v` with `df(v) = df(i v) = 0`, then a convex enough
reparametrization of `f` is strictly plurisubharmonic on `K`
(`SymplecticGeometry.exists_isManifoldStrictlyPlurisubharmonicAt_comp_of_isCompact`): there is
`C ≥ 0` such that `g ∘ f` is strictly plurisubharmonic on `K` whenever `g` is `C²` at the points
of `f '' K`, with `0 < g'` and `C g' ≤ g''` there. The real part of the Levi form of `g ∘ f` on
`(v, v)` is `g' Re L_f(v, v) + g'' (df(v)² + df(i v)²) / 4`. At one point,
`TauCeti.eventually_forall_re_manifoldLeviForm_add_mul_pos` gives the constant; since
`exp (4 c f)` is then strictly plurisubharmonic there, the same constant works nearby, and Tau
Ceti's `IsCompact.exists_forall_of_forall_exists_eventually` gives one constant for all of `K`.
On a finite-dimensional complex normed space, the same holds for the strict plurisubharmonicity
of complex vector spaces
(`SymplecticGeometry.exists_isStrictlyPlurisubharmonicAt_comp_of_isCompact`). Taking
`g t = t (1 + C t)`: if `F` also vanishes on `K`, then `F (1 + C F)` is strictly
plurisubharmonic on `K` for some `C > 0`
(`SymplecticGeometry.exists_isManifoldStrictlyPlurisubharmonicAt_mul_one_add_mul`).

Read through a smooth partial diffeomorphism `Φ` from a real normed space, this gives a convex
function of a defining function near a compact piece of its zero level
(`SymplecticGeometry.exists_isManifoldStrictlyPlurisubharmonicAt_exp_comp_symm_of_isCompact`):
if `H ⊆ Φ.source` is compact and `ℓ ∘ Φ⁻¹` has positive Levi form on the complex tangencies at
the images of the zeros of `ℓ` in `H`, then for some `A > 0` and `τ > 0`, `exp (A ℓ) ∘ Φ⁻¹` is
strictly plurisubharmonic at `Φ p` for each `p ∈ H` with `|ℓ p| ≤ τ`. The image of the zeros is
compact, so the result above applies there, and strict plurisubharmonicity is open, so Tau
Ceti's `IsCompact.exists_pos_forall_mem_of_norm_le` gives the uniform width `τ`.

Examples: the regular levels of a Stein function
(`SymplecticGeometry.IsSteinFunction.isJConvexLevel`) and the spheres `‖z‖² = c`, `c > 0`, of a
complex inner product space
(`SymplecticGeometry.isJConvexLevel_norm_sq`).

## References

* [K. Cieliebak, Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Chapter 2, on J-convex functions and hypersurfaces, and Lemma 2.7 for
  `SymplecticGeometry.exists_isManifoldStrictlyPlurisubharmonicAt_comp_of_isCompact`; Proposition
  3.38, on a convex function of a function with J-convex levels, for
  `SymplecticGeometry.exists_isManifoldStrictlyPlurisubharmonicAt_exp_comp_symm_of_isCompact`.
-/

public section

noncomputable section

open Set Filter Topology Module
open scoped Manifold ContDiff TauCeti.ComplexManifold ComplexConjugate

namespace SymplecticGeometry

open TauCeti TauCeti.SmoothAlmostComplexStructure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

/-! ### J-convex levels -/

variable (E) in
/-- The level `f ⁻¹' {c}` of a real function `f` on a complex manifold is a **J-convex level**
when `c` is a regular value of `f` and `f` is strictly plurisubharmonic at each point of the
level. -/
structure IsJConvexLevel (f : M → ℝ) (c : ℝ) : Prop where
  /-- The value `c` is a regular value of `f`. -/
  isRegularValue : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f c
  /-- The function `f` is strictly plurisubharmonic at each point of the level. -/
  isManifoldStrictlyPlurisubharmonicAt :
    ∀ x, f x = c → IsManifoldStrictlyPlurisubharmonicAt E f x

/-- A regular level of a Stein function is a J-convex level. -/
theorem IsSteinFunction.isJConvexLevel {φ : M → ℝ} (hφ : IsSteinFunction E φ) {c : ℝ}
    (hc : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) φ c) : IsJConvexLevel E φ c :=
  ⟨hc, fun x _ ↦ hφ.isStrictlyPlurisubharmonic x⟩

/-- **The spheres of a complex inner product space are J-convex levels** of the squared norm. -/
theorem isJConvexLevel_norm_sq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] {c : ℝ} (hc : 0 < c) :
    IsJConvexLevel V (fun z : V ↦ ‖z‖ ^ 2) c := by
  let : InnerProductSpace ℝ V := InnerProductSpace.rclikeToReal ℂ V
  exact isSteinFunction_norm_sq.isJConvexLevel (isRegularValue_norm_sq hc.ne')

/-! ### The Levi form of a level -/

variable (E) in
/-- The Levi form of `f : M → ℝ` at `x` is **positive on the complex tangencies of the level** of
`f` through `x`: its real part is positive on each nonzero `v` with `df_x v = 0` and
`df_x (i v) = 0`. On a complex normed space this is `SymplecticGeometry.IsLeviPosLevelAt`
(`SymplecticGeometry.isManifoldLeviPosLevelAt_iff_isLeviPosLevelAt`). -/
def IsManifoldLeviPosLevelAt (f : M → ℝ) (x : M) : Prop :=
  ∀ v : E, v ≠ 0 → mvfderiv 𝓘(ℝ, E) f x v = 0 → mvfderiv 𝓘(ℝ, E) f x (Complex.I • v) = 0 →
    0 < (manifoldLeviForm E f x v v).re

theorem isManifoldLeviPosLevelAt_iff {f : M → ℝ} {x : M} :
    IsManifoldLeviPosLevelAt E f x ↔ ∀ v : E, v ≠ 0 → mvfderiv 𝓘(ℝ, E) f x v = 0 →
      mvfderiv 𝓘(ℝ, E) f x (Complex.I • v) = 0 → 0 < (manifoldLeviForm E f x v v).re :=
  Iff.rfl

/-- Positivity of the Levi form on the complex tangencies of the level through `x` passes to a
function that agrees with `f` near `x`. -/
theorem IsManifoldLeviPosLevelAt.congr_of_eventuallyEq {f g : M → ℝ} {x : M}
    (hf : IsManifoldLeviPosLevelAt E f x) (h : g =ᶠ[𝓝 x] f) : IsManifoldLeviPosLevelAt E g x := by
  rw [isManifoldLeviPosLevelAt_iff, h.mvfderiv_eq, manifoldLeviForm_congr_of_eventuallyEq h]
  exact hf

/-- A strictly plurisubharmonic function has positive Levi form on the complex tangencies of its
level. -/
theorem _root_.TauCeti.IsManifoldStrictlyPlurisubharmonicAt.isManifoldLeviPosLevelAt
    {f : M → ℝ} {x : M} (hf : IsManifoldStrictlyPlurisubharmonicAt E f x) :
    IsManifoldLeviPosLevelAt E f x :=
  isManifoldLeviPosLevelAt_iff.2 fun v hv _ _ ↦ isManifoldStrictlyPlurisubharmonicAt_iff.1 hf v hv

/-- On a complex normed space `V`, seen as a manifold modelled on itself, positivity of the Levi
form on the complex tangencies of a level is `SymplecticGeometry.IsLeviPosLevelAt`. -/
@[simp]
theorem isManifoldLeviPosLevelAt_iff_isLeviPosLevelAt {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] {f : V → ℝ} {x : V} :
    IsManifoldLeviPosLevelAt V f x ↔ IsLeviPosLevelAt f x := by
  rw [isManifoldLeviPosLevelAt_iff, isLeviPosLevelAt_iff]
  refine forall_congr' fun v ↦ imp_congr_right fun _ ↦ ?_
  rw [mvfderiv_eq_fderiv_apply f x v, mvfderiv_eq_fderiv_apply f x (Complex.I • v),
    manifoldLeviForm_eq_leviForm]

/-- **Positivity on the complex tangencies of a level in an arbitrary holomorphic chart.** For
`f` real `C²` at `x` and a chart `e` at `x` of the holomorphic `C²` maximal atlas, the Levi form
of `f` at `x` is positive on the complex tangencies of the level of `f` through `x` iff that of
the coordinate expression `f ∘ e.symm` at `e x` is positive on those of its level through `e x`.
-/
theorem isManifoldLeviPosLevelAt_iff_of_mem_maximalAtlas [IsManifold 𝓘(ℂ, E) 2 M]
    {e : OpenPartialHomeomorph M E} {f : M → ℝ} {x : M}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) 2 M) (hx : x ∈ e.source)
    (hf : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 f x) :
    IsManifoldLeviPosLevelAt E f x ↔ IsLeviPosLevelAt (f ∘ e.symm) (e x) := by
  have he1 := IsManifold.maximalAtlas_subset_of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num) he
  -- The invertible chart derivative, typed on the model space `E`.
  obtain ⟨D, hD⟩ : ∃ D : E ≃L[ℂ] E, (D : E →L[ℂ] E) = mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) e x :=
    isInvertible_mfderiv_chart he1 hx
  have hL (v : E) : leviForm (f ∘ e.symm) (e x) (D v) (D v) = manifoldLeviForm E f x v v := by
    rw [← leviForm_comp_symm_apply_of_mem_maximalAtlas he hx hf, ← hD]
    -- The two sides differ only in reading `D` as a map between tangent spaces of `M`.
    rfl
  -- The real differential of `e` at `x` is its complex one, `D`.
  have hDe (v : E) : mvfderiv 𝓘(ℝ, E) e x v = D v :=
    ((mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply _ _ v).trans
        (NormedSpace.fromTangentSpace_apply _ _)).trans <|
      (MDifferentiableAt.mfderiv_modelWithCornersSelf_restrictScalars_apply ℝ
        (mdifferentiableAt_of_mem_maximalAtlas he1 hx) v).trans <| by
        rw [← hD]
        -- As for `hL`: `v` is typed on `E` and not on the tangent space at `x`.
        rfl
  -- The chain rule through `e`, as a real chart.
  have hdf (v : E) : mvfderiv 𝓘(ℝ, E) f x v = fderiv ℝ (f ∘ e.symm) (e x) (D v) := by
    have h := ((e.toPartialDiffeomorph (IsManifold.maximalAtlas_subset_restrictScalars ℝ he1)
      ).mvfderiv_apply_eq_fderiv_comp_symm one_ne_zero (by simpa using hx) f v)
    rwa [e.coe_toPartialDiffeomorph_symm, e.coe_toPartialDiffeomorph, hDe] at h
  have hDI (v : E) : D (Complex.I • v) = Complex.I • D v := D.map_smul _ v
  rw [isManifoldLeviPosLevelAt_iff, isLeviPosLevelAt_iff]
  refine ⟨fun h u hu h1 h2 ↦ ?_, fun h v hv h1 h2 ↦ ?_⟩
  · obtain ⟨v, rfl⟩ := D.surjective u
    rw [hL]
    exact h v (by simpa using hu) (by rwa [hdf]) (by rwa [hdf, hDI])
  · rw [← hL]
    exact h (D v) (by simpa using hv) (by rwa [← hdf]) (by rwa [← hDI, ← hdf])

/-- **The Levi form of a multiple of `f` on the complex tangencies of `{f = 0}`.** Let `f` vanish
at `x`, and let `g` agree with `a * f` near `x`, for `f` and `a` of class `C²` at `x`. On vectors
`v`, `w` in the complex tangent space of `{f = 0}` at `x`, that is with
`df(v) = df(i v) = df(w) = df(i w) = 0`, the Levi form of `g` at `x` is `a x` times that of
`f`. -/
theorem manifoldLeviForm_apply_of_eventuallyEq_mul {f g a : M → ℝ} {x : M}
    (hf : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 f x) (ha : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 a x)
    (hfx : f x = 0) (hg : g =ᶠ[𝓝 x] a * f) {v w : E}
    (hv : mvfderiv 𝓘(ℝ, E) f x v = 0) (hIv : mvfderiv 𝓘(ℝ, E) f x (Complex.I • v) = 0)
    (hw : mvfderiv 𝓘(ℝ, E) f x w = 0) (hIw : mvfderiv 𝓘(ℝ, E) f x (Complex.I • w) = 0) :
    manifoldLeviForm E g x v w = a x * manifoldLeviForm E f x v w := by
  rw [manifoldLeviForm_congr_of_eventuallyEq hg, manifoldLeviForm_mul_apply ha hf v w, hfx,
    (StrongDual.extendRCLike_apply_eq_zero_iff _ v).2 ⟨hv, hIv⟩,
    (StrongDual.extendRCLike_apply_eq_zero_iff _ w).2 ⟨hw, hIw⟩]
  simp

/-- **The Levi form of a level does not depend on the defining function.** Let `f` and `g` be
`C³` at `x`, with `f x = 0`, `df_x ≠ 0`, `dg_x = c • df_x`, and `g = 0` near `x` wherever
`f = 0`. On vectors `v`, `w` in the complex tangent space of `{f = 0}` at `x`, that is with
`df(v) = df(i v) = df(w) = df(i w) = 0`, the Levi form of `g` at `x` is `c` times that of `f`. -/
theorem manifoldLeviForm_apply_of_mvfderiv_eq_smul [CompleteSpace E] {f g : M → ℝ} {x : M}
    (hf : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 3 f x) (hg : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 3 g x)
    (hfx : f x = 0) (hf' : mvfderiv 𝓘(ℝ, E) f x ≠ 0) {c : ℝ}
    (hgf : mvfderiv 𝓘(ℝ, E) g x = c • mvfderiv 𝓘(ℝ, E) f x)
    (hfg : ∀ᶠ y in 𝓝 x, f y = 0 → g y = 0) {v w : E}
    (hv : mvfderiv 𝓘(ℝ, E) f x v = 0) (hIv : mvfderiv 𝓘(ℝ, E) f x (Complex.I • v) = 0)
    (hw : mvfderiv 𝓘(ℝ, E) f x w = 0) (hIw : mvfderiv 𝓘(ℝ, E) f x (Complex.I • w) = 0) :
    manifoldLeviForm E g x v w = c * manifoldLeviForm E f x v w := by
  obtain ⟨a, ha, hga, hax⟩ :=
    hf.exists_contMDiffAt_eventuallyEq_mul_of_mvfderiv_eq_smul (n := 2) hg hfx hf' hgf hfg
  rw [manifoldLeviForm_apply_of_eventuallyEq_mul (hf.of_le (by norm_num)) ha hfx hga hv hIv hw
    hIw, hax]

/-- **Positivity of the Levi form on the complex tangencies of `{f = 0}` is kept by a positive
factor.** Let `f` and `a` be `C²` at `x`, with `f x = 0` and `a x > 0`. Then the Levi form of
`a * f` at `x` is positive on the complex tangencies of the level of `a * f` iff that of `f` is
positive on those of the level of `f`.

The hypothesis `f x = 0` cannot be dropped. Without it, the level of `a * f` through `x` is not
that of `f`: the differential `a x • df_x + f x • da_x` of `a * f` has another kernel, and the
Levi form of `a * f` gains the term `f x` times that of `a`. -/
theorem isManifoldLeviPosLevelAt_mul_iff_of_eq_zero {f a : M → ℝ} {x : M}
    (hf : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 f x) (ha : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 a x)
    (hfx : f x = 0) (hax : 0 < a x) :
    IsManifoldLeviPosLevelAt E (a * f) x ↔ IsManifoldLeviPosLevelAt E f x := by
  have hd : mvfderiv 𝓘(ℝ, E) (a * f) x = a x • mvfderiv 𝓘(ℝ, E) f x := by
    rw [mvfderiv_mul (ha.mdifferentiableAt two_ne_zero) (hf.mdifferentiableAt two_ne_zero), hfx,
      zero_smul, add_zero]
  have hdaf (u : TangentSpace 𝓘(ℝ, E) x) :
      mvfderiv 𝓘(ℝ, E) (a * f) x u = 0 ↔ mvfderiv 𝓘(ℝ, E) f x u = 0 := by
    rw [hd, smul_apply, smul_eq_zero, or_iff_right hax.ne']
  rw [isManifoldLeviPosLevelAt_iff, isManifoldLeviPosLevelAt_iff]
  refine forall_congr' fun v ↦ imp_congr_right fun _ ↦ ?_
  refine imp_congr_ctx (hdaf v) fun hv ↦ imp_congr_ctx (hdaf _) fun hIv ↦ ?_
  rw [manifoldLeviForm_apply_of_eventuallyEq_mul hf ha hfx EventuallyEq.rfl hv hIv hv hIv,
    Complex.re_ofReal_mul, mul_pos_iff_of_pos_left hax]

/-- **Positivity of the Levi form on the complex tangencies of a level does not depend on the
defining function.** Let `f` and `g` be `C³` at `x`, with `f x = 0`, `df_x ≠ 0`,
`dg_x = c • df_x` for some `c > 0`, and `g = 0` near `x` wherever `f = 0`. Then the Levi form of
`g` at `x` is positive on the complex tangencies of the level of `g` iff that of `f` is positive
on those of the level of `f`. -/
theorem isManifoldLeviPosLevelAt_iff_of_mvfderiv_eq_smul [CompleteSpace E] {f g : M → ℝ}
    {x : M} (hf : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 3 f x) (hg : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 3 g x)
    (hfx : f x = 0) (hf' : mvfderiv 𝓘(ℝ, E) f x ≠ 0) {c : ℝ} (hc : 0 < c)
    (hgf : mvfderiv 𝓘(ℝ, E) g x = c • mvfderiv 𝓘(ℝ, E) f x)
    (hfg : ∀ᶠ y in 𝓝 x, f y = 0 → g y = 0) :
    IsManifoldLeviPosLevelAt E g x ↔ IsManifoldLeviPosLevelAt E f x := by
  obtain ⟨a, ha, hga, rfl⟩ :=
    hf.exists_contMDiffAt_eventuallyEq_mul_of_mvfderiv_eq_smul (n := 2) hg hfx hf' hgf hfg
  rw [← isManifoldLeviPosLevelAt_mul_iff_of_eq_zero (hf.of_le (by norm_num)) ha hfx hc]
  exact ⟨fun h ↦ h.congr_of_eventuallyEq hga.symm, fun h ↦ h.congr_of_eventuallyEq hga⟩

/-- Adding a constant on the right to `f` does not change whether its Levi form is positive on
the complex tangencies of its level through `x`. -/
@[simp]
theorem isManifoldLeviPosLevelAt_add_const_iff {f : M → ℝ} {x : M} (c : ℝ) :
    IsManifoldLeviPosLevelAt E (fun y ↦ f y + c) x ↔ IsManifoldLeviPosLevelAt E f x := by
  simp only [isManifoldLeviPosLevelAt_iff, mvfderiv_add_const, manifoldLeviForm_add_const]

/-- Adding a constant on the left to `f` does not change whether its Levi form is positive on
the complex tangencies of its level through `x`. -/
@[simp]
theorem isManifoldLeviPosLevelAt_const_add_iff {f : M → ℝ} {x : M} (c : ℝ) :
    IsManifoldLeviPosLevelAt E (fun y ↦ c + f y) x ↔ IsManifoldLeviPosLevelAt E f x := by
  simp only [isManifoldLeviPosLevelAt_iff, mvfderiv_const_add, manifoldLeviForm_const_add]

/-- Subtracting a constant from `f` does not change whether its Levi form is positive on the
complex tangencies of its level through `x`. -/
@[simp]
theorem isManifoldLeviPosLevelAt_sub_const_iff {f : M → ℝ} {x : M} (c : ℝ) :
    IsManifoldLeviPosLevelAt E (fun y ↦ f y - c) x ↔ IsManifoldLeviPosLevelAt E f x := by
  simp only [isManifoldLeviPosLevelAt_iff, mvfderiv_sub_const, manifoldLeviForm_sub_const]

/-! ### Convex reparametrizations of a defining function -/

/-- **Convex reparametrizations of a function with positive Levi form on its complex tangencies,
on a compact set.** Let `K` be compact and `f` be `C²` at each point of `K`, such that at each
point `x` of `K` the Levi form of `f` has positive real part on the nonzero vectors `v` with
`df(v) = df(i v) = 0`. Then there is `C ≥ 0` such that `g ∘ f` is strictly plurisubharmonic at
every point of `K`, for every function `g : ℝ → ℝ` that is `C²` at each point of `f '' K`, with
`0 < g'` and `C g' ≤ g''` there. Cieliebak–Eliashberg's Lemma 2.7 gives one such reparametrization
on a whole manifold whose levels are compact; this statement holds on a compact set only. -/
theorem exists_isManifoldStrictlyPlurisubharmonicAt_comp_of_isCompact [FiniteDimensional ℂ E]
    [IsManifold 𝓘(ℂ, E) 2 M] {f : M → ℝ} {K : Set M} (hK : IsCompact K)
    (hf : ∀ x ∈ K, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 f x)
    (hL : ∀ x ∈ K, IsManifoldLeviPosLevelAt E f x) :
    ∃ C, 0 ≤ C ∧ ∀ g : ℝ → ℝ, (∀ t ∈ f '' K, ContDiffAt ℝ 2 g t) →
      (∀ t ∈ f '' K, 0 < deriv g t) → (∀ t ∈ f '' K, C * deriv g t ≤ iteratedDeriv 2 g t) →
      ∀ x ∈ K, IsManifoldStrictlyPlurisubharmonicAt E (g ∘ f) x := by
  -- `Q x v = df(v)² + df(i v)²`, and `P x c` says that `Re L_f(v, v) + c Q(v) > 0` at `x` for
  -- `v ≠ 0`.
  set Q : M → E → ℝ := fun x v ↦
    mvfderiv 𝓘(ℝ, E) f x v ^ 2 + mvfderiv 𝓘(ℝ, E) f x (Complex.I • v) ^ 2
  have hQ0 (x : M) (v : E) : 0 ≤ Q x v := by positivity
  set P : M → ℝ → Prop := fun x c ↦
    ∀ v : E, v ≠ 0 → 0 < (manifoldLeviForm E f x v v).re + c * Q x v
  have hPmono {x : M} {c c' : ℝ} (hc : c ≤ c') (h : P x c) : P x c' := fun v hv ↦ by
    have := h v hv
    have := hQ0 x v
    nlinarith
  -- If `P x c` with `c > 0`, then `P y c` for `y` near `x`: `exp (4 c f)` is strictly
  -- plurisubharmonic at `x`, hence near `x`.
  have hφc (c : ℝ) : ContDiff ℝ 2 fun t : ℝ ↦ Real.exp (4 * c * t) := by fun_prop
  have hnhds (x : M) (hx : x ∈ K) (c : ℝ) (hc : 0 < c) (h : P x c) : ∀ᶠ y in 𝓝 x, P y c := by
    have hfx : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 f y :=
      (contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 (hf x hx)
    have hexp (y : M) (hy : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 f y) (v : E) :
        (manifoldLeviForm E ((fun t ↦ Real.exp (4 * c * t)) ∘ f) y v v).re =
          4 * c * Real.exp (4 * c * f y) * ((manifoldLeviForm E f y v v).re + c * Q y v) := by
      rw [re_manifoldLeviForm_scalar_comp_apply_self (hφc c).contDiffAt hy v,
        iteratedDeriv_exp_const_mul, ← iteratedDeriv_one, iteratedDeriv_exp_const_mul]
      ring
    have hx' : IsManifoldStrictlyPlurisubharmonicAt E ((fun t ↦ Real.exp (4 * c * t)) ∘ f) x := by
      rw [isManifoldStrictlyPlurisubharmonicAt_iff]
      intro v hv
      rw [hexp x (hf x hx)]
      exact mul_pos (by positivity) (h v hv)
    filter_upwards [hx'.eventually ((hφc c).contDiffAt.comp_contMDiffAt (hf x hx)), hfx]
      with y hy hyf v hv
    have := (isManifoldStrictlyPlurisubharmonicAt_iff.1 hy) v hv
    rw [hexp y hyf] at this
    exact pos_of_mul_pos_right this (by positivity)
  -- At each point some `n` gives `P x n`, and then `P y (n + 1)` near `x`; by compactness, a
  -- single `n` serves all of `K`.
  obtain ⟨n, hn⟩ := hK.exists_forall_of_forall_exists_eventually (r := (· ≤ ·))
    (p := fun (n : ℕ) y ↦ P y n) (fun _ _ h _ hy ↦ hPmono (by exact_mod_cast h) hy)
    fun x hx ↦ by
      obtain ⟨n, hn⟩ := (tendsto_natCast_atTop_atTop.eventually
        (eventually_forall_re_manifoldLeviForm_add_mul_pos
          (isManifoldLeviPosLevelAt_iff.1 (hL x hx)))).exists
      exact ⟨n + 1, nhdsWithin_le_nhds <| by
        exact_mod_cast hnhds x hx (n + 1) (by positivity) (hPmono (by simp) hn)⟩
  -- With `g' > 0` and `4 n g' ≤ g''`, the Levi form of `g ∘ f` is at least `g'` times
  -- `Re L_f(v, v) + n Q(v)`.
  refine ⟨4 * n, by positivity, fun g hg hg' hg'' x hx ↦ ?_⟩
  rw [isManifoldStrictlyPlurisubharmonicAt_iff]
  intro v hv
  have h := mul_add_le_re_manifoldLeviForm_scalar_comp_apply_self
    (hg _ (mem_image_of_mem f hx)) (hf x hx) (hg'' _ (mem_image_of_mem f hx)) v
  rw [mul_div_cancel_left₀ _ four_ne_zero] at h
  exact (mul_pos (hg' _ (mem_image_of_mem f hx)) (hn x hx v hv)).trans_le h

/-- **A convex function of a defining function near a compact piece of its zero level, read
through a partial diffeomorphism.** Let `Φ` be a smooth partial diffeomorphism from a real normed
space `F` to `M`, let `H ⊆ Φ.source` be compact, and let `ℓ` be a `C²` function on `F` such that
at each zero `p ∈ H` of `ℓ` the Levi form of `ℓ ∘ Φ⁻¹` at `Φ p` is positive on the complex
tangencies of its level. Then there are `A > 0` and `τ > 0` such that `exp (A ℓ) ∘ Φ⁻¹` is
strictly plurisubharmonic at `Φ p` for every `p ∈ H` with `|ℓ p| ≤ τ`.
Unlike Cieliebak–Eliashberg's Proposition 3.38, it gives no normalization of the gradient and no
bounds on the moduli of convexity. -/
theorem exists_isManifoldStrictlyPlurisubharmonicAt_exp_comp_symm_of_isCompact
    [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) 2 M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Φ : PartialDiffeomorph 𝓘(ℝ, F) 𝓘(ℝ, E) F M ∞) {H : Set F} (hH : IsCompact H)
    (hHΦ : H ⊆ Φ.source) {ℓ : F → ℝ} (hℓ : ContDiff ℝ 2 ℓ)
    (hlev : ∀ p ∈ H, ℓ p = 0 → IsManifoldLeviPosLevelAt E (ℓ ∘ Φ.symm) (Φ p)) :
    ∃ A > 0, ∃ τ > 0, ∀ p ∈ H, |ℓ p| ≤ τ →
      IsManifoldStrictlyPlurisubharmonicAt E ((fun y ↦ Real.exp (A * y)) ∘ ℓ ∘ Φ.symm) (Φ p) := by
  have hcomp {f : F → ℝ} (hf : ContDiff ℝ 2 f) {x : M} (hx : x ∈ Φ.target) :
      ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 (f ∘ Φ.symm) x :=
    hf.contMDiff.contMDiffAt.comp _
      ((Φ.symm.contMDiffAt hx).of_le (by simp))
  -- The image `K` of the zeros of `ℓ` in `H` is compact, and `ℓ ∘ Φ⁻¹` has `J`-convex levels
  -- at its points; so `exp (A ℓ) ∘ Φ⁻¹` is strictly plurisubharmonic on `K` for large `A`.
  have hK : IsCompact (Φ '' (H ∩ ℓ ⁻¹' {0})) :=
    Φ.isCompact_image_of_subset_source
      (hH.inter_right (isClosed_singleton.preimage hℓ.continuous)) (inter_subset_left.trans hHΦ)
  have hKt : ∀ x ∈ Φ '' (H ∩ ℓ ⁻¹' {0}), x ∈ Φ.target := by
    rintro _ ⟨p, hp, rfl⟩
    exact Φ.map_source (hHΦ hp.1)
  obtain ⟨C, hC, hCg⟩ := exists_isManifoldStrictlyPlurisubharmonicAt_comp_of_isCompact hK
    (f := ℓ ∘ Φ.symm) (fun x hx ↦ hcomp hℓ (hKt x hx)) (by
      rintro _ ⟨p, ⟨hp, hp0⟩, rfl⟩
      exact hlev p hp hp0)
  have hA : 0 < C + 1 := by positivity
  set g : ℝ → ℝ := fun y ↦ 0 + 1 * Real.exp ((C + 1) * y) with hgdef
  have hgs : ContDiff ℝ 2 g := by fun_prop
  have hg := hCg g (fun _ _ ↦ hgs.contDiffAt)
    (fun y _ ↦ by rw [hgdef, Real.deriv_const_add_mul_exp]; positivity)
    (fun y _ ↦ Real.mul_deriv_le_iteratedDeriv_two_const_add_mul_exp zero_le_one hA.le
      (by linarith) y)
  -- By openness, it is so on an open set `O ⊇ K`, which contains `Φ p` wherever `|ℓ p|` is small.
  set O := interior {x : M | IsManifoldStrictlyPlurisubharmonicAt E (g ∘ ℓ ∘ Φ.symm) x}
  obtain ⟨τ, hτ, hτO⟩ := hH.exists_pos_forall_mem_of_norm_le hℓ.continuous.continuousOn
    continuousOn_id
      (Φ.isOpen_inter_preimage (isOpen_interior (s := _)))
    fun p hp h0 ↦ ⟨hHΦ hp, mem_interior_iff_mem_nhds.2 ((hg _ ⟨p, ⟨hp, h0⟩, rfl⟩).eventually
      (hcomp (hgs.comp hℓ) (hKt _ ⟨p, ⟨hp, h0⟩, rfl⟩)))⟩
  refine ⟨C + 1, hA, τ, hτ, fun p hp hpτ ↦ ?_⟩
  have := interior_subset (hτO p hp p (by simpa using hpτ) (by simpa using hτ.le)).2
  simpa [hgdef] using this

/-- **Making a defining function strictly plurisubharmonic along a compact piece of its zero
level.** Let `K` be compact, and `F` be `C²` at the points of `K`, vanish on `K`, and have Levi
form positive on the complex tangencies of its level at each point of `K`. Then there is `C > 0`
such that `F (1 + C F)` is strictly plurisubharmonic at every point of `K`. -/
theorem exists_isManifoldStrictlyPlurisubharmonicAt_mul_one_add_mul [FiniteDimensional ℂ E]
    [IsManifold 𝓘(ℂ, E) 2 M] {F : M → ℝ} {K : Set M} (hK : IsCompact K)
    (hF : ∀ x ∈ K, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 F x)
    (hF0 : ∀ x ∈ K, F x = 0) (hL : ∀ x ∈ K, IsManifoldLeviPosLevelAt E F x) :
    ∃ C > 0, ∀ x ∈ K, IsManifoldStrictlyPlurisubharmonicAt E (fun y ↦ F y * (1 + C * F y)) x := by
  obtain ⟨C₀, hC₀, hC₀g⟩ := exists_isManifoldStrictlyPlurisubharmonicAt_comp_of_isCompact hK hF hL
  -- With `g t = t (1 + C t)`, `g' (0) = 1` and `g'' = 2 C ≥ C₀`.
  set C : ℝ := C₀ / 2 + 1 with hC
  set g : ℝ → ℝ := fun t ↦ t * (1 + C * t) with hg
  have hgd (t : ℝ) : HasDerivAt g (1 + 2 * C * t) t := by
    have := (hasDerivAt_id' t).mul (((hasDerivAt_id' t).const_mul C).const_add 1)
    convert this using 1
    ring
  have hg' : deriv g = fun t ↦ 1 + 2 * C * t := funext fun t ↦ (hgd t).deriv
  have hg'' (t : ℝ) : iteratedDeriv 2 g t = 2 * C := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hg']
    simp
  have hFimg {t : ℝ} (ht : t ∈ F '' K) : t = 0 := by
    obtain ⟨x, hx, rfl⟩ := ht
    exact hF0 x hx
  exact ⟨C, by positivity, hC₀g g (fun _ _ ↦ (by fun_prop : ContDiff ℝ 2 g).contDiffAt)
    (fun t ht ↦ by simp [hg', hFimg ht]) (fun t ht ↦ by rw [hg'', hg', hFimg ht, hC]; linarith)⟩

/-- **Convex reparametrizations on a compact subset of a complex vector space.** Let `K` be a
compact subset of a finite-dimensional complex normed space `V`, and `f : V → ℝ` be `C²` at each
point of `K`, with Levi form positive on the complex tangencies of its level at each point of
`K`. Then there is `C ≥ 0` such that `g ∘ f` is strictly plurisubharmonic at every point of `K`,
for every `g : ℝ → ℝ` that is `C²` at each point of `f '' K`, with `0 < g'` and `C g' ≤ g''`
there. -/
theorem exists_isStrictlyPlurisubharmonicAt_comp_of_isCompact {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] {f : V → ℝ} {K : Set V}
    (hK : IsCompact K) (hf : ∀ x ∈ K, ContDiffAt ℝ 2 f x)
    (hL : ∀ x ∈ K, IsLeviPosLevelAt f x) :
    ∃ C, 0 ≤ C ∧ ∀ g : ℝ → ℝ, (∀ t ∈ f '' K, ContDiffAt ℝ 2 g t) →
      (∀ t ∈ f '' K, 0 < deriv g t) → (∀ t ∈ f '' K, C * deriv g t ≤ iteratedDeriv 2 g t) →
      ∀ x ∈ K, IsStrictlyPlurisubharmonicAt (g ∘ f) x := by
  obtain ⟨C, hC, h⟩ := exists_isManifoldStrictlyPlurisubharmonicAt_comp_of_isCompact (E := V)
    hK (fun x hx ↦ (hf x hx).contMDiffAt)
    (fun x hx ↦ isManifoldLeviPosLevelAt_iff_isLeviPosLevelAt.2 (hL x hx))
  exact ⟨C, hC, fun g hg hg' hg'' x hx ↦
    isManifoldStrictlyPlurisubharmonicAt_iff_isStrictlyPlurisubharmonicAt.1 (h g hg hg' hg'' x hx)⟩

/-! ### The contact structure of a J-convex level -/

variable [IsManifold 𝓘(ℂ, E) ∞ M]
  {F H S : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} [TopologicalSpace S] [ChartedSpace H S]

/-- **The complex tangencies of a hypersurface in a level are the kernel of `λ_f`.** Let
`ι : S → M` be a smooth map from a manifold of one dimension less, and `s` a point such that
`ι` maps a neighbourhood of `s` into the level `f ⁻¹' {c}`, the differential of `ι` at `s` is
injective, and `ι s` is a regular point of `f`. A vector `v` at `s` lies in the kernel of
`ι^* λ_f`, for `λ_f = -df ∘ J`, iff `i dι(v)` lies in the image of `dι`. -/
theorem mem_kerDistribution_mpullback_covectorComplexStructure_iff [IsManifold I 2 S]
    {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯} {c : ℝ} [FiniteDimensional ℂ E] {ι : S → M}
    (hι : ContMDiff I 𝓘(ℝ, E) ∞ ι) (hdim : finrank ℝ F + 1 = finrank ℝ E) {s : S}
    (hιc : ∀ᶠ s' in 𝓝 s, f (ι s') = c) (hιs : Function.Injective (mfderiv I 𝓘(ℝ, E) ι s))
    (hreg : IsRegularPoint 𝓘(ℝ, E) 𝓘(ℝ) f (ι s)) (v : TangentSpace I s) :
    v ∈ (SmoothForm.mpullback ι hι ((ofComplexManifold E M).covectorComplexStructure
        (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction f)))).kerDistribution s ↔
      Complex.I • (show E from mfderiv I 𝓘(ℝ, E) ι s v) ∈
        (mfderiv I 𝓘(ℝ, E) ι s).range := by
  have hrange := hreg.range_mfderiv_eq_ker_mfderiv hιc hιs (by simpa using hdim)
  rw [SmoothForm.mem_kerDistribution, SmoothForm.mpullback_apply_one, hrange, ← ker_mvfderiv,
    covectorComplexStructure_ofComplexManifold_mextDerivₗ_apply]
  exact neg_eq_zero.trans LinearMap.mem_ker.symm

/-- **A J-convex level carries a contact form.** Let `ι : S → M` be a smooth immersion of a
manifold of one dimension less, with image in a J-convex level `f ⁻¹' {c}`. Then the pullback
`ι^* λ_f` of `λ_f = -df ∘ J` is a contact form on `S`. -/
theorem IsJConvexLevel.isContactForm_mpullback [IsManifold I 2 S] [FiniteDimensional ℂ E]
    {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯} {c : ℝ} (hf : IsJConvexLevel E f c) {ι : S → M}
    (hι : ContMDiff I 𝓘(ℝ, E) ∞ ι) (hιc : ∀ s, f (ι s) = c)
    (hιs : ∀ s, Function.Injective (mfderiv I 𝓘(ℝ, E) ι s))
    (hdim : finrank ℝ F + 1 = finrank ℝ E) :
    (SmoothForm.mpullback ι hι ((ofComplexManifold E M).covectorComplexStructure
      (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction f)))).IsContactForm := by
  have : FiniteDimensional ℝ E := .complexToReal E
  refine SmoothForm.isContactForm_iff_forall_isContactFormAt.2 fun s ↦ ?_
  rw [SmoothForm.coe_mpullback]
  set x := ι s
  have hfx := hf.isManifoldStrictlyPlurisubharmonicAt x (hιc s)
  have hαv (v : E) : _ = -mvfderiv 𝓘(ℝ, E) f x (Complex.I • v) :=
    covectorComplexStructure_ofComplexManifold_mextDerivₗ_apply f x v
  set α := (ofComplexManifold E M).covectorComplexStructure
    (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction f))
  set σ := mextDerivₗ 𝓘(ℝ, E) 1 α with hσ_def
  -- `ω_f` is nondegenerate at `x`: its flat map there is invertible, hence injective.
  have hσ : ∀ v : TangentSpace 𝓘(ℝ, E) x, (∀ w, σ.val x ![v, w] = 0) → v = 0 := fun _ ↦
    SmoothTwoForm.eq_zero_of_forall_val_apply_eq_zero
      (isInvertible_flat_mextDerivₗ_covectorComplexStructure hfx).injective
  -- The vector `z` with `ι_z ω_f = λ_f` at `x`.
  obtain ⟨z, hz⟩ : ∃ z : E, ∀ v : E, σ.val x ![z, v] = α.val x ![v] :=
    (SmoothTwoForm.exists_forall_val_apply_eq σ hσ (SmoothForm.degreeOneEquiv α x)).imp
      fun z hz v ↦ (hz v).trans (SmoothForm.degreeOneEquiv_apply_apply_vec α x v)
  refine isContactFormAt_mpullback hdim ((hι s).of_le (by simp)) (hιs s) hσ
    ((α.contMDiff x).of_le (by simp)) (by rw [hσ_def, mextDerivₗ_apply]) ?_ hz
  -- `z` is transverse: `df(z) = λ_f(i z) = ω_f(z, i z)`, which is positive unless `z = 0`, and
  -- `z ≠ 0` since `λ_f` does not vanish at `x`.
  intro hzr
  have hdz : mvfderiv 𝓘(ℝ, E) f x z = 0 := by
    have :=
      range_mfderiv_le_ker_mfderiv_of_eventually_eq (J := 𝓘(ℝ)) (Eventually.of_forall hιc) hzr
    rw [← ker_mvfderiv] at this
    exact this
  by_cases hz0 : z = 0
  · refine isRegularPoint_iff_mvfderiv_ne_zero.1 (hf.isRegularValue.isRegularPoint (hιc s))
      (ContinuousLinearMap.ext fun (v : E) ↦ ?_)
    have h1 := (hz (-(Complex.I • v))).trans (hαv (-(Complex.I • v)))
    have h0 : σ.val x ![z, -(Complex.I • v)] = 0 :=
      (σ.val x).map_coord_zero 0 hz0
    rw [h0, smul_neg, Complex.I_smul_I_smul, _root_.neg_neg, eq_comm,
      neg_eq_zero] at h1
    exact h1
  · have h1 := ((isManifoldStrictlyPlurisubharmonicAt_iff_forall_pos f x).1 hfx z hz0).trans_eq
      ((hz (Complex.I • z)).trans (hαv _))
    rw [Complex.I_smul_I_smul,
      show mvfderiv 𝓘(ℝ, E) f x (-z) = -mvfderiv 𝓘(ℝ, E) f x z from map_neg _ z,
      _root_.neg_neg] at h1
    exact h1.ne' hdz

end SymplecticGeometry

end
