/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.TwoForm

import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Smooth
import SymplecticGeometry.Topology.Algebra.Module.Alternating.Basic
import TauCeti.Geometry.Symplectic.ExistsCompatible
import SymplecticGeometry.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Nondegenerate two-forms and maps between manifolds

This file shows that a smooth two-form is nondegenerate exactly when it is nondegenerate on each
tangent space, that a map pulling a form back to a nondegenerate one is an immersion, how the
symplectic form at a point reads on differentials, that a manifold with a nondegenerate two-form
has even dimension, and how pull-backs act on constant symplectic forms on vector spaces. It also
defines when a map into a vector space pulls a constant symplectic form back to a given two-form on
a set, the condition that Darboux charts satisfy on their source.

A map that pulls `ω₁` back to a form `ω₀` at a point where `ω₀` is nondegenerate, with no
assumption on `ω₁`, is an immersion there
(`TauCeti.SmoothTwoForm.injective_mfderiv_of_mpullback_apply_eq`): a vector in the kernel of its
differential pairs to zero under `ω₀` with every vector. The proof is that of Tau Ceti's
`TauCeti.SmoothTwoForm.IsNondegenerate.injective_mvfderiv`, for maps into a manifold rather than
a vector space.

## Main definitions

* `TauCeti.SmoothTwoForm.IsConstPullbackOn σ form₀ φ s`: at every point `x` of `s`,
  `σ_x v w = form₀ (dφ_x v) (dφ_x w)` for all tangent vectors `v` and `w` at `x`. It asks no
  finite dimension of the target.

## Main results

* `TauCeti.SmoothTwoForm.isNondegenerate_def`: a smooth two-form is nondegenerate exactly when
  it is nondegenerate on each tangent space. Tau Ceti does not expose the body of
  `TauCeti.SmoothTwoForm.IsNondegenerate`, so the converse of its
  `TauCeti.SmoothTwoForm.IsNondegenerate.nondegenerate_bilinFormAt` needs this lemma.
* `TauCeti.SmoothTwoForm.injective_mfderiv_of_mpullback_apply_eq`.
* `TauCeti.SmoothTwoForm.IsNondegenerate.symplecticFormAt_mfderiv_mfderiv`: the symplectic form
  of `ω₁` at `f x₀` on two differentials of `f` is the pull-back `f^* ω₁` at `x₀`.
* `TauCeti.SmoothTwoForm.IsNondegenerate.even_finrank`: a nonempty manifold with a nondegenerate
  two-form has a model space of even dimension, by Tau Ceti's `TauCeti.SymplecticForm.even_finrank`
  at any point.
* `TauCeti.SmoothTwoForm.IsSymplectic.isSymplectic_mpullback_of_isLocalDiffeomorph`: a smooth
  local diffeomorphism pulls a symplectic form back to a symplectic form, with no surjectivity.
* `TauCeti.SmoothTwoForm.isSymplectic_of_subsingleton`: on a manifold modelled on a
  zero-dimensional space, every smooth two-form is symplectic.
* `TauCeti.SmoothTwoForm.Tames.add`: the sum of two forms that tame an almost complex structure
  tames it, the companion of Tau Ceti's `TauCeti.SmoothTwoForm.Tames.smul`.
* `TauCeti.SymplecticForm.constSmooth_val_apply_pair`: at every point, the constant form
  `σ.constSmooth` takes the pair `![a, b]` to `σ a b`.
* `TauCeti.SymplecticForm.fromTangentSpace_constSmooth_val_apply_pair`: the same for a pair of
  tangent vectors, read in `V` through `NormedSpace.fromTangentSpace`.
* `TauCeti.SymplecticForm.mpullback_constSmooth_apply_eq_iff`: between two vector spaces with
  constant symplectic forms, a map pulls one form back to the other at a point if and only if its
  derivative there carries the first form to the second.
* `TauCeti.SymplecticForm.eval₂_mpullback_snd_constSmooth`: the pullback of a constant form along
  the projection `A × V → V` pairs two vectors by the form on their components in `V`.
-/

public section

open scoped Manifold ContDiff

namespace TauCeti.SmoothTwoForm

variable {E₀ H₀ M₀ E₁ H₁ M₁ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀} [TopologicalSpace M₀]
  [ChartedSpace H₀ M₀] [IsManifold I₀ ∞ M₀] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁} [TopologicalSpace M₁]
  [ChartedSpace H₁ M₁] [IsManifold I₁ ∞ M₁]

/-- A smooth two-form is nondegenerate exactly when its bilinear form on the tangent space at
each point is nondegenerate. -/
theorem isNondegenerate_def {σ : SmoothTwoForm I₀ M₀} :
    σ.IsNondegenerate ↔ ∀ x, (σ.bilinFormAt x).Nondegenerate :=
  ⟨IsNondegenerate.nondegenerate_bilinFormAt,
    fun h ↦ isNondegenerate_iff_forall_ker_bilinFormAt_eq_bot.2 fun x ↦ (h x).ker_eq_bot⟩

/-- A map `f : M₀ → M₁` that pulls `ω₁` back to `ω₀` at a point `x₀` where `ω₀` is nondegenerate
has injective differential at `x₀`. -/
theorem injective_mfderiv_of_mpullback_apply_eq {ω₀ : SmoothTwoForm I₀ M₀}
    {ω₁ : SmoothTwoForm I₁ M₁} {f : M₀ → M₁} {x₀ : M₀} (hω₀ : (ω₀.bilinFormAt x₀).Nondegenerate)
    (h : mpullback I₀ I₁ f ω₁.val x₀ = ω₀.val x₀) : Function.Injective (mfderiv I₀ I₁ f x₀) := by
  refine (injective_iff_map_eq_zero (mfderiv I₀ I₁ f x₀)).2 fun v hv ↦ hω₀.1 v fun w ↦ ?_
  rw [SmoothForm.bilinFormAt_apply, SmoothBundleForm.eval₂_apply, ← h, mpullback_apply]
  exact (ω₁.val (f x₀)).map_coord_zero 0 (by simp [hv])

/-- For a smooth map `f : M₀ → M₁` and a nondegenerate two-form `ω₁` on `M₁`, the symplectic
form of `ω₁` at `f x₀` on the differentials `df_{x₀} v` and `df_{x₀} w` is the pull-back
`(f^* ω₁)_{x₀}` on `v` and `w`. -/
theorem IsNondegenerate.symplecticFormAt_mfderiv_mfderiv {ω₁ : SmoothTwoForm I₁ M₁}
    (hω₁ : ω₁.IsNondegenerate) {f : M₀ → M₁} (hf : ContMDiff I₀ I₁ ∞ f) (x₀ : M₀)
    (v w : TangentSpace I₀ x₀) :
    hω₁.symplecticFormAt (f x₀) (mfderiv I₀ I₁ f x₀ v) (mfderiv I₀ I₁ f x₀ w) =
      (SmoothForm.mpullback f hf ω₁).bilinFormAt x₀ v w := by
  simp [IsNondegenerate.symplecticFormAt_apply]

/-- The model space of a nonempty manifold that carries a nondegenerate two-form has even
dimension. When the model space is infinite-dimensional, its `Module.finrank` is `0`. -/
theorem IsNondegenerate.even_finrank [Nonempty M₀] {ω₀ : SmoothTwoForm I₀ M₀}
    (hω₀ : ω₀.IsNondegenerate) : Even (Module.finrank ℝ E₀) := by
  by_cases hE : FiniteDimensional ℝ E₀
  · exact (hω₀.symplecticFormAt (Classical.arbitrary M₀)).even_finrank
  · simp [Module.finrank_of_infinite_dimensional hE]

/-- A smooth local diffeomorphism `f`, such as a diffeomorphism or the inclusion of an open
set, pulls a symplectic form back to a symplectic form. For a surjective `f`, Tau Ceti's
`IsLocalDiffeomorph.isSymplectic_mpullback_iff` also gives the converse. -/
theorem IsSymplectic.isSymplectic_mpullback_of_isLocalDiffeomorph {ω₁ : SmoothTwoForm I₁ M₁}
    (hω₁ : ω₁.IsSymplectic) {f : M₀ → M₁} (hf : IsLocalDiffeomorph I₀ I₁ ∞ f) :
    SmoothTwoForm.IsSymplectic (SmoothForm.mpullback f hf.contMDiff ω₁) :=
  ⟨hω₁.isClosed.mpullback f hf.contMDiff,
    hω₁.isNondegenerate.isNondegenerate_mpullback_of_isLocalDiffeomorph hf⟩

/-- On a manifold modelled on a zero-dimensional space, every smooth two-form is symplectic: it is
closed since there are no nonzero three-forms, and nondegenerate since the tangent spaces are
zero. -/
theorem isSymplectic_of_subsingleton [Subsingleton E₀] (ω₀ : SmoothTwoForm I₀ M₀) :
    ω₀.IsSymplectic :=
  ⟨SmoothForm.isClosed_of_finrank_le (by rw [Module.finrank_zero_of_subsingleton]; omega) ω₀,
    isNondegenerate_of_subsingleton ω₀⟩

/-- The sum of two smooth two-forms that tame a smooth almost complex structure `J` tames `J`. -/
theorem Tames.add {σ τ : SmoothTwoForm I₀ M₀} {J : SmoothAlmostComplexStructure I₀ M₀}
    (hσ : σ.Tames J) (hτ : τ.Tames J) : (σ + τ).Tames J :=
  tames_iff.2 fun x v hv ↦ by
    rw [SmoothBundleForm.eval₂_add]
    exact add_pos (tames_iff.1 hσ x v hv) (tames_iff.1 hτ x v hv)

section IsConstPullbackOn

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A map `φ` from `M` to a space `F` with a linear symplectic form `form₀` pulls the constant form
`form₀` back to the two-form `σ` at the points of `s`: `σ_x v w = form₀ (dφ_x v) (dφ_x w)` for every
`x ∈ s` and all tangent vectors `v` and `w` at `x`. A Darboux chart for `(σ, form₀)` is a partial
diffeomorphism `chart` with `σ.IsConstPullbackOn form₀ chart chart.source`. -/
structure IsConstPullbackOn (σ : SmoothTwoForm I M) (form₀ : SymplecticForm F) (φ : M → F)
    (s : Set M) : Prop where
  /-- At every point of `s`, `σ` is the pull-back of `form₀` along the derivative of `φ`. -/
  eval₂_eq : ∀ x ∈ s, ∀ v w : TangentSpace I x,
    σ.eval₂ x v w = form₀ (mvfderiv I φ x v) (mvfderiv I φ x w)

variable {σ : SmoothTwoForm I M} {form₀ : SymplecticForm F} {φ : M → F} {s t : Set M}

/-- `IsConstPullbackOn` unfolded. -/
theorem isConstPullbackOn_iff : σ.IsConstPullbackOn form₀ φ s ↔ ∀ x ∈ s,
    ∀ v w : TangentSpace I x, σ.eval₂ x v w = form₀ (mvfderiv I φ x v) (mvfderiv I φ x w) :=
  ⟨fun h ↦ h.eval₂_eq, fun h ↦ ⟨h⟩⟩

/-- The condition on a set implies it on every subset. -/
theorem IsConstPullbackOn.mono (h : σ.IsConstPullbackOn form₀ φ s) (hts : t ⊆ s) :
    σ.IsConstPullbackOn form₀ φ t :=
  ⟨fun x hx ↦ h.eval₂_eq x (hts hx)⟩

end IsConstPullbackOn

end TauCeti.SmoothTwoForm

namespace TauCeti.SymplecticForm

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- At every point `x`, the constant form `σ.constSmooth` takes the pair `![a, b]` to `σ a b`. -/
@[simp]
theorem constSmooth_val_apply_pair (σ : SymplecticForm V) (x a b : V) :
    σ.constSmooth.val x ![a, b] = σ a b :=
  (SmoothBundleForm.eval₂_apply _ _ _ _).symm.trans (constSmooth_apply σ x a b)

/-- At every point `x`, the constant form `σ.constSmooth` is the continuous alternating map `τ`
that takes each pair `![a, b]` to `σ a b`. -/
theorem constSmooth_val_eq {σ : SymplecticForm V} {τ : V [⋀^Fin 2]→L[ℝ] ℝ}
    (hτ : ∀ a b, τ ![a, b] = σ a b) (x : V) : σ.constSmooth.val x = τ :=
  ContinuousAlternatingMap.ext_fin_two fun a b ↦
    (σ.constSmooth_val_apply_pair x a b).trans (hτ a b).symm

/-- At every point `x`, the constant form `σ.constSmooth` takes a pair `![a, b]` of tangent vectors
at `x` to `σ` on `a` and `b` read in `V`. This is `constSmooth_val_apply_pair` for a pair typed in
`TangentSpace 𝓘(ℝ, V) x`, where `simp` and `rw` cannot use that lemma. -/
@[simp]
theorem fromTangentSpace_constSmooth_val_apply_pair (σ : SymplecticForm V) (x : V)
    (a b : TangentSpace 𝓘(ℝ, V) x) :
    σ.constSmooth.val x ![a, b] =
      σ (NormedSpace.fromTangentSpace x a) (NormedSpace.fromTangentSpace x b) :=
  (SmoothBundleForm.eval₂_apply _ _ _ _).symm.trans (fromTangentSpace_constSmooth_apply σ x a b)

/-- A map `f : V → W` pulls the constant form `σ₂.constSmooth` back to `σ₁.constSmooth` at `z` if
and only if its derivative at `z` carries `σ₁` to `σ₂`. -/
theorem mpullback_constSmooth_apply_eq_iff (σ₁ : SymplecticForm V) (σ₂ : SymplecticForm W)
    {f : V → W} {z : V} :
    mpullback 𝓘(ℝ, V) 𝓘(ℝ, W) f σ₂.constSmooth.val z = σ₁.constSmooth.val z ↔
      ∀ v w, σ₂ (fderiv ℝ f z v) (fderiv ℝ f z w) = σ₁ v w := by
  constructor
  · intro h v w
    have := (mpullback_apply_pair f σ₂.constSmooth.val z v w).symm.trans
      (congrArg (fun α ↦ α ![v, w]) h)
    -- The two sides are equal in the fiber `Bundle.Trivial V ℝ z`, which is `ℝ` by definition.
    simp only [mfderiv_eq_fderiv', fromTangentSpace_constSmooth_val_apply_pair,
      constSmooth_val_apply_pair, NormedSpace.fromTangentSpace_apply] at this
    exact this
  · intro h
    refine ContinuousAlternatingMap.ext_fin_two fun v w ↦ ?_
    simp only [mpullback_apply_pair, mfderiv_eq_fderiv',
      fromTangentSpace_constSmooth_val_apply_pair, NormedSpace.fromTangentSpace_apply]
    -- As above, the goal is an equality in `Bundle.Trivial V ℝ z`, which is `ℝ` by definition.
    exact h v w

/-- The pullback of the constant form `σ.constSmooth` along the projection `A × V → V` pairs two
vectors `(a₁, b₁)` and `(a₂, b₂)` to `σ b₁ b₂`. -/
theorem eval₂_mpullback_snd_constSmooth {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (σ : SymplecticForm V) (p : A × V) (a₁ a₂ : A) (b₁ b₂ : V) :
    (SmoothForm.mpullback Prod.snd contDiff_snd.contMDiff σ.constSmooth).eval₂ p (a₁, b₁)
      (a₂, b₂) = σ b₁ b₂ := by
  have hd (w : TangentSpace 𝓘(ℝ, A × V) p) : mvfderiv 𝓘(ℝ, A × V) Prod.snd p w = w.2 :=
    (mvfderiv_eq_fderiv_apply _ _ w).trans (by rw [fderiv_snd, ContinuousLinearMap.coe_snd'])
  refine (SmoothForm.eval₂_mpullback _ _ _ _ _ _).trans
    ((σ.eval₂_constSmooth_mfderiv_eq _ _ _ _).trans ?_)
  exact congrArg₂ (fun x y ↦ σ x y) (hd (a₁, b₁)) (hd (a₂, b₂))

end TauCeti.SymplecticForm

end
