/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.VectorBundle.Symplectic.ComplexStructure.Basic
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.CompatibleMetric
public import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Polar
import TauCeti.Topology.VectorBundle.Riemannian.Comparison

/-!
# The metric of a compatible pair on a manifold

Let `M` be a manifold modelled on a finite-dimensional space, `σ` a smooth two-form and `J` a
smooth almost complex structure on `M`, in the sense of Tau Ceti (`TauCeti.SmoothTwoForm` and
`TauCeti.SmoothAlmostComplexStructure`). When `σ` is compatible with `J`, the formula
`g_J(u, v) = σ(u, J v)` is a smooth Riemannian metric on `TM`, Tau Ceti's
`TauCeti.SmoothTwoForm.Compatible.metric`. Conversely, a Riemannian metric `g`
with `g(J u, J v) = g(u, v)` gives the two-form `g(J u, v)`, which is compatible with `J`. For a
fixed `J` these two constructions are inverse to each other.

Both are, up to Tau Ceti's characterization `TauCeti.SmoothTwoForm.Compatible.eq_metric_iff`, the
tangent-bundle case of the constructions of this library for a complex structure on
a vector bundle, `SymplecticGeometry.Bundle.ContMDiffTwoForm.Compatible.metric` and
`SymplecticGeometry.Bundle.ContMDiffComplexStructure.compatibleForm`, read through the
identifications `SymplecticGeometry.Bundle.ContMDiffTwoForm.tangentEquiv` of two-forms and
`SymplecticGeometry.Bundle.ContMDiffComplexStructure.tangentEquiv` of complex structures.

## Main definitions

* `TauCeti.SmoothTwoForm.Compatible.riemannianBundle`: the metric `g_J` of a compatible pair as a
  `RiemannianBundle` structure on the tangent spaces, for statements to install with `letI`.
  Once it is installed, Mathlib's instance `Bundle.instIsContMDiffRiemannianBundle` for
  `hc.metric` makes the tangent bundle a smooth Riemannian bundle.
* `TauCeti.SmoothAlmostComplexStructure.compatibleFormEquiv`: for a fixed `J`, the bijection
  `g ↦ g(J ·, ·)` from the Riemannian metrics compatible with `J` to the two-forms compatible
  with `J`, which are nondegenerate (`TauCeti.SmoothTwoForm.Compatible.isNondegenerate`).

## Main results

* `TauCeti.SmoothTwoForm.Compatible.metric_eq_tangentEquiv_symm_metric`: Tau Ceti's metric of a
  compatible pair is the metric of this library's bundle construction.
* `TauCeti.SmoothTwoForm.Compatible.metric_inner_apply_apply`: `g_J` is invariant under `J`.
* `TauCeti.SmoothTwoForm.Compatible.metric_inner_of_apply_eq_neg`: where `J Y = -X`,
  `g_J(X, ·) = -σ(Y, ·)` and `g_J(Y, ·) = σ(X, ·)`.
* `TauCeti.SmoothTwoForm.Compatible.symplecticFormAt_almostComplexStructureAt`: with `g_J`
  installed on the tangent spaces as `TauCeti.SmoothTwoForm.Compatible.riemannianBundle`, the
  pointwise symplectic form and almost complex structure satisfy `ω_x(u, J_x w) = ⟪u, w⟫`; Tau
  Ceti's `TauCeti.SmoothTwoForm.Compatible.inner_eq_eval₂` gives `⟪u, w⟫ = σ(u, J w)`.
* `TauCeti.SmoothTwoForm.Compatible.exists_eval₂_apply_le_mul_norm_sq`: on a compact set,
  `g_J(v, v) = σ(v, J v)` is at most a constant times `‖v‖ ^ 2` for any continuous Riemannian
  metric on `TM`, by Tau Ceti's `IsCompact.exists_bound_of_continuousOn_bilinear_bundle`.
* `TauCeti.SmoothAlmostComplexStructure.compatibleFormEquiv_apply_apply` (or `_apply_eval₂`) and
  `TauCeti.SmoothAlmostComplexStructure.compatibleFormEquiv_symm_apply_inner`: the two
  directions of the bijection are `σ(u, v) = g(J u, v)` and `g(u, v) = σ(u, J v)`.
* `TauCeti.SmoothAlmostComplexStructure.kahlerTwoForm_eq_compatibleFormEquiv`: Tau Ceti's Kähler
  form `TauCeti.SmoothAlmostComplexStructure.kahlerTwoForm` of the ambient `RiemannianBundle`
  metric is the form under the bijection of a compatible metric `g` that agrees with it.

For any `RiemannianBundle` metric on `TM` with `⟪u, v⟫ = σ(u, J v)`, the hypothesis of Tau Ceti's
`TauCeti.SmoothTwoForm.compatible_of_inner_eq`:

* `TauCeti.SmoothAlmostComplexStructure.apply_eq_mgradient_of_eval₂_eq`: if `σ(X, ·) = df_x`,
  then `J X` is the gradient of `f` at `x`.
* `TauCeti.SmoothAlmostComplexStructure.inner_apply_apply_of_inner_eq_mul` and
  `TauCeti.SmoothAlmostComplexStructure.norm_apply_of_inner_eq_mul`: if at a point `x` the metric
  is `c σ(·, J ·)` for a real `c`, then `J x` preserves it and its norm; the pointwise form, with a
  factor, of Tau Ceti's `TauCeti.SmoothAlmostComplexStructure.inner_apply_apply_of_inner_eq`.
* `TauCeti.SmoothTwoForm.norm_hamiltonianVectorField_of_inner_eq`: `‖X_f(x)‖ = ‖df_x‖`.
* `TauCeti.SmoothTwoForm.val_eq_alternatingFormEquiv_kahlerForm`: at each point, `σ` is the
  Kähler form of `J`.

For a nondegenerate `σ` and any smooth `RiemannianBundle` metric on `TM`, two pointwise facts on
Tau Ceti's polar normalization `TauCeti.SmoothTwoForm.IsNondegenerate.polarComplexStructure`:

* `TauCeti.SmoothTwoForm.IsNondegenerate.polarComplexStructure_apply_eq_of_inner_eq`: if
  `⟪u, v⟫ = σ(u, J v)` at a point `x`, the polar normalization is `J x` at `x`.
* `TauCeti.SmoothTwoForm.IsNondegenerate.polarComplexStructure_apply_eq_neg`: if
  `⟪X, ·⟫ = -σ(Y, ·)` and `⟪Y, ·⟫ = σ(X, ·)` at `x`, the polar normalization sends `Y` to `-X`.

## Implementation notes

The skew-adjointness uses `TauCeti.SmoothAlmostComplexStructure.inner_apply_left_of_inner_eq`
(`⟪J u, w⟫ = σ(u, w)`), which rests on
`TauCeti.SmoothAlmostComplexStructure.inner_apply_apply_of_inner_eq` (`J` is orthogonal), both
from Tau Ceti's `TauCeti/Geometry/Symplectic/Manifold/AlmostComplex/Metric.lean`.
The gradient lemma `TauCeti.SmoothAlmostComplexStructure.apply_eq_mgradient_of_eval₂_eq` follows
Tau Ceti's `TauCeti.SmoothTwoForm.IsNondegenerate.apply_hamiltonianVectorField_eq_mgradient`,
testing the gradient against `df` through `Manifold.eq_mgradient_iff`.
The proof of `TauCeti.SmoothTwoForm.IsNondegenerate.polarComplexStructure_apply_eq_of_inner_eq`
is that of Tau Ceti's `TauCeti.SmoothTwoForm.IsNondegenerate.polarComplexStructure_eq_of_inner_eq`
(`TauCeti/Geometry/Symplectic/Manifold/AlmostComplex/Polar.lean`), with its hypothesis at one
point.

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], §4.1
-/

public section

noncomputable section

open _root_.Bundle
open scoped ContDiff RealInnerProductSpace

namespace TauCeti

open SymplecticGeometry.Bundle

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

namespace SmoothTwoForm

variable {σ : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}

/-- Tau Ceti's metric `g_J(u, v) = σ(u, J v)` of a compatible pair on `TM` is the metric of the
pair given by the construction for vector bundles, moved to the tangent bundle. -/
theorem Compatible.metric_eq_tangentEquiv_symm_metric (hc : σ.Compatible J) :
    hc.metric = (ContMDiffTwoForm.compatible_tangentEquiv_symm_iff.2 hc).metric :=
  ((hc.eq_metric_iff _).2 fun x u w ↦ by simp).symm

/-- The metric of a compatible pair `(σ, J)` is invariant under `J`: `g_J(J u, J v) = g_J(u, v)`. -/
theorem Compatible.metric_inner_apply_apply (hc : σ.Compatible J) (x : M)
    (u v : TangentSpace I x) :
    hc.metric.inner x (J x u) (J x v) = hc.metric.inner x u v := by
  rw [hc.metric_eq_tangentEquiv_symm_metric]
  simpa using
    (ContMDiffTwoForm.compatible_tangentEquiv_symm_iff.2 hc).metric_inner_apply_apply x u v

/-- The metric `g_J(u, v) = σ(u, J v)` of a compatible pair `(σ, J)`, as a `RiemannianBundle`
structure on the tangent spaces of `M`. Statements install it with `letI`; Mathlib's instance
`Bundle.instIsContMDiffRiemannianBundle` for `hc.metric` then makes it smooth. -/
@[expose, instance_reducible]
def Compatible.riemannianBundle (hc : σ.Compatible J) :
    RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
  ⟨hc.metric.toRiemannianMetric⟩

/-- The `RiemannianBundle` structure of a compatible pair is that of its metric
`TauCeti.SmoothTwoForm.Compatible.metric`. -/
theorem Compatible.riemannianBundle_def (hc : σ.Compatible J) :
    hc.riemannianBundle = ⟨hc.metric.toRiemannianMetric⟩ :=
  (rfl)

/-- With the metric of a compatible pair `(σ, J)` installed on the tangent spaces, the symplectic
form `ω_x` of `σ` at `x` and the almost complex structure `J_x` of `J` at `x` satisfy
`ω_x(v, J_x w) = ⟪v, w⟫`. -/
theorem Compatible.symplecticFormAt_almostComplexStructureAt (hc : σ.Compatible J) (x : M)
    (v w : TangentSpace I x) :
    letI := hc.riemannianBundle
    hc.isNondegenerate.symplecticFormAt x v (J.almostComplexStructureAt x w) = ⟪v, w⟫ := by
  simp [hc.inner_eq_eval₂ x v w]

/-- A Riemannian metric on the tangent spaces whose inner product is `⟪u, w⟫ = σ(u, J w)` is the
metric `TauCeti.SmoothTwoForm.Compatible.riemannianBundle` of the compatible pair `(σ, J)`. -/
theorem Compatible.eq_riemannianBundle [g : RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (hc : σ.Compatible J)
    (hg : ∀ (y : M) (v w : TangentSpace I y), ⟪v, w⟫ = σ.eval₂ y v (J y w)) :
    g = hc.riemannianBundle := by
  obtain ⟨g⟩ := g
  rw [hc.riemannianBundle_def]
  congr 1
  ext y v w
  -- `toRiemannianMetric` keeps the inner product of `hc.metric`.
  exact (hg y v w).trans (hc.metric_inner y v w).symm

/-- If `J Y = -X` at the point `x`, then the metric `g_J` of a compatible pair `(σ, J)` pairs `X`
with `u` to `-σ(Y, u)` and `Y` with `u` to `σ(X, u)`. -/
theorem Compatible.metric_inner_of_apply_eq_neg (hc : σ.Compatible J) {x : M}
    {X Y : TangentSpace I x} (h : J x Y = -X) (u : TangentSpace I x) :
    hc.metric.inner x X u = -σ.eval₂ x Y u ∧ hc.metric.inner x Y u = σ.eval₂ x X u := by
  have hJX : J x X = Y := by
    simpa [h] using J.apply_apply x Y
  rw [hc.metric_inner, hc.metric_inner, hc.invariant.eval₂_apply_comm u X,
    hc.invariant.eval₂_apply_comm u Y, hJX, h, SmoothBundleForm.eval₂_swap σ x u,
    SmoothBundleForm.eval₂_swap σ x u, SmoothBundleForm.eval₂_neg_left, neg_neg]
  exact ⟨rfl, rfl⟩

/-- **The metric of a compatible pair is bounded on a compact set by any continuous metric.** If
`σ` is compatible with `J` and `TM` carries a continuous Riemannian metric, then on a compact set
`K` there is a constant `C` with `σ(v, J v) ≤ C * ‖v‖ ^ 2` for every tangent vector `v` at a
point of `K`. -/
theorem Compatible.exists_eval₂_apply_le_mul_norm_sq
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] (hc : σ.Compatible J)
    {K : Set M} (hK : IsCompact K) :
    ∃ C, ∀ x ∈ K, ∀ v : TangentSpace I x, σ.eval₂ x v (J x v) ≤ C * ‖v‖ ^ 2 := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn_bilinear_bundle (b := id)
    (φ := hc.metric.inner) hc.metric.contMDiff.continuous.continuousOn
  refine ⟨C, fun x hx v ↦ ?_⟩
  rw [← metric_inner hc, sq, ← mul_assoc]
  exact (Real.le_norm_self _).trans
    ((hc.metric.inner x).le_of_opNorm₂_le_of_le (hC x hx) le_rfl le_rfl)

end SmoothTwoForm

namespace SmoothAlmostComplexStructure

variable (J : SmoothAlmostComplexStructure I M)

/-- For a fixed smooth almost complex structure `J`, the bijection `g ↦ g(J ·, ·)` from the
Riemannian metrics `g` on `TM` compatible with `J`, `g(J u, J v) = g(u, v)`, to the smooth
two-forms compatible with `J`. Its inverse is `σ ↦ σ(·, J ·)`, the metric
`TauCeti.SmoothTwoForm.Compatible.metric`. The forms compatible with `J` are nondegenerate
(`TauCeti.SmoothTwoForm.Compatible.isNondegenerate`). -/
def compatibleFormEquiv :
    {g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x) //
        ∀ x u v, g.inner x (J x u) (J x v) = g.inner x u v} ≃
      {σ : SmoothTwoForm I M // σ.Compatible J} where
  toFun g := ⟨ContMDiffTwoForm.tangentEquiv <| ContMDiffComplexStructure.compatibleForm g.val <|
      ContMDiffComplexStructure.tangentEquiv.symm (J.toContMDiff ⊤), by
    rw [← ContMDiffTwoForm.compatible_tangentEquiv_symm_iff, LinearEquiv.symm_apply_apply]
    exact ContMDiffComplexStructure.compatible_compatibleForm _ _⟩
  invFun σ := ⟨σ.property.metric, σ.property.metric_inner_apply_apply⟩
  left_inv g := Subtype.ext <| by
    have hg : ∀ x u v, g.val.inner x (ContMDiffComplexStructure.tangentEquiv.symm
        (J.toContMDiff ⊤) x u) (ContMDiffComplexStructure.tangentEquiv.symm
        (J.toContMDiff ⊤) x v) = g.val.inner x u v := by
      simpa using g.property
    dsimp only
    refine (SmoothTwoForm.Compatible.metric_eq_tangentEquiv_symm_metric _).trans ?_
    simp only [LinearEquiv.symm_apply_apply]
    exact ContMDiffComplexStructure.metric_compatible_compatibleForm hg
  right_inv σ := Subtype.ext <| by
    dsimp only
    rw [σ.property.metric_eq_tangentEquiv_symm_metric]
    exact (congrArg ContMDiffTwoForm.tangentEquiv
      (ContMDiffTwoForm.Compatible.compatibleForm_metric _)).trans
        (LinearEquiv.apply_symm_apply _ _)

/-- The form of a metric `g` compatible with `J` is the two-form
`SymplecticGeometry.Bundle.ContMDiffComplexStructure.compatibleForm` of `g` and `J`, read on the
tangent bundle. -/
theorem compatibleFormEquiv_apply
    (g : {g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x) //
      ∀ x u v, g.inner x (J x u) (J x v) = g.inner x u v}) :
    (J.compatibleFormEquiv g).val = ContMDiffTwoForm.tangentEquiv
      (ContMDiffComplexStructure.compatibleForm g.val
        (ContMDiffComplexStructure.tangentEquiv.symm (J.toContMDiff ⊤))) :=
  (rfl)

/-- The form of a metric `g` compatible with `J` is `σ(u, v) = g(J u, v)`. -/
@[simp]
theorem compatibleFormEquiv_apply_apply
    (g : {g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x) //
      ∀ x u v, g.inner x (J x u) (J x v) = g.inner x u v})
    (x : M) (u v : TangentSpace I x) :
    (J.compatibleFormEquiv g).val.val x ![u, v] = g.val.inner x (J x u) v := by
  rw [compatibleFormEquiv_apply, ContMDiffTwoForm.tangentEquiv_apply,
    ContMDiffComplexStructure.compatibleForm_apply_of_invariant (by simpa using g.property)]
  simp

/-- The form of a metric `g` compatible with `J` is `σ(u, v) = g(J u, v)`, through Tau Ceti's
`TauCeti.SmoothBundleForm.eval₂`. -/
theorem compatibleFormEquiv_apply_eval₂
    (g : {g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x) //
      ∀ x u v, g.inner x (J x u) (J x v) = g.inner x u v})
    (x : M) (u v : TangentSpace I x) :
    (J.compatibleFormEquiv g).val.eval₂ x u v = g.val.inner x (J x u) v := by
  simp

/-- The metric of a form compatible with `J` is `TauCeti.SmoothTwoForm.Compatible.metric`. -/
@[simp]
theorem compatibleFormEquiv_symm_apply (σ : {σ : SmoothTwoForm I M // σ.Compatible J}) :
    (J.compatibleFormEquiv.symm σ).val = σ.property.metric :=
  (rfl)

/-- The metric of a form `σ` compatible with `J` is `g(u, v) = σ(u, J v)`. -/
theorem compatibleFormEquiv_symm_apply_inner (σ : {σ : SmoothTwoForm I M // σ.Compatible J})
    (x : M) (u v : TangentSpace I x) :
    (J.compatibleFormEquiv.symm σ).val.inner x u v = σ.val.eval₂ x u (J x v) := by
  rw [compatibleFormEquiv_symm_apply, SmoothTwoForm.Compatible.metric_inner]

/-- Tau Ceti's Kähler form `TauCeti.SmoothAlmostComplexStructure.kahlerTwoForm`, built from the
ambient `RiemannianBundle` metric on `TM`, is the form under `compatibleFormEquiv` of any metric
`g` compatible with `J` that agrees with the ambient one: both are `σ(u, v) = g(J u, v)`. -/
theorem kahlerTwoForm_eq_compatibleFormEquiv [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (hJ : ∀ (x : M) (u w : TangentSpace I x), ⟪J x u, J x w⟫ = ⟪u, w⟫)
    (g : {g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x) //
      ∀ x u v, g.inner x (J x u) (J x v) = g.inner x u v})
    (hg : ∀ (x : M) (u v : TangentSpace I x), g.val.inner x u v = ⟪u, v⟫) :
    J.kahlerTwoForm hJ = (J.compatibleFormEquiv g).val := by
  refine SmoothBundleForm.ext_eval₂ fun x u w ↦ ?_
  rw [compatibleFormEquiv_apply_eval₂, SmoothBundleForm.eval₂_apply, kahlerTwoForm_apply_two, hg]

end SmoothAlmostComplexStructure

/-! ### Consequences of `⟪u, v⟫ = σ(u, J v)` -/

section InnerEq

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)] {σ : SmoothTwoForm I M}
  {J : SmoothAlmostComplexStructure I M}

namespace SmoothAlmostComplexStructure

/-- If `⟪u, v⟫ = σ(u, J v)` and the vector `X` at `x` satisfies `σ(X, ·) = df_x`, then `J X` is
the gradient of `f` at `x`. No nondegeneracy of `σ` is needed. -/
theorem apply_eq_mgradient_of_eval₂_eq (hJ : ∀ x u v, ⟪u, v⟫ = σ.eval₂ x u (J x v))
    {f : M → ℝ} {x : M} {X : TangentSpace I x}
    (hX : ∀ v, SmoothBundleForm.eval₂ σ x X v = mvfderiv I f x v) :
    J x X = Manifold.mgradient I f x :=
  Manifold.eq_mgradient_iff.2 fun v ↦ by
    rw [SmoothAlmostComplexStructure.inner_apply_left_of_inner_eq hJ, hX]

omit [FiniteDimensional ℝ E] in
/-- If at the point `x` the metric is `c σ(·, J ·)` for a real number `c`, then `J x` preserves
it: `⟪J x u, J x v⟫ = ⟪u, v⟫`. -/
theorem inner_apply_apply_of_inner_eq_mul {x : M} {c : ℝ}
    (hJ : ∀ u v : TangentSpace I x, ⟪u, v⟫ = c * σ.eval₂ x u (J x v)) (u v : TangentSpace I x) :
    ⟪J x u, J x v⟫ = ⟪u, v⟫ := by
  rw [hJ, J.apply_apply, SmoothBundleForm.eval₂_neg_right, ← SmoothBundleForm.eval₂_swap, ← hJ,
    real_inner_comm]

omit [FiniteDimensional ℝ E] in
/-- If at the point `x` the metric is `c σ(·, J ·)` for a real number `c`, then `J x` preserves
its norm. -/
theorem norm_apply_of_inner_eq_mul {x : M} {c : ℝ}
    (hJ : ∀ u v : TangentSpace I x, ⟪u, v⟫ = c * σ.eval₂ x u (J x v)) (v : TangentSpace I x) :
    ‖J x v‖ = ‖v‖ := by
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, inner_apply_apply_of_inner_eq_mul hJ]

end SmoothAlmostComplexStructure

namespace SmoothTwoForm

/-- If `⟪u, v⟫ = σ(u, J v)`, then the Hamiltonian vector field of `f` has the norm of the
differential of `f`: `‖X_f(x)‖ = ‖df_x‖`. -/
theorem norm_hamiltonianVectorField_of_inner_eq (hJ : ∀ x u v, ⟪u, v⟫ = σ.eval₂ x u (J x v))
    (f : M → ℝ) (x : M) :
    ‖σ.hamiltonianVectorField f x‖ = ‖mvfderiv I f x‖ := by
  -- `J` is orthogonal and carries `X_f` to the gradient of `f`.
  rw [← Manifold.norm_mgradient_eq_norm_mvfderiv,
    ← SmoothAlmostComplexStructure.apply_eq_mgradient_of_eval₂_eq hJ
      ((compatible_of_inner_eq hJ).isNondegenerate.eval₂_hamiltonianVectorField f x),
    ← SmoothAlmostComplexStructure.almostComplexStructureAt_apply]
  refine (AlmostComplexStructure.norm_apply (fun u v ↦ ?_) _).symm
  simpa only [SmoothAlmostComplexStructure.almostComplexStructureAt_apply] using
    SmoothAlmostComplexStructure.inner_apply_apply_of_inner_eq hJ x u v

/-- If `⟪u, v⟫ = σ(u, J v)`, then at each point `x` the form `σ` is the Kähler form
`(u, w) ↦ ⟪J u, w⟫` of the linear complex structure `J x`: the alternating form of its Kähler
two-vector `TauCeti.AlmostComplexStructure.kahlerForm`. -/
theorem val_eq_alternatingFormEquiv_kahlerForm (hJ : ∀ x u v, ⟪u, v⟫ = σ.eval₂ x u (J x v))
    (x : M) :
    σ.val x =
      alternatingFormEquiv (TangentSpace I x) 2 (J.almostComplexStructureAt x).kahlerForm := by
  rw [AlmostComplexStructure.kahlerForm_eq_of_inner_eq
      (F := (alternatingFormEquiv _ 2).symm (σ.val x))
      fun u v ↦ by rw [inner_alternatingFormEquiv_symm_ιMulti, hJ, SmoothBundleForm.eval₂_apply,
        SmoothAlmostComplexStructure.almostComplexStructureAt_apply],
    LinearEquiv.apply_symm_apply]

end SmoothTwoForm

namespace SmoothTwoForm.IsNondegenerate

variable [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- **Polar normalization fixes a metric structure at a point.** If at the point `x` the metric is
`⟪u, v⟫ = σ(u, J v)` for a smooth almost complex structure `J`, then the polar normalization of
`σ` is `J x` at `x`. The pointwise form of Tau Ceti's
`TauCeti.SmoothTwoForm.IsNondegenerate.polarComplexStructure_eq_of_inner_eq`. -/
theorem polarComplexStructure_apply_eq_of_inner_eq (h : σ.IsNondegenerate) {x : M}
    (hJ : ∀ u v : TangentSpace I x, ⟪u, v⟫ = σ.eval₂ x u (J x v)) (v : TangentSpace I x) :
    h.polarComplexStructure x v = J x v := by
  rw [polarComplexStructure_apply,
    (h.symplecticFormAt x).polarComplexStructure_eq_of_apply_eq_inner
      (J := J.almostComplexStructureAt x) fun u w ↦ by
        rw [symplecticFormAt_apply, SmoothAlmostComplexStructure.almostComplexStructureAt_apply,
          hJ]]
  exact J.almostComplexStructureAt_apply x v

/-- If at the point `x` the metric pairs `X` with `v` to `-σ(Y, v)` and `Y` with `v` to `σ(X, v)`,
then the polar normalization of `σ` sends `Y` to `-X`. The form on manifolds, with the constant
`1`, of Tau Ceti's `TauCeti.SymplecticForm.polarComplexStructure_apply_eq_neg`. -/
theorem polarComplexStructure_apply_eq_neg (h : σ.IsNondegenerate) {x : M}
    {X Y : TangentSpace I x} (hX : ∀ v, ⟪X, v⟫ = -σ.eval₂ x Y v)
    (hY : ∀ v, ⟪Y, v⟫ = σ.eval₂ x X v) :
    h.polarComplexStructure x Y = -X := by
  rw [polarComplexStructure_apply]
  refine (h.symplecticFormAt x).polarComplexStructure_apply_eq_neg one_pos (fun w ↦ ?_)
    fun w ↦ ?_
  · rw [symplecticFormAt_apply, one_mul, hX, neg_neg]
  · rw [symplecticFormAt_apply, one_mul, hY]

end SmoothTwoForm.IsNondegenerate

end InnerEq

end TauCeti

end
