/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Analysis.InnerProductSpace.ComplexAlternatingForm
public import SymplecticGeometry.Topology.Algebra.Module.Alternating.Topology
public import SymplecticGeometry.Topology.VectorBundle.ContinuousAlternatingMap
public import TauCeti.Analysis.InnerProductSpace.SesquilinearForm
public import TauCeti.Geometry.Manifold.Riemannian.FormMetric
public import SymplecticGeometry.Geometry.Manifold.Riemannian.Basic
import SymplecticGeometry.Topology.Algebra.Module.Alternating.Basic
import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.Topology.VectorBundle.Riemannian.WithFiberMetric
import SymplecticGeometry.Topology.Algebra.Module.Alternating.Complex
import TauCeti.Analysis.InnerProductSpace.Comass
import SymplecticGeometry.Geometry.Manifold.VectorBundle.ContinuousAlternatingMap
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Riemannian.Hermitian
import TauCeti.Geometry.Manifold.ContMDiff.FiniteDimension
import Mathlib.Analysis.Complex.OperatorNorm

/-!
# The bundle of complex-valued forms with its Hermitian Gram metric

Let `M` be a manifold with a continuous Riemannian metric. The complex-valued `k`-forms
`TangentSpace I x [⋀^Fin k]→L[ℝ] ℂ` form a complex vector bundle over `M`, with model fibre
`E [⋀^Fin k]→L[ℝ] ℂ` (`SymplecticGeometry.Topology.VectorBundle.ContinuousAlternatingMap`).
Its fibres carry the operator norm, while their natural metric is the Hermitian Gram product
`SymplecticGeometry.complexAlternatingFormInner`, the Hermitian extension of the Gram product of
real forms.

`SymplecticGeometry.WithHermitianGram I M k` is a copy of the fibres of this bundle with the same
topology, addition, action of `ℂ` and bundle structure, on which the Hermitian Gram product is
the inner product (`SymplecticGeometry.WithHermitianGram.inner_toWithHermitianGram`). The squared
norm of a form `ω` in the copy is the sum of the squared norms, for the real Gram metric
`TauCeti.formMetric`, of its real and imaginary parts
(`SymplecticGeometry.WithHermitianGram.norm_toWithHermitianGram_sq`); hence the fibre norm of the
copy is continuous on the total space (`TauCeti.ContinuousFiberNorm`), and the copy is a bundle
to which Tau Ceti's `TauCeti.LpSection ℂ` applies. A smooth complex-valued form, read in the
copy, is a continuous section (`TauCeti.SmoothForm.continuous_toWithHermitianGram`)
with the closed support of the form.

The trivialization at `x` of the copy has the base set of the chart at `x`
(`SymplecticGeometry.WithHermitianGram.trivializationAt_baseSet`), and reads a form at the inverse
image `p` of a point `y` of the chart target as the pullback of the form by the inverse chart at
`y` (`SymplecticGeometry.WithHermitianGram.trivializationAt_extChartAt_symm_apply_snd_apply`), as
Tau Ceti's `TauCeti.RoughForm.inChartAt_eq_trivializationAt` does for rough forms. Over a compact
subset of the chart target, Tau Ceti's
`Bundle.Trivialization.exists_norm_symm_le_and_norm_le_of_isCompact` bounds this trivialization
and its inverse uniformly
(`SymplecticGeometry.WithHermitianGram.exists_norm_le_and_norm_trivializationAt_snd_le`),
so these pullbacks are bounded by a constant times the Hermitian Gram norm of the form
(`SymplecticGeometry.WithHermitianGram.exists_norm_symm_apply_mfderivWithin_extChartAt_symm_le`),
and conversely
(`WithHermitianGram.exists_norm_le_of_norm_apply_mfderivWithin_extChartAt_symm_le`).

The fibres of the copy are also real inner product spaces, for the real part of the Hermitian
Gram product (`SymplecticGeometry.WithHermitianGram.instInnerProductSpaceReal`), which is the
real Gram product of the real parts plus that of the imaginary parts
(`SymplecticGeometry.WithHermitianGram.real_inner_eq`). On a `C^(n+1)` manifold, the copy is a
`C^n` vector bundle with no metric needed
(`SymplecticGeometry.WithHermitianGram.instContMDiffVectorBundle`), and if the Riemannian metric
is `C^n`, this real inner product is `C^n`
(`SymplecticGeometry.WithHermitianGram.instIsContMDiffRiemannianBundle`): read in a
trivialization, it is a sum of real Gram products of `C^n` sections of real forms, which Tau Ceti's
`ContMDiffAt.alternatingFormInner_bundle` makes `C^n`. The proof follows that of Tau Ceti's
`TauCeti.alternatingFormRiemannianMetric`. The lemmas of
`SymplecticGeometry.Geometry.Manifold.VectorBundle.Riemannian.Hermitian` and
`SymplecticGeometry.Geometry.Manifold.VectorBundle.Hermitian.Frame`, such as Gram–Schmidt for
the Hermitian products, then apply to the copy; in particular the Hermitian Gram product of two
`C^n` sections of the copy is `C^n` (`ContMDiffWithinAt.complexAlternatingFormInner_bundle`),
and so is that of two `C^n` complex-valued forms
(`TauCeti.IsSmoothForm.contMDiff_complexAlternatingFormInner`).

The copy, its instances and its transport map follow Tau Ceti's `TauCeti.WithFiberMetric` and
`TauCeti.WithFiberMetric.toWithFiberMetric`, which do the same for a real continuous Riemannian
metric. `TauCeti.SmoothForm.continuous_toWithHermitianGram` and
`TauCeti.SmoothForm.closure_setOf_toWithHermitianGram_ne_zero` follow the private
continuity lemma of `TauCeti.Geometry.Manifold.Riemannian.L2Form.Basic` and
`TauCeti.SmoothForm.closure_setOf_toWithFiberMetric_ne_zero`.

## Main definitions

* `SymplecticGeometry.WithHermitianGram I M k`: the fibres of the bundle of complex-valued
  `k`-forms, carrying the Hermitian Gram product as a complex inner product.
* `SymplecticGeometry.WithHermitianGram.toWithHermitianGram`: the identity of a fibre, as a
  continuous complex-linear equivalence onto the copy.

## Main results

* `SymplecticGeometry.WithHermitianGram.inner_toWithHermitianGram`: the inner product of the copy
  is the Hermitian Gram product.
  `SymplecticGeometry.WithHermitianGram.inner_eq` says the same for elements of the copy.
* `SymplecticGeometry.WithHermitianGram.norm_complexAlternatingFormInner_le`: the Hermitian Gram
  product is bounded by the product of the norms of the copy.
* `SymplecticGeometry.WithHermitianGram.norm_toWithHermitianGram_sq`: the squared norm is that of
  the real part plus that of the imaginary part.
  `SymplecticGeometry.WithHermitianGram.norm_sq_eq` says the same for elements of the copy.
* `SymplecticGeometry.WithHermitianGram.norm_toWithHermitianGram_real_smul`: the norm of a real
  multiple `r • ω` is `|r|` times that of `ω`.
* `SymplecticGeometry.WithHermitianGram.norm_toWithHermitianGram_ofSubsingleton_sq`: in degree
  one, these are the squared operator norms of the real and imaginary parts, by Tau Ceti's
  `ContinuousAlternatingMap.sqrt_alternatingFormInner_self_one`.
* `SymplecticGeometry.WithHermitianGram.norm_toWithHermitianGram_ofSubsingleton_sq_le` and
  `norm_toWithHermitianGram_ofSubsingleton_sq_le_of_norm_apply_sq_le`, in the same namespace:
  hence the squared norm of the `1`-form of `ℓ` is at most `2 ‖ℓ‖ ^ 2`, and at most `2 B` when
  `‖ℓ v‖ ^ 2 ≤ B ‖v‖ ^ 2` for every `v`.
* `SymplecticGeometry.WithHermitianGram.norm_toWithHermitianGram_wedgeMul_sq`: the squared norm
  of the wedge of two `1`-forms is their Gram determinant, by
  `SymplecticGeometry.complexAlternatingFormInner_wedgeMul_wedgeMul`.
* `SymplecticGeometry.WithHermitianGram.norm_toWithHermitianGram_wedgeMul_le`: hence the norm of
  the wedge of two `1`-forms is at most the product of their norms.
* `SymplecticGeometry.WithHermitianGram.instContinuousFiberNorm`: the fibre norm is continuous.
* `SymplecticGeometry.WithHermitianGram.exists_norm_symm_apply_mfderivWithin_extChartAt_symm_le`:
  over a compact subset of a chart target, the pullbacks of forms by the inverse chart are
  bounded by a constant times their Hermitian Gram norm, and
  `WithHermitianGram.exists_norm_le_of_norm_apply_mfderivWithin_extChartAt_symm_le` bounds the
  Hermitian Gram norm by the pullbacks in turn. Both come from
  `SymplecticGeometry.WithHermitianGram.exists_norm_le_and_norm_trivializationAt_snd_le`, the
  uniform bounds on the trivialization at `x` and its inverse over the compact set.

* `SymplecticGeometry.WithHermitianGram.instIsContMDiffRiemannianBundle`: for a `C^n`
  Riemannian metric, the real inner product of the copy is `C^n`.
  `SymplecticGeometry.WithHermitianGram.instIsContMDiffRiemannianBundleOne` gives the case
  `n = 1` from `IsManifold I 2 M`, as `instContMDiffVectorBundleOne` does for the bundle, following
  Mathlib's instance of `ContMDiffVectorBundle 1` on the tangent bundle of a `C^2` manifold.
* `ContMDiffWithinAt.complexAlternatingFormInner_bundle`, with its `ContMDiffOn` and `ContMDiff`
  versions, and `TauCeti.IsSmoothForm.contMDiff_complexAlternatingFormInner`: the Hermitian Gram
  product of `C^n` sections of the copy, or of `C^n` complex-valued forms, is `C^n`.

## References

* [P. Griffiths and J. Harris, *Principles of Algebraic Geometry*][GriffithsHarris1978],
  Chapter 0, §6.
-/

public section

noncomputable section

open Bundle Complex
open scoped ComplexConjugate InnerProductSpace Manifold

namespace SymplecticGeometry

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {k : ℕ}

-- The copy must unfold to the fibre of the bundle of forms and its instances to those of that
-- bundle, so that complex-valued forms are sections of the copy.
variable (I M k) in
/-- The fibre at `x` of the bundle of complex-valued `k`-forms on `M`, as a copy of
`TangentSpace I x [⋀^Fin k]→L[ℝ] ℂ` with its topology, addition and scalar action, on which the
inner product is the Hermitian Gram product of the Riemannian metric of `M`, which then does not
compete with the operator norm of the original fibre. -/
@[expose] def WithHermitianGram (x : M) : Type _ :=
  TangentSpace I x [⋀^Fin k]→L[ℝ] ℂ

namespace WithHermitianGram

instance (x : M) : TopologicalSpace (WithHermitianGram I M k x) :=
  inferInstanceAs (TopologicalSpace (TangentSpace I x [⋀^Fin k]→L[ℝ] ℂ))

instance (x : M) : AddCommGroup (WithHermitianGram I M k x) :=
  inferInstanceAs (AddCommGroup (TangentSpace I x [⋀^Fin k]→L[ℝ] ℂ))

instance (x : M) : Module ℂ (WithHermitianGram I M k x) :=
  inferInstanceAs (Module ℂ (TangentSpace I x [⋀^Fin k]→L[ℝ] ℂ))

instance (x : M) : IsTopologicalAddGroup (WithHermitianGram I M k x) :=
  inferInstanceAs (IsTopologicalAddGroup (TangentSpace I x [⋀^Fin k]→L[ℝ] ℂ))

instance (x : M) : ContinuousSMul ℂ (WithHermitianGram I M k x) :=
  inferInstanceAs (ContinuousSMul ℂ (TangentSpace I x [⋀^Fin k]→L[ℝ] ℂ))

/-- The total space of the copy is the total space of the bundle of complex-valued forms. -/
instance : TopologicalSpace (TotalSpace (E [⋀^Fin k]→L[ℝ] ℂ) (WithHermitianGram I M k)) :=
  inferInstanceAs
    (TopologicalSpace (TotalSpace (E [⋀^Fin k]→L[ℝ] ℂ)
      (fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] ℂ)))

instance : FiberBundle (E [⋀^Fin k]→L[ℝ] ℂ) (WithHermitianGram I M k) :=
  inferInstanceAs
    (FiberBundle (E [⋀^Fin k]→L[ℝ] ℂ) (fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] ℂ))

/-- The copy is a complex vector bundle, as the bundle of complex-valued forms is. -/
instance : VectorBundle ℂ (E [⋀^Fin k]→L[ℝ] ℂ) (WithHermitianGram I M k) :=
  inferInstanceAs
    (VectorBundle ℂ (E [⋀^Fin k]→L[ℝ] ℂ) (fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] ℂ))

/-- The copy is a real vector bundle, as the bundle of complex-valued forms is, for the real
scalars obtained by restricting the complex ones. -/
instance : VectorBundle ℝ (E [⋀^Fin k]→L[ℝ] ℂ) (WithHermitianGram I M k) :=
  inferInstanceAs
    (VectorBundle ℝ (E [⋀^Fin k]→L[ℝ] ℂ) (fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] ℂ))

omit [IsManifold I 1 M] in
/-- On a `C^(n+1)` manifold, the copy is a `C^n` vector bundle, as the bundle of complex-valued
forms is. -/
instance instContMDiffVectorBundle {n : WithTop ℕ∞} [IsManifold I (n + 1) M] :
    haveI : IsManifold I 1 M := .of_le (n := n + 1) le_add_self
    ContMDiffVectorBundle n (E [⋀^Fin k]→L[ℝ] ℂ) (WithHermitianGram I M k) I :=
  haveI : IsManifold I 1 M := .of_le (n := n + 1) le_add_self
  have : ContMDiffVectorBundle n E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  inferInstanceAs (ContMDiffVectorBundle n (E [⋀^Fin k]→L[ℝ] ℂ)
    (fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] ℂ) I)

omit [IsManifold I 1 M] in
/-- On a `C^2` manifold, the copy is a `C^1` vector bundle. This is the case `n = 1` of
`instContMDiffVectorBundle`, which instance search does not find from `IsManifold I 2 M`. -/
instance instContMDiffVectorBundleOne [h : IsManifold I 2 M] :
    haveI : IsManifold I 1 M := .of_le (n := 2) one_le_two
    ContMDiffVectorBundle 1 (E [⋀^Fin k]→L[ℝ] ℂ) (WithHermitianGram I M k) I :=
  have : IsManifold I (1 + 1) M := h
  instContMDiffVectorBundle

variable (I M k) in
/-- The identity of the fibre of the bundle of complex-valued forms over `x`, as a continuous
complex-linear equivalence onto the copy carrying the Hermitian Gram product. -/
def toWithHermitianGram (x : M) :
    (TangentSpace I x [⋀^Fin k]→L[ℝ] ℂ) ≃L[ℂ] WithHermitianGram I M k x :=
  ContinuousLinearEquiv.refl ℂ (TangentSpace I x [⋀^Fin k]→L[ℝ] ℂ)

-- Use these identities for explicit rewriting, as for `TauCeti.WithFiberMetric`: simplifying
-- away the transport loses the copy in inferred types.
omit [IsManifold I 1 M] in
/-- Transport to the copy preserves the underlying form. -/
theorem toWithHermitianGram_apply (x : M) (ω : TangentSpace I x [⋀^Fin k]→L[ℝ] ℂ) :
    toWithHermitianGram I M k x ω = ω :=
  (rfl)

omit [IsManifold I 1 M] in
/-- Transport back from the copy preserves the underlying form. -/
theorem toWithHermitianGram_symm_apply (x : M) (ω : WithHermitianGram I M k x) :
    (toWithHermitianGram I M k x).symm ω = ω :=
  (rfl)

/-- A map into the total space of the bundle of complex-valued forms is continuous exactly when
it is continuous into the total space of the copy: both carry the same topology. -/
theorem continuous_totalSpaceMk_toWithHermitianGram_iff {X : Type*} [TopologicalSpace X]
    {p : X → M} {s : ∀ y, TangentSpace I (p y) [⋀^Fin k]→L[ℝ] ℂ} :
    Continuous (fun y ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] ℂ) (E := WithHermitianGram I M k)
        (p y) (toWithHermitianGram I M k (p y) (s y))) ↔
      Continuous (fun y ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] ℂ)
        (E := fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] ℂ) (p y) (s y)) :=
  Iff.rfl

/-- A map into the total space of the bundle of complex-valued forms is `C^n` on a set exactly when
it is `C^n` there into the total space of the copy: both carry the same manifold structure. -/
theorem contMDiffOn_totalSpaceMk_toWithHermitianGram_iff {E' H' X : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {J : ModelWithCorners ℝ E' H'} [TopologicalSpace X] [ChartedSpace H' X] {n : WithTop ℕ∞}
    {t : Set X} {p : X → M} {s : ∀ y, TangentSpace I (p y) [⋀^Fin k]→L[ℝ] ℂ} :
    ContMDiffOn J (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℂ)) n
        (fun y ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] ℂ) (E := WithHermitianGram I M k)
          (p y) (toWithHermitianGram I M k (p y) (s y))) t ↔
      ContMDiffOn J (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℂ)) n
        (fun y ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] ℂ)
          (E := fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] ℂ) (p y) (s y)) t :=
  Iff.rfl

/-- The trivialization at `x₀` of the copy has the base set of the chart at `x₀`. -/
@[simp]
theorem trivializationAt_baseSet (x₀ : M) :
    (trivializationAt (E [⋀^Fin k]→L[ℝ] ℂ) (WithHermitianGram I M k) x₀).baseSet =
      (chartAt H x₀).source := by
  -- The trivializations of the copy are those of the bundle of forms.
  refine (FiberBundle.trivializationAt_continuousAlternatingMap_baseSet (F₁ := E) (F₂ := ℂ)
    (E₁ := TangentSpace I) (E₂ := Trivial M ℂ) (𝕜 := ℝ) (ι := Fin k) x₀).trans ?_
  simp

/-- The trivialization at `x₀` of the copy reads a form at `x` by precomposing it with the
inverse, at `x`, of the trivialization at `x₀` of the tangent bundle. -/
@[simp]
theorem trivializationAt_apply_snd (x₀ : M) {x : M} (ω : WithHermitianGram I M k x) :
    (trivializationAt (E [⋀^Fin k]→L[ℝ] ℂ) (WithHermitianGram I M k) x₀ ⟨x, ω⟩).2 =
      ((toWithHermitianGram I M k x).symm ω).compContinuousLinearMap
        ((trivializationAt E (TangentSpace I) x₀).symmL ℝ x) :=
  FiberBundle.trivializationAt_continuousAlternatingMap_apply_snd x₀ _

/-- At the inverse image of a point `y` of the target of the extended chart at `x`, the
trivialization at `x` of the copy reads a form as its pullback by the inverse chart at `y`. -/
theorem trivializationAt_extChartAt_symm_apply_snd_apply (x : M) {y : E}
    (hy : y ∈ (extChartAt I x).target) (ω : WithHermitianGram I M k ((extChartAt I x).symm y))
    (v : Fin k → E) :
    (trivializationAt (E [⋀^Fin k]→L[ℝ] ℂ) (WithHermitianGram I M k) x
        ⟨(extChartAt I x).symm y, ω⟩).2 v =
      (toWithHermitianGram I M k ((extChartAt I x).symm y)).symm ω
        (fun i ↦ mfderivWithin 𝓘(ℝ, E) I (extChartAt I x).symm (Set.range I) y (v i)) := by
  rw [trivializationAt_apply_snd,
    TangentBundle.symmL_trivializationAt (I := I) (TauCeti.extChartAt_symm_mem_chart_source hy),
    (extChartAt I x).right_inv hy]
  exact ContinuousAlternatingMap.compContinuousLinearMap_apply _ _ _

variable [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

variable (I M k) in
/-- The Hermitian Gram product on the fibre of the copy over `x`, as an inner product space
structure. -/
abbrev innerProductCore (x : M) : InnerProductSpace.Core ℂ (WithHermitianGram I M k x) :=
  (isSymm_complexAlternatingFormInner (TangentSpace I x) k).innerProductCore
    fun _ hω ↦ re_complexAlternatingFormInner_self_pos hω

omit [IsManifold I 1 M] in
/-- The inner product of `innerProductCore` is the Hermitian Gram product. -/
theorem innerProductCore_inner (x : M) (ω η : TangentSpace I x [⋀^Fin k]→L[ℝ] ℂ) :
    (innerProductCore I M k x).inner (toWithHermitianGram I M k x ω)
        (toWithHermitianGram I M k x η) =
      complexAlternatingFormInner (TangentSpace I x) k ω η :=
  LinearMap.IsSymm.innerProductCore_inner _ _ ω η

variable [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- The Hermitian Gram product of a form with itself is the real number `‖Re ω‖² + ‖Im ω‖²`,
for the real Gram metric `TauCeti.formMetric`. -/
theorem innerProductCore_inner_self (x : M) (ω : TangentSpace I x [⋀^Fin k]→L[ℝ] ℂ) :
    (innerProductCore I M k x).inner (toWithHermitianGram I M k x ω)
        (toWithHermitianGram I M k x ω) =
      (((TauCeti.formMetric I M k).inner x (reCLM.compContinuousAlternatingMap ω)
          (reCLM.compContinuousAlternatingMap ω) +
        (TauCeti.formMetric I M k).inner x (imCLM.compContinuousAlternatingMap ω)
          (imCLM.compContinuousAlternatingMap ω) : ℝ) : ℂ) := by
  simp only [innerProductCore_inner, complexAlternatingFormInner_self,
    TauCeti.formMetric_inner]

/-- The Hermitian Gram product of a form with itself is continuous at `0` in the topology of the
bundle of forms, since the real Gram metric is. -/
theorem continuousAt_innerProductCore_inner_self (x : M) :
    ContinuousAt (fun ω : WithHermitianGram I M k x ↦ (innerProductCore I M k x).inner ω ω) 0 := by
  have hq := (TauCeti.formMetric I M k).toRiemannianMetric.continuousAt x
  have hT := (toWithHermitianGram I M k x).symm.continuous
  have hre := ((ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ (TangentSpace I x) ℂ ℝ
    (Fin k) reCLM).continuous.comp hT).continuousAt (x := 0)
  have him := ((ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ (TangentSpace I x) ℂ ℝ
    (Fin k) imCLM).continuous.comp hT).continuousAt (x := 0)
  have h (ω : WithHermitianGram I M k x) := by
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using
      innerProductCore_inner_self x ((toWithHermitianGram I M k x).symm ω)
  simp_rw [h]
  exact continuous_ofReal.continuousAt.comp
    ((hq.comp_of_eq hre (by simp)).add (hq.comp_of_eq him (by simp)))

/-- The unit ball of the Hermitian Gram product is bounded in the topology of the bundle of
forms: the real and imaginary parts of its elements lie in the unit ball of the real Gram
metric, which is bounded. -/
theorem isVonNBounded_innerProductCore (x : M) :
    Bornology.IsVonNBounded ℂ {ω : WithHermitianGram I M k x |
      RCLike.re ((innerProductCore I M k x).inner ω ω) < 1} := by
  set A := {α : TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ | (TauCeti.formMetric I M k).inner x α α < 1}
  have hA : Bornology.IsVonNBounded ℝ A := (TauCeti.formMetric I M k).isVonNBounded x
  let Φ (L : ℝ →L[ℝ] ℂ) := (toWithHermitianGram I M k x).toContinuousLinearMap.restrictScalars ℝ
    ∘L ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ (TangentSpace I x) ℝ ℂ (Fin k) L
  refine Bornology.IsVonNBounded.extend_scalars (𝕜 := ℝ) ℂ
    (((hA.image (Φ ofRealCLM)).add (hA.image (Φ (Complex.I • ofRealCLM)))).subset
      fun ω hω ↦ ?_)
  obtain ⟨ω, rfl⟩ := (toWithHermitianGram I M k x).surjective ω
  simp only [Set.mem_ofPred_eq, innerProductCore_inner_self, RCLike.re_to_complex,
    TauCeti.formMetric_inner, ofReal_re] at hω
  have h₁ := TauCeti.alternatingFormInner_self_nonneg (V := TangentSpace I x) (k := k)
    (reCLM.compContinuousAlternatingMap ω)
  have h₂ := TauCeti.alternatingFormInner_self_nonneg (V := TangentSpace I x) (k := k)
    (imCLM.compContinuousAlternatingMap ω)
  refine ⟨_, ⟨reCLM.compContinuousAlternatingMap ω, ?_, rfl⟩, _,
    ⟨imCLM.compContinuousAlternatingMap ω, ?_, rfl⟩, ?_⟩
  · simp only [A, Set.mem_ofPred_eq, TauCeti.formMetric_inner]
    linarith
  · simp only [A, Set.mem_ofPred_eq, TauCeti.formMetric_inner]
    linarith
  · simp only [Φ, ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearMap.coe_restrictScalars', ContinuousLinearEquiv.coe_coe, ← map_add]
    congr 1
    ext v
    simp [mul_comm Complex.I]

/-- The fibres of the copy are normed spaces, with the norm of the Hermitian Gram product and
the topology of the bundle of forms. -/
instance instNormedAddCommGroup (x : M) : NormedAddCommGroup (WithHermitianGram I M k x) :=
  fast_instance% (innerProductCore I M k x).toNormedAddCommGroupOfTopology
    (continuousAt_innerProductCore_inner_self x) (isVonNBounded_innerProductCore x)

/-- The inner product on the fibres of the copy is the Hermitian Gram product. -/
instance instInnerProductSpace (x : M) : InnerProductSpace ℂ (WithHermitianGram I M k x) :=
  InnerProductSpace.ofCoreOfTopology (innerProductCore I M k x)
    (continuousAt_innerProductCore_inner_self x) (isVonNBounded_innerProductCore x)

/-- The fibres of the copy are real inner product spaces, for the real part of the Hermitian Gram
product and the same norm. -/
instance instInnerProductSpaceReal (x : M) :
    InnerProductSpace ℝ (WithHermitianGram I M k x) :=
  InnerProductSpace.rclikeToReal ℂ _

/-- The inner product of the copy is the Hermitian Gram product. -/
@[simp]
theorem inner_toWithHermitianGram (x : M) (ω η : TangentSpace I x [⋀^Fin k]→L[ℝ] ℂ) :
    ⟪toWithHermitianGram I M k x ω, toWithHermitianGram I M k x η⟫_ℂ =
      complexAlternatingFormInner (TangentSpace I x) k ω η :=
  innerProductCore_inner x ω η

/-- **Cauchy–Schwarz for the Hermitian Gram product**: `|⟪ω, η⟫| ≤ |ω| |η|`, with the norms of
the copy. -/
theorem norm_complexAlternatingFormInner_le (x : M) (ω η : TangentSpace I x [⋀^Fin k]→L[ℝ] ℂ) :
    ‖complexAlternatingFormInner (TangentSpace I x) k ω η‖ ≤
      ‖toWithHermitianGram I M k x ω‖ * ‖toWithHermitianGram I M k x η‖ := by
  rw [← inner_toWithHermitianGram]
  exact norm_inner_le_norm _ _

/-- The inner product of two elements of the copy is their Hermitian Gram product. -/
theorem inner_eq (x : M) (u v : WithHermitianGram I M k x) :
    ⟪u, v⟫_ℂ = complexAlternatingFormInner (TangentSpace I x) k u v := by
  have h := inner_toWithHermitianGram x ((toWithHermitianGram I M k x).symm u)
    ((toWithHermitianGram I M k x).symm v)
  rwa [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply,
    toWithHermitianGram_symm_apply, toWithHermitianGram_symm_apply] at h

/-- The real inner product of two elements of the copy, the real part of their Hermitian Gram
product, is the sum of the real Gram products of their real parts and of their imaginary
parts. -/
theorem real_inner_eq (x : M) (u v : WithHermitianGram I M k x) :
    ⟪u, v⟫_ℝ = TauCeti.alternatingFormInner (TangentSpace I x) k
        (reCLM.compContinuousAlternatingMap u) (reCLM.compContinuousAlternatingMap v) +
      TauCeti.alternatingFormInner (TangentSpace I x) k
        (imCLM.compContinuousAlternatingMap u) (imCLM.compContinuousAlternatingMap v) := by
  rw [real_inner_eq_re_inner ℂ, inner_eq]
  exact re_complexAlternatingFormInner _ _

/-- The squared norm of a form in the copy is the squared norm, for the real Gram metric
`TauCeti.formMetric`, of its real part plus that of its imaginary part. -/
theorem norm_toWithHermitianGram_sq (x : M) (ω : TangentSpace I x [⋀^Fin k]→L[ℝ] ℂ) :
    ‖toWithHermitianGram I M k x ω‖ ^ 2 =
      (TauCeti.formMetric I M k).inner x (reCLM.compContinuousAlternatingMap ω)
          (reCLM.compContinuousAlternatingMap ω) +
        (TauCeti.formMetric I M k).inner x (imCLM.compContinuousAlternatingMap ω)
          (imCLM.compContinuousAlternatingMap ω) := by
  rw [@norm_sq_eq_re_inner ℂ, inner_toWithHermitianGram, ← innerProductCore_inner,
    innerProductCore_inner_self, RCLike.re_to_complex, ofReal_re]

/-- The squared norm of an element of the copy is the squared norm, for the real Gram metric
`TauCeti.formMetric`, of its real part plus that of its imaginary part. -/
theorem norm_sq_eq (x : M) (u : WithHermitianGram I M k x) :
    ‖u‖ ^ 2 =
      (TauCeti.formMetric I M k).inner x (reCLM.compContinuousAlternatingMap u)
          (reCLM.compContinuousAlternatingMap u) +
        (TauCeti.formMetric I M k).inner x (imCLM.compContinuousAlternatingMap u)
          (imCLM.compContinuousAlternatingMap u) := by
  have h := norm_toWithHermitianGram_sq x ((toWithHermitianGram I M k x).symm u)
  rwa [ContinuousLinearEquiv.apply_symm_apply, toWithHermitianGram_symm_apply] at h

/-- The norm in the copy of a real multiple `r • ω` of a form `ω` is `|r|` times that of `ω`. -/
theorem norm_toWithHermitianGram_real_smul (x : M) (r : ℝ)
    (ω : TangentSpace I x [⋀^Fin k]→L[ℝ] ℂ) :
    ‖toWithHermitianGram I M k x (r • ω)‖ = |r| * ‖toWithHermitianGram I M k x ω‖ := by
  rw [show r • ω = (r : ℂ) • ω from (Complex.coe_smul r ω).symm, map_smul, norm_smul,
    Complex.norm_real, Real.norm_eq_abs]

/-- In degree one, the squared norm in the copy of the `1`-form given by a real-linear map
`ℓ : T_x M → ℂ` is `‖re ∘ ℓ‖ ^ 2 + ‖im ∘ ℓ‖ ^ 2`, with the operator norms for the Riemannian
metric. -/
theorem norm_toWithHermitianGram_ofSubsingleton_sq (x : M) (ℓ : TangentSpace I x →L[ℝ] ℂ) :
    ‖toWithHermitianGram I M 1 x
        (ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℂ (0 : Fin 1) ℓ)‖ ^ 2 =
      ‖reCLM.comp ℓ‖ ^ 2 + ‖imCLM.comp ℓ‖ ^ 2 := by
  have hsq (L : ℂ →L[ℝ] ℝ) : (TauCeti.formMetric I M 1).inner x
      (L.compContinuousAlternatingMap
        (ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℂ (0 : Fin 1) ℓ))
      (L.compContinuousAlternatingMap
        (ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℂ (0 : Fin 1) ℓ)) =
      ‖L.comp ℓ‖ ^ 2 := by
    have hL : L.compContinuousAlternatingMap
        (ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℂ (0 : Fin 1) ℓ) =
        ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℝ (0 : Fin 1) (L.comp ℓ) := by
      ext v
      simp
    rw [TauCeti.formMetric_inner, hL,
      ← ContinuousAlternatingMap.norm_ofSubsingleton (𝕜 := ℝ) (ι := Fin 1) 0 (L.comp ℓ),
      ← ContinuousAlternatingMap.sqrt_alternatingFormInner_self_one,
      Real.sq_sqrt (TauCeti.alternatingFormInner_self_nonneg _)]
  rw [norm_toWithHermitianGram_sq, hsq, hsq]

/-- In degree one, the squared norm in the copy of the `1`-form given by a real-linear map
`ℓ : T_x M → ℂ` is at most `2 * ‖ℓ‖ ^ 2`, the operator norm being that of the Riemannian
metric. -/
theorem norm_toWithHermitianGram_ofSubsingleton_sq_le (x : M) (ℓ : TangentSpace I x →L[ℝ] ℂ) :
    ‖toWithHermitianGram I M 1 x
        (ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℂ (0 : Fin 1) ℓ)‖ ^ 2 ≤
      2 * ‖ℓ‖ ^ 2 := by
  have h {L : ℂ →L[ℝ] ℝ} (hL : ‖L‖ = 1) : ‖L.comp ℓ‖ ^ 2 ≤ ‖ℓ‖ ^ 2 := by
    gcongr
    exact (L.opNorm_comp_le ℓ).trans (by rw [hL, one_mul])
  rw [norm_toWithHermitianGram_ofSubsingleton_sq]
  linarith [h reCLM_norm, h imCLM_norm]

/-- In degree one, if a real-linear map `ℓ : T_x M → ℂ` satisfies `‖ℓ v‖ ^ 2 ≤ B * ‖v‖ ^ 2` for
every tangent vector `v`, with `0 ≤ B` and the norm of the Riemannian metric, then the squared
norm in the copy of the `1`-form given by `ℓ` is at most `2 * B`. -/
theorem norm_toWithHermitianGram_ofSubsingleton_sq_le_of_norm_apply_sq_le (x : M)
    (ℓ : TangentSpace I x →L[ℝ] ℂ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ v : TangentSpace I x, ‖ℓ v‖ ^ 2 ≤ B * ‖v‖ ^ 2) :
    ‖toWithHermitianGram I M 1 x
        (ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℂ (0 : Fin 1) ℓ)‖ ^ 2 ≤
      2 * B := by
  have hℓ : ‖ℓ‖ ≤ √B := ℓ.opNorm_le_bound (Real.sqrt_nonneg B) fun v ↦ by
    rw [← Real.sqrt_sq (norm_nonneg (ℓ v)), ← Real.sqrt_sq (norm_nonneg v), ← Real.sqrt_mul hB]
    exact Real.sqrt_le_sqrt (h v)
  have hsq := pow_le_pow_left₀ (norm_nonneg ℓ) hℓ 2
  rw [Real.sq_sqrt hB] at hsq
  linarith [norm_toWithHermitianGram_ofSubsingleton_sq_le x ℓ]

/-- The squared Hermitian Gram norm of the wedge `α ∧ β` of two complex `1`-forms, taken for
the multiplication of `ℂ`, is the Gram determinant `|α|² |β|² - |⟪α, β⟫|²`. -/
theorem norm_toWithHermitianGram_wedgeMul_sq (x : M)
    (α β : TangentSpace I x [⋀^Fin 1]→L[ℝ] ℂ) :
    ‖toWithHermitianGram I M 2 x (α.wedgeMul β)‖ ^ 2 =
      ‖toWithHermitianGram I M 1 x α‖ ^ 2 * ‖toWithHermitianGram I M 1 x β‖ ^ 2 -
        ‖⟪toWithHermitianGram I M 1 x α, toWithHermitianGram I M 1 x β⟫_ℂ‖ ^ 2 := by
  have hab : ⟪toWithHermitianGram I M 1 x β, toWithHermitianGram I M 1 x α⟫_ℂ =
      conj ⟪toWithHermitianGram I M 1 x α, toWithHermitianGram I M 1 x β⟫_ℂ :=
    (inner_conj_symm _ _).symm
  rw [@norm_sq_eq_re_inner ℂ, inner_toWithHermitianGram,
    complexAlternatingFormInner_wedgeMul_wedgeMul, ← inner_toWithHermitianGram,
    ← inner_toWithHermitianGram, ← inner_toWithHermitianGram, ← inner_toWithHermitianGram,
    inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, hab, mul_conj,
    ← Complex.sq_norm]
  simp only [RCLike.re_to_complex, sub_re, ofReal_re]
  norm_cast

/-- The Hermitian Gram norm of the wedge `α ∧ β` of two complex `1`-forms, taken for the
multiplication of `ℂ`, is at most `|α| |β|`. -/
theorem norm_toWithHermitianGram_wedgeMul_le (x : M)
    (α β : TangentSpace I x [⋀^Fin 1]→L[ℝ] ℂ) :
    ‖toWithHermitianGram I M 2 x (α.wedgeMul β)‖ ≤
      ‖toWithHermitianGram I M 1 x α‖ * ‖toWithHermitianGram I M 1 x β‖ := by
  rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero,
    norm_toWithHermitianGram_wedgeMul_sq, mul_pow]
  nlinarith [sq_nonneg ‖⟪toWithHermitianGram I M 1 x α, toWithHermitianGram I M 1 x β⟫_ℂ‖]

/-- The fibre norm of the copy is continuous on the total space: it is the square root of the
sum of the squared real Gram norms of the real and imaginary parts, which are continuous. -/
instance instContinuousFiberNorm :
    TauCeti.ContinuousFiberNorm (E [⋀^Fin k]→L[ℝ] ℂ) (WithHermitianGram I M k) := by
  -- The real Gram metric is continuous on the real forms, read in the copy
  -- `TauCeti.WithFiberMetric`, and taking real or imaginary parts is continuous.
  have hpart (L : ℂ →L[ℝ] ℝ) : Continuous fun z : TotalSpace (E [⋀^Fin k]→L[ℝ] ℂ)
      (WithHermitianGram I M k) ↦
      (TauCeti.formMetric I M k).inner z.proj
        (L.compContinuousAlternatingMap ((toWithHermitianGram I M k z.proj).symm z.snd))
        (L.compContinuousAlternatingMap ((toWithHermitianGram I M k z.proj).symm z.snd)) := by
    have hv := (TauCeti.WithFiberMetric.continuous_totalSpaceMk_toWithFiberMetric_iff
      (TauCeti.formMetric I M k) (p := fun z : TotalSpace (E [⋀^Fin k]→L[ℝ] ℂ)
        (WithHermitianGram I M k) ↦ z.proj)
      (s := fun z ↦ L.compContinuousAlternatingMap
        ((toWithHermitianGram I M k z.proj).symm z.snd))).2
      (Bundle.ContinuousAlternatingMap.continuous_compContinuousAlternatingMap_trivial
        (F₁ := E) (E₁ := TangentSpace I) (ι := Fin k) L)
    simpa only [TauCeti.WithFiberMetric.inner_toWithFiberMetric] using hv.inner_bundle hv
  refine ⟨((hpart reCLM).add (hpart imCLM)).sqrt.congr fun z ↦ ?_⟩
  rw [Pi.add_apply, toWithHermitianGram_symm_apply, ← norm_sq_eq, Real.sqrt_sq (norm_nonneg _)]

/-- Over a compact subset `K` of the target of the extended chart at `x`, the trivialization at `x`
of the copy and its inverse are uniformly bounded: there are `C` and `C'` such that, at every
`y ∈ K`, every form `ω` at `φ⁻¹ y` has `‖ω‖ ≤ C ‖e ω‖` and `‖e ω‖ ≤ C' ‖ω‖`, where `e ω` is the
reading of `ω` in the trivialization, a form on the model. -/
theorem exists_norm_le_and_norm_trivializationAt_snd_le (x : M) {K : Set E}
    (hK : IsCompact K) (hKt : K ⊆ (extChartAt I x).target) :
    ∃ C C' : NNReal, ∀ y ∈ K, ∀ ω : WithHermitianGram I M k ((extChartAt I x).symm y),
      ‖ω‖ ≤ C * ‖(trivializationAt (E [⋀^Fin k]→L[ℝ] ℂ) (WithHermitianGram I M k) x
          ⟨(extChartAt I x).symm y, ω⟩).2‖ ∧
        ‖(trivializationAt (E [⋀^Fin k]→L[ℝ] ℂ) (WithHermitianGram I M k) x
          ⟨(extChartAt I x).symm y, ω⟩).2‖ ≤ C' * ‖ω‖ := by
  set e := trivializationAt (E [⋀^Fin k]→L[ℝ] ℂ) (WithHermitianGram I M k) x
  have hbase : ∀ y ∈ (extChartAt I x).target, (extChartAt I x).symm y ∈ e.baseSet := by
    intro y hy
    rw [trivializationAt_baseSet]
    exact TauCeti.extChartAt_symm_mem_chart_source hy
  obtain ⟨C, C', hC⟩ := e.exists_norm_symm_le_and_norm_le_of_isCompact ℂ
    (hK.image_of_continuousOn ((continuousOn_extChartAt_symm x).mono hKt))
    (by rintro _ ⟨y, hy, rfl⟩; exact hbase y (hKt hy))
  refine ⟨C, C', fun y hy ω ↦ ?_⟩
  have hc := hC _ ⟨y, hy, rfl⟩ (e ⟨(extChartAt I x).symm y, ω⟩).2
  rwa [e.symm_apply_apply_mk (hbase y (hKt hy))] at hc

/-- Over a compact subset `K` of the target of the extended chart at `x`, the pullbacks by the
inverse chart of forms in the copy are bounded by a constant times their Hermitian Gram norm: there
is `C` with `‖ω (dφ⁻¹ v₁, …, dφ⁻¹ vₖ)‖ ≤ C ‖ω‖ ∏ ‖vᵢ‖` at every `y ∈ K`, for every form `ω` at
`φ⁻¹ y` and all vectors `vᵢ` of the model. -/
theorem exists_norm_symm_apply_mfderivWithin_extChartAt_symm_le (x : M) {K : Set E}
    (hK : IsCompact K) (hKt : K ⊆ (extChartAt I x).target) :
    ∃ C : NNReal, ∀ y ∈ K, ∀ (ω : WithHermitianGram I M k ((extChartAt I x).symm y))
      (v : Fin k → E),
      ‖(toWithHermitianGram I M k ((extChartAt I x).symm y)).symm ω
          (fun i ↦ mfderivWithin 𝓘(ℝ, E) I (extChartAt I x).symm (Set.range I) y (v i))‖ ≤
        C * ‖ω‖ * ∏ i, ‖v i‖ := by
  obtain ⟨_, C, hC⟩ := exists_norm_le_and_norm_trivializationAt_snd_le (k := k)
    x hK hKt
  refine ⟨C, fun y hy ω v ↦ ?_⟩
  rw [← trivializationAt_extChartAt_symm_apply_snd_apply x (hKt hy)]
  refine (ContinuousAlternatingMap.le_opNorm _ _).trans ?_
  gcongr
  exact (hC y hy ω).2

/-- Over a compact subset `K` of the target of the extended chart at `x`, the Hermitian Gram norm
of a form is bounded by a constant times a bound on its pullback by the inverse chart: there is `C`
such that, at every `y ∈ K`, if a form `η` at `φ⁻¹ y` satisfies
`‖η (dφ⁻¹ v₁, …, dφ⁻¹ vₖ)‖ ≤ B ∏ ‖vᵢ‖` for all vectors `vᵢ` of the model, with `0 ≤ B`, then
`‖η‖ ≤ C B`. This is the converse of `exists_norm_symm_apply_mfderivWithin_extChartAt_symm_le`. -/
theorem exists_norm_le_of_norm_apply_mfderivWithin_extChartAt_symm_le (x : M) {K : Set E}
    (hK : IsCompact K) (hKt : K ⊆ (extChartAt I x).target) :
    ∃ C : NNReal, ∀ y ∈ K, ∀ (η : WithHermitianGram I M k ((extChartAt I x).symm y)) (B : ℝ),
      0 ≤ B → (∀ v : Fin k → E,
        ‖(toWithHermitianGram I M k ((extChartAt I x).symm y)).symm η
          (fun i ↦ mfderivWithin 𝓘(ℝ, E) I (extChartAt I x).symm (Set.range I) y (v i))‖ ≤
        B * ∏ i, ‖v i‖) → ‖η‖ ≤ C * B := by
  obtain ⟨C, _, hC⟩ := exists_norm_le_and_norm_trivializationAt_snd_le (k := k)
    x hK hKt
  refine ⟨C, fun y hy η B hB hη ↦ (hC y hy η).1.trans ?_⟩
  gcongr
  refine ContinuousAlternatingMap.opNorm_le_bound _ hB fun v ↦ ?_
  rw [trivializationAt_extChartAt_symm_apply_snd_apply x (hKt hy)]
  exact hη v

end WithHermitianGram

namespace WithHermitianGram

-- Reopened without the continuity hypothesis on the tangent metric, which a `C^n` metric gives.
variable [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-! ### Smoothness of the Hermitian Gram metric -/

section Smooth

variable {n : WithTop ℕ∞} [IsManifold I (n + 1) M]

variable [IsContMDiffRiemannianBundle I n E (fun x : M ↦ TangentSpace I x)]

/-- For a `C^n` Riemannian metric on a `C^(n+1)` manifold, the real inner product `re ⟪·, ·⟫` of
the copy is `C^n`. The metric of the copy needs the tangent metric to be continuous, which a
`C^n` metric is, by `IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle`. -/
instance instIsContMDiffRiemannianBundle :
    -- Instance search cannot find the continuity of the tangent metric from the `C^n` instance,
    -- since `I` and `n` do not appear in its conclusion, so the statement supplies it.
    letI := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := n)
      (F := E) (V := fun x : M ↦ TangentSpace I x)
    IsContMDiffRiemannianBundle I n (E [⋀^Fin k]→L[ℝ] ℂ) (WithHermitianGram I M k) := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := n)
    (F := E) (V := fun x : M ↦ TangentSpace I x)
  have : ContMDiffVectorBundle n E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  refine ⟨⟨fun x ↦ innerSL ℝ (E := WithHermitianGram I M k x), fun x ↦ ?_,
    fun _ v w ↦ (innerSL_apply_apply ℝ v w).symm⟩⟩
  set e := trivializationAt (E [⋀^Fin k]→L[ℝ] ℂ) (WithHermitianGram I M k) x
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ x
  -- The real or imaginary part of the form that reads as a constant `c` in `e` is a `C^n`
  -- section of the bundle of real forms near `x`.
  have hsec (c : E [⋀^Fin k]→L[ℝ] ℂ) (L : ℂ →L[ℝ] ℝ) :
      ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ)) n
        (fun y ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] ℝ)
          (E := fun z : M ↦ TangentSpace I z [⋀^Fin k]→L[ℝ] ℝ) y
          (L.compContinuousAlternatingMap (e.symm y c))) x := by
    have h := (TauCeti.Manifold.contMDiffOn_symm_baseSet (I := I) (e := e) (n := n) c).contMDiffAt
      (e.open_baseSet.mem_nhds hx)
    exact (Bundle.ContinuousAlternatingMap.contMDiff_compContinuousAlternatingMap_trivial
      (F₁ := E) (V := TangentSpace I) (ι := Fin k) L).contMDiffAt.comp x h
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id, TauCeti.contMDiffAt_clm_apply.2 fun u ↦
    TauCeti.contMDiffAt_clm_apply.2 fun w ↦ ?_⟩
  refine (((hsec u reCLM).alternatingFormInner_bundle (hsec w reCLM)).add
    ((hsec u imCLM).alternatingFormInner_bundle (hsec w imCLM))).congr_of_eventuallyEq ?_
  filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
  rw [inCoordinates_apply_eq₂ (F₃ := ℝ) (E₃ := fun _ : M ↦ ℝ) hy hy (by simp)]
  simp only [e, Trivialization.linearMapAt_apply, Pi.add_apply, Trivial.trivialization_apply,
    Trivial.fiberBundle_trivializationAt', Trivial.trivialization_baseSet, Set.mem_univ,
    ↓reduceIte]
  exact real_inner_eq (I := I) y _ _

/-- For a `C^n` Riemannian metric, the Hermitian Gram product of two sections of the copy that are
`C^n` within `s` at `x` is `C^n` within `s` at `x`. -/
theorem _root_.ContMDiffWithinAt.complexAlternatingFormInner_bundle
    {α β : ∀ x, WithHermitianGram I M k x} {s : Set M} {x : M}
    (hα : ContMDiffWithinAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℂ)) n
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] ℂ) y (α y)) s x)
    (hβ : ContMDiffWithinAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℂ)) n
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] ℂ) y (β y)) s x) :
    ContMDiffWithinAt I 𝓘(ℝ, ℂ) n
      (fun y ↦ complexAlternatingFormInner (TangentSpace I y) k (α y) (β y)) s x := by
  -- Not `isContinuousRiemannianBundle_tangentSpace`: the metric here is only `C^n`, `n`
  -- possibly `0`, so no `C¹` instance is available.
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := n)
    (F := E) (V := fun x : M ↦ TangentSpace I x)
  simpa only [inner_eq] using hα.inner_bundle_complex hβ

/-- For a `C^n` Riemannian metric, the Hermitian Gram product of two sections of the copy that are
`C^n` at `x` is `C^n` at `x`. -/
theorem _root_.ContMDiffAt.complexAlternatingFormInner_bundle
    {α β : ∀ x, WithHermitianGram I M k x} {x : M}
    (hα : ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℂ)) n
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] ℂ) y (α y)) x)
    (hβ : ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℂ)) n
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] ℂ) y (β y)) x) :
    ContMDiffAt I 𝓘(ℝ, ℂ) n
      (fun y ↦ complexAlternatingFormInner (TangentSpace I y) k (α y) (β y)) x :=
  ContMDiffWithinAt.complexAlternatingFormInner_bundle hα hβ

/-- For a `C^n` Riemannian metric, the Hermitian Gram product of two sections of the copy that are
`C^n` on `s` is `C^n` on `s`. -/
theorem _root_.ContMDiffOn.complexAlternatingFormInner_bundle
    {α β : ∀ x, WithHermitianGram I M k x} {s : Set M}
    (hα : ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℂ)) n
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] ℂ) y (α y)) s)
    (hβ : ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℂ)) n
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] ℂ) y (β y)) s) :
    ContMDiffOn I 𝓘(ℝ, ℂ) n
      (fun y ↦ complexAlternatingFormInner (TangentSpace I y) k (α y) (β y)) s :=
  fun x hx ↦ (hα x hx).complexAlternatingFormInner_bundle (hβ x hx)

/-- For a `C^n` Riemannian metric, the Hermitian Gram product of two `C^n` sections of the copy
is `C^n`. -/
theorem _root_.ContMDiff.complexAlternatingFormInner_bundle
    {α β : ∀ x, WithHermitianGram I M k x}
    (hα : ContMDiff I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℂ)) n
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] ℂ) y (α y)))
    (hβ : ContMDiff I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℂ)) n
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] ℂ) y (β y))) :
    ContMDiff I 𝓘(ℝ, ℂ) n
      (fun y ↦ complexAlternatingFormInner (TangentSpace I y) k (α y) (β y)) :=
  fun x ↦ (hα x).complexAlternatingFormInner_bundle (hβ x)

end Smooth

attribute [local instance] IsContMDiffRiemannianBundle.isContinuousRiemannianBundle_tangentSpace in
/-- For a `C^1` Riemannian metric on a `C^2` manifold, the real inner product `re ⟪·, ·⟫` of the
copy is `C^1`. This is the case `n = 1` of `instIsContMDiffRiemannianBundle`, which instance search
does not find from `IsManifold I 2 M`. -/
instance instIsContMDiffRiemannianBundleOne [h : IsManifold I 2 M]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] :
    IsContMDiffRiemannianBundle I 1 (E [⋀^Fin k]→L[ℝ] ℂ) (WithHermitianGram I M k) :=
  have : IsManifold I (1 + 1) M := h
  instIsContMDiffRiemannianBundle

end WithHermitianGram

end SymplecticGeometry

namespace TauCeti.SmoothForm

open SymplecticGeometry

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {k : ℕ}

/-- A smooth complex-valued form, read in the copy carrying the Hermitian Gram product, is a
continuous section. -/
theorem continuous_toWithHermitianGram (α : SmoothForm I M ℂ k) :
    Continuous fun x ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] ℂ) (E := WithHermitianGram I M k) x
      (WithHermitianGram.toWithHermitianGram I M k x (α.val x)) :=
  WithHermitianGram.continuous_totalSpaceMk_toWithHermitianGram_iff.2
    α.isSmoothForm.contMDiff.continuous

/-- A smooth complex-valued form, read in the copy carrying the Hermitian Gram product, has the
closed support of the form. -/
theorem closure_setOf_toWithHermitianGram_ne_zero (α : SmoothForm I M ℂ k) :
    closure {x | WithHermitianGram.toWithHermitianGram I M k x (α.val x) ≠ 0} =
      _root_.tsupport (α := E [⋀^Fin k]→L[ℝ] ℂ) α.val := by
  simp only [EmbeddingLike.map_ne_zero_iff]
  -- The fibre of the bundle of forms at `x` is `E [⋀^Fin k]→L[ℝ] ℂ` with its own zero, so the
  -- nonzero locus is the support of `α` by definition.
  rfl

/-- On a manifold with a `C^n` Riemannian metric, the Hermitian Gram product of two `C^n`
complex-valued forms is `C^n`. -/
theorem _root_.TauCeti.IsSmoothForm.contMDiff_complexAlternatingFormInner
    [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {n : WithTop ℕ∞} [IsManifold I (n + 1) M]
    [IsContMDiffRiemannianBundle I n E (fun x : M ↦ TangentSpace I x)]
    {α β : RoughForm I M ℂ k} (hα : IsSmoothForm I n α) (hβ : IsSmoothForm I n β) :
    ContMDiff I 𝓘(ℝ, ℂ) n
      (fun x ↦ complexAlternatingFormInner (TangentSpace I x) k (α x) (β x)) :=
  ContMDiff.complexAlternatingFormInner_bundle (α := α) (β := β) hα.contMDiff hβ.contMDiff

end TauCeti.SmoothForm

end
