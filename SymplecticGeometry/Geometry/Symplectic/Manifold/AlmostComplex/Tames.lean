/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.TwoForm
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Dual
public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Basic
import TauCeti.Geometry.Symplectic.Manifold.Flat
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import TauCeti.Geometry.Manifold.VectorBundle.Bilinear.Section
import TauCeti.Topology.Algebra.Module.BilinearForm
import TauCeti.Topology.VectorBundle.Bilinear
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.FiniteDimensional
import SymplecticGeometry.Geometry.Manifold.VectorBundle.CauchyRiemann.Basic
import SymplecticGeometry.Geometry.Symplectic.AlmostComplex

/-!
# Two almost complex structures tamed by a common form

Let `σ` be a smooth two-form on a manifold `M` that tames two smooth almost complex structures
`J` and `K`. Tau Ceti's `TauCeti.SmoothTwoForm.Tames.injective_add` shows that `J + K` is
injective on every tangent space. This file draws pointwise consequences.

* For a finite-dimensional model, `J + K` is invertible at every point, so each of `J`, `K` lies
  in the Cayley chart of the other (`TauCeti.SmoothTwoForm.Tames.isUnit_toEndomorphism_add`).
* At no point is `J` equal to `-K`, as soon as the tangent spaces are nonzero
  (`TauCeti.SmoothAlmostComplexStructure.ne_neg_of_tames`). For the Riemann sphere, with `K` the
  complex structure, this says that `J` is nowhere `-i`.
* If the tangent spaces are finite-dimensional, then at every point the `(0,1)`-projection
  `TauCeti.SmoothAlmostComplexStructure.zeroOnePart` for `K` is injective on the `(0,1)`-forms
  for `J`, with values in any complex vector bundle
  (`TauCeti.SmoothAlmostComplexStructure.injOn_zeroOnePart_of_tames`). This comes from the linear
  statement `TauCeti.SymplecticForm.Tames.eq_zero_of_isComplexAntilinear_of_isComplexLinear`: a
  one-form in the kernel of the difference is complex antilinear for `J` and complex linear for
  `K`, so it vanishes.

On a complex curve `N`, with `K` the complex structure of `N`, this file shows that the two
structures also induce the same orientation in every holomorphic chart: `J`, read in the chart,
sends `1` to the open upper half plane
(`TauCeti.SmoothAlmostComplexStructure.im_inChart_apply_one_pos_of_tames`). With `D` the
derivative of the inverse chart, the complex structure of `N` sends `D 1` to `D i`
(Tau Ceti's `ofComplexManifold_apply_mfderivWithin_extChartAt_symm_one`),
and expanding `σ` in the basis `D 1`, `D i` gives
`σ(D 1, J D 1) = Im (J.inChart y z 1) · σ(D 1, D i)`. In particular `J.inChart y z 1 ≠ -i`
(`TauCeti.SmoothAlmostComplexStructure.inChart_apply_one_ne_neg_I_of_tames`).

For a finite-dimensional model, positivity of `σ(v, A v)` on the nonzero tangent vectors is an
open condition when both the smooth two-form `σ` and a field `A` of tangent endomorphisms vary
with the point, `A` being only continuous as a section of `End(TM)`
(`TauCeti.SmoothTwoForm.eventually_forall_eval₂_pos`,
`TauCeti.SmoothTwoForm.isOpen_setOfPred_forall_eval₂_pos`). The field `x ↦ -σ(A x ·, ·)` of
bilinear forms is a continuous section of the bilinear bundle (Tau Ceti's
`TauCeti.SmoothTwoForm.contMDiff_flat` and `ContinuousAt.clm_bundle_comp`), its diagonal is
`v ↦ σ(v, A v)`, and diagonal positivity is open in the total space of that bundle
(`TauCeti.isOpen_setOf_forall_bilinear_bundle_apply_self_pos`). The proof adapts Tau Ceti's
`TauCeti.SmoothTwoForm.isOpen_setOf_forall_mem_eval₂_pos_contMDiffSection_frameTopology`, which
varies a section over a fixed compact set of points instead.

Read through the derivative of a `C¹` map `f : E' → M` from a finite-dimensional space, the
same positivity is open in the point of `E'` and an endomorphism of `E'` together
(`TauCeti.SmoothTwoForm.eventually_forall_eval₂_mfderiv_pos`): the form read through `f` is a
continuous family of bilinear forms on `E'` (Tau Ceti's
`ContMDiffWithinAt.clm_bundle_apply₂_trivial`),
and Tau Ceti's `TauCeti.isOpen_setOf_forall_bilinear_apply_endomorphism_pos` applies.

## Main results

* `TauCeti.SmoothTwoForm.Tames.isUnit_toEndomorphism_add`.
* `TauCeti.SmoothAlmostComplexStructure.ne_neg_of_tames`.
* `TauCeti.SmoothAlmostComplexStructure.injOn_zeroOnePart_of_tames`.
* `TauCeti.SmoothAlmostComplexStructure.im_inChart_apply_one_pos_of_tames`.
* `TauCeti.SmoothAlmostComplexStructure.inChart_apply_one_ne_neg_I_of_tames`.
* `TauCeti.SmoothTwoForm.eventually_forall_eval₂_pos`.
* `TauCeti.SmoothTwoForm.isOpen_setOfPred_forall_eval₂_pos`.
* `TauCeti.SmoothTwoForm.eventually_forall_eval₂_mfderiv_pos`.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix C.1.
-/

public section

open scoped ContDiff Manifold

namespace TauCeti.SmoothAlmostComplexStructure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {σ : SmoothTwoForm I M} {J K : SmoothAlmostComplexStructure I M}

/-- If a smooth two-form tames the smooth almost complex structures `J` and `K`, and the tangent
spaces are nonzero, then at no point is `J` equal to `-K`. -/
theorem ne_neg_of_tames [Nontrivial E] (hJ : σ.Tames J) (hK : σ.Tames K) (x : M) :
    J.toEndomorphism x ≠ -K.toEndomorphism x := by
  intro h
  obtain ⟨v, hv⟩ := exists_ne (0 : TangentSpace I x)
  have hv' : J.toEndomorphism x v = -K.toEndomorphism x v := by simp [h]
  exact hv (hJ.injective_add hK x (by simp [hv']))

variable {V : M → Type*} [∀ x, TopologicalSpace (V x)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℂ (V x)] [∀ x, Module ℝ (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, ContinuousSMul ℂ (V x)]

/-- If a smooth two-form tames the smooth almost complex structures `J` and `K`, and the tangent
spaces are finite-dimensional, then at every point the `(0,1)`-projection for `K` is injective on
the `(0,1)`-forms for `J` with values in a complex vector bundle `V`. -/
theorem injOn_zeroOnePart_of_tames [FiniteDimensional ℝ E] (hJ : σ.Tames J) (hK : σ.Tames K)
    (x : M) :
    Set.InjOn (K.zeroOnePart (V := V) (x := x)) {η | J.IsZeroOneForm η} := by
  intro η hη η' hη' h
  have hK₀ : K.zeroOnePart (η - η') = 0 := by
    have h' := K.zeroOnePart_add (η - η') η'
    rw [sub_add_cancel, h] at h'
    exact add_eq_right.1 h'.symm
  rw [← sub_eq_zero, ← ContinuousLinearMap.toLinearMap_eq_zero]
  refine (hJ.isNondegenerate.tames_iff.1 hJ x).eq_zero_of_isComplexAntilinear_of_isComplexLinear
    (hJ.isNondegenerate.tames_iff.1 hK x)
    (J' := DistribSMul.toLinearMap ℝ (V x) Complex.I) (isComplexAntilinear_of_apply fun v ↦ ?_)
    (isComplexLinear_of_apply fun v ↦ by simpa using zeroOnePart_eq_zero_iff.1 hK₀ v)
  simp [isZeroOneForm_iff.1 hη v, isZeroOneForm_iff.1 hη' v, smul_sub, neg_add_eq_sub]

end TauCeti.SmoothAlmostComplexStructure

namespace TauCeti.SmoothAlmostComplexStructure

open Set
open scoped TauCeti.ComplexManifold

variable {N : Type*} [TopologicalSpace N] [ChartedSpace ℂ N] [IsManifold 𝓘(ℂ) ∞ N]

/-- On a complex curve `N`, let a smooth two-form `σ` tame a smooth almost complex structure `J`
and the complex structure of `N`. Then `J`, read in the chart at `y` at a point `z` of the chart
target, sends `1` to the open upper half plane. -/
theorem im_inChart_apply_one_pos_of_tames {σ : SmoothTwoForm 𝓘(ℝ, ℂ) N}
    {J : SmoothAlmostComplexStructure 𝓘(ℝ, ℂ) N} (hJ : σ.Tames J)
    (hi : σ.Tames (ofComplexManifold ℂ N)) (y : N) {z : ℂ}
    (hz : z ∈ (extChartAt 𝓘(ℝ, ℂ) y).target) :
    0 < (J.inChart y z 1).im := by
  -- The derivative of the inverse chart, as an endomorphism of `ℂ`.
  set D : ℂ →L[ℝ] ℂ :=
    mfderivWithin 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (extChartAt 𝓘(ℝ, ℂ) y).symm (range 𝓘(ℝ, ℂ)) z
  set x := (extChartAt 𝓘(ℝ, ℂ) y).symm z
  set k := J.inChart y z 1
  have hd : D 1 ≠ 0 := by
    obtain ⟨e, he⟩ := isInvertible_mfderivWithin_extChartAt_symm hz
    exact fun h0 ↦ one_ne_zero (α := ℂ)
      (e.injective ((congrArg (· (1 : ℂ)) he).trans (h0.trans e.map_zero.symm)))
  -- `D` carries the value at `1` of `J` read in the chart to `J (D 1)`.
  have hk : D k = J x (D 1) := by
    simp only [D, k, x, 𝓘(ℝ, ℂ).range_eq_univ, mfderivWithin_univ]
    exact J.mfderiv_extChartAt_symm_inChart_apply y hz 1
  -- The complex structure of `N` sends `D 1` to `D i`, since the charts are holomorphic.
  have hI : D Complex.I = ofComplexManifold ℂ N x (D 1) :=
    (ofComplexManifold_apply_mfderivWithin_extChartAt_symm_one hz).symm
  -- In the basis `D 1, D i` of the tangent space at `x`, the value of `σ` on `D 1` and `D k`
  -- is `Im k` times its value on `D 1` and `D i`.
  have h3 : SmoothBundleForm.eval₂ σ x (D 1) (D k) =
      k.im * SmoothBundleForm.eval₂ σ x (D 1) (D Complex.I) := by
    have ha : D 1 = (1 : ℝ) • D 1 + (0 : ℝ) • D Complex.I := by simp
    refine (congrArg₂ (fun a b ↦ SmoothBundleForm.eval₂ σ x a b) ha
      (D.apply_eq_re_smul_one_add_im_smul_I k)).trans ?_
    refine (SmoothTwoForm.eval₂_smul_add_smul σ x (D 1) (D Complex.I) 1 0 k.re k.im).trans ?_
    ring
  have h1 := SmoothTwoForm.tames_iff.1 hJ x (D 1) hd
  have h2 := SmoothTwoForm.tames_iff.1 hi x (D 1) hd
  rw [← hk, h3, hI] at h1
  exact pos_of_mul_pos_left h1 h2.le

/-- On a complex curve `N`, let a smooth two-form `σ` tame a smooth almost complex structure `J`
and the complex structure of `N`. Then `J`, read in the chart at `y` at a point `z` of the chart
target, does not send `1` to `-i`. -/
theorem inChart_apply_one_ne_neg_I_of_tames {σ : SmoothTwoForm 𝓘(ℝ, ℂ) N}
    {J : SmoothAlmostComplexStructure 𝓘(ℝ, ℂ) N} (hJ : σ.Tames J)
    (hi : σ.Tames (ofComplexManifold ℂ N)) (y : N) {z : ℂ}
    (hz : z ∈ (extChartAt 𝓘(ℝ, ℂ) y).target) :
    J.inChart y z 1 ≠ -Complex.I := fun h ↦ by
  have := im_inChart_apply_one_pos_of_tames hJ hi y hz
  rw [h] at this
  norm_num at this

end TauCeti.SmoothAlmostComplexStructure

namespace TauCeti.SmoothTwoForm

open _root_.Bundle Filter Set
open scoped Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] (σ : SmoothTwoForm I M)
  {A : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x}

variable {σ} in
/-- **Structures tamed by a common form lie in each other's Cayley charts**: for a
finite-dimensional model, if `σ` tames `J₀` and `J`, then `J₀ + J` is invertible at every point. -/
theorem Tames.isUnit_toEndomorphism_add {J₀ J : SmoothAlmostComplexStructure I M}
    (h₀ : σ.Tames J₀) (h : σ.Tames J) (x : M) :
    IsUnit (J₀.toEndomorphism x + J.toEndomorphism x) := by
  have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  refine ContinuousLinearMap.isUnit_of_isUnit_toLinearMap_of_finiteDimensional ?_
  exact LinearMap.isUnit_iff_ker_eq_bot _ |>.2 (LinearMap.ker_eq_bot.2 (h₀.injective_add h x))

/-- For a finite-dimensional model, if `σ(v, A x₀ v) > 0` for every nonzero tangent vector `v`
at `x₀`, and the field `A` of tangent endomorphisms is continuous at `x₀` as a section of
`End(TM)`, then `σ(v, A x v) > 0` for every nonzero `v` at every point `x` near `x₀`. -/
theorem eventually_forall_eval₂_pos {x₀ : M}
    (hA : ContinuousAt (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) x (A x)) x₀)
    (h₀ : ∀ v : TangentSpace I x₀, v ≠ 0 → 0 < σ.eval₂ x₀ v (A x₀ v)) :
    ∀ᶠ x in 𝓝 x₀, ∀ v : TangentSpace I x, v ≠ 0 → 0 < σ.eval₂ x v (A x v) := by
  -- The bilinear form `(v, w) ↦ -σ(A v, w)` has diagonal `v ↦ σ(v, A v)`.
  have key (x : M) (v : TangentSpace I x) :
      ((-σ).flat x).comp (A x) v v = σ.eval₂ x v (A x v) := by
    rw [ContinuousLinearMap.comp_apply, flat_apply, SmoothBundleForm.eval₂_neg,
      SmoothBundleForm.eval₂_swap, neg_neg]
  have hc := ((-σ).contMDiff_flat.continuous.continuousAt (x := x₀)).clm_bundle_comp
    (F₃ := E →L[ℝ] ℝ) (E₃ := fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) hA
  simpa only [key] using hc.eventually
    (isOpen_setOf_forall_bilinear_bundle_apply_self_pos.mem_nhds fun v hv ↦
      (key x₀ v).symm ▸ h₀ v hv)

/-- For a finite-dimensional model, if the field `A` of tangent endomorphisms is continuous on an
open set `U` as a section of `End(TM)`, then the points of `U` at which `σ(v, A x v) > 0` for every
nonzero tangent vector `v` form an open set. -/
theorem isOpen_setOfPred_forall_eval₂_pos {U : Set M} (hU : IsOpen U)
    (hA : ContinuousOn (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) x (A x)) U) :
    IsOpen {x | x ∈ U ∧ ∀ v : TangentSpace I x, v ≠ 0 → 0 < σ.eval₂ x v (A x v)} := by
  refine isOpen_iff_mem_nhds.2 fun x hx ↦ ?_
  filter_upwards [hU.mem_nhds hx.1,
    σ.eventually_forall_eval₂_pos ((hA x hx.1).continuousAt (hU.mem_nhds hx.1)) hx.2]
    with y hy hy' using ⟨hy, hy'⟩

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']

omit [FiniteDimensional ℝ E] in
/-- Let `f : E' → M` be `C¹` at `z₀`, with `E'` a finite-dimensional space, and let `A₀`
be an endomorphism of `E'` such that `σ(df u, df (A₀ u))` is positive at `f z₀` for every
nonzero `u`. Then the same holds at `f z`, with `A` in place of `A₀`, for every pair `(z, A)`
near `(z₀, A₀)`: taming, read through the derivative of `f`, is an open condition on the point
and the endomorphism together. -/
theorem eventually_forall_eval₂_mfderiv_pos {f : E' → M} {z₀ : E'} {A₀ : E' →L[ℝ] E'}
    (hf : ContMDiffAt 𝓘(ℝ, E') I 1 f z₀)
    (h₀ : ∀ u : E', u ≠ 0 → 0 < σ.eval₂ (f z₀) (mfderiv 𝓘(ℝ, E') I f z₀ u)
      (mfderiv 𝓘(ℝ, E') I f z₀ (A₀ u))) :
    ∀ᶠ p : E' × (E' →L[ℝ] E') in 𝓝 (z₀, A₀), ∀ u : E', u ≠ 0 →
      0 < σ.eval₂ (f p.1) (mfderiv 𝓘(ℝ, E') I f p.1 u)
        (mfderiv 𝓘(ℝ, E') I f p.1 (p.2 u)) := by
  -- The form read through `f`, as a bilinear form on `E'` depending on the point.
  set B : E' → E' →L[ℝ] E' →L[ℝ] ℝ := fun z ↦
    (ContinuousLinearMap.compL ℝ E' E ℝ).flip (mfderiv 𝓘(ℝ, E') I f z) ∘L
      ((σ.flat (f z) : E →L[ℝ] E →L[ℝ] ℝ) ∘L (mfderiv 𝓘(ℝ, E') I f z : E' →L[ℝ] E))
  have hB (z u w : E') : B z u w = σ.eval₂ (f z) (mfderiv 𝓘(ℝ, E') I f z u)
      (mfderiv 𝓘(ℝ, E') I f z w) :=
    -- `B z u w` unfolds to `σ.flat (f z) (mfderiv f z u) (mfderiv f z w)`.
    flat_apply σ (f z) _ _
  -- Each entry of `B` is continuous at `z₀`: it pairs two sections along `f` with `σ`.
  have hU (u : E') : ContMDiffAt 𝓘(ℝ, E') (I.prod 𝓘(ℝ, E)) 0
      (fun z ↦ TotalSpace.mk' E (E := TangentSpace I) (f z) (mfderiv 𝓘(ℝ, E') I f z u)) z₀ := by
    -- The constant section `z ↦ (z, u)` of the tangent bundle of `E'`, followed by `tangentMap f`.
    have hu : ContMDiffAt 𝓘(ℝ, E') 𝓘(ℝ, E').tangent 0
        (fun z ↦ TotalSpace.mk' E' (E := TangentSpace 𝓘(ℝ, E')) z u) z₀ :=
      (contMDiffAt_section_iff z₀).2 (by simpa using contMDiffAt_const)
    exact (hf.contMDiffAt_tangentMap (X := ⟨z₀, u⟩) (m := 0) (by norm_num)).comp z₀ hu
  have hc : ContinuousAt B z₀ :=
    continuousAt_clm_apply.2 fun u ↦ continuousAt_clm_apply.2 fun w ↦
      (continuousWithinAt_univ _ _).1
        ((((σ.contMDiff_flat (f z₀)).of_le (by simp)).comp z₀ (hf.of_le (by simp))
          ).clm_bundle_apply₂_trivial
          (hU u) (hU w)).continuousWithinAt
  have hc' : ContinuousAt (Prod.map B id) (z₀, A₀) := hc.prodMap continuousAt_id
  filter_upwards [hc'.eventually_mem
    (isOpen_setOf_forall_bilinear_apply_endomorphism_pos.mem_nhds fun u hu ↦ by
      simpa [hB] using h₀ u hu)] with p hp u hu
  simpa [hB] using hp u hu
end TauCeti.SmoothTwoForm
