/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import TauCeti.Analysis.InnerProductSpace.Calculus
public import TauCeti.Geometry.Manifold.Morse.Hessian
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
import SymplecticGeometry.Analysis.Normed.Group.LocalExtr
import SymplecticGeometry.Geometry.Manifold.Immersion.Basic
import SymplecticGeometry.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.Morse.LocalDiffeomorph
import TauCeti.Geometry.Manifold.Morse.ScalarComposition
import TauCeti.Geometry.Manifold.Morse.Submersion

/-!
# Positive directions of the critical Hessian in charts

At a critical point `x` of a function `f` that is `C²` at `x`, Tau Ceti's critical Hessian
`TauCeti.criticalHessian I f x` is the Hessian of a coordinate expression of `f`, transported by
the chart derivative (`TauCeti.criticalHessian_apply_eq_of_mem_maximalAtlas`). Since the chart
derivative is invertible (`TauCeti.isInvertible_mvfderiv_extend`), the critical Hessian is positive
on some tangent vector exactly when the coordinate Hessian is positive on some vector, in any chart
of the `C²` maximal atlas (`TauCeti.exists_criticalHessian_pos_iff_of_mem_maximalAtlas`). For a
manifold modelled on a normed space `E` with the model `𝓘(ℝ, E)`, nondegeneracy of a critical
point is read in such a chart `e` itself, on `f ∘ e.symm`
(`TauCeti.isManifoldNondegenerateCriticalPoint_modelWithCornersSelf_iff_of_mem_maximalAtlas`), by
Tau Ceti's `TauCeti.isManifoldNondegenerateCriticalPoint_iff_of_mem_maximalAtlas` and
`OpenPartialHomeomorph.extend_modelWithCornersSelf`, and so is the Morse index
(`TauCeti.manifoldMorseIndex_modelWithCornersSelf_eq_morseIndex_of_mem_maximalAtlas`), by Tau
Ceti's `TauCeti.manifoldMorseIndex_eq_morseIndex_of_mem_maximalAtlas`.

The same holds along a map `π` which is `C²` at `z` with onto differential, between
boundaryless manifolds: at a critical point `π z` of `f`, the critical Hessian of `f` is positive
on some vector exactly when that of `f ∘ π` at `z` is
(`TauCeti.IsRegularPoint.exists_criticalHessian_pos_iff_comp`), by Tau Ceti's second-order chain
rule `TauCeti.criticalHessian_comp_apply`; this is the Hessian counterpart of Tau Ceti's
`TauCeti.IsRegularPoint.mem_criticalPoints_comp_iff`. A smooth embedding `Φ : F → M` of a real
normed space with the dimension of `M` has onto differential everywhere
(`Manifold.IsImmersionAt.isRegularPoint_of_finrank_eq`), since an injective linear map between
spaces of the same finite dimension is onto. So critical points of `f` and their positive Hessian
directions are read off the first and second derivatives of `f ∘ Φ`
(`TauCeti.SmoothEmbedding.mem_criticalPoints_iff_fderiv_comp_eq_zero`,
`TauCeti.SmoothEmbedding.exists_criticalHessian_pos_iff_fderiv_fderiv_comp`), and in the same way
for an embedding of `F₁ × F₂` with the product model `𝓘(ℝ, F₁).prod 𝓘(ℝ, F₂)`, such as a tube
around a ray, which gives the same critical Hessian and the same critical points as the
self-model of the product (`TauCeti.criticalHessian_modelWithCornersSelf_prod`,
`TauCeti.criticalPoints_modelWithCornersSelf_prod`), by Mathlib's `modelWithCornersSelf_prod` and
`chartedSpaceSelf_prod`.

It also says how the critical Hessian meets sums and products at an interior point where the
functions are `C²`: it is additive (`TauCeti.criticalHessian_add_of_contMDiffAt`, which is Tau
Ceti's `TauCeti.criticalHessian_add` with its hypotheses read on the manifold, and
`TauCeti.criticalHessian_sum`), and at a point where `g` and its differential vanish, the
critical Hessian of `f * g` is `f x` times that of `g`
(`TauCeti.criticalHessian_mul_of_mem_criticalPoints`), by the Leibniz rule for the second
derivative of the coordinate expressions (Tau Ceti's `TauCeti.fderiv_fderiv_add` and
`TauCeti.fderiv_fderiv_mul_apply`).

For a dependent map `φ : ∀ p, V p` into seminormed groups, such as a section of a normed vector
bundle, the function `p ↦ ‖φ p‖²` has a local minimum at each zero `x` of `φ`
(`isLocalMin_norm_sq_of_eq_zero`, in `SymplecticGeometry.Analysis.Normed.Group.LocalExtr`),
hence a critical point if `x` is an interior point
(`TauCeti.mem_criticalPoints_norm_sq_of_eq_zero`). If `φ : M → W` takes values in a real inner
product space, `M` is boundaryless and `φ` is `C²` at `x`, its critical Hessian there is
`2 ⟪dφ u, dφ w⟫` (`TauCeti.criticalHessian_norm_sq_apply_of_eq_zero`), by the second-order
chain rule and Tau Ceti's `TauCeti.fderiv_fderiv_norm_sq_apply`. For `φ = A ∘ ψ`, with `A` a
continuous linear map and `ψ` `C²` at a zero `x` of `A ∘ ψ`, this reads `2 ⟪A (dψ u), A (dψ w)⟫`
(`TauCeti.criticalHessian_norm_sq_continuousLinearMap_comp_apply_of_eq_zero`).

Let the functions `g i` be `C²`, vanish and be critical at an interior point `x` whenever
`x ∈ U i`, with critical Hessians there positive on a vector `v`. Then a finite sum
`∑ i ∈ s, b i * g i`, with nonnegative `C²` cut-offs `b i` supported in `U i` and some
`b i x > 0`, has critical Hessian positive on `v` at `x` (`TauCeti.criticalHessian_sum_mul_pos`):
near `x` only the terms with `x ∈ U i` remain, and each contributes `b i x` times the Hessian of
`g i`. This adapts Tau Ceti's first-order `SmoothPartitionOfUnity.mvfderiv_finsum_smul_pos` to
second derivatives, with the same steps. For a smooth partition of unity `φ` on a set containing
`x`, subordinate to `U`, the sum `∑ᶠ i, φ i • g i` agrees near `x` with such a finite sum, so its
critical Hessian is positive on `v` too (`SmoothPartitionOfUnity.criticalHessian_finsum_smul_pos`).

For a `C²` partial diffeomorphism `Φ` from a boundaryless manifold `M` onto an open subset of a
normed space `G`, the critical Hessian of `f` at a critical point `x` in the source of `Φ` is the
second derivative of `f ∘ Φ.symm` at `Φ x`, applied to the images of the two vectors under `dΦ`
(`PartialDiffeomorph.criticalHessian_apply_eq_fderiv_fderiv`). This is the form for partial
diffeomorphisms of `TauCeti.criticalHessian_apply_eq_of_mem_maximalAtlas`; it follows from the
second-order chain rule `TauCeti.criticalHessian_comp_apply` applied to `Φ.symm`, and
`PartialDiffeomorph.contMDiffAt_of_contDiffAt_comp_symm` gives the `C²` hypothesis on `f` that
the chain rule needs.

For a `C^n` partial diffeomorphism `Φ` between boundaryless manifolds, `2 ≤ n`, and `x` in its
source, `x` is a nondegenerate critical point of `g` exactly when `Φ x` is one of `g ∘ Φ.symm`
(`PartialDiffeomorph.isManifoldNondegenerateCriticalPoint_iff_comp_symm`), by Tau Ceti's
`IsLocalDiffeomorphAt.isManifoldNondegenerateCriticalPoint_comp_iff` applied to `Φ.symm`. When
the target is a normed space `G` with the model `𝓘(ℝ, G)`, the right side is nondegeneracy of
`g ∘ Φ.symm` in the sense of normed spaces
(`PartialDiffeomorph.isManifoldNondegenerateCriticalPoint_iff`), by Tau Ceti's
`isManifoldNondegenerateCriticalPoint_modelSpace_iff`. The same Tau Ceti lemma, for the inclusion
of an open subset `U`, shows that a point of `U` is a nondegenerate critical point of the
restriction of `f` to `U` exactly when it is one of `f`
(`TauCeti.isManifoldNondegenerateCriticalPoint_comp_subtypeVal_iff`), as Tau Ceti's
`TauCeti.mem_criticalPoints_comp_subtypeVal` does for critical points. At every point of `U`,
with no hypotheses on `f` or on the boundary, the restriction has the same Morse index as `f`
(`TauCeti.manifoldMorseIndex_comp_subtypeVal`), since the chart of `U` there agrees with that of
`M` near the base point and the Morse index depends only on the germ. The Morse index of
`g ∘ Φ.symm` at `Φ x` is that of `g` at `x` (`PartialDiffeomorph.manifoldMorseIndex_comp_symm`),
by Tau Ceti's `IsLocalDiffeomorphAt.manifoldMorseIndex_comp` applied to `Φ.symm`.

Adding a constant to `f`, or subtracting one, keeps its nondegenerate critical points
(`TauCeti.isManifoldNondegenerateCriticalPoint_add_const_iff`,
`TauCeti.isManifoldNondegenerateCriticalPoint_sub_const_iff`): read in the chart at the point, this
is Tau Ceti's `TauCeti.isNondegenerateCriticalPoint_add_const_iff`. Nor does it change the Morse
index at any point (`TauCeti.manifoldMorseIndex_add_const`,
`TauCeti.manifoldMorseIndex_sub_const`), by Tau Ceti's `TauCeti.morseIndex_const_add`. So a
function is Morse exactly when it is Morse after adding or subtracting a constant
(`TauCeti.isMorse_add_const_iff`, `TauCeti.isMorse_sub_const_iff`), by Tau Ceti's
`TauCeti.IsMorse.scalar_comp` for the translation `t ↦ t + c`.

## References

* [J. Milnor, *Morse Theory*][Milnor1963], Annals of Mathematics Studies 51,
  Princeton University Press, 1963,
  §2, for the Hessian at a critical point.
-/

public section

open Filter Topology
open scoped Manifold

namespace TauCeti

section Algebra

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] {f g : M → ℝ} {x : M}

/-- The critical Hessian of the zero function vanishes, the case `c = 0` of
`TauCeti.criticalHessian_const`. -/
@[simp]
theorem criticalHessian_zero : criticalHessian I (0 : M → ℝ) x = 0 :=
  criticalHessian_const 0

/-- At an interior point where `f` and `g` are `C²`, the critical Hessian of `f + g` is the sum
of their critical Hessians. -/
theorem criticalHessian_add_of_contMDiffAt (hf : ContMDiffAt I 𝓘(ℝ) 2 f x)
    (hg : ContMDiffAt I 𝓘(ℝ) 2 g x) (hx : I.IsInteriorPoint x) :
    criticalHessian I (f + g) x = criticalHessian I f x + criticalHessian I g x :=
  criticalHessian_add (hf.contDiffAt_comp_extChartAt_symm_of_isInteriorPoint hx)
    (hg.contDiffAt_comp_extChartAt_symm_of_isInteriorPoint hx)

/-- At an interior point where the functions `f i`, `i ∈ s`, are `C²`, the critical Hessian of
their sum is the sum of their critical Hessians. -/
theorem criticalHessian_sum {ι : Type*} (s : Finset ι) {f : ι → M → ℝ}
    (hf : ∀ i ∈ s, ContMDiffAt I 𝓘(ℝ) 2 (f i) x) (hx : I.IsInteriorPoint x) :
    criticalHessian I (∑ i ∈ s, f i) x = ∑ i ∈ s, criticalHessian I (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      criticalHessian_add_of_contMDiffAt (hf i (Finset.mem_insert_self i s))
        (contMDiffAt_finsetSum' fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)) hx,
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

/-- **The critical Hessian of a product with a function vanishing to second order.** At an
interior point `x` where `f` and `g` are `C²`, if `g x = 0` and `x` is a critical point of `g`,
then the critical Hessian of `f * g` at `x` is `f x` times that of `g`. -/
theorem criticalHessian_mul_of_mem_criticalPoints (hf : ContMDiffAt I 𝓘(ℝ) 2 f x)
    (hg : ContMDiffAt I 𝓘(ℝ) 2 g x) (hx : I.IsInteriorPoint x) (hg0 : g x = 0)
    (hgc : x ∈ criticalPoints I g) :
    criticalHessian I (f * g) x = f x • criticalHessian I g x := by
  ext v w
  rw [criticalHessian_apply_eq_fderiv_fderiv, Pi.mul_comp,
    fderiv_fderiv_mul_apply (hf.contDiffAt_comp_extChartAt_symm_of_isInteriorPoint hx)
      (hg.contDiffAt_comp_extChartAt_symm_of_isInteriorPoint hx),
    fderiv_comp_extChartAt_symm_eq_zero_of_mem_criticalPoints hgc,
    smul_apply, smul_apply,
    criticalHessian_apply_eq_fderiv_fderiv]
  simp [hg0]

/-- **The critical Hessian of a finite sum of cut-off functions at a common critical zero.** Let
`x` be an interior point and `s` a finite set of indices. For `i ∈ s`, let `b i` be `C²` at `x`,
nonnegative at `x`, with topological support in `U i`, and let `g i` be `C²`, vanish, be critical,
and have critical Hessian positive on `v` at `x` whenever `x ∈ U i`. If `b i x > 0` for some
`i ∈ s`, then the critical Hessian of `∑ i ∈ s, b i * g i` at `x` is positive on `v`. -/
theorem criticalHessian_sum_mul_pos {ι : Type*} {s : Finset ι} {b g : ι → M → ℝ}
    {U : ι → Set M} (hx : I.IsInteriorPoint x) (hbU : ∀ i ∈ s, tsupport (b i) ⊆ U i)
    (hb : ∀ i ∈ s, ContMDiffAt I 𝓘(ℝ) 2 (b i) x) (hb0 : ∀ i ∈ s, 0 ≤ b i x)
    (hg : ∀ i ∈ s, x ∈ U i → ContMDiffAt I 𝓘(ℝ) 2 (g i) x)
    (h0 : ∀ i ∈ s, x ∈ U i → g i x = 0) (hc : ∀ i ∈ s, x ∈ U i → x ∈ criticalPoints I (g i))
    {v : TangentSpace I x} (hpos : ∀ i ∈ s, x ∈ U i → 0 < criticalHessian I (g i) x v v)
    (hj : ∃ i ∈ s, 0 < b i x) :
    0 < criticalHessian I (∑ i ∈ s, b i * g i) x v v := by
  classical
  -- Near `x`, the terms with `x ∉ U i` vanish, since then `x ∉ tsupport (b i)`.
  have heq : ∑ i ∈ s, b i * g i =ᶠ[𝓝 x] ∑ i ∈ s with x ∈ U i, b i * g i := by
    have hev : ∀ᶠ y in 𝓝 x, ∀ i ∈ s, x ∉ U i → b i y = 0 :=
      (s.eventually_all.2 fun i hi ↦ by
        by_cases hxi : x ∈ U i
        · exact Eventually.of_forall fun _ h ↦ absurd hxi h
        · filter_upwards [notMem_tsupport_iff_eventuallyEq.1 fun h ↦ hxi (hbU i hi h)]
            with y hy _
          exact hy)
    filter_upwards [hev] with y hy
    simp only [Finset.sum_apply, Pi.mul_apply, Finset.sum_filter]
    exact Finset.sum_congr rfl fun i hi ↦ by split_ifs with h <;> simp [hy i hi, h]
  rw [criticalHessian_congr_of_eventuallyEq heq, criticalHessian_sum _ (fun i hi ↦
      (Finset.mem_filter.1 hi).elim fun his hxi ↦ (hb i his).mul (hg i his hxi)) hx,
    Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.1 hi).elim fun his hxi ↦
      criticalHessian_mul_of_mem_criticalPoints (hb i his) (hg i his hxi) hx (h0 i his hxi)
        (hc i his hxi)]
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul]
  obtain ⟨j, hjs, hj⟩ := hj
  have hjU : x ∈ U j := hbU j hjs (subset_tsupport _ hj.ne')
  exact Finset.sum_pos' (fun i hi ↦ (Finset.mem_filter.1 hi).elim fun his hxi ↦
      mul_nonneg (hb0 i his) (hpos i his hxi).le)
    ⟨j, Finset.mem_filter.2 ⟨hjs, hjU⟩, mul_pos hj (hpos j hjs hjU)⟩

end Algebra

section NormSq

variable {E H M W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] {x : M}

section Dependent

variable {V : M → Type*} [∀ p, SeminormedAddGroup (V p)] {φ : ∀ p, V p}

/-- An interior point `x` where a dependent map `φ` into seminormed groups, such as a section of
a normed vector bundle, vanishes is a critical point of `p ↦ ‖φ p‖²`, which has a local minimum
there. -/
theorem mem_criticalPoints_norm_sq_of_eq_zero (hφx : φ x = 0) (hx : I.IsInteriorPoint x) :
    x ∈ criticalPoints I (fun p ↦ ‖φ p‖ ^ 2) :=
  (isLocalMin_norm_sq_of_eq_zero hφx).mem_criticalPoints hx

end Dependent

variable [NormedAddCommGroup W] {φ : M → W}

/-- **The Hessian of `‖φ‖²` at a zero of `φ`.** On a boundaryless manifold, if a map `φ` into a
real inner product space is `C²` at `x` and vanishes there, then the critical Hessian of
`p ↦ ‖φ p‖²` at `x` is `2 ⟪dφ u, dφ w⟫`. -/
theorem criticalHessian_norm_sq_apply_of_eq_zero [InnerProductSpace ℝ W] [I.Boundaryless]
    (hφ : ContMDiffAt I 𝓘(ℝ, W) 2 φ x) (hφx : φ x = 0) (u w : TangentSpace I x) :
    criticalHessian I (fun p ↦ ‖φ p‖ ^ 2) x u w =
      2 * inner ℝ (E := W) (mfderiv I 𝓘(ℝ, W) φ x u) (mfderiv I 𝓘(ℝ, W) φ x w) := by
  have hcrit : φ x ∈ criticalPoints 𝓘(ℝ, W) (fun z : W ↦ ‖z‖ ^ 2) :=
    mem_criticalPoints_norm_sq_of_eq_zero (φ := id) hφx BoundarylessManifold.isInteriorPoint
  -- The second-order chain rule at the critical point `φ x = 0` of `‖·‖²`.
  have hH := criticalHessian_comp_apply (f := fun z : W ↦ ‖z‖ ^ 2) rfl
    (contDiff_norm_sq ℝ).contMDiff.contMDiffAt hφ hcrit u w
  rw [criticalHessian_modelSpace] at hH
  exact hH.trans (fderiv_fderiv_norm_sq_apply (E := W) _ _ _)

variable [InnerProductSpace ℝ W] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {A : F →L[ℝ] W} {ψ : M → F}

/-- **The Hessian of `‖A ∘ ψ‖²` at a zero.** On a boundaryless manifold, let `ψ` be a map into a
real normed space that is `C²` at `x`, and `A` a continuous linear map into a real inner product
space with `A (ψ x) = 0`. Then the critical Hessian of `p ↦ ‖A (ψ p)‖²` at `x` is
`2 ⟪A (dψ u), A (dψ w)⟫`. -/
theorem criticalHessian_norm_sq_continuousLinearMap_comp_apply_of_eq_zero [I.Boundaryless]
    (hψ : ContMDiffAt I 𝓘(ℝ, F) 2 ψ x) (hψx : A (ψ x) = 0) (u w : TangentSpace I x) :
    criticalHessian I (fun p ↦ ‖A (ψ p)‖ ^ 2) x u w =
      2 * inner ℝ (A (mfderiv I 𝓘(ℝ, F) ψ x u)) (A (mfderiv I 𝓘(ℝ, F) ψ x w)) := by
  have hD : mfderiv I 𝓘(ℝ, W) (fun p ↦ A (ψ p)) x = A.comp (mfderiv I 𝓘(ℝ, F) ψ x) :=
    (A.hasFDerivAt.hasMFDerivAt.comp x (hψ.mdifferentiableAt two_ne_zero).hasMFDerivAt).mfderiv
  refine (criticalHessian_norm_sq_apply_of_eq_zero (φ := fun p ↦ A (ψ p))
    (A.contDiff.contMDiff.contMDiffAt.comp x hψ) hψx u w).trans ?_
  rw [hD]
  -- `(A ∘L dψ) u` is `A (dψ u)` by definition of the composite. `dψ` takes values in
  -- `TangentSpace 𝓘(ℝ, F) _`, which is `F` only by definition, so `comp_apply` cannot be
  -- rewritten with here.
  rfl

end NormSq

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M]

/-- At a critical point `x` of a function `f` which is `C²` at `x`, on a boundaryless manifold,
the critical Hessian is positive on some tangent vector exactly when, in a chart `e` of the `C²`
maximal atlas whose source contains `x`, the Hessian of the coordinate expression of `f` at the
image of `x` is positive on some vector. -/
theorem exists_criticalHessian_pos_iff_of_mem_maximalAtlas {f : M → ℝ} {x : M}
    {e : OpenPartialHomeomorph M H} (he : e ∈ IsManifold.maximalAtlas I 2 M) (hx : x ∈ e.source)
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) (hcrit : x ∈ criticalPoints I f) :
    (∃ v, 0 < criticalHessian I f x v v) ↔
      ∃ w : E, 0 < fderiv ℝ (fderiv ℝ (f ∘ (e.extend I).symm)) (e.extend I x) w w := by
  obtain ⟨D, hD⟩ :=
    isInvertible_mvfderiv_extend (IsManifold.maximalAtlas_subset_of_le (by norm_num) he) hx
  simp only [criticalHessian_apply_eq_of_mem_maximalAtlas he hx hf (mem_criticalPoints.mp hcrit)]
  refine ⟨fun ⟨v, hv⟩ ↦ ⟨_, hv⟩, fun ⟨w, hw⟩ ↦ ⟨D.symm w, ?_⟩⟩
  rwa [← hD, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]

section ModelSelf

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M]
  [ChartedSpace E M]

/-- On a manifold modelled on a real normed space `E` itself, `x` is a nondegenerate critical
point of `f` exactly when `f ∘ e.symm` has a nondegenerate critical point at `e x`, for any chart
`e` of the `C²` maximal atlas whose source contains `x`. This is
`TauCeti.isManifoldNondegenerateCriticalPoint_iff_of_mem_maximalAtlas` for the model `𝓘(ℝ, E)`,
read in `e` itself rather than in its extension. -/
theorem isManifoldNondegenerateCriticalPoint_modelWithCornersSelf_iff_of_mem_maximalAtlas
    {f : M → ℝ} {x : M} {e : OpenPartialHomeomorph M E}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 2 M) (hx : x ∈ e.source) :
    IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f x ↔
      IsNondegenerateCriticalPoint (f ∘ e.symm) (e x) := by
  rw [isManifoldNondegenerateCriticalPoint_iff_of_mem_maximalAtlas he hx,
    e.extend_modelWithCornersSelf, e.coe_toPartialEquiv, e.coe_toPartialEquiv_symm]

/-- On a manifold modelled on a real normed space `E` itself, the Morse index of a function `f`
at a critical point `x` where `f` is `C²` is the Morse index of `f ∘ e.symm` at `e x`, for any
chart `e` of the `C²` maximal atlas whose source contains `x`. This is
`TauCeti.manifoldMorseIndex_eq_morseIndex_of_mem_maximalAtlas` for the model `𝓘(ℝ, E)`, read in
`e` itself rather than in its extension. -/
theorem manifoldMorseIndex_modelWithCornersSelf_eq_morseIndex_of_mem_maximalAtlas
    {f : M → ℝ} {x : M} {e : OpenPartialHomeomorph M E}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 2 M) (hx : x ∈ e.source)
    (hf : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 f x) (hcrit : mvfderiv 𝓘(ℝ, E) f x = 0) :
    manifoldMorseIndex 𝓘(ℝ, E) f x = morseIndex (f ∘ e.symm) (e x) := by
  rw [manifoldMorseIndex_eq_morseIndex_of_mem_maximalAtlas he hx hf hcrit,
    e.extend_modelWithCornersSelf, e.coe_toPartialEquiv, e.coe_toPartialEquiv_symm]

end ModelSelf

section ModelProd

variable {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂]
  [NormedSpace ℝ F₂]

/-- On a product of two normed spaces, the product of the self-models and the self-model of the
product give a function the same critical Hessian. -/
theorem criticalHessian_modelWithCornersSelf_prod (g : F₁ × F₂ → ℝ) (p : F₁ × F₂) :
    criticalHessian (𝓘(ℝ, F₁).prod 𝓘(ℝ, F₂)) g p = criticalHessian 𝓘(ℝ, F₁ × F₂) g p := by
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]

/-- On a product of two normed spaces, the product of the self-models and the self-model of the
product give a function the same critical points. -/
theorem criticalPoints_modelWithCornersSelf_prod (g : F₁ × F₂ → ℝ) :
    criticalPoints (𝓘(ℝ, F₁).prod 𝓘(ℝ, F₂)) g = criticalPoints 𝓘(ℝ, F₁ × F₂) g := by
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]

end ModelProd

section Regular

variable {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] [TopologicalSpace N] [ChartedSpace H' N]
  {f : M → ℝ} {π : N → M} {z : N}

/-- **Positive Hessian directions along a submersion.** Let `π z` be a critical point of a
function `f` which is `C²` there, and let `π` be `C²` at `z` with onto differential. Then the
critical Hessian of `f` at `π z` is positive on some tangent vector exactly when that of `f ∘ π`
at `z` is. -/
theorem IsRegularPoint.exists_criticalHessian_pos_iff_comp (hπ : IsRegularPoint J I π z)
    (hπ₂ : ContMDiffAt J I 2 π z) (hf : ContMDiffAt I 𝓘(ℝ) 2 f (π z))
    (hcrit : π z ∈ criticalPoints I f) :
    (∃ v, 0 < criticalHessian I f (π z) v v) ↔ ∃ u, 0 < criticalHessian J (f ∘ π) z u u := by
  simp only [criticalHessian_comp_apply rfl hf hπ₂ hcrit]
  exact (isRegularPoint_iff.1 hπ).exists

end Regular

/-! ### Through a smooth embedding of a vector space of the same dimension -/

namespace SmoothEmbedding

variable [FiniteDimensional ℝ E] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂]
  [NormedSpace ℝ F₂] {n : WithTop ℕ∞} {f : M → ℝ}

omit [I.Boundaryless] in
/-- **Critical points through a smooth embedding of a vector space.** Let `Φ : F → M` be a
`C^n` embedding, `n ≠ 0`, of a real normed space of the dimension of `M`, and `f` differentiable
at `Φ z`. Then `Φ z` is a critical point of `f` exactly when the derivative of `f ∘ Φ` vanishes
at `z`. -/
theorem mem_criticalPoints_iff_fderiv_comp_eq_zero (Φ : SmoothEmbedding 𝓘(ℝ, F) I n F M)
    (hn : n ≠ 0) (hdim : Module.finrank ℝ F = Module.finrank ℝ E) {z : F}
    (hf : MDifferentiableAt I 𝓘(ℝ) f (Φ z)) :
    Φ z ∈ criticalPoints I f ↔ fderiv ℝ (f ∘ Φ) z = 0 := by
  have hΦ := (Φ.isSmoothEmbedding.isImmersion.isImmersionAt z).isRegularPoint_of_finrank_eq hn hdim
  rw [← mem_criticalPoints_iff_fderiv_eq_zero,
    hΦ.mem_criticalPoints_comp_iff (Φ.contMDiff.mdifferentiableAt hn) hf]

/-- **Positive Hessian directions through a smooth embedding of a vector space.** Let
`Φ : F → M` be a `C^n` embedding, `2 ≤ n`, of a real normed space of the dimension of `M`, and
let `Φ z` be a critical point of a function `f` which is `C²` there. Then the critical Hessian of
`f` at `Φ z` is positive on some tangent vector exactly when the second derivative of `f ∘ Φ` at
`z` is positive on some vector. -/
theorem exists_criticalHessian_pos_iff_fderiv_fderiv_comp (Φ : SmoothEmbedding 𝓘(ℝ, F) I n F M)
    (hn : 2 ≤ n) (hdim : Module.finrank ℝ F = Module.finrank ℝ E) {z : F}
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f (Φ z)) (hcrit : Φ z ∈ criticalPoints I f) :
    (∃ v, 0 < criticalHessian I f (Φ z) v v) ↔
      ∃ w : F, 0 < fderiv ℝ (fderiv ℝ (f ∘ Φ)) z w w := by
  have hΦ := (Φ.isSmoothEmbedding.isImmersion.isImmersionAt z).isRegularPoint_of_finrank_eq
    (two_pos.trans_le hn).ne' hdim
  rw [hΦ.exists_criticalHessian_pos_iff_comp (Φ.contMDiff.of_le hn).contMDiffAt hf hcrit,
    criticalHessian_modelSpace]
  -- The two sides differ only in reading `F` as the tangent space at `z`.
  exact Iff.rfl

omit [I.Boundaryless] in
/-- The form of `TauCeti.SmoothEmbedding.mem_criticalPoints_iff_fderiv_comp_eq_zero` for an
embedding of a product `F₁ × F₂` with the product model, such as a tube around a ray. -/
theorem mem_criticalPoints_iff_fderiv_comp_eq_zero_prod
    (Φ : SmoothEmbedding (𝓘(ℝ, F₁).prod 𝓘(ℝ, F₂)) I n (F₁ × F₂) M) (hn : n ≠ 0)
    (hdim : Module.finrank ℝ (F₁ × F₂) = Module.finrank ℝ E) {z : F₁ × F₂}
    (hf : MDifferentiableAt I 𝓘(ℝ) f (Φ z)) :
    Φ z ∈ criticalPoints I f ↔ fderiv ℝ (f ∘ Φ) z = 0 := by
  have hΦ := (Φ.isSmoothEmbedding.isImmersion.isImmersionAt z).isRegularPoint_of_finrank_eq hn hdim
  rw [← mem_criticalPoints_iff_fderiv_eq_zero, ← criticalPoints_modelWithCornersSelf_prod,
    hΦ.mem_criticalPoints_comp_iff (Φ.contMDiff.mdifferentiableAt hn) hf]

/-- The form of `TauCeti.SmoothEmbedding.exists_criticalHessian_pos_iff_fderiv_fderiv_comp` for
an embedding of a product `F₁ × F₂` with the product model, such as a tube around a ray. -/
theorem exists_criticalHessian_pos_iff_fderiv_fderiv_comp_prod
    (Φ : SmoothEmbedding (𝓘(ℝ, F₁).prod 𝓘(ℝ, F₂)) I n (F₁ × F₂) M) (hn : 2 ≤ n)
    (hdim : Module.finrank ℝ (F₁ × F₂) = Module.finrank ℝ E) {z : F₁ × F₂}
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f (Φ z)) (hcrit : Φ z ∈ criticalPoints I f) :
    (∃ v, 0 < criticalHessian I f (Φ z) v v) ↔
      ∃ w : F₁ × F₂, 0 < fderiv ℝ (fderiv ℝ (f ∘ Φ)) z w w := by
  have hΦ := (Φ.isSmoothEmbedding.isImmersion.isImmersionAt z).isRegularPoint_of_finrank_eq
    (two_pos.trans_le hn).ne' hdim
  rw [hΦ.exists_criticalHessian_pos_iff_comp (Φ.contMDiff.of_le hn).contMDiffAt hf hcrit,
    criticalHessian_modelWithCornersSelf_prod, criticalHessian_modelSpace]
  -- The two sides differ only in reading `F₁ × F₂` as the tangent space at `z`.
  exact Iff.rfl

end SmoothEmbedding

end TauCeti

namespace SmoothPartitionOfUnity

open TauCeti

variable {ι E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] {s : Set M}
  {φ : SmoothPartitionOfUnity ι I M s} {U : ι → Set M} {q : M} {g : ι → M → ℝ}

/-- **The glued critical Hessian at a common critical zero.** Let `φ` be a smooth partition of
unity on a set `s` subordinate to `U`, and `q ∈ s` an interior point at which, for every `i` with
`q ∈ U i`, the function `g i` is `C²`, vanishes, and is critical. If the critical Hessian of every
such `g i` at `q` is positive on `v`, then so is that of `∑ᶠ i, φ i • g i`. -/
theorem criticalHessian_finsum_smul_pos (hφ : φ.IsSubordinate U) (hq : q ∈ s)
    (hqI : I.IsInteriorPoint q) (hg : ∀ i, q ∈ U i → ContMDiffAt I 𝓘(ℝ) 2 (g i) q)
    (h0 : ∀ i, q ∈ U i → g i q = 0) (hc : ∀ i, q ∈ U i → q ∈ criticalPoints I (g i))
    {v : TangentSpace I q} (hpos : ∀ i, q ∈ U i → 0 < criticalHessian I (g i) q v v) :
    0 < criticalHessian I (fun x ↦ ∑ᶠ i, φ i x • g i x) q v v := by
  -- Near `q` the sum runs over the finite set of `i` with `q` in the topological support of `φ i`.
  have heq : (fun x ↦ ∑ᶠ i, φ i x • g i x) =ᶠ[𝓝 q] ∑ i ∈ φ.fintsupport q, ⇑(φ i) * g i := by
    filter_upwards [φ.eventually_fintsupport_subset q] with y hy
    simp only [Finset.sum_apply, ← smul_eq_mul]
    refine finsum_eq_sum_of_support_subset _ fun i hi ↦ hy ?_
    exact (φ.mem_fintsupport_iff y i).mpr (subset_tsupport _ (left_ne_zero_of_smul hi))
  rw [criticalHessian_congr_of_eventuallyEq heq]
  obtain ⟨j, hj⟩ := φ.exists_pos_of_mem hq
  exact criticalHessian_sum_mul_pos (U := fun i ↦ U i) hqI (fun i _ ↦ hφ i)
    (fun i _ ↦ ((φ i).contMDiff.of_le (by simp)).contMDiffAt) (fun i _ ↦ φ.nonneg i q)
    (fun i _ ↦ hg i) (fun i _ ↦ h0 i) (fun i _ ↦ hc i) (fun i _ ↦ hpos i)
    ⟨j, (φ.mem_fintsupport_iff q j).mpr (subset_tsupport _ hj.ne'), hj⟩

end SmoothPartitionOfUnity

namespace PartialDiffeomorph

open TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : WithTop ℕ∞} {f : M → ℝ} {x : M} [I.Boundaryless]

/-- **The critical Hessian read in a partial diffeomorphism onto a normed space.** Let `Φ` be a
`C^n` partial diffeomorphism from a boundaryless manifold `M` onto an open subset of a normed
space `G`, with `2 ≤ n`, and `x` a point of its source. If `x` is a critical point of `f` and
`f ∘ Φ.symm` is `C²` at `Φ x`, the critical Hessian of `f` at `x` is the second derivative of
`f ∘ Φ.symm` at `Φ x`, evaluated on the images of the two vectors under the differential of `Φ`. -/
theorem criticalHessian_apply_eq_fderiv_fderiv (Φ : PartialDiffeomorph I 𝓘(ℝ, G) M G n)
    (hn : 2 ≤ n) (hx : x ∈ Φ.source) (hf : ContDiffAt ℝ 2 (f ∘ Φ.symm) (Φ x))
    (hcrit : x ∈ criticalPoints I f) (v w : TangentSpace I x) :
    criticalHessian I f x v w =
      fderiv ℝ (fderiv ℝ (f ∘ Φ.symm)) (Φ x) (mfderiv I 𝓘(ℝ, G) Φ x v)
        (mfderiv I 𝓘(ℝ, G) Φ x w) := by
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp at hn
  have hΦs : ContMDiffAt 𝓘(ℝ, G) I 2 Φ.symm (Φ x) :=
    (Φ.symm.contMDiffAt (Φ.map_source hx)).of_le hn
  have hΦx : Φ.symm (Φ x) = x := Φ.left_inv hx
  have h := criticalHessian_comp_apply hΦx
    (Φ.contMDiffAt_of_contDiffAt_comp_symm hn hx hf) hΦs hcrit
    (mfderiv I 𝓘(ℝ, G) Φ x v) (mfderiv I 𝓘(ℝ, G) Φ x w)
  rw [Φ.mfderiv_symm_apply_mfderiv_apply hn0 hx, Φ.mfderiv_symm_apply_mfderiv_apply hn0 hx,
    criticalHessian_modelSpace] at h
  exact h.symm

section Models

variable {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] [TopologicalSpace N] [ChartedSpace H' N]
  {g : M → ℝ}

/-- **Nondegeneracy under a partial diffeomorphism.** Let `Φ` be a `C^n` partial diffeomorphism
between boundaryless manifolds, with `2 ≤ n`, and `x` a point of its source. Then `x` is a
nondegenerate critical point of `g` exactly when `Φ x` is a nondegenerate critical point of
`g ∘ Φ.symm`. -/
theorem isManifoldNondegenerateCriticalPoint_iff_comp_symm (Φ : PartialDiffeomorph I J M N n)
    (hn : 2 ≤ n) (hx : x ∈ Φ.source) :
    IsManifoldNondegenerateCriticalPoint I g x ↔
      IsManifoldNondegenerateCriticalPoint J (g ∘ Φ.symm) (Φ x) := by
  rw [((Φ.symm.isLocalDiffeomorphAt _ _ _ (Φ.map_source hx)
    ).isManifoldNondegenerateCriticalPoint_comp_iff hn),
    ← PartialDiffeomorph.coe_toPartialEquiv_symm, Φ.left_inv hx]

/-- **Nondegeneracy read in a partial diffeomorphism onto a normed space.** Let `Φ` be a `C^n`
partial diffeomorphism from a boundaryless manifold `M` onto an open subset of a normed space `G`,
with `2 ≤ n`, and `x` a point of its source. Then `x` is a nondegenerate critical point of `g`
exactly when `Φ x` is a nondegenerate critical point of `g ∘ Φ.symm`. -/
theorem isManifoldNondegenerateCriticalPoint_iff (Φ : PartialDiffeomorph I 𝓘(ℝ, G) M G n)
    (hn : 2 ≤ n) (hx : x ∈ Φ.source) :
    IsManifoldNondegenerateCriticalPoint I g x ↔
      IsNondegenerateCriticalPoint (g ∘ Φ.symm) (Φ x) := by
  rw [Φ.isManifoldNondegenerateCriticalPoint_iff_comp_symm hn hx,
    isManifoldNondegenerateCriticalPoint_modelSpace_iff]

/-- **The Morse index carried forward by a partial diffeomorphism.** Let `Φ` be a `C^n` partial
diffeomorphism between boundaryless manifolds, with `2 ≤ n`, and `x` a point of its source at
which `g` is `C²` and critical. Then the Morse index of `g ∘ Φ.symm` at `Φ x` is that of `g` at
`x`. -/
theorem manifoldMorseIndex_comp_symm
    (Φ : PartialDiffeomorph I J M N n) (hn : 2 ≤ n) (hx : x ∈ Φ.source)
    (hg : ContMDiffAt I 𝓘(ℝ) 2 g x) (hcrit : x ∈ criticalPoints I g) :
    manifoldMorseIndex J (g ∘ Φ.symm) (Φ x) = manifoldMorseIndex I g x := by
  rw [← Φ.left_inv hx] at hg hcrit
  rw [(Φ.symm.isLocalDiffeomorphAt _ _ _ (Φ.map_source hx)).manifoldMorseIndex_comp hn hg hcrit,
    ← PartialDiffeomorph.coe_toPartialEquiv_symm, Φ.left_inv hx]

end Models

end PartialDiffeomorph

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  {f : M → ℝ}

/-- A point of an open subset `U` of a boundaryless manifold is a nondegenerate critical point of
the restriction of `f` to `U` exactly when it is a nondegenerate critical point of `f`. -/
theorem isManifoldNondegenerateCriticalPoint_comp_subtypeVal_iff
    {U : TopologicalSpace.Opens M} {x : U} :
    IsManifoldNondegenerateCriticalPoint I (f ∘ Subtype.val : U → ℝ) x ↔
      IsManifoldNondegenerateCriticalPoint I f x :=
  (isLocalDiffeomorph_subtype_val (I := I) (n := 2) x).isManifoldNondegenerateCriticalPoint_comp_iff
    le_rfl

omit [I.Boundaryless] in
/-- The Morse index of the restriction of `f` to an open subset `U`, at a point `x` of `U`, is the
Morse index of `f` at `x`. -/
@[simp]
theorem manifoldMorseIndex_comp_subtypeVal {U : TopologicalSpace.Opens M} (x : U) :
    manifoldMorseIndex I (f ∘ Subtype.val : U → ℝ) x = manifoldMorseIndex I f x := by
  rw [manifoldMorseIndex_def, manifoldMorseIndex_def, U.extChartAt_apply]
  refine morseIndex_congr_of_eventuallyEq ?_
  have hI : Tendsto I.symm (𝓝 (extChartAt I (x : M) x)) (𝓝 (chartAt H (x : M) x)) :=
    I.continuous_symm.tendsto' _ _ (by simp)
  filter_upwards [(U.chartAt_subtypeVal_symm_eventuallyEq (x := x)).comp_tendsto hI] with y hy
  simp only [extChartAt_coe_symm, Function.comp_apply] at hy ⊢
  rw [hy]

omit [I.Boundaryless] in
/-- Adding a constant to a function does not change its nondegenerate critical points. -/
@[simp]
theorem isManifoldNondegenerateCriticalPoint_add_const_iff (c : ℝ) {x : M} :
    IsManifoldNondegenerateCriticalPoint I (fun y ↦ f y + c) x ↔
      IsManifoldNondegenerateCriticalPoint I f x := by
  rw [isManifoldNondegenerateCriticalPoint_iff, isManifoldNondegenerateCriticalPoint_iff]
  exact isNondegenerateCriticalPoint_add_const_iff (f := f ∘ (extChartAt I x).symm) c

omit [I.Boundaryless] in
/-- Subtracting a constant from a function does not change its nondegenerate critical points. -/
@[simp]
theorem isManifoldNondegenerateCriticalPoint_sub_const_iff (c : ℝ) {x : M} :
    IsManifoldNondegenerateCriticalPoint I (fun y ↦ f y - c) x ↔
      IsManifoldNondegenerateCriticalPoint I f x := by
  simp only [sub_eq_add_neg, isManifoldNondegenerateCriticalPoint_add_const_iff]

omit [I.Boundaryless] in
/-- Adding a constant to a function does not change its Morse index at any point. -/
@[simp]
theorem manifoldMorseIndex_add_const (c : ℝ) (x : M) :
    manifoldMorseIndex I (fun y ↦ f y + c) x = manifoldMorseIndex I f x := by
  rw [manifoldMorseIndex_def, manifoldMorseIndex_def,
    ← morseIndex_const_add c (f ∘ (extChartAt I x).symm)]
  simp only [Function.comp_def, add_comm]

omit [I.Boundaryless] in
/-- Subtracting a constant from a function does not change its Morse index at any point. -/
@[simp]
theorem manifoldMorseIndex_sub_const (c : ℝ) (x : M) :
    manifoldMorseIndex I (fun y ↦ f y - c) x = manifoldMorseIndex I f x := by
  simp only [sub_eq_add_neg, manifoldMorseIndex_add_const]

omit [I.Boundaryless] in
/-- Adding a constant to a function does not change whether it is Morse. -/
@[simp]
theorem isMorse_add_const_iff (c : ℝ) : IsMorse I (fun y ↦ f y + c) ↔ IsMorse I f := by
  have key (g : M → ℝ) (a : ℝ) (hg : IsMorse I g) : IsMorse I (fun y ↦ g y + a) :=
    hg.scalar_comp (φ := fun t ↦ t + a) (fun _ ↦ contDiffAt_id.add contDiffAt_const)
      fun _ ↦ by simp
  refine ⟨fun h ↦ ?_, key f c⟩
  simpa using key _ (-c) h

omit [I.Boundaryless] in
/-- Subtracting a constant from a function does not change whether it is Morse. -/
@[simp]
theorem isMorse_sub_const_iff (c : ℝ) : IsMorse I (fun y ↦ f y - c) ↔ IsMorse I f := by
  simp only [sub_eq_add_neg, isMorse_add_const_iff]

omit [I.Boundaryless] in
/-- A Morse index that is less than another one is less than the dimension of the model space. -/
theorem manifoldMorseIndex_lt_finrank_of_lt {p q : M}
    (h : manifoldMorseIndex I f q < manifoldMorseIndex I f p) :
    manifoldMorseIndex I f q < Module.finrank ℝ E :=
  h.trans_le manifoldMorseIndex_le_finrank

end TauCeti

end
