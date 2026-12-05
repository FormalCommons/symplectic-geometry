/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import SymplecticGeometry.Geometry.Manifold.Complex.ConjCoordForm
public import SymplecticGeometry.Geometry.Manifold.Riemannian.ComplexFormMetric
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Hermitian.Frame
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Calculus.ContDiff.Matrix
import TauCeti.Geometry.Manifold.DifferentialForm.Regularity

/-!
# A unitary frame of `(0,1)`-forms on the source of a holomorphic chart

Let `M` be a complex manifold modelled on a finite-dimensional complex normed space `E`, with a
Riemannian metric that need not be compatible with the complex structure, and let `b` be a
complex basis of `E`, indexed by a finite linear order `ι`. On the source of the chart at `p`,
the coordinate forms `dz̄ₖ = SymplecticGeometry.conjCoordFormAt b p k` are a complex basis of the
`(0,1)`-forms at each point. This file applies the normalized Gram–Schmidt process, for the
Hermitian Gram product of `SymplecticGeometry.WithHermitianGram`, to the family `k ↦ dz̄ₖ x`
at every point `x`. The result, `SymplecticGeometry.unitaryCoframeAt b p j`, is a family of
complex `1`-forms which, on the source of the chart, is smooth, orthonormal at every point, made
of `(0,1)`-forms, and spans the `(0,1)`-forms.

Write `ω j` for `unitaryCoframeAt b p j` and `a j k x` for its coefficients in the coordinate
forms, `SymplecticGeometry.unitaryCoframeCoeffAt b p j k x`: the value of `ω j x` on the
preimage under the differential of the chart of the basis vector `b k`, so that
`ω j x = ∑ k, a j k x • dz̄ₖ x`. At every point of the source, the matrix whose entry in row `k`
and column `j` is the Hermitian product `⟪ω j x, dz̄ₖ x⟫` is a left inverse of `a x`, so `a x` is
invertible. For a smooth metric, `y ↦ a j k ((extChartAt p).symm y)` is smooth on the
chart target: it is the coordinate expression of the smooth form `ω j` evaluated on the constant
vector `b k` (Tau Ceti's `TauCeti.RoughForm.contDiffOn_inChartAt_of_contMDiffOn`).

Since `dz̄ₖ` is conjugate linear on tangent vectors, the vectors `∑ m, c j m • b m` of `E`, carried
to `x` by the differential of the inverse chart, are dual to the frame `ω` exactly when the
matrix `c` is the conjugate transpose of `(a x)⁻¹`. These coefficients `c`, read in the chart,
are `SymplecticGeometry.unitaryCoframeDualCoeffAt b p j k y`. They are smooth on the chart target
by Cramer's rule, with Tau Ceti's `ContDiffOn.matrix_det` and `ContDiffOn.matrix_adjugate`: the
proof is that of the library's `ContDiffOn.matrix_inv_apply`, which is stated for entries in the
field of scalars, here for complex entries that are smooth over `ℝ`. On each compact subset of
the target, the coefficients `a` and `c` and their iterated derivatives of bounded order are
bounded, by Tau Ceti's `ContDiffOn.exists_nonneg_bound_iteratedFDeriv_of_isOpen` applied to each
of the finitely many coefficients.

The smoothness of the frame is the Hermitian Gram–Schmidt step of
`ContMDiffOn.gramSchmidtNormed_bundle_complex`, applied to the bundle
`SymplecticGeometry.WithHermitianGram`, whose real inner product is smooth for a smooth metric.

## Main definitions

* `SymplecticGeometry.unitaryCoframeAt b p j`: the `j`-th form of the Gram–Schmidt
  orthonormalization of the coordinate `(0,1)`-forms of the chart at `p`.
* `SymplecticGeometry.unitaryCoframeCoeffAt b p j k x`: its coefficients in the coordinate
  forms.
* `SymplecticGeometry.unitaryCoframeDualCoeffAt b p j k y`: the coefficients, in the basis `b`,
  of the frame of vectors dual to the unitary frame, read in the chart.

## Main results

* `SymplecticGeometry.contMDiffOn_unitaryCoframeAt`: the forms are smooth on the source.
* `SymplecticGeometry.orthonormal_unitaryCoframeAt`: they are orthonormal for the Hermitian Gram
  product at every point of the source.
* `SymplecticGeometry.isOfType_unitaryCoframeAt`: they have type `(0,1)` there.
* `SymplecticGeometry.eq_sum_inner_smul_unitaryCoframeAt`: every `(0,1)`-form `α` at a point `x`
  of the source is `∑ j, ⟪ω j x, α⟫ • ω j x`.
* `SymplecticGeometry.norm_toWithHermitianGram_sq_eq_sum_unitaryCoframeAt` and
  `SymplecticGeometry.complexAlternatingFormInner_self_eq_sum_unitaryCoframeAt`: Parseval's
  identity, `|α|² = ∑ j, ‖⟪ω j x, α⟫‖²` for such `α`.
* `SymplecticGeometry.contMDiffOn_inner_unitaryCoframeAt`: the coefficients `x ↦ ⟪ω j x, f x⟫`
  of a form `f` smooth on a subset of the source are smooth there.
* `SymplecticGeometry.contMDiffOn_sum_smul_unitaryCoframeAt`,
  `SymplecticGeometry.isOfType_sum_smul_unitaryCoframeAt` and
  `SymplecticGeometry.inner_unitaryCoframeAt_sum_smul`: conversely, for functions `c j` smooth on
  a subset of the source, `∑ j, c j • ω j` is smooth there, of type `(0,1)`, and has the
  coefficients `c j`.
* `SymplecticGeometry.unitaryCoframeAt_eq_sum_smul`: `ω j x = ∑ k, a j k x • dz̄ₖ x`.
* `SymplecticGeometry.inner_unitaryCoframeAt_conjCoordFormAt_mul_unitaryCoframeCoeffAt`: the
  matrix of the products `⟪ω j x, dz̄ₖ x⟫`, with `k` indexing rows, is a left inverse of `a x`.
* `SymplecticGeometry.isUnit_unitaryCoframeCoeffAt`: the matrix `a x` is invertible.
* `SymplecticGeometry.contDiffOn_unitaryCoframeCoeffAt_extChartAt_symm`: the coefficients are
  smooth in the chart.
* `SymplecticGeometry.unitaryCoframeAt_apply_unitaryCoframeDualCoeffAt`: the dual frame is dual
  to the unitary frame.
* `SymplecticGeometry.contDiffOn_unitaryCoframeDualCoeffAt`: its coefficients are smooth on the
  chart target.
* `SymplecticGeometry.exists_norm_iteratedFDeriv_unitaryCoframeCoeffAt_extChartAt_symm_le` and
  `SymplecticGeometry.exists_norm_iteratedFDeriv_unitaryCoframeDualCoeffAt_le`: the coefficients
  of the frame and of its dual frame, read in the chart, with their derivatives up to any order,
  are bounded on compact subsets of the chart target.

## References

* L. Hörmander, *An introduction to complex analysis in several variables*, 3rd ed.,
  North-Holland, 1990, §5.2.
-/

public section

noncomputable section

open Bundle Set Submodule TauCeti InnerProductSpace
open scoped Manifold ContDiff InnerProductSpace TauCeti.ComplexManifold ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {ι : Type*}

namespace SymplecticGeometry

open WithHermitianGram

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] (b : Module.Basis ι ℂ E) (p : M)

/-- On the source of the chart at `p`, the coordinate forms `dz̄ₖ x`, read in the copy
`WithHermitianGram`, are complex linearly independent. -/
theorem linearIndependent_toWithHermitianGram_conjCoordFormAt [IsManifold 𝓘(ℝ, E) 1 M] {x : M}
    (hx : x ∈ (chartAt E p).source) :
    LinearIndependent ℂ fun k ↦ toWithHermitianGram 𝓘(ℝ, E) M 1 x (conjCoordFormAt b p k x) :=
  (linearIndependent_conjCoordFormAt b p hx).map'
    (toWithHermitianGram 𝓘(ℝ, E) M 1 x).toLinearEquiv.toLinearMap (LinearEquiv.ker _)

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] [LinearOrder ι]
  [LocallyFiniteOrderBot ι]

section Real

variable [IsManifold 𝓘(ℝ, E) 1 M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

/-- The unitary frame of `(0,1)`-forms of the chart at `p` for the basis `b`: at every point `x`,
the family `j ↦ unitaryCoframeAt b p j x` is the normalized Gram–Schmidt process, for the
Hermitian Gram product of complex `1`-forms, applied to the coordinate forms `k ↦ dz̄ₖ x` of the
chart. It is meaningful on the source of the chart. -/
def unitaryCoframeAt (j : ι) : RoughForm 𝓘(ℝ, E) M ℂ 1 := fun x ↦
  (toWithHermitianGram 𝓘(ℝ, E) M 1 x).symm (gramSchmidtNormed ℂ
    (fun k ↦ toWithHermitianGram 𝓘(ℝ, E) M 1 x (conjCoordFormAt b p k x)) j)

/-- The value of `unitaryCoframeAt` at a point. -/
theorem unitaryCoframeAt_apply (j : ι) (x : M) :
    unitaryCoframeAt b p j x = (toWithHermitianGram 𝓘(ℝ, E) M 1 x).symm (gramSchmidtNormed ℂ
      (fun k ↦ toWithHermitianGram 𝓘(ℝ, E) M 1 x (conjCoordFormAt b p k x)) j) :=
  (rfl)

/-- In the copy `WithHermitianGram` carrying the Hermitian Gram product, the unitary frame at
`x` is the normalized Gram–Schmidt process applied to the coordinate forms `dz̄ₖ x`. -/
theorem toWithHermitianGram_unitaryCoframeAt (j : ι) (x : M) :
    toWithHermitianGram 𝓘(ℝ, E) M 1 x (unitaryCoframeAt b p j x) = gramSchmidtNormed ℂ
      (fun k ↦ toWithHermitianGram 𝓘(ℝ, E) M 1 x (conjCoordFormAt b p k x)) j := by
  rw [unitaryCoframeAt_apply, ContinuousLinearEquiv.apply_symm_apply]

/-- At every point, the unitary frame and the coordinate forms span the same subspace of the
complex `1`-forms. -/
theorem span_range_unitaryCoframeAt (x : M) :
    span ℂ (range fun j ↦ toWithHermitianGram 𝓘(ℝ, E) M 1 x (unitaryCoframeAt b p j x)) =
      span ℂ (range fun k ↦ toWithHermitianGram 𝓘(ℝ, E) M 1 x (conjCoordFormAt b p k x)) := by
  simp only [toWithHermitianGram_unitaryCoframeAt]
  rw [span_gramSchmidtNormed_range, span_gramSchmidt]

/-- On the source of the chart at `p`, the unitary frame is orthonormal at every point for the
Hermitian Gram product. -/
theorem orthonormal_unitaryCoframeAt {x : M} (hx : x ∈ (chartAt E p).source) :
    Orthonormal ℂ fun j ↦ toWithHermitianGram 𝓘(ℝ, E) M 1 x (unitaryCoframeAt b p j x) := by
  simp only [toWithHermitianGram_unitaryCoframeAt]
  exact gramSchmidtNormed_orthonormal
    (linearIndependent_toWithHermitianGram_conjCoordFormAt b p hx)

/-- The coefficients of the unitary frame in the coordinate forms: `unitaryCoframeCoeffAt b p j k x`
is the value of `unitaryCoframeAt b p j x` on the preimage of the basis vector `b k` under the
differential of the chart at `p`, so that on the source the `j`-th form of the frame is
`∑ k, unitaryCoframeCoeffAt b p j k x • dz̄ₖ x`. -/
def unitaryCoframeCoeffAt (j k : ι) (x : M) : ℂ :=
  unitaryCoframeAt b p j x ![mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm
    (range 𝓘(ℝ, E)) (extChartAt 𝓘(ℝ, E) p x) (b k)]

/-- The definition of `unitaryCoframeCoeffAt`. -/
theorem unitaryCoframeCoeffAt_def (j k : ι) (x : M) :
    unitaryCoframeCoeffAt b p j k x =
      unitaryCoframeAt b p j x ![mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm
        (range 𝓘(ℝ, E)) (extChartAt 𝓘(ℝ, E) p x) (b k)] :=
  (rfl)

/-- On the source of the chart at `p`, the Hermitian Gram product of the `i`-th form of the
unitary frame `ω` with `∑ j, c j • ω j x` is `c i`. -/
theorem inner_unitaryCoframeAt_sum_smul [Fintype ι] {x : M} (hx : x ∈ (chartAt E p).source)
    (c : ι → ℂ) (i : ι) :
    complexAlternatingFormInner (TangentSpace 𝓘(ℝ, E) x) 1 (unitaryCoframeAt b p i x)
      (∑ j, c j • unitaryCoframeAt b p j x) = c i := by
  rw [← inner_toWithHermitianGram, map_sum]
  simp only [map_smul]
  exact (orthonormal_unitaryCoframeAt b p hx).inner_right_fintype c i

variable [Fintype ι]

/-- The coefficients of the frame of vector fields dual to the unitary frame, read in the chart
at `p`: at a point `y` of the chart target, `unitaryCoframeDualCoeffAt b p j k y` is the entry in
row `j` and column `k` of the conjugate transpose of the inverse of the matrix
`a = (unitaryCoframeCoeffAt b p j k ((extChartAt p).symm y))`. Since the coordinate forms are
conjugate linear, the vectors `∑ m, unitaryCoframeDualCoeffAt b p j m y • b m` of `E` are then
dual to the unitary frame (`unitaryCoframeAt_apply_unitaryCoframeDualCoeffAt`). -/
def unitaryCoframeDualCoeffAt (j k : ι) (y : E) : ℂ :=
  Matrix.conjTranspose (Matrix.of fun j k ↦
    unitaryCoframeCoeffAt b p j k ((extChartAt 𝓘(ℝ, E) p).symm y))⁻¹ j k

/-- The definition of `unitaryCoframeDualCoeffAt`. -/
theorem unitaryCoframeDualCoeffAt_def (j k : ι) (y : E) :
    unitaryCoframeDualCoeffAt b p j k y = Matrix.conjTranspose (Matrix.of fun j k ↦
      unitaryCoframeCoeffAt b p j k ((extChartAt 𝓘(ℝ, E) p).symm y))⁻¹ j k :=
  (rfl)

/-- The conjugate of `unitaryCoframeDualCoeffAt b p j k y` is the entry in row `k` and column `j`
of the inverse of the matrix of the coefficients of the unitary frame. -/
theorem conj_unitaryCoframeDualCoeffAt (j k : ι) (y : E) :
    conj (unitaryCoframeDualCoeffAt b p j k y) = (Matrix.of fun j k ↦
      unitaryCoframeCoeffAt b p j k ((extChartAt 𝓘(ℝ, E) p).symm y))⁻¹ k j := by
  rw [unitaryCoframeDualCoeffAt_def, Matrix.conjTranspose_apply]
  exact star_star _

end Real

section Smooth

variable [IsManifold 𝓘(ℝ, E) ∞ M]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

local instance : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, E)) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)

/-- For a smooth Riemannian metric, the forms of the unitary frame are smooth sections of the
bundle of complex `1`-forms over the source of the chart at `p`. -/
theorem contMDiffOn_unitaryCoframeAt (j : ι) :
    ContMDiffOn 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℂ)) ∞
      (fun x ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℂ)
        (E := fun x : M ↦ TangentSpace 𝓘(ℝ, E) x [⋀^Fin 1]→L[ℝ] ℂ) x (unitaryCoframeAt b p j x))
      (chartAt E p).source := by
  rw [← contMDiffOn_totalSpaceMk_toWithHermitianGram_iff]
  simp only [toWithHermitianGram_unitaryCoframeAt]
  exact ContMDiffOn.gramSchmidtNormed_bundle_complex (b := id) j
    (fun k _ ↦ contMDiffOn_totalSpaceMk_toWithHermitianGram_iff.2
      (contMDiffOn_conjCoordFormAt b p k))
    fun x hx ↦ (linearIndependent_toWithHermitianGram_conjCoordFormAt b p hx).linearIndepOn _

/-- For a smooth Riemannian metric, the coefficients of the unitary frame in the coordinate
forms, read in the chart at `p`, are smooth on the chart target. -/
theorem contDiffOn_unitaryCoframeCoeffAt_extChartAt_symm (j k : ι) :
    ContDiffOn ℝ ∞ (fun y ↦ unitaryCoframeCoeffAt b p j k ((extChartAt 𝓘(ℝ, E) p).symm y))
      (extChartAt 𝓘(ℝ, E) p).target := by
  have h := (unitaryCoframeAt b p j).contDiffOn_inChartAt_of_contMDiffOn
    (chartAt E p).open_source (contMDiffOn_unitaryCoframeAt b p j) p
  have ht : (extChartAt 𝓘(ℝ, E) p).target ⊆ interior (extChartAt 𝓘(ℝ, E) p).target ∩
      (extChartAt 𝓘(ℝ, E) p).symm ⁻¹' (chartAt E p).source := fun y hy ↦
    ⟨by rwa [(isOpen_extChartAt_target p).interior_eq], mem_preimage.2 (by
      simpa only [extChartAt_source] using (extChartAt 𝓘(ℝ, E) p).map_target hy)⟩
  refine ((ContinuousAlternatingMap.apply ℝ E ℂ ![b k]).contDiff.comp_contDiffOn
    (h.mono ht)).congr fun y hy ↦ ?_
  rw [unitaryCoframeCoeffAt_def, (extChartAt 𝓘(ℝ, E) p).right_inv hy, Function.comp_apply,
    ContinuousAlternatingMap.apply_apply, RoughForm.inChartAt_apply]
  congr 1
  ext i
  fin_cases i
  simp

/-- **Bounds on compact sets.** For a smooth Riemannian metric, on every compact subset `K` of
the target of the chart at `p` and for every order `m`, one constant bounds the norms of the
iterated derivatives of order at most `m` (the values themselves for order `0`) of the
coefficients `y ↦ unitaryCoframeCoeffAt b p j k ((extChartAt p).symm y)` of the unitary frame
read in the chart, at every point of `K` and for all `j` and `k`. -/
theorem exists_norm_iteratedFDeriv_unitaryCoframeCoeffAt_extChartAt_symm_le [Finite ι]
    {K : Set E} (hK : IsCompact K) (hKt : K ⊆ (extChartAt 𝓘(ℝ, E) p).target) (m : ℕ) :
    ∃ C, ∀ j k, ∀ l ≤ m, ∀ y ∈ K, ‖iteratedFDeriv ℝ l (fun y ↦ unitaryCoframeCoeffAt b p j k
      ((extChartAt 𝓘(ℝ, E) p).symm y)) y‖ ≤ C := by
  have := Fintype.ofFinite ι
  choose C hC0 hC using fun q : ι × ι ↦
    ((contDiffOn_unitaryCoframeCoeffAt_extChartAt_symm b p q.1 q.2).of_le
      (by exact_mod_cast le_top)).exists_nonneg_bound_iteratedFDeriv_of_isOpen (n := m)
      (isOpen_extChartAt_target p) hK hKt
  exact ⟨∑ q, C q, fun j k l hl y hy ↦ (hC (j, k) l hl y hy).trans
    (Finset.single_le_sum (fun q _ ↦ hC0 q) (Finset.mem_univ _))⟩

/-- For a smooth Riemannian metric, the Hermitian Gram products `x ↦ ⟪ω j x, f x⟫` of the forms
`ω j` of the unitary frame with a complex `1`-form `f` that is smooth on a subset `V` of the source
of the chart at `p` are smooth on `V`. -/
theorem contMDiffOn_inner_unitaryCoframeAt (j : ι) {f : RoughForm 𝓘(ℝ, E) M ℂ 1} {V : Set M}
    (hf : ContMDiffOn 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℂ)) ∞
      (fun x ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℂ)
        (E := fun x : M ↦ TangentSpace 𝓘(ℝ, E) x [⋀^Fin 1]→L[ℝ] ℂ) x (f x)) V)
    (hV : V ⊆ (chartAt E p).source) :
    ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (fun x ↦ complexAlternatingFormInner
      (TangentSpace 𝓘(ℝ, E) x) 1 (unitaryCoframeAt b p j x) (f x)) V := by
  simpa only [toWithHermitianGram_apply] using ContMDiffOn.complexAlternatingFormInner_bundle
    (contMDiffOn_totalSpaceMk_toWithHermitianGram_iff.2
      ((contMDiffOn_unitaryCoframeAt b p j).mono hV))
    (contMDiffOn_totalSpaceMk_toWithHermitianGram_iff.2 hf)

/-- For a smooth Riemannian metric and complex functions `c j` smooth on a subset `V` of the source
of the chart at `p`, the complex `1`-form `x ↦ ∑ j, c j x • ω j x`, where `ω` is the unitary
frame, is smooth on `V`. -/
theorem contMDiffOn_sum_smul_unitaryCoframeAt [Fintype ι] {c : ι → M → ℂ} {V : Set M}
    (hc : ∀ j, ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (c j) V) (hV : V ⊆ (chartAt E p).source) :
    ContMDiffOn 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℂ)) ∞
      (fun x ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℂ)
        (E := fun x : M ↦ TangentSpace 𝓘(ℝ, E) x [⋀^Fin 1]→L[ℝ] ℂ) x
        (∑ j, c j x • unitaryCoframeAt b p j x)) V := by
  rw [← contMDiffOn_totalSpaceMk_toWithHermitianGram_iff]
  simp only [map_sum, map_smul]
  exact ContMDiffOn.sum_section fun j _ ↦ (hc j).smul_totalSpace
    (contMDiffOn_totalSpaceMk_toWithHermitianGram_iff.2
      ((contMDiffOn_unitaryCoframeAt b p j).mono hV))

end Smooth

section Complex

variable [IsManifold 𝓘(ℂ, E) ∞ M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

/-- On the source of the chart at `p`, the forms of the unitary frame have type `(0,1)` for the
complex structure of `M`. -/
theorem isOfType_unitaryCoframeAt {x : M} (hx : x ∈ (chartAt E p).source) (j : ι) :
    (unitaryCoframeAt b p j x).IsOfType
      ((SmoothAlmostComplexStructure.ofComplexManifold E M).toEndomorphism x) 0 1 := by
  have hmem : toWithHermitianGram 𝓘(ℝ, E) M 1 x (unitaryCoframeAt b p j x) ∈
      span ℂ (range fun k ↦ toWithHermitianGram 𝓘(ℝ, E) M 1 x (conjCoordFormAt b p k x)) :=
    span_range_unitaryCoframeAt b p x ▸ subset_span ⟨j, rfl⟩
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hmem
  have h := congrArg (toWithHermitianGram 𝓘(ℝ, E) M 1 x).symm hc
  simp only [Finsupp.sum, map_sum, map_smul, ContinuousLinearEquiv.symm_apply_apply] at h
  rw [← h]
  exact ContinuousAlternatingMap.IsOfType.sum rfl fun k _ ↦
    (isOfType_conjCoordFormAt b p k hx).smul (c k)

variable [Fintype ι]

/-- On the source of the chart at `p`, every complex `1`-form `α` at `x` of type `(0,1)` for the
complex structure of `M` is `∑ j, ⟪ω j x, α⟫ • ω j x`, where `ω` is the unitary frame and
`⟪·, ·⟫` the Hermitian Gram product, conjugate linear in its first argument. -/
theorem eq_sum_inner_smul_unitaryCoframeAt {x : M} (hx : x ∈ (chartAt E p).source)
    {α : TangentSpace 𝓘(ℝ, E) x [⋀^Fin 1]→L[ℝ] ℂ}
    (hα : α.IsOfType ((SmoothAlmostComplexStructure.ofComplexManifold E M).toEndomorphism x) 0 1) :
    α = ∑ j, complexAlternatingFormInner (TangentSpace 𝓘(ℝ, E) x) 1 (unitaryCoframeAt b p j x) α •
      unitaryCoframeAt b p j x := by
  have hmem : toWithHermitianGram 𝓘(ℝ, E) M 1 x α ∈
      span ℂ (range fun j ↦ toWithHermitianGram 𝓘(ℝ, E) M 1 x (unitaryCoframeAt b p j x)) := by
    rw [span_range_unitaryCoframeAt, eq_sum_smul_conjCoordFormAt b p hx hα, map_sum]
    exact sum_mem fun k _ ↦ by rw [map_smul]; exact smul_mem _ _ (subset_span ⟨k, rfl⟩)
  obtain ⟨c, hc⟩ := (mem_span_range_iff_exists_fun ℂ).1 hmem
  have hcoef (j : ι) :
      complexAlternatingFormInner (TangentSpace 𝓘(ℝ, E) x) 1 (unitaryCoframeAt b p j x) α =
        c j := by
    rw [← inner_toWithHermitianGram, ← hc,
      (orthonormal_unitaryCoframeAt b p hx).inner_right_fintype]
  refine (toWithHermitianGram 𝓘(ℝ, E) M 1 x).injective ?_
  simp only [map_sum, map_smul, hcoef]
  exact hc.symm

/-- On the source of the chart at `p`, every combination `∑ j, c j • ω j x` of the forms of the
unitary frame has type `(0,1)`. -/
theorem isOfType_sum_smul_unitaryCoframeAt {x : M} (hx : x ∈ (chartAt E p).source)
    (c : ι → ℂ) :
    (∑ j, c j • unitaryCoframeAt b p j x).IsOfType
      ((SmoothAlmostComplexStructure.ofComplexManifold E M).toEndomorphism x) 0 1 :=
  ContinuousAlternatingMap.IsOfType.sum rfl fun j _ ↦
    (isOfType_unitaryCoframeAt b p hx j).smul (c j)

/-- **Parseval's identity** in the unitary frame: on the source of the chart at `p`, the squared
norm, for the Hermitian Gram product, of a complex `1`-form `α` at `x` of type `(0,1)` is the
sum of the squared moduli of its coefficients `⟪ω j x, α⟫` in the unitary frame `ω`. -/
theorem norm_toWithHermitianGram_sq_eq_sum_unitaryCoframeAt {x : M}
    (hx : x ∈ (chartAt E p).source) {α : TangentSpace 𝓘(ℝ, E) x [⋀^Fin 1]→L[ℝ] ℂ}
    (hα : α.IsOfType ((SmoothAlmostComplexStructure.ofComplexManifold E M).toEndomorphism x) 0 1) :
    ‖toWithHermitianGram 𝓘(ℝ, E) M 1 x α‖ ^ 2 =
      ∑ j, ‖complexAlternatingFormInner (TangentSpace 𝓘(ℝ, E) x) 1
        (unitaryCoframeAt b p j x) α‖ ^ 2 := by
  conv_lhs => rw [eq_sum_inner_smul_unitaryCoframeAt b p hx hα]
  simpa [map_sum, map_smul] using
    (orthonormal_unitaryCoframeAt b p hx).orthogonalFamily.norm_sum _ Finset.univ

/-- **Parseval's identity** in the unitary frame, for the Hermitian Gram product itself: on the
source of the chart at `p`, for a complex `1`-form `α` at `x` of type `(0,1)`, `⟪α, α⟫` is the sum
of the squared moduli of the coefficients `⟪ω j x, α⟫` of `α` in the unitary frame `ω`. -/
theorem complexAlternatingFormInner_self_eq_sum_unitaryCoframeAt {x : M}
    (hx : x ∈ (chartAt E p).source) {α : TangentSpace 𝓘(ℝ, E) x [⋀^Fin 1]→L[ℝ] ℂ}
    (hα : α.IsOfType ((SmoothAlmostComplexStructure.ofComplexManifold E M).toEndomorphism x) 0 1) :
    complexAlternatingFormInner (TangentSpace 𝓘(ℝ, E) x) 1 α α =
      ((∑ j, ‖complexAlternatingFormInner (TangentSpace 𝓘(ℝ, E) x) 1
        (unitaryCoframeAt b p j x) α‖ ^ 2 : ℝ) : ℂ) := by
  rw [← inner_toWithHermitianGram, inner_self_eq_norm_sq_to_K,
    ← norm_toWithHermitianGram_sq_eq_sum_unitaryCoframeAt b p hx hα]
  norm_cast

/-- On the source of the chart at `p`, the `j`-th form of the unitary frame at `x` is
`∑ k, unitaryCoframeCoeffAt b p j k x • dz̄ₖ x`. -/
theorem unitaryCoframeAt_eq_sum_smul {x : M} (hx : x ∈ (chartAt E p).source) (j : ι) :
    unitaryCoframeAt b p j x = ∑ k, unitaryCoframeCoeffAt b p j k x • conjCoordFormAt b p k x := by
  simp only [unitaryCoframeCoeffAt_def]
  exact eq_sum_smul_conjCoordFormAt b p hx (isOfType_unitaryCoframeAt b p hx j)

/-- On the source of the chart at `p`, the matrix whose entry in row `k` and column `j` is the
Hermitian Gram product `⟪ω j x, dz̄ₖ x⟫` is a left inverse of the matrix of the coefficients of
the unitary frame `ω` in the coordinate forms. -/
theorem inner_unitaryCoframeAt_conjCoordFormAt_mul_unitaryCoframeCoeffAt {x : M}
    (hx : x ∈ (chartAt E p).source) :
    (Matrix.of fun k j ↦ complexAlternatingFormInner (TangentSpace 𝓘(ℝ, E) x) 1
        (unitaryCoframeAt b p j x) (conjCoordFormAt b p k x)) *
      Matrix.of (fun j k ↦ unitaryCoframeCoeffAt b p j k x) = 1 := by
  ext k l
  -- Expand `dz̄ₖ x` in the frame and evaluate on the preimage of `b l`.
  have h := congrArg (fun α ↦ α ![mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm
      (range 𝓘(ℝ, E)) (extChartAt 𝓘(ℝ, E) p x) (b l)])
    (eq_sum_inner_smul_unitaryCoframeAt b p hx (isOfType_conjCoordFormAt b p k hx))
  simp only [ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply,
    conjCoordFormAt_apply_mfderivWithin_extChartAt_symm_basis b p l hx k,
    ← unitaryCoframeCoeffAt_def, smul_eq_mul] at h
  rw [Matrix.mul_apply, Matrix.one_apply]
  simpa only [Matrix.of_apply] using h.symm

/-- On the source of the chart at `p`, the matrix of the coefficients of the unitary frame in the
coordinate forms is invertible. -/
theorem isUnit_unitaryCoframeCoeffAt {x : M} (hx : x ∈ (chartAt E p).source) :
    IsUnit (Matrix.of fun j k ↦ unitaryCoframeCoeffAt b p j k x) :=
  .of_mul_eq_one_right _ (inner_unitaryCoframeAt_conjCoordFormAt_mul_unitaryCoframeCoeffAt b p hx)

/-- **Duality.** At a point `y` of the target of the chart at `p`, the `k`-th form of the unitary
frame at `(extChartAt p).symm y` takes the preimage under the differential of the chart of the
vector `∑ m, unitaryCoframeDualCoeffAt b p j m y • b m` to `1` if `k = j` and to `0`
otherwise. -/
theorem unitaryCoframeAt_apply_unitaryCoframeDualCoeffAt {y : E}
    (hy : y ∈ (extChartAt 𝓘(ℝ, E) p).target) (j k : ι) :
    unitaryCoframeAt b p k ((extChartAt 𝓘(ℝ, E) p).symm y)
        ![mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm (range 𝓘(ℝ, E)) y
          (∑ m, unitaryCoframeDualCoeffAt b p j m y • b m : E)] = if k = j then 1 else 0 := by
  set x := (extChartAt 𝓘(ℝ, E) p).symm y
  have hx : x ∈ (chartAt E p).source := by
    simpa only [extChartAt_source] using (extChartAt 𝓘(ℝ, E) p).map_target hy
  have hxy : extChartAt 𝓘(ℝ, E) p x = y := (extChartAt 𝓘(ℝ, E) p).right_inv hy
  have hA := (Matrix.isUnit_iff_isUnit_det _).1 (isUnit_unitaryCoframeCoeffAt b p hx)
  have hd (l : ι) (z : E) : conjCoordFormAt b p l x ![mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E)
      (extChartAt 𝓘(ℝ, E) p).symm (range 𝓘(ℝ, E)) y z] = conj (b.coord l z) := by
    have h := conjCoordFormAt_apply_mfderivWithin_extChartAt_symm b p l hx z
    rwa [hxy] at h
  rw [unitaryCoframeAt_eq_sum_smul b p hx k, ContinuousAlternatingMap.sum_apply, ← Matrix.one_apply,
    ← Matrix.mul_nonsing_inv _ hA, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [ContinuousAlternatingMap.smul_apply]
  refine (congrArg (_ • ·) (hd l _)).trans ?_
  rw [Module.Basis.coord_apply, Module.Basis.repr_sum_self, conj_unitaryCoframeDualCoeffAt,
    smul_eq_mul, Matrix.of_apply]

end Complex

section DualFrame

variable [IsManifold 𝓘(ℂ, E) ∞ M] [Fintype ι]

local instance : IsManifold 𝓘(ℝ, E) ∞ M :=
  IsManifold.restrictScalars ℝ (inferInstance : IsManifold 𝓘(ℂ, E) ∞ M)

variable [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

local instance : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, E)) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)

/-- For a smooth Riemannian metric, the coefficients of the frame dual to the unitary frame are
smooth on the target of the chart at `p`. -/
theorem contDiffOn_unitaryCoframeDualCoeffAt (j k : ι) :
    ContDiffOn ℝ ∞ (unitaryCoframeDualCoeffAt b p j k) (extChartAt 𝓘(ℝ, E) p).target := by
  have hdet (y : E) (hy : y ∈ (extChartAt 𝓘(ℝ, E) p).target) : (Matrix.of fun j k ↦
      unitaryCoframeCoeffAt b p j k ((extChartAt 𝓘(ℝ, E) p).symm y)).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).1 (isUnit_unitaryCoframeCoeffAt b p (by
      simpa only [extChartAt_source] using (extChartAt 𝓘(ℝ, E) p).map_target hy))).ne_zero
  have hM (i l : ι) : ContDiffOn ℝ ∞ (fun y ↦ (Matrix.of fun j k ↦
      unitaryCoframeCoeffAt b p j k ((extChartAt 𝓘(ℝ, E) p).symm y)) i l)
      (extChartAt 𝓘(ℝ, E) p).target :=
    contDiffOn_unitaryCoframeCoeffAt_extChartAt_symm b p i l
  -- Cramer's rule: the inverse is the adjugate divided by the determinant.
  have hinv : ContDiffOn ℝ ∞ (fun y ↦ (Matrix.of fun j k ↦
      unitaryCoframeCoeffAt b p j k ((extChartAt 𝓘(ℝ, E) p).symm y))⁻¹ k j)
      (extChartAt 𝓘(ℝ, E) p).target := by
    simp_rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
    exact ((ContDiffOn.matrix_det hM).inv hdet).mul (ContDiffOn.matrix_adjugate hM k j)
  refine (Complex.conjCLE.restrictScalars ℝ).contDiff.comp_contDiffOn hinv |>.congr fun y _ ↦ ?_
  simp [unitaryCoframeDualCoeffAt_def, Matrix.conjTranspose_apply]

/-- **Bounds on compact sets.** For a smooth Riemannian metric, on every compact subset `K` of
the target of the chart at `p` and for every order `m`, one constant bounds the norms of the
iterated derivatives of order at most `m` (the values themselves for order `0`) of the
coefficients `unitaryCoframeDualCoeffAt b p j k` of the frame dual to the unitary frame, at every
point of `K` and for all `j` and `k`. -/
theorem exists_norm_iteratedFDeriv_unitaryCoframeDualCoeffAt_le {K : Set E} (hK : IsCompact K)
    (hKt : K ⊆ (extChartAt 𝓘(ℝ, E) p).target) (m : ℕ) :
    ∃ C, ∀ j k, ∀ l ≤ m, ∀ y ∈ K,
      ‖iteratedFDeriv ℝ l (unitaryCoframeDualCoeffAt b p j k) y‖ ≤ C := by
  choose C hC0 hC using fun q : ι × ι ↦
    ((contDiffOn_unitaryCoframeDualCoeffAt b p q.1 q.2).of_le
      (by exact_mod_cast le_top)).exists_nonneg_bound_iteratedFDeriv_of_isOpen (n := m)
      (isOpen_extChartAt_target p) hK hKt
  exact ⟨∑ q, C q, fun j k l hl y hy ↦ (hC (j, k) l hl y hy).trans
    (Finset.single_le_sum (fun q _ ↦ hC0 q) (Finset.mem_univ _))⟩

end DualFrame

end SymplecticGeometry
