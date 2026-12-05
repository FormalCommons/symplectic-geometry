/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
public import TauCeti.Geometry.Manifold.Complex.Orientation
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Basic
public import TauCeti.Topology.Algebra.Module.Alternating.AlmostComplexType
public import SymplecticGeometry.Geometry.Manifold.Riemannian.ComplexFormMetric
import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne
import TauCeti.Geometry.Manifold.ContMDiff.MFDeriv
import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars
import SymplecticGeometry.Geometry.Manifold.Complex.TangentCoordinates

/-!
# The coordinate `(0,1)`-forms of a holomorphic chart

Let `M` be a complex manifold modelled on a finite-dimensional complex normed space `E`, `p` a
point of `M` and `b` a complex basis of `E`. The coordinate functions of the chart at `p` for
`b` are `zₖ = b.coord k ∘ extChartAt p`. This file defines their conjugate differentials
`dz̄ₖ` as complex-valued `1`-forms on `M` (`SymplecticGeometry.conjCoordFormAt`): at `x`, the
form `v ↦ conj (b.coord k (d(extChartAt p)_x v))`. The form is defined at every point, but it is
only meaningful on the source of the chart, where the statements below hold. On the model space
`ι → ℂ` itself, Tau Ceti's `ContinuousAlternatingMap.conjCoordForm` gives the corresponding
constant forms and their wedge products.

The chart is holomorphic, so its real differential is complex linear and each `dz̄ₖ` is conjugate
linear, that is of type `(0,1)` for the complex structure of `M`. Through the differential of the
chart, a real isomorphism at every point of the source, the `dz̄ₖ` become the conjugates of the
coordinate functionals of `b`; so at each such point they form a complex basis of the
`(0,1)`-forms. On the source, `dz̄ₖ` is the differential of the smooth function `z̄ₖ`, hence
smooth, and read in the chart it is the constant form `conj ∘ b.coord k`.

## Main definitions

* `SymplecticGeometry.conjCoordFormAt b p k`: the form `dz̄ₖ` of the chart at `p` for `b`.

## Main results

* `SymplecticGeometry.conjCoordFormAt_apply`:
  `dz̄ₖ x ![v] = conj (b.coord k (d(extChartAt p)_x v))`.
* `SymplecticGeometry.conjCoordFormAt_apply_mfderivWithin_extChartAt_symm_basis`: on the source,
  `dz̄ⱼ x` is `1` on the preimage of `b j` under the differential of the chart, and `0` on that
  of `b k` for `k ≠ j`.
* `SymplecticGeometry.linearIndependent_conjCoordFormAt`: on the source, the `dz̄ₖ x` are
  complex linearly independent.
* `SymplecticGeometry.mpullbackWithin_extChartAt_symm_conjCoordFormAt`: at every point of the
  chart target, the pullback of `dz̄ₖ` by the inverse chart is the constant form
  `conj ∘ b.coord k`.
* `SymplecticGeometry.isOfType_conjCoordFormAt`: on the source, `dz̄ₖ x` has type `(0,1)` for
  the complex structure of `M`.
* `SymplecticGeometry.eq_sum_smul_conjCoordFormAt`: on the source, every `(0,1)`-form `α` at `x`
  is `∑ k, α ![wₖ] • dz̄ₖ x`, with `wₖ` the preimage of `b k` under the differential of the chart.
* `SymplecticGeometry.contMDiffOn_conjCoordFormAt`: `x ↦ dz̄ₖ x` is a smooth section of the
  bundle of complex `1`-forms over the source, and
  `SymplecticGeometry.contMDiffOn_toWithHermitianGram_conjCoordFormAt` says the same for its
  copy `SymplecticGeometry.WithHermitianGram`.

## References

* [L. Hörmander, *An introduction to complex analysis in several variables*][Hormander1990],
  §5.2.
* [P. Griffiths and J. Harris, *Principles of Algebraic Geometry*][GriffithsHarris1978],
  Chapter 0, §2.
-/

public section

noncomputable section

open Bundle Complex Set TauCeti
open scoped Manifold ContDiff ComplexConjugate TauCeti.ComplexManifold

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] {ι : Type*}

variable (b : Module.Basis ι ℂ E) (p : M) (k : ι)

/-- The coordinate `(0,1)`-form `dz̄ₖ` of the chart at `p` for the complex basis `b` of `E`: at
`x`, the complex-valued `1`-form `v ↦ conj (b.coord k (d(extChartAt p)_x v))`, the conjugate of
the differential of the `k`-th coordinate function of the chart. It is meaningful on the source of
the chart. -/
def conjCoordFormAt : RoughForm 𝓘(ℝ, E) M ℂ 1 := fun x ↦
  ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace 𝓘(ℝ, E) x) ℂ (0 : Fin 1)
    ((conjCLE.toContinuousLinearMap ∘L
        (LinearMap.toContinuousLinearMap (b.coord k)).restrictScalars ℝ) ∘L
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p) x)

/-- The definition of `conjCoordFormAt`. -/
theorem conjCoordFormAt_def (x : M) :
    conjCoordFormAt b p k x =
      ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace 𝓘(ℝ, E) x) ℂ (0 : Fin 1)
        ((conjCLE.toContinuousLinearMap ∘L
            (LinearMap.toContinuousLinearMap (b.coord k)).restrictScalars ℝ) ∘L
          mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p) x) :=
  (rfl)

/-- The value of `dz̄ₖ` at `x` on a tangent vector `v`: the conjugate of the `k`-th coordinate
for `b` of the image of `v` under the differential of the chart at `p`. -/
@[simp]
theorem conjCoordFormAt_apply (x : M) (v : TangentSpace 𝓘(ℝ, E) x) :
    conjCoordFormAt b p k x ![v] =
      conj (b.coord k (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p) x v)) := by
  rw [conjCoordFormAt_def, ContinuousAlternatingMap.ofSubsingleton_apply_apply]
  -- What is left is a composition of linear maps applied to `v`. Its rewriting lemmas do not
  -- unify here, where the tangent space at the image of `x` is `E` only by definition.
  rfl

section Real

variable [IsManifold 𝓘(ℝ, E) 1 M]

/-- On the source of the chart at `p`, `dz̄ₖ` at `x` takes the preimage under the differential of
the chart of a vector `z` of `E` to `conj (b.coord k z)`. -/
theorem conjCoordFormAt_apply_mfderivWithin_extChartAt_symm {x : M}
    (hx : x ∈ (chartAt E p).source) (z : E) :
    conjCoordFormAt b p k x ![mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm
        (range 𝓘(ℝ, E)) (extChartAt 𝓘(ℝ, E) p x) z] = conj (b.coord k z) := by
  refine (conjCoordFormAt_apply b p k x _).trans ?_
  have h := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm' (I := 𝓘(ℝ, E)) (x := p)
    (by rwa [extChartAt_source])
  exact congrArg (fun w : E ↦ conj (b.coord k w)) (DFunLike.congr_fun h z)

/-- On the source of the chart at `p`, `dz̄ⱼ` at `x` takes the preimage under the differential of
the chart of the basis vector `b k` to `1` if `j = k` and to `0` otherwise. -/
theorem conjCoordFormAt_apply_mfderivWithin_extChartAt_symm_basis [DecidableEq ι] {x : M}
    (hx : x ∈ (chartAt E p).source) (j : ι) :
    conjCoordFormAt b p j x ![mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm
        (range 𝓘(ℝ, E)) (extChartAt 𝓘(ℝ, E) p x) (b k)] = if j = k then 1 else 0 := by
  rw [conjCoordFormAt_apply_mfderivWithin_extChartAt_symm b p j hx, Module.Basis.coord_apply,
    Module.Basis.repr_self, Finsupp.single_apply]
  split_ifs <;> simp_all [eq_comm]

/-- On the source of the chart at `p`, the forms `dz̄ₖ` at `x` are complex linearly
independent. -/
theorem linearIndependent_conjCoordFormAt {x : M} (hx : x ∈ (chartAt E p).source) :
    LinearIndependent ℂ (fun k ↦ conjCoordFormAt b p k x) := by
  classical
  rw [linearIndependent_iff']
  intro s g hg i hi
  -- Evaluate on the preimage `w` of `b i` under the differential of the chart.
  set w : TangentSpace 𝓘(ℝ, E) x := mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm
    (range 𝓘(ℝ, E)) (extChartAt 𝓘(ℝ, E) p x) (b i)
  have hw (j : ι) : conjCoordFormAt b p j x ![w] = if j = i then 1 else 0 :=
    conjCoordFormAt_apply_mfderivWithin_extChartAt_symm_basis b p i hx j
  have h := congrArg (fun α ↦ α ![w]) hg
  simp only [ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply, hw,
    smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', hi] at h
  exact h

/-- **`dz̄ₖ` in the chart.** At every point `y` of the target of the extended chart `φ` at `p`, the
pullback of `dz̄ₖ` by `φ⁻¹` is the constant form `conj ∘ b.coord k`. -/
theorem mpullbackWithin_extChartAt_symm_conjCoordFormAt {y : E}
    (hy : y ∈ (extChartAt 𝓘(ℝ, E) p).target) :
    mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm (range 𝓘(ℝ, E))
        (conjCoordFormAt b p k) y =
      ContinuousAlternatingMap.ofSubsingleton ℝ E ℂ (0 : Fin 1)
        (conjCLE.toContinuousLinearMap ∘L
          (LinearMap.toContinuousLinearMap (b.coord k)).restrictScalars ℝ) := by
  ext v
  set Λ : E →L[ℝ] ℂ := conjCLE.toContinuousLinearMap ∘L
    (LinearMap.toContinuousLinearMap (b.coord k)).restrictScalars ℝ
  simp only [mpullbackWithin_apply, conjCoordFormAt_def,
    ContinuousAlternatingMap.ofSubsingleton_apply_apply]
  -- The differential of `φ` at `φ⁻¹ y` inverts that of `φ⁻¹` at `y`.
  have h := DFunLike.congr_fun (mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm
    (I := 𝓘(ℝ, E)) hy) (v 0)
  exact (congrArg Λ h).trans
    (ContinuousAlternatingMap.ofSubsingleton_apply_apply ℝ E ℂ (0 : Fin 1) Λ v).symm

end Real

section Complex

variable [IsManifold 𝓘(ℂ, E) ∞ M]

/-- On the source of the chart at `p`, the form `dz̄ₖ` has type `(0,1)` for the complex structure
of `M`: since the chart is holomorphic, `dz̄ₖ (J v) = -i • dz̄ₖ v`. -/
theorem isOfType_conjCoordFormAt {x : M} (hx : x ∈ (chartAt E p).source) :
    (conjCoordFormAt b p k x).IsOfType
      ((SmoothAlmostComplexStructure.ofComplexManifold E M).toEndomorphism x) 0 1 := by
  rw [ContinuousAlternatingMap.isOfType_zero_one_iff]
  intro v
  have h := mfderiv_chart_toEndomorphism_ofComplexManifold
    (IsManifold.chart_mem_maximalAtlas (n := 1) p) hx v
  rw [conjCoordFormAt_apply, conjCoordFormAt_apply, extChartAt_coe, modelWithCornersSelf_coe,
    Function.id_comp, h]
  -- The tangent spaces are `E` only by definition, so the computation is done in `E`.
  have hI (w : E) : conj (b.coord k ((I • ContinuousLinearMap.id ℝ E) w)) =
      -I • conj (b.coord k w) := by
    simp
  exact hI _

/-- On the source of the chart at `p`, every complex `1`-form `α` at `x` of type `(0,1)` for the
complex structure of `M` is `∑ k, α ![wₖ] • dz̄ₖ x`, where `wₖ` is the preimage of the basis vector
`b k` under the differential of the chart. -/
theorem eq_sum_smul_conjCoordFormAt [Fintype ι] {x : M} (hx : x ∈ (chartAt E p).source)
    {α : TangentSpace 𝓘(ℝ, E) x [⋀^Fin 1]→L[ℝ] ℂ}
    (hα : α.IsOfType ((SmoothAlmostComplexStructure.ofComplexManifold E M).toEndomorphism x) 0 1) :
    α = ∑ k, α ![mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm (range 𝓘(ℝ, E))
      (extChartAt 𝓘(ℝ, E) p x) (b k)] • conjCoordFormAt b p k x := by
  rw [SmoothAlmostComplexStructure.toEndomorphism_ofComplexManifold] at hα
  obtain ⟨L, rfl⟩ := (ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace 𝓘(ℝ, E) x) ℂ
    (0 : Fin 1)).surjective α
  -- `L` on `E`, which is the tangent space at `x`, so that its linearity applies to sums in `E`.
  let L' : E →L[ℝ] ℂ := L
  -- Being of type `(0,1)` for multiplication by `i`, `L` is conjugate linear.
  have hL (c : ℂ) (w : E) : L' (c • w) = conj c • L' w :=
    ContinuousAlternatingMap.IsOfType.map_smul_conj (U := E)
      (α := ContinuousAlternatingMap.ofSubsingleton ℝ E ℂ 0 L') hα c w
  have hy : extChartAt 𝓘(ℝ, E) p x ∈ (extChartAt 𝓘(ℝ, E) p).target :=
    (extChartAt 𝓘(ℝ, E) p).map_source (by rwa [extChartAt_source])
  set d : E →L[ℝ] E := mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm
    (range 𝓘(ℝ, E)) (extChartAt 𝓘(ℝ, E) p x)
  -- The differential of the inverse chart is complex linear.
  have hd (c : ℂ) (w : E) : d (c • w) = c • d w :=
    mfderivWithin_extChartAt_symm_smul ℝ hy c w
  ext v
  obtain ⟨u, rfl⟩ : ∃ u, v = ![u] := ⟨v 0, by ext i; fin_cases i; rfl⟩
  have hu : u = d (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p) x u) :=
    (DFunLike.congr_fun (mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := 𝓘(ℝ, E))
      (x := p) (by rwa [extChartAt_source])) u).symm
  simp only [ContinuousAlternatingMap.ofSubsingleton_apply_apply,
    ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply, conjCoordFormAt_apply,
    Matrix.cons_val_fin_one]
  set z : E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p) x u
  -- Expand `z` in the basis `b` and use the linearity of `d` and the conjugate linearity of `L`.
  have hz : L' (d z) = ∑ k, L' (d (b k)) • conj (b.coord k z) := by
    conv_lhs => rw [← b.sum_repr z]
    simp only [map_sum, hd, hL, Module.Basis.coord_apply, smul_eq_mul, mul_comm]
  exact (congrArg L hu).trans hz

/-- The form `dz̄ₖ` is a smooth section of the bundle of complex `1`-forms over the source of the
chart at `p`: there it is the differential of the smooth function `z̄ₖ = conj ∘ b.coord k ∘ φ`,
`φ` being the extended chart at `p`. -/
theorem contMDiffOn_conjCoordFormAt :
    ContMDiffOn 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℂ)) ∞
      (fun x ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℂ)
        (E := fun x : M ↦ TangentSpace 𝓘(ℝ, E) x [⋀^Fin 1]→L[ℝ] ℂ) x (conjCoordFormAt b p k x))
      (chartAt E p).source := by
  intro x hx
  refine ContMDiffAt.contMDiffWithinAt ?_
  set Λ : E →L[ℝ] ℂ := conjCLE.toContinuousLinearMap ∘L
    (LinearMap.toContinuousLinearMap (b.coord k)).restrictScalars ℝ
  have hf : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) (∞ + 1) (Λ ∘ extChartAt 𝓘(ℝ, E) p) x :=
    Λ.contMDiff.contMDiffAt.comp x (contMDiffAt_extChartAt' hx)
  refine (contMDiffAt_ofSubsingleton_iff (V := Trivial M ℂ)).2
    (hf.contMDiffAt_totalSpaceMk_mvfderiv.congr_of_eventuallyEq ?_)
  filter_upwards [(chartAt E p).open_source.mem_nhds hx] with y hy
  -- On the source, the differential of `Λ ∘ φ` is `Λ ∘ dφ` by the chain rule.
  refine congrArg (TotalSpace.mk' (E →L[ℝ] ℂ) (E := fun x : M ↦ TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℂ) y)
    (ContinuousLinearMap.ext fun v ↦ ?_)
  have h := mfderiv_comp_apply y Λ.mdifferentiableAt (mdifferentiableAt_extChartAt hy) v
  rw [Λ.mfderiv_eq] at h
  rw [mvfderiv_apply_eq_mfderiv_apply]
  exact h.symm

/-- The form `dz̄ₖ` is a smooth section over the source of the chart at `p` of the copy
`WithHermitianGram` of the bundle of complex `1`-forms, which has the same bundle structure. -/
theorem contMDiffOn_toWithHermitianGram_conjCoordFormAt :
    ContMDiffOn 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℂ)) ∞
      (fun x ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℂ) (E := WithHermitianGram 𝓘(ℝ, E) M 1) x
        (WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M 1 x (conjCoordFormAt b p k x)))
      (chartAt E p).source :=
  -- The total spaces of the two bundles, and their manifold structures, are the same.
  (contMDiffOn_conjCoordFormAt b p k).congr fun x _ ↦ by
    rw [WithHermitianGram.toWithHermitianGram_apply]
    -- The two sides are the same point of the same total space, `WithHermitianGram` being the
    -- bundle of forms by definition.
    rfl

end Complex

end SymplecticGeometry
