/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Basic
public import TauCeti.Geometry.Manifold.VectorField.Chart.Derivative
import SymplecticGeometry.Analysis.ODE.ExpComparison
import SymplecticGeometry.Geometry.Manifold.Flow.Linearization
import SymplecticGeometry.Geometry.Manifold.Flow.VariationalEquation
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Chart
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Linearization
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.Field
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Velocity
import SymplecticGeometry.Dynamics.Flow.Chart
import SymplecticGeometry.Dynamics.Flow.Diffeomorph
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Geometry.Manifold.ContMDiff.Atlas

/-!
# The time maps of the negative gradient flow in a chart at a critical point

Let `M` be a compact boundaryless manifold modelled on a finite-dimensional real space `E`, `g` a
smooth Riemannian metric on `M`, `f` a `C²` function and `q` a partial homeomorphism from `M` to
`E`. For a real `t`, the time-`t` map of the negative gradient flow `φ` of `f`, read through `q`,
is the map `q ∘ φ t ∘ q.symm : E → E`. This file studies it near the image of a critical point
`c` of `f`, in view of the box chart `q` of
`SymplecticGeometry.exists_mem_maximalAtlas_negGradientFlow_mem_iff`
(`SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.Basic`), whose properties are taken as
hypotheses, so that any chart with them can be used.

* When `q` is a chart of the maximal `C^n` atlas and `f` is `C^(n+1)`, `1 ≤ n`, the map is `C^n`
  near the image of every point that `φ t` keeps in the source of `q`.
* More generally, for two charts `q` and `q'` of the maximal `C^n` atlas and `f` of class
  `C^(n+1)`, `1 ≤ n`, the map `q' ∘ φ t ∘ q.symm` is `C^n` near `q x` for every `x` in the source
  of `q` that `φ t` carries into the source of `q'`; this is Tau Ceti's
  `ContMDiffAt.contDiffAt_comp_symm_of_mem_maximalAtlas` applied to `q' ∘ φ t`. For charts of the
  maximal `C¹` atlas and `f` of class `C²`, its derivative there is the composite of the
  differentials of `q.symm`, `φ t` and `q'`
  (`MDifferentiableAt.hasFDerivAt_comp_comp_symm_of_mem_maximalAtlas`), each invertible: those of
  the charts by `TauCeti.isInvertible_mfderiv_chart` and
  `TauCeti.isInvertible_mfderiv_chart_symm`, that of `φ t` because it is a local
  diffeomorphism (`Flow.isLocalDiffeomorphAt`, `IsLocalDiffeomorphAt.isInvertible_mfderiv`). So
  the map is strictly
  differentiable at `q x`, with a linear equivalence as derivative.
* For charts `q`, `q'` of the maximal `C¹` atlas and `f` of class `C²`, the derivative at `y` of
  the time-`t` map read from `q` to `q'` is continuous in `(t, y)`, wherever `φ t` carries
  `q.symm y` into the source of `q'`. The flow is jointly `C¹`
  (`SymplecticGeometry.contMDiff_negGradientFlow_uncurry`), so read through the charts it is a
  `C¹` family of maps (Tau Ceti's `ContMDiffAt.contDiffAt_comp_prodMap_extend_symm`), whose
  derivative in the point is continuous in both variables (Tau Ceti's `ContDiffAt.fderiv_slice`).
* Through three charts `q₀`, `q₁`, `q₂` of the maximal `C¹` atlas, the derivative of the
  time-`(a + b)` map read from `q₀` to `q₂` is that of the time-`a` map read from `q₁` to `q₂`
  composed with that of the time-`b` map read from `q₀` to `q₁`. Since `φ (a + b) = φ a ∘ φ b`,
  this is `OpenPartialHomeomorph.hasFDerivAt_comp_comp_comp_symm`, the chain rule through three
  charts for any maps, applied to the two time maps.
* It fixes `q c`, and when the derivative of `q` at `c`, read in the extended chart at `c`, is the
  identity, its derivative at `q c` is `exp (t • A)`, where `A` is the chart derivative of `-∇f` at
  `c`. This follows from `SymplecticGeometry.hasFDerivAt_extChartAt_comp_negGradientFlow_comp_symm`
  by the change of chart `OpenPartialHomeomorph.hasFDerivAt_comp_comp_symm_of_extChartAt`.
* When `q` is a chart of the maximal `C²` atlas, the derivatives at a point `z` of the target of
  `q` of the time-`u` maps solve the variational equation at every time `s` at which `φ s` keeps
  `q.symm z` in the source of `q`: their derivative in `u` at `s` is the derivative of the
  coordinate field of `-∇f` in `q` at the image of `z` under the time-`s` map, composed with the
  derivative of that map at `z`. This is the case of the negative gradient flow of
  `Flow.hasDerivAt_fderiv_comp_comp_symm_of_mem_maximalAtlas`
  (`SymplecticGeometry.Geometry.Manifold.Flow.VariationalEquation`).
* Near `q c`, for such a chart `q` of the maximal `C²` atlas, the derivative of the time-`s` map
  stays within `η * |s|` of `exp (s • A)` for all `|s| ≤ 1` at once, for any `η > 0`. The
  coordinate field `W` of `-∇f` is `C¹` near `q c` with derivative `A` there
  (`SymplecticGeometry.contDiffAt_mpullback_symm_neg_mgradient`,
  `SymplecticGeometry.mpullback_symm_neg_mgradient_eq_zero_and_hasFDerivAt`), so `DW` is within
  any `δ > 0` of `A` near `q c`; by compactness of `[-1, 1]` the orbit segments of the points
  near `q c` stay there, and Grönwall's inequality in the form of
  `norm_sub_exp_smul_le_of_hasDerivWithinAt` (`SymplecticGeometry.Analysis.ODE.ExpComparison`)
  compares the solutions of the variational equation with `exp (u • A)`.

## Main results

* `SymplecticGeometry.contDiffAt_comp_negGradientFlow_comp_symm`: the time maps read from a chart
  of the maximal `C^n` atlas to another are `C^n`.
* `SymplecticGeometry.fderiv_comp_negGradientFlow_comp_symm`: their derivative is the composite of
  the differentials of the two charts and of the time map.
* `SymplecticGeometry.continuousAt_fderiv_comp_negGradientFlow_comp_symm`: this derivative is
  continuous in the time and the point together.
* `SymplecticGeometry.hasFDerivAt_comp_negGradientFlow_add_comp_symm`,
  `SymplecticGeometry.fderiv_comp_negGradientFlow_add_comp_symm`: the chain rule for these
  derivatives through three charts.
* `SymplecticGeometry.exists_hasStrictFDerivAt_comp_negGradientFlow_comp_symm`: they are strictly
  differentiable, with derivative a linear equivalence.
* `SymplecticGeometry.hasFDerivAt_comp_negGradientFlow_comp_symm`: in one chart, the derivative of
  the time maps at the image of a critical point is `exp (t • A)`.
* `SymplecticGeometry.hasDerivAt_fderiv_comp_negGradientFlow_comp_symm`: the variational equation
  of the time maps in a chart of the maximal `C²` atlas, at every time.
* `SymplecticGeometry.exists_norm_fderiv_comp_negGradientFlow_comp_symm_sub_exp_smul_le`: for
  every `η > 0` there is `r > 0` such that for `s ∈ [-1, 1]` and `z` within `r` of `q c`, the
  time-`s` map read through `q` is differentiable at `z`, with derivative within `η * |s|` of
  `exp (s • A)`.

## References

* [P. Hartman, *Ordinary Differential Equations*][Hartman2002], Chapter III, §1 (Grönwall's
  inequality) and Chapter V, Theorem 3.1 (the variational equation)
-/

public section

open Bundle Filter Function Metric NormedSpace Set Topology TauCeti TauCeti.Manifold
open scoped ContDiff Manifold

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x))
  {f : M → ℝ}

/-- **The time maps of the negative gradient flow are `C^n` between two charts.** Let `f` be
`C^(n+1)`, `1 ≤ n`, and `q`, `q'` charts of the maximal `C^n` atlas. If `x` lies in the source of
`q` and its image under the time-`t` map of the negative gradient flow lies in the source of `q'`,
then that time map, read from `q` to `q'`, is `C^n` at `q x`. -/
theorem contDiffAt_comp_negGradientFlow_comp_symm (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {n : ℕ}
    (hn : 1 ≤ n) (hfn : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) (n + 1) f) {q q' : OpenPartialHomeomorph M E}
    (hq : q ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) n M)
    (hq' : q' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) n M)
    (t : ℝ) {x : M} (hx : x ∈ q.source) (htx : negGradientFlow g hf t x ∈ q'.source) :
    ContDiffAt ℝ n (q' ∘ negGradientFlow g hf t ∘ q.symm) (q x) := by
  have hchart : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) n (q' ∘ negGradientFlow g hf t) x :=
    (contMDiffAt_of_mem_maximalAtlas hq' htx).comp x
      (contMDiff_negGradientFlow_apply g hf (by exact_mod_cast hn) (by exact_mod_cast hfn) t x)
  exact hchart.contDiffAt_comp_symm_of_mem_maximalAtlas hq hx

/-- **The derivative of the time maps of the negative gradient flow between two charts is
continuous in the time and the point.** Let `f` be `C²` and `q`, `q'` charts of the maximal `C¹`
atlas. If `y₀` lies in the target of `q` and the time-`t₀` map of the negative gradient flow
carries `q.symm y₀` into the source of `q'`, then the derivative at `y` of the time-`t` map read
from `q` to `q'` depends continuously on `(t, y)` at `(t₀, y₀)`. -/
theorem continuousAt_fderiv_comp_negGradientFlow_comp_symm (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f)
    {q q' : OpenPartialHomeomorph M E} (hq : q ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M)
    (hq' : q' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M) {t₀ : ℝ} {y₀ : E} (hy₀ : y₀ ∈ q.target)
    (ht₀ : negGradientFlow g hf t₀ (q.symm y₀) ∈ q'.source) :
    ContinuousAt (fun p : ℝ × E ↦ fderiv ℝ (q' ∘ negGradientFlow g hf p.1 ∘ q.symm) p.2)
      (t₀, y₀) := by
  have hF : ContMDiffAt (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) 1
      (fun p : ℝ × M ↦ q' (negGradientFlow g hf p.1 p.2)) (t₀, q.symm y₀) :=
    (contMDiffAt_of_mem_maximalAtlas hq' ht₀).comp (t₀, q.symm y₀)
      (contMDiff_negGradientFlow_uncurry g hf le_rfl hf _)
  have h := hF.contDiffAt_comp_prodMap_extend_symm hq (q.map_target hy₀)
  simp only [OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
    modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
    Function.comp_apply, q.right_inv hy₀] at h
  exact (h.fderiv_slice (m := 0) le_rfl).continuousAt

/-- **The derivative of a time map of the negative gradient flow between two charts.** Let `f` be
`C²` and `q`, `q'` charts of the maximal `C¹` atlas. If `x` lies in the source of `q` and its
image under the time-`t` map `φ t` of the negative gradient flow lies in the source of `q'`, then
the derivative at `q x` of `φ t` read from `q` to `q'` is the composite of the differentials of
`q.symm` at `q x`, of `φ t` at `x` and of `q'` at `φ t x`. -/
theorem fderiv_comp_negGradientFlow_comp_symm (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f)
    {q q' : OpenPartialHomeomorph M E} (hq : q ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M)
    (hq' : q' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M) (t : ℝ) {x : M} (hx : x ∈ q.source)
    (htx : negGradientFlow g hf t x ∈ q'.source) :
    fderiv ℝ (q' ∘ negGradientFlow g hf t ∘ q.symm) (q x) =
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) q' (negGradientFlow g hf t x)).comp
        ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (negGradientFlow g hf t) x).comp
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) q.symm (q x))) :=
  HasFDerivAt.fderiv <|
    ((contMDiff_negGradientFlow_apply g hf le_rfl hf t x).mdifferentiableAt
      one_ne_zero).hasFDerivAt_comp_comp_symm_of_mem_maximalAtlas hq hq' hx htx

/-- **The chain rule for the time maps of the negative gradient flow through three charts.** Let
`f` be `C²`, `φ` its negative gradient flow and `q₀`, `q₁`, `q₂` charts of the maximal `C¹` atlas.
If `x` lies in the source of `q₀`, `φ b x` in the source of `q₁` and `φ (a + b) x` in the source
of `q₂`, then at `q₀ x` the time-`(a + b)` map read from `q₀` to `q₂` has as derivative the
derivative at `q₁ (φ b x)` of the time-`a` map read from `q₁` to `q₂`, composed with the derivative
at `q₀ x` of the time-`b` map read from `q₀` to `q₁`. -/
theorem hasFDerivAt_comp_negGradientFlow_add_comp_symm (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f)
    {q₀ q₁ q₂ : OpenPartialHomeomorph M E} (hq₀ : q₀ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M)
    (hq₁ : q₁ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M)
    (hq₂ : q₂ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M) (a b : ℝ) {x : M} (hx : x ∈ q₀.source)
    (hbx : negGradientFlow g hf b x ∈ q₁.source)
    (habx : negGradientFlow g hf (a + b) x ∈ q₂.source) :
    HasFDerivAt (q₂ ∘ negGradientFlow g hf (a + b) ∘ q₀.symm)
      ((fderiv ℝ (q₂ ∘ negGradientFlow g hf a ∘ q₁.symm) (q₁ (negGradientFlow g hf b x))).comp
        (fderiv ℝ (q₁ ∘ negGradientFlow g hf b ∘ q₀.symm) (q₀ x))) (q₀ x) := by
  set φ := negGradientFlow g hf
  have hax : φ a (φ b x) ∈ q₂.source := by rwa [← Flow.map_add]
  rw [show φ (a + b) = φ a ∘ φ b from funext (Flow.map_add φ a b)]
  exact q₀.hasFDerivAt_comp_comp_comp_symm hx (φ.continuous_toFun b).continuousAt hbx
    ((contDiffAt_comp_negGradientFlow_comp_symm g hf le_rfl hf hq₁ hq₂ a hbx hax).differentiableAt
      one_ne_zero)
    ((contDiffAt_comp_negGradientFlow_comp_symm g hf le_rfl hf hq₀ hq₁ b hx hbx).differentiableAt
      one_ne_zero)

/-- **The chain rule for the time maps of the negative gradient flow through three charts**, as an
equality of derivatives: see `SymplecticGeometry.hasFDerivAt_comp_negGradientFlow_add_comp_symm`.
-/
theorem fderiv_comp_negGradientFlow_add_comp_symm (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f)
    {q₀ q₁ q₂ : OpenPartialHomeomorph M E} (hq₀ : q₀ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M)
    (hq₁ : q₁ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M)
    (hq₂ : q₂ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M) (a b : ℝ) {x : M} (hx : x ∈ q₀.source)
    (hbx : negGradientFlow g hf b x ∈ q₁.source)
    (habx : negGradientFlow g hf (a + b) x ∈ q₂.source) :
    fderiv ℝ (q₂ ∘ negGradientFlow g hf (a + b) ∘ q₀.symm) (q₀ x) =
      (fderiv ℝ (q₂ ∘ negGradientFlow g hf a ∘ q₁.symm) (q₁ (negGradientFlow g hf b x))).comp
        (fderiv ℝ (q₁ ∘ negGradientFlow g hf b ∘ q₀.symm) (q₀ x)) :=
  (hasFDerivAt_comp_negGradientFlow_add_comp_symm g hf hq₀ hq₁ hq₂ a b hx hbx habx).fderiv

/-- **The transition of the negative gradient flow between two charts.** Let `f` be `C²` and `q`,
`q'` charts of the maximal `C¹` atlas. If `x` lies in the source of `q` and its image under the
time-`t` map `φ t` of the negative gradient flow lies in the source of `q'`, then `φ t` read from
`q` to `q'` is strictly differentiable at `q x`, and its derivative there is a linear equivalence
`D`: the composite of the differentials of `q.symm` at `q x`, of `φ t` at `x` and of `q'` at
`φ t x`. -/
theorem exists_hasStrictFDerivAt_comp_negGradientFlow_comp_symm
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {q q' : OpenPartialHomeomorph M E}
    (hq : q ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M)
    (hq' : q' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M) (t : ℝ) {x : M} (hx : x ∈ q.source)
    (htx : negGradientFlow g hf t x ∈ q'.source) :
    ∃ D : E ≃L[ℝ] E,
      HasStrictFDerivAt (q' ∘ negGradientFlow g hf t ∘ q.symm) (D : E →L[ℝ] E) (q x) ∧
      (D : E →L[ℝ] E) = (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) q' (negGradientFlow g hf t x)).comp
        ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (negGradientFlow g hf t) x).comp
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) q.symm (q x))) := by
  have hΦ : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (negGradientFlow g hf t) x).IsInvertible :=
    ((negGradientFlow g hf).isLocalDiffeomorphAt (I := 𝓘(ℝ, E)) (n := 1)
      (contMDiff_negGradientFlow_apply g hf le_rfl hf) t x).isInvertible_mfderiv one_ne_zero
  obtain ⟨D, hD⟩ : ∃ D : E ≃L[ℝ] E, (D : E →L[ℝ] E) =
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) q' (negGradientFlow g hf t x)).comp
        ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (negGradientFlow g hf t) x).comp
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) q.symm (q x))) :=
    (isInvertible_mfderiv_chart hq' htx).comp
      (hΦ.comp (isInvertible_mfderiv_chart_symm hq (q.map_source hx)))
  refine ⟨D, ?_, hD⟩
  rw [hD, ← fderiv_comp_negGradientFlow_comp_symm g hf hq hq' t hx htx]
  have hΨ := contDiffAt_comp_negGradientFlow_comp_symm g hf le_rfl hf hq hq' t hx htx
  exact hΨ.hasStrictFDerivAt (hΨ.differentiableAt one_ne_zero).hasFDerivAt one_ne_zero

/-- The time maps of the negative gradient flow, read through a partial homeomorphism `q`, fix the
image under `q` of a critical point in the source of `q`. -/
theorem comp_negGradientFlow_comp_symm_apply_self (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {c : M}
    (hc : c ∈ criticalPoints 𝓘(ℝ, E) f) {q : OpenPartialHomeomorph M E} (hcq : c ∈ q.source)
    (t : ℝ) : (q ∘ negGradientFlow g hf t ∘ q.symm) (q c) = q c := by
  simp [q.left_inv hcq, negGradientFlow_eq_self g hf hc t]

/-- **The derivative of a time map of the negative gradient flow at a critical point, in a
chart.** Let `c` be a critical point of a `C²` function `f`, `A` the chart derivative of `-∇f` at
`c` for the metric `g`, and `q` a partial homeomorphism with `c` in its source whose derivative at
`c`, read in the extended chart at `c`, is the identity. Then for every `t`, the time-`t` map of
the negative gradient flow, read through `q`, has derivative `exp (t • A)` at `q c`. -/
theorem hasFDerivAt_comp_negGradientFlow_comp_symm (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {c : M}
    (hc : c ∈ criticalPoints 𝓘(ℝ, E) f) {A : E →L[ℝ] E}
    (hA : letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      (A : E →ₗ[ℝ] E) = vectorFieldChartDerivative 𝓘(ℝ, E) (-mgradient 𝓘(ℝ, E) f) c)
    {q : OpenPartialHomeomorph M E} (hcq : c ∈ q.source)
    (hqd : HasFDerivAt (q ∘ (extChartAt 𝓘(ℝ, E) c).symm) (ContinuousLinearMap.id ℝ E)
      (extChartAt 𝓘(ℝ, E) c c)) (t : ℝ) :
    HasFDerivAt (q ∘ negGradientFlow g hf t ∘ q.symm) (exp (t • A)) (q c) :=
  q.hasFDerivAt_comp_comp_symm_of_extChartAt (negGradientFlow_eq_self g hf hc t)
    ((negGradientFlow g hf).continuous_toFun _).continuousAt
    (hasFDerivAt_extChartAt_comp_negGradientFlow_comp_symm g hf hc hA t) hcq hqd

/-- **The variational equation of the time maps of the negative gradient flow in a chart.** Let
`f` be `C²`, `q` a chart of the maximal `C²` atlas and `z` a point of the target of `q` such that
the negative gradient flow carries `q.symm z` into the source of `q` at time `s`. Write `Ψ u` for
the time-`u` map read through `q` and `W` for the coordinate field of `-∇f` in `q`. Then the
derivative at `z` of `Ψ u`, as a function of `u`, has derivative `DW(Ψ s z) ∘ DΨ_s(z)` at `s`. The
field `W` is `C¹` near `Ψ s z` by `SymplecticGeometry.contDiffAt_mpullback_symm_neg_mgradient`. -/
theorem hasDerivAt_fderiv_comp_negGradientFlow_comp_symm (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f)
    {q : OpenPartialHomeomorph M E} (hq : q ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 2 M) {z : E}
    (hz : z ∈ q.target) {s : ℝ} (hs : negGradientFlow g hf s (q.symm z) ∈ q.source) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    HasDerivAt (fun u ↦ fderiv ℝ (q ∘ negGradientFlow g hf u ∘ q.symm) z)
      ((fderiv ℝ (VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) q.symm (-mgradient 𝓘(ℝ, E) f))
          ((q ∘ negGradientFlow g hf s ∘ q.symm) z)).comp
        (fderiv ℝ (q ∘ negGradientFlow g hf s ∘ q.symm) z)) s := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  have hq1 := IsManifold.maximalAtlas_subset_of_le (m := 1) (by norm_num) hq
  have hd := contDiffAt_comp_negGradientFlow_comp_symm g hf le_rfl hf hq1 hq1 s
    (q.map_target hz) hs
  rw [q.right_inv hz] at hd
  exact (negGradientFlow g hf).hasDerivAt_fderiv_comp_comp_symm_of_mem_maximalAtlas
    (isMIntegralCurve_negGradientFlow g hf) hq hz hs ((contMDiff_neg_mgradient_one hf) _)
    (hd.differentiableAt one_ne_zero)

/-- **The derivative of the time maps of the negative gradient flow near a critical point.** Let
`c` be a critical point of a `C²` function `f`, `A` the chart derivative of `-∇f` at `c` for the
metric `g`, and `q` a chart of the maximal `C²` atlas with `c` in its source whose derivative at
`c`, read in the extended chart at `c`, is the identity. Then for every `η > 0` there is `r > 0`
such that for every `s ∈ [-1, 1]` and every `z` with `‖z - q c‖ ≤ r`, the time-`s` map of the
negative gradient flow read through `q` is differentiable at `z`, and its derivative there is
within `η * |s|` of `exp (s • A)`. -/
theorem exists_norm_fderiv_comp_negGradientFlow_comp_symm_sub_exp_smul_le
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {c : M} (hc : c ∈ criticalPoints 𝓘(ℝ, E) f)
    {A : E →L[ℝ] E}
    (hA : letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      (A : E →ₗ[ℝ] E) = vectorFieldChartDerivative 𝓘(ℝ, E) (-mgradient 𝓘(ℝ, E) f) c)
    {q : OpenPartialHomeomorph M E} (hq : q ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 2 M)
    (hcq : c ∈ q.source)
    (hqd : HasFDerivAt (q ∘ (extChartAt 𝓘(ℝ, E) c).symm) (ContinuousLinearMap.id ℝ E)
      (extChartAt 𝓘(ℝ, E) c c))
    {η : ℝ} (hη : 0 < η) :
    ∃ r > 0, ∀ s ∈ Icc (-1 : ℝ) 1, ∀ z ∈ closedBall (q c) r,
      DifferentiableAt ℝ (q ∘ negGradientFlow g hf s ∘ q.symm) z ∧
      ‖fderiv ℝ (q ∘ negGradientFlow g hf s ∘ q.symm) z - exp (s • A)‖ ≤ η * |s| := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  set φ := negGradientFlow g hf
  set W := VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) q.symm (-mgradient 𝓘(ℝ, E) f)
  have hq1 : q ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M :=
    IsManifold.maximalAtlas_subset_of_le (by norm_num) hq
  have hcq' : q c ∈ q.target := q.map_source hcq
  -- The tolerance `δ` on `DW - A` that gives the error `η * |s|`.
  set K := Real.exp (2 * ‖A‖ + 1) with hKdef
  set δ := min 1 (η / K)
  have hK : 0 < K := Real.exp_pos _
  have hδ : 0 < δ := lt_min one_pos (div_pos hη hK)
  -- Near `q c`, `DW` is within `δ` of `A`.
  set U := {y : E | ‖fderiv ℝ W y - A‖ ≤ δ} ∩ q.target
  have hU : U ∈ 𝓝 (q c) := by
    refine inter_mem ?_ (q.open_target.mem_nhds hcq')
    have hWA : fderiv ℝ W (q c) = A :=
      (mpullback_symm_neg_mgradient_eq_zero_and_hasFDerivAt g hf hc hA hq1 hcq hqd).2.fderiv
    have hcont : ContinuousAt (fderiv ℝ W) (q c) :=
      (contDiffAt_mpullback_symm_neg_mgradient g hf hq hcq').continuousAt_fderiv one_ne_zero
    filter_upwards [hcont.eventually (closedBall_mem_nhds _ hδ)] with y hy
    rwa [hWA, dist_eq_norm] at hy
  -- Over the times `[-1, 1]`, the orbits of the points near `q c` stay in `q.source ∩ q ⁻¹' U`.
  have htube : ∀ᶠ z in 𝓝 (q c), ∀ u ∈ Icc (-1 : ℝ) 1, φ u (q.symm z) ∈ q.source ∩ q ⁻¹' U :=
    φ.eventually_forall_apply_symm_mem_of_isCompact (negGradientFlow_eq_self g hf hc) hcq
      isCompact_Icc (inter_mem (q.open_source.mem_nhds hcq)
        ((q.continuousAt hcq).preimage_mem_nhds hU))
  obtain ⟨r, hr, hrz⟩ :=
    nhds_basis_closedBall.eventually_iff.1 (htube.and (q.open_target.mem_nhds hcq'))
  refine ⟨r, hr, fun s hs z hz ↦ ?_⟩
  obtain ⟨hzt, hzq⟩ := hrz hz
  have hdiff : DifferentiableAt ℝ (q ∘ φ s ∘ q.symm) z := by
    have := contDiffAt_comp_negGradientFlow_comp_symm g hf le_rfl hf hq1 hq1 s
      (q.map_target hzq) (hzt s hs).1
    rw [q.right_inv hzq] at this
    exact this.differentiableAt one_ne_zero
  refine ⟨hdiff, ?_⟩
  -- The derivatives at `z` solve the variational equation, with coefficient within `δ` of `A`.
  set D : ℝ → E →L[ℝ] E := fun u ↦ fderiv ℝ (q ∘ φ u ∘ q.symm) z
  have hD : ∀ u ∈ Icc (-1 : ℝ) 1, HasDerivWithinAt D
      (fderiv ℝ W ((q ∘ φ u ∘ q.symm) z) * D u) (Icc (-1) 1) u := fun u hu ↦ by
    rw [ContinuousLinearMap.mul_def]
    exact (hasDerivAt_fderiv_comp_negGradientFlow_comp_symm g hf hq hzq
      (hzt u hu).1).hasDerivWithinAt
  have hD0 : D 0 = 1 :=
    (φ.fderiv_comp_zero_comp_symm hzq).trans ContinuousLinearMap.one_def.symm
  have hB : ∀ u ∈ Icc (-1 : ℝ) 1, ‖fderiv ℝ W ((q ∘ φ u ∘ q.symm) z) - A‖ ≤ δ :=
    fun u hu ↦ ((hzt u hu).2).1
  have hle := norm_sub_exp_smul_le_of_hasDerivWithinAt ⟨by norm_num, by norm_num⟩ hD hD0 hB hs
  -- It remains to bound the constant of Grönwall's inequality by `K`, using `|s| ≤ 1`.
  have hs1 : |s| ≤ 1 := abs_le.2 hs
  have hone : ‖(1 : E →L[ℝ] E)‖ ≤ 1 := by
    rw [ContinuousLinearMap.one_def]
    exact ContinuousLinearMap.norm_id_le
  have hA0 : 0 ≤ ‖A‖ := norm_nonneg A
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hC : (‖(1 : E →L[ℝ] E)‖ + Real.exp (‖A‖ * |s|) - 1) * Real.exp ((‖A‖ + δ) * |s|) ≤ K := by
    have h1 : Real.exp (‖A‖ * |s|) ≤ Real.exp ‖A‖ :=
      Real.exp_le_exp.2 (mul_le_of_le_one_right hA0 hs1)
    have h2 : Real.exp ((‖A‖ + δ) * |s|) ≤ Real.exp (‖A‖ + 1) :=
      Real.exp_le_exp.2 ((mul_le_of_le_one_right (by positivity) hs1).trans (by linarith))
    calc _ ≤ Real.exp ‖A‖ * Real.exp (‖A‖ + 1) := by
          gcongr
          linarith
      _ = K := by rw [← Real.exp_add, hKdef]; ring_nf
  have hδK : δ * K ≤ η := by
    have := min_le_right 1 (η / K)
    rwa [le_div_iff₀ hK] at this
  calc _ ≤ _ := hle
    _ ≤ δ * |s| * K := by gcongr
    _ = δ * K * |s| := by ring
    _ ≤ η * |s| := by gcongr

end SymplecticGeometry

end
