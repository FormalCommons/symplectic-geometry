/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import TauCeti.Geometry.Manifold.Instances.Projectivization
public import TauCeti.Geometry.Manifold.Projectivization.Map
public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
public import TauCeti.Geometry.Symplectic.Complex.Module.Basic
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Restriction
public import TauCeti.Geometry.Symplectic.Manifold.JHolomorphic
public import TauCeti.Geometry.Symplectic.Manifold.TwoForm
public import SymplecticGeometry.Topology.Sets.Opens.Basic
public import SymplecticGeometry.Geometry.Manifold.Complex.Integrable
public import SymplecticGeometry.Geometry.Manifold.RegularValue.CriticalSet
public import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Model
public import TauCeti.Geometry.Manifold.RegularValue.Open
public import TauCeti.Geometry.Manifold.Algebra.SMul
public import SymplecticGeometry.Geometry.Manifold.Projectivization.FubiniStudy.Basic
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Prod
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Tangent.Opens
import TauCeti.Geometry.Symplectic.Manifold.Opens
import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.Submanifold
import SymplecticGeometry.Geometry.Manifold.Projectivization.FubiniStudy.Kahler
import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.Prod
import SymplecticGeometry.Geometry.Manifold.Projectivization.ProjectiveLineBiholomorphism
import SymplecticGeometry.Geometry.Manifold.Diffeomorph.RestrictScalars
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Chart
import TauCeti.Geometry.Manifold.Connected
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Geometry.Manifold.Morse.LocalDiffeomorph
import TauCeti.Geometry.Manifold.Morse.Submersion
import SymplecticGeometry.LinearAlgebra.Projectivization.Basic

/-!
# Lefschetz fibrations and Lefschetz pencils

A Lefschetz fibration of a real manifold `X` over `ℂℙ¹ = ℙ ℂ (Fin 2 → ℂ)` is a smooth map
`π : X → ℂℙ¹` together with a two-form `ω` and an almost complex structure `J` such that `ω` tames
`J`, distinct critical points of `π` have distinct values, near each critical point `π` reads as
the quadric `z₁² + z₂²` in a `J`-holomorphic chart, and `ω` is nondegenerate on the kernel of the
derivative of `π` at each regular point. This follows McDuff–Salamon's Definition 7.4.10, with
the almost complex structure part of the data, but in more generality: nothing fixes the dimension
of `X` (a chart into `ℂ²` at a critical point forces real dimension four only near that point,
and a fibration without critical points may have any dimension), and `ω` is only a two-form that
tames `J`, not assumed closed.

`ℂℙ¹` is a real manifold modelled on `𝓘(ℝ, Fin 1 → ℂ)` through Tau Ceti's
`Projectivization.instIsManifoldReal`, and its complex coordinates are the affine charts
`Projectivization.affineChart i`, defined on `Projectivization.affineOpen i`.

The book asks moreover that `J` be integrable, and `π` holomorphic, near the critical points.
Here both follow from the holomorphic chart: on the source of a chart `φ` as in the definition,
the restriction of `J` is integrable (`IsLefschetzChart.isIntegrable_on`), and `π` read through
`φ⁻¹` is holomorphic (`IsLefschetzChart.contMDiffAt_comp_symm` and
`IsLefschetzChart.mdifferentiableAt_of_mem`).

A Lefschetz pencil with base locus a finite set `B ⊆ X` asks that `ω` tame `J` on all of `X`,
base points included, and is a map `π` from the open complement `B.complOpens` of `B` to `ℂℙ¹`
that is a Lefschetz fibration for the restrictions of `ω` and `J`
(the restriction of `ω` is its pullback `SmoothForm.mpullback` along the inclusion, that of `J` is
Tau Ceti's `SmoothAlmostComplexStructure.restrictOpen`), and that near each base point `b` reads
as `x ↦ [φ x]` for a `J`-holomorphic chart `φ` into `ℂ²` centred at `b`. Its fibre closures, the
fibres of `π` together with `B`, are closed when `π` is continuous.

The simplest example is the second projection `S × ℂℙ¹ → ℂℙ¹`, for a two-form on `S` taming an
almost complex structure, such as an area form on a closed surface: it has no critical points,
and it is a Lefschetz pencil with empty base locus. Fibrations without critical points are built
by `IsLefschetzFibration.of_isRegularPoint`: the kernel of the derivative of a pseudoholomorphic
map is invariant under the almost complex structure, so a taming two-form is nondegenerate on it
(`TauCeti.SmoothTwoForm.Tames.nondegenerate_restrict_ker_mfderiv`, in
`Geometry/Symplectic/Manifold/AlmostComplex/Submanifold.lean`, with
`TauCeti.SmoothTwoForm.Tames.restrictOpen` for the restriction to the complement of `B`).

## Main definitions

* `SymplecticGeometry.IsLefschetzChart J π p φ i`: `φ` is a `J`-holomorphic chart of `X`
  centred at `p` into `ℂ²` in which `π`, read in the affine chart `affineChart i`, is the quadric
  `z₁² + z₂²` up to the constant `affineChart i (π p)`.
* `SymplecticGeometry.IsLefschetzFibration ω J π`: `π` is a Lefschetz fibration for `ω` and `J`.
* `SymplecticGeometry.IsPencilChart J B π b φ`: `φ` is a `J`-holomorphic chart of `X` into `ℂ²`
  vanishing at `b` in which `π`, defined off the finite set `B`, is `x ↦ [φ x]`.
* `SymplecticGeometry.IsLefschetzPencil ω J B π`: `π`, defined off the finite set `B`, is a
  Lefschetz pencil with base locus `B` for `ω` and `J`.
* `SymplecticGeometry.fiberClosure B π t`: the fibre of `π` over `t`, together with `B`.

## Main results

* `SymplecticGeometry.IsLefschetzChart.isIntegrable_on`: `J` is integrable on the source of a
  Lefschetz chart.
* `SymplecticGeometry.IsLefschetzChart.contMDiffAt_comp_symm` and
  `SymplecticGeometry.IsLefschetzChart.mdifferentiableAt_of_mem`: `π ∘ φ⁻¹` is holomorphic on the
  target of a Lefschetz chart `φ`.
* `SymplecticGeometry.IsLefschetzFibration.isIntegrable_on`: every critical point of a Lefschetz
  fibration has an open neighbourhood on which `J` is integrable.
* `SymplecticGeometry.IsLefschetzChart.eqOn_source`: on the source of a Lefschetz chart `φ`,
  `π` is the inverse affine chart composed with the shifted quadric and with `φ`.
* `SymplecticGeometry.IsLefschetzChart.isRegularPoint_iff`: in the source of a Lefschetz chart
  `φ`, a point is a regular point of `π` exactly when `φ` does not vanish there.
* `SymplecticGeometry.IsLefschetzChart.mem_criticalSet_iff`: the only critical point of `π` in
  the source of a Lefschetz chart is its centre, which is one
  (`SymplecticGeometry.IsLefschetzChart.mem_criticalSet`).
* `SymplecticGeometry.IsLefschetzChart.subtypeRestr`: a Lefschetz chart at a point of an open
  subset `U` restricts to one of the restriction of `π` to `U`, for `J.restrictOpen U`.
* `SymplecticGeometry.IsLefschetzFibration.restrictOpen_of_isLefschetzChart` and
  `SymplecticGeometry.IsLefschetzPencil.of_isLefschetzChart`: criteria for the restriction of a
  map `π : X → ℂℙ¹` to an open subset, or to the complement of a finite set `B`, to be a
  Lefschetz fibration, or a Lefschetz pencil with base locus `B`, from conditions on `π` at the
  points of `X`. The critical set of the restriction is the trace of that of `π`
  (`SymplecticGeometry.criticalSet_comp_val`),
  the kernels of the derivatives agree
  (`TauCeti.Manifold.ker_mfderiv_comp_subtype_val`), and so do the bilinear forms of `ω` and of
  its pullback (Tau Ceti's `TauCeti.SmoothTwoForm.bilinFormAt_mpullback_subtype_val`).
* `SymplecticGeometry.IsLefschetzFibration.isDiscrete_criticalSet` and
  `SymplecticGeometry.IsLefschetzFibration.finite_criticalPoints`: the critical points of a
  Lefschetz fibration are isolated, hence finitely many when `X` is compact.
* `SymplecticGeometry.IsLefschetzFibration.isOpen_regularValue` and
  `SymplecticGeometry.IsLefschetzFibration.isConnected_regularValue`: for compact `X`, the regular
  values form an open connected subset of `ℂℙ¹`, the complement of finitely many critical values
  (Tau Ceti's `TauCeti.isConnected_compl_of_finite_of_one_lt_rank`).
* `SymplecticGeometry.IsLefschetzChart.exists_isLefschetzChart_comp`: composing `π` with a
  biholomorphism of `ℂℙ¹` keeps a Lefschetz chart at `p`.
* `SymplecticGeometry.IsLefschetzFibration.comp_diffeomorph` and
  `SymplecticGeometry.IsLefschetzFibration.comp_projectivizationMap`: the composite of a Lefschetz
  fibration with a biholomorphism of `ℂℙ¹`, in particular with the map `[v] ↦ [g v]` of
  `g : GL (Fin 2) ℂ`, is a Lefschetz fibration for the same `ω` and `J`.
* `SymplecticGeometry.IsLefschetzFibration.of_isRegularPoint`: a smooth pseudoholomorphic map
  without critical points is a Lefschetz fibration for every two-form taming the almost complex
  structure.
* `SymplecticGeometry.isClosed_fiberClosure`: fibre closures of a continuous map are closed.
* `SymplecticGeometry.fiberClosure_comp_eq_preimage`: composing with a map induced by `f`
  between complements of finite sets turns fibre closures into their preimages under `f`.
* `SymplecticGeometry.isLefschetzFibration_snd` and `SymplecticGeometry.isLefschetzPencil_empty`:
  the product example.
* `SymplecticGeometry.IsLefschetzFibration.manifoldMorseIndex_comp`: at a critical point `p` of a
  Lefschetz fibration `π`, and for `μ : ℂℙ¹ → ℝ` with nonzero derivative at `π p`, the point `p`
  is a nondegenerate critical point of `μ ∘ π` of Morse index `2`. It is read in a Lefschetz chart
  from `SymplecticGeometry.LefschetzModel.manifoldMorseIndex_comp_quadric`, and moved to `X` by
  Tau Ceti's `IsLocalDiffeomorphAt.isManifoldNondegenerateCriticalPoint_comp_iff` and
  `TauCeti.IsRegularPoint.manifoldMorseIndex_comp`.

In `exists_isLefschetzChart_comp`, the biholomorphism read between an affine coordinate and an
affine chart is a holomorphic function of one variable with nonzero derivative
(`Projectivization.deriv_affineChart_diffeomorph_affineParam_ne_zero`), so the new chart is the
old one followed by the reparametrisation of the quadric of `Model.lean`.

## References

* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017],
  Definition 7.4.10 and Section 7.4.
-/

public section

open Set Filter TopologicalSpace TauCeti Projectivization
open scoped Manifold Topology LinearAlgebra.Projectivization

namespace SymplecticGeometry

section Lefschetz

variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I (⊤ : ℕ∞) X]

/-- A *Lefschetz chart* of `π : X → ℂℙ¹` at `p`, for the almost complex structure `J`: a
partial diffeomorphism `φ` from an open neighbourhood of `p` onto an open subset of `ℂ²` with
`φ p = 0`, whose derivative carries `J` to multiplication by `i`, such that `π` maps the source
of `φ` into the affine open `affineOpen i` and, in the coordinate of the affine chart
`affineChart i`, `π x = π p + (φ x)₁² + (φ x)₂²` on the source of `φ`. -/
structure IsLefschetzChart (J : SmoothAlmostComplexStructure I X) (π : X → ℙ ℂ (Fin 2 → ℂ))
    (p : X) (φ : PartialDiffeomorph I 𝓘(ℝ, Fin 2 → ℂ) X (Fin 2 → ℂ) (⊤ : ℕ∞)) (i : Fin 2) :
    Prop where
  /-- The chart is defined at `p`. -/
  mem_source : p ∈ φ.source
  /-- The chart is centred at `p`. -/
  apply_eq_zero : φ p = 0
  /-- `π` maps the source of the chart into the affine open `affineOpen i`. -/
  source_subset : φ.source ⊆ π ⁻¹' affineOpen i
  /-- The chart is `J`-holomorphic, for the complex structure of `ℂ²`. -/
  isPseudoholomorphicAt : ∀ y ∈ φ.source, IsPseudoholomorphicAt J
    (SmoothAlmostComplexStructure.ofComplexManifold (Fin 2 → ℂ) (Fin 2 → ℂ)) φ y
  /-- In the chart, `π` is the quadric `z₁² + z₂²` up to the constant `π p`. -/
  affineChart_apply : ∀ x ∈ φ.source,
    affineChart i (π x) 0 = affineChart i (π p) 0 + LefschetzModel.quadric (φ x)

/-- A map `π : X → ℂℙ¹` is a *Lefschetz fibration* for the two-form `ω` and the almost
complex structure `J` when `π` is smooth, `ω` tames `J`, `π` is injective on its critical
points, `π` has a Lefschetz chart at every critical point, and at every regular point the
restriction of `ω` to the kernel of the derivative of `π` is nondegenerate. Neither the
dimension of `X` nor the closedness of `ω` is assumed. -/
structure IsLefschetzFibration (ω : SmoothTwoForm I X) (J : SmoothAlmostComplexStructure I X)
    (π : X → ℙ ℂ (Fin 2 → ℂ)) : Prop where
  /-- `π` is smooth. -/
  contMDiff : ContMDiff I 𝓘(ℝ, Fin 1 → ℂ) (⊤ : ℕ∞) π
  /-- `ω` tames `J`. -/
  tames : ω.Tames J
  /-- Each fibre of `π` contains at most one critical point. -/
  injOn_criticalPoints : InjOn π (criticalSet I 𝓘(ℝ, Fin 1 → ℂ) π)
  /-- At every critical point, `π` is the quadric `z₁² + z₂²` in a `J`-holomorphic chart. -/
  exists_model : ∀ p ∈ criticalSet I 𝓘(ℝ, Fin 1 → ℂ) π, ∃ φ i, IsLefschetzChart J π p φ i
  /-- At every regular point, `ω` is nondegenerate on the kernel of the derivative of `π`. -/
  isNondegenerate_ker : ∀ x, IsRegularPoint I 𝓘(ℝ, Fin 1 → ℂ) π x →
    ((ω.bilinFormAt x).restrict
      (mfderiv I 𝓘(ℝ, Fin 1 → ℂ) π x).ker).Nondegenerate

namespace IsLefschetzChart

open scoped ContDiff

variable {J : SmoothAlmostComplexStructure I X} {π : X → ℙ ℂ (Fin 2 → ℂ)} {p : X}
  {φ : PartialDiffeomorph I 𝓘(ℝ, Fin 2 → ℂ) X (Fin 2 → ℂ) ∞} {i : Fin 2}

/-- A Lefschetz chart of `π` is one of every map that agrees with `π` on the source of the
chart. -/
theorem congr (h : IsLefschetzChart J π p φ i) {π' : X → ℙ ℂ (Fin 2 → ℂ)}
    (hπ : EqOn π π' φ.source) : IsLefschetzChart J π' p φ i where
  mem_source := h.mem_source
  apply_eq_zero := h.apply_eq_zero
  source_subset y hy := by
    rw [Set.mem_preimage, ← hπ hy]
    exact h.source_subset hy
  isPseudoholomorphicAt := h.isPseudoholomorphicAt
  affineChart_apply y hy := by
    rw [← hπ hy, ← hπ h.mem_source]
    exact h.affineChart_apply y hy

/-- The derivative of a Lefschetz chart carries `J` to multiplication by `i` on `ℂ²`. -/
theorem mfderiv_apply (h : IsLefschetzChart J π p φ i) {y : X} (hy : y ∈ φ.source)
    (v : TangentSpace I y) :
    mfderiv I 𝓘(ℝ, Fin 2 → ℂ) φ y (J y v) =
      AlmostComplexStructure.ofComplexModule (Fin 2 → ℂ) (mfderiv I 𝓘(ℝ, Fin 2 → ℂ) φ y v) := by
  exact ((h.isPseudoholomorphicAt y hy).mfderiv_apply_commute v).trans
    (SmoothAlmostComplexStructure.ofComplexManifold_apply_eq_ofComplexModule _ _)

/-- **`J` is integrable on the source of a Lefschetz chart.** -/
theorem isIntegrable_on (h : IsLefschetzChart J π p φ i) :
    (J.restrictOpen ⟨φ.source, φ.open_source⟩).IsIntegrable :=
  J.isIntegrable_restrictOpen_source fun _ hy ↦ h.mfderiv_apply hy

/-- **The local form of `π` in a Lefschetz chart**: on the source of `φ`, `π` is the inverse of
the affine chart `affineChart i` composed with `w ↦ affineChart i (π p) 0 + quadric w` and
with `φ`. -/
theorem eqOn_source (h : IsLefschetzChart J π p φ i) :
    EqOn π ((affineChart i).symm ∘
      (fun w _ ↦ affineChart i (π p) 0 + LefschetzModel.quadric w) ∘ φ) φ.source := by
  intro x hx
  rw [Function.comp_apply, Function.comp_apply, ← affineChart_symm_affineChart (h.source_subset hx)]
  congr 1
  funext j
  rw [Subsingleton.elim j 0, h.affineChart_apply _ hx]

/-- **`π` is holomorphic in a Lefschetz chart**: on the target of `φ`, the map `π ∘ φ⁻¹` from
`ℂ²` to `ℂℙ¹` is a smooth map of complex manifolds. -/
theorem contMDiffAt_comp_symm (h : IsLefschetzChart J π p φ i) {z : Fin 2 → ℂ}
    (hz : z ∈ φ.target) :
    ContMDiffAt 𝓘(ℂ, Fin 2 → ℂ) 𝓘(ℂ, Fin 1 → ℂ) ∞ (π ∘ φ.symm) z := by
  let g : (Fin 2 → ℂ) → Fin 1 → ℂ := fun w _ ↦ affineChart i (π p) 0 + LefschetzModel.quadric w
  have hg : ContDiff ℂ ∞ g :=
    contDiff_pi.2 fun _ ↦ contDiff_const.add LefschetzModel.contDiff_quadric
  have heq : π ∘ φ.symm =ᶠ[𝓝 z] (affineChart i).symm ∘ g := by
    filter_upwards [φ.open_target.mem_nhds hz] with w hw
    have hx : φ.symm w ∈ φ.source := φ.map_target hw
    have hw' : φ (φ.symm w) = w := φ.right_inv hw
    simp only [Function.comp_apply]
    rw [h.eqOn_source hx, Function.comp_apply, Function.comp_apply, hw']
  exact ((contMDiff_affineChart_symm i ∞).contMDiffAt.comp z hg.contMDiff.contMDiffAt
    ).congr_of_eventuallyEq heq

/-- **`π` is holomorphic in a Lefschetz chart**: on the target of `φ`, the map `π ∘ φ⁻¹` from
`ℂ²` to `ℂℙ¹` is complex differentiable. -/
theorem mdifferentiableAt_of_mem (h : IsLefschetzChart J π p φ i) {z : Fin 2 → ℂ}
    (hz : z ∈ φ.target) :
    MDifferentiableAt 𝓘(ℂ, Fin 2 → ℂ) 𝓘(ℂ, Fin 1 → ℂ) (π ∘ φ.symm) z :=
  (h.contMDiffAt_comp_symm hz).mdifferentiableAt (by simp)

/-- **Regular points in a Lefschetz chart.** A point `x` of the source of a Lefschetz chart `φ`
is a regular point of `π` exactly when `φ x ≠ 0`: there `π` is the shifted quadric read through
`φ` and the affine chart `affineChart i`, and the derivative of the quadric vanishes only at
`0`. -/
theorem isRegularPoint_iff (h : IsLefschetzChart J π p φ i) {x : X} (hx : x ∈ φ.source) :
    IsRegularPoint I 𝓘(ℝ, Fin 1 → ℂ) π x ↔ φ x ≠ 0 := by
  let q : (Fin 2 → ℂ) → ℂ := fun w ↦ affineChart i (π p) 0 + LefschetzModel.quadric w
  let e := (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℂ).symm
  have hφ := (φ.isLocalDiffeomorphAt _ _ _ hx).isRegularPoint_comp_iff
    (J := 𝓘(ℝ, Fin 1 → ℂ)) (f := e ∘ q) (by simp)
  rw [e.comp_isRegularPoint_iff, isRegularPoint_iff_surjective_fderiv, fderiv_const_add] at hφ
  refine ⟨fun hreg h0 ↦ ?_, fun hx0 ↦ ?_⟩
  · -- The affine chart is a local diffeomorphism at `π x`, so `(e ∘ q) ∘ φ` is regular at `x`.
    have hπx : π x ∈ (affineOpenPartialHomeomorph (K := ℂ) (n := 1) i).source := by
      simpa using h.source_subset hx
    have hchart := (OpenPartialHomeomorph.isLocalDiffeomorphAt_of_mem_maximalAtlas (n := 1) _
      (affineOpenPartialHomeomorph_mem_maximalAtlas (I := 𝓘(ℝ, Fin 1 → ℂ)) i) hπx).isRegularPoint
      one_ne_zero
    rw [coe_affineOpenPartialHomeomorph] at hchart
    have heq : (e ∘ q) ∘ φ =ᶠ[𝓝 x] affineChart i ∘ π := by
      refine eventually_of_mem (φ.open_source.mem_nhds hx) fun y hy ↦ ?_
      funext j
      simp [e, q, Subsingleton.elim j 0, h.affineChart_apply y hy]
    have hsurj := hφ.1 ((hchart.comp hreg).congr_of_eventuallyEq heq)
    rw [LefschetzModel.fderiv_real_quadric_eq_zero_iff.2 h0] at hsurj
    obtain ⟨v, hv⟩ := hsurj 1
    exact one_ne_zero hv.symm
  · have heq : π =ᶠ[𝓝 x] (affineChart i).symm ∘ ((e ∘ q) ∘ φ) := by
      rw [ContinuousLinearEquiv.coe_funUnique_symm]
      exact eventually_of_mem (φ.open_source.mem_nhds hx) fun y hy ↦ h.eqOn_source hy
    refine IsRegularPoint.congr_of_eventuallyEq ?_ heq
    refine IsRegularPoint.comp ?_ (hφ.2 (LefschetzModel.surjective_fderiv_real_quadric hx0))
    -- The inverse of an affine chart is a local diffeomorphism.
    rw [← coe_affineOpenPartialHomeomorph_symm]
    exact ((affineOpenPartialHomeomorph i).isLocalDiffeomorphAt_symm_of_mem_maximalAtlas
      (n := 1) (affineOpenPartialHomeomorph_mem_maximalAtlas i) (by simp)).isRegularPoint
      one_ne_zero

/-- **Regular points in a Lefschetz chart.** A point `x` of the source of a Lefschetz
chart `φ` with `φ x ≠ 0` is a regular point of `π`. -/
theorem isRegularPoint (h : IsLefschetzChart J π p φ i) {x : X} (hx : x ∈ φ.source)
    (hx0 : φ x ≠ 0) : IsRegularPoint I 𝓘(ℝ, Fin 1 → ℂ) π x :=
  (h.isRegularPoint_iff hx).2 hx0

/-- **Critical points in a Lefschetz chart.** The only critical point of `π` in the source of a
Lefschetz chart at `p` is `p`. -/
theorem mem_criticalSet_iff (h : IsLefschetzChart J π p φ i) {x : X} (hx : x ∈ φ.source) :
    x ∈ criticalSet I 𝓘(ℝ, Fin 1 → ℂ) π ↔ x = p := by
  rw [SymplecticGeometry.mem_criticalSet_iff, h.isRegularPoint_iff hx, not_not,
    ← h.apply_eq_zero, φ.injOn.eq_iff hx h.mem_source]

/-- A critical point of `π` in the source of a Lefschetz chart at `p` is `p`. -/
theorem eq_of_mem_criticalSet (h : IsLefschetzChart J π p φ i) {x : X} (hx : x ∈ φ.source)
    (hxc : x ∈ criticalSet I 𝓘(ℝ, Fin 1 → ℂ) π) : x = p :=
  (h.mem_criticalSet_iff hx).1 hxc

/-- **The centre of a Lefschetz chart is a critical point.** -/
theorem mem_criticalSet (h : IsLefschetzChart J π p φ i) :
    p ∈ criticalSet I 𝓘(ℝ, Fin 1 → ℂ) π :=
  (h.mem_criticalSet_iff h.mem_source).2 rfl

/-- **Restricting a Lefschetz chart to an open subset.** A Lefschetz chart `φ` of `π` at a point
`p` of an open subset `U` restricts to a Lefschetz chart at `p` of the restriction of `π` to `U`,
for the restriction of `J`: the chart `φ.subtypeRestr`, with source the points of `U` in the
source of `φ`. -/
theorem subtypeRestr (h : IsLefschetzChart J π p φ i) (U : Opens X) (hp : p ∈ U) :
    IsLefschetzChart (J.restrictOpen U) (fun x : U ↦ π x) ⟨p, hp⟩
      (φ.subtypeRestr U ⟨⟨p, hp⟩⟩) i where
  mem_source := by simpa using h.mem_source
  apply_eq_zero := by rw [PartialDiffeomorph.subtypeRestr_apply]; exact h.apply_eq_zero
  source_subset y hy := h.source_subset (by simpa using hy)
  isPseudoholomorphicAt y hy := by
    rw [show ⇑(φ.subtypeRestr U ⟨⟨p, hp⟩⟩) = φ ∘ Subtype.val from
      funext (φ.subtypeRestr_apply U _)]
    exact (h.isPseudoholomorphicAt y (by simpa using hy)).comp
      (isPseudoholomorphic_iff.1 (J.isPseudoholomorphic_subtype_val U) y)
  affineChart_apply y hy := by
    rw [PartialDiffeomorph.subtypeRestr_apply]
    exact h.affineChart_apply y (by simpa using hy)

/-- **Changing the base coordinate of a Lefschetz chart.** If `φ` is a Lefschetz chart of `π` at
`p`, then for every biholomorphism `Ψ` of `ℂℙ¹` the composite `Ψ ∘ π` has a Lefschetz chart at
`p`, for the same `J`. Its affine chart is one at `Ψ (π p)`, and the new chart is `φ` followed by
the change of coordinates of `ℂ²` that turns the coordinate expression of `Ψ` into a translation
on the quadric (`LefschetzModel.exists_openPartialHomeomorph_apply_add_quadric`). -/
theorem exists_isLefschetzChart_comp (h : IsLefschetzChart J π p φ i)
    (Ψ : ℙ ℂ (Fin 2 → ℂ) ≃ₘ^ω⟮𝓘(ℂ, Fin 1 → ℂ), 𝓘(ℂ, Fin 1 → ℂ)⟯ ℙ ℂ (Fin 2 → ℂ)) :
    ∃ φ' j, IsLefschetzChart J (Ψ ∘ π) p φ' j := by
  obtain ⟨j, hj⟩ := exists_mem_affineOpen (Ψ (π p))
  have hpi : π p ∈ affineOpen i := h.source_subset h.mem_source
  -- On `affineOpen i`, the coordinate expression of `Ψ` in the charts `i` and `j` reads `Ψ`.
  have hchart {y : ℙ ℂ (Fin 2 → ℂ)} (hy : y ∈ affineOpen i) :
      affineChart j (Ψ (ProjectiveLine.affineParam i (affineChart i y 0))) 0 =
        affineChart j (Ψ y) 0 := by
    rw [ProjectiveLine.affineParam_affineChart hy]
  have h0t : (0 : Fin 2 → ℂ) ∈ φ.target :=
    h.apply_eq_zero ▸ φ.toPartialEquiv.map_source h.mem_source
  have hU : φ.target ∩ (fun w ↦ Ψ (π (φ.symm w))) ⁻¹' affineOpen j ∈ 𝓝 (0 : Fin 2 → ℂ) := by
    have hp0 : φ.symm 0 = p := h.apply_eq_zero ▸ φ.left_inv h.mem_source
    refine inter_mem (φ.open_target.mem_nhds h0t) (ContinuousAt.preimage_mem_nhds
      (Ψ.continuous.continuousAt.comp (h.contMDiffAt_comp_symm h0t).continuousAt) ?_)
    rw [hp0]
    exact (isOpen_affineOpen j).mem_nhds hj
  obtain ⟨e, h0e, he0, heU, hea, hesa, heq⟩ :=
    LefschetzModel.exists_openPartialHomeomorph_apply_add_quadric
      (contDiffAt_affineChart_comp_affineParam Ψ.contMDiff.contMDiffAt hpi hj).analyticAt
      (deriv_affineChart_diffeomorph_affineParam_ne_zero Ψ (by simp) hpi hj) hU
  -- The change of coordinates `e` of `ℂ²` is biholomorphic, hence a real partial diffeomorphism.
  let e' := PartialDiffeomorph.ofOpenPartialHomeomorph (n := ∞) e
    ((hea.contDiffOn e.open_source.uniqueDiffOn).restrict_scalars ℝ)
    ((hesa.contDiffOn e.open_target.uniqueDiffOn).restrict_scalars ℝ)
  have he' : ⇑e' = e := by simp [e']
  have he's : e'.source = e.source := by simp [e']
  refine ⟨φ.trans e', j, ⟨?_, ?_, fun x hx ↦ ?_, fun y hy ↦ ?_, fun x hx ↦ ?_⟩⟩
  · rw [PartialDiffeomorph.trans_source, he's]
    exact ⟨h.mem_source, by rw [mem_preimage, h.apply_eq_zero]; exact h0e⟩
  · rw [PartialDiffeomorph.coe_trans, he', Function.comp_apply, h.apply_eq_zero, he0]
  · rw [PartialDiffeomorph.trans_source, he's] at hx
    have hxx : φ.symm (φ x) = x := φ.left_inv hx.1
    have hx' : Ψ (π (φ.symm (φ x))) ∈ affineOpen j := (heU hx.2).2
    rwa [hxx] at hx'
  · rw [PartialDiffeomorph.trans_source, he's] at hy
    have he : IsPseudoholomorphicAt
        (SmoothAlmostComplexStructure.ofComplexManifold (Fin 2 → ℂ) (Fin 2 → ℂ))
        (SmoothAlmostComplexStructure.ofComplexManifold (Fin 2 → ℂ) (Fin 2 → ℂ)) e (φ y) :=
      isPseudoholomorphicAt_ofComplexManifold_iff.2
        (hea _ hy.2).differentiableAt.mdifferentiableAt
    rw [PartialDiffeomorph.coe_trans, he']
    exact he.comp (h.isPseudoholomorphicAt y hy.1)
  · rw [PartialDiffeomorph.trans_source, he's] at hx
    rw [PartialDiffeomorph.coe_trans, he', Function.comp_apply, Function.comp_apply,
      Function.comp_apply, ← hchart (h.source_subset hx.1), ← hchart hpi,
      h.affineChart_apply x hx.1, heq _ hx.2]

end IsLefschetzChart

namespace IsLefschetzFibration

variable {ω : SmoothTwoForm I X} {J : SmoothAlmostComplexStructure I X}
  {π : X → ℙ ℂ (Fin 2 → ℂ)}

/-- **`J` is integrable near the critical points of a Lefschetz fibration**: every critical point
has an open neighbourhood on which the restriction of `J` is integrable. -/
theorem isIntegrable_on (h : IsLefschetzFibration ω J π) {p : X}
    (hp : p ∈ criticalSet I 𝓘(ℝ, Fin 1 → ℂ) π) :
    ∃ U : Opens X, p ∈ U ∧ (J.restrictOpen U).IsIntegrable := by
  obtain ⟨φ, i, hφ⟩ := h.exists_model p hp
  exact ⟨⟨φ.source, φ.open_source⟩, hφ.mem_source, hφ.isIntegrable_on⟩

/-- **The critical points of a Lefschetz fibration are isolated**: each has a neighbourhood, the
source of a Lefschetz chart, that contains no other. -/
theorem isDiscrete_criticalSet (h : IsLefschetzFibration ω J π) :
    IsDiscrete (criticalSet I 𝓘(ℝ, Fin 1 → ℂ) π) := by
  refine isDiscrete_iff_forall_mem_exists_isOpen.2 fun p hp ↦ ?_
  obtain ⟨φ, i, hφ⟩ := h.exists_model p hp
  refine ⟨φ.source, φ.open_source,
    Subset.antisymm (fun x hx ↦ hφ.eq_of_mem_criticalSet hx.1 hx.2) ?_⟩
  rintro x rfl
  exact ⟨hφ.mem_source, hp⟩

/-- **A Lefschetz fibration on a compact manifold has finitely many critical points.** -/
theorem finite_criticalPoints [CompactSpace X] (h : IsLefschetzFibration ω J π) :
    (criticalSet I 𝓘(ℝ, Fin 1 → ℂ) π).Finite :=
  (isClosed_criticalSet h.contMDiff (by simp)).isCompact.finite h.isDiscrete_criticalSet

/-- **The regular values of a Lefschetz fibration on a compact manifold form an open set.** -/
theorem isOpen_regularValue [CompactSpace X] (h : IsLefschetzFibration ω J π) :
    IsOpen {y | IsRegularValue I 𝓘(ℝ, Fin 1 → ℂ) π y} :=
  isOpen_setOf_isRegularValue_of_isClosedMap h.contMDiff (by simp)
    h.contMDiff.continuous.isClosedMap

/-- **The regular values of a Lefschetz fibration on a compact manifold form a connected set**:
the complement in `ℂℙ¹` of the finitely many critical values. -/
theorem isConnected_regularValue [CompactSpace X] (h : IsLefschetzFibration ω J π) :
    IsConnected {y | IsRegularValue I 𝓘(ℝ, Fin 1 → ℂ) π y} := by
  rw [setOf_isRegularValue_eq_compl_image, ← criticalSet_def]
  exact isConnected_compl_of_finite_of_one_lt_rank (E := Fin 1 → ℂ) (by simp [rank_pi])
    (h.finite_criticalPoints.image π)

/-- **Composing with a biholomorphism of the base.** If `π` is a Lefschetz fibration for `ω` and
`J`, so is `Ψ ∘ π` for every biholomorphism `Ψ` of `ℂℙ¹` (here `⊤` is the analytic order `ω`). -/
theorem comp_diffeomorph (h : IsLefschetzFibration ω J π)
    (Ψ : ℙ ℂ (Fin 2 → ℂ) ≃ₘ^⊤⟮𝓘(ℂ, Fin 1 → ℂ), 𝓘(ℂ, Fin 1 → ℂ)⟯ ℙ ℂ (Fin 2 → ℂ)) :
    IsLefschetzFibration ω J (Ψ ∘ π) := by
  -- `Ψ` as a diffeomorphism of the underlying real manifold, with the same underlying map.
  have hΦ := Diffeomorph.coe_restrictScalars' ℝ Ψ
  have hcrit : criticalSet I 𝓘(ℝ, Fin 1 → ℂ) (Ψ ∘ π) = criticalSet I 𝓘(ℝ, Fin 1 → ℂ) π :=
    Ψ.criticalSet_comp_restrictScalars' (by simp) π
  refine ⟨hΦ ▸ ((Ψ.restrictScalars' ℝ).contMDiff.of_le le_top).comp h.contMDiff, h.tames,
    hcrit ▸ Ψ.injective.comp_injOn h.injOn_criticalPoints, hcrit ▸ fun p hp ↦ ?_,
    fun x hx ↦ ?_⟩
  · obtain ⟨φ, i, hφ⟩ := h.exists_model p hp
    exact hφ.exists_isLefschetzChart_comp Ψ
  · rw [← hΦ, ((Ψ.restrictScalars' ℝ).isLocalDiffeomorph _).ker_mfderiv_comp (by simp)
      ((h.contMDiff x).mdifferentiableAt (by simp))]
    exact h.isNondegenerate_ker x ((Ψ.comp_isRegularPoint_iff_restrictScalars' (by simp)).1 hx)

/-- **Composing with a projective transformation.** If `π` is a Lefschetz fibration for `ω` and
`J`, so is `x ↦ g • π x` for every `g : GL (Fin 2) ℂ`, acting on `ℂℙ¹` through its linear action
on `ℂ²`. -/
theorem comp_projectivizationMap (h : IsLefschetzFibration ω J π) (g : GL (Fin 2) ℂ) :
    IsLefschetzFibration ω J (fun x ↦ g • π x) := by
  simpa [Function.comp_def] using h.comp_diffeomorph (Diffeomorph.constSmul _ _ g)

/-- **The Morse index of `μ ∘ π` at a critical point of a Lefschetz fibration.** If `p` is a
critical point of a Lefschetz fibration `π` and `μ : ℂℙ¹ → ℝ` is `C²` at `π p` with nonzero
derivative there, then `p` is a nondegenerate critical point of `μ ∘ π`, of Morse index `2`. -/
theorem manifoldMorseIndex_comp [I.Boundaryless]
    (h : IsLefschetzFibration ω J π) {p : X} (hp : p ∈ criticalSet I 𝓘(ℝ, Fin 1 → ℂ) π)
    {μ : ℙ ℂ (Fin 2 → ℂ) → ℝ} (hμ : ContMDiffAt 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ) 2 μ (π p))
    (hdμ : mfderiv 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ) μ (π p) ≠ 0) :
    IsManifoldNondegenerateCriticalPoint I (μ ∘ π) p ∧ manifoldMorseIndex I (μ ∘ π) p = 2 := by
  obtain ⟨φ, i, hφ⟩ := h.exists_model p hp
  -- `μ` read in the affine chart `i`, centred at `π p`, as a function on `ℂ`.
  set a := affineChart i (π p)
  set L := (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℂ).symm
  set ν : ℂ → ℝ := fun t ↦ μ ((affineChart i).symm (a + L t))
  have hpe : π p ∈ (affineOpenPartialHomeomorph (K := ℂ) (n := 1) i).source := by
    simpa using hφ.source_subset hφ.mem_source
  have hμe : ContDiffAt ℝ 2 (μ ∘ (affineChart i).symm) a := by
    simpa only [coe_affineOpenPartialHomeomorph, coe_affineOpenPartialHomeomorph_symm] using
      hμ.contDiffAt_comp_symm_of_mem_maximalAtlas
        (affineOpenPartialHomeomorph_mem_maximalAtlas i) hpe
  have hdμe : fderiv ℝ (μ ∘ (affineChart i).symm) a ≠ 0 := by
    have := mvfderiv_modelWithCornersSelf_eq_zero_iff_fderiv_comp_symm_eq_zero (𝕜 := ℝ) (g := μ)
      (affineOpenPartialHomeomorph_mem_maximalAtlas i) hpe
    rw [coe_affineOpenPartialHomeomorph_symm, coe_affineOpenPartialHomeomorph] at this
    exact fun h0 ↦ hdμ (mvfderiv_eq_zero_iff.1 (this.2 h0))
  have hκ : HasFDerivAt (fun t ↦ a + L t) (L : ℂ →L[ℝ] Fin 1 → ℂ) 0 :=
    L.hasFDerivAt.const_add a
  have hμe' : ContDiffAt ℝ 2 (μ ∘ (affineChart i).symm) (a + L 0) := by simpa using hμe
  have hν : ContDiffAt ℝ 2 ν 0 :=
    hμe'.comp (g := μ ∘ (affineChart i).symm) 0 (contDiffAt_const.add L.contDiff.contDiffAt)
  have hdν : fderiv ℝ ν 0 ≠ 0 := by
    have hd : fderiv ℝ ν 0 =
        (fderiv ℝ (μ ∘ (affineChart i).symm) (a + L 0)).comp (L : ℂ →L[ℝ] Fin 1 → ℂ) :=
      ((hμe'.differentiableAt (by norm_num)).hasFDerivAt.comp
        (g := μ ∘ (affineChart i).symm) 0 hκ).fderiv
    rw [hd]
    intro h0
    refine hdμe (ContinuousLinearMap.ext fun v ↦ ?_)
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply, map_zero, add_zero, zero_apply]
      using congr($h0 (L.symm v))
  obtain ⟨hnd, hidx⟩ := LefschetzModel.manifoldMorseIndex_comp_quadric hν hdν
  -- Near `p`, `μ ∘ π` is `ν ∘ quadric` read through `φ`.
  have heq : μ ∘ π =ᶠ[𝓝 p] (ν ∘ LefschetzModel.quadric) ∘ φ := by
    filter_upwards [φ.open_source.mem_nhds hφ.mem_source] with x hx
    simp only [Function.comp_apply, ν, hφ.eqOn_source hx]
    congr 2
    funext j
    simp [a, L, Subsingleton.elim j 0]
  have hloc : IsLocalDiffeomorphAt I 𝓘(ℝ, Fin 2 → ℂ) (⊤ : ℕ∞) φ p :=
    φ.isLocalDiffeomorphAt _ _ _ hφ.mem_source
  -- `X` is finite-dimensional near `p`, since `dφ` identifies its model with `ℂ²`.
  have : FiniteDimensional ℝ E :=
    (hloc.mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv.symm.finiteDimensional
  have hnd₀ : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, Fin 2 → ℂ) (ν ∘ LefschetzModel.quadric)
      (φ p) := hφ.apply_eq_zero ▸ hnd
  refine ⟨((hloc.isManifoldNondegenerateCriticalPoint_comp_iff (by simp)).2
    hnd₀).congr_of_eventuallyEq heq.symm, ?_⟩
  rw [manifoldMorseIndex_congr_of_eventuallyEq heq,
    (hloc.isRegularPoint (by simp)).manifoldMorseIndex_comp hnd₀.contMDiffAt
      (hloc.contMDiffAt.of_le (by simp)) hnd₀.mem_criticalPoints, hφ.apply_eq_zero, hidx]

end IsLefschetzFibration

end Lefschetz

namespace IsLefschetzFibration

variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I (⊤ : ℕ∞) X] {ω : SmoothTwoForm I X} {J : SmoothAlmostComplexStructure I X}
  {π : X → ℙ ℂ (Fin 2 → ℂ)}

/-- A smooth map `π : X → ℂℙ¹` without critical points, pseudoholomorphic for `J` and some almost
complex structure `L` of `ℂℙ¹`, is a Lefschetz fibration for every two-form `ω` taming `J`. -/
theorem of_isRegularPoint {L : SmoothAlmostComplexStructure 𝓘(ℝ, Fin 1 → ℂ) (ℙ ℂ (Fin 2 → ℂ))}
    (hπ : ContMDiff I 𝓘(ℝ, Fin 1 → ℂ) (⊤ : ℕ∞) π) (hω : ω.Tames J)
    (hJ : IsPseudoholomorphic J L π) (hreg : ∀ x, IsRegularPoint I 𝓘(ℝ, Fin 1 → ℂ) π x) :
    IsLefschetzFibration ω J π where
  contMDiff := hπ
  tames := hω
  injOn_criticalPoints := fun x hx ↦ absurd (hreg x) (mem_criticalSet_iff.1 hx)
  exists_model := fun x hx ↦ absurd (hreg x) (mem_criticalSet_iff.1 hx)
  isNondegenerate_ker := fun x _ ↦
    hω.nondegenerate_restrict_ker_mfderiv (isPseudoholomorphic_iff.1 hJ x)

/-- **A Lefschetz fibration on an open subset, from data on `X`.** Let `U` be an open subset of
`X` and `A` a set of points of `X`. Suppose that `ω` tames `J`, that `π` is smooth at the points
of `U`, that `π` has a Lefschetz chart at each point of `A ∩ U` and is injective there, and that
at each point of `U` outside `A` it is regular with `ω` nondegenerate on the kernel of its
derivative. Then the restriction of `π` to `U` is a Lefschetz fibration for the restrictions of
`ω` and `J`. -/
theorem restrictOpen_of_isLefschetzChart (U : Opens X) {A : Set X} (hω : ω.Tames J)
    (hπ : ∀ x ∈ U, ContMDiffAt I 𝓘(ℝ, Fin 1 → ℂ) (⊤ : ℕ∞) π x)
    (hchart : ∀ a ∈ A, a ∈ U → ∃ φ i, IsLefschetzChart J π a φ i) (hinj : InjOn π (A ∩ U))
    (hreg : ∀ x ∈ U, x ∉ A → IsRegularPoint I 𝓘(ℝ, Fin 1 → ℂ) π x)
    (hker : ∀ x ∈ U, x ∉ A →
      ((ω.bilinFormAt x).restrict (mfderiv I 𝓘(ℝ, Fin 1 → ℂ) π x).ker).Nondegenerate) :
    IsLefschetzFibration (SmoothForm.mpullback Subtype.val contMDiff_subtypeVal ω)
      (J.restrictOpen U) (fun x : U ↦ π x) := by
  have hcrit := criticalSet_comp_val (I := I) (I' := 𝓘(ℝ, Fin 1 → ℂ)) U π
  -- The critical points of the restriction lie in `A`, and the points of `A ∩ U` are critical.
  have hA (x : U) (hx : x ∈ criticalSet I 𝓘(ℝ, Fin 1 → ℂ) (fun x : U ↦ π x)) : (x : X) ∈ A := by
    rw [hcrit] at hx
    by_contra hxA
    exact mem_criticalSet_iff.1 hx (hreg x x.property hxA)
  refine ⟨fun x ↦ (hπ x x.property).comp x contMDiff_subtypeVal.contMDiffAt, hω.restrictOpen U,
    fun x hx y hy hxy ↦ Subtype.ext (hinj ⟨hA x hx, x.property⟩ ⟨hA y hy, y.property⟩ hxy),
    fun p hp ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨φ, i, h⟩ := hchart p (hA p hp) p.property
    exact ⟨_, i, h.subtypeRestr U p.property⟩
  · have hxA : (x : X) ∉ A := fun hxA ↦ by
      obtain ⟨φ, i, h⟩ := hchart x hxA x.property
      have hx' : x ∈ criticalSet I 𝓘(ℝ, Fin 1 → ℂ) (fun x : U ↦ π x) := by
        rw [hcrit]
        exact h.mem_criticalSet
      exact mem_criticalSet_iff.1 hx' hx
    have hkerU := Manifold.ker_mfderiv_comp_subtype_val (I := I) (I' := 𝓘(ℝ, Fin 1 → ℂ)) (f := π) x
    rw [Function.comp_def] at hkerU
    rw [SmoothTwoForm.bilinFormAt_mpullback_subtype_val, hkerU]
    exact hker x x.property hxA

end IsLefschetzFibration

/-! ### Lefschetz pencils -/

section Pencil

variable {X : Type*} [TopologicalSpace X] [T1Space X]

/-- The *closure of a fibre* of a map `π` defined on the complement of a finite set `B`: the
fibre of `π` over `t`, seen in `X`, together with `B`. -/
def fiberClosure {Y : Type*} (B : Finset X) (π : B.complOpens → Y) (t : Y) : Set X :=
  Subtype.val '' (π ⁻¹' {t}) ∪ B

variable {Y : Type*} {B : Finset X} {π : B.complOpens → Y} {t : Y}

theorem fiberClosure_def (B : Finset X) (π : B.complOpens → Y) (t : Y) :
    fiberClosure B π t = Subtype.val '' (π ⁻¹' {t}) ∪ B :=
  (rfl)

/-- A point lies in a fibre closure when it lies in `B` or is a point of the fibre. -/
theorem mem_fiberClosure_iff {x : X} :
    x ∈ fiberClosure B π t ↔ x ∈ B ∨ ∃ hx : x ∈ B.complOpens, π ⟨x, hx⟩ = t := by
  rw [fiberClosure_def, mem_union, mem_image, Finset.mem_coe, or_comm]
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.property, hy⟩
  · rintro ⟨hx, h⟩
    exact ⟨⟨x, hx⟩, h, rfl⟩

/-- For the restriction of a map `f : X → Y` to the complement of `B`, a point lies in the fibre
closure over `t` when it lies in `B`, or it does not and `f` sends it to `t`. -/
theorem mem_fiberClosure_comp_val_iff {f : X → Y} {x : X} :
    x ∈ fiberClosure B (fun y : B.complOpens ↦ f y) t ↔ x ∈ B ∨ x ∉ B ∧ f x = t := by
  rw [mem_fiberClosure_iff]
  simp only [Finset.mem_complOpens, exists_prop]

/-- With an empty base locus, the fibre closure of `π` over `t` is the fibre of `π` over `t`,
read in `X`. -/
theorem fiberClosure_empty (π : (∅ : Finset X).complOpens → Y) (t : Y) :
    fiberClosure ∅ π t =
      (fun x ↦ π ⟨x, Finset.mem_complOpens.2 (Finset.notMem_empty x)⟩) ⁻¹' {t} := by
  ext x
  simp [mem_fiberClosure_iff]

/-- The closure of a fibre of a continuous map on the complement of a finite set is closed. -/
theorem isClosed_fiberClosure [TopologicalSpace Y] [T1Space Y] (hπ : Continuous π) (t : Y) :
    IsClosed (fiberClosure B π t) := by
  have h : (fiberClosure B π t)ᶜ = Subtype.val '' (π ⁻¹' {t}ᶜ) := by
    ext x
    simp only [mem_compl_iff, mem_fiberClosure_iff, not_or, not_exists, mem_image,
      mem_preimage, mem_singleton_iff]
    constructor
    · rintro ⟨hxB, h⟩
      exact ⟨⟨x, Finset.mem_complOpens.2 hxB⟩, h (Finset.mem_complOpens.2 hxB), rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨Finset.mem_complOpens.1 y.property, fun _ ↦ hy⟩
  rw [← isOpen_compl_iff, h]
  exact B.complOpens.isOpen.isOpenMap_subtypeVal _ (isOpen_compl_singleton.preimage hπ)

/-- Let `f : X' → X` carry the complement of the finite set `B'` exactly into that of `B`, and let
`g` be the map it induces between these complements. Then the fibre closures of `π ∘ g` are the
preimages under `f` of those of `π`. -/
theorem fiberClosure_comp_eq_preimage {X' : Type*} [TopologicalSpace X'] [T1Space X']
    {B' : Finset X'} {f : X' → X} (hB : ∀ x, x ∈ B'.complOpens ↔ f x ∈ B.complOpens)
    {g : B'.complOpens → B.complOpens} (hg : ∀ x, (g x : X) = f x) (π : B.complOpens → Y)
    (t : Y) : fiberClosure B' (π ∘ g) t = f ⁻¹' fiberClosure B π t := by
  ext x
  have hB' : x ∈ B' ↔ f x ∈ B := by simpa using (hB x).not
  rw [mem_preimage, mem_fiberClosure_iff, mem_fiberClosure_iff]
  refine or_congr hB' ⟨fun ⟨hx, h⟩ ↦ ⟨(hB x).1 hx, ?_⟩, fun ⟨hx, h⟩ ↦ ⟨(hB x).2 hx, ?_⟩⟩
  · rw [← h, Function.comp_apply]
    exact congrArg π (Subtype.ext (hg ⟨x, hx⟩).symm)
  · rw [← h, Function.comp_apply]
    exact congrArg π (Subtype.ext (hg _))

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H X] [IsManifold I (⊤ : ℕ∞) X]

/-- A *pencil chart* at `b` of a map `π` defined off the finite set `B`, for the almost complex
structure `J`: a partial diffeomorphism `φ` of `X` into `ℂ²`, defined at `b` with `φ b = 0` and
`J`-holomorphic at each point of its source, such that `π x = [φ x]` at each point `x` of its
source off `B` with `φ x ≠ 0`. -/
structure IsPencilChart (J : SmoothAlmostComplexStructure I X) (B : Finset X)
    (π : B.complOpens → ℙ ℂ (Fin 2 → ℂ)) (b : X)
    (φ : PartialDiffeomorph I 𝓘(ℝ, Fin 2 → ℂ) X (Fin 2 → ℂ) (⊤ : ℕ∞)) : Prop where
  /-- The chart is defined at `b`. -/
  mem_source : b ∈ φ.source
  /-- The chart vanishes at `b`. -/
  apply_eq_zero : φ b = 0
  /-- The chart is `J`-holomorphic, for the complex structure of `ℂ²`. -/
  isPseudoholomorphicAt : ∀ y ∈ φ.source, IsPseudoholomorphicAt J
    (SmoothAlmostComplexStructure.ofComplexManifold (Fin 2 → ℂ) (Fin 2 → ℂ)) φ y
  /-- Off `B`, `π` is `x ↦ [φ x]` where `φ` does not vanish. -/
  apply_eq_mk : ∀ x : B.complOpens, (x : X) ∈ φ.source → ∀ hx : φ x ≠ 0, π x = mk ℂ (φ x) hx

namespace IsPencilChart

variable {J : SmoothAlmostComplexStructure I X} {b : X}
  {φ : PartialDiffeomorph I 𝓘(ℝ, Fin 2 → ℂ) X (Fin 2 → ℂ) (⊤ : ℕ∞)} {π : X → ℙ ℂ (Fin 2 → ℂ)}

/-- A pencil chart at `b` of the restriction of `π : X → ℂℙ¹` to the complement of `B`, from the
condition `π x = [φ x]` stated at the points of the source of `φ` that are not in `B`. -/
theorem of_notMem (h0 : b ∈ φ.source) (h1 : φ b = 0)
    (h2 : ∀ y ∈ φ.source, IsPseudoholomorphicAt J
      (SmoothAlmostComplexStructure.ofComplexManifold (Fin 2 → ℂ) (Fin 2 → ℂ)) φ y)
    (h3 : ∀ x ∈ φ.source, x ∉ B → ∀ hx : φ x ≠ 0, π x = Projectivization.mk ℂ (φ x) hx) :
    IsPencilChart J B (fun x : B.complOpens ↦ π x) b φ :=
  ⟨h0, h1, h2, fun x hx hx0 ↦ h3 x hx (Finset.mem_complOpens.1 x.property) hx0⟩

/-- A pencil chart at `b` of the restriction of `π : X → ℂℙ¹` to the complement of any finite set
`B`, from the condition `π x = [φ x]` stated at every point of the source of `φ` where `φ` does
not vanish. -/
theorem of_apply_eq_mk (h0 : b ∈ φ.source) (h1 : φ b = 0)
    (h2 : ∀ y ∈ φ.source, IsPseudoholomorphicAt J
      (SmoothAlmostComplexStructure.ofComplexManifold (Fin 2 → ℂ) (Fin 2 → ℂ)) φ y)
    (h3 : ∀ x ∈ φ.source, ∀ hx : φ x ≠ 0, π x = Projectivization.mk ℂ (φ x) hx) :
    IsPencilChart J B (fun x : B.complOpens ↦ π x) b φ :=
  of_notMem h0 h1 h2 fun x hx _ hx0 ↦ h3 x hx hx0

/-- In a pencil chart `φ` of the restriction of `π : X → ℂℙ¹` to the complement of `B`,
`π x = [φ x]` at each point `x` of the source of `φ` that is not in `B` and where `φ` does not
vanish. -/
theorem apply_eq_mk_of_notMem (h : IsPencilChart J B (fun x : B.complOpens ↦ π x) b φ)
    {x : X} (hx : x ∈ φ.source) (hxB : x ∉ B) (hx0 : φ x ≠ 0) :
    π x = Projectivization.mk ℂ (φ x) hx0 :=
  h.apply_eq_mk ⟨x, Finset.mem_complOpens.2 hxB⟩ hx hx0

end IsPencilChart

/-- A *Lefschetz pencil* on `X`, with base locus the finite set `B`, for the two-form `ω` and the
almost complex structure `J`: `ω` tames `J` on all of `X`, and `π` is a map from the complement of
`B` to `ℂℙ¹` which, for the restrictions of `ω` and `J`, is a Lefschetz fibration, and which near
each point `b` of `B` is the map `x ↦ [φ x]` for a `J`-holomorphic chart `φ` of `X` into `ℂ²`
centred at `b`. -/
structure IsLefschetzPencil (ω : SmoothTwoForm I X) (J : SmoothAlmostComplexStructure I X)
    (B : Finset X) (π : B.complOpens → ℙ ℂ (Fin 2 → ℂ)) : Prop where
  /-- `ω` tames `J` on all of `X`, the base points included. -/
  tames : ω.Tames J
  /-- Away from `B`, `π` is a Lefschetz fibration for the restrictions of `ω` and `J`. -/
  isLefschetzFibration : IsLefschetzFibration
    (SmoothForm.mpullback Subtype.val contMDiff_subtypeVal ω) (J.restrictOpen B.complOpens) π
  /-- Near each base point `b`, `π` is `x ↦ [φ x]` for a `J`-holomorphic chart `φ` into `ℂ²`
  with `φ b = 0`. -/
  exists_chart : ∀ b ∈ B, ∃ φ, IsPencilChart J B π b φ

/-- **A Lefschetz pencil from data on `X`.** Let `π : X → ℂℙ¹`, `B` a finite set and `A` a set of
points of `X`. Suppose that `ω` tames `J`; that off `B`, `π` is smooth, has a Lefschetz chart at
each point of `A` and is injective on `A`, and at the other points is regular with `ω`
nondegenerate on the kernel of its derivative; and that near each `b ∈ B`, `π` is `x ↦ [φ x]` off
`B`, for a `J`-holomorphic chart `φ` into `ℂ²` with `φ b = 0`. Then the restriction of `π` to
the complement of `B` is a Lefschetz pencil with base locus `B`. -/
theorem IsLefschetzPencil.of_isLefschetzChart {ω : SmoothTwoForm I X}
    {J : SmoothAlmostComplexStructure I X} {π : X → ℙ ℂ (Fin 2 → ℂ)} {A : Set X}
    (hω : ω.Tames J) (hπ : ∀ x ∉ B, ContMDiffAt I 𝓘(ℝ, Fin 1 → ℂ) (⊤ : ℕ∞) π x)
    (hchart : ∀ a ∈ A, a ∉ B → ∃ φ i, IsLefschetzChart J π a φ i) (hinj : InjOn π (A \ B))
    (hreg : ∀ x ∉ B, x ∉ A → IsRegularPoint I 𝓘(ℝ, Fin 1 → ℂ) π x)
    (hker : ∀ x ∉ B, x ∉ A →
      ((ω.bilinFormAt x).restrict (mfderiv I 𝓘(ℝ, Fin 1 → ℂ) π x).ker).Nondegenerate)
    (hbase : ∀ b ∈ B, ∃ φ, IsPencilChart J B (fun x : B.complOpens ↦ π x) b φ) :
    IsLefschetzPencil ω J B (fun x : B.complOpens ↦ π x) where
  tames := hω
  isLefschetzFibration := .restrictOpen_of_isLefschetzChart B.complOpens (A := A) hω
    (fun x hx ↦ hπ x (Finset.mem_complOpens.1 hx))
    (fun a ha hb ↦ hchart a ha (Finset.mem_complOpens.1 hb))
    (hinj.mono fun _ hx ↦ Set.mem_sdiff_of_mem hx.1 (Finset.mem_complOpens.1 hx.2))
    (fun x hx ↦ hreg x (Finset.mem_complOpens.1 hx))
    (fun x hx ↦ hker x (Finset.mem_complOpens.1 hx))
  exists_chart := hbase

end Pencil

/-! ### The product of a surface with `ℂℙ¹` -/

section Product

variable {E H S : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I (⊤ : ℕ∞) S] {σ : SmoothTwoForm I S} {j : SmoothAlmostComplexStructure I S}

/-- The second projection `S × ℂℙ¹ → ℂℙ¹` is a Lefschetz fibration without critical points, for
the product of a two-form `σ` taming `j` with the Fubini–Study form, and the product of `j` with
the complex structure of `ℂℙ¹`. This holds in particular for an area form on a closed surface. -/
theorem isLefschetzFibration_snd (hσ : σ.Tames j) :
    IsLefschetzFibration (σ.prod (fubiniStudyForm 1))
      (j.prod (SmoothAlmostComplexStructure.ofComplexManifold (Fin 1 → ℂ) (ℙ ℂ (Fin 2 → ℂ))))
      (Prod.snd : S × ℙ ℂ (Fin 2 → ℂ) → ℙ ℂ (Fin 2 → ℂ)) :=
  .of_isRegularPoint contMDiff_snd
    (SmoothAlmostComplexStructure.tames_prod hσ compatible_fubiniStudyForm.tames)
    SmoothAlmostComplexStructure.isPseudoholomorphic_snd_prod isRegularPoint_snd

/-- The second projection `S × ℂℙ¹ → ℂℙ¹`, as in `isLefschetzFibration_snd`, is a Lefschetz pencil
with empty base locus. -/
theorem isLefschetzPencil_empty [T1Space S] (hσ : σ.Tames j) :
    IsLefschetzPencil (σ.prod (fubiniStudyForm 1))
      (j.prod (SmoothAlmostComplexStructure.ofComplexManifold (Fin 1 → ℂ) (ℙ ℂ (Fin 2 → ℂ))))
      ∅ (fun x ↦ (x : S × ℙ ℂ (Fin 2 → ℂ)).2) :=
  have h := SmoothAlmostComplexStructure.tames_prod hσ compatible_fubiniStudyForm.tames
  { tames := h
    isLefschetzFibration :=
      .of_isRegularPoint (contMDiff_snd.comp contMDiff_subtypeVal) (h.restrictOpen _)
        (SmoothAlmostComplexStructure.isPseudoholomorphic_snd_prod.comp
          (SmoothAlmostComplexStructure.isPseudoholomorphic_subtype_val _ _))
        fun x ↦ (isRegularPoint_snd _).comp (isRegularPoint_subtype_val x)
    exists_chart := fun _ hb ↦ absurd hb (Finset.notMem_empty _) }

end Product

end SymplecticGeometry

end
