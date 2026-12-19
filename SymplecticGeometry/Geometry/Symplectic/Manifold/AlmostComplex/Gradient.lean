/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
public import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.Metric
import Mathlib.Geometry.Manifold.PartitionOfUnity
import TauCeti.Geometry.Manifold.VectorBundle.Bilinear.Section
import TauCeti.Geometry.Manifold.VectorBundle.Bilinear.SmulRight
import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold

import TauCeti.Geometry.Symplectic.Manifold.Flat
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# Compatible almost complex structures with a prescribed negative gradient

Let `ω` be a two-form on a Hausdorff σ-compact manifold `M` that is compatible with a smooth
almost complex structure `J₀`. We show that a compatible `J` may be taken to send one given smooth
vector field to minus another while agreeing with `J₀` where prescribed.

* `TauCeti.SmoothTwoForm.Compatible.exists_compatible_eq_and_apply_eq_neg`: let `X` and `Y` be
  smooth vector fields and `U` an open set such that `J₀ Y = -X` on `U` and `ω(X, Y) > 0` off `U`.
  Then for every closed `K ⊆ U` there is a smooth compatible `J` with `J = J₀` on `K` and
  `J Y = -X` everywhere.
* `TauCeti.SmoothTwoForm.Compatible.exists_compatible_eq_and_neg_mgradient_eq`: let `f` be smooth
  and `V` a smooth vector field with `df(V) < 0` wherever `df ≠ 0`, equal to the negative gradient
  `-∇f` for the metric `g_{J₀} = ω(·, J₀ ·)` on an open set `U` that contains the critical points
  of `f`. Then for every closed `K ⊆ U` there is a smooth compatible `J` with `J = J₀` on `K` whose
  metric `g_J` has `-∇f = V` on all of `M`. Thus a pseudo-gradient of `f` that is a gradient near
  the critical points is the negative gradient for a compatible metric.

## Construction

Write `α = ω(X, ·)`, `β = ω(Y, ·)` and `a = ω(X, Y)`. Mathlib's
`exists_contMDiffMap_zero_one_nhds_of_isClosed` gives a smooth function `ψ` with values in
`[0, 1]` that is `0` near `K` and near the set where `a ≤ 0`, and `1` near the complement of `U`.
With `w = ψ / a`, which is smooth, and `g₀ = ω(·, J₀ ·)`, put `P = id - w α ⊗ Y + w β ⊗ X` and

  `g(u, v) = g₀(P u, P v) + (2 - ψ) w (α(u) α(v) + β(u) β(v))`.

This is a smooth Riemannian metric, equal to `g₀` where `ψ = 0`. Since `P X = (1 - ψ) X` and
`P Y = (1 - ψ) Y`, it satisfies `g(X, ·) = -β` and `g(Y, ·) = α` where `ψ = 1`, and also on `U`,
where `g₀` does (`TauCeti.SmoothTwoForm.Compatible.metric_inner_of_apply_eq_neg`). The structure
`J` is the polar normalization of `ω` for `g`
(`TauCeti.SmoothTwoForm.IsNondegenerate.polarComplexStructure`). Where `ψ = 0` it is `J₀`
(`TauCeti.SmoothTwoForm.IsNondegenerate.polarComplexStructure_apply_eq_of_inner_eq`), and
everywhere `J Y = -X` (`TauCeti.SmoothTwoForm.IsNondegenerate.polarComplexStructure_apply_eq_neg`).

The gradient form follows from the first theorem applied to `X = -X_f` and `Y = V`, through
`TauCeti.SmoothAlmostComplexStructure.apply_eq_mgradient_of_eval₂_eq`: for the metric of a
compatible `J`, `J X_f = ∇f`. The metrics of `J₀` and of `J` are installed as
`TauCeti.SmoothTwoForm.Compatible.riemannianBundle`.

The construction adapts that of Tau Ceti's
`TauCeti.IsLiouvilleCompletion.exists_compatible_eq_and_mvfderiv_apply_eq_neg`
(`TauCeti.Geometry.Symplectic.Liouville.AlmostComplex`), whose metric is built in the same way
from the Liouville field and the Hamiltonian field of the radial coordinate of a Liouville
completion; the fields `X`, `Y` and the cut-off `ψ` take their place here.

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017],
  Section 2.5 (polar normalization of a symplectic form against an inner product).
-/

public section

open Bundle Filter Set
open scoped Manifold RealInnerProductSpace Topology

namespace TauCeti.SmoothTwoForm.Compatible

open TauCeti.Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  {ω : SmoothTwoForm I M} {J₀ : SmoothAlmostComplexStructure I M}
  {X Y : (x : M) → TangentSpace I x} {ψ : M → ℝ}

/-- Mathlib's derived `IsNormableSpace` instance on `TangentSpace I x` is stated with the model
space's `Module` instance, so instance search does not find it; restate it. -/
local instance (x : M) : IsNormableSpace ℝ (TangentSpace I x) :=
  instIsNormableSpaceTangentSpace I x

variable (ω X Y ψ) in
/-- The weight `ψ / ω(X, Y)` of the metric. -/
private noncomputable def weight (x : M) : ℝ :=
  ψ x / SmoothBundleForm.eval₂ ω x (X x) (Y x)

omit [FiniteDimensional ℝ E] in
private theorem weight_mul (hψ : ∀ x, ψ x ≠ 0 → 0 < SmoothBundleForm.eval₂ ω x (X x) (Y x))
    (x : M) : weight ω X Y ψ x * SmoothBundleForm.eval₂ ω x (X x) (Y x) = ψ x := by
  rcases eq_or_ne (ψ x) 0 with h | h
  · simp [weight, h]
  · exact div_mul_cancel₀ _ (hψ x h).ne'

variable (ω X Y ψ) in
/-- The endomorphism `u ↦ u - w α(u) Y + w β(u) X` of the tangent spaces, for `α = ω(X, ·)`,
`β = ω(Y, ·)` and the weight `w` of `weight`. -/
private noncomputable def proj (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x :=
  ContinuousLinearMap.id ℝ (TangentSpace I x) -
    (weight ω X Y ψ x • ω.flat x (X x)).smulRight (Y x) +
    (weight ω X Y ψ x • ω.flat x (Y x)).smulRight (X x)

omit [FiniteDimensional ℝ E] in
private theorem proj_apply (x : M) (u : TangentSpace I x) :
    proj ω X Y ψ x u = u - (weight ω X Y ψ x * SmoothBundleForm.eval₂ ω x (X x) u) • Y x +
      (weight ω X Y ψ x * SmoothBundleForm.eval₂ ω x (Y x) u) • X x := by
  simp [proj]

variable (ω X Y ψ) in
/-- The bilinear forms `g₀(P u, P v) + (2 - ψ) w (α(u) α(v) + β(u) β(v))`. -/
private noncomputable def bilin
    (g₀ : ContMDiffRiemannianMetric I (⊤ : ℕ∞) E (fun x : M ↦ TangentSpace I x)) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  (g₀.inner x).bilinearComp (proj ω X Y ψ x) (proj ω X Y ψ x) +
    (((2 - ψ x) * weight ω X Y ψ x) • ω.flat x (X x)).smulRight (ω.flat x (X x)) +
    (((2 - ψ x) * weight ω X Y ψ x) • ω.flat x (Y x)).smulRight (ω.flat x (Y x))

omit [FiniteDimensional ℝ E] in
private theorem bilin_apply
    (g₀ : ContMDiffRiemannianMetric I (⊤ : ℕ∞) E (fun x : M ↦ TangentSpace I x)) (x : M)
    (u v : TangentSpace I x) :
    bilin ω X Y ψ g₀ x u v = g₀.inner x (proj ω X Y ψ x u) (proj ω X Y ψ x v) +
      (2 - ψ x) * weight ω X Y ψ x *
        (SmoothBundleForm.eval₂ ω x (X x) u * SmoothBundleForm.eval₂ ω x (X x) v +
          SmoothBundleForm.eval₂ ω x (Y x) u * SmoothBundleForm.eval₂ ω x (Y x) v) := by
  simp only [bilin, add_apply, ContinuousLinearMap.bilinearComp_apply,
    ContinuousLinearMap.smulRight_apply, smul_apply, flat_apply, smul_eq_mul]
  ring

omit [FiniteDimensional ℝ E] in
private theorem bilin_self_pos
    (hψ : ∀ x, ψ x ≠ 0 → 0 < SmoothBundleForm.eval₂ ω x (X x) (Y x))
    (hψ1 : ∀ x, ψ x ≤ 1) (hψ0 : ∀ x, 0 ≤ ψ x)
    (g₀ : ContMDiffRiemannianMetric I (⊤ : ℕ∞) E (fun x : M ↦ TangentSpace I x)) {x : M}
    {u : TangentSpace I x} (hu : u ≠ 0) : 0 < bilin ω X Y ψ g₀ x u u := by
  have hg (v : TangentSpace I x) : 0 ≤ g₀.inner x v v := by
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    · exact (g₀.pos x v hv).le
  have hw : 0 ≤ weight ω X Y ψ x := by
    rcases eq_or_ne (ψ x) 0 with h | h
    · simp [weight, h]
    · exact div_nonneg (hψ0 x) (hψ x h).le
  rw [bilin_apply]
  set w := weight ω X Y ψ x
  set p := SmoothBundleForm.eval₂ ω x (X x) u
  set q := SmoothBundleForm.eval₂ ω x (Y x) u
  have hc : 0 ≤ (2 - ψ x) * w := mul_nonneg (by linarith [hψ1 x]) hw
  by_cases hd : w * p = 0 ∧ w * q = 0
  · -- Then `P u = u`, and the first term is positive.
    have hP : proj ω X Y ψ x u = u := by
      rw [proj_apply, hd.1, hd.2]
      simp
    rw [hP]
    nlinarith [g₀.pos x u hu, mul_self_nonneg p, mul_self_nonneg q]
  · have h0 := hg (proj ω X Y ψ x u)
    have hw0 : 0 < w := lt_of_le_of_ne hw fun h ↦ hd (by simp [← h])
    have hc0 : 0 < (2 - ψ x) * w := mul_pos (by linarith [hψ1 x]) hw0
    have : 0 < p * p + q * q := by
      rcases not_and_or.1 hd with hd | hd
      · nlinarith [mul_self_pos.2 (right_ne_zero_of_mul hd), mul_self_nonneg q]
      · nlinarith [mul_self_pos.2 (right_ne_zero_of_mul hd), mul_self_nonneg p]
    nlinarith [mul_pos hc0 this]

omit [FiniteDimensional ℝ E] in
/-- The weight `ψ / ω(X, Y)` is smooth when `ψ` vanishes near every point where `ω(X, Y) ≤ 0`. -/
private theorem contMDiff_weight (hX : ContMDiff I I.tangent (⊤ : ℕ∞) (T% X))
    (hY : ContMDiff I I.tangent (⊤ : ℕ∞) (T% Y)) (hψs : ContMDiff I 𝓘(ℝ) (⊤ : ℕ∞) ψ)
    (hψ : ∀ x, (0 < SmoothBundleForm.eval₂ ω x (X x) (Y x)) ∨ ψ =ᶠ[𝓝 x] 0) :
    ContMDiff I 𝓘(ℝ) (⊤ : ℕ∞) (weight ω X Y ψ) := by
  intro x
  rcases hψ x with ha | h0
  · exact (hψs x).div₀ (SmoothForm.contMDiff_apply ω (b := id) hX hY x) ha.ne'
  · refine contMDiffAt_const (c := (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [h0] with y hy
    simp [weight, hy]

omit [FiniteDimensional ℝ E] in
private theorem contMDiff_bilin (hX : ContMDiff I I.tangent (⊤ : ℕ∞) (T% X))
    (hY : ContMDiff I I.tangent (⊤ : ℕ∞) (T% Y)) (hψs : ContMDiff I 𝓘(ℝ) (⊤ : ℕ∞) ψ)
    (hψ : ∀ x, (0 < SmoothBundleForm.eval₂ ω x (X x) (Y x)) ∨ ψ =ᶠ[𝓝 x] 0)
    (g₀ : ContMDiffRiemannianMetric I (⊤ : ℕ∞) E (fun x : M ↦ TangentSpace I x)) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) (⊤ : ℕ∞)
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) x
          (bilin ω X Y ψ g₀ x)) := by
  have hw := contMDiff_weight hX hY hψs hψ
  have hα : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (⊤ : ℕ∞) (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) x (ω.flat x (X x))) :=
    fun x ↦ (ω.contMDiff_flat x).clm_bundle_apply (hX x)
  have hβ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (⊤ : ℕ∞) (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) x (ω.flat x (Y x))) :=
    fun x ↦ (ω.contMDiff_flat x).clm_bundle_apply (hY x)
  have hc : ContMDiff I 𝓘(ℝ) (⊤ : ℕ∞) (fun x ↦ (2 - ψ x) * weight ω X Y ψ x) :=
    (contMDiff_const.sub hψs).mul hw
  have hP : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) (⊤ : ℕ∞) (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) x (proj ω X Y ψ x)) :=
    fun x ↦ ((contMDiff_id_endomorphism x).sub_section
      (((hw x).smul_section (hα x)).clm_bundle_smulRight (hY x))).add_section
      (((hw x).smul_section (hβ x)).clm_bundle_smulRight (hX x))
  exact fun x ↦ (((g₀.contMDiff x).bilinearComp_bundle (hP x)).add_section
    (((hc x).smul_section (hα x)).clm_bundle_smulRight (hα x))).add_section
    (((hc x).smul_section (hβ x)).clm_bundle_smulRight (hβ x))

/-- The hypotheses on the cut-off `ψ`: smooth, with values in `[0, 1]`, and zero near every point
where `ω(X, Y) ≤ 0`. -/
private structure IsCutoff (ω : SmoothTwoForm I M) (X Y : (x : M) → TangentSpace I x)
    (ψ : M → ℝ) : Prop where
  contMDiff : ContMDiff I 𝓘(ℝ) (⊤ : ℕ∞) ψ
  nonneg : ∀ x, 0 ≤ ψ x
  le_one : ∀ x, ψ x ≤ 1
  pos_or : ∀ x, (0 < SmoothBundleForm.eval₂ ω x (X x) (Y x)) ∨ ψ =ᶠ[𝓝 x] 0

omit [FiniteDimensional ℝ E] in
private theorem IsCutoff.pos (hψ : IsCutoff ω X Y ψ) (x : M) (hx : ψ x ≠ 0) :
    0 < SmoothBundleForm.eval₂ ω x (X x) (Y x) :=
  (hψ.pos_or x).resolve_right fun h ↦ hx h.self_of_nhds

/-- The smooth metric `g₀(P u, P v) + (2 - ψ) w (α(u) α(v) + β(u) β(v))` of `bilin`. -/
private noncomputable def metric' (hX : ContMDiff I I.tangent (⊤ : ℕ∞) (T% X))
    (hY : ContMDiff I I.tangent (⊤ : ℕ∞) (T% Y)) (hψ : IsCutoff ω X Y ψ)
    (g₀ : ContMDiffRiemannianMetric I (⊤ : ℕ∞) E (fun x : M ↦ TangentSpace I x)) :
    ContMDiffRiemannianMetric I (⊤ : ℕ∞) E (fun x : M ↦ TangentSpace I x) where
  inner := bilin ω X Y ψ g₀
  symm x u v := by
    rw [bilin_apply, bilin_apply, g₀.symm]
    ring
  pos _ _ hu := bilin_self_pos hψ.pos hψ.le_one hψ.nonneg g₀ hu
  isVonNBounded x := ContinuousLinearMap.isVonNBounded_setOf_lt_one_of_pos (E := E) _
    fun _ hu ↦ bilin_self_pos hψ.pos hψ.le_one hψ.nonneg g₀ hu
  contMDiff := contMDiff_bilin hX hY hψ.contMDiff hψ.pos_or g₀

/-- Where `ψ = 1`, or where `J₀ Y = -X`, the bilinear form `bilin` for the metric of `J₀` pairs
`X` with `v` to `-ω(Y, v)` and `Y` with `v` to `ω(X, v)`. -/
private theorem bilin_apply_X_Y (hJ₀ : ω.Compatible J₀) (hψ : IsCutoff ω X Y ψ) {x : M}
    (hx : ψ x = 1 ∨ J₀ x (Y x) = -X x) (v : TangentSpace I x) :
    bilin ω X Y ψ hJ₀.metric x (X x) v = -SmoothBundleForm.eval₂ ω x (Y x) v ∧
      bilin ω X Y ψ hJ₀.metric x (Y x) v = SmoothBundleForm.eval₂ ω x (X x) v := by
  have hwa : weight ω X Y ψ x * SmoothBundleForm.eval₂ ω x (X x) (Y x) = ψ x :=
    weight_mul hψ.pos x
  have hXX : SmoothBundleForm.eval₂ ω x (X x) (X x) = 0 := SmoothBundleForm.eval₂_self _ _ _
  have hYY : SmoothBundleForm.eval₂ ω x (Y x) (Y x) = 0 := SmoothBundleForm.eval₂_self _ _ _
  have hYX : SmoothBundleForm.eval₂ ω x (Y x) (X x) = -SmoothBundleForm.eval₂ ω x (X x) (Y x) :=
    SmoothBundleForm.eval₂_swap _ _ _ _
  have hPX : proj ω X Y ψ x (X x) = (1 - ψ x) • X x := by
    rw [proj_apply, hXX, hYX, mul_zero, zero_smul, sub_zero, mul_neg, hwa]
    module
  have hPY : proj ω X Y ψ x (Y x) = (1 - ψ x) • Y x := by
    rw [proj_apply, hYY, hwa, mul_zero, zero_smul, add_zero]
    module
  rw [bilin_apply, bilin_apply, hPX, hPY, hXX, hYX, hYY]
  simp only [map_smul, smul_apply, smul_eq_mul]
  rcases hx with h1 | hJ
  · rw [h1]
    constructor
    · linear_combination (-(SmoothBundleForm.eval₂ ω x (Y x) v)) * hwa -
        (SmoothBundleForm.eval₂ ω x (Y x) v) * h1
    · linear_combination (SmoothBundleForm.eval₂ ω x (X x) v) * hwa +
        (SmoothBundleForm.eval₂ ω x (X x) v) * h1
  · have hg := hJ₀.metric_inner_of_apply_eq_neg hJ
    rw [proj_apply]
    simp only [map_add, map_sub, map_smul, smul_eq_mul]
    simp only [(hg _).1, (hg _).2, hXX, hYX, hYY]
    constructor
    · linear_combination ((1 - ψ x) - (2 - ψ x)) * SmoothBundleForm.eval₂ ω x (Y x) v * hwa
    · linear_combination ((2 - ψ x) - (1 - ψ x)) * SmoothBundleForm.eval₂ ω x (X x) v * hwa

/-- **A compatible almost complex structure sending one vector field to minus another.** On a
Hausdorff σ-compact manifold, let `J₀` be a smooth almost complex structure compatible with `ω`,
`X` and `Y` smooth vector fields, and `U` an open set with `J₀ Y = -X` on `U` and `ω(X, Y) > 0`
off `U`. For every closed `K ⊆ U`
there is a smooth almost complex structure `J` compatible with `ω` which equals `J₀` on `K` and
sends `Y` to `-X` everywhere. -/
theorem exists_compatible_eq_and_apply_eq_neg [T2Space M] [SigmaCompactSpace M]
    (hJ₀ : ω.Compatible J₀) (hX : ContMDiff I I.tangent (⊤ : ℕ∞) (T% X))
    (hY : ContMDiff I I.tangent (⊤ : ℕ∞) (T% Y)) {U K : Set M} (hU : IsOpen U)
    (hpos : ∀ x ∉ U, 0 < SmoothBundleForm.eval₂ ω x (X x) (Y x))
    (hJU : ∀ x ∈ U, J₀ x (Y x) = -X x) (hK : IsClosed K) (hKU : K ⊆ U) :
    ∃ J : SmoothAlmostComplexStructure I M, ω.Compatible J ∧ (∀ x ∈ K, ∀ v, J x v = J₀ x v) ∧
      ∀ x, J x (Y x) = -X x := by
  have := Manifold.locallyCompact_of_finiteDimensional I (M := M)
  -- A smooth `ψ` with values in `[0, 1]`, `0` near `K ∪ {ω(X, Y) ≤ 0}` and `1` near `Uᶜ`.
  set S := {x | SmoothBundleForm.eval₂ ω x (X x) (Y x) ≤ 0}
  have hS : IsClosed S :=
    isClosed_le (SmoothForm.contMDiff_apply ω (b := id) hX hY).continuous continuous_const
  have hd : Disjoint (K ∪ S) Uᶜ := by
    refine Set.disjoint_left.2 fun x hx hxU ↦ ?_
    rcases hx with hx | hx
    · exact hxU (hKU hx)
    · exact (not_lt.2 hx) (hpos x hxU)
  obtain ⟨φ, hφ0, hφ1, hφI⟩ :=
    exists_contMDiffMap_zero_one_nhds_of_isClosed I (n := (⊤ : ℕ∞)) (hK.union hS)
      hU.isClosed_compl hd
  set ψ : M → ℝ := ⇑φ
  have hψ0 {x : M} (hx : x ∈ K ∪ S) : ψ =ᶠ[𝓝 x] 0 :=
    hφ0.filter_mono (nhds_le_nhdsSet hx)
  have hψ : IsCutoff ω X Y ψ :=
    { contMDiff := φ.contMDiff
      nonneg := fun x ↦ (hφI x).1
      le_one := fun x ↦ (hφI x).2
      pos_or := fun x ↦ by
        by_cases ha : 0 < SmoothBundleForm.eval₂ ω x (X x) (Y x)
        · exact .inl ha
        · exact .inr (hψ0 (.inr (not_lt.1 ha))) }
  have hψU {x : M} (hx : ψ x ≠ 1) : x ∈ U := by
    by_contra hxU
    exact hx (hφ1.self_of_nhdsSet x hxU)
  -- `J` is the polar normalization of `ω` for the metric `metric'`.
  let g := metric' hX hY hψ hJ₀.metric
  let : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle I (⊤ : ℕ∞) E (fun x : M ↦ TangentSpace I x) :=
    Bundle.instIsContMDiffRiemannianBundle g
  have hinner (x : M) (u v : TangentSpace I x) :
      ⟪u, v⟫ = bilin ω X Y ψ hJ₀.metric x u v :=
    Bundle.ContMDiffRiemannianMetric.inner_eq g x u v
  refine ⟨hJ₀.isNondegenerate.polarComplexStructure,
    hJ₀.isNondegenerate.compatible_polarComplexStructure, fun x hx v ↦ ?_, fun x ↦ ?_⟩
  · -- Where `ψ = 0`, the metric is that of `J₀`.
    have hw : weight ω X Y ψ x = 0 := by simp [weight, (hψ0 (.inl hx)).self_of_nhds]
    have hP (u : TangentSpace I x) : proj ω X Y ψ x u = u := by simp [proj, hw]
    refine hJ₀.isNondegenerate.polarComplexStructure_apply_eq_of_inner_eq (fun u w ↦ ?_) v
    rw [hinner, bilin_apply, hP, hP, hw, mul_zero, zero_mul, add_zero, hJ₀.metric_inner]
  · have hx : ψ x = 1 ∨ J₀ x (Y x) = -X x := by
      by_cases h : ψ x = 1
      · exact .inl h
      · exact .inr (hJU x (hψU h))
    exact hJ₀.isNondegenerate.polarComplexStructure_apply_eq_neg
      (fun v ↦ (hinner _ _ _).trans (bilin_apply_X_Y hJ₀ hψ hx v).1)
      fun v ↦ (hinner _ _ _).trans (bilin_apply_X_Y hJ₀ hψ hx v).2

/-- **A compatible almost complex structure with a prescribed negative gradient.** On a Hausdorff
σ-compact manifold, let `J₀` be a smooth almost complex structure compatible with `ω`, `f` a
smooth function and `V` a smooth vector field with `df(V) < 0` wherever `df ≠ 0`. Suppose that
`V = -∇f` for the metric
`g_{J₀} = ω(·, J₀ ·)` on an open set `U` that contains the critical points of `f`. Then for every
closed `K ⊆ U` there is a smooth almost complex structure `J` compatible with `ω` which equals
`J₀` on `K` and for whose metric `g_J = ω(·, J ·)` the negative gradient of `f` is `V`. -/
theorem exists_compatible_eq_and_neg_mgradient_eq [T2Space M] [SigmaCompactSpace M]
    (hJ₀ : ω.Compatible J₀) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) (⊤ : ℕ∞) f)
    {V : (x : M) → TangentSpace I x} (hV : ContMDiff I I.tangent (⊤ : ℕ∞) (T% V))
    (hVf : ∀ x, mvfderiv I f x ≠ 0 → mvfderiv I f x (V x) < 0) {U K : Set M} (hU : IsOpen U)
    (hcrit : ∀ x, mvfderiv I f x = 0 → x ∈ U)
    (hVU : letI := hJ₀.riemannianBundle; ∀ x ∈ U, -mgradient I f x = V x)
    (hK : IsClosed K) (hKU : K ⊆ U) :
    ∃ J : SmoothAlmostComplexStructure I M, ∃ hJ : ω.Compatible J,
      (∀ x ∈ K, ∀ v, J x v = J₀ x v) ∧
      letI := hJ.riemannianBundle; -mgradient I f = V := by
  have hω := hJ₀.isNondegenerate
  set Z := ω.hamiltonianVectorField f
  have hZ (x : M) (v : TangentSpace I x) : SmoothBundleForm.eval₂ ω x (Z x) v = mvfderiv I f x v :=
    hω.eval₂_hamiltonianVectorField f x v
  have hZs : ContMDiff I I.tangent (⊤ : ℕ∞) (T% Z) :=
    hω.contMDiff_hamiltonianVectorField le_rfl (hf.of_le (by simp))
  -- Off `U`, `df ≠ 0`, so `ω(-Z, V) = -df(V) > 0`.
  have hpos (x : M) (hx : x ∉ U) : 0 < SmoothBundleForm.eval₂ ω x ((-Z) x) (V x) := by
    have hV0 := hVf x fun h ↦ hx (hcrit x h)
    rw [Pi.neg_apply, SmoothBundleForm.eval₂_neg_left, hZ]
    linarith
  -- On `U`, `J₀ Z = ∇f = -V` for the metric of `J₀`, so `J₀ V = Z`.
  have hJU (x : M) (hx : x ∈ U) : J₀ x (V x) = -(-Z) x := by
    let := hJ₀.riemannianBundle
    have hJZ := SmoothAlmostComplexStructure.apply_eq_mgradient_of_eval₂_eq
      (fun y u v ↦ hJ₀.inner_eq_eval₂ y u v) (hZ x)
    rw [← hVU x hx, ← hJZ]
    simp [J₀.apply_apply]
  -- Apply the general statement to `X = -Z` and `Y = V`.
  obtain ⟨J, hJ, hJK, hJV⟩ :=
    hJ₀.exists_compatible_eq_and_apply_eq_neg hZs.neg_section hV hU hpos hJU hK hKU
  refine ⟨J, hJ, hJK, ?_⟩
  let := hJ.riemannianBundle
  funext x
  have h : J x (V x) = Z x := by simpa using hJV x
  rw [Pi.neg_apply, ← SmoothAlmostComplexStructure.apply_eq_mgradient_of_eval₂_eq
    (fun y u v ↦ hJ.inner_eq_eval₂ y u v) (hZ x), ← h, J.apply_apply, neg_neg]

end TauCeti.SmoothTwoForm.Compatible
