/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.Calculus.AdaptedChart
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Injective
public import SymplecticGeometry.Analysis.Complex.Pi
import SymplecticGeometry.Analysis.Calculus.FDeriv.LineMap
import TauCeti.Analysis.Calculus.ContDiff.Cutoff
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Topology.Algebra.Support

/-!
# Blending the adapted normal extension with a map that agrees with it to first order

Let `ρ : V → W` be a parametrization and `J : W → W →L[𝕜] W` a field of endomorphisms.
Tau Ceti's `TauCeti.adaptedNormalExtension ρ J` is the map `E (x, y) = ρ x + J (ρ x) (Dρ x y)`
on the product model `V × V`, in which `V × {0}` plays the part of the real points and
`(v, w) ↦ (-w, v)` that of multiplication by `i`. This file blends `E` with a second map `Φ`
by a cut-off `β` of the base coordinate,
`adaptedNormalBlend ρ J Φ β (x, y) = AffineMap.lineMap (E (x, y)) (Φ (x, y)) (β x)`, that is
`E (x, y) + β x • (Φ (x, y) - E (x, y))`.

Where `β = 1` the blend is `Φ`, and where `β = 0` it is `E`. If `Φ` agrees with `E` to first
order at the real points of the support of `β`, the blend has at every real point the
differential `(u, v) ↦ Dρ u + J (Dρ v)` of `E` (Tau Ceti's
`TauCeti.fderiv_adaptedNormalExtension_zero`), which is invertible at maximal totally real
points (`TauCeti.isInvertible_fderiv_adaptedNormalExtension_zero_iff`). With the inverse
function theorem this makes the blend, near a compact set of real points on which `ρ` is
injective, a partial diffeomorphism onto an open set. In the construction of an integrable
structure along a totally real disc, `Φ` is holomorphic for `J`, and the blend is a chart which
is holomorphic where `β = 1`. A map `Φ` that is holomorphic for `J` at a real point `(x, 0)` and
equals `ρ` along the real points near `x` agrees with the adapted normal extension to first order
there, since its derivative in the directions `(v, 0)` is that of `ρ`, and holomorphy determines
the rest. A holomorphic map `Φ₁` on `ι → ℂ` is read on the product model `(ι → ℝ) × (ι → ℝ)`
through `(x, y) ↦ x + I • y`.

## Main declarations

* `SymplecticGeometry.adaptedNormalBlend`: the blend of the adapted normal extension with `Φ`.
* `SymplecticGeometry.hasFDerivAt_coprod_fderiv_of_intertwines`: a map holomorphic for `J` at a
  real point `(x, 0)`, and equal to `ρ` at the real points near it, has there the derivative of
  the adapted normal extension.
* `SymplecticGeometry.hasFDerivAt_adaptedNormalBlend_zero`: the derivative of the blend at real
  points.
* `SymplecticGeometry.isInvertible_fderiv_adaptedNormalBlend_zero_iff`: that derivative is
  invertible exactly at maximal totally real points.
* `SymplecticGeometry.exists_partialDiffeomorph_adaptedNormalBlend`: the blend is a partial
  diffeomorphism on an open neighbourhood, inside a given open set, of a compact set of real
  points on which `ρ` is injective.
* `SymplecticGeometry.exists_partialDiffeomorph_adaptedNormalBlend_of_holomorphicOn`: if `Φ` is
  holomorphic for `J`, that chart, with values in a given open set, carries `(v, w) ↦ (-w, v)`
  to `J` at the real points and is holomorphic for `J` where `β` is `1` near the base point.
* `SymplecticGeometry.fderiv_comp_piEquivRealProdCLM_symm_intertwines`: read on
  `(ι → ℝ) × (ι → ℝ)`, a map on `ι → ℂ` whose derivative carries multiplication by `I` to `J`
  has a derivative that carries `(v, w) ↦ (-w, v)` to `J`.

The partial diffeomorphism `exists_partialDiffeomorph_adaptedNormalBlend` follows
`TauCeti.exists_adaptedChart`, which inverts the adapted normal extension
near one point, and the proof of `MDifferentiableOn.exists_pos_injOn_of_near` in
`SymplecticGeometry.Geometry.Manifold.Complex.TotallyReal.HolomorphicChart`, which passes from
one point to a compact set by `Set.InjOn.exists_isOpen_superset_isLocalDiffeomorphOn`.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  proof of Proposition 8.12.
* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Exercise B.4.10.
-/

public noncomputable section

open Set Filter
open scoped Topology ContDiff Manifold

namespace SymplecticGeometry

section Field

variable {𝕜 V W : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  [NormedAddCommGroup W] [NormedSpace 𝕜 W] {ρ : V → W} {J : W → W →L[𝕜] W} {Φ : V × V → W}
  {β : V → 𝕜}

/-- The blend of the adapted normal extension `E = TauCeti.adaptedNormalExtension ρ J` with a
map `Φ` by a function `β` of the base coordinate: `(x, y) ↦ lineMap (E (x, y)) (Φ (x, y)) (β x)`,
that is `E (x, y) + β x • (Φ (x, y) - E (x, y))`. -/
def adaptedNormalBlend (ρ : V → W) (J : W → W →L[𝕜] W) (Φ : V × V → W) (β : V → 𝕜) :
    V × V → W :=
  fun p ↦ AffineMap.lineMap (TauCeti.adaptedNormalExtension ρ J p) (Φ p) (β p.1)

theorem adaptedNormalBlend_def (ρ : V → W) (J : W → W →L[𝕜] W) (Φ : V × V → W) (β : V → 𝕜) :
    adaptedNormalBlend ρ J Φ β =
      fun p ↦ AffineMap.lineMap (TauCeti.adaptedNormalExtension ρ J p) (Φ p) (β p.1) := (rfl)

theorem adaptedNormalBlend_apply (p : V × V) :
    adaptedNormalBlend ρ J Φ β p =
      AffineMap.lineMap (TauCeti.adaptedNormalExtension ρ J p) (Φ p) (β p.1) := (rfl)

/-- Where `β = 0`, the blend is the adapted normal extension. -/
theorem adaptedNormalBlend_of_eq_zero {p : V × V} (h : β p.1 = 0) :
    adaptedNormalBlend ρ J Φ β p = TauCeti.adaptedNormalExtension ρ J p := by
  simp [adaptedNormalBlend_apply, h]

/-- Where `β = 1`, the blend is `Φ`. -/
theorem adaptedNormalBlend_of_eq_one {p : V × V} (h : β p.1 = 1) :
    adaptedNormalBlend ρ J Φ β p = Φ p := by
  simp [adaptedNormalBlend_apply, h]

/-- At a real point `x` such that `Φ (x, 0) = ρ x` wherever `β x ≠ 0`, the blend is `ρ x`. -/
theorem adaptedNormalBlend_zero {x : V} (h : β x ≠ 0 → Φ (x, 0) = ρ x) :
    adaptedNormalBlend ρ J Φ β (x, 0) = ρ x := by
  by_cases hx : β x = 0
  · rw [adaptedNormalBlend_of_eq_zero hx, TauCeti.adaptedNormalExtension_zero]
  · simp [adaptedNormalBlend_apply, h hx]

/-- If `Φ` is differentiable at the real point `(x, 0)` and holomorphic for `J` there, in the
sense that its derivative carries `(v, w) ↦ (-w, v)` to `J (Φ (x, 0))`, and `Φ (x', 0) = ρ x'`
for all `x'` near `x`, then `Φ` agrees with the adapted normal extension of `ρ` to first order
at `(x, 0)`: its derivative there is `(v, w) ↦ Dρ x v + J (ρ x) (Dρ x w)`. -/
theorem hasFDerivAt_coprod_fderiv_of_intertwines {x : V}
    (hΦ : DifferentiableAt 𝕜 Φ (x, 0))
    (hhol : ∀ v w, fderiv 𝕜 Φ (x, 0) (-w, v) = J (Φ (x, 0)) (fderiv 𝕜 Φ (x, 0) (v, w)))
    (hΦρ : ∀ᶠ x' in 𝓝 x, Φ (x', 0) = ρ x') :
    HasFDerivAt Φ ((fderiv 𝕜 ρ x).coprod ((J (ρ x)).comp (fderiv 𝕜 ρ x))) (x, 0) := by
  -- along the real points `Φ` is `ρ`, which gives the derivative in the directions `(v, 0)`
  have hreal : ∀ v, fderiv 𝕜 Φ (x, 0) (v, 0) = fderiv 𝕜 ρ x v := fun v ↦ by
    rw [((hΦ.hasFDerivAt.comp x (hasFDerivAt_prodMk_left x 0)).congr_of_eventuallyEq
      (hΦρ.mono fun _ h ↦ h.symm)).fderiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inl_apply]
  refine hΦ.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun ⟨v, w⟩ ↦ ?_)
  -- holomorphy gives the derivative in the directions `(0, w)`
  have himag := hhol w 0
  rw [neg_zero, hreal, hΦρ.self_of_nhds] at himag
  rw [ContinuousLinearMap.coprod_apply, ContinuousLinearMap.comp_apply, ← himag, ← hreal,
    ← map_add, Prod.mk_add_mk, add_zero, zero_add]

/-- If `Φ` agrees with the adapted normal extension to first order at the real point `x`
whenever `x` lies in the support of `β`, the blend has at `(x, 0)` the derivative
`(u, v) ↦ Dρ x u + J (ρ x) (Dρ x v)` of the adapted normal extension. -/
theorem hasFDerivAt_adaptedNormalBlend_zero {x : V} (hρ : ContDiffAt 𝕜 1 ρ x)
    (hJ : ContinuousAt J (ρ x)) (hβ : DifferentiableAt 𝕜 β x)
    (hΦ : x ∈ tsupport β → Φ (x, 0) = ρ x ∧
      HasFDerivAt Φ ((fderiv 𝕜 ρ x).coprod ((J (ρ x)).comp (fderiv 𝕜 ρ x))) (x, 0)) :
    HasFDerivAt (adaptedNormalBlend ρ J Φ β)
      ((fderiv 𝕜 ρ x).coprod ((J (ρ x)).comp (fderiv 𝕜 ρ x))) (x, 0) := by
  have hE := TauCeti.hasFDerivAt_adaptedNormalExtension_zero hρ hJ
  rw [adaptedNormalBlend_def]
  by_cases hx : x ∈ tsupport β
  · obtain ⟨hΦx, hΦd⟩ := hΦ hx
    refine hE.lineMap_of_eq (c := fun p : V × V ↦ β p.1) hΦd ?_
      (hβ.comp (x, 0) differentiableAt_fst)
    rw [TauCeti.adaptedNormalExtension_zero, hΦx]
  · have h0 : β =ᶠ[𝓝 x] 0 := (notMem_tsupport_iff_eventuallyEq).1 hx
    exact hE.lineMap_of_eventuallyEq_zero (c := fun p : V × V ↦ β p.1)
      (h0.comp_tendsto continuousAt_fst)

/-- The blend is `C^n` on an open `s ⊆ U ×ˢ univ` if `ρ` is `C^(n+1)` on the open `U`, `J` is
`C^n` on a set containing `ρ '' U`, `β` is `C^n` on `U`, and `Φ` is `C^n` on an open `t`
containing the points of `s` over the support of `β`. -/
theorem contDiffOn_adaptedNormalBlend {n : WithTop ℕ∞} {U : Set V} {Ω : Set W}
    {s t : Set (V × V)} (hU : IsOpen U) (hs : IsOpen s) (hsU : s ⊆ U ×ˢ univ) (ht : IsOpen t)
    (hρ : ContDiffOn 𝕜 (n + 1) ρ U) (hJ : ContDiffOn 𝕜 n J Ω) (hρΩ : MapsTo ρ U Ω)
    (hΦ : ContDiffOn 𝕜 n Φ t) (hβ : ContDiffOn 𝕜 n β U)
    (hβt : ∀ p ∈ s, p ∉ t → p.1 ∉ tsupport β) :
    ContDiffOn 𝕜 n (adaptedNormalBlend ρ J Φ β) s := by
  rw [adaptedNormalBlend_def]
  have hE := (TauCeti.contDiffOn_adaptedNormalExtension hU hρ hJ hρΩ).mono hsU
  have hβs : ContDiffOn 𝕜 n (fun p : V × V ↦ β p.1) s :=
    hβ.comp contDiffOn_fst fun p hp ↦ (hsU hp).1
  have h0 : ∀ p ∈ s, p ∉ s ∩ t → (fun p : V × V ↦ β p.1) =ᶠ[𝓝 p] fun _ ↦ 0 :=
    fun p hp hpst ↦ ((notMem_tsupport_iff_eventuallyEq).1
      (hβt p hp fun hpt ↦ hpst ⟨hp, hpt⟩)).comp_tendsto continuousAt_fst
  simpa only [AffineMap.lineMap_apply_module'] using
    (TauCeti.contDiffOn_smul_of_eventuallyEq_zero (hs.inter ht)
      (fun p hp ↦ hβs.contDiffAt (hs.mem_nhds hp))
      ((hΦ.mono inter_subset_right).sub (hE.mono inter_subset_left)) h0).add hE

/-- If `Φ` agrees with the adapted normal extension to first order at the real point `x`
whenever `x` lies in the support of `β`, the blend has at `(x, 0)` the same derivative as the
adapted normal extension. -/
theorem fderiv_adaptedNormalBlend_zero {x : V} (hρ : ContDiffAt 𝕜 1 ρ x)
    (hJ : ContinuousAt J (ρ x)) (hβ : DifferentiableAt 𝕜 β x)
    (hΦ : x ∈ tsupport β → Φ (x, 0) = ρ x ∧
      HasFDerivAt Φ ((fderiv 𝕜 ρ x).coprod ((J (ρ x)).comp (fderiv 𝕜 ρ x))) (x, 0)) :
    fderiv 𝕜 (adaptedNormalBlend ρ J Φ β) (x, 0) =
      fderiv 𝕜 (TauCeti.adaptedNormalExtension ρ J) (x, 0) := by
  rw [(hasFDerivAt_adaptedNormalBlend_zero hρ hJ hβ hΦ).fderiv,
    TauCeti.fderiv_adaptedNormalExtension_zero hρ hJ]

/-- If `J (ρ x) ^ 2 = -1` and `Φ` agrees with the adapted normal extension to first order at the
real point `x` whenever `x` lies in the support of `β`, the derivative of the blend at `(x, 0)`
carries `(v, w) ↦ (-w, v)` to `J (ρ x)`. -/
theorem fderiv_adaptedNormalBlend_zero_intertwines {x : V} (hρ : ContDiffAt 𝕜 1 ρ x)
    (hJ : ContinuousAt J (ρ x)) (hβ : DifferentiableAt 𝕜 β x)
    (hΦ : x ∈ tsupport β → Φ (x, 0) = ρ x ∧
      HasFDerivAt Φ ((fderiv 𝕜 ρ x).coprod ((J (ρ x)).comp (fderiv 𝕜 ρ x))) (x, 0))
    (hsq : ∀ v, J (ρ x) (J (ρ x) v) = -v) (v w : V) :
    fderiv 𝕜 (adaptedNormalBlend ρ J Φ β) (x, 0) (-w, v) =
      J (ρ x) (fderiv 𝕜 (adaptedNormalBlend ρ J Φ β) (x, 0) (v, w)) := by
  rw [fderiv_adaptedNormalBlend_zero hρ hJ hβ hΦ]
  exact TauCeti.fderiv_adaptedNormalExtension_intertwines hρ hJ hsq v w

/-- Between complete spaces, let `Dρ x` be injective, `J (ρ x) ^ 2 = -1`, and let `Φ` agree with
the adapted normal extension to first order at `(x, 0)` when `x` lies in the support of `β`.
Then the derivative of the blend at the real point `(x, 0)` is invertible if and only if the
image of `Dρ x` is maximal totally real for `J (ρ x)`. -/
theorem isInvertible_fderiv_adaptedNormalBlend_zero_iff [CompleteSpace V] [CompleteSpace W]
    {x : V} (hρ : ContDiffAt 𝕜 1 ρ x) (hJ : ContinuousAt J (ρ x)) (hβ : DifferentiableAt 𝕜 β x)
    (hΦ : x ∈ tsupport β → Φ (x, 0) = ρ x ∧
      HasFDerivAt Φ ((fderiv 𝕜 ρ x).coprod ((J (ρ x)).comp (fderiv 𝕜 ρ x))) (x, 0))
    (hsq : ∀ v, J (ρ x) (J (ρ x) v) = -v) (hinj : Function.Injective (fderiv 𝕜 ρ x)) :
    (fderiv 𝕜 (adaptedNormalBlend ρ J Φ β) (x, 0)).IsInvertible ↔
      TauCeti.IsMaximalTotallyReal (J (ρ x)).toLinearMap (fderiv 𝕜 ρ x).range := by
  rw [fderiv_adaptedNormalBlend_zero hρ hJ hβ hΦ]
  exact TauCeti.isInvertible_fderiv_adaptedNormalExtension_zero_iff hρ hJ hsq hinj

end Field

section Chart

variable {𝕜 V W : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  [NormedAddCommGroup W] [NormedSpace 𝕜 W] {ρ : V → W} {J : W → W →L[𝕜] W} {Φ : V × V → W}
  {β : V → 𝕜}

/-- **The blend is a chart near a compact set of real points.** Let `ρ` be `C^(n+1)` on an open
`U`, `J` be `C^n` on an open `Ω ⊇ ρ '' U`, `β` be `C^n` on `U`, `s ⊆ U ×ˢ univ` be open, and `Φ`
be `C^n` on an open `t` containing the points of `s` over the support of `β`, with `1 ≤ n`. Let
`K` be compact with `K ×ˢ {0} ⊆ s`, `ρ` injective on `K`, and at each `x ∈ K` let `Dρ x` be
injective with image maximal totally real for `J (ρ x)`, `J (ρ x) ^ 2 = -1`, and `Φ` agree with
the adapted normal extension to first order at `(x, 0)` if `x` lies in the support of `β`. Then
the blend restricts to a `C^n` partial diffeomorphism from an open subset of `s` containing
`K ×ˢ {0}` onto an open set. -/
theorem exists_partialDiffeomorph_adaptedNormalBlend [CompleteSpace V] [CompleteSpace W]
    {n : WithTop ℕ∞} (hn : 1 ≤ n) {U : Set V} {Ω : Set W} {s t : Set (V × V)} {K : Set V}
    (hU : IsOpen U) (hΩ : IsOpen Ω) (hs : IsOpen s) (hsU : s ⊆ U ×ˢ univ) (ht : IsOpen t)
    (hρ : ContDiffOn 𝕜 (n + 1) ρ U) (hJ : ContDiffOn 𝕜 n J Ω) (hρΩ : MapsTo ρ U Ω)
    (hΦ : ContDiffOn 𝕜 n Φ t) (hβ : ContDiffOn 𝕜 n β U)
    (hβt : ∀ p ∈ s, p ∉ t → p.1 ∉ tsupport β)
    (hK : IsCompact K) (hKs : K ×ˢ {0} ⊆ s) (hρK : InjOn ρ K)
    (hsq : ∀ x ∈ K, ∀ v, J (ρ x) (J (ρ x) v) = -v)
    (hinj : ∀ x ∈ K, Function.Injective (fderiv 𝕜 ρ x))
    (htr : ∀ x ∈ K, TauCeti.IsMaximalTotallyReal (J (ρ x)).toLinearMap (fderiv 𝕜 ρ x).range)
    (hΦK : ∀ x ∈ K, x ∈ tsupport β → Φ (x, 0) = ρ x ∧
      HasFDerivAt Φ ((fderiv 𝕜 ρ x).coprod ((J (ρ x)).comp (fderiv 𝕜 ρ x))) (x, 0)) :
    ∃ e : PartialDiffeomorph 𝓘(𝕜, V × V) 𝓘(𝕜, W) (V × V) W n,
      ⇑e = adaptedNormalBlend ρ J Φ β ∧ K ×ˢ {0} ⊆ e.source ∧ e.source ⊆ s := by
  have hG := contDiffOn_adaptedNormalBlend hU hs hsU ht hρ hJ hρΩ hΦ hβ hβt
  have hn0 : n ≠ 0 := by rintro rfl; exact absurd hn (by simp)
  have hKU : ∀ x ∈ K, x ∈ U := fun x hx ↦ (hsU (hKs (mk_mem_prod hx (mem_singleton 0)))).1
  -- on the real points of `K` the blend is `ρ`, so it is injective there
  have hreal : ∀ p ∈ K ×ˢ ({0} : Set V), adaptedNormalBlend ρ J Φ β p = ρ p.1 := by
    rintro ⟨x, y⟩ ⟨hx, rfl⟩
    exact adaptedNormalBlend_zero fun h ↦ (hΦK x hx (subset_tsupport _ h)).1
  have hinjK : InjOn (adaptedNormalBlend ρ J Φ β) (K ×ˢ ({0} : Set V)) := by
    rintro ⟨x, y⟩ hp ⟨x', y'⟩ hp' h
    rw [hreal _ hp, hreal _ hp'] at h
    obtain ⟨hx, rfl : y = 0⟩ := hp
    obtain ⟨hx', rfl : y' = 0⟩ := hp'
    exact Prod.ext (hρK hx hx' h) rfl
  -- the inverse function theorem at each real point of `K`
  have hloc : ∀ p ∈ K ×ˢ ({0} : Set V),
      IsLocalDiffeomorphAt 𝓘(𝕜, V × V) 𝓘(𝕜, W) n (adaptedNormalBlend ρ J Φ β) p := by
    rintro ⟨x, y⟩ ⟨hx, rfl : y = 0⟩
    have hxU := hU.mem_nhds (hKU x hx)
    have hρx : ContDiffAt 𝕜 1 ρ x := ((hρ.contDiffAt hxU).of_le (hn.trans le_self_add))
    have hJx : ContinuousAt J (ρ x) :=
      hJ.continuousOn.continuousAt (hΩ.mem_nhds (hρΩ (hKU x hx)))
    obtain ⟨e, he⟩ := (isInvertible_fderiv_adaptedNormalBlend_zero_iff hρx hJx
      ((hβ.contDiffAt hxU).differentiableAt hn0) (hΦK x hx) (hsq x hx) (hinj x hx)).2 (htr x hx)
    exact TauCeti.isLocalDiffeomorphAt_of_fderiv_eq hG hs
      (hKs (mk_mem_prod hx (mem_singleton 0))) hn he
  obtain ⟨O, hOo, hKO, hinjO, hlocO⟩ :=
    Set.InjOn.exists_isOpen_superset_isLocalDiffeomorphOn hinjK
      (hK.prod isCompact_singleton) hloc
  have hlocO' : IsLocalDiffeomorphOn 𝓘(𝕜, V × V) 𝓘(𝕜, W) n (adaptedNormalBlend ρ J Φ β)
      (O ∩ s) := fun p ↦ hlocO ⟨p, p.property.1⟩
  refine ⟨hlocO'.partialDiffeomorphOfInjOn (hOo.inter hs) (hinjO.mono inter_subset_left),
    IsLocalDiffeomorphOn.coe_partialDiffeomorphOfInjOn _ _ _, ?_, ?_⟩ <;>
    rw [IsLocalDiffeomorphOn.partialDiffeomorphOfInjOn_source]
  · exact fun p hp ↦ ⟨hKO hp, hKs hp⟩
  · exact inter_subset_right

/-- **The blended chart, holomorphic where the cut-off is locally `1`.** On the product model
`V × V`, in which `(v, w) ↦ (-w, v)` plays the part of multiplication by `i`, let `ρ` be
`C^(n+1)` on an open `U`, `J` be `C^n` on an open `Ω ⊇ ρ '' U`, `β` be `C^n` on `U`, and `Φ` be
`C^n` and holomorphic for `J` on an open `t`: `DΦ p (-w, v) = J (Φ p) (DΦ p (v, w))` for
`p ∈ t`, with `1 ≤ n`. Let `K` be compact, `ρ` injective on `K` with values in an open `S`, and
at each `x ∈ K` let `Dρ x` be injective with image maximal totally real for `J (ρ x)`,
`J (ρ x) ^ 2 = -1`, and, if `x` lies in the support of `β`, let `(x, 0) ∈ t` and `Φ` agree with
the adapted normal extension to first order at `(x, 0)`.

Then the blend `G = adaptedNormalBlend ρ J Φ β` restricts to a `C^n` partial diffeomorphism
from an open subset of `U ×ˢ univ` containing `K ×ˢ {0}` onto an open subset of `S`, with
`G (x, 0) = ρ x` and `DG` carrying `(v, w) ↦ (-w, v)` to `J (ρ x)` at the real points over
`K`, and with `G` holomorphic for `J` at every point `p` of its source such that `β = 1` near
`p.1`. -/
theorem exists_partialDiffeomorph_adaptedNormalBlend_of_holomorphicOn [CompleteSpace V]
    [CompleteSpace W] {n : WithTop ℕ∞} (hn : 1 ≤ n) {U : Set V} {Ω S : Set W}
    {t : Set (V × V)} {K : Set V}
    (hU : IsOpen U) (hΩ : IsOpen Ω) (hS : IsOpen S) (ht : IsOpen t)
    (hρ : ContDiffOn 𝕜 (n + 1) ρ U) (hJ : ContDiffOn 𝕜 n J Ω) (hρΩ : MapsTo ρ U Ω)
    (hΦ : ContDiffOn 𝕜 n Φ t)
    (hΦhol : ∀ p ∈ t, ∀ v w, fderiv 𝕜 Φ p (-w, v) = J (Φ p) (fderiv 𝕜 Φ p (v, w)))
    (hβ : ContDiffOn 𝕜 n β U)
    (hK : IsCompact K) (hKU : K ⊆ U) (hρK : InjOn ρ K) (hρS : MapsTo ρ K S)
    (hsq : ∀ x ∈ K, ∀ v, J (ρ x) (J (ρ x) v) = -v)
    (hinj : ∀ x ∈ K, Function.Injective (fderiv 𝕜 ρ x))
    (htr : ∀ x ∈ K, TauCeti.IsMaximalTotallyReal (J (ρ x)).toLinearMap (fderiv 𝕜 ρ x).range)
    (hΦK : ∀ x ∈ K, x ∈ tsupport β → (x, 0) ∈ t ∧ Φ (x, 0) = ρ x ∧
      HasFDerivAt Φ ((fderiv 𝕜 ρ x).coprod ((J (ρ x)).comp (fderiv 𝕜 ρ x))) (x, 0)) :
    ∃ e : PartialDiffeomorph 𝓘(𝕜, V × V) 𝓘(𝕜, W) (V × V) W n,
      ⇑e = adaptedNormalBlend ρ J Φ β ∧ K ×ˢ {0} ⊆ e.source ∧ e.source ⊆ U ×ˢ univ ∧
      e.target ⊆ S ∧
      (∀ x ∈ K, e (x, 0) = ρ x ∧
        ∀ v w, fderiv 𝕜 e (x, 0) (-w, v) = J (ρ x) (fderiv 𝕜 e (x, 0) (v, w))) ∧
      ∀ p ∈ e.source, (∀ᶠ x in 𝓝 p.1, β x = 1) →
        ∀ v w, fderiv 𝕜 e p (-w, v) = J (e p) (fderiv 𝕜 e p (v, w)) := by
  set G := adaptedNormalBlend ρ J Φ β
  -- the points where the blend only involves `Φ` where `Φ` is smooth
  set s₀ : Set (V × V) := (U ×ˢ univ) ∩ ((tsupport β)ᶜ ×ˢ univ ∪ t)
  have hs₀ : IsOpen s₀ :=
    (hU.prod isOpen_univ).inter (((isClosed_tsupport β).isOpen_compl.prod isOpen_univ).union ht)
  have hβt : ∀ p ∈ s₀, p ∉ t → p.1 ∉ tsupport β := by
    rintro p ⟨-, (⟨hp, -⟩ | hp)⟩ hpt
    exacts [hp, absurd hp hpt]
  have hGc : ContinuousOn G s₀ :=
    (contDiffOn_adaptedNormalBlend hU hs₀ inter_subset_left ht hρ hJ hρΩ hΦ hβ
      hβt).continuousOn
  set s := s₀ ∩ G ⁻¹' S
  have hs : IsOpen s := hGc.isOpen_inter_preimage hs₀ hS
  have hreal : ∀ x ∈ K, G (x, 0) = ρ x := fun x hx ↦
    adaptedNormalBlend_zero fun h ↦ (hΦK x hx (subset_tsupport _ h)).2.1
  have hKs : K ×ˢ {0} ⊆ s := by
    rintro ⟨x, y⟩ ⟨hx, rfl : y = 0⟩
    refine ⟨⟨mk_mem_prod (hKU hx) (mem_univ _), ?_⟩, ?_⟩
    · by_cases hxβ : x ∈ tsupport β
      · exact Or.inr (hΦK x hx hxβ).1
      · exact Or.inl (mk_mem_prod hxβ (mem_univ _))
    · simpa only [mem_preimage, hreal x hx] using hρS hx
  obtain ⟨e, he, hKe, hes⟩ := exists_partialDiffeomorph_adaptedNormalBlend hn hU hΩ hs
    (inter_subset_left.trans inter_subset_left) ht hρ hJ hρΩ hΦ hβ
    (fun p hp ↦ hβt p hp.1) hK hKs hρK hsq hinj htr fun x hx hxβ ↦ (hΦK x hx hxβ).2
  refine ⟨e, he, hKe, hes.trans (inter_subset_left.trans inter_subset_left), ?_, fun x hx ↦ ?_,
    fun p hp hpβ v w ↦ ?_⟩
  · rw [← e.image_source_eq_target]
    rintro _ ⟨p, hp, rfl⟩
    rw [he]
    exact (hes hp).2
  · have hxU := hU.mem_nhds (hKU hx)
    have hρx : ContDiffAt 𝕜 1 ρ x := (hρ.contDiffAt hxU).of_le (hn.trans le_self_add)
    have hJx : ContinuousAt J (ρ x) := hJ.continuousOn.continuousAt (hΩ.mem_nhds (hρΩ (hKU hx)))
    have hn0 : n ≠ 0 := by rintro rfl; exact absurd hn (by simp)
    rw [he]
    exact ⟨hreal x hx, fderiv_adaptedNormalBlend_zero_intertwines hρx hJx
      ((hβ.contDiffAt hxU).differentiableAt hn0) (fun hxβ ↦ (hΦK x hx hxβ).2) (hsq x hx)⟩
  · -- where `β = 1` near `p.1` the blend is `Φ` near `p`, and `p ∈ t`
    have hGΦ : adaptedNormalBlend ρ J Φ β =ᶠ[𝓝 p] Φ :=
      (continuousAt_fst.eventually hpβ).mono fun q hq ↦ adaptedNormalBlend_of_eq_one hq
    have hpt : p ∈ t := by
      obtain ⟨-, (⟨hp', -⟩ | hp')⟩ := (hes hp).1
      · exact absurd (TauCeti.preimage_one_subset_tsupport β hpβ.self_of_nhds) hp'
      · exact hp'
    rw [he, hGΦ.fderiv_eq, hGΦ.eq_of_nhds]
    exact hΦhol p hpt v w

end Chart

section ProductModel

variable {ι W : Type*} [Finite ι] [NormedAddCommGroup W] [NormedSpace ℝ W]
  {J : W → W →L[ℝ] W} {Φ₁ : (ι → ℂ) → W}

/-- Read on the product model `(ι → ℝ) × (ι → ℝ)` through `(x, y) ↦ x + I • y`
(`Complex.piEquivRealProdCLM`), a map `Φ₁ : (ι → ℂ) → W` whose derivative at `x + I • y` carries
multiplication by `I` to `J (Φ₁ (x + I • y))` has at `(x, y)` a derivative that carries
`(v, w) ↦ (-w, v)` to the same endomorphism. Together with `ContDiffOn.comp_continuousLinearMap`
for smoothness and `Complex.piEquivRealProdCLM_symm_mk_zero` for the values at `(x, 0)`, this
is what `SymplecticGeometry.hasFDerivAt_coprod_fderiv_of_intertwines` and
`SymplecticGeometry.exists_partialDiffeomorph_adaptedNormalBlend_of_holomorphicOn` ask of a
holomorphic map on `ι → ℂ`. -/
theorem fderiv_comp_piEquivRealProdCLM_symm_intertwines (p : (ι → ℝ) × (ι → ℝ))
    (h : ∀ u, fderiv ℝ Φ₁ ((Complex.piEquivRealProdCLM ι).symm p) (Complex.I • u) =
      J (Φ₁ ((Complex.piEquivRealProdCLM ι).symm p))
        (fderiv ℝ Φ₁ ((Complex.piEquivRealProdCLM ι).symm p) u))
    (v w : ι → ℝ) :
    fderiv ℝ (Φ₁ ∘ (Complex.piEquivRealProdCLM ι).symm) p (-w, v) =
      J ((Φ₁ ∘ (Complex.piEquivRealProdCLM ι).symm) p)
        (fderiv ℝ (Φ₁ ∘ (Complex.piEquivRealProdCLM ι).symm) p (v, w)) := by
  have := Fintype.ofFinite ι
  rw [ContinuousLinearEquiv.comp_right_fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    Complex.piEquivRealProdCLM_symm_neg_swap, Function.comp_apply]
  exact h _

end ProductModel

end SymplecticGeometry

end
