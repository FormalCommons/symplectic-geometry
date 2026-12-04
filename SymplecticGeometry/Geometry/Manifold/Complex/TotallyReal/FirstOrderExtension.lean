/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.Calculus.AdaptedChart
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Injective
import SymplecticGeometry.Analysis.Calculus.FDeriv.LineMap
import TauCeti.Analysis.Calculus.ContDiff.Cutoff
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic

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
is holomorphic where `β = 1`.

## Main declarations

* `SymplecticGeometry.adaptedNormalBlend`: the blend of the adapted normal extension with `Φ`.
* `SymplecticGeometry.hasFDerivAt_adaptedNormalBlend_zero`: its derivative at real points.
* `SymplecticGeometry.isInvertible_fderiv_adaptedNormalBlend_zero_iff`: that derivative is
  invertible exactly at maximal totally real points.
* `SymplecticGeometry.exists_partialDiffeomorph_adaptedNormalBlend`: the blend is a partial
  diffeomorphism on an open neighbourhood, inside a given open set, of a compact set of real
  points on which `ρ` is injective.

The last step follows `TauCeti.exists_adaptedChart`, which inverts the adapted normal extension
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

/-- At a real point where `β` vanishes or `Φ` takes the value `ρ x`, the blend is `ρ x`. -/
theorem adaptedNormalBlend_zero {x : V} (h : β x = 0 ∨ Φ (x, 0) = ρ x) :
    adaptedNormalBlend ρ J Φ β (x, 0) = ρ x := by
  rcases h with h | h
  · rw [adaptedNormalBlend_of_eq_zero h, TauCeti.adaptedNormalExtension_zero]
  · simp [adaptedNormalBlend_apply, h]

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
  rw [(hasFDerivAt_adaptedNormalBlend_zero hρ hJ hβ hΦ).fderiv,
    ← TauCeti.fderiv_adaptedNormalExtension_zero hρ hJ]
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
    refine adaptedNormalBlend_zero ?_
    by_cases hxβ : x ∈ tsupport β
    · exact Or.inr (hΦK x hx hxβ).1
    · exact Or.inl (image_eq_zero_of_notMem_tsupport hxβ)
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

end Chart

end SymplecticGeometry

end
