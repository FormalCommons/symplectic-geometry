/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.Calculus.AdaptedChart
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Injective
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic

/-!
# Blending the adapted normal extension with a map that agrees with it to first order

Let `ρ : V → W` be a parametrization and `J : W → W →L[𝕜] W` a field of endomorphisms.
Tau Ceti's `TauCeti.adaptedNormalExtension ρ J` is the map `E (x, y) = ρ x + J (ρ x) (Dρ x y)`
on the product model `V × V`, in which `V × {0}` plays the part of the real points and
`(v, w) ↦ (-w, v)` that of multiplication by `i`. This file blends `E` with a second map `Φ`
by a cut-off `β` of the base coordinate,
`adaptedNormalBlend ρ J Φ β (x, y) = E (x, y) + β x • (Φ (x, y) - E (x, y))`.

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

* `HasFDerivAt.add_smul_sub_of_eq`: a blend `f + β • (g - f)` of two maps that agree to first
  order at a point has there their common derivative.
* `SymplecticGeometry.adaptedNormalBlend`: the blend of the adapted normal extension with `Φ`.
* `SymplecticGeometry.hasFDerivAt_adaptedNormalBlend_zero`: its derivative at real points.
* `SymplecticGeometry.isInvertible_fderiv_adaptedNormalBlend_zero`: that derivative is
  invertible at maximal totally real points.
* `SymplecticGeometry.exists_partialDiffeomorph_adaptedNormalBlend`: the blend is a partial
  diffeomorphism on an open neighbourhood of a compact set of real points on which `ρ` is
  injective.

The last step follows `TauCeti.exists_adaptedChart`, which inverts the adapted normal extension
near one point, and the proof of `SymplecticGeometry.exists_isOpen_injOn_bijective_mfderiv` in
`SymplecticGeometry.Geometry.Manifold.Complex.TotallyReal.HolomorphicChart`, which passes from
one point to a compact set by `Set.InjOn.exists_isOpen_superset_isLocalDiffeomorphOn`.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  proof of Proposition 8.12.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Exercise B.4.10.
-/

public noncomputable section

open Set Filter
open scoped Topology ContDiff Manifold

section Blend

variable {𝕜 X W : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup W] [NormedSpace 𝕜 W] {f g : X → W} {β : X → 𝕜} {D : X →L[𝕜] W} {a : X}

/-- If `f` and `g` have the same value and the same derivative `D` at `a`, then the blend
`f + β • (g - f)` has derivative `D` at `a`, for any `β` differentiable at `a`. -/
theorem HasFDerivAt.add_smul_sub_of_eq (hf : HasFDerivAt f D a) (hg : HasFDerivAt g D a)
    (hfg : f a = g a) (hβ : DifferentiableAt 𝕜 β a) :
    HasFDerivAt (fun x ↦ f x + β x • (g x - f x)) D a := by
  have h0 : HasFDerivAt (fun x ↦ g x - f x) (0 : X →L[𝕜] W) a :=
    (hg.sub hf).congr_fderiv (sub_self D)
  refine (hf.add (hβ.hasFDerivAt.smul h0)).congr_fderiv ?_
  simp [hfg]

/-- If `β` vanishes near `a`, the blend `f + β • (g - f)` has at `a` the derivative of `f`,
whatever `g` is. -/
theorem HasFDerivAt.add_smul_sub_of_eventuallyEq_zero (hf : HasFDerivAt f D a)
    (hβ : β =ᶠ[𝓝 a] 0) : HasFDerivAt (fun x ↦ f x + β x • (g x - f x)) D a :=
  hf.congr_of_eventuallyEq (hβ.mono fun x hx ↦ by simp [hx])

/-- The blend `f + β • (g - f)` is `C^n` on an open set `s` on which `f` and `β` are, if `g` is
`C^n` on an open set `t` and `β` vanishes near each point of `s` outside `t`. -/
theorem ContDiffOn.add_smul_sub {n : WithTop ℕ∞} {s t : Set X} (hs : IsOpen s) (ht : IsOpen t)
    (hf : ContDiffOn 𝕜 n f s) (hg : ContDiffOn 𝕜 n g t) (hβ : ContDiffOn 𝕜 n β s)
    (hβt : ∀ x ∈ s, x ∉ t → β =ᶠ[𝓝 x] 0) :
    ContDiffOn 𝕜 n (fun x ↦ f x + β x • (g x - f x)) s := by
  intro x hx
  refine ContDiffAt.contDiffWithinAt ?_
  have hfx := hf.contDiffAt (hs.mem_nhds hx)
  by_cases hxt : x ∈ t
  · have hgx := hg.contDiffAt (ht.mem_nhds hxt)
    exact hfx.add ((hβ.contDiffAt (hs.mem_nhds hx)).smul (hgx.sub hfx))
  · exact hfx.congr_of_eventuallyEq ((hβt x hx hxt).mono fun y hy ↦ by simp [hy])

end Blend

namespace SymplecticGeometry

section Field

variable {𝕜 V W : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  [NormedAddCommGroup W] [NormedSpace 𝕜 W] {ρ : V → W} {J : W → W →L[𝕜] W} {Φ : V × V → W}
  {β : V → 𝕜}

/-- The blend of the adapted normal extension `E = TauCeti.adaptedNormalExtension ρ J` with a
map `Φ` by a function `β` of the base coordinate: `(x, y) ↦ E (x, y) + β x • (Φ (x, y) - E (x, y))`.
-/
def adaptedNormalBlend (ρ : V → W) (J : W → W →L[𝕜] W) (Φ : V × V → W) (β : V → 𝕜) :
    V × V → W :=
  fun p ↦ TauCeti.adaptedNormalExtension ρ J p +
    β p.1 • (Φ p - TauCeti.adaptedNormalExtension ρ J p)

theorem adaptedNormalBlend_def (ρ : V → W) (J : W → W →L[𝕜] W) (Φ : V × V → W) (β : V → 𝕜) :
    adaptedNormalBlend ρ J Φ β = fun p ↦ TauCeti.adaptedNormalExtension ρ J p +
      β p.1 • (Φ p - TauCeti.adaptedNormalExtension ρ J p) := (rfl)

theorem adaptedNormalBlend_apply (p : V × V) :
    adaptedNormalBlend ρ J Φ β p = TauCeti.adaptedNormalExtension ρ J p +
      β p.1 • (Φ p - TauCeti.adaptedNormalExtension ρ J p) := (rfl)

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
    refine hE.add_smul_sub_of_eq (β := fun p : V × V ↦ β p.1) hΦd ?_
      (hβ.comp (x, 0) differentiableAt_fst)
    rw [TauCeti.adaptedNormalExtension_zero, hΦx]
  · have h0 : β =ᶠ[𝓝 x] 0 := (notMem_tsupport_iff_eventuallyEq).1 hx
    exact hE.add_smul_sub_of_eventuallyEq_zero (β := fun p : V × V ↦ β p.1)
      (h0.comp_tendsto continuousAt_fst)

/-- The blend is `C^n` on `U ×ˢ univ` if `ρ` is `C^(n+1)` on the open `U`, `J` is `C^n` on a set
containing `ρ '' U`, `β` is `C^n` on `U`, and `Φ` is `C^n` on an open `t` containing the points
of `U ×ˢ univ` over the support of `β`. -/
theorem contDiffOn_adaptedNormalBlend {n : WithTop ℕ∞} {U : Set V} {Ω : Set W}
    {t : Set (V × V)} (hU : IsOpen U) (ht : IsOpen t) (hρ : ContDiffOn 𝕜 (n + 1) ρ U)
    (hJ : ContDiffOn 𝕜 n J Ω) (hρΩ : MapsTo ρ U Ω) (hΦ : ContDiffOn 𝕜 n Φ t)
    (hβ : ContDiffOn 𝕜 n β U) (hβt : ∀ p ∈ U ×ˢ univ, p ∉ t → p.1 ∉ tsupport β) :
    ContDiffOn 𝕜 n (adaptedNormalBlend ρ J Φ β) (U ×ˢ univ) := by
  rw [adaptedNormalBlend_def]
  refine ContDiffOn.add_smul_sub (β := fun p : V × V ↦ β p.1) (hU.prod isOpen_univ) ht
    (TauCeti.contDiffOn_adaptedNormalExtension hU hρ hJ hρΩ) hΦ
    (hβ.comp contDiffOn_fst fun p hp ↦ hp.1) fun p hp hpt ↦ ?_
  exact ((notMem_tsupport_iff_eventuallyEq).1 (hβt p hp hpt)).comp_tendsto continuousAt_fst

/-- Between complete spaces, the derivative of the blend at a real point `x` is invertible if
`Dρ x` is injective with image maximal totally real for `J (ρ x)`, `J (ρ x) ^ 2 = -1`, and `Φ`
agrees with the adapted normal extension to first order at `x` when `x` lies in the support of
`β`. -/
theorem isInvertible_fderiv_adaptedNormalBlend_zero [CompleteSpace V] [CompleteSpace W] {x : V}
    (hρ : ContDiffAt 𝕜 1 ρ x) (hJ : ContinuousAt J (ρ x)) (hβ : DifferentiableAt 𝕜 β x)
    (hΦ : x ∈ tsupport β → Φ (x, 0) = ρ x ∧
      HasFDerivAt Φ ((fderiv 𝕜 ρ x).coprod ((J (ρ x)).comp (fderiv 𝕜 ρ x))) (x, 0))
    (hsq : ∀ v, J (ρ x) (J (ρ x) v) = -v) (hinj : Function.Injective (fderiv 𝕜 ρ x))
    (htr : TauCeti.IsMaximalTotallyReal (J (ρ x)).toLinearMap (fderiv 𝕜 ρ x).range) :
    (fderiv 𝕜 (adaptedNormalBlend ρ J Φ β) (x, 0)).IsInvertible := by
  rw [(hasFDerivAt_adaptedNormalBlend_zero hρ hJ hβ hΦ).fderiv,
    ← TauCeti.fderiv_adaptedNormalExtension_zero hρ hJ]
  exact (TauCeti.isInvertible_fderiv_adaptedNormalExtension_zero_iff hρ hJ hsq hinj).2 htr

end Field

section Chart

variable {𝕜 V W : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  [NormedAddCommGroup W] [NormedSpace 𝕜 W] {ρ : V → W} {J : W → W →L[𝕜] W} {Φ : V × V → W}
  {β : V → 𝕜}

/-- **The blend is a chart near a compact set of real points.** Let `ρ` be `C^(n+1)` on an open
`U`, `J` be `C^n` on an open `Ω ⊇ ρ '' U`, `β` be `C^n` on `U`, and `Φ` be `C^n` on an open `t`
containing the points of `U ×ˢ univ` over the support of `β`, with `1 ≤ n`. Let `K ⊆ U` be compact,
`ρ` injective on `K`, and at each `x ∈ K` let `Dρ x` be injective with image maximal totally real
for `J (ρ x)`, `J (ρ x) ^ 2 = -1`, and `Φ` agree with the adapted normal extension to first order
at `(x, 0)` if `x` lies in the support of `β`. Then the blend restricts to a `C^n` partial
diffeomorphism from an open subset of `U ×ˢ univ` containing `K ×ˢ {0}` onto an open set. -/
theorem exists_partialDiffeomorph_adaptedNormalBlend [CompleteSpace V] [CompleteSpace W]
    {n : WithTop ℕ∞} (hn : 1 ≤ n) {U : Set V} {Ω : Set W} {t : Set (V × V)} {K : Set V}
    (hU : IsOpen U) (hΩ : IsOpen Ω) (ht : IsOpen t) (hρ : ContDiffOn 𝕜 (n + 1) ρ U)
    (hJ : ContDiffOn 𝕜 n J Ω) (hρΩ : MapsTo ρ U Ω) (hΦ : ContDiffOn 𝕜 n Φ t)
    (hβ : ContDiffOn 𝕜 n β U) (hβt : ∀ p ∈ U ×ˢ univ, p ∉ t → p.1 ∉ tsupport β)
    (hK : IsCompact K) (hKU : K ⊆ U) (hρK : InjOn ρ K)
    (hsq : ∀ x ∈ K, ∀ v, J (ρ x) (J (ρ x) v) = -v)
    (hinj : ∀ x ∈ K, Function.Injective (fderiv 𝕜 ρ x))
    (htr : ∀ x ∈ K, TauCeti.IsMaximalTotallyReal (J (ρ x)).toLinearMap (fderiv 𝕜 ρ x).range)
    (hΦK : ∀ x ∈ K, x ∈ tsupport β → Φ (x, 0) = ρ x ∧
      HasFDerivAt Φ ((fderiv 𝕜 ρ x).coprod ((J (ρ x)).comp (fderiv 𝕜 ρ x))) (x, 0)) :
    ∃ e : PartialDiffeomorph 𝓘(𝕜, V × V) 𝓘(𝕜, W) (V × V) W n,
      ⇑e = adaptedNormalBlend ρ J Φ β ∧ K ×ˢ {0} ⊆ e.source ∧ e.source ⊆ U ×ˢ univ := by
  have hs : IsOpen (U ×ˢ (univ : Set V)) := hU.prod isOpen_univ
  have hG := contDiffOn_adaptedNormalBlend hU ht hρ hJ hρΩ hΦ hβ hβt
  have hn0 : n ≠ 0 := by rintro rfl; exact absurd hn (by simp)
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
    have hxU := hU.mem_nhds (hKU hx)
    have hρx : ContDiffAt 𝕜 1 ρ x := ((hρ.contDiffAt hxU).of_le (hn.trans le_self_add))
    have hJx : ContinuousAt J (ρ x) :=
      hJ.continuousOn.continuousAt (hΩ.mem_nhds (hρΩ (hKU hx)))
    obtain ⟨e, he⟩ := isInvertible_fderiv_adaptedNormalBlend_zero hρx hJx
      ((hβ.contDiffAt hxU).differentiableAt hn0) (hΦK x hx) (hsq x hx) (hinj x hx) (htr x hx)
    exact TauCeti.isLocalDiffeomorphAt_of_fderiv_eq hG hs ⟨hKU hx, mem_univ _⟩ hn he
  obtain ⟨O, hOo, hKO, hinjO, hlocO⟩ :=
    Set.InjOn.exists_isOpen_superset_isLocalDiffeomorphOn hinjK
      (hK.prod isCompact_singleton) hloc
  have hlocO' : IsLocalDiffeomorphOn 𝓘(𝕜, V × V) 𝓘(𝕜, W) n (adaptedNormalBlend ρ J Φ β)
      (O ∩ U ×ˢ univ) := fun p ↦ hlocO ⟨p, p.property.1⟩
  refine ⟨hlocO'.partialDiffeomorphOfInjOn (hOo.inter hs) (hinjO.mono inter_subset_left),
    IsLocalDiffeomorphOn.coe_partialDiffeomorphOfInjOn _ _ _, ?_, ?_⟩ <;>
    rw [IsLocalDiffeomorphOn.partialDiffeomorphOfInjOn_source]
  · exact fun p hp ↦ ⟨hKO hp, hKU hp.1, mem_univ _⟩
  · exact inter_subset_right

end Chart

end SymplecticGeometry

end
