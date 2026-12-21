/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Basic
public import TauCeti.Geometry.Manifold.Morse.PseudoGradient.Gradient
public import TauCeti.Geometry.Manifold.Morse.Stable.Transversality
import SymplecticGeometry.Dynamics.Flow.Stable

/-!
# Morse–Smale negative gradients

Let `M` be a compact boundaryless manifold modelled on a finite-dimensional space `E`, `g` a smooth
Riemannian metric on `M` and `f` a smooth function. This file states the Morse–Smale condition for
the negative gradient flow `SymplecticGeometry.negGradientFlow` of `f`, for any metric.

Tau Ceti states the Morse–Smale condition (`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale`) for an
adapted pseudo-gradient, which near each critical point is the linear field of a Morse chart. The
negative gradient of `f` is in general not one; it is one when the metric is Euclidean in a
Morse chart at each critical point (`TauCeti.isAdaptedPseudoGradient_neg_mgradient`). The
predicate here asks the same transversality of the flow of `-∇f` and assumes no such adaptedness.

## Main declarations

* `SymplecticGeometry.IsMorseSmaleGradient g f`: `f` is smooth, and for all critical points `a`
  and `b` of `f`, at each point `y` of the unstable set of `a` and the stable set of `b` for the
  flow of `-∇f`, the spans of the tangent cones of these two sets span the tangent space at `y`.
* `TauCeti.IsAdaptedPseudoGradient.isMorseSmaleGradient_iff`: for any proof `hX` that `-∇f` is an
  adapted pseudo-gradient, such as the one that `TauCeti.isAdaptedPseudoGradient_neg_mgradient`
  gives when `g` is Euclidean in a Morse chart at each critical point of `f`, the predicate is Tau
  Ceti's Morse–Smale condition `hX.IsMorseSmale`.
* `SymplecticGeometry.IsMorseSmaleGradient.of_manifoldMorseIndex_eq_zero_or_eq_finrank`: for such a
  metric, a Morse function whose critical points all have index `0` or `dim M` satisfies the
  predicate, by Tau Ceti's
  `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.of_manifoldMorseIndex_eq_zero_or_eq_finrank`.
* `SymplecticGeometry.isMorseSmaleGradient_smul_iff`: the predicate is unchanged when `f` is
  multiplied by a positive constant, since the flow is then the time change
  `Flow.timeChange` by that constant (`SymplecticGeometry.negGradientFlow_smul`).

## References

* [M. Audin and M. Damian, *Morse Theory and Floer Homology*][AudinDamian2014], Chapter 2 (the
  Smale condition for pseudo-gradient fields, and gradients for metrics adapted to Morse charts).
-/

public section

open Bundle Filter Set Topology TauCeti TauCeti.Manifold
open scoped ContDiff Manifold

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x))
  {f : M → ℝ}

/-- **The negative gradient flow of `f` is Morse–Smale** for the metric `g`: `f` is smooth, and
for all critical points `a` and `b` of `f` and each point `y` of the unstable set of `a` and of
the stable set of `b` for the flow of `-∇f`, the spans of the tangent cones of these two sets at
`y` together are the whole tangent space at `y`. This is the condition of Tau Ceti's
`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale` for the flow of `-∇f`, which need not be an
adapted pseudo-gradient.

Milestone: *The Morse–Smale condition for a gradient flow* (`GXJRG`, `39DVX@1`), as the
conjunction `IsMorse 𝓘(ℝ, E) f ∧ IsMorseSmaleGradient g f`. -/
def IsMorseSmaleGradient (f : M → ℝ) : Prop :=
  ∃ hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f,
    ∀ ⦃a b y : M⦄, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f a = 0 → mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f b = 0 →
      y ∈ (negGradientFlow g (hf.of_le (by simp))).unstableSet a ∩
        (negGradientFlow g (hf.of_le (by simp))).stableSet b →
      Submodule.span ℝ
          (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g (hf.of_le (by simp))).unstableSet a) y) ⊔
        Submodule.span ℝ
          (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g (hf.of_le (by simp))).stableSet b) y) = ⊤

/-- The defining property of `IsMorseSmaleGradient`. -/
theorem isMorseSmaleGradient_def :
    IsMorseSmaleGradient g f ↔ ∃ hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f,
      ∀ ⦃a b y : M⦄, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f a = 0 → mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f b = 0 →
        y ∈ (negGradientFlow g (hf.of_le (by simp))).unstableSet a ∩
          (negGradientFlow g (hf.of_le (by simp))).stableSet b →
        Submodule.span ℝ
            (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g (hf.of_le (by simp))).unstableSet a) y) ⊔
          Submodule.span ℝ
            (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g (hf.of_le (by simp))).stableSet b) y) = ⊤ :=
  (Iff.rfl)

variable {g}

/-- A function whose negative gradient is Morse–Smale is smooth. -/
theorem IsMorseSmaleGradient.contMDiff (h : IsMorseSmaleGradient g f) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f :=
  ((isMorseSmaleGradient_def g).1 h).1

/-- For a smooth function `f`, the Morse–Smale condition of its negative gradient is the
transversality of the unstable and stable sets of its critical points for the flow of `-∇f`; the
flow may be given by any proof `hf₂` that `f` is `C²`. -/
theorem isMorseSmaleGradient_iff (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f)
    (hf₂ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) :
    IsMorseSmaleGradient g f ↔
      ∀ ⦃a b y : M⦄, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f a = 0 → mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f b = 0 →
        y ∈ (negGradientFlow g hf₂).unstableSet a ∩ (negGradientFlow g hf₂).stableSet b →
        Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf₂).unstableSet a) y) ⊔
          Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf₂).stableSet b) y) = ⊤ :=
  by rw [isMorseSmaleGradient_def]; exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hf, h⟩⟩

/-- **The pointwise elimination rule for `IsMorseSmaleGradient`.** At a point `y` of the unstable
set of a critical point `a` and of the stable set of a critical point `b`, the tangent cones of the
two sets span the tangent space. -/
theorem IsMorseSmaleGradient.span_mtangentConeAt_sup_eq_top (h : IsMorseSmaleGradient g f)
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {a b y : M} (ha : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f a = 0)
    (hb : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f b = 0)
    (hy : y ∈ (negGradientFlow g hf).unstableSet a ∩ (negGradientFlow g hf).stableSet b) :
    Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet a) y) ⊔
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).stableSet b) y) = ⊤ :=
  (isMorseSmaleGradient_iff h.contMDiff hf).1 h ha hb hy

/-! ### Comparison with Tau Ceti's Morse–Smale condition -/

/-- **The Morse–Smale condition for adapted negative gradients.** If `-∇f` is an adapted
pseudo-gradient of the smooth function `f` for the metric `g`, as
`TauCeti.isAdaptedPseudoGradient_neg_mgradient` gives when `g` is Euclidean in a Morse chart at
each critical point, then the negative gradient of `f` is Morse–Smale exactly when it is so as an
adapted pseudo-gradient. -/
theorem _root_.TauCeti.IsAdaptedPseudoGradient.isMorseSmaleGradient_iff
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ∀ hX : IsAdaptedPseudoGradient f (fun y ↦ -mgradient 𝓘(ℝ, E) f y),
      IsMorseSmaleGradient g f ↔ hX.IsMorseSmale := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  intro hX
  have hf₂ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f := hf.of_le (by simp)
  rw [SymplecticGeometry.isMorseSmaleGradient_iff hf hf₂, ← hX.flow_eq_negGradientFlow hf₂]
  exact ⟨IsAdaptedPseudoGradient.IsMorseSmale.of_forall,
    fun h _ _ _ _ _ hy ↦ h.span_mtangentConeAt_sup_eq_top hy⟩

/-- **Extremal indices give Morse–Smale negative gradients.** If the metric `g` is Euclidean in a
Morse chart at each critical point of the Morse function `f`, and each critical point has index
`0` or `dim M`, then the negative gradient of `f` is Morse–Smale, by Tau Ceti's sufficient
condition for adapted pseudo-gradients
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.of_manifoldMorseIndex_eq_zero_or_eq_finrank`). -/
theorem IsMorseSmaleGradient.of_manifoldMorseIndex_eq_zero_or_eq_finrank
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f) (hmorse : IsMorse 𝓘(ℝ, E) f)
    (hφ : letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      ∀ x, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x = 0 → ∃ φ : MorseChart E f x, φ.IsEuclidean)
    (hind : ∀ x, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x = 0 →
      manifoldMorseIndex 𝓘(ℝ, E) f x = 0 ∨
        manifoldMorseIndex 𝓘(ℝ, E) f x = Module.finrank ℝ E) :
    IsMorseSmaleGradient g f :=
  letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  ((isAdaptedPseudoGradient_neg_mgradient hf hφ).isMorseSmaleGradient_iff hf).2
    (IsAdaptedPseudoGradient.IsMorseSmale.of_manifoldMorseIndex_eq_zero_or_eq_finrank hmorse hind)

/-! ### Rescaling the function -/

/-- **The Morse–Smale condition is invariant under positive rescaling of the function.** For
`c > 0`, the negative gradient of `c • f` is Morse–Smale exactly when that of `f` is. -/
theorem isMorseSmaleGradient_smul_iff {c : ℝ} (hc : 0 < c) :
    IsMorseSmaleGradient g (c • f) ↔ IsMorseSmaleGradient g f := by
  have hsmul {n : WithTop ℕ∞} {f' : M → ℝ} (h : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) n f') (a : ℝ) :
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) n (a • f') :=
    by rw [Pi.smul_def]; exact (contDiff_const_smul a).contMDiff.comp h
  have key (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f) :
      IsMorseSmaleGradient g (c • f) ↔ IsMorseSmaleGradient g f := by
    have hf₂ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f := hf.of_le (by simp)
    have hcrit (x : M) :
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ) (c • f) x = 0 ↔ mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x = 0 := by
      rw [← mvfderiv_eq_zero_iff, ← mvfderiv_eq_zero_iff, mvfderiv_const_smul_field,
        smul_eq_zero, or_iff_right hc.ne']
    simp only [isMorseSmaleGradient_iff hf hf₂, isMorseSmaleGradient_iff (hsmul hf c) (hsmul hf₂ c),
      hcrit, negGradientFlow_smul hf₂ (hsmul hf₂ c), Flow.stableSet_timeChange _ hc,
      Flow.unstableSet_timeChange _ hc]
  refine ⟨fun h ↦ (key ?_).1 h, fun h ↦ (key h.contMDiff).2 h⟩
  simpa only [smul_smul, inv_mul_cancel₀ hc.ne', one_smul] using hsmul h.contMDiff c⁻¹

end SymplecticGeometry

end
