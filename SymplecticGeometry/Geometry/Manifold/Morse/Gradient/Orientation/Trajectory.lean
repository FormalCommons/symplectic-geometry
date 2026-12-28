/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Orientation.Stable
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Orientation.Unstable
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.MorseSmale
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.StableManifold
public import SymplecticGeometry.LinearAlgebra.Quotient.Basic
public import TauCeti.LinearAlgebra.Orientation.ShortExact
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Transversality
import TauCeti.LinearAlgebra.Orientation.Basic
import TauCeti.LinearAlgebra.Quotient.Basic

/-!
# Orientations of the transverse intersections of unstable and stable manifolds

Let `M` be a compact boundaryless manifold modelled on a finite-dimensional real space `E`, `g` a
smooth Riemannian metric on `M`, and `f` a `C²` function whose negative gradient for `g` is
Morse–Smale (`SymplecticGeometry.IsMorseSmaleGradient`). Let `p` and `q` be nondegenerate critical
points of `f`, with orientations `op` of `unstableTangent g hf p` and `oq` of
`unstableTangent g hf q`, and let `z` be a point of `W^u(p) ∩ W^s(q)`, where `W^u` and `W^s` are
the unstable and stable sets of the negative gradient flow. Tangent spaces of subsets of `M` are
spans of tangent cones, as in `SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Transversality`.

Since the tangent space of `W^u(p) ∩ W^s(q)` at `z` is `T_z W^u(p) ∩ T_z W^s(q)`
(`SymplecticGeometry.IsMorseSmaleGradient.span_mtangentConeAt_unstableSet_inter_stableSet`) and
`T_z W^u(p) + T_z W^s(q) = T_z M` by transversality, the sequence

`0 → T_z(W^u(p) ∩ W^s(q)) → T_z W^u(p) → T_z M ⧸ T_z W^s(q) → 0`

of the inclusion and the quotient map is short exact. The orientation of `T_z W^u(p)` that `op`
induces (`SymplecticGeometry.unstableSetOrientation`) and the coorientation of `W^s(q)` that `oq`
induces (`SymplecticGeometry.stableCoorientation`) then orient `T_z(W^u(p) ∩ W^s(q))`, subspace
first (`Orientation.shortExactLeft`). In dimensions, `ind p = k + ind q` with `k` the dimension
of the intersection.

## Main definitions

* `SymplecticGeometry.IsMorseSmaleGradient.unstableSetInterStableSetOrientation`: the orientation
  of the tangent space of `W^u(p) ∩ W^s(q)` at `z`.

## Main results

In the namespace `SymplecticGeometry.IsMorseSmaleGradient`:

* `exact_inclusion_mkQ_comp_subtype_unstableSet_inter_stableSet`,
  `surjective_mkQ_comp_subtype_unstableSet`: the sequence above is short exact;
* `shortExact_unstableSetInterStableSetOrientation`,
  `unstableSetInterStableSetOrientation_eq_iff`: the orientation is the unique one which, followed
  by the coorientation of `W^s(q)`, induces the orientation of `W^u(p)`;
* `unstableSetInterStableSetOrientation_eq_orientation_iff`: its positive bases;
* `unstableSetInterStableSetOrientation_neg_left`,
  `unstableSetInterStableSetOrientation_neg_right`: it reverses with `op` and with `oq`;
* `orientationMap_unstableSetInterStableSetOrientation`: the derivative of the negative gradient
  flow at time `t` carries the orientation at `z` to the orientation at the image of `z`.

## Implementation notes

The construction, and the order of the factors, follow Tau Ceti's
`TauCeti.IsAdaptedPseudoGradient.trajectorySpaceOrientation`
(`TauCeti.Geometry.Manifold.Morse.Boundary.TrajectoryOrientation`), which orients the kernel of a
comparison map read in Morse charts, for an adapted pseudo-gradient. The characterization by
positive bases adapts the proof of
`TauCeti.IsAdaptedPseudoGradient.trajectorySpaceOrientation_eq_orientation_iff`, and the
reversal lemmas those of `TauCeti.IsAdaptedPseudoGradient.trajectorySpaceOrientation_neg_left`
and `TauCeti.IsAdaptedPseudoGradient.trajectorySpaceOrientation_neg_right`. Here the sequence is
that of the tangent spaces themselves, and the flow direction is not split off: the intersection
`W^u(p) ∩ W^s(q)` is oriented, not its level slices.

## References

* [J. Weber, *The Morse–Witten complex via dynamical systems*, Expo. Math. 24 (2006),
  127–159][Weber2006], §3.4 (orientations of the connecting manifolds).
* [M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*][Hutchings2002], 2002, §2.3 (orientations of the spaces of
  trajectories).
-/

public section

open Bundle Set TauCeti TauCeti.Manifold
open scoped ContDiff Manifold

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)}
  {f : M → ℝ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {p q z : M}

/-- The tangent space of `W^u(p) ∩ W^s(q)` at `z` lies in that of `W^u(p)`. -/
theorem span_mtangentConeAt_unstableSet_inter_stableSet_le_unstableSet :
    Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
        ((negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q) z) ≤
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet p) z) :=
  Submodule.span_mono (mtangentConeAt_mono inter_subset_left z)

namespace IsMorseSmaleGradient

variable (h : IsMorseSmaleGradient g f)
  (hp : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p)
  (hq : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f q)

include h hp hq

/-- **The sequence of a transverse intersection is exact in the middle.** A tangent vector of
`W^u(p)` at a point `z` of `W^u(p) ∩ W^s(q)` vanishes in the quotient of `T_z M` by the tangent
space of `W^s(q)` exactly when it is tangent to `W^u(p) ∩ W^s(q)`. -/
theorem exact_inclusion_mkQ_comp_subtype_unstableSet_inter_stableSet
    (hz : z ∈ (negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q) :
    Function.Exact (Submodule.inclusion
        (span_mtangentConeAt_unstableSet_inter_stableSet_le_unstableSet hf (q := q) (z := z)))
      ((Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).stableSet q) z)).mkQ ∘ₗ
        (Submodule.span ℝ
          (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet p) z)).subtype) :=
  Submodule.exact_inclusion_mkQ_comp_subtype _
    (h.span_mtangentConeAt_unstableSet_inter_stableSet hf hp hq hz).symm

omit hp hq in
/-- **The tangent space of an unstable set maps onto the normal space of a stable set.** At a
point `z` of `W^u(p) ∩ W^s(q)`, for critical points `p` and `q`, every class of the quotient of
`T_z M` by the tangent space of `W^s(q)` has a representative tangent to `W^u(p)`, by
transversality. -/
theorem surjective_mkQ_comp_subtype_unstableSet (hp : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f p = 0)
    (hq : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f q = 0)
    (hz : z ∈ (negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q) :
    Function.Surjective
      ((Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).stableSet q) z)).mkQ ∘ₗ
        (Submodule.span ℝ
          (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet p) z)).subtype) :=
  Submodule.surjective_mkQ_comp_comp_subtype_of_map_sup_eq_top (d := LinearMap.id)
    (by simpa using h.span_mtangentConeAt_sup_eq_top hf hp hq hz)

/-- The tangent space of `W^u(p) ∩ W^s(q)` has dimension `k` when `ind p = k + ind q`. -/
theorem finrank_span_mtangentConeAt_unstableSet_inter_stableSet {k : ℕ}
    (hk : manifoldMorseIndex 𝓘(ℝ, E) f p = k + manifoldMorseIndex 𝓘(ℝ, E) f q)
    (hz : z ∈ (negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q) :
    Module.finrank ℝ (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
      ((negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q) z)) = k := by
  have := h.finrank_span_mtangentConeAt_unstableSet_inter_stableSet_add_manifoldMorseIndex hf hp hq
    hz
  omega

variable (op : Orientation ℝ (unstableTangent g hf p) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f p)))
  (oq : Orientation ℝ (unstableTangent g hf q) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f q))) {k : ℕ}
  (hk : manifoldMorseIndex 𝓘(ℝ, E) f p = k + manifoldMorseIndex 𝓘(ℝ, E) f q)

/-- **The orientation of `W^u(p) ∩ W^s(q)`.** Let the negative gradient of `f` be Morse–Smale,
`p` and `q` nondegenerate critical points with `ind p = k + ind q`, and `op`, `oq` orientations
of their unstable tangent spaces. At a point `z` of `W^u(p) ∩ W^s(q)`, this is the orientation of
the tangent space of `W^u(p) ∩ W^s(q)` induced, subspace first, through the short exact sequence
`0 → T_z(W^u(p) ∩ W^s(q)) → T_z W^u(p) → T_z M ⧸ T_z W^s(q) → 0` by the orientation
`unstableSetOrientation g hf hp op` of `T_z W^u(p)` and the coorientation
`stableCoorientation g hf hq oq` of `W^s(q)`. -/
noncomputable def unstableSetInterStableSetOrientation
    (hz : z ∈ (negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q) :
    Orientation ℝ (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
      ((negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q) z)) (Fin k) :=
  Orientation.shortExactLeft (Submodule.inclusion_injective _)
    (h.exact_inclusion_mkQ_comp_subtype_unstableSet_inter_stableSet hf hp hq hz)
    (h.surjective_mkQ_comp_subtype_unstableSet hf
      (mem_criticalPoints_iff_mfderiv_eq_zero.1 hp.mem_criticalPoints)
      (mem_criticalPoints_iff_mfderiv_eq_zero.1 hq.mem_criticalPoints) hz)
    (h.finrank_span_mtangentConeAt_unstableSet_inter_stableSet hf hp hq hk hz)
    (finrank_quotient_span_mtangentConeAt_stableSet_negGradientFlow g hf hq hz.2)
    (Orientation.reindex ℝ _ (finCongr hk) (unstableSetOrientation g hf hp op hz.1))
    (stableCoorientation g hf hq oq hz.2)

/-- The defining formula of
`SymplecticGeometry.IsMorseSmaleGradient.unstableSetInterStableSetOrientation`. -/
theorem unstableSetInterStableSetOrientation_def
    (hz : z ∈ (negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q) :
    h.unstableSetInterStableSetOrientation hf hp hq op oq hk hz =
      Orientation.shortExactLeft (Submodule.inclusion_injective _)
        (h.exact_inclusion_mkQ_comp_subtype_unstableSet_inter_stableSet hf hp hq hz)
        (h.surjective_mkQ_comp_subtype_unstableSet hf
          (mem_criticalPoints_iff_mfderiv_eq_zero.1 hp.mem_criticalPoints)
          (mem_criticalPoints_iff_mfderiv_eq_zero.1 hq.mem_criticalPoints) hz)
        (h.finrank_span_mtangentConeAt_unstableSet_inter_stableSet hf hp hq hk hz)
        (finrank_quotient_span_mtangentConeAt_stableSet_negGradientFlow g hf hq hz.2)
        (Orientation.reindex ℝ _ (finCongr hk) (unstableSetOrientation g hf hp op hz.1))
        (stableCoorientation g hf hq oq hz.2) :=
  (rfl)

/-- The orientation of `W^u(p) ∩ W^s(q)`, followed by the coorientation of `W^s(q)`, induces the
orientation of `W^u(p)` through the short exact sequence of the intersection. -/
@[simp]
theorem shortExact_unstableSetInterStableSetOrientation
    (hz : z ∈ (negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q) :
    Orientation.shortExact (Submodule.inclusion_injective _)
        (h.exact_inclusion_mkQ_comp_subtype_unstableSet_inter_stableSet hf hp hq hz)
        (h.surjective_mkQ_comp_subtype_unstableSet hf
          (mem_criticalPoints_iff_mfderiv_eq_zero.1 hp.mem_criticalPoints)
          (mem_criticalPoints_iff_mfderiv_eq_zero.1 hq.mem_criticalPoints) hz)
        (h.unstableSetInterStableSetOrientation hf hp hq op oq hk hz)
        (stableCoorientation g hf hq oq hz.2)
        (h.finrank_span_mtangentConeAt_unstableSet_inter_stableSet hf hp hq hk hz)
        (finrank_quotient_span_mtangentConeAt_stableSet_negGradientFlow g hf hq hz.2) =
      Orientation.reindex ℝ _ (finCongr hk) (unstableSetOrientation g hf hp op hz.1) :=
  Orientation.shortExact_shortExactLeft _ _ _ _ _ _ _

/-- **The characterization of the orientation of `W^u(p) ∩ W^s(q)`**: it is the unique
orientation of the tangent space of the intersection which, followed by the coorientation of
`W^s(q)`, induces the orientation of `W^u(p)`. -/
theorem unstableSetInterStableSetOrientation_eq_iff
    (hz : z ∈ (negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q)
    (o : Orientation ℝ (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
      ((negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q) z)) (Fin k)) :
    h.unstableSetInterStableSetOrientation hf hp hq op oq hk hz = o ↔
      Orientation.shortExact (Submodule.inclusion_injective _)
          (h.exact_inclusion_mkQ_comp_subtype_unstableSet_inter_stableSet hf hp hq hz)
          (h.surjective_mkQ_comp_subtype_unstableSet hf
            (mem_criticalPoints_iff_mfderiv_eq_zero.1 hp.mem_criticalPoints)
            (mem_criticalPoints_iff_mfderiv_eq_zero.1 hq.mem_criticalPoints) hz)
          o (stableCoorientation g hf hq oq hz.2)
          (h.finrank_span_mtangentConeAt_unstableSet_inter_stableSet hf hp hq hk hz)
          (finrank_quotient_span_mtangentConeAt_stableSet_negGradientFlow g hf hq hz.2) =
        Orientation.reindex ℝ _ (finCongr hk) (unstableSetOrientation g hf hp op hz.1) :=
  Orientation.shortExactLeft_eq_iff _ _ _ _ _ _ _ _

/-- **The positive bases of `W^u(p) ∩ W^s(q)`.** Let `b` be a basis of the tangent space of the
intersection at `z`, `e` a basis of the normal space of `W^s(q)` at `z` that is positive for the
coorientation, and `B` a basis of the tangent space of `W^u(p)` at `z` made of `b` followed by
lifts of `e`. Then `b` is positive for the orientation of the intersection exactly when `B` is
positive for the orientation of `W^u(p)`. -/
theorem unstableSetInterStableSetOrientation_eq_orientation_iff
    (hz : z ∈ (negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q)
    (b : Module.Basis (Fin k) ℝ (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
      ((negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q) z)))
    (e : Module.Basis (Fin (manifoldMorseIndex 𝓘(ℝ, E) f q)) ℝ (TangentSpace 𝓘(ℝ, E) z ⧸
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).stableSet q) z)))
    (he : e.orientation = stableCoorientation g hf hq oq hz.2)
    (B : Module.Basis (Fin (k + manifoldMorseIndex 𝓘(ℝ, E) f q)) ℝ
      (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet p) z)))
    (hB₁ : ∀ i, B (Fin.castAdd _ i) =
      Submodule.inclusion (span_mtangentConeAt_unstableSet_inter_stableSet_le_unstableSet hf) (b i))
    (hB₂ : ∀ j, Submodule.Quotient.mk
      (p := Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).stableSet q) z))
      ↑(B (Fin.natAdd k j)) = e j) :
    h.unstableSetInterStableSetOrientation hf hp hq op oq hk hz = b.orientation ↔
      B.orientation =
        Orientation.reindex ℝ _ (finCongr hk) (unstableSetOrientation g hf hp op hz.1) := by
  rw [unstableSetInterStableSetOrientation_eq_iff, ← he,
    Orientation.shortExact_basis_orientation _ _ _ _ _ b e B hB₁ hB₂]

/-- **Reversing the orientation at `p` reverses the orientation of `W^u(p) ∩ W^s(q)`.** -/
@[simp]
theorem unstableSetInterStableSetOrientation_neg_left
    (hz : z ∈ (negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q) :
    h.unstableSetInterStableSetOrientation hf hp hq (-op) oq hk hz =
      -h.unstableSetInterStableSetOrientation hf hp hq op oq hk hz := by
  rw [unstableSetInterStableSetOrientation_def, unstableSetInterStableSetOrientation_def,
    unstableSetOrientation_neg, Orientation.reindex_neg, Orientation.shortExactLeft_neg_left]

/-- **Reversing the orientation at `q` reverses the orientation of `W^u(p) ∩ W^s(q)`.** -/
@[simp]
theorem unstableSetInterStableSetOrientation_neg_right
    (hz : z ∈ (negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q) :
    h.unstableSetInterStableSetOrientation hf hp hq op (-oq) hk hz =
      -h.unstableSetInterStableSetOrientation hf hp hq op oq hk hz := by
  rw [unstableSetInterStableSetOrientation_def, unstableSetInterStableSetOrientation_def,
    stableCoorientation_neg, Orientation.shortExactLeft_neg_right]

/-- **The flow carries the orientation of `W^u(p) ∩ W^s(q)` along its orbits.** The derivative of
the time-`t` map of the negative gradient flow at `z`, as an isomorphism between the tangent spaces
of the invariant set `W^u(p) ∩ W^s(q)` at `z` and at its image (`Flow.spanMTangentConeAtEquiv`),
carries the orientation at `z` to the orientation at the image. -/
theorem orientationMap_unstableSetInterStableSetOrientation
    (hz : z ∈ (negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q)
    (t : ℝ) :
    Orientation.map (Fin k) (Flow.spanMTangentConeAtEquiv
        (contMDiff_negGradientFlow_apply g hf (n := 1) le_rfl hf) (by simp)
        (Flow.isInvariant_unstableSet_inter_stableSet _ p q) t z)
      (h.unstableSetInterStableSetOrientation hf hp hq op oq hk hz) =
      h.unstableSetInterStableSetOrientation hf hp hq op oq hk
        (Flow.isInvariant_unstableSet_inter_stableSet _ p q t hz) := by
  have hzt := Flow.isInvariant_unstableSet_inter_stableSet _ p q t hz
  have hp0 := mem_criticalPoints_iff_mfderiv_eq_zero.1 hp.mem_criticalPoints
  have hq0 := mem_criticalPoints_iff_mfderiv_eq_zero.1 hq.mem_criticalPoints
  set eU := Flow.spanMTangentConeAtEquiv
    (contMDiff_negGradientFlow_apply g hf (n := 1) le_rfl hf) (by simp)
    (Flow.isInvariant_unstableSet_inter_stableSet _ p q) t z
  set eV := unstableSetTangentEquiv g hf p t z
  set eW := Flow.mfderivQuotientEquiv _ (contMDiff_negGradientFlow_apply g hf le_rfl hf)
    one_ne_zero (Flow.isInvariant_stableSet _ q) t rfl
  have h₁ : Submodule.inclusion
        (span_mtangentConeAt_unstableSet_inter_stableSet_le_unstableSet hf) ∘ₗ eU.toLinearMap =
      eV.toLinearMap ∘ₗ Submodule.inclusion
        (span_mtangentConeAt_unstableSet_inter_stableSet_le_unstableSet hf) := by
    refine LinearMap.ext fun v ↦ Subtype.ext ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.coe_toLinearMap, Submodule.coe_inclusion, Flow.spanMTangentConeAtEquiv_apply,
      unstableSetTangentEquiv_apply, Submodule.coe_inclusion]
  have h₂ : ((Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).stableSet q)
          (negGradientFlow g hf t z))).mkQ ∘ₗ (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
          ((negGradientFlow g hf).unstableSet p) (negGradientFlow g hf t z))).subtype) ∘ₗ
        eV.toLinearMap =
      eW.toLinearMap ∘ₗ
        ((Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).stableSet q) z)).mkQ ∘ₗ
          (Submodule.span ℝ
            (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet p) z)).subtype) := by
    refine LinearMap.ext fun v ↦ ?_
    simp only [LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply,
      Submodule.subtype_apply, Submodule.mkQ_apply, eV, unstableSetTangentEquiv_apply]
    exact (Flow.mfderivQuotientEquiv_mk _ _ _ t rfl _).symm
  rw [eq_comm, unstableSetInterStableSetOrientation_def, Orientation.shortExactLeft_eq_iff,
    ← stableCoorientation_negGradientFlow g hf hq oq hz.2 t,
    ← orientationMap_unstableSetTangentEquiv_unstableSetOrientation g hf hp op hz.1 t,
    ← Orientation.map_reindex,
    ← Orientation.map_shortExact (Submodule.inclusion_injective _)
      (h.exact_inclusion_mkQ_comp_subtype_unstableSet_inter_stableSet hf hp hq hz)
      (h.surjective_mkQ_comp_subtype_unstableSet hf hp0 hq0 hz)
      (h.finrank_span_mtangentConeAt_unstableSet_inter_stableSet hf hp hq hk hz)
      (finrank_quotient_span_mtangentConeAt_stableSet_negGradientFlow g hf hq hz.2)
      (Submodule.inclusion_injective _)
      (h.exact_inclusion_mkQ_comp_subtype_unstableSet_inter_stableSet hf hp hq hzt)
      (h.surjective_mkQ_comp_subtype_unstableSet hf hp0 hq0 hzt) eU eV eW h₁ h₂,
    shortExact_unstableSetInterStableSetOrientation]

end IsMorseSmaleGradient

end SymplecticGeometry

end
