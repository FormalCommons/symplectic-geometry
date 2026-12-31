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
public import TauCeti.LinearAlgebra.Orientation.LinearMapSign
public import TauCeti.LinearAlgebra.Orientation.ShortExact
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Transversality
import SymplecticGeometry.LinearAlgebra.LinearMap.Exact
import SymplecticGeometry.LinearAlgebra.Orientation.LinearMapSign
import TauCeti.LinearAlgebra.Orientation.Basic
import TauCeti.LinearAlgebra.Quotient.Basic
import TauCeti.LinearAlgebra.Ray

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

## Level slices

Now let `p ≠ q`, with `ind p = k + 1 + ind q`, and let `z` lie on the level slice
`Σ = W^u(p) ∩ W^s(q) ∩ f ⁻¹' {c}`, the space of unparametrized trajectories from `p` to `q`. Its
tangent space at `z` is that of `W^u(p) ∩ W^s(q)` cut by `ker df_z`
(`SymplecticGeometry.IsMorseSmaleGradient.span_mtangentConeAt_unstableSet_inter_stableSet_level`).
The comparison map `C : T_z W^u(p) → ℝ × T_z M ⧸ T_z W^s(q)`, `v ↦ (-df_z v, [v])`
(`SymplecticGeometry.negGradientTrajectoryComparison`), is onto: its second component is onto by
transversality, and the velocity `-∇f z`, tangent to `W^u(p) ∩ W^s(q)`, is sent to
`(‖∇f z‖², 0)`. Its kernel is `T_z Σ`, so the sequence

`0 → T_z Σ → T_z W^u(p) → ℝ × T_z M ⧸ T_z W^s(q) → 0`

is short exact, and the orientation of `T_z W^u(p)`, with the standard orientation of `ℝ`
followed by the coorientation of `W^s(q)`, orients `T_z Σ`, subspace first. This is the convention
`T W^u(p) = T Σ ⊕ ℝ (-∇f) ⊕ ν W^s(q)`: a basis of `T_z Σ` is positive when it is followed to a
positive basis of `T_z W^u(p)` by a positive multiple of `-∇f z` and lifts of a positive basis of
the normal space. Splitting off the flow direction in the same order recovers the orientation of
`W^u(p) ∩ W^s(q)`: a positive basis of `T_z Σ` followed by `-∇f z` is a positive basis of
`T_z(W^u(p) ∩ W^s(q))` (Tau Ceti's `Orientation.shortExact_shortExact`, for the tower
`T_z Σ ⊆ T_z(W^u(p) ∩ W^s(q)) ⊆ T_z W^u(p)`), with no sign.

The line `ℝ` is read through `-df_z`, that is, along the flow, as `weberSign` of
`design/morse-cochains.md` reads it. Tau Ceti's
`TauCeti.IsAdaptedPseudoGradient.trajectorySpaceOrientation` reads it through `df`. The two
comparison maps differ by the reflection `(t, w) ↦ (-t, w)` of the target, which reverses its
product orientation; so, for the same orientations of the unstable tangent space and of the
normal space, the two readings give opposite orientations of `T_z Σ`, in every dimension `k`: they
differ by the sign `-1`.

When `k = 0` the tangent space of `Σ` is zero, the comparison map is an isomorphism, and the
orientation of `T_z Σ` is a sign: it is the positive orientation of the zero space exactly when
the comparison map has `Orientation.linearMapSign` equal to `1`, and its negative exactly when
that sign is `-1`.

## Main definitions

* `SymplecticGeometry.IsMorseSmaleGradient.unstableSetInterStableSetOrientation`: the orientation
  of the tangent space of `W^u(p) ∩ W^s(q)` at `z`.
* `SymplecticGeometry.negGradientTrajectoryComparison`: the comparison map `v ↦ (-df_z v, [v])`.
* `SymplecticGeometry.IsMorseSmaleGradient.unstableSetInterStableSetLevelOrientation`: the
  orientation of the tangent space of the level slice `W^u(p) ∩ W^s(q) ∩ f ⁻¹' {c}` at `z`.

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
* `orientation_map_unstableSetInterStableSetOrientation`: the derivative of the negative gradient
  flow at time `t` carries the orientation at `z` to the orientation at the image of `z`;
* `exact_inclusion_negGradientTrajectoryComparison`,
  `surjective_negGradientTrajectoryComparison`: the sequence of a
  level slice is short exact;
* `bijective_negGradientTrajectoryComparison`: when `ind p = ind q + 1`, the comparison map is an
  isomorphism;
* `shortExact_unstableSetInterStableSetLevelOrientation`,
  `unstableSetInterStableSetLevelOrientation_eq_iff`,
  `unstableSetInterStableSetLevelOrientation_eq_orientation_iff`: the orientation of a level slice,
  and its positive bases;
* `shortExact_unstableSetInterStableSetLevelOrientation_eq`,
  `unstableSetInterStableSetOrientation_eq_orientation_iff_level`: the orientation of
  `W^u(p) ∩ W^s(q)` is that of the level slice followed by the flow direction;
* `exists_basis_coe_eq_snoc_and_orientation_eq_of_level`: a positive basis of a level slice,
  followed by a vector along which `f` decreases, is a positive basis of `W^u(p) ∩ W^s(q)`;
* `unstableSetInterStableSetLevelOrientation_neg_left`,
  `unstableSetInterStableSetLevelOrientation_neg_right`: it reverses with `op` and with `oq`;
* `unstableSetInterStableSetLevelOrientation_units_smul_left`,
  `unstableSetInterStableSetLevelOrientation_units_smul_right`: scaling `op` or `oq` by a unit
  scales it by the same unit;
* `unstableSetInterStableSetLevelOrientation_eq_positiveOrientation_iff`,
  `unstableSetInterStableSetLevelOrientation_eq_neg_positiveOrientation_iff`: when
  `ind p = 0 + 1 + ind q`, the orientation of a level slice is the sign of the comparison map.

## Implementation notes

The construction, and the order of the factors, follow Tau Ceti's
`TauCeti.IsAdaptedPseudoGradient.trajectorySpaceOrientation`
(`TauCeti.Geometry.Manifold.Morse.Boundary.TrajectoryOrientation`), which orients the kernel of a
comparison map read in Morse charts, for an adapted pseudo-gradient. The characterizations by
positive bases adapt the proof of
`TauCeti.IsAdaptedPseudoGradient.trajectorySpaceOrientation_eq_orientation_iff`, and the
reversal lemmas those of `TauCeti.IsAdaptedPseudoGradient.trajectorySpaceOrientation_neg_left`
and `TauCeti.IsAdaptedPseudoGradient.trajectorySpaceOrientation_neg_right`. The proof of
`SymplecticGeometry.IsMorseSmaleGradient.bijective_negGradientTrajectoryComparison` adapts that of
`TauCeti.IsAdaptedPseudoGradient.bijective_trajectoryComparison`
(`TauCeti.Geometry.Manifold.Morse.Boundary.Sign`). Here the sequences
are those of the tangent spaces themselves, and the line of the flow is read through `-df_z`, as
said above.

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

/-- The tangent space of the level slice `W^u(p) ∩ W^s(q) ∩ f ⁻¹' {c}` at `z` lies in that of
`W^u(p) ∩ W^s(q)`. -/
theorem span_mtangentConeAt_unstableSet_inter_stableSet_level_le {c : ℝ} :
    Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
        ((negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q ∩
          f ⁻¹' {c}) z) ≤
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
        ((negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q) z) :=
  Submodule.span_mono (mtangentConeAt_mono inter_subset_left z)

/-- The tangent space of the level slice `W^u(p) ∩ W^s(q) ∩ f ⁻¹' {c}` at `z` lies in that of
`W^u(p)`. -/
theorem span_mtangentConeAt_unstableSet_inter_stableSet_level_le_unstableSet {c : ℝ} :
    Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
        ((negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q ∩
          f ⁻¹' {c}) z) ≤
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet p) z) :=
  (span_mtangentConeAt_unstableSet_inter_stableSet_level_le hf).trans
    (span_mtangentConeAt_unstableSet_inter_stableSet_le_unstableSet hf)

variable (g) in
/-- **The comparison map along a trajectory.** At a point `z` of `M`, the linear map
`v ↦ (-df_z v, [v])` from the tangent space of `W^u(p)` at `z` to `ℝ` times the quotient of
`T_z M` by the tangent space of `W^s(q)` at `z`. Its first component reads the flow direction
through `-df_z`, on which the velocity `-∇f z` of the negative gradient flow is positive. -/
noncomputable def negGradientTrajectoryComparison (p q z : M) :
    Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet p) z) →ₗ[ℝ]
      ℝ × (TangentSpace 𝓘(ℝ, E) z ⧸
        Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).stableSet q) z)) :=
  (-((mvfderiv 𝓘(ℝ, E) f z : E →L[ℝ] ℝ).toLinearMap ∘ₗ
      (Submodule.span ℝ
        (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet p) z)).subtype)).prod
    ((Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).stableSet q) z)).mkQ ∘ₗ
      (Submodule.span ℝ
        (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet p) z)).subtype)

/-- The defining formula of `SymplecticGeometry.negGradientTrajectoryComparison`. -/
theorem negGradientTrajectoryComparison_def (p q z : M) :
    negGradientTrajectoryComparison g hf p q z =
      (-((mvfderiv 𝓘(ℝ, E) f z : E →L[ℝ] ℝ).toLinearMap ∘ₗ
          (Submodule.span ℝ
            (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet p) z)).subtype)).prod
        ((Submodule.span ℝ
            (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).stableSet q) z)).mkQ ∘ₗ
          (Submodule.span ℝ
            (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet p) z)).subtype) :=
  (rfl)

/-- The comparison map sends `v` to `(-df_z v, [v])`. -/
@[simp]
theorem negGradientTrajectoryComparison_apply (p q z : M)
    (v : Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet p) z)) :
    negGradientTrajectoryComparison g hf p q z v =
      (-mvfderiv 𝓘(ℝ, E) f z v.val, Submodule.Quotient.mk
        (p := Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).stableSet q) z))
        v.val) := by
  -- `mvfderiv` and the factor `ℝ` of the product carry instances of `Module ℝ ℝ` that agree only
  -- up to unfolding, so `LinearMap.comp_apply` does not fire on the first component.
  rfl

/-- The first component of the comparison map is `v ↦ -df_z v`. -/
@[simp]
theorem fst_comp_negGradientTrajectoryComparison (p q z : M) :
    LinearMap.fst ℝ ℝ _ ∘ₗ negGradientTrajectoryComparison g hf p q z =
      -((mvfderiv 𝓘(ℝ, E) f z : E →L[ℝ] ℝ).toLinearMap ∘ₗ
        (Submodule.span ℝ
          (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet p) z)).subtype) :=
  LinearMap.fst_comp_prod _ _

/-- On vectors tangent to `W^u(p) ∩ W^s(q)` at `z`, the first component of the comparison map is
`u ↦ -df_z u`. -/
theorem fst_negGradientTrajectoryComparison_comp_inclusion_apply
    (u : Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
      ((negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q) z)) :
    ((LinearMap.fst ℝ ℝ _ ∘ₗ negGradientTrajectoryComparison g hf p q z) ∘ₗ
        Submodule.inclusion (span_mtangentConeAt_unstableSet_inter_stableSet_le_unstableSet hf))
        u =
      -mvfderiv 𝓘(ℝ, E) f z (u : E) := by
  rw [LinearMap.comp_apply, LinearMap.comp_apply, negGradientTrajectoryComparison_apply,
    LinearMap.fst_apply, Submodule.coe_inclusion]

/-- The second component of the comparison map is the quotient map `v ↦ [v]`. -/
@[simp]
theorem snd_comp_negGradientTrajectoryComparison (p q z : M) :
    LinearMap.snd ℝ ℝ _ ∘ₗ negGradientTrajectoryComparison g hf p q z =
      (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).stableSet q) z)).mkQ ∘ₗ
        (Submodule.span ℝ
          (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet p) z)).subtype :=
  LinearMap.snd_comp_prod _ _

variable (g) in
/-- **The quotient component of the comparison map commutes with the flow.** Composing the map
`v ↦ [v]` at the image of `z` under the time-`t` negative gradient flow with the derivative of the
flow on the tangent spaces of `W^u(p)` (`unstableSetTangentEquiv`) gives the map `v ↦ [v]` at `z`
followed by the derivative of the flow on the quotients by the tangent spaces of `W^s(q)`
(`Flow.mfderivQuotientEquiv`). -/
theorem mkQ_comp_subtype_unstableSet_comp_unstableSetTangentEquiv (t : ℝ) :
    ((Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).stableSet q)
          (negGradientFlow g hf t z))).mkQ ∘ₗ (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
          ((negGradientFlow g hf).unstableSet p) (negGradientFlow g hf t z))).subtype) ∘ₗ
        (unstableSetTangentEquiv g hf p t z).toLinearMap =
      (Flow.mfderivQuotientEquiv _ (contMDiff_negGradientFlow_apply g hf le_rfl hf)
          one_ne_zero (Flow.isInvariant_stableSet _ q) t rfl).toLinearMap ∘ₗ
        ((Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).stableSet q) z)).mkQ ∘ₗ
          (Submodule.span ℝ
            (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet p) z)).subtype) := by
  refine LinearMap.ext fun v ↦ ?_
  simp only [LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply,
    Submodule.subtype_apply, Submodule.mkQ_apply, unstableSetTangentEquiv_apply]
  exact (Flow.mfderivQuotientEquiv_mk _ _ _ t rfl _).symm

/-- The comparison map is the pairing of its first component, `v ↦ -df_z v`, with the quotient
map. -/
theorem negGradientTrajectoryComparison_eq_prod (p q z : M) :
    negGradientTrajectoryComparison g hf p q z =
      (LinearMap.fst ℝ ℝ _ ∘ₗ negGradientTrajectoryComparison g hf p q z).prod
        ((Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).stableSet q) z)).mkQ ∘ₗ
          (Submodule.span ℝ
            (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet p) z)).subtype) := by
  rw [← snd_comp_negGradientTrajectoryComparison, ← LinearMap.prod_comp]
  exact (LinearMap.id_comp _).symm.trans (congrArg (· ∘ₗ _) LinearMap.prod_fst_snd.symm)

/-- **The flow direction of `W^u(p) ∩ W^s(q)`.** At a point `z` of `W^u(p) ∩ W^s(q)`, for
`p ≠ q`, the first component `v ↦ -df_z v` of the comparison map, restricted to vectors tangent
to `W^u(p) ∩ W^s(q)`, is onto `ℝ`, since it is positive on the velocity `-∇f z`. -/
theorem surjective_fst_negGradientTrajectoryComparison_comp_inclusion (hpq : p ≠ q)
    (hz : z ∈ (negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q) :
    Function.Surjective ((LinearMap.fst ℝ ℝ _ ∘ₗ negGradientTrajectoryComparison g hf p q z) ∘ₗ
      Submodule.inclusion
        (span_mtangentConeAt_unstableSet_inter_stableSet_le_unstableSet hf (q := q))) := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  have hv := neg_mgradient_mem_span_mtangentConeAt_unstableSet_inter_stableSet g hf hz
  have h0 : ‖mgradient 𝓘(ℝ, E) f z‖ ≠ 0 :=
    norm_ne_zero_iff.2
      (mgradient_ne_zero_of_mem_unstableSet_inter_stableSet_negGradientFlow g hf hpq hz)
  intro t
  refine ⟨(t / ‖mgradient 𝓘(ℝ, E) f z‖ ^ 2) • ⟨_, hv⟩, ?_⟩
  simp only [LinearMap.coe_comp, Function.comp_apply, map_smul, LinearMap.fst_apply,
    negGradientTrajectoryComparison_apply, Submodule.coe_inclusion, mvfderiv_apply_neg_mgradient,
    neg_neg, smul_eq_mul]
  field_simp

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] in
/-- Points whose Morse indices differ are distinct: if `ind p = k + 1 + ind q`, then `p ≠ q`. -/
theorem ne_of_manifoldMorseIndex_eq_add_one_add {k : ℕ}
    (hk : manifoldMorseIndex 𝓘(ℝ, E) f p = k + 1 + manifoldMorseIndex 𝓘(ℝ, E) f q) : p ≠ q := by
  rintro rfl
  omega

variable (g) in
/-- The target `ℝ × T_z M ⧸ T_z W^s(q)` of the comparison map at a point `z` of `W^s(q)`, for a
nondegenerate critical point `q`, has dimension `1 + ind q`. -/
theorem finrank_prod_quotient_span_mtangentConeAt_stableSet
    (hq : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f q)
    (hz : z ∈ (negGradientFlow g hf).stableSet q) :
    Module.finrank ℝ (ℝ × (TangentSpace 𝓘(ℝ, E) z ⧸
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).stableSet q) z))) =
      1 + manifoldMorseIndex 𝓘(ℝ, E) f q := by
  rw [Module.finrank_prod, Module.finrank_self,
    finrank_quotient_span_mtangentConeAt_stableSet_negGradientFlow g hf hq hz]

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
theorem orientation_map_unstableSetInterStableSetOrientation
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
  have h₂ :=
    mkQ_comp_subtype_unstableSet_comp_unstableSetTangentEquiv (p := p) (q := q) (z := z) g hf t
  rw [eq_comm, unstableSetInterStableSetOrientation_def, Orientation.shortExactLeft_eq_iff,
    ← stableCoorientation_negGradientFlow g hf hq oq hz.2 t,
    ← orientation_map_unstableSetTangentEquiv_unstableSetOrientation g hf hp op hz.1 t,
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

/-! ### The level slices -/

omit hp hq in
/-- **The comparison map is onto.** At a point `z` of `W^u(p) ∩ W^s(q)`, for distinct critical
points `p` and `q`, the comparison map `v ↦ (-df_z v, [v])` is onto `ℝ × T_z M ⧸ T_z W^s(q)`:
the tangent space of `W^u(p)` maps onto the quotient by transversality, and the velocity
`-∇f z`, tangent to `W^u(p) ∩ W^s(q)`, adds the direction of `ℝ`. -/
theorem surjective_negGradientTrajectoryComparison (hp : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f p = 0)
    (hq : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f q = 0) (hpq : p ≠ q)
    (hz : z ∈ (negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q) :
    Function.Surjective (negGradientTrajectoryComparison g hf p q z) := by
  rw [negGradientTrajectoryComparison_eq_prod]
  refine LinearMap.surjective_prod_of_comp_eq_zero
    (f := Submodule.inclusion
      (span_mtangentConeAt_unstableSet_inter_stableSet_le_unstableSet hf (q := q)))
    (LinearMap.ext fun v ↦ ?_)
    (surjective_fst_negGradientTrajectoryComparison_comp_inclusion hf hpq hz)
    (h.surjective_mkQ_comp_subtype_unstableSet hf hp hq hz)
  simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype,
    Submodule.coe_inclusion, Submodule.mkQ_apply, LinearMap.zero_apply,
    Submodule.Quotient.mk_eq_zero]
  exact Submodule.span_mono (mtangentConeAt_mono inter_subset_right z) v.property

/-- **In index difference one, the comparison map is an isomorphism.** At a point `z` of
`W^u(p) ∩ W^s(q)`, for nondegenerate critical points with `ind p = ind q + 1`, the comparison map
`v ↦ (-df_z v, [v])` is onto, between spaces of the same dimension `ind p`. -/
theorem bijective_negGradientTrajectoryComparison
    (hpq : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q + 1)
    (hz : z ∈ (negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q) :
    Function.Bijective (negGradientTrajectoryComparison g hf p q z) := by
  have hs := h.surjective_negGradientTrajectoryComparison hf
    (mem_criticalPoints_iff_mfderiv_eq_zero.1 hp.mem_criticalPoints)
    (mem_criticalPoints_iff_mfderiv_eq_zero.1 hq.mem_criticalPoints)
    (by rintro rfl; omega) hz
  refine ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).2 hs, hs⟩
  rw [finrank_span_mtangentConeAt_unstableSet_negGradientFlow g hf hp hz.1,
    finrank_prod_quotient_span_mtangentConeAt_stableSet g hf hq hz.2]
  omega

/-- **The sequence of a level slice is exact in the middle.** At a point `z` of the level slice
`W^u(p) ∩ W^s(q) ∩ f ⁻¹' {c}`, for `p ≠ q`, a tangent vector of `W^u(p)` lies in the kernel of the
comparison map exactly when it is tangent to the level slice. -/
theorem exact_inclusion_negGradientTrajectoryComparison (hpq : p ≠ q) {c : ℝ}
    (hz : z ∈ (negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q ∩
      f ⁻¹' {c}) :
    Function.Exact (Submodule.inclusion
        (span_mtangentConeAt_unstableSet_inter_stableSet_level_le_unstableSet hf (q := q) (c := c)))
      (negGradientTrajectoryComparison g hf p q z) := by
  have hL := h.span_mtangentConeAt_unstableSet_inter_stableSet_level hf hp hq hpq hz
  rw [h.span_mtangentConeAt_unstableSet_inter_stableSet hf hp hq hz.1] at hL
  -- The comparison map is the restriction of `v ↦ (-df_z v, [v])`, whose kernel is
  -- `ker df_z ⊓ T_z W^s(q)`.
  have hG : negGradientTrajectoryComparison g hf p q z =
      ((-(mvfderiv 𝓘(ℝ, E) f z : E →L[ℝ] ℝ).toLinearMap).prod
        (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).stableSet q) z)).mkQ) ∘ₗ
      (Submodule.span ℝ
        (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet p) z)).subtype := by
    -- The two sides agree by `LinearMap.prod_comp` and `LinearMap.neg_comp`, which do not
    -- rewrite here: the spans are submodules of `E`, while the quotient is one of `T_z M`.
    rw [negGradientTrajectoryComparison_def]
    rfl
  rw [hG]
  refine LinearMap.exact_inclusion_comp_subtype _ _ ?_
  refine (congrArg (_ ⊓ ·) ((LinearMap.ker_prod _ _).trans
    (congrArg₂ (· ⊓ ·) (LinearMap.ker_neg _) (Submodule.ker_mkQ _)))).trans ?_
  exact ((inf_left_comm _ _ _).trans (inf_comm _ _)).trans hL.symm

/-- **The level slice cuts the flow direction out of `W^u(p) ∩ W^s(q)`.** At a point `z` of the
level slice `W^u(p) ∩ W^s(q) ∩ f ⁻¹' {c}`, for `p ≠ q`, a tangent vector of `W^u(p) ∩ W^s(q)` is
tangent to the level slice exactly when `-df_z`, the first component of the comparison map,
vanishes on it. -/
theorem exact_inclusion_fst_negGradientTrajectoryComparison_comp_inclusion (hpq : p ≠ q) {c : ℝ}
    (hz : z ∈ (negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q ∩
      f ⁻¹' {c}) :
    Function.Exact (Submodule.inclusion
        (span_mtangentConeAt_unstableSet_inter_stableSet_level_le hf (q := q) (c := c)))
      ((LinearMap.fst ℝ ℝ _ ∘ₗ negGradientTrajectoryComparison g hf p q z) ∘ₗ
        Submodule.inclusion
          (span_mtangentConeAt_unstableSet_inter_stableSet_le_unstableSet hf)) := by
  have hG : (LinearMap.fst ℝ ℝ _ ∘ₗ negGradientTrajectoryComparison g hf p q z) ∘ₗ
      Submodule.inclusion (span_mtangentConeAt_unstableSet_inter_stableSet_le_unstableSet hf) =
      (-(mvfderiv 𝓘(ℝ, E) f z : E →L[ℝ] ℝ).toLinearMap) ∘ₗ
        (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
          ((negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q) z)).subtype :=
  by
    -- The two sides agree by `LinearMap.neg_comp`, `LinearMap.comp_assoc` and
    -- `Submodule.subtype_comp_inclusion`, which do not rewrite here: the spans are submodules
    -- of `E`, while `mvfderiv` is defined on `T_z M`.
    rw [fst_comp_negGradientTrajectoryComparison]
    rfl
  rw [hG]
  refine LinearMap.exact_inclusion_comp_subtype _ _ ?_
  exact (congrArg (_ ⊓ ·) (LinearMap.ker_neg _)).trans
    (h.span_mtangentConeAt_unstableSet_inter_stableSet_level hf hp hq hpq hz).symm

/-- The tangent space of the level slice `W^u(p) ∩ W^s(q) ∩ f ⁻¹' {c}` has dimension `k` when
`ind p = k + 1 + ind q`. -/
theorem finrank_span_mtangentConeAt_unstableSet_inter_stableSet_level {k : ℕ}
    (hk : manifoldMorseIndex 𝓘(ℝ, E) f p = k + 1 + manifoldMorseIndex 𝓘(ℝ, E) f q) {c : ℝ}
    (hz : z ∈ (negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q ∩
      f ⁻¹' {c}) :
    Module.finrank ℝ (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
      ((negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q ∩
        f ⁻¹' {c}) z)) = k := by
  have := h.finrank_span_mtangentConeAt_unstableSet_inter_stableSet_level_add_manifoldMorseIndex
    hf hp hq (ne_of_manifoldMorseIndex_eq_add_one_add hk) hz
  omega

variable {k : ℕ} (hk₁ : manifoldMorseIndex 𝓘(ℝ, E) f p = k + 1 + manifoldMorseIndex 𝓘(ℝ, E) f q)
  {c : ℝ}

/-- **The orientation of a level slice of `W^u(p) ∩ W^s(q)`.** Let the negative gradient of `f`
be Morse–Smale, `p` and `q` nondegenerate critical points with `ind p = k + 1 + ind q`, and `op`,
`oq` orientations of their unstable tangent spaces. At a point `z` of the level slice
`W^u(p) ∩ W^s(q) ∩ f ⁻¹' {c}`, this is the orientation of the tangent space of the level slice
induced, subspace first, through the short exact sequence
`0 → T_z(W^u(p) ∩ W^s(q) ∩ f ⁻¹' {c}) → T_z W^u(p) → ℝ × T_z M ⧸ T_z W^s(q) → 0` of the inclusion
and the comparison map `v ↦ (-df_z v, [v])`, by the orientation
`unstableSetOrientation g hf hp op` of `T_z W^u(p)` and the product of the standard orientation
of `ℝ` with the coorientation `stableCoorientation g hf hq oq` of `W^s(q)`. -/
noncomputable def unstableSetInterStableSetLevelOrientation
    (hz : z ∈ (negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q ∩
      f ⁻¹' {c}) :
    Orientation ℝ (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
      ((negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q ∩
        f ⁻¹' {c}) z)) (Fin k) :=
  Orientation.shortExactLeft (Submodule.inclusion_injective _)
    (h.exact_inclusion_negGradientTrajectoryComparison hf hp hq
      (ne_of_manifoldMorseIndex_eq_add_one_add hk₁) hz)
    (h.surjective_negGradientTrajectoryComparison hf
      (mem_criticalPoints_iff_mfderiv_eq_zero.1 hp.mem_criticalPoints)
      (mem_criticalPoints_iff_mfderiv_eq_zero.1 hq.mem_criticalPoints)
      (ne_of_manifoldMorseIndex_eq_add_one_add hk₁) hz.1)
    (h.finrank_span_mtangentConeAt_unstableSet_inter_stableSet_level hf hp hq hk₁ hz)
    (finrank_prod_quotient_span_mtangentConeAt_stableSet g hf hq hz.1.2)
    (Orientation.reindex ℝ _ (finCongr (hk₁.trans (add_assoc _ _ _)))
      (unstableSetOrientation g hf hp op hz.1.1))
    ((Module.Basis.singleton (Fin 1) ℝ).orientation.prod (stableCoorientation g hf hq oq hz.1.2)
      (Module.finrank_self ℝ)
      (finrank_quotient_span_mtangentConeAt_stableSet_negGradientFlow g hf hq hz.1.2))

/-- The defining formula of
`SymplecticGeometry.IsMorseSmaleGradient.unstableSetInterStableSetLevelOrientation`. -/
theorem unstableSetInterStableSetLevelOrientation_def
    (hz : z ∈ (negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q ∩
      f ⁻¹' {c}) :
    h.unstableSetInterStableSetLevelOrientation hf hp hq op oq hk₁ hz =
      Orientation.shortExactLeft (Submodule.inclusion_injective _)
        (h.exact_inclusion_negGradientTrajectoryComparison hf hp hq
          (ne_of_manifoldMorseIndex_eq_add_one_add hk₁) hz)
        (h.surjective_negGradientTrajectoryComparison hf
          (mem_criticalPoints_iff_mfderiv_eq_zero.1 hp.mem_criticalPoints)
          (mem_criticalPoints_iff_mfderiv_eq_zero.1 hq.mem_criticalPoints)
          (ne_of_manifoldMorseIndex_eq_add_one_add hk₁) hz.1)
        (h.finrank_span_mtangentConeAt_unstableSet_inter_stableSet_level hf hp hq hk₁ hz)
        (finrank_prod_quotient_span_mtangentConeAt_stableSet g hf hq hz.1.2)
        (Orientation.reindex ℝ _ (finCongr (hk₁.trans (add_assoc _ _ _)))
          (unstableSetOrientation g hf hp op hz.1.1))
        ((Module.Basis.singleton (Fin 1) ℝ).orientation.prod
          (stableCoorientation g hf hq oq hz.1.2) (Module.finrank_self ℝ)
          (finrank_quotient_span_mtangentConeAt_stableSet_negGradientFlow g hf hq hz.1.2)) :=
  (rfl)

/-- The orientation of the level slice, followed by the standard orientation of `ℝ` and the
coorientation of `W^s(q)`, induces the orientation of `W^u(p)` through the short exact sequence
of the comparison map. -/
@[simp]
theorem shortExact_unstableSetInterStableSetLevelOrientation
    (hz : z ∈ (negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q ∩
      f ⁻¹' {c}) :
    Orientation.shortExact (Submodule.inclusion_injective _)
        (h.exact_inclusion_negGradientTrajectoryComparison hf hp hq
          (ne_of_manifoldMorseIndex_eq_add_one_add hk₁) hz)
        (h.surjective_negGradientTrajectoryComparison hf
          (mem_criticalPoints_iff_mfderiv_eq_zero.1 hp.mem_criticalPoints)
          (mem_criticalPoints_iff_mfderiv_eq_zero.1 hq.mem_criticalPoints)
          (ne_of_manifoldMorseIndex_eq_add_one_add hk₁) hz.1)
        (h.unstableSetInterStableSetLevelOrientation hf hp hq op oq hk₁ hz)
        ((Module.Basis.singleton (Fin 1) ℝ).orientation.prod
          (stableCoorientation g hf hq oq hz.1.2) (Module.finrank_self ℝ)
          (finrank_quotient_span_mtangentConeAt_stableSet_negGradientFlow g hf hq hz.1.2))
        (h.finrank_span_mtangentConeAt_unstableSet_inter_stableSet_level hf hp hq hk₁ hz)
        (finrank_prod_quotient_span_mtangentConeAt_stableSet g hf hq hz.1.2) =
      Orientation.reindex ℝ _ (finCongr (hk₁.trans (add_assoc _ _ _)))
        (unstableSetOrientation g hf hp op hz.1.1) :=
  Orientation.shortExact_shortExactLeft _ _ _ _ _ _ _

/-- **The characterization of the orientation of a level slice**: it is the unique orientation
of the tangent space of the level slice which, followed by the standard orientation of `ℝ` and
the coorientation of `W^s(q)`, induces the orientation of `W^u(p)`. -/
theorem unstableSetInterStableSetLevelOrientation_eq_iff
    (hz : z ∈ (negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q ∩
      f ⁻¹' {c})
    (o : Orientation ℝ (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
      ((negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q ∩
        f ⁻¹' {c}) z)) (Fin k)) :
    h.unstableSetInterStableSetLevelOrientation hf hp hq op oq hk₁ hz = o ↔
      Orientation.shortExact (Submodule.inclusion_injective _)
          (h.exact_inclusion_negGradientTrajectoryComparison hf hp hq
            (ne_of_manifoldMorseIndex_eq_add_one_add hk₁) hz)
          (h.surjective_negGradientTrajectoryComparison hf
            (mem_criticalPoints_iff_mfderiv_eq_zero.1 hp.mem_criticalPoints)
            (mem_criticalPoints_iff_mfderiv_eq_zero.1 hq.mem_criticalPoints)
            (ne_of_manifoldMorseIndex_eq_add_one_add hk₁) hz.1) o
          ((Module.Basis.singleton (Fin 1) ℝ).orientation.prod
            (stableCoorientation g hf hq oq hz.1.2) (Module.finrank_self ℝ)
            (finrank_quotient_span_mtangentConeAt_stableSet_negGradientFlow g hf hq hz.1.2))
          (h.finrank_span_mtangentConeAt_unstableSet_inter_stableSet_level hf hp hq hk₁ hz)
          (finrank_prod_quotient_span_mtangentConeAt_stableSet g hf hq hz.1.2) =
        Orientation.reindex ℝ _ (finCongr (hk₁.trans (add_assoc _ _ _)))
          (unstableSetOrientation g hf hp op hz.1.1) :=
  Orientation.shortExactLeft_eq_iff _ _ _ _ _ _ _ _

/-- **The positive bases of a level slice.** Let `b` be a basis of the tangent space of the
level slice at `z`, `e` a basis of `ℝ × T_z M ⧸ T_z W^s(q)` whose orientation is the standard
orientation of `ℝ` followed by the coorientation of `W^s(q)` (for instance `(1, 0)` followed by
the vectors `(0, eⱼ)` of a positive basis `(eⱼ)` of the normal space), and `B` a basis of the
tangent space of `W^u(p)` at `z` made of `b` followed by lifts of `e` along the comparison map
(a lift of `(1, 0)` may be taken a positive multiple of `-∇f z`). Then `b` is positive for the
orientation of the level slice exactly when `B` is positive for the orientation of `W^u(p)`. -/
theorem unstableSetInterStableSetLevelOrientation_eq_orientation_iff
    (hz : z ∈ (negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q ∩
      f ⁻¹' {c})
    (b : Module.Basis (Fin k) ℝ (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
      ((negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q ∩
        f ⁻¹' {c}) z)))
    (e : Module.Basis (Fin (1 + manifoldMorseIndex 𝓘(ℝ, E) f q)) ℝ
      (ℝ × (TangentSpace 𝓘(ℝ, E) z ⧸
        Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).stableSet q) z))))
    (he : e.orientation = (Module.Basis.singleton (Fin 1) ℝ).orientation.prod
      (stableCoorientation g hf hq oq hz.1.2) (Module.finrank_self ℝ)
      (finrank_quotient_span_mtangentConeAt_stableSet_negGradientFlow g hf hq hz.1.2))
    (B : Module.Basis (Fin (k + (1 + manifoldMorseIndex 𝓘(ℝ, E) f q))) ℝ
      (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet p) z)))
    (hB₁ : ∀ i, B (Fin.castAdd _ i) = Submodule.inclusion
      (span_mtangentConeAt_unstableSet_inter_stableSet_level_le_unstableSet hf) (b i))
    (hB₂ : ∀ j, negGradientTrajectoryComparison g hf p q z (B (Fin.natAdd k j)) = e j) :
    h.unstableSetInterStableSetLevelOrientation hf hp hq op oq hk₁ hz = b.orientation ↔
      B.orientation = Orientation.reindex ℝ _ (finCongr (hk₁.trans (add_assoc _ _ _)))
        (unstableSetOrientation g hf hp op hz.1.1) := by
  rw [unstableSetInterStableSetLevelOrientation_eq_iff, ← he,
    Orientation.shortExact_basis_orientation _ _ _ _ _ b e B hB₁ hB₂]

/-- **Reversing the orientation at `p` reverses the orientation of a level slice.** -/
@[simp]
theorem unstableSetInterStableSetLevelOrientation_neg_left
    (hz : z ∈ (negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q ∩
      f ⁻¹' {c}) :
    h.unstableSetInterStableSetLevelOrientation hf hp hq (-op) oq hk₁ hz =
      -h.unstableSetInterStableSetLevelOrientation hf hp hq op oq hk₁ hz := by
  rw [unstableSetInterStableSetLevelOrientation_def, unstableSetInterStableSetLevelOrientation_def,
    unstableSetOrientation_neg, Orientation.reindex_neg, Orientation.shortExactLeft_neg_left]

/-- **Reversing the orientation at `q` reverses the orientation of a level slice.** -/
@[simp]
theorem unstableSetInterStableSetLevelOrientation_neg_right
    (hz : z ∈ (negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q ∩
      f ⁻¹' {c}) :
    h.unstableSetInterStableSetLevelOrientation hf hp hq op (-oq) hk₁ hz =
      -h.unstableSetInterStableSetLevelOrientation hf hp hq op oq hk₁ hz := by
  rw [unstableSetInterStableSetLevelOrientation_def, unstableSetInterStableSetLevelOrientation_def,
    stableCoorientation_neg, Orientation.prod_neg_right, Orientation.shortExactLeft_neg_right]

/-- **Scaling the orientation at `p` by a unit scales the orientation of a level slice by it.** -/
@[simp]
theorem unstableSetInterStableSetLevelOrientation_units_smul_left (u : ℝˣ)
    (hz : z ∈ (negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q ∩
      f ⁻¹' {c}) :
    h.unstableSetInterStableSetLevelOrientation hf hp hq (u • op) oq hk₁ hz =
      u • h.unstableSetInterStableSetLevelOrientation hf hp hq op oq hk₁ hz :=
  Module.Ray.units_smul_of_map_neg
    (F := fun o ↦ h.unstableSetInterStableSetLevelOrientation hf hp hq o oq hk₁ hz)
    (fun _ ↦ unstableSetInterStableSetLevelOrientation_neg_left ..) u op

/-- **Scaling the orientation at `q` by a unit scales the orientation of a level slice by it.** -/
@[simp]
theorem unstableSetInterStableSetLevelOrientation_units_smul_right (u : ℝˣ)
    (hz : z ∈ (negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q ∩
      f ⁻¹' {c}) :
    h.unstableSetInterStableSetLevelOrientation hf hp hq op (u • oq) hk₁ hz =
      u • h.unstableSetInterStableSetLevelOrientation hf hp hq op oq hk₁ hz :=
  Module.Ray.units_smul_of_map_neg
    (F := fun o ↦ h.unstableSetInterStableSetLevelOrientation hf hp hq op o hk₁ hz)
    (fun _ ↦ unstableSetInterStableSetLevelOrientation_neg_right ..) u oq

/-- **The orientation of `W^u(p) ∩ W^s(q)` splits off the flow direction.** At a point `z` of
the level slice `W^u(p) ∩ W^s(q) ∩ f ⁻¹' {c}`, with `ind p = k + 1 + ind q`, the orientation of
the tangent space of `W^u(p) ∩ W^s(q)` is the one induced, subspace first, through the short exact
sequence `0 → T_z(W^u(p) ∩ W^s(q) ∩ f ⁻¹' {c}) → T_z(W^u(p) ∩ W^s(q)) → ℝ → 0` of the inclusion
and `v ↦ -df_z v`, by the orientation of the level slice and the standard orientation of `ℝ`. -/
theorem shortExact_unstableSetInterStableSetLevelOrientation_eq
    (hz : z ∈ (negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q ∩
      f ⁻¹' {c}) :
    Orientation.shortExact (Submodule.inclusion_injective _)
        (h.exact_inclusion_fst_negGradientTrajectoryComparison_comp_inclusion hf hp hq
          (ne_of_manifoldMorseIndex_eq_add_one_add hk₁) hz)
        (surjective_fst_negGradientTrajectoryComparison_comp_inclusion hf
          (ne_of_manifoldMorseIndex_eq_add_one_add hk₁) hz.1)
        (h.unstableSetInterStableSetLevelOrientation hf hp hq op oq hk₁ hz)
        (Module.Basis.singleton (Fin 1) ℝ).orientation
        (h.finrank_span_mtangentConeAt_unstableSet_inter_stableSet_level hf hp hq hk₁ hz)
        (Module.finrank_self ℝ) =
      h.unstableSetInterStableSetOrientation hf hp hq op oq hk₁ hz.1 := by
  have hpq := ne_of_manifoldMorseIndex_eq_add_one_add hk₁
  have hp0 := mem_criticalPoints_iff_mfderiv_eq_zero.1 hp.mem_criticalPoints
  have hq0 := mem_criticalPoints_iff_mfderiv_eq_zero.1 hq.mem_criticalPoints
  -- The tower collapses to the sequence of the comparison map, written as the pairing of its two
  -- components and with the composite of the two inclusions.
  have key : ∀ {f₁ g₁} (_ : f₁ = Submodule.inclusion
        (span_mtangentConeAt_unstableSet_inter_stableSet_level_le_unstableSet hf (c := c)))
      (_ : g₁ = negGradientTrajectoryComparison g hf p q z) (hf₁ : Function.Injective f₁)
      (hfg₁ : Function.Exact f₁ g₁) (hg₁ : Function.Surjective g₁) ha hc,
      Orientation.shortExact hf₁ hfg₁ hg₁
          (h.unstableSetInterStableSetLevelOrientation hf hp hq op oq hk₁ hz)
          ((Module.Basis.singleton (Fin 1) ℝ).orientation.prod
            (stableCoorientation g hf hq oq hz.1.2) (Module.finrank_self ℝ)
            (finrank_quotient_span_mtangentConeAt_stableSet_negGradientFlow g hf hq hz.1.2))
          ha hc =
        Orientation.reindex ℝ _ (finCongr (hk₁.trans (add_assoc _ _ _)))
          (unstableSetOrientation g hf hp op hz.1.1) := by
    intro f₁ g₁ e₁ e₂ _ _ _ _ _
    subst e₁ e₂
    exact h.shortExact_unstableSetInterStableSetLevelOrientation hf hp hq op oq hk₁ hz
  rw [eq_comm, unstableSetInterStableSetOrientation_eq_iff,
    Orientation.shortExact_shortExact (Submodule.inclusion_injective _)
      (h.exact_inclusion_fst_negGradientTrajectoryComparison_comp_inclusion hf hp hq hpq hz)
      (surjective_fst_negGradientTrajectoryComparison_comp_inclusion hf hpq hz.1)
      (Submodule.inclusion_injective _)
      (h.exact_inclusion_mkQ_comp_subtype_unstableSet_inter_stableSet hf hp hq hz.1)
      (h.surjective_mkQ_comp_subtype_unstableSet hf hp0 hq0 hz.1) rfl,
    key (LinearMap.ext fun v ↦ Subtype.ext (by simp))
      (negGradientTrajectoryComparison_eq_prod hf p q z).symm,
    Orientation.reindex_finCongr_reindex_finCongr]

/-- **The positive bases of `W^u(p) ∩ W^s(q)` from those of a level slice.** At a point `z` of the
level slice `W^u(p) ∩ W^s(q) ∩ f ⁻¹' {c}`, with `ind p = k + 1 + ind q`, let `b` be a basis of the
tangent space of the level slice and `B` a basis of the tangent space of `W^u(p) ∩ W^s(q)` made
of `b` followed by a vector `v` with `df_z v < 0`, such as `-∇f z`. Then `B` is positive for the
orientation of `W^u(p) ∩ W^s(q)` exactly when `b` is positive for the orientation of the level
slice. -/
theorem unstableSetInterStableSetOrientation_eq_orientation_iff_level
    (hz : z ∈ (negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q ∩
      f ⁻¹' {c})
    (b : Module.Basis (Fin k) ℝ (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
      ((negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q ∩
        f ⁻¹' {c}) z)))
    (B : Module.Basis (Fin (k + 1)) ℝ (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
      ((negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q) z)))
    (hB₁ : ∀ i, B (Fin.castSucc i) = Submodule.inclusion
      (span_mtangentConeAt_unstableSet_inter_stableSet_level_le hf) (b i))
    (hB₂ : mvfderiv 𝓘(ℝ, E) f z (B (Fin.last k)).val < 0) :
    h.unstableSetInterStableSetOrientation hf hp hq op oq hk₁ hz.1 = B.orientation ↔
      h.unstableSetInterStableSetLevelOrientation hf hp hq op oq hk₁ hz = b.orientation := by
  have hpq := ne_of_manifoldMorseIndex_eq_add_one_add hk₁
  -- The basis `(-df_z v)` of `ℝ` is positive.
  have hpos : (0 : ℝ) < -mvfderiv 𝓘(ℝ, E) f z (B (Fin.last k)).val := neg_pos.2 hB₂
  set e := FiniteDimensional.basisSingleton (Fin 1) (Module.finrank_self ℝ) _ hpos.ne'
  have he : e.orientation = (Module.Basis.singleton (Fin 1) ℝ).orientation := by
    rw [← one_smul ℝˣ (Module.Basis.singleton (Fin 1) ℝ).orientation,
      Module.Basis.orientation_eq_units_smul_singleton_iff]
    simpa [e] using hpos
  have hB₂' : ∀ j, ((LinearMap.fst ℝ ℝ _ ∘ₗ negGradientTrajectoryComparison g hf p q z) ∘ₗ
      Submodule.inclusion (span_mtangentConeAt_unstableSet_inter_stableSet_le_unstableSet hf))
      (B (Fin.natAdd k j)) = e j := by
    intro j
    rw [Subsingleton.elim j 0, LinearMap.comp_apply, LinearMap.comp_apply,
      negGradientTrajectoryComparison_apply, LinearMap.fst_apply, Submodule.coe_inclusion]
    have hl : Fin.natAdd k (0 : Fin 1) = Fin.last k := Fin.ext (by simp)
    simp [e, hl]
  rw [← h.shortExact_unstableSetInterStableSetLevelOrientation_eq hf hp hq op oq hk₁ hz,
    ← Orientation.shortExact_basis_orientation (Submodule.inclusion_injective _)
      (h.exact_inclusion_fst_negGradientTrajectoryComparison_comp_inclusion hf hp hq hpq hz)
      (surjective_fst_negGradientTrajectoryComparison_comp_inclusion hf hpq hz.1)
      (h.finrank_span_mtangentConeAt_unstableSet_inter_stableSet_level hf hp hq hk₁ hz)
      (Module.finrank_self ℝ) b e B hB₁ hB₂', he,
    Orientation.shortExact_inj_left]

/-- **A positive basis of a level slice, followed by a descending vector.** At a point `z` of the
level slice `W^u(p) ∩ W^s(q) ∩ f ⁻¹' {c}`, with `ind p = k + 1 + ind q`, a basis `b` of the
tangent space of the level slice positive for `unstableSetInterStableSetLevelOrientation`,
followed by a tangent vector `v` of `W^u(p) ∩ W^s(q)` at `z` with `df_z v < 0`, is a basis of the
tangent space of `W^u(p) ∩ W^s(q)` positive for `unstableSetInterStableSetOrientation`. -/
theorem exists_basis_coe_eq_snoc_and_orientation_eq_of_level
    (hz : z ∈ (negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q ∩
      f ⁻¹' {c})
    (b : Module.Basis (Fin k) ℝ (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
      ((negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q ∩
        f ⁻¹' {c}) z)))
    (hb : b.orientation = h.unstableSetInterStableSetLevelOrientation hf hp hq op oq hk₁ hz)
    (v : Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
      ((negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q) z))
    (hv : mvfderiv 𝓘(ℝ, E) f z v.val < 0) :
    ∃ B : Module.Basis (Fin (k + 1)) ℝ (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
        ((negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q) z)),
      ⇑B = Fin.snoc (fun i ↦ Submodule.inclusion
        (span_mtangentConeAt_unstableSet_inter_stableSet_level_le hf) (b i)) v ∧
      B.orientation = h.unstableSetInterStableSetOrientation hf hp hq op oq hk₁ hz.1 := by
  -- Restricted to `T_z(W^u(p) ∩ W^s(q))`, the differential `df_z` vanishes on the vectors of `b`
  -- and not on `v`.
  let φ : Module.Dual ℝ (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
      ((negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q) z)) :=
    (mvfderiv 𝓘(ℝ, E) f z : E →L[ℝ] ℝ).toLinearMap ∘ₗ Submodule.subtype _
  have hle : Submodule.span ℝ (range fun i ↦ Submodule.inclusion
      (span_mtangentConeAt_unstableSet_inter_stableSet_level_le hf) (b i)) ≤ LinearMap.ker φ := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    have hmem := (h.span_mtangentConeAt_unstableSet_inter_stableSet_level hf hp hq
      (ne_of_manifoldMorseIndex_eq_add_one_add hk₁) hz).le (b i).property
    exact LinearMap.mem_ker.1 (Submodule.mem_inf.1 hmem).2
  have hli : LinearIndependent ℝ (Fin.snoc (fun i ↦ Submodule.inclusion
      (span_mtangentConeAt_unstableSet_inter_stableSet_level_le hf) (b i)) v :
        Fin (k + 1) → _) :=
    (b.linearIndependent.map' _ (LinearMap.ker_eq_bot.2
      (Submodule.inclusion_injective _))).finSnoc fun hmem ↦ hv.ne (hle hmem)
  have hcard : Fintype.card (Fin (k + 1)) = Module.finrank ℝ (Submodule.span ℝ
      (mtangentConeAt 𝓘(ℝ, E)
        ((negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q) z)) := by
    rw [Fintype.card_fin,
      h.finrank_span_mtangentConeAt_unstableSet_inter_stableSet hf hp hq hk₁ hz.1]
  have hB : ⇑(basisOfLinearIndependentOfCardEqFinrank hli hcard) = Fin.snoc (fun i ↦
      Submodule.inclusion (span_mtangentConeAt_unstableSet_inter_stableSet_level_le hf) (b i)) v :=
    coe_basisOfLinearIndependentOfCardEqFinrank _ _
  refine ⟨_, hB, ((h.unstableSetInterStableSetOrientation_eq_orientation_iff_level hf hp hq op oq
    hk₁ hz b _ (fun i ↦ by rw [hB, Fin.snoc_castSucc]) (by rwa [hB, Fin.snoc_last])).2
      hb.symm).symm⟩

/-- **In index difference one, the orientation of a level slice is the sign of the comparison
map.** When `ind p = 0 + 1 + ind q`, the tangent space of the level slice
`W^u(p) ∩ W^s(q) ∩ f ⁻¹' {c}` at `z` is zero, and its orientation is the positive one exactly
when the comparison map `v ↦ (-df_z v, [v])` has sign `1` (`Orientation.linearMapSign`), from the
tangent space of `W^u(p)` oriented by `op` to `ℝ × T_z M ⧸ T_z W^s(q)` oriented by the standard
orientation of `ℝ` followed by the coorientation of `W^s(q)` induced by `oq`. -/
theorem unstableSetInterStableSetLevelOrientation_eq_positiveOrientation_iff
    (hk₀ : manifoldMorseIndex 𝓘(ℝ, E) f p = 0 + 1 + manifoldMorseIndex 𝓘(ℝ, E) f q)
    (hz : z ∈ (negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q ∩
      f ⁻¹' {c}) :
    h.unstableSetInterStableSetLevelOrientation hf hp hq op oq hk₀ hz = positiveOrientation ↔
      Orientation.linearMapSign
        (Orientation.reindex ℝ _ (finCongr (hk₀.trans ((add_assoc _ _ _).trans (zero_add _))))
          (unstableSetOrientation g hf hp op hz.1.1))
        ((Module.Basis.singleton (Fin 1) ℝ).orientation.prod
          (stableCoorientation g hf hq oq hz.1.2) (Module.finrank_self ℝ)
          (finrank_quotient_span_mtangentConeAt_stableSet_negGradientFlow g hf hq hz.1.2))
        (negGradientTrajectoryComparison g hf p q z) = 1 := by
  rw [unstableSetInterStableSetLevelOrientation_def,
    Orientation.shortExactLeft_eq_positiveOrientation_iff,
    Orientation.reindex_finCongr_reindex_finCongr]

/-- **In index difference one, the orientation of a level slice is negative exactly when the
comparison map has sign `-1`.** When `ind p = 0 + 1 + ind q`, the orientation of the zero
tangent space of the level slice `W^u(p) ∩ W^s(q) ∩ f ⁻¹' {c}` at `z` is the negative of the
positive one exactly when the comparison map `v ↦ (-df_z v, [v])` has sign `-1`, for the
orientations of `unstableSetInterStableSetLevelOrientation_eq_positiveOrientation_iff`. -/
theorem unstableSetInterStableSetLevelOrientation_eq_neg_positiveOrientation_iff
    (hk₀ : manifoldMorseIndex 𝓘(ℝ, E) f p = 0 + 1 + manifoldMorseIndex 𝓘(ℝ, E) f q)
    (hz : z ∈ (negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q ∩
      f ⁻¹' {c}) :
    h.unstableSetInterStableSetLevelOrientation hf hp hq op oq hk₀ hz = -positiveOrientation ↔
      Orientation.linearMapSign
        (Orientation.reindex ℝ _ (finCongr (hk₀.trans ((add_assoc _ _ _).trans (zero_add _))))
          (unstableSetOrientation g hf hp op hz.1.1))
        ((Module.Basis.singleton (Fin 1) ℝ).orientation.prod
          (stableCoorientation g hf hq oq hz.1.2) (Module.finrank_self ℝ)
          (finrank_quotient_span_mtangentConeAt_stableSet_negGradientFlow g hf hq hz.1.2))
        (negGradientTrajectoryComparison g hf p q z) = -1 := by
  rw [unstableSetInterStableSetLevelOrientation_def,
    Orientation.shortExactLeft_eq_neg_positiveOrientation_iff,
    Orientation.reindex_finCongr_reindex_finCongr]

end IsMorseSmaleGradient

end SymplecticGeometry

end
