/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Cochain.TrajectorySign
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Cochain.OrientationLine
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Cochain.Coboundary
public import TauCeti.Geometry.Manifold.Morse.Boundary.Sign
public import TauCeti.Geometry.Manifold.Morse.Boundary.GradedIntegral
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Orientation.Adapted.Stable
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Orientation.Adapted.Unstable
import TauCeti.LinearAlgebra.Orientation.Basic
import TauCeti.LinearAlgebra.Orientation.Prod

/-!
# Weber's signs against Tau Ceti's for an adapted negative gradient

Let `g` be a smooth Riemannian metric on a compact boundaryless manifold `M` and `f` a Morse
function whose negative gradient `-∇f` is an adapted pseudo-gradient, with proof `hX`, and let
`𝔬` be orientation data for it (`TauCeti.MorseOrientation`): a Morse chart at each critical point
in which `-∇f` is linear, and an orientation of the coordinates of negative weight of that chart.
Tau Ceti signs a trajectory from `p` to `q`, with `ind p = ind q + 1`, by
`TauCeti.IsAdaptedPseudoGradient.trajectorySign`: the sign of the map
`v ↦ (df (F v), N (F v))`, with `F` the unstable frame of `W^u(p)` and `N` the normal coordinates
of `W^s(q)` in the charts of `𝔬`. The library signs it by Weber's sign
`SymplecticGeometry.weberSign`, the sign of `v ↦ (-df v, [v])` on `T_z W^u(p)`, at a point `z`
of the trajectory, for the orientations of the unstable tangent spaces that
`SymplecticGeometry.unstableTangentChartEquiv` matches with those of `𝔬`.

This file shows that the two signs are opposite at every point of `W^u(p) ∩ W^s(q)`. The unstable
frame carries the orientation of `𝔬` at `p` to that of the tangent space of `W^u(p)`
(`SymplecticGeometry.unstableSetOrientation_eq_map_unstableSetFrameEquiv`), and the normal
coordinates carry the coorientation of `W^s(q)` to the orientation of `𝔬` at `q`
(`SymplecticGeometry.orientation_map_stableSetNormalEquiv_stableCoorientation`). Through these
isomorphisms Tau Ceti's comparison map becomes Weber's followed by `-1` on the factor `ℝ`, which
reverses the product orientation. No Morse–Smale hypothesis is needed: where the comparison maps
are not isomorphisms both signs are `0`.

With Mescher's sign `SymplecticGeometry.mescherSign`, which is `(-1) ^ (k * (n - k))` times Weber's
for `k = ind q` and `n = dim M`, the entries of the Morse coboundary are then
`(-1) ^ (k * (n - k) + 1)` times Tau Ceti's boundary coefficients. Evaluating cochains at the
matched orientations identifies the Morse cochains of degree `k` with the additive maps on the
integral chains of index `k`, the terms of Tau Ceti's Morse cochain complex
(`SymplecticGeometry.adaptedCochainEquiv`). Under this identification the unary operation, the
coboundary times `(-1) ^ (n + 1 + n * k)`, is `(-1) ^ (n + k)` times the transpose of Tau Ceti's
boundary, since `k * k` and `k` have the same parity.

## Main results

* `TauCeti.IsAdaptedPseudoGradient.trajectorySign_eq_neg_weberSign`: Tau Ceti's sign of a
  trajectory is minus Weber's sign.
* `SymplecticGeometry.morseCoboundaryEntry_eq_neg_one_pow_mul_signedMorseBoundaryCoeff`:
  the entries of the Morse coboundary against Tau Ceti's boundary coefficients.
* `SymplecticGeometry.adaptedCochainEquiv`: the cochains of degree `k` against Tau Ceti's.
* `SymplecticGeometry.IsMorseSmaleGradient.adaptedCochainEquiv_morseUnaryAt`: the unary operation
  is `(-1) ^ (n + k)` times the transpose of Tau Ceti's boundary.

## References

There is no published source for this comparison: it relates the library's signs and
coboundary to Tau Ceti's `TauCeti.IsAdaptedPseudoGradient.trajectorySign`
(`TauCeti.Geometry.Manifold.Morse.Boundary.Sign`) and
`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseCochainComplex`
(`TauCeti.Geometry.Manifold.Morse.Boundary.SignedCochainComplex`).

* [J. Weber, *The Morse–Witten complex via dynamical systems*, Expo. Math. 24 (2006),
  127–159][Weber2006], Definition 4.2 (the characteristic sign of a trajectory).
-/

public section

open Bundle TauCeti TauCeti.Manifold SymplecticGeometry
open scoped ContDiff Manifold

namespace TauCeti.IsAdaptedPseudoGradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)}
  {f : M → ℝ}

/-- **Tau Ceti's trajectory sign is minus Weber's sign.** Let `-∇f` be an adapted pseudo-gradient
of the Morse function `f` for the metric `g`, with any proof `hX`, and `𝔬` orientation data for
it. For critical points `p` and `q` with `ind p = ind q + 1` and a point `z` of
`W^u(p) ∩ W^s(q)`, Tau Ceti's sign `hX.trajectorySign` of `z` for the charts and orientations of
`𝔬` is minus Weber's sign `SymplecticGeometry.weberSign` of `z`, for the orientations of
`unstableTangent g hf p` and `unstableTangent g hf q` that
`SymplecticGeometry.unstableTangentChartEquiv` matches with `𝔬.orientation p` and
`𝔬.orientation q`. -/
theorem trajectorySign_eq_neg_weberSign (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f)
    (hfM : IsMorse 𝓘(ℝ, E) f) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ∀ (hX : IsAdaptedPseudoGradient f (fun y ↦ -mgradient 𝓘(ℝ, E) f y))
      (𝔬 : MorseOrientation f (fun y ↦ -mgradient 𝓘(ℝ, E) f y))
      (p q : criticalPoints 𝓘(ℝ, E) f)
      (hpq : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q + 1) {z : M}
      (hz : z ∈ (negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q),
      hX.trajectorySign (𝔬.chart p) (𝔬.chart q) (𝔬.orientation p) (𝔬.orientation q) hpq z =
        -weberSign g hf (hfM.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints p.property)
          (hfM.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints q.property)
          (Orientation.map _ (unstableTangentChartEquiv g hf
            (hfM.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints p.property)
            (𝔬.chart p)).symm (𝔬.orientation p))
          (Orientation.map _ (unstableTangentChartEquiv g hf
            (hfM.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints q.property)
            (𝔬.chart q)).symm (𝔬.orientation q))
          hpq hz := by
  intro hX 𝔬 p q hpq z hz
  have hXg := hX.flow_eq_negGradientFlow hf
  set Fr := unstableSetFrameEquiv g hf hXg hfM (𝔬.coord_mfderiv_chart p) hz.1
  set Nr := stableSetNormalEquiv g hf hXg (𝔬.coord_mfderiv_chart q) hz.2
  -- Weber's comparison map, read through the frame and the normal coordinates, is Tau Ceti's
  -- followed by `-1` on the factor `ℝ`.
  have hL (v : {i // (𝔬.chart p).weight i < 0} → ℝ) :
      negGradientTrajectoryComparison g hf p q z (Fr v) =
        ((LinearEquiv.neg ℝ).prodCongr Nr.symm)
          (hX.trajectoryComparison (𝔬.chart p) (𝔬.chart q) z v) := by
    rw [negGradientTrajectoryComparison_apply, trajectoryComparison_apply,
      LinearEquiv.prodCongr_apply, coe_unstableSetFrameEquiv_apply]
    refine Prod.ext (LinearEquiv.neg_apply _).symm (Nr.injective ?_)
    rw [LinearEquiv.apply_symm_apply]
    exact stableSetNormalEquiv_mk g hf hXg (𝔬.coord_mfderiv_chart q) hz.2 _
  have hN := hX.orientation_map_stableSetNormalEquiv_stableCoorientation hf hfM 𝔬 q hz.2
  rw [← Equiv.eq_symm_apply, Orientation.map_symm] at hN
  -- `-1` reverses the standard orientation of `ℝ`.
  have hneg : Orientation.map (Fin 1) (LinearEquiv.neg ℝ)
      (Module.Basis.singleton (Fin 1) ℝ).orientation =
        -(Module.Basis.singleton (Fin 1) ℝ).orientation := by
    rw [Orientation.map_linearEquiv_neg _ (by simp), Module.finrank_self, pow_one,
      Module.Ray.units_smul_of_neg _ (by simp)]
  rw [weberSign_def, hX.unstableSetOrientation_eq_map_unstableSetFrameEquiv hf hfM 𝔬 p hz.1,
    trajectorySign_def, ← Orientation.linearMapSign_map_map Fr _ hL,
    MorseChart.trajectoryTargetOrientation_def, Orientation.map_reindex, Orientation.map_prod, ← hN,
    hneg, Orientation.prod_neg_left, Orientation.reindex_neg,
    Orientation.linearMapSign_neg_right (by
      rw [Fintype.card_fin, finrank_prod_quotient_span_mtangentConeAt_stableSet g hf
          (hfM.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints q.property) hz.2, hpq,
        add_comm]), neg_inj]
  -- Both sides now differ only in where the index types are recast.
  conv_rhs => rw [← Orientation.linearMapSign_reindex (finCongr (hpq.trans (add_comm _ _)).symm)]
  rw [Orientation.reindex_finCongr_reindex_finCongr, finCongr_refl, Orientation.reindex_refl,
    Equiv.refl_apply]

end TauCeti.IsAdaptedPseudoGradient


namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)}
  {f : M → ℝ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) (hm : IsMorse 𝓘(ℝ, E) f) (R : Type*) [Ring R]

/-- **The coboundary entries against Tau Ceti's.** Let `-∇f` be an adapted pseudo-gradient of the
Morse function `f` for the metric `g`, with any proof `hX`, and `𝔬` orientation data for it. For the
orientations of the unstable tangent spaces that `SymplecticGeometry.unstableTangentChartEquiv`
matches with `𝔬.orientation`, the entry `SymplecticGeometry.morseCoboundaryEntry` of the Morse
coboundary from `q` to `p` is `(-1) ^ (ind q * (n - ind q) + 1)` times Tau Ceti's boundary
coefficient `hX.signedMorseBoundaryCoeff 𝔬 p q`, with `n = dim M`. No Morse–Smale hypothesis is
needed. -/
theorem morseCoboundaryEntry_eq_neg_one_pow_mul_signedMorseBoundaryCoeff :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ∀ (hX : IsAdaptedPseudoGradient f (fun y ↦ -mgradient 𝓘(ℝ, E) f y))
      (𝔬 : MorseOrientation f (fun y ↦ -mgradient 𝓘(ℝ, E) f y)) (p q : criticalPoints 𝓘(ℝ, E) f),
      morseCoboundaryEntry hm (fun x ↦ Orientation.map _ (unstableTangentChartEquiv g hf
          (hm.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints x.property)
          (𝔬.chart x)).symm (𝔬.orientation x)) p q =
        (-1) ^ (manifoldMorseIndex 𝓘(ℝ, E) f q *
            (Module.finrank ℝ E - manifoldMorseIndex 𝓘(ℝ, E) f q) + 1) *
          hX.signedMorseBoundaryCoeff 𝔬 p q := by
  intro hX 𝔬 p q
  by_cases hpq : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q + 1
  · have hS : hX.morseTrajectorySlice p q = negGradientTrajectorySlice g hf p q := by
      ext z
      rw [IsAdaptedPseudoGradient.mem_morseTrajectorySlice, mem_negGradientTrajectorySlice,
        hX.flow_eq_negGradientFlow hf]
    rw [morseCoboundaryEntry_of_eq hpq,
      IsAdaptedPseudoGradient.signedMorseBoundaryCoeff_of_morseIndex_eq_add_one hpq,
      IsAdaptedPseudoGradient.signedTrajectoryCount_def, hS, ← finsum_set_coe_eq_finsum_mem]
    -- Each of Mescher's signs is `(-1) ^ (ind q * (n - ind q) + 1)` times Tau Ceti's sign.
    have hz (z : negGradientTrajectorySlice g hf p q) :
        mescherSign g hf (hm.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints p.property)
          (hm.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints q.property)
          (Orientation.map _ (unstableTangentChartEquiv g hf
            (hm.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints p.property)
            (𝔬.chart p)).symm (𝔬.orientation p))
          (Orientation.map _ (unstableTangentChartEquiv g hf
            (hm.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints q.property)
            (𝔬.chart q)).symm (𝔬.orientation q)) hpq
          (negGradientTrajectorySlice_subset g hf _ _ z.property) =
        (-1) ^ (manifoldMorseIndex 𝓘(ℝ, E) f q *
            (Module.finrank ℝ E - manifoldMorseIndex 𝓘(ℝ, E) f q) + 1) *
          hX.trajectorySign (𝔬.chart p) (𝔬.chart q) (𝔬.orientation p) (𝔬.orientation q) hpq z := by
      rw [mescherSign_eq_neg_one_pow_mul_weberSign,
        IsAdaptedPseudoGradient.trajectorySign_eq_neg_weberSign hf hm hX 𝔬 p q hpq
          (negGradientTrajectorySlice_subset g hf _ _ z.property), pow_succ]
      ring
    rw [finsum_congr hz]
    rcases neg_one_pow_eq_or ℤ (manifoldMorseIndex 𝓘(ℝ, E) f q *
        (Module.finrank ℝ E - manifoldMorseIndex 𝓘(ℝ, E) f q) + 1) with h | h <;>
      simp only [h, one_mul, neg_one_mul, finsum_neg_distrib]
  · rw [morseCoboundaryEntry_of_ne hpq,
      IsAdaptedPseudoGradient.signedMorseBoundaryCoeff_eq_zero_of_morseIndex_ne_add_one hpq,
      mul_zero]

/-- **The cochains against Tau Ceti's, for orientation data of the negative gradient.** Let `f` be
a Morse function and `𝔬` orientation data for its negative gradient for `g`
(`TauCeti.MorseOrientation`). In degree `k`, this is the isomorphism from the Morse cochains of
degree `k` onto the additive maps on the integral chains of index `k`, which are the term of
degree `k` of Tau Ceti's Morse cochain complex
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseCochainComplex_X`) when `-∇f` is a
Morse–Smale adapted pseudo-gradient. A cochain `c` goes to the additive map whose value at a
critical point `x` of index `k` is `c x` evaluated at the orientation of `unstableTangent g hf x`
that `unstableTangentChartEquiv` matches with `𝔬.orientation x`. -/
noncomputable def adaptedCochainEquiv :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ∀ (_𝔬 : MorseOrientation f (fun y ↦ -mgradient 𝓘(ℝ, E) f y)) (k : ℕ),
      morseCochainsAt g hf R k ≃ₗ[R]
        (({x : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f x = k} →₀ ℤ) →ₗ[ℤ] R) :=
  fun 𝔬 k ↦
    haveI := hm.finite_criticalPoints.to_subtype
    (morseCochainsAtEquiv R hm (fun x ↦ Orientation.map _ (unstableTangentChartEquiv g hf
      (hm.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints x.property)
      (𝔬.chart x)).symm (𝔬.orientation x)) k).trans
      ((Finsupp.linearEquivFunOnFinite R R _).trans (Finsupp.llift R ℤ R _))

/-- The image under `adaptedCochainEquiv` of a cochain `c` of degree `k` takes at a critical point
`x` of index `k` the value of `c x` at the orientation matched with `𝔬.orientation x`. -/
@[simp]
theorem adaptedCochainEquiv_apply_single :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ∀ (𝔬 : MorseOrientation f (fun y ↦ -mgradient 𝓘(ℝ, E) f y)) {k : ℕ}
      (c : morseCochainsAt g hf R k)
      (x : {x : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f x = k}),
      adaptedCochainEquiv hf hm R 𝔬 k c (Finsupp.single x 1) =
        (c.val x.val : _ → R) (Orientation.map _ (unstableTangentChartEquiv g hf
          (hm.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints x.val.property)
          (𝔬.chart x.val)).symm (𝔬.orientation x.val)) := by
  intro 𝔬 k c x
  have := hm.finite_criticalPoints.to_subtype
  simp [adaptedCochainEquiv]

/-- The cochain of degree `k` that the inverse of `adaptedCochainEquiv` gives for an additive map
`a` takes at a critical point `x` of index `k`, evaluated at the orientation matched with
`𝔬.orientation x`, the value of `a` at `x`. -/
@[simp]
theorem adaptedCochainEquiv_symm_apply :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ∀ (𝔬 : MorseOrientation f (fun y ↦ -mgradient 𝓘(ℝ, E) f y)) {k : ℕ}
      (a : ({x : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f x = k} →₀ ℤ) →ₗ[ℤ] R)
      (x : {x : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f x = k}),
      (((adaptedCochainEquiv hf hm R 𝔬 k).symm a).val x.val : _ → R)
          (Orientation.map _ (unstableTangentChartEquiv g hf
            (hm.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints x.val.property)
            (𝔬.chart x.val)).symm (𝔬.orientation x.val)) =
        a (Finsupp.single x 1) := by
  intro 𝔬 k a x
  rw [← adaptedCochainEquiv_apply_single hf hm R 𝔬, LinearEquiv.apply_symm_apply]

namespace IsMorseSmaleGradient

/-- **The unary operation against Tau Ceti's coboundary, for an adapted negative gradient.** Let
the negative gradient of the Morse function `f` for `g` be Morse–Smale, and an adapted
pseudo-gradient with any proof `hX`, and let `𝔬` be orientation data for it. On the cochains of
degree `k`, the unary operation `morseUnaryAt`, read through `adaptedCochainEquiv`, is
`(-1) ^ (n + k)` times the transpose `a ↦ a ∘ ∂` of Tau Ceti's graded integral boundary
`hX.signedMorseBoundaryAt 𝔬 hm ℤ k`, with `n = dim M`. That transpose is the differential of
Tau Ceti's Morse cochain complex from degree `k` to degree `k + 1`
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseCochainComplex_d`). The coefficients
are in any ring `R`.

Milestone: *Comparing the Morse unary operation with Tau Ceti for adapted fields* (`CH30X`,
`CH30X@3`), the relation between the two differentials. -/
theorem adaptedCochainEquiv_morseUnaryAt (h : IsMorseSmaleGradient g f) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ∀ (hX : IsAdaptedPseudoGradient f (fun y ↦ -mgradient 𝓘(ℝ, E) f y))
      (𝔬 : MorseOrientation f (fun y ↦ -mgradient 𝓘(ℝ, E) f y)) (k : ℕ),
      (adaptedCochainEquiv hf hm R 𝔬 (k + 1)).toLinearMap ∘ₗ morseUnaryAt g hf R k =
        ((-1 : ℤ) ^ (Module.finrank ℝ E + k)) •
          (LinearMap.lcomp R R (hX.signedMorseBoundaryAt 𝔬 hm ℤ k) ∘ₗ
            (adaptedCochainEquiv hf hm R 𝔬 k).toLinearMap) := by
  intro hX 𝔬 k
  classical
  have := hm.finite_criticalPoints.to_subtype
  let : Fintype (criticalPoints 𝓘(ℝ, E) f) := Fintype.ofFinite _
  -- The values of `adaptedCochainEquiv` are the evaluations at the matched orientations.
  have he {j : ℕ} (c : morseCochainsAt g hf R j) x :
      adaptedCochainEquiv hf hm R 𝔬 j c (Finsupp.single x 1) =
        morseCochainsAtEquiv R hm (fun x ↦ Orientation.map _ (unstableTangentChartEquiv g hf
          (hm.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints x.property)
          (𝔬.chart x)).symm (𝔬.orientation x)) j c x := by
    rw [adaptedCochainEquiv_apply_single, morseCochainsAtEquiv_apply]
  -- Compare the values at each critical point `p` of index `k + 1`, as sums over index `k`.
  refine LinearMap.ext fun c ↦ Finsupp.lhom_ext' fun p ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearEquiv.coe_toLinearMap,
    Finsupp.lsingle_apply]
  rw [LinearMap.lcomp_apply', LinearMap.comp_apply,
    IsAdaptedPseudoGradient.apply_signedMorseBoundaryAt_single, he, morseUnaryAt_apply,
    ← Int.cast_smul_eq_zsmul R, LinearEquiv.map_smul, smul_apply, Int.cast_smul_eq_zsmul,
    morseCochainsAtEquiv_morseCoboundaryAt hm _ h, finsum_eq_sum_of_fintype,
    finsum_eq_sum_of_fintype, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [he, morseCoboundaryEntry_eq_neg_one_pow_mul_signedMorseBoundaryCoeff hf hm hX 𝔬, q.property,
    ← zsmul_eq_mul', smul_smul, smul_smul, ← mul_assoc, ← pow_add]
  congr 2
  -- The signs agree: with `n = k + d`, both exponents have the parity of `d`.
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le
    (q.property ▸ manifoldMorseIndex_le_finrank (x := q.val.val))
  rw [hd, Nat.add_sub_cancel_left, neg_one_pow_eq_pow_mod_two,
    neg_one_pow_eq_pow_mod_two (n := k + d + k)]
  congr 1
  rcases Nat.even_or_odd' k with ⟨a, rfl | rfl⟩ <;>
    rcases Nat.even_or_odd' d with ⟨b, rfl | rfl⟩ <;> ring_nf <;> omega

end IsMorseSmaleGradient

end SymplecticGeometry

end
