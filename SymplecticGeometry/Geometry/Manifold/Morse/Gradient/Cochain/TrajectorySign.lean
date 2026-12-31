/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Orientation.Trajectory
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Transversality
import SymplecticGeometry.LinearAlgebra.Orientation.LinearMapSign
import TauCeti.LinearAlgebra.Orientation.Prod

/-!
# Weber's sign of a trajectory of the negative gradient flow

Let `M` be a compact boundaryless manifold modelled on a finite-dimensional real space `E`, `g` a
smooth Riemannian metric on `M`, and `f` a `C²` function. Let `p` and `q` be nondegenerate
critical points of `f` with `ind p = ind q + 1`, with orientations `op` of
`unstableTangent g hf p` and `oq` of `unstableTangent g hf q`, and let `z` be a point of
`W^u(p) ∩ W^s(q)` for the negative gradient flow.

Weber's sign of `z` is the sign (`Orientation.linearMapSign`) of the comparison map
`v ↦ (-df_z v, [v])` (`SymplecticGeometry.negGradientTrajectoryComparison`) from the tangent space
of `W^u(p)` at `z` to `ℝ × T_z M ⧸ T_z W^s(q)`. The source is oriented by the orientation
`SymplecticGeometry.unstableSetOrientation` that `op` induces, and the target by the product
(`Orientation.prod`) of the standard orientation of `ℝ` with the coorientation
`SymplecticGeometry.stableCoorientation` of `W^s(q)` that `oq` induces. The line `ℝ` comes first
and is read through `-df_z`, the direction of the flow. When the negative gradient is
Morse–Smale, the comparison map is an isomorphism, so the sign is `1` or `-1`; it is then the
orientation of the zero-dimensional level slice of `W^u(p) ∩ W^s(q)` through `z`
(`SymplecticGeometry.IsMorseSmaleGradient.unstableSetInterStableSetLevelOrientation`).

This is Weber's characteristic sign [Weber2006, Definition 4.2]. Weber splits the tangent space of
`W^u(p)` along the trajectory as the line of `-∇f`, first, followed by the normal space of
`W^s(q)`, and the comparison map sends `-∇f z` to `(‖∇f z‖², 0)`. Weber orients unstable
manifolds only at critical points of positive index. Here `oq` may be either orientation of the
zero space at a minimum `q`, and Weber's sign is the one for the positive orientation.

## Main definitions

* `SymplecticGeometry.weberSign`: Weber's sign of a point of `W^u(p) ∩ W^s(q)`.

## Main results

* `SymplecticGeometry.IsMorseSmaleGradient.weberSign_eq_one_or_eq_neg_one`: for a Morse–Smale
  negative gradient, the sign is `±1`;
* `SymplecticGeometry.weberSign_neg_left`, `SymplecticGeometry.weberSign_neg_right`: it reverses
  with `op` and with `oq`;
* `SymplecticGeometry.weberSign_negGradientFlow`: it is constant along each trajectory;
* `SymplecticGeometry.IsMorseSmaleGradient.weberSign_eq_one_iff`,
  `SymplecticGeometry.IsMorseSmaleGradient.weberSign_eq_neg_one_iff`: in index difference one, the
  sign is the orientation of the zero-dimensional level slice through `z`.

## Implementation notes

The definition follows Tau Ceti's `TauCeti.IsAdaptedPseudoGradient.trajectorySign`
(`TauCeti.Geometry.Manifold.Morse.Boundary.Sign`), the sign for an adapted pseudo-gradient read in
Morse charts and through `df`: the same `Orientation.linearMapSign` of a comparison map, with
the line `ℝ` first in the product orientation of the target. Its basic lemmas follow Tau Ceti's:
`weberSign_def`, `weberSign_of_bijective`, `weberSign_of_not_bijective`,
`IsMorseSmaleGradient.weberSign_eq_one_or_eq_neg_one`, `weberSign_neg_left` and
`weberSign_neg_right` those of `trajectorySign_def`, `trajectorySign_of_bijective`,
`trajectorySign_of_not_bijective`, `trajectorySign_eq_one_or_eq_neg_one`,
`trajectorySign_neg_left` and `trajectorySign_neg_right`. The proof of
`SymplecticGeometry.weberSign_negGradientFlow` follows that of Tau Ceti's
`TauCeti.IsAdaptedPseudoGradient.trajectorySign_flow`: the derivative of the flow carries the
orientations at `z` to those at its image, and the two comparison maps then differ only in their
first component, which is positive on the velocity at both points, so that they have the same
sign (`Orientation.linearMapSign_prod_eq_of_mul_pos`).

## References

* [J. Weber, *The Morse–Witten complex via dynamical systems*, Expo. Math. 24 (2006),
  127–159][Weber2006], §3.4 and Proposition 3.10 (the induced orientations of the connecting
  manifolds), Definition 4.2 (the characteristic sign of a trajectory).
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
  (hp : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p)
  (hq : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f q)
  (op : Orientation ℝ (unstableTangent g hf p) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f p)))
  (oq : Orientation ℝ (unstableTangent g hf q) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f q)))
  (hpq : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q + 1)

variable (g) in
/-- **Weber's sign of a trajectory.** For nondegenerate critical points `p` and `q` with
`ind p = ind q + 1`, orientations `op` and `oq` of their unstable tangent spaces, and a point `z`
of `W^u(p) ∩ W^s(q)`, the sign (`Orientation.linearMapSign`) of the comparison map
`v ↦ (-df_z v, [v])` from the tangent space of `W^u(p)` at `z`, oriented by
`unstableSetOrientation g hf hp op`, to `ℝ × T_z M ⧸ T_z W^s(q)`, oriented by the standard
orientation of `ℝ` followed by the coorientation `stableCoorientation g hf hq oq` of `W^s(q)`.
It is `0` when the comparison map is not an isomorphism. This is Weber's characteristic sign
[Weber2006, Definition 4.2] at `z`, which Weber defines only for the positive orientation at a
minimum `q`. -/
noncomputable def weberSign
    (hz : z ∈ (negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q) : ℤ :=
  Orientation.linearMapSign
    (Orientation.reindex ℝ _ (finCongr (hpq.trans (add_comm _ _)))
      (unstableSetOrientation g hf hp op hz.1))
    ((Module.Basis.singleton (Fin 1) ℝ).orientation.prod (stableCoorientation g hf hq oq hz.2)
      (Module.finrank_self ℝ)
      (finrank_quotient_span_mtangentConeAt_stableSet_negGradientFlow g hf hq hz.2))
    (negGradientTrajectoryComparison g hf p q z)

/-- The defining formula of `SymplecticGeometry.weberSign`. -/
theorem weberSign_def
    (hz : z ∈ (negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q) :
    weberSign g hf hp hq op oq hpq hz =
      Orientation.linearMapSign
        (Orientation.reindex ℝ _ (finCongr (hpq.trans (add_comm _ _)))
          (unstableSetOrientation g hf hp op hz.1))
        ((Module.Basis.singleton (Fin 1) ℝ).orientation.prod
          (stableCoorientation g hf hq oq hz.2) (Module.finrank_self ℝ)
          (finrank_quotient_span_mtangentConeAt_stableSet_negGradientFlow g hf hq hz.2))
        (negGradientTrajectoryComparison g hf p q z) :=
  (rfl)

open scoped Classical in
/-- Where the comparison map is an isomorphism, Weber's sign is `1` if the isomorphism carries
the orientation of the tangent space of `W^u(p)` to that of `ℝ × T_z M ⧸ T_z W^s(q)`, and `-1`
otherwise. -/
theorem weberSign_of_bijective
    (hz : z ∈ (negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q)
    (hL : Function.Bijective (negGradientTrajectoryComparison g hf p q z)) :
    weberSign g hf hp hq op oq hpq hz =
      if Orientation.map _ (LinearEquiv.ofBijective _ hL)
          (Orientation.reindex ℝ _ (finCongr (hpq.trans (add_comm _ _)))
            (unstableSetOrientation g hf hp op hz.1)) =
        (Module.Basis.singleton (Fin 1) ℝ).orientation.prod
          (stableCoorientation g hf hq oq hz.2) (Module.finrank_self ℝ)
          (finrank_quotient_span_mtangentConeAt_stableSet_negGradientFlow g hf hq hz.2)
      then 1 else -1 :=
  Orientation.linearMapSign_of_bijective hL

/-- Where the comparison map is not an isomorphism, Weber's sign is `0`. -/
theorem weberSign_of_not_bijective
    (hz : z ∈ (negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q)
    (hL : ¬Function.Bijective (negGradientTrajectoryComparison g hf p q z)) :
    weberSign g hf hp hq op oq hpq hz = 0 :=
  Orientation.linearMapSign_of_not_bijective hL

/-- **Reversing the orientation of `p` reverses Weber's sign.** -/
@[simp]
theorem weberSign_neg_left
    (hz : z ∈ (negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q) :
    weberSign g hf hp hq (-op) oq hpq hz = -weberSign g hf hp hq op oq hpq hz := by
  rw [weberSign_def, weberSign_def, unstableSetOrientation_neg, Orientation.reindex_neg,
    Orientation.linearMapSign_neg_left (by
      rw [Fintype.card_fin, finrank_prod_quotient_span_mtangentConeAt_stableSet g hf hq hz.2])]

/-- **Reversing the orientation of `q` reverses Weber's sign.** -/
@[simp]
theorem weberSign_neg_right
    (hz : z ∈ (negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q) :
    weberSign g hf hp hq op (-oq) hpq hz = -weberSign g hf hp hq op oq hpq hz := by
  rw [weberSign_def, weberSign_def, stableCoorientation_neg, Orientation.prod_neg_right,
    Orientation.linearMapSign_neg_right (by
      rw [Fintype.card_fin, finrank_prod_quotient_span_mtangentConeAt_stableSet g hf hq hz.2])]

/-- **Weber's sign is constant along a trajectory.** The sign at the image of `z` under the
negative gradient flow at any time `t` is the sign at `z`. -/
theorem weberSign_negGradientFlow
    (hz : z ∈ (negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q)
    (t : ℝ) :
    weberSign g hf hp hq op oq hpq (Flow.isInvariant_unstableSet_inter_stableSet _ p q t hz) =
      weberSign g hf hp hq op oq hpq hz := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  have hzt := Flow.isInvariant_unstableSet_inter_stableSet _ p q t hz
  have hne : p ≠ q := by rintro rfl; omega
  set eV := unstableSetTangentEquiv g hf p t z
  set eW := Flow.mfderivQuotientEquiv _ (contMDiff_negGradientFlow_apply g hf le_rfl hf)
    one_ne_zero (Flow.isInvariant_stableSet _ q) t rfl
  set n := (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).stableSet q) z)).mkQ ∘ₗ
    (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet p) z)).subtype
  set a := (LinearMap.fst ℝ ℝ _ ∘ₗ
    negGradientTrajectoryComparison g hf p q (negGradientFlow g hf t z)) ∘ₗ eV.toLinearMap
  -- The comparison map at the image of `z`, read through the derivative of the flow, keeps the
  -- second component of the comparison map at `z`.
  have h₂ : _ = eW.toLinearMap ∘ₗ n :=
    mkQ_comp_subtype_unstableSet_comp_unstableSetTangentEquiv (p := p) (q := q) (z := z) g hf t
  have hL (v : Submodule.span ℝ
      (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet p) z)) :
      negGradientTrajectoryComparison g hf p q (negGradientFlow g hf t z) (eV v) =
        (LinearEquiv.refl ℝ ℝ).prodCongr eW ((a.prod n) v) := by
    rw [negGradientTrajectoryComparison_eq_prod hf p q (negGradientFlow g hf t z),
      LinearMap.prod_apply, LinearEquiv.prodCongr_apply, LinearMap.prod_apply]
    exact Prod.ext rfl (LinearMap.congr_fun h₂ v)
  have hprod : (Module.Basis.singleton (Fin 1) ℝ).orientation.prod
      (stableCoorientation g hf hq oq hzt.2) (Module.finrank_self ℝ)
      (finrank_quotient_span_mtangentConeAt_stableSet_negGradientFlow g hf hq hzt.2) =
      Orientation.map _ ((LinearEquiv.refl ℝ ℝ).prodCongr eW)
        ((Module.Basis.singleton (Fin 1) ℝ).orientation.prod
          (stableCoorientation g hf hq oq hz.2) (Module.finrank_self ℝ)
          (finrank_quotient_span_mtangentConeAt_stableSet_negGradientFlow g hf hq hz.2)) := by
    rw [Orientation.map_prod, Orientation.map_refl, stableCoorientation_negGradientFlow]
    rfl
  -- The velocity `-∇f z` is tangent to `W^u(p) ∩ W^s(q)`; both first components are positive
  -- on it.
  have hv := neg_mgradient_mem_span_mtangentConeAt_unstableSet_inter_stableSet g hf hz
  set v : Submodule.span ℝ
      (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet p) z) :=
    ⟨_, span_mtangentConeAt_unstableSet_inter_stableSet_le_unstableSet hf hv⟩
  have hnv : n v = 0 := by
    simp only [n, LinearMap.coe_comp, Function.comp_apply, Submodule.subtype_apply,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Submodule.span_mono (mtangentConeAt_mono inter_subset_right z) hv
  have hav : a v = -mvfderiv 𝓘(ℝ, E) f (negGradientFlow g hf t z)
      (-mgradient 𝓘(ℝ, E) f (negGradientFlow g hf t z)) := by
    simp only [a, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearMap.fst_apply, negGradientTrajectoryComparison_apply, eV,
      unstableSetTangentEquiv_apply, v]
    rw [mfderiv_negGradientFlow_apply_neg_mgradient]
  have hbv : (LinearMap.fst ℝ ℝ _ ∘ₗ negGradientTrajectoryComparison g hf p q z) v =
      -mvfderiv 𝓘(ℝ, E) f z (-mgradient 𝓘(ℝ, E) f z) := by
    rw [LinearMap.comp_apply, negGradientTrajectoryComparison_apply, LinearMap.fst_apply]
  have h₁ :=
    mvfderiv_apply_neg_mgradient_lt_zero_of_mem_unstableSet_inter_stableSet_negGradientFlow g hf
      hne hz
  have h₂ :=
    mvfderiv_apply_neg_mgradient_lt_zero_of_mem_unstableSet_inter_stableSet_negGradientFlow g hf
      hne hzt
  rw [weberSign_def, weberSign_def, hprod,
    ← orientation_map_unstableSetTangentEquiv_unstableSetOrientation g hf hp op hz.1 t,
    ← Orientation.map_reindex, Orientation.linearMapSign_map_map _ _ hL,
    negGradientTrajectoryComparison_eq_prod hf p q z]
  exact Orientation.linearMapSign_prod_eq_of_mul_pos
    (by
      rw [Fintype.card_fin, finrank_prod_quotient_span_mtangentConeAt_stableSet g hf hq hz.2]) hnv
    (by rw [hav, hbv]; exact mul_pos (neg_pos.2 h₂) (neg_pos.2 h₁))

namespace IsMorseSmaleGradient

variable (h : IsMorseSmaleGradient g f)
include h

/-- **For a Morse–Smale negative gradient, Weber's sign is `±1`**, the comparison map being an
isomorphism (`SymplecticGeometry.IsMorseSmaleGradient.bijective_negGradientTrajectoryComparison`).
-/
theorem weberSign_eq_one_or_eq_neg_one
    (hz : z ∈ (negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q) :
    weberSign g hf hp hq op oq hpq hz = 1 ∨ weberSign g hf hp hq op oq hpq hz = -1 :=
  Orientation.linearMapSign_eq_one_or_eq_neg_one_of_bijective
    (h.bijective_negGradientTrajectoryComparison hf hp hq hpq hz)

/-- **In index difference one, Weber's sign is `1` exactly when the level slice is positively
oriented.** When `ind p = 0 + 1 + ind q`, `weberSign` at a point `z` of the level slice
`W^u(p) ∩ W^s(q) ∩ f ⁻¹' {c}` is `1` exactly when the orientation of the zero tangent space of
the level slice at `z` is the positive one. -/
theorem weberSign_eq_one_iff {c : ℝ}
    (hk₀ : manifoldMorseIndex 𝓘(ℝ, E) f p = 0 + 1 + manifoldMorseIndex 𝓘(ℝ, E) f q)
    (hz : z ∈ (negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q ∩
      f ⁻¹' {c}) :
    weberSign g hf hp hq op oq (by omega) hz.1 = 1 ↔
      h.unstableSetInterStableSetLevelOrientation hf hp hq op oq hk₀ hz = positiveOrientation :=
  (h.unstableSetInterStableSetLevelOrientation_eq_positiveOrientation_iff hf hp hq op oq hk₀
    hz).symm

/-- **In index difference one, Weber's sign is `-1` exactly when the level slice is negatively
oriented.** When `ind p = 0 + 1 + ind q`, `weberSign` at a point `z` of the level slice
`W^u(p) ∩ W^s(q) ∩ f ⁻¹' {c}` is `-1` exactly when the orientation of the zero tangent space of
the level slice at `z` is the negative of the positive one. -/
theorem weberSign_eq_neg_one_iff {c : ℝ}
    (hk₀ : manifoldMorseIndex 𝓘(ℝ, E) f p = 0 + 1 + manifoldMorseIndex 𝓘(ℝ, E) f q)
    (hz : z ∈ (negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q ∩
      f ⁻¹' {c}) :
    weberSign g hf hp hq op oq (by omega) hz.1 = -1 ↔
      h.unstableSetInterStableSetLevelOrientation hf hp hq op oq hk₀ hz = -positiveOrientation :=
  (h.unstableSetInterStableSetLevelOrientation_eq_neg_positiveOrientation_iff hf hp hq op oq hk₀
    hz).symm

end IsMorseSmaleGradient

end SymplecticGeometry

end
