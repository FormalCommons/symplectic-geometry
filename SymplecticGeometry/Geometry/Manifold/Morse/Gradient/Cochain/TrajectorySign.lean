/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Orientation.Trajectory
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Transversality
import SymplecticGeometry.LinearAlgebra.Orientation.IntersectionLine
import SymplecticGeometry.LinearAlgebra.Orientation.LinearMapSign
import TauCeti.LinearAlgebra.Orientation.Prod

/-!
# Weber's and Mescher's signs of a trajectory of the negative gradient flow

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

Mescher's sign of `z` (`SymplecticGeometry.mescherSign`) compares the velocity `-∇f z` with an
orientation of the line `T_z W^u(p) ∩ T_z W^s(q)`. Fix an orientation `oM` of `T_z M`. The tangent
space `T_z W^s(q)` is oriented (`SymplecticGeometry.stableSetOrientation`) so that, followed by the
coorientation `stableCoorientation`, it gives `oM` (`Orientation.shortExactLeft`). If the two
tangent spaces span `T_z M`, the sum map `(a, b) ↦ a + b` from `T_z W^u(p) × T_z W^s(q)` onto
`T_z M` (`SymplecticGeometry.unstableStableTangentSum`) has as kernel
the line `T_z W^u(p) ∩ T_z W^s(q)`, embedded by `v ↦ (v, -v)`, and the kernel is oriented
(`SymplecticGeometry.mescherOrientation`) so that, followed by `oM`, it gives the product
orientation of `T_z W^u(p) × T_z W^s(q)`. The sign is `1` when `(-∇f z, ∇f z)` is a positive basis
of the kernel and `-1` when it is a negative one; it is `0` where the sets are not transverse.
Reversing `oM` reverses both the orientation of `T_z W^s(q)` and that of `T_z M`, so the sign does
not depend on `oM` (`SymplecticGeometry.mescherSign_eq_of_orientation`). This is the convention
that [Mescher2016, Appendix A.1] uses for the signs of rigid trajectories, with the orientation of
`T_z W^s(q)` read from Weber's coorientation and a pointwise orientation of `T_z M` in place of an
orientation of `M`.

The two signs differ by `(-1) ^ (k * (n - k))`, where `k = ind q` and `n = dim M`
(`SymplecticGeometry.mescherSign_eq_neg_one_pow_mul_weberSign`). In Weber's convention
[Weber2006, Proposition 3.10] the tangent space of `W^u(p)` is compared with the velocity
followed by lifts of the normal space of `W^s(q)`; in Mescher's [Mescher2016, Appendix A.1] the
velocity spans the kernel of the sum map, oriented against the product orientation of
`T_z W^u(p) × T_z W^s(q)`. Comparing the two bases transposes a block of `k` lifted normal vectors
with a basis of `T_z W^s(q)`, of `n - k` vectors, which gives the factor. Neither source states the
relation itself. Both signs vanish where `W^u(p)` and `W^s(q)` are not transverse at `z`, so it
holds without a Morse–Smale hypothesis, and at a minimum `q` it holds for both orientations of the
zero space, both signs reversing with `oq`. The linear algebra is
`Orientation.linearMapSign_toSpanSingleton_shortExactLeft_eq_neg_one_pow_mul`, applied to
`U = T_z W^u(p)`, `S = T_z W^s(q)`, the form `-df_z` and the vector `-∇f z`. With
`SymplecticGeometry.weberSign_negGradientFlow` it shows that Mescher's sign is constant along each
trajectory (`SymplecticGeometry.mescherSign_negGradientFlow`).

Mescher's sign gives the map of orientation lines `o(q) → o(p)` along the trajectory through `z`
(`SymplecticGeometry.trajectoryLineMap`), in the direction of a coboundary: it sends `a` to the
function `op ↦ ε(op, oq) • a oq`, which does not depend on `oq` since both factors change sign
with it. Outside the hypotheses above it is `0`, so that it can be summed over all points `z`.

## Main definitions

* `SymplecticGeometry.weberSign`: Weber's sign of a point of `W^u(p) ∩ W^s(q)`.
* `SymplecticGeometry.stableSetOrientation`: the orientation of `T_z W^s(q)` induced by the
  coorientation and an orientation of `T_z M`.
* `SymplecticGeometry.unstableStableTangentSum`, `SymplecticGeometry.mescherOrientation`: the sum
  map `T_z W^u(p) × T_z W^s(q) → T_z M` and Mescher's orientation of its kernel.
* `SymplecticGeometry.mescherSign`: Mescher's sign of a point of `W^u(p) ∩ W^s(q)`.
* `SymplecticGeometry.trajectoryLineMap`: the map of orientation lines `o(q) → o(p)` at a point of
  `W^u(p) ∩ W^s(q)`, given by Mescher's sign.

## Main results

* `SymplecticGeometry.IsMorseSmaleGradient.weberSign_eq_one_or_eq_neg_one`: for a Morse–Smale
  negative gradient, the sign is `±1`;
* `SymplecticGeometry.weberSign_neg_left`, `SymplecticGeometry.weberSign_neg_right`: it reverses
  with `op` and with `oq`;
* `SymplecticGeometry.weberSign_negGradientFlow`: it is constant along each trajectory;
* `SymplecticGeometry.IsMorseSmaleGradient.weberSign_eq_one_iff`,
  `SymplecticGeometry.IsMorseSmaleGradient.weberSign_eq_neg_one_iff`: in index difference one, the
  sign is the orientation of the zero-dimensional level slice through `z`;
* `SymplecticGeometry.IsMorseSmaleGradient.mescherSign_eq_one_or_eq_neg_one`: for a Morse–Smale
  negative gradient, Mescher's sign is `±1`;
* `SymplecticGeometry.mescherSign_of_surjective`: where the sets meet transversally, it is `1`
  exactly when the velocity is a positive basis of the kernel of the sum map;
* `SymplecticGeometry.mescherSign_of_not_surjective`,
  `SymplecticGeometry.weberSign_of_not_surjective`: where the sets are not transverse at `z`, both
  signs are `0`;
* `SymplecticGeometry.mescherSign_eq_of_orientation`: it does not depend on the orientation of
  `T_z M`;
* `SymplecticGeometry.mescherSign_neg_left`, `SymplecticGeometry.mescherSign_neg_right`: it
  reverses with `op` and with `oq`;
* `SymplecticGeometry.mescherSign_eq_neg_one_pow_mul_weberSign`: Mescher's sign is
  `(-1) ^ (ind q * (n - ind q))` times Weber's;
* `SymplecticGeometry.mescherSign_negGradientFlow`: Mescher's sign is constant along each
  trajectory;
* `SymplecticGeometry.trajectoryLineMap_apply`: the trajectory map, read with any orientations
  at both ends;
* `SymplecticGeometry.trajectoryLineMap_negGradientFlow`: it is constant along each trajectory.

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

`SymplecticGeometry.trajectoryLineMap` is built as Tau Ceti's
`TauCeti.IsAdaptedPseudoGradient.trajectoryLineMap`
(`TauCeti.Geometry.Manifold.Morse.Boundary.OrientationLine.Basic`) is, with the direction
reversed and Mescher's sign in place of a signed count of trajectories: the value is computed
with one fixed orientation, and `SymplecticGeometry.trajectoryLineMap_apply` follows the proof of
`TauCeti.IsAdaptedPseudoGradient.trajectoryLineMap_apply`, comparing any orientation with it.

## References

* [J. Weber, *The Morse–Witten complex via dynamical systems*, Expo. Math. 24 (2006),
  127–159][Weber2006], §3.4 and Proposition 3.10 (the induced orientations of the connecting
  manifolds), Definition 4.2 (the characteristic sign of a trajectory).
* [S. Mescher, *Perturbed gradient flow trees and A∞-algebra structures on Morse cochain
  complexes*, arXiv:1611.07916][Mescher2016], Appendix A.1 (the orientation conventions for
  Mescher's sign).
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

/-! ### Mescher's sign -/

variable (g) in
/-- **The orientation of the stable set at a point.** For a nondegenerate critical point `q`, an
orientation `oq` of its unstable tangent space, a point `z` of `W^s(q)` and an orientation `oM`
of `T_z M`, the orientation of the tangent space `T_z W^s(q)` (the span of the tangent cone of
`W^s(q)` at `z`) for which `oM` is the subspace-first orientation (`Orientation.shortExact`) of
`0 → T_z W^s(q) → T_z M → T_z M ⧸ T_z W^s(q) → 0` with the coorientation
`stableCoorientation g hf hq oq hz` on the quotient. -/
noncomputable def stableSetOrientation (hz : z ∈ (negGradientFlow g hf).stableSet q)
    (oM : Orientation ℝ E (Fin (Module.finrank ℝ E))) :
    Orientation ℝ
      (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).stableSet q) z))
      (Fin (Module.finrank ℝ E - manifoldMorseIndex 𝓘(ℝ, E) f q)) :=
  Orientation.shortExactLeft (Submodule.injective_subtype _)
    (LinearMap.exact_subtype_mkQ _)
    (Submodule.mkQ_surjective _)
    (finrank_span_mtangentConeAt_stableSet_negGradientFlow g hf hq hz)
    (finrank_quotient_span_mtangentConeAt_stableSet_negGradientFlow g hf hq hz)
    (oM.reindex ℝ _ (finCongr (Nat.sub_add_cancel manifoldMorseIndex_le_finrank).symm))
    (stableCoorientation g hf hq oq hz)

/-- The defining property of `SymplecticGeometry.stableSetOrientation`: with the coorientation
of `W^s(q)` on the quotient, it induces the given orientation of `T_z M`. -/
theorem shortExact_stableSetOrientation (hz : z ∈ (negGradientFlow g hf).stableSet q)
    (oM : Orientation ℝ E (Fin (Module.finrank ℝ E))) :
    Orientation.shortExact (Submodule.injective_subtype _)
        (LinearMap.exact_subtype_mkQ _)
        (Submodule.mkQ_surjective _) (stableSetOrientation g hf hq oq hz oM)
        (stableCoorientation g hf hq oq hz)
        (finrank_span_mtangentConeAt_stableSet_negGradientFlow g hf hq hz)
        (finrank_quotient_span_mtangentConeAt_stableSet_negGradientFlow g hf hq hz) =
      oM.reindex ℝ _ (finCongr (Nat.sub_add_cancel manifoldMorseIndex_le_finrank).symm) :=
  Orientation.shortExact_shortExactLeft _ _ _ _ _ _ _

/-- Reversing the orientation of `q` reverses the orientation of the stable set. -/
@[simp]
theorem stableSetOrientation_neg_left (hz : z ∈ (negGradientFlow g hf).stableSet q)
    (oM : Orientation ℝ E (Fin (Module.finrank ℝ E))) :
    stableSetOrientation g hf hq (-oq) hz oM = -stableSetOrientation g hf hq oq hz oM := by
  rw [stableSetOrientation, stableSetOrientation, stableCoorientation_neg,
    Orientation.shortExactLeft_neg_right]

/-- Reversing the orientation of `T_z M` reverses the orientation of the stable set. -/
@[simp]
theorem stableSetOrientation_neg_right (hz : z ∈ (negGradientFlow g hf).stableSet q)
    (oM : Orientation ℝ E (Fin (Module.finrank ℝ E))) :
    stableSetOrientation g hf hq oq hz (-oM) = -stableSetOrientation g hf hq oq hz oM := by
  rw [stableSetOrientation, stableSetOrientation, Orientation.reindex_neg,
    Orientation.shortExactLeft_neg_left]

variable (g) in
/-- The sum map `T_z W^u(p) × T_z W^s(q) → T_z M`, `(a, b) ↦ a + b`, on the tangent spaces (spans
of the tangent cones) of the unstable set of `p` and of the stable set of `q` at `z`. Its kernel
is `T_z W^u(p) ∩ T_z W^s(q)`, embedded by `v ↦ (v, -v)`. -/
noncomputable def unstableStableTangentSum (p q z : M) :
    Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet p) z) ×
        Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).stableSet q) z) →ₗ[ℝ]
      E :=
  (Submodule.span ℝ
      (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet p) z)).subtype.coprod
    (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).stableSet q) z)).subtype

/-- The sum map adds the two components. -/
@[simp]
theorem unstableStableTangentSum_apply (p q z : M)
    (x : Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet p) z) ×
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).stableSet q) z)) :
    unstableStableTangentSum g hf p q z x = (x.1 : E) + x.2 :=
  (rfl)

/-- The sum map is onto exactly when the tangent spaces of `W^u(p)` and `W^s(q)` at `z` span
`T_z M`, that is, when the two sets meet transversally at `z`. -/
theorem surjective_unstableStableTangentSum_iff (p q z : M) :
    Function.Surjective (unstableStableTangentSum g hf p q z) ↔
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet p) z) ⊔
        Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).stableSet q) z) = ⊤ := by
  rw [← LinearMap.range_eq_top, unstableStableTangentSum, LinearMap.range_coprod,
    Submodule.range_subtype, Submodule.range_subtype]

include hp hq hpq in
/-- **The kernel of the sum map is a line.** When the sum map is onto and `ind p = ind q + 1`,
the kernel of `unstableStableTangentSum g hf p q z` has dimension one. -/
theorem finrank_ker_unstableStableTangentSum
    (hz : z ∈ (negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q)
    (h : Function.Surjective (unstableStableTangentSum g hf p q z)) :
    Module.finrank ℝ (LinearMap.ker (unstableStableTangentSum g hf p q z)) = 1 := by
  have h₁ := (LinearMap.exact_subtype_ker_map _).finrank_eq_add (Submodule.injective_subtype _) h
  have h₂ : manifoldMorseIndex 𝓘(ℝ, E) f q ≤ Module.finrank ℝ E := manifoldMorseIndex_le_finrank
  rw [Module.finrank_prod, finrank_span_mtangentConeAt_unstableSet_negGradientFlow g hf hp hz.1,
    finrank_span_mtangentConeAt_stableSet_negGradientFlow g hf hq hz.2] at h₁
  omega

variable (g) in
/-- **Mescher's orientation of `T_z W^u(p) ∩ T_z W^s(q)`.** Given an orientation `oM` of `T_z M`,
and assuming the sum map `unstableStableTangentSum g hf p q z` is onto, the orientation of its
kernel for which the subspace-first orientation (`Orientation.shortExact`) of
`0 → ker → T_z W^u(p) × T_z W^s(q) → T_z M → 0`, with `oM` on `T_z M`, is the product
orientation of `unstableSetOrientation g hf hp op` and `stableSetOrientation g hf hq oq oM`. It
does not depend on `oM` (`SymplecticGeometry.mescherOrientation_eq_of_orientation`). -/
noncomputable def mescherOrientation
    (hz : z ∈ (negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q)
    (oM : Orientation ℝ E (Fin (Module.finrank ℝ E)))
    (h : Function.Surjective (unstableStableTangentSum g hf p q z)) :
    Orientation ℝ (LinearMap.ker (unstableStableTangentSum g hf p q z)) (Fin 1) :=
  Orientation.shortExactLeft (Submodule.injective_subtype _) (LinearMap.exact_subtype_ker_map _) h
    (finrank_ker_unstableStableTangentSum hf hp hq hpq hz h) (rfl : _ = Module.finrank ℝ E)
    (Orientation.reindex ℝ _
      (finCongr (by have := manifoldMorseIndex_le_finrank (I := 𝓘(ℝ, E)) (f := f) (x := q); omega))
      ((unstableSetOrientation g hf hp op hz.1).prod (stableSetOrientation g hf hq oq hz.2 oM)
        (finrank_span_mtangentConeAt_unstableSet_negGradientFlow g hf hp hz.1)
        (finrank_span_mtangentConeAt_stableSet_negGradientFlow g hf hq hz.2)))
    oM

/-- The defining property of `SymplecticGeometry.mescherOrientation`: with `oM` on `T_z M`, it
induces the product orientation of `T_z W^u(p) × T_z W^s(q)`. -/
theorem shortExact_mescherOrientation
    (hz : z ∈ (negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q)
    (oM : Orientation ℝ E (Fin (Module.finrank ℝ E)))
    (h : Function.Surjective (unstableStableTangentSum g hf p q z)) :
    Orientation.shortExact (Submodule.injective_subtype _) (LinearMap.exact_subtype_ker_map _) h
        (mescherOrientation g hf hp hq op oq hpq hz oM h) oM
        (finrank_ker_unstableStableTangentSum hf hp hq hpq hz h) (rfl : _ = Module.finrank ℝ E) =
      Orientation.reindex ℝ _
        (finCongr (by
          have := manifoldMorseIndex_le_finrank (I := 𝓘(ℝ, E)) (f := f) (x := q); omega))
        ((unstableSetOrientation g hf hp op hz.1).prod (stableSetOrientation g hf hq oq hz.2 oM)
          (finrank_span_mtangentConeAt_unstableSet_negGradientFlow g hf hp hz.1)
          (finrank_span_mtangentConeAt_stableSet_negGradientFlow g hf hq hz.2)) :=
  Orientation.shortExact_shortExactLeft _ _ _ _ _ _ _

/-- **Mescher's orientation does not depend on the orientation of `T_z M`.** Reversing `oM`
reverses both the orientation of `T_z W^s(q)` and that of the quotient `T_z M`. -/
theorem mescherOrientation_eq_of_orientation
    (hz : z ∈ (negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q)
    (oM oM' : Orientation ℝ E (Fin (Module.finrank ℝ E)))
    (h : Function.Surjective (unstableStableTangentSum g hf p q z)) :
    mescherOrientation g hf hp hq op oq hpq hz oM h =
      mescherOrientation g hf hp hq op oq hpq hz oM' h := by
  rcases oM'.eq_or_eq_neg oM (Nat.card_fin _) with rfl | rfl
  · rfl
  · rw [mescherOrientation, mescherOrientation, stableSetOrientation_neg_right,
      Orientation.prod_neg_right, Orientation.reindex_neg, Orientation.shortExactLeft_neg_left,
      Orientation.shortExactLeft_neg_right]
    exact (neg_neg (G := Orientation ℝ (LinearMap.ker (unstableStableTangentSum g hf p q z))
      (Fin 1)) _).symm

/-- Reversing the orientation of `p` reverses Mescher's orientation. -/
@[simp]
theorem mescherOrientation_neg_left
    (hz : z ∈ (negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q)
    (oM : Orientation ℝ E (Fin (Module.finrank ℝ E)))
    (h : Function.Surjective (unstableStableTangentSum g hf p q z)) :
    mescherOrientation g hf hp hq (-op) oq hpq hz oM h =
      -mescherOrientation g hf hp hq op oq hpq hz oM h := by
  rw [mescherOrientation, mescherOrientation, unstableSetOrientation_neg,
    Orientation.prod_neg_left, Orientation.reindex_neg, Orientation.shortExactLeft_neg_left]

/-- Reversing the orientation of `q` reverses Mescher's orientation. -/
@[simp]
theorem mescherOrientation_neg_right
    (hz : z ∈ (negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q)
    (oM : Orientation ℝ E (Fin (Module.finrank ℝ E)))
    (h : Function.Surjective (unstableStableTangentSum g hf p q z)) :
    mescherOrientation g hf hp hq op (-oq) hpq hz oM h =
      -mescherOrientation g hf hp hq op oq hpq hz oM h := by
  rw [mescherOrientation, mescherOrientation, stableSetOrientation_neg_left,
    Orientation.prod_neg_right, Orientation.reindex_neg, Orientation.shortExactLeft_neg_left]

variable (g) in
/-- The velocity `-∇f z` of the trajectory through a point `z` of `W^u(p) ∩ W^s(q)`, as the
element `(-∇f z, ∇f z)` of the kernel of the sum map `unstableStableTangentSum g hf p q z`. -/
noncomputable def mescherVelocity
    (hz : z ∈ (negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q) :
    LinearMap.ker (unstableStableTangentSum g hf p q z) :=
  letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  ⟨(⟨-mgradient 𝓘(ℝ, E) f z, span_mtangentConeAt_unstableSet_inter_stableSet_le_unstableSet hf
      (neg_mgradient_mem_span_mtangentConeAt_unstableSet_inter_stableSet g hf hz)⟩,
    ⟨mgradient 𝓘(ℝ, E) f z, neg_neg (mgradient 𝓘(ℝ, E) f z) ▸ neg_mem
      (Submodule.span_mono (mtangentConeAt_mono inter_subset_right z)
        (neg_mgradient_mem_span_mtangentConeAt_unstableSet_inter_stableSet g hf hz))⟩),
    by rw [LinearMap.mem_ker, unstableStableTangentSum_apply]; exact neg_add_cancel _⟩

/-- The first component of `SymplecticGeometry.mescherVelocity` is the velocity `-∇f z`. -/
@[simp]
theorem coe_fst_mescherVelocity
    (hz : z ∈ (negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ((mescherVelocity g hf hz).val.1 : E) = -mgradient 𝓘(ℝ, E) f z :=
  (rfl)

/-- The second component of `SymplecticGeometry.mescherVelocity` is `∇f z`. -/
@[simp]
theorem coe_snd_mescherVelocity
    (hz : z ∈ (negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ((mescherVelocity g hf hz).val.2 : E) = mgradient 𝓘(ℝ, E) f z :=
  (rfl)

/-- The velocity does not vanish on a trajectory between different critical points. -/
theorem mescherVelocity_ne_zero (hne : p ≠ q)
    (hz : z ∈ (negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q) :
    mescherVelocity g hf hz ≠ 0 := by
  intro h0
  have h := congrArg (fun x : LinearMap.ker (unstableStableTangentSum g hf p q z) ↦
    (x.val.2 : E)) h0
  exact mgradient_ne_zero_of_mem_unstableSet_inter_stableSet_negGradientFlow g hf hne hz h

include hp hq hpq in
/-- Where the sum map is onto, `t ↦ t • (-∇f z, ∇f z)` is an isomorphism from `ℝ` onto its
kernel: the velocity is nonzero and the kernel is a line. -/
theorem bijective_toSpanSingleton_mescherVelocity
    (hz : z ∈ (negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q)
    (h : Function.Surjective (unstableStableTangentSum g hf p q z)) :
    Function.Bijective (LinearMap.toSpanSingleton ℝ _ (mescherVelocity g hf hz)) := by
  have hne : p ≠ q := by rintro rfl; omega
  have hi : Function.Injective (LinearMap.toSpanSingleton ℝ _ (mescherVelocity g hf hz)) :=
    LinearMap.ker_eq_bot.1 (LinearMap.ker_toSpanSingleton ℝ (mescherVelocity_ne_zero hf hne hz))
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
    rw [Module.finrank_self, finrank_ker_unstableStableTangentSum hf hp hq hpq hz h])).1 hi⟩

variable (g) in
open scoped Classical in
/-- **Mescher's sign of a trajectory.** For nondegenerate critical points `p` and `q` with
`ind p = ind q + 1`, orientations `op` and `oq` of their unstable tangent spaces, and a point `z`
of `W^u(p) ∩ W^s(q)` at which the two sets meet transversally, the sign
(`Orientation.linearMapSign`) of `t ↦ t • (-∇f z, ∇f z)` from `ℝ`, with its standard orientation,
to the line `T_z W^u(p) ∩ T_z W^s(q)` with Mescher's orientation `mescherOrientation`, for a fixed
orientation of `T_z M`: `1` when the velocity `-∇f z` is a positive basis of that line, `-1`
when it is a negative one. It is `0` where the sets do not meet transversally. Any orientation of
`T_z M` gives the same sign (`SymplecticGeometry.mescherSign_eq_of_orientation`). This is
Mescher's sign [Mescher2016, Appendix A.1]. -/
noncomputable def mescherSign
    (hz : z ∈ (negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q) : ℤ :=
  if h : Function.Surjective (unstableStableTangentSum g hf p q z) then
    Orientation.linearMapSign (Module.Basis.singleton (Fin 1) ℝ).orientation
      (mescherOrientation g hf hp hq op oq hpq hz
        (Module.finBasisOfFinrankEq ℝ E rfl).orientation h)
      (LinearMap.toSpanSingleton ℝ _ (mescherVelocity g hf hz))
  else 0

open scoped Classical in
/-- The defining formula of `SymplecticGeometry.mescherSign`. -/
theorem mescherSign_def
    (hz : z ∈ (negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q) :
    mescherSign g hf hp hq op oq hpq hz =
      if h : Function.Surjective (unstableStableTangentSum g hf p q z) then
        Orientation.linearMapSign (Module.Basis.singleton (Fin 1) ℝ).orientation
          (mescherOrientation g hf hp hq op oq hpq hz
            (Module.finBasisOfFinrankEq ℝ E rfl).orientation h)
          (LinearMap.toSpanSingleton ℝ _ (mescherVelocity g hf hz))
      else 0 :=
  (rfl)

/-- **Mescher's sign does not depend on the orientation of `T_z M`.** Where the sets meet
transversally, it is the sign of `t ↦ t • (-∇f z, ∇f z)` for Mescher's orientation built from any
orientation `oM` of `T_z M`. -/
theorem mescherSign_eq_of_orientation
    (hz : z ∈ (negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q)
    (oM : Orientation ℝ E (Fin (Module.finrank ℝ E)))
    (h : Function.Surjective (unstableStableTangentSum g hf p q z)) :
    mescherSign g hf hp hq op oq hpq hz =
      Orientation.linearMapSign (Module.Basis.singleton (Fin 1) ℝ).orientation
        (mescherOrientation g hf hp hq op oq hpq hz oM h)
        (LinearMap.toSpanSingleton ℝ _ (mescherVelocity g hf hz)) := by
  simp only [mescherSign_def, h, ↓reduceDIte]
  rw [mescherOrientation_eq_of_orientation hf hp hq op oq hpq hz _ oM]

open scoped Classical in
/-- Where the sets meet transversally, Mescher's sign is `1` if the isomorphism
`t ↦ t • (-∇f z, ∇f z)` carries the standard orientation of `ℝ` to Mescher's orientation built
from an orientation `oM` of `T_z M`, that is, if the velocity is a positive basis of the kernel
of the sum map, and `-1` otherwise. -/
theorem mescherSign_of_surjective
    (hz : z ∈ (negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q)
    (oM : Orientation ℝ E (Fin (Module.finrank ℝ E)))
    (h : Function.Surjective (unstableStableTangentSum g hf p q z)) :
    mescherSign g hf hp hq op oq hpq hz =
      if Orientation.map _
          (LinearEquiv.ofBijective _ (bijective_toSpanSingleton_mescherVelocity hf hp hq hpq hz h))
          (Module.Basis.singleton (Fin 1) ℝ).orientation =
        mescherOrientation g hf hp hq op oq hpq hz oM h
      then 1 else -1 := by
  rw [mescherSign_eq_of_orientation hf hp hq op oq hpq hz oM h]
  exact Orientation.linearMapSign_of_bijective _

/-- Where the sets do not meet transversally, Mescher's sign is `0`. -/
theorem mescherSign_of_not_surjective
    (hz : z ∈ (negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q)
    (h : ¬Function.Surjective (unstableStableTangentSum g hf p q z)) :
    mescherSign g hf hp hq op oq hpq hz = 0 := by
  simp only [mescherSign_def, h, ↓reduceDIte]

/-- Where the sets do not meet transversally, Weber's sign is `0`. -/
theorem weberSign_of_not_surjective
    (hz : z ∈ (negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q)
    (h : ¬Function.Surjective (unstableStableTangentSum g hf p q z)) :
    weberSign g hf hp hq op oq hpq hz = 0 := by
  rw [weberSign_def, negGradientTrajectoryComparison_eq_prod hf p q z,
    Orientation.linearMapSign_prod_mkQ_comp_subtype_of_sup_ne_top _ _
      (mt (surjective_unstableStableTangentSum_iff hf p q z).2 h)]

/-- **Reversing the orientation of `p` reverses Mescher's sign.** -/
@[simp]
theorem mescherSign_neg_left
    (hz : z ∈ (negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q) :
    mescherSign g hf hp hq (-op) oq hpq hz = -mescherSign g hf hp hq op oq hpq hz := by
  by_cases h : Function.Surjective (unstableStableTangentSum g hf p q z)
  · simp only [mescherSign_def, h, ↓reduceDIte, mescherOrientation_neg_left]
    exact Orientation.linearMapSign_neg_right (by
      rw [Fintype.card_fin, finrank_ker_unstableStableTangentSum hf hp hq hpq hz h])
  · rw [mescherSign_of_not_surjective hf hp hq _ oq hpq hz h,
      mescherSign_of_not_surjective hf hp hq _ oq hpq hz h, neg_zero]

/-- **Reversing the orientation of `q` reverses Mescher's sign.** -/
@[simp]
theorem mescherSign_neg_right
    (hz : z ∈ (negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q) :
    mescherSign g hf hp hq op (-oq) hpq hz = -mescherSign g hf hp hq op oq hpq hz := by
  by_cases h : Function.Surjective (unstableStableTangentSum g hf p q z)
  · simp only [mescherSign_def, h, ↓reduceDIte, mescherOrientation_neg_right]
    exact Orientation.linearMapSign_neg_right (by
      rw [Fintype.card_fin, finrank_ker_unstableStableTangentSum hf hp hq hpq hz h])
  · rw [mescherSign_of_not_surjective hf hp hq op _ hpq hz h,
      mescherSign_of_not_surjective hf hp hq op _ hpq hz h, neg_zero]

/-! ### Mescher's sign through Weber's -/

/-- **Mescher's sign through Weber's.** At a point `z` of `W^u(p) ∩ W^s(q)`, with
`k = ind q` and `n = dim M`, Mescher's sign is `(-1) ^ (k * (n - k))` times Weber's sign. Where
`W^u(p)` and `W^s(q)` are not transverse at `z`, both signs are `0`, so the relation needs no
Morse–Smale hypothesis. At a minimum `q` (`k = 0`) it holds for both orientations `oq` of the
zero space. This compares the sign convention of [Mescher2016, Appendix A.1] with Weber's
characteristic sign [Weber2006, Definition 4.2]. -/
theorem mescherSign_eq_neg_one_pow_mul_weberSign
    (hz : z ∈ (negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q) :
    mescherSign g hf hp hq op oq hpq hz =
      (-1) ^ (manifoldMorseIndex 𝓘(ℝ, E) f q *
          (Module.finrank ℝ E - manifoldMorseIndex 𝓘(ℝ, E) f q)) *
        weberSign g hf hp hq op oq hpq hz := by
  by_cases h : Function.Surjective (unstableStableTangentSum g hf p q z)
  · have hne : p ≠ q := by rintro rfl; omega
    have hx : 0 < (LinearMap.fst ℝ ℝ _ ∘ₗ negGradientTrajectoryComparison g hf p q z)
        (mescherVelocity g hf hz).val.1 := by
      rw [LinearMap.comp_apply, negGradientTrajectoryComparison_apply, LinearMap.fst_apply,
        coe_fst_mescherVelocity]
      exact neg_pos.2
        (mvfderiv_apply_neg_mgradient_lt_zero_of_mem_unstableSet_inter_stableSet_negGradientFlow
          g hf hne hz)
    simp only [mescherSign_def, h, ↓reduceDIte]
    rw [mescherOrientation, stableSetOrientation, weberSign_def,
      negGradientTrajectoryComparison_eq_prod hf p q z]
    exact Orientation.linearMapSign_toSpanSingleton_shortExactLeft_eq_neg_one_pow_mul _ _ _ _ h _
      hx _ _ _ _ (finrank_ker_unstableStableTangentSum hf hp hq hpq hz h) _ _ _
  · rw [mescherSign_of_not_surjective hf hp hq op oq hpq hz h,
      weberSign_of_not_surjective hf hp hq op oq hpq hz h, mul_zero]

/-- **Mescher's sign is constant along a trajectory.** The sign at the image of `z` under the
negative gradient flow at any time `t` is the sign at `z`. -/
theorem mescherSign_negGradientFlow
    (hz : z ∈ (negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q)
    (t : ℝ) :
    mescherSign g hf hp hq op oq hpq (Flow.isInvariant_unstableSet_inter_stableSet _ p q t hz) =
      mescherSign g hf hp hq op oq hpq hz := by
  rw [mescherSign_eq_neg_one_pow_mul_weberSign, mescherSign_eq_neg_one_pow_mul_weberSign,
    weberSign_negGradientFlow]

/-! ### The trajectory map of orientation lines -/

section TrajectoryLineMap

variable {R : Type*} [Ring R]

variable (g) in
open scoped Classical in
/-- **The trajectory map of orientation lines** `o(q) → o(p)` at a point `z`, in the direction of
a coboundary. When `p` and `q` are nondegenerate critical points with `ind p = ind q + 1` and `z`
lies in `W^u(p) ∩ W^s(q)`, it sends `a` to the function `op ↦ ε(op, oq) • a oq`, `ε` being
Mescher's sign `mescherSign` of `z`; the value does not depend on the orientation `oq` of
`unstableTangent g hf q` (`SymplecticGeometry.trajectoryLineMap_apply`), and the definition uses
some fixed one. Otherwise it is `0`. -/
noncomputable def trajectoryLineMap (p q z : M) :
    unstableOrientationLine g hf q R →ₗ[R] unstableOrientationLine g hf p R :=
  if h : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p ∧
      IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f q ∧
      manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q + 1 ∧
      z ∈ (negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q then
    let oq := (Orientation.nonempty_of_card_eq_finrank
      (card_fin_manifoldMorseIndex_eq_finrank_unstableTangent (g := g) (hf := hf) h.2.1)).some
    { toFun a := ⟨fun op ↦ mescherSign g hf h.1 h.2.1 op oq h.2.2.1 h.2.2.2 • (a : _ → R) oq,
        mem_orientationLine_iff.2 fun op ↦ by rw [mescherSign_neg_left, neg_smul]⟩
      map_add' a b := by ext; simp [smul_add]
      map_smul' r a := by ext; simpa using (Int.cast_commute _ r).left_comm _ }
  else 0

/-- **The trajectory map, read with any orientations**: for orientations `op` of
`unstableTangent g hf p` and `oq` of `unstableTangent g hf q`, the image of `a` takes at `op` the
value `ε(op, oq) • a oq`, `ε` being Mescher's sign `mescherSign` of `z`. -/
theorem trajectoryLineMap_apply
    (hz : z ∈ (negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q)
    (a : unstableOrientationLine g hf q R) :
    (trajectoryLineMap g hf p q z a : _ → R) op =
      mescherSign g hf hp hq op oq hpq hz • (a : _ → R) oq := by
  have h : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p ∧
      IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f q ∧
      manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q + 1 ∧
      z ∈ (negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q :=
    ⟨hp, hq, hpq, hz⟩
  simp only [trajectoryLineMap, h, and_self, ↓reduceDIte, LinearMap.coe_mk, AddHom.coe_mk]
  rcases Orientation.eq_or_eq_neg_of_card_eq_finrank oq
    (Orientation.nonempty_of_card_eq_finrank
      (card_fin_manifoldMorseIndex_eq_finrank_unstableTangent (g := g) (hf := hf) hq)).some
    (card_fin_manifoldMorseIndex_eq_finrank_unstableTangent hq) with h' | h' <;>
    simp [h']

/-- **Outside its hypotheses, the trajectory map is `0`**: unless `p` and `q` are nondegenerate
critical points with `ind p = ind q + 1` and `z` lies in `W^u(p) ∩ W^s(q)`. -/
theorem trajectoryLineMap_of_not
    (h : ¬(IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p ∧
      IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f q ∧
      manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q + 1 ∧
      z ∈ (negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q)) :
    trajectoryLineMap (R := R) g hf p q z = 0 := by
  simp only [trajectoryLineMap, h, ↓reduceDIte]

/-- **The trajectory map is constant along a trajectory**: it is the same at `z` and at the image
of `z` under the negative gradient flow at any time `t`. This needs no hypothesis: where those of
the map fail at `z`, they fail at the image too, and both sides are `0`. -/
theorem trajectoryLineMap_negGradientFlow (t : ℝ) :
    trajectoryLineMap (R := R) g hf p q (negGradientFlow g hf t z) =
      trajectoryLineMap g hf p q z := by
  by_cases h : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p ∧
      IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f q ∧
      manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q + 1 ∧
      z ∈ (negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q
  · obtain ⟨hp, hq, hpq, hz⟩ := h
    obtain ⟨op⟩ := Orientation.nonempty_of_card_eq_finrank
      (card_fin_manifoldMorseIndex_eq_finrank_unstableTangent (g := g) (hf := hf) hp)
    obtain ⟨oq⟩ := Orientation.nonempty_of_card_eq_finrank
      (card_fin_manifoldMorseIndex_eq_finrank_unstableTangent (g := g) (hf := hf) hq)
    refine LinearMap.ext fun a ↦ orientationLine_ext
      (card_fin_manifoldMorseIndex_eq_finrank_unstableTangent hp) op ?_
    rw [trajectoryLineMap_apply hf hp hq op oq hpq
        (Flow.isInvariant_unstableSet_inter_stableSet _ p q t hz),
      trajectoryLineMap_apply hf hp hq op oq hpq hz, mescherSign_negGradientFlow]
  · refine (trajectoryLineMap_of_not hf ?_).trans (trajectoryLineMap_of_not hf h).symm
    rintro ⟨hp, hq, hpq, hz⟩
    refine h ⟨hp, hq, hpq, ?_⟩
    have := Flow.isInvariant_unstableSet_inter_stableSet _ p q (-t) hz
    rwa [← Flow.map_add, neg_add_cancel, Flow.map_zero_apply] at this

end TrajectoryLineMap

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

/-- **For a Morse–Smale negative gradient, Mescher's sign is `±1`**: the sum map
`unstableStableTangentSum g hf p q z` is onto, and the velocity spans its kernel, a line. -/
theorem mescherSign_eq_one_or_eq_neg_one
    (hz : z ∈ (negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q) :
    mescherSign g hf hp hq op oq hpq hz = 1 ∨ mescherSign g hf hp hq op oq hpq hz = -1 := by
  have hs : Function.Surjective (unstableStableTangentSum g hf p q z) :=
    (surjective_unstableStableTangentSum_iff hf p q z).2 (h.span_mtangentConeAt_sup_eq_top hf
      (mem_criticalPoints_iff_mfderiv_eq_zero.1 hp.mem_criticalPoints)
      (mem_criticalPoints_iff_mfderiv_eq_zero.1 hq.mem_criticalPoints) hz)
  simp only [mescherSign_def, hs, ↓reduceDIte]
  exact Orientation.linearMapSign_eq_one_or_eq_neg_one_of_bijective
    (bijective_toSpanSingleton_mescherVelocity hf hp hq hpq hz hs)

end IsMorseSmaleGradient

end SymplecticGeometry

end
