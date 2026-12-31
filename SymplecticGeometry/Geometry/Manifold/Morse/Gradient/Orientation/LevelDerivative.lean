/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Orientation.Trajectory
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Regularity
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Orientation.UnstableTrivialization
import TauCeti.Analysis.Normed.Module.Orientation.KernelLine

/-!
# The orientation of a one-dimensional level slice, read by a derivative

Let the negative gradient of `f` for `g` be Morse–Smale, `p` and `q` nondegenerate critical points
with `ind p = 1 + 1 + ind q`, and `S = W^u(p) ∩ W^s(q) ∩ f ⁻¹' {c}` a level slice of the
intersection of their unstable and stable sets. Its tangent spaces are lines, oriented by
`SymplecticGeometry.IsMorseSmaleGradient.unstableSetInterStableSetLevelOrientation`. This file
shows that these orientations vary continuously along `S`, in the form in which orienting
coordinates use them: if a function `G`, `C¹` at a point `x` of `S`, has a positive derivative
along a positive tangent vector of `S` at `x`, then at every point `y` of `S` near `x` a tangent
vector of `S` at `y` is positive exactly when the derivative of `G` at `y` is positive on it.

## Main results

In the namespace `SymplecticGeometry`:

* `prod_apply_eq_prodCongr_mfderivQuotientEquiv_negGradientTrajectoryComparison`: the comparison
  map, read in a slice chart of the stable set.

In the namespace `SymplecticGeometry.IsMorseSmaleGradient`:

* `exists_linearEquiv_ker_unstableSetInterStableSetLevelOrientation_eq_iff`: the orientation of
  a level slice, carried to the kernel of the comparison map conjugated by isomorphisms.
* `eventually_unstableSetInterStableSetLevelOrientation_eq_iff_mvfderiv_pos`: the derivative of a
  function reads the orientation of a one-dimensional level slice near a point where it is
  positive along the orientation.

## Implementation notes

The statement and the shape of the proof follow Tau Ceti's
`TauCeti.IsAdaptedPseudoGradient.eventually_trajectorySpaceOrientation_eq_iff_mvfderiv_pos`
(`TauCeti.Geometry.Manifold.Morse.Boundary.OrientingCoordinates`), for an adapted
pseudo-gradient: the comparison maps form a family of surjections, continuous along `S`, whose
kernels carry the orientations, and Tau Ceti's
`Orientation.eventually_basis_orientation_eq_shortExactLeft_iff_pos` reads such orientations by a
continuous family of linear forms. For any metric the unstable frame of Tau Ceti is not available;
its place is taken by the oriented trivialization of the tangent spaces of `W^u(p)`
(`SymplecticGeometry.exists_trivialization_span_mtangentConeAt_unstableSet`), and the normal
spaces of `W^s(q)` are read in a slice chart, in which the coorientation is locally constant
(`SymplecticGeometry.eventually_map_stableCoorientation_eq`). The comparison map at `y`, read
through both, is a map `unstableTangent g hf p → ℝ × E ⧸ L` between fixed spaces, continuous at `x`,
and its kernel is carried onto the tangent space of `S` at `y` by the trivialization, which
matches the orientations (Tau Ceti's `Orientation.map_shortExact`).

## References

* [J. Weber, *The Morse–Witten complex via dynamical systems*, Expo. Math. 24 (2006),
  127–159][Weber2006], §3.4 (orientations of the connecting manifolds).
* [M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*][Hutchings2002], 2002, §2.3 (orientations of the spaces of
  trajectories).
-/

public section

open Bundle Filter Set TauCeti
open scoped ContDiff Manifold Topology

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)}
  {f : M → ℝ} {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f} {p q : M}

/-- **The comparison map read in a slice chart.** Let `e` be a slice chart of `W^s(q)` along `L`
at a point `y` of `W^s(q)`, and `T` a linear map from `V` to the tangent space of `W^u(p)` at
`y`, read in `e` by `F`: `de_y (T v) = F v`. Then `(-df_y (de_y⁻¹ (F v)), [F v])` in
`ℝ × E ⧸ L` is the image of the comparison map at `T v` under the isomorphism of normal spaces
that `de_y` induces. -/
theorem prod_apply_eq_prodCongr_mfderivQuotientEquiv_negGradientTrajectoryComparison
    {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] {y : M}
    {e : OpenPartialHomeomorph M E} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M)
    {L : Submodule ℝ E} (hL : IsClosed (L : Set E))
    (hslice : IsSliceChart e (L : Set E) ((negGradientFlow g hf).stableSet q))
    (hye : y ∈ e.source) (hy : y ∈ (negGradientFlow g hf).stableSet q)
    (T : V →ₗ[ℝ]
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet p) y))
    (F : V →L[ℝ] E) (hF : ∀ v, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e y (T v : E) = F v) (v : V) :
    ((-((mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f y ∘L (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e y).inverse : E →L[ℝ] ℝ) ∘L
        F)).prod (L.mkQL ∘L F) : V →L[ℝ] ℝ × (E ⧸ L)) v =
      (LinearEquiv.refl ℝ ℝ).prodCongr (hslice.mfderivQuotientEquiv one_ne_zero he hL hye hy)
        (negGradientTrajectoryComparison g hf p q y (T v)) := by
  rw [LinearEquiv.prodCongr_apply, negGradientTrajectoryComparison_apply,
    ContinuousLinearMap.prod_apply, LinearEquiv.refl_apply]
  refine Prod.ext ?_ ?_
  · -- Both first components are `-df_y (T v)`, once `de_y⁻¹ (F v)` is written `T v`.
    dsimp only
    rw [neg_apply, neg_inj, ContinuousLinearMap.comp_apply, ← hF]
    exact congrArg (mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f y)
      ((isInvertible_mfderiv_chart he hye).inverse_apply_self _)
  · dsimp only
    rw [ContinuousLinearMap.comp_apply, Submodule.mkQL_apply, ← hF]
    exact (IsSliceChart.mfderivQuotientEquiv_mk hslice one_ne_zero he hL hye hy _).symm

namespace IsMorseSmaleGradient

/-- **The orientation of a level slice, carried to the kernel of a conjugate comparison map.** Let
`y` be a point of the level slice `S = W^u(p) ∩ W^s(q) ∩ f ⁻¹' {c}`, and `C : V → W` the
comparison map at `y` conjugated by isomorphisms: `C ∘ T⁻¹ = Φ ∘ K`, for `K` the comparison map,
`T` from `V` onto the tangent space of `W^u(p)` at `y` and `Φ` from `ℝ × T_y M ⧸ T_y W^s(q)` onto
`W`. Let `oV`, `oW` be orientations of `V` and `W` that `T` and `Φ` carry to the orientation of
`W^u(p)` and to the standard orientation of `ℝ` followed by the coorientation of `W^s(q)`. Then
`C` is surjective, its kernel has dimension `k`, `T⁻¹` restricts to an isomorphism `eU` from the
tangent space of `S` at `y` onto the kernel of `C`, and a basis `b` of the tangent space of `S`
is positive exactly when `eU` carries it to a basis that is positive for the orientation of the
kernel induced by `oV` and `oW`. -/
theorem exists_linearEquiv_ker_unstableSetInterStableSetLevelOrientation_eq_iff
    (h : IsMorseSmaleGradient g f) (hp : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p)
    (hq : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f q)
    (op : Orientation ℝ (unstableTangent g hf p) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f p)))
    (oq : Orientation ℝ (unstableTangent g hf q) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f q))) {k : ℕ}
    (hk₁ : manifoldMorseIndex 𝓘(ℝ, E) f p = k + 1 + manifoldMorseIndex 𝓘(ℝ, E) f q) {c : ℝ}
    {y : M} (hy : y ∈ (negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q ∩
      f ⁻¹' {c})
    {V W : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] [AddCommGroup W]
    [Module ℝ W] [FiniteDimensional ℝ W]
    (C : V →ₗ[ℝ] W)
    (T : V ≃ₗ[ℝ]
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).unstableSet p) y))
    (Φ : (ℝ × (TangentSpace 𝓘(ℝ, E) y ⧸
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) ((negGradientFlow g hf).stableSet q) y))) ≃ₗ[ℝ] W)
    (hC : C ∘ₗ T.symm.toLinearMap = Φ.toLinearMap ∘ₗ negGradientTrajectoryComparison g hf p q y)
    (oV : Orientation ℝ V (Fin (k + (1 + manifoldMorseIndex 𝓘(ℝ, E) f q))))
    (oW : Orientation ℝ W (Fin (1 + manifoldMorseIndex 𝓘(ℝ, E) f q)))
    (hc : Module.finrank ℝ W = 1 + manifoldMorseIndex 𝓘(ℝ, E) f q)
    (hoV : Orientation.map _ T oV = Orientation.reindex ℝ _
      (finCongr (hk₁.trans (add_assoc _ _ _))) (unstableSetOrientation g hf hp op hy.1.1))
    (hoW : Orientation.map _ Φ ((Module.Basis.singleton (Fin 1) ℝ).orientation.prod
      (stableCoorientation g hf hq oq hy.1.2) (Module.finrank_self ℝ)
      (finrank_quotient_span_mtangentConeAt_stableSet_negGradientFlow g hf hq hy.1.2)) = oW) :
    ∃ (hs : Function.Surjective C) (hk : Module.finrank ℝ (LinearMap.ker C) = k)
      (eU : Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
          ((negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q ∩
            f ⁻¹' {c}) y) ≃ₗ[ℝ] LinearMap.ker C),
      (∀ u, (eU u : V) = T.symm (Submodule.inclusion
        (span_mtangentConeAt_unstableSet_inter_stableSet_level_le_unstableSet hf (q := q)
          (c := c)) u)) ∧
      ∀ b : Module.Basis (Fin k) ℝ (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
          ((negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q ∩
            f ⁻¹' {c}) y)),
        (h.unstableSetInterStableSetLevelOrientation hf hp hq op oq hk₁ hy = b.orientation ↔
          (b.map eU).orientation = Orientation.shortExactLeft (LinearMap.ker C).subtype_injective
            (LinearMap.exact_subtype_ker_map C) hs hk hc oV oW) := by
  have hpq := ne_of_manifoldMorseIndex_eq_add_one_add hk₁
  have hexact := h.exact_inclusion_negGradientTrajectoryComparison hf hp hq hpq hy
  have hsurj := h.surjective_negGradientTrajectoryComparison hf
    (mem_criticalPoints_iff_mfderiv_eq_zero.1 hp.mem_criticalPoints)
    (mem_criticalPoints_iff_mfderiv_eq_zero.1 hq.mem_criticalPoints) hpq hy.1
  have hle := span_mtangentConeAt_unstableSet_inter_stableSet_level_le_unstableSet (g := g)
    (p := p) (q := q) (z := y) (c := c) hf
  have hCT (v) : C (T.symm v) = Φ (negGradientTrajectoryComparison g hf p q y v) :=
    LinearMap.congr_fun hC v
  have hs : Function.Surjective C := fun w ↦ by
    obtain ⟨v, hv⟩ := hsurj (Φ.symm w)
    exact ⟨T.symm v, by rw [hCT, hv, LinearEquiv.apply_symm_apply]⟩
  -- `T⁻¹` carries the tangent space of the level slice onto the kernel of `C`.
  have hmem (u) : T.symm (Submodule.inclusion hle u) ∈ LinearMap.ker C := by
    rw [LinearMap.mem_ker, hCT, hexact.apply_apply_eq_zero, map_zero]
  let eU := LinearEquiv.ofBijective
    (LinearMap.codRestrict _ (T.symm.toLinearMap ∘ₗ Submodule.inclusion hle) hmem)
    ⟨fun u u' huu' ↦ Submodule.inclusion_injective hle
      (T.symm.injective (congrArg Subtype.val huu')), fun ⟨w, hw⟩ ↦ by
        have hw0 : negGradientTrajectoryComparison g hf p q y (T w) = 0 := Φ.injective <| by
          rw [← hCT, LinearEquiv.symm_apply_apply, map_zero]
          exact hw
        obtain ⟨u, hu⟩ := (hexact (T w)).1 hw0
        exact ⟨u, Subtype.ext (by simp [hu])⟩⟩
  have heU (u) : (eU u : V) = T.symm (Submodule.inclusion hle u) :=
    -- This is the definition of the local equivalence `eU`.
    rfl
  have hk : Module.finrank ℝ (LinearMap.ker C) = k :=
    eU.finrank_eq.symm.trans
      (h.finrank_span_mtangentConeAt_unstableSet_inter_stableSet_level hf hp hq hk₁ hy)
  refine ⟨hs, hk, eU, heU, fun b ↦ ?_⟩
  -- Transport the short exact sequence of the comparison map at `y` along `T⁻¹`, `eU` and `Φ`.
  have h₁ : (LinearMap.ker C).subtype ∘ₗ eU.toLinearMap =
      T.symm.toLinearMap ∘ₗ Submodule.inclusion hle :=
    LinearMap.ext fun u ↦ heU u
  rw [unstableSetInterStableSetLevelOrientation_eq_iff, eq_comm (a := (b.map eU).orientation),
    Orientation.shortExactLeft_eq_iff, Module.Basis.orientation_map,
    ← (Orientation.map _ T.symm).injective.eq_iff,
    Orientation.map_shortExact (eU := eU) (eV := T.symm) (eW := Φ) (h₁ := h₁) (h₂ := hC), hoW,
    ← hoV, Orientation.map_symm_map]

/-- **The derivative of a function along the orientation of a one-dimensional level slice.** Let
the negative gradient of `f` be Morse–Smale, `p`, `q` nondegenerate critical points with
`ind p = 1 + 1 + ind q`, `op`, `oq` orientations of their unstable tangent spaces, `x` a point of
the level slice `S = W^u(p) ∩ W^s(q) ∩ f ⁻¹' {c}`, and `G` a function which is `C¹` at `x`. If the
derivative of `G` at `x` is positive on a positive vector `b₀ 0` of the tangent line of `S` at
`x`, then at every point `y` of `S` near `x`, a vector `b 0` spanning the tangent line of `S` at
`y` is positive for `unstableSetInterStableSetLevelOrientation` exactly when the derivative of `G`
at `y` is positive on it. -/
theorem eventually_unstableSetInterStableSetLevelOrientation_eq_iff_mvfderiv_pos
    (h : IsMorseSmaleGradient g f) (hp : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p)
    (hq : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f q)
    (op : Orientation ℝ (unstableTangent g hf p) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f p)))
    (oq : Orientation ℝ (unstableTangent g hf q) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f q)))
    (hk₁ : manifoldMorseIndex 𝓘(ℝ, E) f p = 1 + 1 + manifoldMorseIndex 𝓘(ℝ, E) f q) {c : ℝ}
    {x : M} (hx : x ∈ (negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q ∩
      f ⁻¹' {c})
    {G : M → ℝ} (hG : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 1 G x)
    (b₀ : Module.Basis (Fin 1) ℝ (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
      ((negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q ∩
        f ⁻¹' {c}) x)))
    (hb₀ : h.unstableSetInterStableSetLevelOrientation hf hp hq op oq hk₁ hx = b₀.orientation)
    (hpos : 0 < mvfderiv 𝓘(ℝ, E) G x (b₀ 0 : E)) :
    ∀ᶠ y in 𝓝 x, ∀ (hy : y ∈ (negGradientFlow g hf).unstableSet p ∩
        (negGradientFlow g hf).stableSet q ∩ f ⁻¹' {c})
      (b : Module.Basis (Fin 1) ℝ (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
        ((negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q ∩
          f ⁻¹' {c}) y))),
      (h.unstableSetInterStableSetLevelOrientation hf hp hq op oq hk₁ hy = b.orientation ↔
        0 < mvfderiv 𝓘(ℝ, E) G y (b 0 : E)) := by
  -- The oriented trivialization of the tangent spaces of `W^u(p)` near `x`.
  obtain ⟨U, hU, τ, hτo, hτF⟩ := exists_trivialization_span_mtangentConeAt_unstableSet hp op hx.1.1
  -- A slice chart `e` of `W^s(q)` at `x`, and the trivialization read in it.
  obtain ⟨L, -, hL⟩ := exists_submodule_forall_isSliceChart_stableSet_negGradientFlow (g := g) hf hq
  obtain ⟨e, hxe, he, hslice⟩ := hL 1 hf x hx.1.2
  have hLc : IsClosed (L : Set E) := L.isClosed_of_finiteDimensional
  obtain ⟨F, hFc, hFτ⟩ := hτF e he hxe
  -- The derivatives of `f` and of `G`, read in `e`, are continuous at `x`.
  let A : M → E →L[ℝ] ℝ := fun y ↦
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f y ∘L (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e y).inverse : E →L[ℝ] ℝ)
  let AG : M → E →L[ℝ] ℝ := fun y ↦
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ) G y ∘L (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e y).inverse : E →L[ℝ] ℝ)
  have hA : ContinuousAt A x :=
    (hf.of_le one_le_two).contMDiffAt.continuousAt_mfderiv_comp_inverse_mfderiv_chart he hxe
  have hAG : ContinuousAt AG x := hG.continuousAt_mfderiv_comp_inverse_mfderiv_chart he hxe
  -- The tangent space at `p` has no norm instance: give it the norm of `E`, whose topology is
  -- its own, so that `unstableTangent g hf p` carries the restricted norm.
  let _ : NormedAddCommGroup (TangentSpace 𝓘(ℝ, E) p) := inferInstanceAs (NormedAddCommGroup E)
  let _ : NormedSpace ℝ (TangentSpace 𝓘(ℝ, E) p) := inferInstanceAs (NormedSpace ℝ E)
  let _ : NormedAddCommGroup (unstableTangent g hf p) := Submodule.normedAddCommGroup _
  let _ : NormedSpace ℝ (unstableTangent g hf p) := Submodule.normedSpace _
  -- The comparison maps and the derivative of `G`, read through the trivialization and `e`.
  let C : M → unstableTangent g hf p →L[ℝ] ℝ × (E ⧸ L) := fun y ↦
    (-(A y ∘L F y)).prod (L.mkQL ∘L F y)
  let l : M → unstableTangent g hf p →L[ℝ] ℝ := fun y ↦ AG y ∘L F y
  have hC : ContinuousAt C x :=
    (ContinuousLinearMap.prodₗᵢ ℝ).continuous.continuousAt.comp
      (((hA.clm_comp hFc).neg).prodMk (continuousAt_const.clm_comp hFc))
  have hl : ContinuousAt l x := hAG.clm_comp hFc
  -- The normal spaces of `W^s(q)`, read in `e`, and the fixed orientations of the source and the
  -- target of the comparison maps.
  have hcq : Module.finrank ℝ (E ⧸ L) = manifoldMorseIndex 𝓘(ℝ, E) f q :=
    (hslice.mfderivQuotientEquiv one_ne_zero he hLc hxe hx.1.2).finrank_eq.symm.trans
      (finrank_quotient_span_mtangentConeAt_stableSet_negGradientFlow g hf hq hx.1.2)
  have hc : Module.finrank ℝ (ℝ × (E ⧸ L)) = 1 + manifoldMorseIndex 𝓘(ℝ, E) f q := by
    rw [Module.finrank_prod, Module.finrank_self, hcq]
  let oE : Orientation ℝ (unstableTangent g hf p)
      (Fin (1 + (1 + manifoldMorseIndex 𝓘(ℝ, E) f q))) :=
    Orientation.reindex ℝ _ (finCongr (hk₁.trans (add_assoc _ _ _))) op
  let oF : Orientation ℝ (ℝ × (E ⧸ L)) (Fin (1 + manifoldMorseIndex 𝓘(ℝ, E) f q)) :=
    (Module.Basis.singleton (Fin 1) ℝ).orientation.prod
      ((stableCoorientation g hf hq oq hx.1.2).map _
        (hslice.mfderivQuotientEquiv one_ne_zero he hLc hxe hx.1.2)) (Module.finrank_self ℝ) hcq
  -- At a point `y` of `S` near `x` where the coorientation of `W^s(q)` reads as at `x`, the
  -- trivialization carries the kernel of `C y` onto the tangent line of `S`, and matches the
  -- orientations and the derivatives of `G`.
  have key : ∀ y (hy : y ∈ (negGradientFlow g hf).unstableSet p ∩
        (negGradientFlow g hf).stableSet q ∩ f ⁻¹' {c}), y ∈ U → ∀ hye : y ∈ e.source,
      (stableCoorientation g hf hq oq hy.1.2).map _
          (hslice.mfderivQuotientEquiv one_ne_zero he hLc hye hy.1.2) =
        (stableCoorientation g hf hq oq hx.1.2).map _
          (hslice.mfderivQuotientEquiv one_ne_zero he hLc hxe hx.1.2) →
      ∃ (hs : Function.Surjective (C y))
        (hk : Module.finrank ℝ (LinearMap.ker (C y).toLinearMap) = 1),
        ∀ b : Module.Basis (Fin 1) ℝ (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
            ((negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q ∩
              f ⁻¹' {c}) y)),
          ∃ b' : Module.Basis (Fin 1) ℝ (LinearMap.ker (C y).toLinearMap),
            (h.unstableSetInterStableSetLevelOrientation hf hp hq op oq hk₁ hy = b.orientation ↔
              b'.orientation = Orientation.shortExactLeft (LinearMap.ker _).subtype_injective
                (LinearMap.exact_subtype_ker_map _) hs hk hc oE oF) ∧
            l y (b' 0) = mvfderiv 𝓘(ℝ, E) G y (b 0 : E) := by
    intro y hy hyU hye hco
    have hyu : y ∈ U ∩ (negGradientFlow g hf).unstableSet p := ⟨hyU, hy.1.1⟩
    let Φ := (LinearEquiv.refl ℝ ℝ).prodCongr
      (hslice.mfderivQuotientEquiv one_ne_zero he hLc hye hy.1.2)
    -- `C y` is the comparison map at `y`, read through `τ y` and `e`.
    have hCK (v : unstableTangent g hf p) :
        C y v = Φ (negGradientTrajectoryComparison g hf p q y (τ y hyu v)) :=
      prod_apply_eq_prodCongr_mfderivQuotientEquiv_negGradientTrajectoryComparison he hLc hslice
        hye hy.1.2 (τ y hyu).toLinearMap (F y) (hFτ y hyu hye) v
    obtain ⟨hs, hk, eU, heU, hiff⟩ :=
      h.exists_linearEquiv_ker_unstableSetInterStableSetLevelOrientation_eq_iff hp hq op oq hk₁
        hy (C y).toLinearMap (τ y hyu) Φ
        (LinearMap.ext fun v ↦ by
          simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
            LinearEquiv.coe_toLinearMap, hCK, LinearEquiv.apply_symm_apply]) oE oF hc
        (by rw [Orientation.map_reindex, hτo y hyu])
        (by rw [Orientation.map_prod, Orientation.map_refl, Equiv.refl_apply, hco])
    refine ⟨hs, hk, fun b ↦ ⟨b.map eU, hiff b, ?_⟩⟩
    -- The derivative of `G`, read through `e` and `τ y`, is that of `G` on the tangent line.
    have h1 := hFτ y hyu hye (eU (b 0))
    rw [Module.Basis.map_apply]
    -- `l y` is `AG y ∘L F y` by definition; `change` exposes the factor `F y` that `h1` names.
    change AG y (F y (eU (b 0))) = _
    rw [← h1, heU, LinearEquiv.apply_symm_apply]
    exact congrArg (mfderiv 𝓘(ℝ, E) 𝓘(ℝ) G y)
      ((isInvertible_mfderiv_chart he hye).inverse_apply_self _)
  obtain ⟨hs₀, hk₀, hb₀'⟩ := key x hx (mem_of_mem_nhds hU) hxe rfl
  obtain ⟨b₀', hb₀o, hb₀l⟩ := hb₀' b₀
  filter_upwards [Orientation.eventually_basis_orientation_eq_shortExactLeft_iff_pos hC hl hs₀
      hk₀ hc oE oF b₀' (hb₀o.1 hb₀) (hb₀l ▸ hpos), hU, e.open_source.mem_nhds hxe,
    eventually_map_stableCoorientation_eq hq oq hx.1.2 he hslice hxe] with y hy hyU hye hco hyS b
  obtain ⟨hs, hk, hb'⟩ := key y hyS hyU hye (hco hyS.1.2 hye)
  obtain ⟨b', hb'o, hb'l⟩ := hb' b
  rw [hb'o, hy hs hk b', ← hb'l]
  -- The two sides coerce `b' 0` to `unstableTangent g hf p` through the kernel of `C y` written
  -- with `toLinearMap` and with the coercion to a linear map, which agree only up to unfolding.
  exact Iff.rfl

end IsMorseSmaleGradient

end SymplecticGeometry

end
