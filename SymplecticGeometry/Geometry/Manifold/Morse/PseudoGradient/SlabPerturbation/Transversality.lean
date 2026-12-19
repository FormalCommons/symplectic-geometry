/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import TauCeti.Geometry.Manifold.Morse.PseudoGradient.Flow
public import TauCeti.Geometry.Manifold.TangentCone.Basic
import SymplecticGeometry.Geometry.Manifold.IsManifold.Basic
import SymplecticGeometry.Geometry.Manifold.Morse.PseudoGradient.Flow
import SymplecticGeometry.Geometry.Manifold.Morse.PseudoGradient.SlabPerturbation.Flow
import SymplecticGeometry.Geometry.Manifold.Morse.PseudoGradient.SlabPerturbation.Spanning
import SymplecticGeometry.Geometry.Manifold.Sard.Transversality.Local
import TauCeti.Geometry.Manifold.Morse.Stable.Tangent
import TauCeti.Geometry.Manifold.Morse.Stable.Transversality

/-!
# Transversality for one pair of critical points, for almost every perturbation of the field

Let `X₀` be a pseudo-gradient adapted to a Morse function `f` on a compact boundaryless manifold
`M`, and `Y : ι → _` a finite family of smooth vector fields. Write `Xₛ = X₀ + ∑ i, s i • Y i`
for `s : ι → ℝ` and `φₛ = flowOf Xₛ`. Fix critical points `a` and `b`, a time `T`, a set `C` of
points of the unstable set `W^u_{X₀}(a)` and `δ > 0`, and assume, for every `s` with `‖s‖ < δ`:

* `Xₛ` is an adapted pseudo-gradient for `f`;
* on an open set `O'` containing `C`, the unstable set of `a` for `Xₛ` is that for `X₀`;
* on an open set `O`, the stable set of `b` for `Xₛ` is that for `X₀`;
* at every `x ∈ C`, the range of the derivative at `s` of `s' ↦ φₛ'(T, x)` and the line of `Xₛ`
  at `φₛ(T, x)` together span the tangent space there.

Then for almost every `s` with `‖s‖ < δ`, for an additive Haar measure on `ι → ℝ`, the unstable
set of `a` and the stable set of `b` for `Xₛ` are transverse (the spans of their tangent cones
`TauCeti.mtangentConeAt` together are the whole tangent space, as in
`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale`) at every point `φₛ(T, x)`, `x ∈ C`, that lies in
`O` and in the stable set of `b` for `Xₛ`.

The fields `Y i` of a slab perturbation vanish outside a compact set without critical points, so
the first condition holds for small `s` by
`TauCeti.IsAdaptedPseudoGradient.exists_pos_forall_norm_lt_add_sum_smul`; if they vanish outside a
set below the level of `b`, or above that of `a`, the second and third hold by
`TauCeti.IsAdaptedPseudoGradient.stableSet_add_sum_smul_eq` and
`TauCeti.IsAdaptedPseudoGradient.unstableSet_add_sum_smul_eq`; and if the spanning condition
holds at the parameter `0` on a compact `C`, it holds for small `s` by
`TauCeti.exists_pos_forall_range_mfderiv_flowOf_add_sum_smul_comp_sup_span_eq_top`.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `ae_span_mtangentConeAt_unstableSet_sup_span_mtangentConeAt_stableSet_add_sum_smul_eq_top`:
  for almost every small parameter, the perturbed unstable set of `a` and stable set of `b` are
  transverse at the time-`T` images of the points of `C` that lie in `O` and in the perturbed
  stable set of `b`.
* `range_mfderiv_eq_span_mtangentConeAt_stableSet`: the derivative of an embedding onto a stable
  set, of the right dimension, has the tangent space of the stable set as image.
* `range_mfderiv_flowOf_comp_le_span_mtangentConeAt_unstableSet`: the flow, composed with a map
  into an unstable set, has its derivative in the tangent space of that set.

## Proof

Parametrize `W^u_{X₀}(a)` and `W^s_{X₀}(b)` by smooth embeddings `ι_a` and `ι_b` of vector spaces
(`TauCeti.IsAdaptedPseudoGradient.exists_isSmoothEmbedding_unstableSet` and
`TauCeti.IsAdaptedPseudoGradient.exists_isSmoothEmbedding_stableSet`), and consider the smooth
family `F (u, s) = φₛ(T, ι_a u)` (`TauCeti.contMDiff_flowOf_add_sum_smul`) on the open set `W` of
the `(u, s)` with `‖s‖ < δ`, `ι_a u ∈ O'`, `F (u, s) ∈ O` and the spanning condition at
`(T, ι_a u, s)`, which is open
(`TauCeti.isOpen_setOf_range_mfderiv_flowOf_add_sum_smul_comp_sup_span_eq_top`). There `F` is
transverse to `ι_b`: the range of its derivative contains that of the parameter derivative; the
range of the derivative of `ι_b` is the tangent space of `W^s_{X₀}(b)`, since both have dimension
`dim M - ind b`; and this tangent space contains the line of `Xₛ`, since near the end point it is
the tangent space of the stable set of `b` for `Xₛ`, to which `Xₛ` is tangent
(`TauCeti.IsAdaptedPseudoGradient.mem_mtangentConeAt_of_isInvariant`). Parametric transversality
on an open set (`ContMDiffOn.ae_range_mfderiv_sup_span_mtangentConeAt_eq_top`) then makes almost
every slice `F (·, s)` transverse to `W^s_{X₀}(b)`, which near the end point is the stable set of
`b` for `Xₛ` (`TauCeti.mtangentConeAt_inter_nhds`). Finally `F (·, s)` carries the open set
`ι_a⁻¹ O'` into the unstable set of `a` for `Xₛ`, which is invariant under `φₛ`, so the range of
the derivative of the slice lies in its tangent space
(`HasMFDerivWithinAt.map_span_mtangentConeAt_le`).

This is the analogue, for perturbations of a pseudo-gradient on a manifold rather than of a
function on a vector space, of Tau Ceti's
`TauCeti.ae_span_tangentConeAt_unstableSet_sup_span_tangentConeAt_stableSet_perturb_eq_top`, and
its proof follows that one; parametrizing both invariant sets by embeddings and passing from the
range of the derivative of a map to the tangent cone of its range follow the proof of Tau Ceti's
`TauCeti.IsAdaptedPseudoGradient.isNullSet_setOf_not_isMorseSmaleMap`.

## References

* [M. Audin and M. Damian, *Morse Theory and Floer Homology*][AudinDamian2014], Theorem 2.2.5
  (the Smale condition holds for a perturbed pseudo-gradient)
-/

public section

open Function MeasureTheory Module Set
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {ι : Type*} [Fintype ι] {X₀ : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {Y : ι → (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace IsAdaptedPseudoGradient

/-- **A parametrization of a stable set has the stable set's tangent space as image.** Let
`ι : L → M` be a smooth embedding of a subspace `L` of the model space onto the stable set of a
critical point `b` of `f` for an adapted pseudo-gradient, with `dim L + ind b = dim M`, as
`TauCeti.IsAdaptedPseudoGradient.exists_isSmoothEmbedding_stableSet` provides. Then at every `z`
the range of the derivative of `ι` is the span of the tangent cone of the stable set at `ι z`: it
lies in it, and both have dimension `dim M - ind b`. -/
theorem range_mfderiv_eq_span_mtangentConeAt_stableSet {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}
    (hX : IsAdaptedPseudoGradient f X) {b : M} {L : Submodule ℝ E}
    (hL : finrank ℝ L + manifoldMorseIndex 𝓘(ℝ, E) f b = finrank ℝ E) {ι : L → M}
    (hι : Manifold.IsSmoothEmbedding 𝓘(ℝ, L) 𝓘(ℝ, E) ∞ ι) (hr : range ι = hX.flow.stableSet b)
    (z : L) :
    LinearMap.range ((mfderiv 𝓘(ℝ, L) 𝓘(ℝ, E) ι z).toLinearMap : L →ₗ[ℝ] E) =
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX.flow.stableSet b) (ι z)) := by
  have hle : LinearMap.range ((mfderiv 𝓘(ℝ, L) 𝓘(ℝ, E) ι z).toLinearMap : L →ₗ[ℝ] E) ≤
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (range ι) (ι z)) :=
    ((hι.contMDiff z).mdifferentiableAt (by simp)).hasMFDerivAt
      |>.range_le_span_mtangentConeAt_range
  rw [hr] at hle
  -- The instance is given explicitly: elaborating it from `hle` meets the tangent space at `ι z`
  -- in place of `E`.
  have hfd : FiniteDimensional ℝ
      (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX.flow.stableSet b) (ι z))) := inferInstance
  refine @Submodule.eq_of_le_of_finrank_eq ℝ E _ _ _ _ _ hfd hle ?_
  have hdim := hX.finrank_span_mtangentConeAt_stableSet_add_manifoldMorseIndex
    (hr ▸ mem_range_self z : ι z ∈ hX.flow.stableSet b)
  have h1 : finrank ℝ (LinearMap.range
      ((mfderiv 𝓘(ℝ, L) 𝓘(ℝ, E) ι z).toLinearMap : L →ₗ[ℝ] E)) = finrank ℝ L :=
    LinearMap.finrank_range_of_inj (hι.isImmersion.mfderiv_injective (by simp) z)
  exact h1.trans (by omega)

/-- **The flow carries the tangent space of an unstable set into itself.** Let `X` be an adapted
pseudo-gradient for `f`, `ι : V → M` a map from a normed space, `U` an open subset of `V` that
`ι` sends into the unstable set of `a`, and `T` a time. If `v ↦ flowOf X T (ι v)` is
differentiable at `u ∈ U`, the range of its derivative lies in the span of the tangent cone of the
unstable set of `a` at `flowOf X T (ι u)`: the map sends `U` into that set, which the flow
preserves. -/
theorem range_mfderiv_flowOf_comp_le_span_mtangentConeAt_unstableSet
    {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} (hX : IsAdaptedPseudoGradient f X) {a : M}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {ι : V → M} {U : Set V} (hU : IsOpen U)
    (hιU : ∀ v ∈ U, ι v ∈ hX.flow.unstableSet a) (T : ℝ) {u : V} (hu : u ∈ U)
    (hd : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, E) (fun v ↦ flowOf X T (ι v)) u) :
    LinearMap.range (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) (fun v ↦ flowOf X T (ι v)) u).toLinearMap ≤
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX.flow.unstableSet a) (flowOf X T (ι u))) := by
  have hmaps : (fun v ↦ flowOf X T (ι v)) '' U ⊆ hX.flow.unstableSet a := by
    rintro _ ⟨v, hv, rfl⟩
    rw [hX.flowOf_eq_flow]
    exact Flow.isInvariant_unstableSet _ a T (hιU v hv)
  have h := hd.hasMFDerivAt.hasMFDerivWithinAt.map_span_mtangentConeAt_le (s := U)
  have htop := span_mtangentConeAt_eq_top_of_mem_nhds (I := 𝓘(ℝ, V)) (hU.mem_nhds hu)
  refine le_trans (fun _ ⟨w, hw⟩ ↦ hw ▸ Submodule.mem_map_of_mem ?_)
    (h.trans (Submodule.span_mono (mtangentConeAt_mono hmaps _)))
  rw [htop]
  trivial

/-- **Transversality for one pair of critical points, for almost every perturbation of the
field.** Let `X₀` be a pseudo-gradient adapted to a Morse function `f` on a compact boundaryless
manifold, `Y` a finite family of smooth vector fields, `Xₛ = X₀ + ∑ i, s i • Y i` and
`φₛ = flowOf Xₛ`. Let `a` and `b` be critical points of `f`, `C` a set of points of the unstable
set of `a` for `X₀`, `O'` an open set containing `C`, `O` an open set, `T` a time and `δ` a
radius. Suppose that for every `s` with `‖s‖ < δ`, `Xₛ` is adapted to `f`, its unstable set of `a`
agrees with that of `X₀` on `O'`, its stable set of `b` agrees with that of `X₀` on `O`, and at
every `x ∈ C` the range of the derivative at `s` of `s' ↦ φₛ'(T, x)` and the line of `Xₛ` at
`φₛ(T, x)` together span the tangent space. Then for `ν`-almost every `s` with `‖s‖ < δ`, at every
point `y = φₛ(T, x)` with `x ∈ C`, `y ∈ O` and `y` in the stable set of `b` for `Xₛ`, the tangent
spaces of the unstable set of `a` and of the stable set of `b` for `Xₛ` together span the tangent
space at `y`. -/
theorem ae_span_mtangentConeAt_unstableSet_sup_span_mtangentConeAt_stableSet_add_sum_smul_eq_top
    (ν : Measure (ι → ℝ)) [ν.IsAddHaarMeasure] (hX₀ : IsAdaptedPseudoGradient f X₀)
    (hf : IsMorse 𝓘(ℝ, E) f)
    (hY : ∀ i, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
      (fun x ↦ (⟨x, Y i x⟩ : TangentBundle 𝓘(ℝ, E) M)))
    {a b : M} (ha : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f a = 0) (hb : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f b = 0)
    {C O O' : Set M} (hCu : C ⊆ hX₀.flow.unstableSet a) (hO : IsOpen O) (hO' : IsOpen O')
    (hCO' : C ⊆ O') {T δ : ℝ}
    (hadapt : ∀ s : ι → ℝ, ‖s‖ < δ → IsAdaptedPseudoGradient f (X₀ + ∑ i, s i • Y i))
    (hUO : ∀ s : ι → ℝ, ‖s‖ < δ → ∀ hXs : IsAdaptedPseudoGradient f (X₀ + ∑ i, s i • Y i),
      hXs.flow.unstableSet a ∩ O' = hX₀.flow.unstableSet a ∩ O')
    (hSO : ∀ s : ι → ℝ, ‖s‖ < δ → ∀ hXs : IsAdaptedPseudoGradient f (X₀ + ∑ i, s i • Y i),
      hXs.flow.stableSet b ∩ O = hX₀.flow.stableSet b ∩ O)
    (hspan : ∀ s : ι → ℝ, ‖s‖ < δ → ∀ x ∈ C,
      LinearMap.range (mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E)
          (fun s : ι → ℝ ↦ flowOf (X₀ + ∑ i, s i • Y i) T x) s).toLinearMap ⊔
        (ℝ ∙ (X₀ + ∑ i, s i • Y i) (flowOf (X₀ + ∑ i, s i • Y i) T x)) = ⊤) :
    ∀ᵐ s ∂ν, ‖s‖ < δ → ∀ hXs : IsAdaptedPseudoGradient f (X₀ + ∑ i, s i • Y i), ∀ x ∈ C,
      flowOf (X₀ + ∑ i, s i • Y i) T x ∈ O →
      flowOf (X₀ + ∑ i, s i • Y i) T x ∈ hXs.flow.stableSet b →
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hXs.flow.unstableSet a)
          (flowOf (X₀ + ∑ i, s i • Y i) T x)) ⊔
        Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hXs.flow.stableSet b)
          (flowOf (X₀ + ∑ i, s i • Y i) T x)) = ⊤ := by
  obtain ⟨La, -, ιa, hιa, hra, -, -⟩ := hX₀.exists_isSmoothEmbedding_unstableSet hf ha
  obtain ⟨Lb, hLb, ιb, hιb, hrb, -, -⟩ := hX₀.exists_isSmoothEmbedding_stableSet hb
  -- The family `F (u, s) = φₛ(T, ι_a u)`.
  set F : La × (ι → ℝ) → M := fun p ↦ flowOf (X₀ + ∑ i, p.2 i • Y i) T (ιa p.1) with hFdef
  have hF : ContMDiff (𝓘(ℝ, La).prod 𝓘(ℝ, ι → ℝ)) 𝓘(ℝ, E) ∞ F :=
    (contMDiff_flowOf_add_sum_smul hX₀.contMDiff hY).comp
      (contMDiff_snd.prodMk (contMDiff_const.prodMk (hιa.contMDiff.comp contMDiff_fst)))
  -- The open set of `(u, s)` with `‖s‖ < δ`, `ι_a u ∈ O'`, `F (u, s) ∈ O` and spanning.
  have hS := isOpen_setOf_range_mfderiv_flowOf_add_sum_smul_comp_sup_span_eq_top hX₀.contMDiff hY
    (ContinuousLinearMap.id ℝ (ι → ℝ))
  set W : Set (La × (ι → ℝ)) := {p | ‖p.2‖ < δ} ∩ (ιa ∘ Prod.fst) ⁻¹' O' ∩ F ⁻¹' O ∩
    (fun p ↦ ((T, ιa p.1, p.2) : ℝ × M × (ι → ℝ))) ⁻¹' {q : ℝ × M × (ι → ℝ) |
      LinearMap.range ((mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E)
          (fun s ↦ flowOf (X₀ + ∑ i, s i • Y i) q.1 q.2.1) q.2.2).comp
            (ContinuousLinearMap.id ℝ (ι → ℝ))).toLinearMap ⊔
        (ℝ ∙ (X₀ + ∑ i, q.2.2 i • Y i) (flowOf (X₀ + ∑ i, q.2.2 i • Y i) q.1 q.2.1)) = ⊤}
  have hιac : Continuous ιa := hιa.contMDiff.continuous
  have hW : IsOpen W :=
    (((isOpen_lt continuous_snd.norm continuous_const).inter
      (hO'.preimage (hιac.comp continuous_fst))).inter (hO.preimage hF.continuous)).inter
      (hS.preimage (continuous_const.prodMk ((hιac.comp continuous_fst).prodMk continuous_snd)))
  -- `F` is transverse to `ι_b` on `W`.
  have htrans : ∀ p ∈ W, ∀ z, F p = ιb z →
      (mfderiv (𝓘(ℝ, La).prod 𝓘(ℝ, ι → ℝ)) 𝓘(ℝ, E) F p).range ⊔
        (((tangentSpaceCast 𝓘(ℝ, E) (ιb z) (F p)).toContinuousLinearMap).comp
          (mfderiv 𝓘(ℝ, Lb) 𝓘(ℝ, E) ιb z)).range = ⊤ := by
    rintro ⟨u, s⟩ ⟨⟨⟨hs, -⟩, hFO⟩, hspanW⟩ z hz
    have hXs := hadapt s hs
    have hyS0 : F (u, s) ∈ hX₀.flow.stableSet b := hrb ▸ ⟨z, hz.symm⟩
    have hyS : F (u, s) ∈ hXs.flow.stableSet b :=
      ((hSO s hs hXs).symm ▸ ⟨hyS0, hFO⟩ : F (u, s) ∈ hXs.flow.stableSet b ∩ O).1
    -- The field `Xₛ` is tangent to the stable set of `b` for `Xₛ`, which is `W^s_{X₀}(b)` near
    -- the end point.
    have hmem : (X₀ + ∑ i, s i • Y i) (F (u, s)) ∈
        Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX₀.flow.stableSet b) (F (u, s))) := by
      rw [← mtangentConeAt_inter_nhds (hO.mem_nhds hFO), ← hSO s hs hXs,
        mtangentConeAt_inter_nhds (hO.mem_nhds hFO)]
      exact Submodule.subset_span
        (hXs.mem_mtangentConeAt_of_isInvariant (Flow.isInvariant_stableSet _ b) hyS)
    -- The range of the derivative of `F` contains that of its parameter derivative.
    have hpar : LinearMap.range (mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E)
          (fun s' : ι → ℝ ↦ flowOf (X₀ + ∑ i, s' i • Y i) T (ιa u)) s).toLinearMap ≤
        (mfderiv (𝓘(ℝ, La).prod 𝓘(ℝ, ι → ℝ)) 𝓘(ℝ, E) F (u, s)).range := by
      have h := mfderiv_comp s ((hF (u, s)).mdifferentiableAt (by simp))
        (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
      simp only [Function.comp_def, mfderiv_prod_right] at h
      rw [hFdef] at h ⊢
      rw [h]
      exact LinearMap.range_comp_le_range _ _
    have hcast : (((tangentSpaceCast 𝓘(ℝ, E) (ιb z) (F (u, s))).toContinuousLinearMap).comp
        (mfderiv 𝓘(ℝ, Lb) 𝓘(ℝ, E) ιb z)).range =
        LinearMap.range ((mfderiv 𝓘(ℝ, Lb) 𝓘(ℝ, E) ιb z).toLinearMap : Lb →ₗ[ℝ] E) := by
      ext v
      exact ⟨fun ⟨w, hw⟩ ↦ ⟨w, (tangentSpaceCast_apply (I := 𝓘(ℝ, E)) _ _ _).symm.trans hw⟩,
        fun ⟨w, hw⟩ ↦ ⟨w, (tangentSpaceCast_apply (I := 𝓘(ℝ, E)) _ _ _).trans hw⟩⟩
    have hspanW' := hspanW
    simp only [mem_preimage, mem_ofPred_eq] at hspanW'
    refine eq_top_iff.2 (hspanW'.symm.le.trans (sup_le_sup hpar ?_))
    rw [hcast, hX₀.range_mfderiv_eq_span_mtangentConeAt_stableSet hLb hιb hrb z, ← hz]
    exact (Submodule.span_singleton_le_iff_mem _ _).2 hmem
  have hk : ((finrank ℝ La + finrank ℝ Lb - finrank ℝ E + 1 : ℕ) : ℕ∞ω) ≤ ∞ := by
    exact WithTop.coe_le_coe.2 le_top
  filter_upwards [hF.contMDiffOn.ae_range_mfderiv_sup_span_mtangentConeAt_eq_top ν hW
    hιb.contMDiff hιb.isEmbedding hk htrans] with s hs hsδ hXs x hxC hyO hyS
  obtain ⟨u, rfl⟩ : x ∈ range ιa := hra ▸ hCu hxC
  have hyS0 : flowOf (X₀ + ∑ i, s i • Y i) T (ιa u) ∈ range ιb :=
    hrb ▸ ((hSO s hsδ hXs) ▸ ⟨hyS, hyO⟩ :
      flowOf (X₀ + ∑ i, s i • Y i) T (ιa u) ∈ hX₀.flow.stableSet b ∩ O).1
  have huW : (u, s) ∈ W := by
    refine ⟨⟨⟨hsδ, hCO' hxC⟩, hyO⟩, ?_⟩
    simp only [mem_preimage, mem_ofPred_eq]
    exact hspan s hsδ _ hxC
  refine eq_top_iff.2 ((hs u huW hyS0).symm.le.trans (sup_le_sup ?_ ?_))
  · -- The slice carries the open set `ι_a⁻¹ O'` into the unstable set of `a` for `Xₛ`.
    have hd : MDifferentiableAt 𝓘(ℝ, La) 𝓘(ℝ, E) (fun v ↦ F (v, s)) u :=
      ((hF.comp (contMDiff_id.prodMk contMDiff_const)) u).mdifferentiableAt (by simp)
    exact hXs.range_mfderiv_flowOf_comp_le_span_mtangentConeAt_unstableSet (hO'.preimage hιac)
      (fun v hv ↦ ((hUO s hsδ hXs).symm ▸ ⟨hra ▸ mem_range_self v, hv⟩ :
        ιa v ∈ hXs.flow.unstableSet a ∩ O').1) T (hCO' hxC) hd
  · rw [hrb, ← mtangentConeAt_inter_nhds (hO.mem_nhds hyO), ← hSO s hsδ hXs,
      mtangentConeAt_inter_nhds (hO.mem_nhds hyO)]
    exact le_rfl

end IsAdaptedPseudoGradient

end TauCeti

end
