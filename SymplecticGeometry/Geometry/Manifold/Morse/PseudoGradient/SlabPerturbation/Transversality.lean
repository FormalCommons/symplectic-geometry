/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import TauCeti.Geometry.Manifold.Morse.PseudoGradient.Flow
public import TauCeti.Geometry.Manifold.TangentCone.Basic
import SymplecticGeometry.Geometry.Manifold.Flow.Parametric.Basic
import SymplecticGeometry.Geometry.Manifold.Flow.Parametric.Spanning
import SymplecticGeometry.Geometry.Manifold.IsManifold.Basic
import SymplecticGeometry.Geometry.Manifold.Morse.Stable.Tangent
import SymplecticGeometry.Geometry.Manifold.Sard.Transversality.Local
import TauCeti.Geometry.Manifold.MFDeriv.Prod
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
`TauCeti.IsAdaptedPseudoGradient.exists_pos_forall_norm_lt_add_sum_smul`; and if the spanning
condition holds at the parameter `0` on a compact `C`, it holds for small `s` by
`TauCeti.exists_pos_forall_range_mfderiv_flowOf_add_sum_smul_comp_sup_span_eq_top`. The two
agreement conditions are meant for the slab arrangement: the `Y i` vanish outside
`f⁻¹' (c₁, c₂)`, with `O' = {f > c₂}` and `O = {f < c₁}`. The perturbation then changes neither
the unstable set of `a` above the slab nor the stable set of `b` below it. The library does not
prove these local agreements yet (issue #18225). The global statements
`TauCeti.IsAdaptedPseudoGradient.unstableSet_add_sum_smul_eq` and
`TauCeti.IsAdaptedPseudoGradient.stableSet_add_sum_smul_eq` do not serve here: when the `Y i`
vanish on the whole sublevel or superlevel set that they need, `Xₛ = X₀` along the orbits that
matter, the parameter derivative there is `0`, and the spanning condition can hold only in
dimension at most `1`.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `ae_span_mtangentConeAt_unstableSet_sup_span_mtangentConeAt_stableSet_add_sum_smul_eq_top`:
  for almost every small parameter, the perturbed unstable set of `a` and stable set of `b` are
  transverse at the time-`T` images of the points of `C` that lie in `O` and in the perturbed
  stable set of `b`.

## Proof

Parametrize `W^u_{X₀}(a)` and `W^s_{X₀}(b)` by smooth embeddings `e_a` and `e_b` of vector spaces
(`TauCeti.IsAdaptedPseudoGradient.exists_isSmoothEmbedding_unstableSet` and
`TauCeti.IsAdaptedPseudoGradient.exists_isSmoothEmbedding_stableSet`), and consider the smooth
family `F (u, s) = φₛ(T, e_a u)` (`TauCeti.contMDiff_flowOf_add_sum_smul`) on the open set `W` of
the `(u, s)` with `‖s‖ < δ`, `e_a u ∈ O'`, `F (u, s) ∈ O` and the spanning condition at
`(T, e_a u, s)`, which is open
(`TauCeti.isOpen_setOfPred_range_mfderiv_flowOf_add_sum_smul_comp_sup_span_eq_top`). There `F` is
transverse to `e_b`: the range of its derivative contains that of the parameter derivative; the
range of the derivative of `e_b` is the tangent space of `W^s_{X₀}(b)`
(`TauCeti.IsAdaptedPseudoGradient.range_mfderiv_eq_span_mtangentConeAt_stableSet`); and this
tangent space contains the line of `Xₛ`, since near the end point it is the tangent space of the
stable set of `b` for `Xₛ`, to which `Xₛ` is tangent
(`TauCeti.IsAdaptedPseudoGradient.mem_mtangentConeAt_of_isInvariant`). Parametric transversality
on an open set (`ContMDiffOn.ae_range_mfderiv_sup_span_mtangentConeAt_eq_top`) then makes almost
every slice `F (·, s)` transverse to `W^s_{X₀}(b)`, which near the end point is the stable set of
`b` for `Xₛ` (`TauCeti.mtangentConeAt_inter_nhds`). Finally `F (·, s)` carries the open set
`e_a⁻¹ O'` into the unstable set of `a` for `Xₛ`, which is invariant under `φₛ`, so the range of
the derivative of the slice lies in its tangent space
(`TauCeti.IsAdaptedPseudoGradient.range_mfderiv_flowOf_comp_le_span_mtangentConeAt_unstableSet`).

This is the analogue, for perturbations of a pseudo-gradient on a manifold rather than of a
function on a vector space, of Tau Ceti's
`TauCeti.ae_span_tangentConeAt_unstableSet_sup_span_tangentConeAt_stableSet_perturb_eq_top`, and
its proof follows that one; parametrizing both invariant sets by embeddings follows the proof of
Tau Ceti's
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
  obtain ⟨La, -, ea, hea, hra, -, -⟩ := hX₀.exists_isSmoothEmbedding_unstableSet hf ha
  obtain ⟨Lb, hLb, eb, heb, hrb, -, -⟩ := hX₀.exists_isSmoothEmbedding_stableSet hb
  -- The family `F (u, s) = φₛ(T, e_a u)`.
  set F : La × (ι → ℝ) → M := fun p ↦ flowOf (X₀ + ∑ i, p.2 i • Y i) T (ea p.1)
  have hF : ContMDiff (𝓘(ℝ, La).prod 𝓘(ℝ, ι → ℝ)) 𝓘(ℝ, E) ∞ F :=
    (contMDiff_flowOf_add_sum_smul le_top hX₀.contMDiff hY).comp
      (contMDiff_snd.prodMk (contMDiff_const.prodMk (hea.contMDiff.comp contMDiff_fst)))
  -- The open set of `(u, s)` with `‖s‖ < δ`, `e_a u ∈ O'`, `F (u, s) ∈ O` and spanning.
  have hS := isOpen_setOfPred_range_mfderiv_flowOf_add_sum_smul_comp_sup_span_eq_top
    (hX₀.contMDiff.of_le (by simp)) (fun i ↦ (hY i).of_le (by simp))
    (ContinuousLinearMap.id ℝ (ι → ℝ))
  set W : Set (La × (ι → ℝ)) := {p | ‖p.2‖ < δ} ∩ (ea ∘ Prod.fst) ⁻¹' O' ∩ F ⁻¹' O ∩
    (fun p ↦ ((T, ea p.1, p.2) : ℝ × M × (ι → ℝ))) ⁻¹' {q : ℝ × M × (ι → ℝ) |
      LinearMap.range ((mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E)
          (fun s ↦ flowOf (X₀ + ∑ i, s i • Y i) q.1 q.2.1) q.2.2).comp
            (ContinuousLinearMap.id ℝ (ι → ℝ))).toLinearMap ⊔
        (ℝ ∙ (X₀ + ∑ i, q.2.2 i • Y i) (flowOf (X₀ + ∑ i, q.2.2 i • Y i) q.1 q.2.1)) = ⊤}
  have heac : Continuous ea := hea.contMDiff.continuous
  have hW : IsOpen W :=
    (((isOpen_lt continuous_snd.norm continuous_const).inter
      (hO'.preimage (heac.comp continuous_fst))).inter (hO.preimage hF.continuous)).inter
      (hS.preimage (continuous_const.prodMk ((heac.comp continuous_fst).prodMk continuous_snd)))
  -- `F` is transverse to `e_b` on `W`.
  have htrans : ∀ p ∈ W, ∀ z, F p = eb z →
      (mfderiv (𝓘(ℝ, La).prod 𝓘(ℝ, ι → ℝ)) 𝓘(ℝ, E) F p).range ⊔
        (((tangentSpaceCast 𝓘(ℝ, E) (eb z) (F p)).toContinuousLinearMap).comp
          (mfderiv 𝓘(ℝ, Lb) 𝓘(ℝ, E) eb z)).range = ⊤ := by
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
          (fun s' : ι → ℝ ↦ flowOf (X₀ + ∑ i, s' i • Y i) T (ea u)) s).toLinearMap ≤
        (mfderiv (𝓘(ℝ, La).prod 𝓘(ℝ, ι → ℝ)) 𝓘(ℝ, E) F (u, s)).range := by
      rintro _ ⟨v, rfl⟩
      exact ⟨(0, v), MDifferentiableAt.mfderiv_uncurry_apply_zero_mk (f := fun u s ↦ F (u, s))
        ((hF (u, s)).mdifferentiableAt (by simp)) v⟩
    have hspanW' := hspanW
    simp only [mem_preimage, mem_ofPred_eq] at hspanW'
    refine eq_top_iff.2 (hspanW'.symm.le.trans (sup_le_sup hpar ?_))
    rw [range_tangentSpaceCast_comp,
      hX₀.range_mfderiv_eq_span_mtangentConeAt_stableSet hLb heb hrb z, ← hz]
    exact (Submodule.span_singleton_le_iff_mem _ _).2 hmem
  have hk : ((finrank ℝ La + finrank ℝ Lb - finrank ℝ E + 1 : ℕ) : ℕ∞ω) ≤ ∞ := by
    exact WithTop.coe_le_coe.2 le_top
  filter_upwards [hF.contMDiffOn.ae_range_mfderiv_sup_span_mtangentConeAt_eq_top ν hW
    heb.contMDiff heb.isEmbedding hk htrans] with s hs hsδ hXs x hxC hyO hyS
  obtain ⟨u, rfl⟩ : x ∈ range ea := hra ▸ hCu hxC
  have hyS0 : flowOf (X₀ + ∑ i, s i • Y i) T (ea u) ∈ range eb :=
    hrb ▸ ((hSO s hsδ hXs) ▸ ⟨hyS, hyO⟩ :
      flowOf (X₀ + ∑ i, s i • Y i) T (ea u) ∈ hX₀.flow.stableSet b ∩ O).1
  have huW : (u, s) ∈ W := by
    refine ⟨⟨⟨hsδ, hCO' hxC⟩, hyO⟩, ?_⟩
    simp only [mem_preimage, mem_ofPred_eq]
    exact hspan s hsδ _ hxC
  refine eq_top_iff.2 ((hs u huW hyS0).symm.le.trans (sup_le_sup ?_ ?_))
  · -- The slice carries the open set `e_a⁻¹ O'` into the unstable set of `a` for `Xₛ`.
    exact hXs.range_mfderiv_flowOf_comp_le_span_mtangentConeAt_unstableSet (hO'.preimage heac)
      (fun v hv ↦ ((hUO s hsδ hXs).symm ▸ ⟨hra ▸ mem_range_self v, hv⟩ :
        ea v ∈ hXs.flow.unstableSet a ∩ O').1) T (hCO' hxC)
  · rw [hrb, ← mtangentConeAt_inter_nhds (hO.mem_nhds hyO), ← hSO s hsδ hXs,
      mtangentConeAt_inter_nhds (hO.mem_nhds hyO)]
    exact le_rfl

end IsAdaptedPseudoGradient

end TauCeti

end
