/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Compactness.UniformData
public import TauCeti.Geometry.Symplectic.Floer.Compactness.Closed
import SymplecticGeometry.Geometry.Symplectic.Floer.Compactness.Attachment
import SymplecticGeometry.Geometry.Symplectic.Floer.Compactness.Neck.Closed
import SymplecticGeometry.Geometry.Symplectic.Floer.Compactness.Neck.Energy
import SymplecticGeometry.Geometry.Symplectic.Floer.Compactness.Neck.Middle
import TauCeti.Geometry.Symplectic.Floer.Compactness.Annulus.Energy

/-!
# Middles of necks and attachment of bubbles for Floer data at converging parameters

Let `ω` be a nondegenerate two-form on a closed manifold `M`, and let the Floer data `J_p(z, x)`,
`K_{s,p}`, `K_{t,p}` depend on a parameter `p` of a finite-dimensional real normed space `P`, as in
`SymplecticGeometry/Geometry/Symplectic/Floer/Compactness/Neck/Closed.lean`: jointly `C²` on
`W × (chart target)` for an open set `W ⊆ P × (ℝ × ℝ)`, tamed by `ω`, uniformly tame with respect
to an injective differentiable map `e : M → F`, and with Hamiltonian vector fields bounded through
`e`, over `C × D ⊆ W` for compact windows `C` of parameters and `D` of the domain. The maps `uₙ`
solve the Floer equation for the data at parameters `pₙ ∈ C` that may change with `n`, and every
threshold below depends only on the data over `C × D`, not on the sequence.

* `IsNondegenerate.exists_pos_forall_tendsto_setIntegral_annulus_of_tendsto_parametric`: the
  energies of necks `aₙ ≤ |w - w₀ₙ| ≤ bₙ` tend to `0` when those of their collars and the outer
  radii `bₙ` do;
* `IsNondegenerate.exists_pos_forall_eventually_dist_lt_annulus_of_tendsto_parametric`: the
  middles `2 aₙ ≤ |w - w₀ₙ| ≤ 3 bₙ / 4` of such necks then have images through `e` of diameter
  tending to `0`;
* `IsNondegenerate.exists_pos_forall_eventually_dist_lt_annulus_of_floer_nested_parametric`:
  for a bubble formed at centres `sₙ` and scales `εₙ` inside an outer rescaling at centres `c'ₙ`
  and scales `κₙ`, the middles `2 R εₙ ≤ |w - sₙ| ≤ 3 r κₙ / 4` of the necks have images through
  `e` of small diameter, for large `R` and then small `r`;
* `exists_pos_forall_eventually_dist_lt_annulus_of_tendsto_nhdsNE_of_floer_nested_parametric`,
  in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`:
  for a bubble formed at centres `sₙ` and scales `εₙ` inside an outer rescaling
  `z ↦ uₙ(c'ₙ + κₙ z)` that converges off `z₀` through `e` to a map `f` with `f(z) → x` as
  `z → z₀`, the middles `2 R εₙ ≤ |w - sₙ| ≤ 3 r κₙ / 4` of the necks map close to `x`, for large
  `R` and then small `r`;
* `IsNondegenerate.exists_pos_forall_eq_of_tendsto_rescale_of_floer_nested_parametric`: if
  moreover the rescalings `w ↦ uₙ(sₙ + εₙ w)` converge through `e` near infinity to `g` with
  `g(w) → y` as `w → ∞`, then `x = y`: the bubble is attached at its bubbling point;
* `IsNondegenerate.exists_pos_forall_tendsto_nhdsNE_of_tendsto_rescale_of_floer_nested_parametric`:
  under the same hypotheses but without the limit `x` of `f` at `z₀`, `f(z) → y` as `z → z₀`,
  from the neck estimates and the point-set steps
  `SymplecticGeometry.forall_eventually_dist_lt_annulus_of_forall_eventually_dist_lt_rescale` and
  `SymplecticGeometry.tendsto_nhdsNE_of_forall_eventually_dist_lt_annulus_nested` of
  `SymplecticGeometry/Geometry/Symplectic/Floer/Compactness/Neck/Middle.lean`, without a removal
  of singularities.

These are the forms in which the neck estimates apply to consecutive levels of a bubble tree of
maps that solve the Floer equation at parameters converging in `C`.

The proofs adapt those of Tau Ceti's
`IsNondegenerate.exists_pos_forall_tendsto_setIntegral_annulus_of_tendsto` and
`IsNondegenerate.exists_pos_forall_eventually_dist_lt_annulus_of_tendsto` (in the namespace
`TauCeti.SmoothTwoForm` of `TauCeti/Geometry/Symplectic/Floer/Compactness/Annulus/Closed.lean`),
and of
`IsNondegenerate.exists_pos_forall_eventually_dist_lt_annulus_of_tendsto_nhdsNE_of_floer_nested`
(whose step on the diameters of the middles is the first theorem on outer rescalings here)
and `IsNondegenerate.exists_pos_forall_eq_of_tendsto_rescale_of_floer_nested` (in the same
namespace, of `TauCeti/Geometry/Symplectic/Floer/Compactness/Attachment.lean`). Those use the data
only through the neck estimates in a closed manifold and through bounds for each map; here the
neck estimates are the ones uniform over `C`,
`IsNondegenerate.exists_pos_forall_dist_lt_annulus_of_sq_lt_parametric`,
`IsNondegenerate.exists_pos_exists_forall_setIntegral_annulus_le_add_sq_parametric` and
`IsNondegenerate.exists_pos_forall_eventually_setIntegral_annulus_lt_of_floer_nested_parametric`,
and the bounds for each map are applied with the data at `pₙ`. The point-set steps that Tau
Ceti's proofs use as they stand,
`TauCeti.SmoothTwoForm.eventually_eventually_mul_sq_lt_of_annulus_subset`,
`TauCeti.SmoothTwoForm.forall_eventually_dist_lt_annulus_of_forall_eventually_dist_lt_nested` and
`TauCeti.SmoothTwoForm.eq_of_forall_eventually_dist_lt_annulus_nested`, are copied from Tau Ceti
in `SymplecticGeometry/Geometry/Symplectic/Floer/Compactness/Attachment.lean`.
The last theorem reads a limit through the closed embedding `e`, as Tau Ceti's
`IsNondegenerate.exists_pos_forall_tendsto_of_tendsto_cobounded_of_floer` does.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Section 4.7 (bubbles connect: the energy and the image of the necks in the soft rescaling) and
  Section 8.1 (the inhomogeneous equation).
* [T. H. Parker and J. G. Wolfson, *Pseudo-holomorphic maps and bubble trees*][ParkerWolfson1993]
-/

public section

open Bornology Complex Filter Function MeasureTheory Metric Set Topology
open scoped Manifold

namespace TauCeti.SmoothTwoForm

variable {E H M F P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {ω : SmoothTwoForm I M}
  {Ks Kt : P → ℝ × ℝ → M → ℝ}
  {J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

/-- **No energy is lost in the necks of Floer solutions in a closed manifold, for data at
parameters in a compact window.** Under the hypotheses on the data of
`IsNondegenerate.exists_pos_forall_dist_lt_annulus_of_sq_lt_parametric`, there is `δ > 0` with the
following property. Along a filter `l`, let `u i` be `C³` solutions of the Floer equation for the
data at parameters `p i ∈ C` on open sets `Ω i ⊆ D` containing the annuli
`a i / 4 ≤ |w - w₀ i| ≤ 2 b i`, `0 < a i ≤ b i`, with energy less than `δ` there, all eventually.
If the energies of the collars `a i / 2 ≤ |w - w₀ i| ≤ 3 a i / 2` and
`b i / 2 ≤ |w - w₀ i| ≤ 3 b i / 2` and the outer radii `b i` tend to `0`, then the energies of the
necks `a i ≤ |w - w₀ i| ≤ b i` tend to `0`. The threshold `δ` does not depend on the parameters.

This is Tau Ceti's `IsNondegenerate.exists_pos_forall_tendsto_setIntegral_annulus_of_tendsto` for
data that depend on a parameter. Tau Ceti's theorem asks the structures to be tamed on an open
neighbourhood of `D`; here they are asked to be tamed on `C × D` only. -/
theorem IsNondegenerate.exists_pos_forall_tendsto_setIntegral_annulus_of_tendsto_parametric
    (hω : ω.IsNondegenerate) {e : M → F} (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x)
    (he_inj : Injective e) {W : Set (P × (ℝ × ℝ))} {C : Set P} {D : Set (ℝ × ℝ)} (hC : IsCompact C)
    (hD : IsCompact D) {c B : ℝ} (hF : hω.IsUniformFloerData e J Ks Kt W C D c B) :
    ∃ δ > 0, ∀ ⦃ι : Type*⦄ ⦃l : Filter ι⦄ ⦃p : ι → P⦄ ⦃u : ι → ℝ × ℝ → M⦄
      ⦃Ω : ι → Set (ℝ × ℝ)⦄ ⦃w₀ : ι → ℂ⦄ ⦃a b : ι → ℝ⦄, (∀ᶠ i in l, p i ∈ C) →
      (∀ᶠ i in l, 0 < a i) → (∀ᶠ i in l, a i ≤ b i) →
      (∀ᶠ i in l, IsOpen (Ω i)) → (∀ᶠ i in l, Ω i ⊆ D) →
      (∀ᶠ i in l, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u i) (Ω i)) →
      (∀ᶠ i in l, ∀ y ∈ Ω i, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J (p i) y (u i y)) (ω.perturbedMFDeriv (Ks (p i)) (Kt (p i)) (u i) y).toLinearMap) →
      (∀ᶠ i in l, ∀ w ∈ {w : ℂ | a i / 4 ≤ ‖w - w₀ i‖ ∧ ‖w - w₀ i‖ ≤ 2 * b i},
        equivRealProdCLM w ∈ Ω i) →
      (∀ᶠ i in l, ∫ w in {w : ℂ | a i / 4 ≤ ‖w - w₀ i‖ ∧ ‖w - w₀ i‖ ≤ 2 * b i},
        ω.floerEnergyDensity (Ks (p i)) (Kt (p i)) (u i) (equivRealProdCLM w) < δ) →
      Tendsto (fun i ↦ ∫ w in {w : ℂ | a i / 2 ≤ ‖w - w₀ i‖ ∧ ‖w - w₀ i‖ ≤ 3 * a i / 2},
        ω.floerEnergyDensity (Ks (p i)) (Kt (p i)) (u i) (equivRealProdCLM w)) l (𝓝 0) →
      Tendsto (fun i ↦ ∫ w in {w : ℂ | b i / 2 ≤ ‖w - w₀ i‖ ∧ ‖w - w₀ i‖ ≤ 3 * b i / 2},
        ω.floerEnergyDensity (Ks (p i)) (Kt (p i)) (u i) (equivRealProdCLM w)) l (𝓝 0) →
      Tendsto b l (𝓝 0) →
      Tendsto (fun i ↦ ∫ w in {w : ℂ | a i ≤ ‖w - w₀ i‖ ∧ ‖w - w₀ i‖ ≤ b i},
        ω.floerEnergyDensity (Ks (p i)) (Kt (p i)) (u i) (equivRealProdCLM w)) l (𝓝 0) := by
  have hJt := hF.tames
  obtain ⟨δ, hδ, C', hC'⟩ := hω.exists_pos_exists_forall_setIntegral_annulus_le_add_sq_parametric
    he he_inj hC hD hF
  refine ⟨δ, hδ, fun ι l p u Ω w₀ a b hp ha hab hΩ hΩD hu hfl hAΩ hE hEa hEb hb ↦ ?_⟩
  have hb2 : Tendsto (fun i ↦ b i ^ 2) l (𝓝 0) := by simpa using hb.pow 2
  have hsum := ((hEa.add hEb).add hb2).const_mul C'
  rw [add_zero, add_zero, mul_zero] at hsum
  refine squeeze_zero' ?_ ?_ hsum
  · filter_upwards [hp, ha, hab, hΩD, hfl, hAΩ] with i hp ha hab hΩD hfl hAΩ
    exact setIntegral_nonneg_of_ae_restrict (hω.ae_nonneg_floerEnergyDensity_annulus hfl
      (fun y hy ↦ hJt (p i) hp y (hΩD hy) _)
      fun w hw ↦ hAΩ w ⟨by linarith [hw.1], by linarith [hw.2]⟩)
  · filter_upwards [hp, ha, hab, hΩ, hΩD, hu, hfl, hAΩ, hE, hb2.eventually (gt_mem_nhds hδ)]
      with i hp ha hab hΩ hΩD hu hfl hAΩ hE hb2
    exact hC' hp ha hab hΩ hΩD hu hfl hAΩ hE hb2

/-- **The middles of the necks of Floer solutions in a closed manifold shrink to points, for data
at parameters in a compact window.** Under the hypotheses of
`IsNondegenerate.exists_pos_forall_tendsto_setIntegral_annulus_of_tendsto_parametric`, there is
`δ > 0` such that, for solutions at parameters `p i ∈ C` as there, the images of the middles
`2 a i ≤ |w - w₀ i| ≤ 3 b i / 4` of the necks have diameters through `e` tending to `0`: for every
`ε > 0`, eventually any two of their points have images within `ε` of each other. The threshold
`δ` does not depend on the parameters.

This is Tau Ceti's `IsNondegenerate.exists_pos_forall_eventually_dist_lt_annulus_of_tendsto` for
data that depend on a parameter. Tau Ceti's theorem asks the structures to be tamed on an open
neighbourhood of `D`; here they are asked to be tamed on `C × D` only. -/
theorem IsNondegenerate.exists_pos_forall_eventually_dist_lt_annulus_of_tendsto_parametric
    (hω : ω.IsNondegenerate) {e : M → F} (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x)
    (he_inj : Injective e) {W : Set (P × (ℝ × ℝ))} {C : Set P} {D : Set (ℝ × ℝ)} (hC : IsCompact C)
    (hD : IsCompact D) {c B : ℝ} (hF : hω.IsUniformFloerData e J Ks Kt W C D c B) :
    ∃ δ > 0, ∀ ⦃ι : Type*⦄ ⦃l : Filter ι⦄ ⦃p : ι → P⦄ ⦃u : ι → ℝ × ℝ → M⦄
      ⦃Ω : ι → Set (ℝ × ℝ)⦄ ⦃w₀ : ι → ℂ⦄ ⦃a b : ι → ℝ⦄, (∀ᶠ i in l, p i ∈ C) →
      (∀ᶠ i in l, 0 < a i) → (∀ᶠ i in l, a i ≤ b i) →
      (∀ᶠ i in l, IsOpen (Ω i)) → (∀ᶠ i in l, Ω i ⊆ D) →
      (∀ᶠ i in l, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u i) (Ω i)) →
      (∀ᶠ i in l, ∀ y ∈ Ω i, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J (p i) y (u i y)) (ω.perturbedMFDeriv (Ks (p i)) (Kt (p i)) (u i) y).toLinearMap) →
      (∀ᶠ i in l, ∀ w ∈ {w : ℂ | a i / 4 ≤ ‖w - w₀ i‖ ∧ ‖w - w₀ i‖ ≤ 2 * b i},
        equivRealProdCLM w ∈ Ω i) →
      (∀ᶠ i in l, ∫ w in {w : ℂ | a i / 4 ≤ ‖w - w₀ i‖ ∧ ‖w - w₀ i‖ ≤ 2 * b i},
        ω.floerEnergyDensity (Ks (p i)) (Kt (p i)) (u i) (equivRealProdCLM w) < δ) →
      Tendsto (fun i ↦ ∫ w in {w : ℂ | a i / 2 ≤ ‖w - w₀ i‖ ∧ ‖w - w₀ i‖ ≤ 3 * a i / 2},
        ω.floerEnergyDensity (Ks (p i)) (Kt (p i)) (u i) (equivRealProdCLM w)) l (𝓝 0) →
      Tendsto (fun i ↦ ∫ w in {w : ℂ | b i / 2 ≤ ‖w - w₀ i‖ ∧ ‖w - w₀ i‖ ≤ 3 * b i / 2},
        ω.floerEnergyDensity (Ks (p i)) (Kt (p i)) (u i) (equivRealProdCLM w)) l (𝓝 0) →
      Tendsto b l (𝓝 0) → ∀ ε > 0, ∀ᶠ i in l,
        ∀ w₁ ∈ {w : ℂ | 2 * a i ≤ ‖w - w₀ i‖ ∧ ‖w - w₀ i‖ ≤ 3 * b i / 4},
        ∀ w₂ ∈ {w : ℂ | 2 * a i ≤ ‖w - w₀ i‖ ∧ ‖w - w₀ i‖ ≤ 3 * b i / 4},
          dist (e (u i (equivRealProdCLM w₁))) (e (u i (equivRealProdCLM w₂))) < ε := by
  obtain ⟨δ, hδ, hneck⟩ :=
    hω.exists_pos_forall_tendsto_setIntegral_annulus_of_tendsto_parametric he he_inj hC hD hF
  refine ⟨δ, hδ, fun ι l p u Ω w₀ a b hp ha hab hΩ hΩD hu hfl hAΩ hE hEa hEb hb ε hε ↦ ?_⟩
  obtain ⟨δ', hδ', hsmall⟩ := hω.exists_pos_forall_dist_lt_annulus_of_sq_lt_parametric he he_inj
    hC hD hF hε
  have hb2 : Tendsto (fun i ↦ (b i / 2) ^ 2) l (𝓝 0) := by simpa using (hb.div_const 2).pow 2
  -- The neck `a i ≤ |w - w₀ i| ≤ b i` is the annulus `4 a i / 4 ≤ |w - w₀ i| ≤ 2 (b i / 2)`.
  filter_upwards [hp, ha, hΩ, hΩD, hu, hfl, hAΩ,
    (hneck hp ha hab hΩ hΩD hu hfl hAΩ hE hEa hEb hb).eventually (gt_mem_nhds hδ'),
    hb2.eventually (gt_mem_nhds hδ')] with i hp ha hΩ hΩD hu hfl hAΩ hEi hbi w₁ hw₁ w₂ hw₂
  have h4 : 4 * a i / 4 = a i := by ring
  have h2 : 2 * (b i / 2) = b i := by ring
  refine hsmall (w₀ := w₀ i) (a := 4 * a i) (b := b i / 2) hp (by positivity) hΩ hΩD hu hfl
    (fun w hw ↦ hAΩ w ⟨?_, ?_⟩) (by rwa [h4, h2]) hbi w₁
    ⟨by linarith [hw₁.1], by linarith [hw₁.2]⟩ w₂ ⟨by linarith [hw₂.1], by linarith [hw₂.2]⟩
  · linarith [hw.1]
  · linarith [hw.1, hw.2]

namespace IsNondegenerate

/-- **The middles of the necks between a bubble of Floer solutions and its bubbling point in an
outer rescaling shrink to points, for data at parameters in a compact window.** Under the
hypotheses on the data of
`IsNondegenerate.exists_pos_forall_eventually_setIntegral_annulus_lt_of_floer_nested_parametric`,
there is `δ > 0` with the following property. Let `uₙ`, `pₙ`, `Ωₙ`, `sₙ`, `κₙ`, `εₙ` and `ρ` satisfy
the hypotheses of that theorem for this `δ`: eventually `C³` solutions on `Ωₙ ⊆ D` of the Floer
equation for the data at `pₙ ∈ C`, with energy less than `δ` on the annuli
`εₙ / 4 ≤ |w - sₙ| ≤ 2ρ κₙ` in `Ωₙ`, `εₙ / κₙ → 0⁺`, `κₙ > 0`, and inner collars
`R εₙ / 2 ≤ |w - sₙ| ≤ 3 R εₙ / 2` and outer collars `r κₙ / 2 ≤ |w - sₙ| ≤ 3 r κₙ / 2` of small
energy for large `R` and small `r`. Then for every `ε > 0`, for all large `R` and then all small
`r > 0`, eventually any two points of the middles `2 R εₙ ≤ |w - sₙ| ≤ 3 r κₙ / 4` of the necks
have images through `e` within `ε` of each other. No limit of the maps is assumed. The threshold
`δ` does not depend on the parameters.

This is the step of Tau Ceti's
`IsNondegenerate.exists_pos_forall_eventually_dist_lt_annulus_of_tendsto_nhdsNE_of_floer_nested`
that bounds the diameters of the middles, for data that depend on a parameter. Tau Ceti's theorem
asks the structures to be tamed on an open neighbourhood of `D`; here they are asked to be tamed
on `C × D` only. -/
theorem exists_pos_forall_eventually_dist_lt_annulus_of_floer_nested_parametric
    (hω : ω.IsNondegenerate) {e : M → F} (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x)
    (he_inj : Injective e) {W : Set (P × (ℝ × ℝ))} {C : Set P} {D : Set (ℝ × ℝ)} (hC : IsCompact C)
    (hD : IsCompact D) {c B : ℝ} (hF : hω.IsUniformFloerData e J Ks Kt W C D c B) :
    ∃ δ > 0, ∀ ⦃ι : Type*⦄ ⦃l : Filter ι⦄ ⦃p : ι → P⦄ ⦃u : ι → ℝ × ℝ → M⦄
      ⦃Ω : ι → Set (ℝ × ℝ)⦄ ⦃s : ι → ℂ⦄ ⦃ε κ : ι → ℝ⦄ ⦃ρ : ℝ⦄,
      Tendsto (fun n ↦ ε n / κ n) l (𝓝[>] 0) → (∀ᶠ n in l, 0 < κ n) → 0 < ρ →
      (∀ᶠ n in l, p n ∈ C) → (∀ᶠ n in l, IsOpen (Ω n)) → (∀ᶠ n in l, Ω n ⊆ D) →
      (∀ᶠ n in l, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u n) (Ω n)) →
      (∀ᶠ n in l, ∀ y ∈ Ω n, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J (p n) y (u n y)) (ω.perturbedMFDeriv (Ks (p n)) (Kt (p n)) (u n) y).toLinearMap) →
      (∀ᶠ n in l, ∀ w ∈ {w : ℂ | ε n / 4 ≤ ‖w - s n‖ ∧ ‖w - s n‖ ≤ 2 * (ρ * κ n)},
        equivRealProdCLM w ∈ Ω n) →
      (∀ᶠ n in l, ∫ w in {w : ℂ | ε n / 4 ≤ ‖w - s n‖ ∧ ‖w - s n‖ ≤ 2 * (ρ * κ n)},
        ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) (equivRealProdCLM w) < δ) →
      (∀ η > 0, ∀ᶠ R in atTop, ∀ᶠ n in l,
        ∫ w in {w : ℂ | R * ε n / 2 ≤ ‖w - s n‖ ∧ ‖w - s n‖ ≤ 3 * (R * ε n) / 2},
          ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) (equivRealProdCLM w) < η) →
      (∀ η > 0, ∀ᶠ r in 𝓝[>] 0, ∀ᶠ n in l,
        ∫ w in {w : ℂ | r * κ n / 2 ≤ ‖w - s n‖ ∧ ‖w - s n‖ ≤ 3 * (r * κ n) / 2},
          ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) (equivRealProdCLM w) < η) →
      ∀ ε' > 0, ∀ᶠ R in atTop, ∀ᶠ r in 𝓝[>] 0, ∀ᶠ n in l,
        ∀ w₁ ∈ {w : ℂ | 2 * (R * ε n) ≤ ‖w - s n‖ ∧ ‖w - s n‖ ≤ 3 * (r * κ n) / 4},
        ∀ w₂ ∈ {w : ℂ | 2 * (R * ε n) ≤ ‖w - s n‖ ∧ ‖w - s n‖ ≤ 3 * (r * κ n) / 4},
          dist (e (u n (equivRealProdCLM w₁))) (e (u n (equivRealProdCLM w₂))) < ε' := by
  obtain ⟨δ, hδ, hneck⟩ :=
    hω.exists_pos_forall_eventually_setIntegral_annulus_lt_of_floer_nested_parametric he he_inj
      hC hD hF
  refine ⟨δ, hδ, fun ι l p u Ω s ε κ ρ hεκ hκ hρ hp hΩ hΩD hu hfl hAΩ hE hin hout ε' hε' ↦ ?_⟩
  obtain ⟨δ₁, hδ₁, hsmall⟩ := hω.exists_pos_forall_dist_lt_annulus_of_sq_lt_parametric he he_inj
    hC hD hF hε'
  filter_upwards [hneck hεκ hκ hρ hp hΩ hΩD hu hfl hAΩ hE hin hout δ₁ hδ₁,
    eventually_ge_atTop 1] with R hR hR1
  filter_upwards [hR, Ioo_mem_nhdsGT hρ, eventually_eventually_mul_sq_lt_of_annulus_subset
    hD.isBounded hρ hεκ hκ hΩD hAΩ (by positivity : 0 < 4 * δ₁)] with r hr hrρ hr2
  filter_upwards [hr, hp, hΩ, hΩD, hu, hfl, hAΩ, hκ, hr2, hεκ self_mem_nhdsWithin]
    with n hn hpn hΩn hΩDn hun hfln hAΩn hκn hr2n (hεκn : 0 < ε n / κ n) w₁ hw₁ w₂ hw₂
  have hεn : 0 < ε n := (div_pos_iff_of_pos_right hκn).1 hεκn
  have hR0 : 0 < R * ε n := mul_pos (by linarith) hεn
  have hRε : ε n ≤ R * ε n := le_mul_of_one_le_left hεn.le hR1
  have hrκ : r * κ n ≤ ρ * κ n := mul_le_mul_of_nonneg_right hrρ.2.le hκn.le
  have hb2 : (r * κ n / 2) ^ 2 < δ₁ := by linarith [div_pow (r * κ n) 2 2]
  -- The neck `R εₙ ≤ |w - sₙ| ≤ r κₙ` is the annulus `a / 4 ≤ |w - sₙ| ≤ 2b` for `a = 4 R εₙ`
  -- and `b = r κₙ / 2`, whose middle `a / 2 ≤ |w - sₙ| ≤ 3b / 2` has image of diameter less
  -- than `ε'`.
  have h4 : 4 * (R * ε n) / 4 = R * ε n := by ring
  have h2 : 2 * (r * κ n / 2) = r * κ n := by ring
  exact hsmall (w₀ := s n) (a := 4 * (R * ε n)) (b := r * κ n / 2) hpn (by positivity) hΩn hΩDn
    hun hfln (fun w hw ↦ hAΩn w ⟨by linarith [hw.1], by linarith [hw.2]⟩) (by rwa [h4, h2]) hb2
    w₁ ⟨by linarith [hw₁.1], by linarith [hw₁.2]⟩ w₂ ⟨by linarith [hw₂.1], by linarith [hw₂.2]⟩

/-- **The neck between a bubble of Floer solutions and its bubbling point in an outer rescaling
maps close to the bubbling point, for data at parameters in a compact window.** Under the
hypotheses on the data of
`IsNondegenerate.exists_pos_forall_eventually_setIntegral_annulus_lt_of_floer_nested_parametric`,
there is `δ > 0` with the following property. Let `uₙ`, `pₙ`, `Ωₙ`, `sₙ`, `κₙ`, `εₙ` and `ρ` satisfy
the hypotheses of that theorem for this `δ`: eventually `C³` solutions on `Ωₙ ⊆ D` of the Floer
equation for the data at `pₙ ∈ C`, with energy less than `δ` on the annuli
`εₙ / 4 ≤ |w - sₙ| ≤ 2ρ κₙ` in `Ωₙ`, `εₙ / κₙ → 0⁺`, and inner and outer collars of small energy.
Suppose moreover that the centres, read in the outer rescaling, tend to `z₀`,
`κₙ⁻¹ (sₙ - c'ₙ) → z₀`, that the outer rescalings converge off `z₀` through `e`,
`e (uₙ(c'ₙ + κₙ z)) → e (f(z))` for every `z ≠ z₀` near `z₀`, and that `f(z) → x` as `z → z₀`.
Then for every `ε > 0`, for all large `R` and then all small `r > 0`, the middles
`2 R εₙ ≤ |w - sₙ| ≤ 3 r κₙ / 4` of the necks are eventually mapped into the `ε`-neighbourhood of
`x`, measured through `e`. The threshold `δ` does not depend on the parameters.

This is Tau Ceti's
`IsNondegenerate.exists_pos_forall_eventually_dist_lt_annulus_of_tendsto_nhdsNE_of_floer_nested`
for data that depend on a parameter. Tau Ceti's theorem asks the structures to be tamed on an
open neighbourhood of `D`; here they are asked to be tamed on `C × D` only. -/
theorem exists_pos_forall_eventually_dist_lt_annulus_of_tendsto_nhdsNE_of_floer_nested_parametric
    (hω : ω.IsNondegenerate) {e : M → F} (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x)
    (he_inj : Injective e) {W : Set (P × (ℝ × ℝ))} {C : Set P} {D : Set (ℝ × ℝ)} (hC : IsCompact C)
    (hD : IsCompact D) {c B : ℝ} (hF : hω.IsUniformFloerData e J Ks Kt W C D c B) :
    ∃ δ > 0, ∀ ⦃ι : Type*⦄ ⦃l : Filter ι⦄ ⦃p : ι → P⦄ ⦃u : ι → ℝ × ℝ → M⦄
      ⦃Ω : ι → Set (ℝ × ℝ)⦄ ⦃s c' : ι → ℂ⦄ ⦃ε κ : ι → ℝ⦄ ⦃ρ : ℝ⦄ ⦃z₀ : ℂ⦄ ⦃f : ℂ → M⦄ ⦃x : M⦄,
      Tendsto (fun n ↦ ε n / κ n) l (𝓝[>] 0) → (∀ᶠ n in l, 0 < κ n) → 0 < ρ →
      (∀ᶠ n in l, p n ∈ C) → (∀ᶠ n in l, IsOpen (Ω n)) → (∀ᶠ n in l, Ω n ⊆ D) →
      (∀ᶠ n in l, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u n) (Ω n)) →
      (∀ᶠ n in l, ∀ y ∈ Ω n, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J (p n) y (u n y)) (ω.perturbedMFDeriv (Ks (p n)) (Kt (p n)) (u n) y).toLinearMap) →
      (∀ᶠ n in l, ∀ w ∈ {w : ℂ | ε n / 4 ≤ ‖w - s n‖ ∧ ‖w - s n‖ ≤ 2 * (ρ * κ n)},
        equivRealProdCLM w ∈ Ω n) →
      (∀ᶠ n in l, ∫ w in {w : ℂ | ε n / 4 ≤ ‖w - s n‖ ∧ ‖w - s n‖ ≤ 2 * (ρ * κ n)},
        ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) (equivRealProdCLM w) < δ) →
      (∀ η > 0, ∀ᶠ R in atTop, ∀ᶠ n in l,
        ∫ w in {w : ℂ | R * ε n / 2 ≤ ‖w - s n‖ ∧ ‖w - s n‖ ≤ 3 * (R * ε n) / 2},
          ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) (equivRealProdCLM w) < η) →
      (∀ η > 0, ∀ᶠ r in 𝓝[>] 0, ∀ᶠ n in l,
        ∫ w in {w : ℂ | r * κ n / 2 ≤ ‖w - s n‖ ∧ ‖w - s n‖ ≤ 3 * (r * κ n) / 2},
          ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) (equivRealProdCLM w) < η) →
      Tendsto (fun n ↦ (κ n)⁻¹ • (s n - c' n)) l (𝓝 z₀) →
      (∀ᶠ z in 𝓝[≠] z₀,
        Tendsto (fun n ↦ e (u n (equivRealProdCLM (c' n + κ n • z)))) l (𝓝 (e (f z)))) →
      Tendsto f (𝓝[≠] z₀) (𝓝 x) →
      ∀ ε' > 0, ∀ᶠ R in atTop, ∀ᶠ r in 𝓝[>] 0, ∀ᶠ n in l,
        ∀ w ∈ {w : ℂ | 2 * (R * ε n) ≤ ‖w - s n‖ ∧ ‖w - s n‖ ≤ 3 * (r * κ n) / 4},
          dist (e (u n (equivRealProdCLM w))) (e x) < ε' := by
  obtain ⟨δ, hδ, hdiam⟩ :=
    hω.exists_pos_forall_eventually_dist_lt_annulus_of_floer_nested_parametric he he_inj hC hD hF
  exact ⟨δ, hδ, fun ι l p u Ω s c' ε κ ρ z₀ f x hεκ hκ hρ hp hΩ hΩD hu hfl hAΩ hE hin hout hs hf
    hx ↦ forall_eventually_dist_lt_annulus_of_forall_eventually_dist_lt_nested
      (MDifferentiable.continuous he) hεκ hκ hs hf hx
      (hdiam hεκ hκ hρ hp hΩ hΩD hu hfl hAΩ hE hin hout)⟩

/-- **A bubble of Floer solutions is attached at its bubbling point in an outer rescaling, for
data at parameters in a compact window.** Under the hypotheses of
`exists_pos_forall_eventually_dist_lt_annulus_of_tendsto_nhdsNE_of_floer_nested_parametric`, with
the same threshold `δ` and a nontrivial filter `l`, suppose moreover that the rescaled maps
`w ↦ uₙ(sₙ + εₙ w)` converge through `e` near infinity to a map `g`, and that `g(w) → y` as
`w → ∞`. Then `x = y`: the limit at infinity of the bubble is the value at the bubbling point `z₀`
of the limit of the outer rescaling. The threshold `δ` does not depend on the parameters.

This is Tau Ceti's `IsNondegenerate.exists_pos_forall_eq_of_tendsto_rescale_of_floer_nested` for
data that depend on a parameter. Tau Ceti's theorem asks the structures to be tamed on an open
neighbourhood of `D`; here they are asked to be tamed on `C × D` only. -/
theorem exists_pos_forall_eq_of_tendsto_rescale_of_floer_nested_parametric
    (hω : ω.IsNondegenerate) {e : M → F} (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x)
    (he_inj : Injective e) {W : Set (P × (ℝ × ℝ))} {C : Set P} {D : Set (ℝ × ℝ)} (hC : IsCompact C)
    (hD : IsCompact D) {c B : ℝ} (hF : hω.IsUniformFloerData e J Ks Kt W C D c B) :
    ∃ δ > 0, ∀ ⦃ι : Type*⦄ ⦃l : Filter ι⦄ [l.NeBot] ⦃p : ι → P⦄ ⦃u : ι → ℝ × ℝ → M⦄
      ⦃Ω : ι → Set (ℝ × ℝ)⦄ ⦃s c' : ι → ℂ⦄ ⦃ε κ : ι → ℝ⦄ ⦃ρ : ℝ⦄ ⦃z₀ : ℂ⦄ ⦃f : ℂ → M⦄ ⦃x : M⦄
      ⦃g : ℂ → M⦄ ⦃y : M⦄,
      Tendsto (fun n ↦ ε n / κ n) l (𝓝[>] 0) → (∀ᶠ n in l, 0 < κ n) → 0 < ρ →
      (∀ᶠ n in l, p n ∈ C) → (∀ᶠ n in l, IsOpen (Ω n)) → (∀ᶠ n in l, Ω n ⊆ D) →
      (∀ᶠ n in l, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u n) (Ω n)) →
      (∀ᶠ n in l, ∀ y ∈ Ω n, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J (p n) y (u n y)) (ω.perturbedMFDeriv (Ks (p n)) (Kt (p n)) (u n) y).toLinearMap) →
      (∀ᶠ n in l, ∀ w ∈ {w : ℂ | ε n / 4 ≤ ‖w - s n‖ ∧ ‖w - s n‖ ≤ 2 * (ρ * κ n)},
        equivRealProdCLM w ∈ Ω n) →
      (∀ᶠ n in l, ∫ w in {w : ℂ | ε n / 4 ≤ ‖w - s n‖ ∧ ‖w - s n‖ ≤ 2 * (ρ * κ n)},
        ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) (equivRealProdCLM w) < δ) →
      (∀ η > 0, ∀ᶠ R in atTop, ∀ᶠ n in l,
        ∫ w in {w : ℂ | R * ε n / 2 ≤ ‖w - s n‖ ∧ ‖w - s n‖ ≤ 3 * (R * ε n) / 2},
          ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) (equivRealProdCLM w) < η) →
      (∀ η > 0, ∀ᶠ r in 𝓝[>] 0, ∀ᶠ n in l,
        ∫ w in {w : ℂ | r * κ n / 2 ≤ ‖w - s n‖ ∧ ‖w - s n‖ ≤ 3 * (r * κ n) / 2},
          ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) (equivRealProdCLM w) < η) →
      Tendsto (fun n ↦ (κ n)⁻¹ • (s n - c' n)) l (𝓝 z₀) →
      (∀ᶠ z in 𝓝[≠] z₀,
        Tendsto (fun n ↦ e (u n (equivRealProdCLM (c' n + κ n • z)))) l (𝓝 (e (f z)))) →
      Tendsto f (𝓝[≠] z₀) (𝓝 x) →
      (∀ᶠ w in cocompact ℂ,
        Tendsto (fun n ↦ e (u n (equivRealProdCLM (s n + ε n • w)))) l (𝓝 (e (g w)))) →
      Tendsto g (cocompact ℂ) (𝓝 y) → x = y := by
  obtain ⟨δ, hδ, hneck⟩ :=
    hω.exists_pos_forall_eventually_dist_lt_annulus_of_tendsto_nhdsNE_of_floer_nested_parametric
      he he_inj hC hD hF
  exact ⟨δ, hδ, fun ι l _ p u Ω s c' ε κ ρ z₀ f x g y hεκ hκ hρ hp hΩ hΩD hu hfl hAΩ hE hin hout
    hs hf hx hg hy ↦ eq_of_forall_eventually_dist_lt_annulus_nested
      (MDifferentiable.continuous he) he_inj hεκ hκ
      (hneck hεκ hκ hρ hp hΩ hΩD hu hfl hAΩ hE hin hout hs hf hx) hg hy⟩

/-- **The limit of the outer rescaling of Floer solutions extends over the bubbling point by the
bubble's limit at infinity, for data at parameters in a compact window.** Under the hypotheses on
the data of
`IsNondegenerate.exists_pos_forall_eventually_setIntegral_annulus_lt_of_floer_nested_parametric`,
there is `δ > 0` with the following property. Let `uₙ`, `pₙ`, `Ωₙ`, `sₙ`, `κₙ`, `εₙ` and `ρ`
satisfy the hypotheses of
`exists_pos_forall_eventually_dist_lt_annulus_of_floer_nested_parametric` for this `δ`, along a
nontrivial filter. Suppose that the centres, read in the outer rescaling, tend to `z₀`,
`κₙ⁻¹ (sₙ - c'ₙ) → z₀`, that the outer rescalings converge off `z₀` through `e`,
`e (uₙ(c'ₙ + κₙ z)) → e (f(z))` for every `z ≠ z₀` near `z₀`, and that the rescaled maps
`w ↦ uₙ(sₙ + εₙ w)` converge through `e` near infinity to a map `g` with `g(w) → y` as `w → ∞`.
Then `f(z) → y` as `z → z₀`. Unlike
`exists_pos_forall_eq_of_tendsto_rescale_of_floer_nested_parametric`, no limit of `f` at `z₀` is
assumed: it is the bubble's limit at infinity. The threshold `δ` does not depend on the
parameters.

Tau Ceti's theorems on the attachment of bubbles, such as
`IsNondegenerate.exists_pos_forall_eq_of_tendsto_rescale_of_floer_nested`, assume that limit, which
Tau Ceti gets by a removal of singularities for holomorphic maps; here it follows from the
neck estimates, for Floer solutions. -/
theorem exists_pos_forall_tendsto_nhdsNE_of_tendsto_rescale_of_floer_nested_parametric
    (hω : ω.IsNondegenerate) {e : M → F} (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x)
    (he_inj : Injective e) {W : Set (P × (ℝ × ℝ))} {C : Set P} {D : Set (ℝ × ℝ)} (hC : IsCompact C)
    (hD : IsCompact D) {c B : ℝ} (hF : hω.IsUniformFloerData e J Ks Kt W C D c B) :
    ∃ δ > 0, ∀ ⦃ι : Type*⦄ ⦃l : Filter ι⦄ [l.NeBot] ⦃p : ι → P⦄ ⦃u : ι → ℝ × ℝ → M⦄
      ⦃Ω : ι → Set (ℝ × ℝ)⦄ ⦃s c' : ι → ℂ⦄ ⦃ε κ : ι → ℝ⦄ ⦃ρ : ℝ⦄ ⦃z₀ : ℂ⦄ ⦃f : ℂ → M⦄
      ⦃g : ℂ → M⦄ ⦃y : M⦄,
      Tendsto (fun n ↦ ε n / κ n) l (𝓝[>] 0) → (∀ᶠ n in l, 0 < κ n) → 0 < ρ →
      (∀ᶠ n in l, p n ∈ C) → (∀ᶠ n in l, IsOpen (Ω n)) → (∀ᶠ n in l, Ω n ⊆ D) →
      (∀ᶠ n in l, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u n) (Ω n)) →
      (∀ᶠ n in l, ∀ y ∈ Ω n, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J (p n) y (u n y)) (ω.perturbedMFDeriv (Ks (p n)) (Kt (p n)) (u n) y).toLinearMap) →
      (∀ᶠ n in l, ∀ w ∈ {w : ℂ | ε n / 4 ≤ ‖w - s n‖ ∧ ‖w - s n‖ ≤ 2 * (ρ * κ n)},
        equivRealProdCLM w ∈ Ω n) →
      (∀ᶠ n in l, ∫ w in {w : ℂ | ε n / 4 ≤ ‖w - s n‖ ∧ ‖w - s n‖ ≤ 2 * (ρ * κ n)},
        ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) (equivRealProdCLM w) < δ) →
      (∀ η > 0, ∀ᶠ R in atTop, ∀ᶠ n in l,
        ∫ w in {w : ℂ | R * ε n / 2 ≤ ‖w - s n‖ ∧ ‖w - s n‖ ≤ 3 * (R * ε n) / 2},
          ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) (equivRealProdCLM w) < η) →
      (∀ η > 0, ∀ᶠ r in 𝓝[>] 0, ∀ᶠ n in l,
        ∫ w in {w : ℂ | r * κ n / 2 ≤ ‖w - s n‖ ∧ ‖w - s n‖ ≤ 3 * (r * κ n) / 2},
          ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) (equivRealProdCLM w) < η) →
      Tendsto (fun n ↦ (κ n)⁻¹ • (s n - c' n)) l (𝓝 z₀) →
      (∀ᶠ z in 𝓝[≠] z₀,
        Tendsto (fun n ↦ e (u n (equivRealProdCLM (c' n + κ n • z)))) l (𝓝 (e (f z)))) →
      (∀ᶠ w in cocompact ℂ,
        Tendsto (fun n ↦ e (u n (equivRealProdCLM (s n + ε n • w)))) l (𝓝 (e (g w)))) →
      Tendsto g (cocompact ℂ) (𝓝 y) → Tendsto f (𝓝[≠] z₀) (𝓝 y) := by
  obtain ⟨δ, hδ, hdiam⟩ :=
    hω.exists_pos_forall_eventually_dist_lt_annulus_of_floer_nested_parametric he he_inj hC hD hF
  refine ⟨δ, hδ, fun ι l _ p u Ω s c' ε κ ρ z₀ f g y hεκ hκ hρ hp hΩ hΩD hu hfl hAΩ hE hin hout
    hs hf hg hy ↦ ?_⟩
  have he' : Continuous e := MDifferentiable.continuous he
  -- `e` is a closed embedding, since `M` is compact, so the limit may be read through `e`.
  exact (he'.isClosedEmbedding he_inj).isInducing.tendsto_nhds_iff.2
    (SymplecticGeometry.tendsto_nhdsNE_of_forall_eventually_dist_lt_annulus_nested hεκ hκ hs hf
      (SymplecticGeometry.forall_eventually_dist_lt_annulus_of_forall_eventually_dist_lt_rescale
        he' hεκ hκ (hdiam hεκ hκ hρ hp hΩ hΩD hu hfl hAΩ hE hin hout) hg hy))

end IsNondegenerate

end TauCeti.SmoothTwoForm

end
