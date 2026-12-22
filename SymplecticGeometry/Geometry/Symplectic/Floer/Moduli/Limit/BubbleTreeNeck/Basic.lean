/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Rescaling.Tree
import TauCeti.Analysis.Complex.EquivRealProd
import TauCeti.Analysis.Normed.Module.Ball.Rescale
import TauCeti.Geometry.Symplectic.Floer.Compactness.EnergyDensity
import TauCeti.Geometry.Symplectic.Floer.Manifold
import TauCeti.MeasureTheory.Integral.Bochner.Convergence
import TauCeti.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Integral.EnergyConcentration
import TauCeti.MeasureTheory.Integral.ShrinkingAffineImage
import TauCeti.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.Topology.Algebra.Module.AddSMul
import TauCeti.Topology.Algebra.Order.Field
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence
import SymplecticGeometry.Analysis.Complex.EquivRealProd
import SymplecticGeometry.Geometry.Symplectic.Floer.Rescaling.Tree.Gap
import SymplecticGeometry.MeasureTheory.Integral.Bochner.Set

/-!
# Energy of the necks between a bubble level and a child level

Let `IsBubbleLevel … u s ε w₀ ε' s' Z v q m' a` be a level of a bubble tree (Tau Ceti's
`TauCeti.SmoothTwoForm.IsBubbleLevel`), `z ∈ Z` one of its bubbling points, and `s''ₙ → z`
centres of a child level at `z`. Write `κₙ = εₙ ε'ₙ` for the composed scales of the level, and
`σₙ = sₙ + εₙ s'ₙ + κₙ s''ₙ` for the composed centres of the child. This file bounds the energy of
the maps `uₙ` over two annuli of `ℂ` about `σₙ`, read through `Complex.equivRealProdCLM`, in the
form of the hypotheses of Tau Ceti's neck theorem
`IsNondegenerate.exists_pos_forall_eventually_setIntegral_annulus_lt_of_floer_nested` (in the
namespace `TauCeti.SmoothTwoForm`). It also bounds the energy of the inner collars of the level
itself: the annuli of radii comparable to `R κₙ`, for large `R`, about its composed centres
`sₙ + εₙ s'ₙ`.

## Main results

In the namespace `TauCeti.SmoothTwoForm`:

* `IsBubbleLevel.eventually_setIntegral_annulus_lt_of_tendsto`: for every `η > 0` and small
  `r > 0`, the outer collars `r κₙ / 2 ≤ |w - σₙ| ≤ 3 r κₙ / 2` eventually carry less than `η`;
* `IsBubbleLevel.eventually_setIntegral_annulus_lt_of_isBubbleLevel`: if the mass `m' z` exceeds
  the energy `a''` of the unit disc of the child level by at most `η < δ`, then for small `ρ > 0`
  the annulus `2 κₙ ε''ₙ ≤ |w - σₙ| ≤ 2 ρ κₙ` eventually carries less than `δ`;
* `IsBubbleLevel.eventually_setIntegral_annulus_lt_atTop`: if the energy densities of the
  rescaled maps converge locally uniformly off `Z` to the area density of `v`, then for every
  `η > 0` and large `R`, the inner collars `R κₙ / 2 ≤ |w - (sₙ + εₙ s'ₙ)| ≤ 3 R κₙ / 2`
  eventually carry less than `η`;
* `IsBubbleLevel.tendstoLocallyUniformlyOn_floerEnergyDensity_rescale_of_parametric`: the
  convergence of the energy densities that the third bound asks for, when the rescaled data move
  with parameters converging to a parameter of zero data, the maps take values in a compact set on
  which `e` is continuous and injective, and the Hamiltonian vector fields are continuous there in
  charts; `IsBubbleLevel.eventually_setIntegral_annulus_lt_atTop_of_parametric` is the third
  bound under these hypotheses;
* `IsBubbleLevel.tendstoLocallyUniformlyOn_floerEnergyDensity_of_tendsto`: for a level of data
  `K_{pₙ}` with parameters `pₙ → p₀`, whose composed centres converge and whose composed scales
  tend to `0`, of maps that are differentiable only on a neighbourhood of the limit centre, the
  energy densities of the rescaled maps converge off `Z` as the third bound asks;
  `IsBubbleLevel.eventually_setIntegral_annulus_lt_atTop_of_tendsto` is the third bound for such
  a level;
* `IsBubbleTreeNeck`: a bubble tree (`TauCeti.SmoothTwoForm.IsBubbleTree`) that also carries the
  three neck bounds above, with threshold `δ` for the annulus, at every level, every bubbling point
  and every child level there; `IsBubbleTreeNeck.isBubbleTree` forgets the bounds;
* `IsBubbleTree.isBubbleTreeNeck_of_imp`: a bubble tree with mass gap `η < δ` is an
  `IsBubbleTreeNeck`, if the integrability and convergence hypotheses of the bounds above hold at
  every level of the data whose root has a property `P` that the root of the tree has and that
  passes from a level to its children. The proof is an induction on the tree, in which the unit
  condition of a child tree is the mass gap that the annulus bound needs;
* `IsBubbleTree.isBubbleTreeNeck`: the case of trees with eventually positive root scales, with
  the hypotheses at every level of the data;
* `IsBubbleTree.isBubbleTreeNeck_of_tendsto`: the case of trees with eventually positive root
  scales `εₙ → ε₀` and `sₙ + εₙ w₀ → c₀`, with the hypotheses only at the levels whose composed
  scales tend to `0` and whose composed centres tend to `c₀`, such as for maps defined only near
  `c₀`;
* `IsBubbleTree.isBubbleTreeNeck_of_parametric`: a bubble tree with mass gap `η < δ` of Floer
  solutions of a family of data at parameters `pₙ → p₀`, for structures tamed by `ω`, on a
  neighbourhood of the limit `c₀` of its root, in a compact manifold, has neck energy below `δ`,
  if the energy densities are integrable on that neighbourhood. The trees of
  `IsNondegenerate.exists_pos_forall_le_exists_strictMono_forall_mem_exists_isBubbleTree_parametric`
  (`SymplecticGeometry/Geometry/Symplectic/Floer/Rescaling/Tree/Gap.lean`) are such trees;
* in the namespace `IsNondegenerate`,
  `exists_pos_forall_le_exists_strictMono_forall_mem_exists_isBubbleTreeNeck_parametric`:
  under the hypotheses of that theorem, there is `η₁ > 0` such that, for every threshold `δ` and
  every gap `η` with `0 < η ≤ η₁` and `η < δ`, one subsequence carries, at every point of the
  finite set `Z` of bubbling points, a bubble tree with mass gap `η` and neck energy below `δ`.

The first two proofs bound the integral over a part of a difference of nested balls with
`MeasureTheory.setIntegral_le_sub_of_subset_sdiff`
(`SymplecticGeometry/MeasureTheory/Integral/Bochner/Set.lean`) and place the annulus
between two balls of `ℝ × ℝ` with
`Complex.preimage_equivRealProdCLM_symm_setOf_le_norm_sub_le_subset`
(`SymplecticGeometry/Analysis/Complex/EquivRealProd.lean`).

## Proof

The first two bounds come from the concentration of the mass `m' z` at `z`
(`TauCeti.SmoothTwoForm.IsBubbleLevel.tendsto_setIntegral_ball_sdiff`), on balls of `ℝ × ℝ` about
the centres `cₙ = sₙ + εₙ s'ₙ + κₙ z`, and from the area of the map `v` of the level over small
punctured balls about `z`, which tends to `0` since that area density is integrable
(`TauCeti.tendsto_setIntegral_ball_sdiff_singleton_nhdsGT_zero`). Since
`|σₙ - cₙ| = κₙ |s''ₙ - z|` is small compared with `κₙ`, the outer collar lies in
`ball cₙ (2 r κₙ) \ ball cₙ (r κₙ / 8)`, and the annulus about the child lies in
`ball cₙ (3 ρ κₙ)` minus the unit disc `ball σₙ (κₙ ε''ₙ)` of the child.

The balls of `ℝ × ℝ` are those of its sup norm, while the annuli are taken for the norm of `ℂ`,
which lies between the sup norm and twice it.
This is why the inner radius of the second annulus is `2 κₙ ε''ₙ`: an annulus of `ℂ` with inner
radius `κₙ ε''ₙ` meets the corners of the square `ball σₙ (κₙ ε''ₙ)`, which carries the energy
`a''`. Tau Ceti's neck theorems then apply with the child scale `8 κₙ ε''ₙ`.

The proof of the second bound adapts that of Tau Ceti's
`TauCeti.SmoothTwoForm.eventually_setIntegral_ball_sdiff_ball_lt` (in
`TauCeti/Geometry/Symplectic/Floer/Rescaling/Level.lean`), which bounds the energy of an annulus
about a single bubbling point, to the annulus about a child level: choose the radius so that the
mass converges and the area of `v` is small, bound the energy of the large ball, fit the annulus
inside the large ball minus the unit disc of the child, and subtract the energy `a''` of that
disc.

For the third bound, the inner collar is the image of the annulus
`Complex.closedAnnulus (R / 2) (3 * R / 2)` under
`ζ ↦ sₙ + εₙ s'ₙ + κₙ ζ` (`Complex.preimage_equivRealProdCLM_symm_setOf_le_norm_sub_le_eq_image`),
so by the change of variables `TauCeti.SmoothTwoForm.setIntegral_floerEnergyDensity_rescale` its
energy is that of the rescaled map over this annulus. For large `R` the annulus is a compact set
that avoids `Z`, so the rescaled densities converge uniformly on it, and their integrals converge
to the area of `v` over the annulus (`tendsto_integral_of_L1`, with Tau Ceti's
`TendstoUniformlyOn.tendsto_setLIntegral_enorm_sub`). That area is at most the integral of the
absolute value of the area density of `v` outside the ball of radius `R / 4`, which tends to `0`
as `R → ∞` since the density is integrable (`TauCeti.tendsto_setIntegral_compl_ball`). For data
with converging parameters, Tau Ceti's
`TauCeti.SmoothTwoForm.tendstoLocallyUniformlyOn_floerEnergyDensity_of_mapsTo_parametric` turns
the `C¹` convergence of the level into the convergence of the rescaled densities.

When the centres `cₙ = sₙ + εₙ s'ₙ` of a level of data `K_{pₙ}` tend to `c₀` and its scales
`κₙ = εₙ ε'ₙ` tend to `0`, the rescaled data `κₙ K_{pₙ}(cₙ + κₙ w)` are one family over the
parameters `((pₙ, cₙ), κₙ) → ((p₀, c₀), 0)`, whose Hamiltonian vector fields are continuous where
`(p, c + κ w)` lies in the set of the data, by Tau Ceti's
`TauCeti.SmoothTwoForm.contDiffOn_hamiltonianVectorFieldInChartAt_rescale`. If the maps `uₙ` are
differentiable only near `c₀`, the rescaled maps are differentiable on a ball `ball 0 R` once
`cₙ + κₙ • ball 0 R` lies in that neighbourhood. Tau Ceti's theorem then applies on
`ball 0 R \ Z` to the sequence shifted past that index, and local uniform convergence on the union
`(↑Z)ᶜ` of these open sets follows (`tendstoLocallyUniformlyOn_iUnion`). The index past which
`cₙ + κₙ • ball 0 R` lies in the neighbourhood comes from Tau Ceti's
`IsCompact.eventually_forall_add_smul_mem_of_tendsto`. This proof adapts that of Tau Ceti's
`TauCeti.SmoothTwoForm.tendstoLocallyUniformlyOn_indicator_floerEnergyDensity_of_eventually_subset`
(in `TauCeti/Geometry/Symplectic/Floer/Compactness/MovingDomain.lean`), with balls about the
origin that eventually lie in the domain of the rescaled maps in place of the moving domains.

For solutions on a neighbourhood `U` of `c₀`, the balls of radius `κₙ r` about `cₙ + κₙ z` lie
eventually in `U` when `cₙ → c₀` and `κₙ → 0` (Tau Ceti's
`TauCeti.eventually_ball_add_smul_subset_ball`). There the energy densities are integrable, and
nonnegative for tame structures by Tau Ceti's `TauCeti.SmoothTwoForm.floerEnergyDensity_nonneg`.

The last theorem takes the subsequence and the trees of
`IsNondegenerate.exists_pos_forall_le_exists_strictMono_forall_mem_exists_isBubbleTree_parametric`.
Each tree has root scales `1` and root centres `0` at a point `z` of the open set `U` on which the
solutions are defined, so `IsBubbleTree.isBubbleTreeNeck_of_parametric` applies to it, with the
neighbourhood `U` of `z` and the neighbourhood `W` of `(p₀, z)` on which the data are of class
`C²`. Its tameness hypothesis holds for all large `n`, since the parameters eventually lie in the
neighbourhood `C` of `p₀` on which the structures are tamed by `ω`.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Section 4.7 (the soft rescaling) and the proof of Theorem 5.3.1 (the bubble tree).
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped Manifold

open Complex (equivRealProdCLM preimage_equivRealProdCLM_symm_setOf_le_norm_sub_le_eq_image
  preimage_equivRealProdCLM_symm_setOf_le_norm_sub_le_subset
  setIntegral_preimage_equivRealProdCLM_symm)

namespace TauCeti.SmoothTwoForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (⊤ : ℕ∞) M] {F : Type*} [NormedAddCommGroup F]
  {ω : SmoothTwoForm I M} {J₀ : SmoothAlmostComplexStructure I M} {Ks Kt : ℕ → ℝ × ℝ → M → ℝ}
  {e : M → F} {u : ℕ → ℝ × ℝ → M} {s s' : ℕ → ℝ × ℝ} {ε ε' : ℕ → ℝ} {w₀ : ℝ × ℝ}
  {Z : Finset (ℝ × ℝ)} {v : ℝ × ℝ → M} {q : M} {m' : ℝ × ℝ → ℝ} {a : ℝ}

/-- **The outer collars of a child level.** Let `z ∈ Z` be a bubbling point of a level, with
eventually positive composed scales `κₙ = εₙ ε'ₙ`, and let `s''ₙ → z`, such as the centres of a
child level at `z`. Suppose that, on small balls about the composed centres
`cₙ = sₙ + εₙ s'ₙ + κₙ z` of `z`, the energy densities of the `uₙ` are eventually integrable and
almost everywhere nonnegative. Then for every `η > 0`, for small `r > 0`, the energy of `uₙ` over
the annulus `r κₙ / 2 ≤ |w - σₙ| ≤ 3 r κₙ / 2` of `ℂ` about `σₙ = sₙ + εₙ s'ₙ + κₙ s''ₙ` is
eventually less than `η`. -/
theorem IsBubbleLevel.eventually_setIntegral_annulus_lt_of_tendsto
    (h : IsBubbleLevel ω Ks Kt J₀ e u s ε w₀ ε' s' Z v q m' a) {z : ℝ × ℝ} (hz : z ∈ Z)
    (hκ : ∀ᶠ n in atTop, 0 < ε n * ε' n) {s'' : ℕ → ℝ × ℝ} (hs'' : Tendsto s'' atTop (𝓝 z))
    (hloc : ∀ᶠ r in 𝓝[>] 0, ∀ᶠ n in atTop,
      IntegrableOn (ω.floerEnergyDensity (Ks n) (Kt n) (u n))
        (ball (s n + ε n • s' n + (ε n * ε' n) • z) (ε n * ε' n * r)) ∧
      0 ≤ᵐ[volume.restrict (ball (s n + ε n • s' n + (ε n * ε' n) • z) (ε n * ε' n * r))]
        ω.floerEnergyDensity (Ks n) (Kt n) (u n)) :
    ∀ η > 0, ∀ᶠ r in 𝓝[>] 0, ∀ᶠ n in atTop,
      ∫ w in {w : ℂ |
          r * (ε n * ε' n) / 2 ≤
            ‖w - equivRealProdCLM.symm (s n + ε n • s' n + (ε n * ε' n) • s'' n)‖ ∧
          ‖w - equivRealProdCLM.symm (s n + ε n • s' n + (ε n * ε' n) • s'' n)‖ ≤
            3 * (r * (ε n * ε' n)) / 2},
        ω.floerEnergyDensity (Ks n) (Kt n) (u n) (equivRealProdCLM w) < η := by
  intro η hη
  -- The area of `v` over small punctured balls about `z` is small, and the energies of the
  -- `uₙ` over the balls of radii `2 r κₙ` and `r κₙ / 8` about `cₙ` converge.
  have hL := tendsto_setIntegral_ball_sdiff_singleton_nhdsGT_zero one_pos h.integrable.integrableOn
    (z := z)
  have h2 := tendsto_const_mul_nhdsGT_zero (two_pos : (0 : ℝ) < 2)
  have h8 := tendsto_const_mul_nhdsGT_zero (by norm_num : (0 : ℝ) < 8⁻¹)
  have hm := h.tendsto_setIntegral_ball_sdiff hz
  filter_upwards [self_mem_nhdsWithin, h2.eventually hm, h8.eventually hm, h2.eventually hloc,
    (hL.comp h2).eventually (Iio_mem_nhds (half_pos hη)),
    (hL.comp h8).eventually (Ioi_mem_nhds (neg_lt_zero.2 (half_pos hη)))]
    with r (hr : 0 < r) hm2 hm8 hloc2 (hL2 : _ < η / 2) (hL8 : -(η / 2) < _)
  simp only [comp_apply] at hL2 hL8
  have hlt : (m' z + ∫ y in ball z (2 * r) \ {z},
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v y) -
      (m' z + ∫ y in ball z (8⁻¹ * r) \ {z},
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v y) < η := by
    linarith
  filter_upwards [hκ, hs'' (ball_mem_nhds z (by positivity : 0 < r / 8)), hloc2,
    (hm2.sub hm8).eventually (gt_mem_nhds hlt)] with n hκn (hsn : dist _ _ < _) ⟨hint, hnn⟩ hEn
  -- The annulus about `σₙ` lies in `ball cₙ (2 r κₙ) \ ball cₙ (r κₙ / 8)`, since
  -- `|σₙ - cₙ| = κₙ |s''ₙ - z| < r κₙ / 8`.
  have hσc : ‖s n + ε n • s' n + (ε n * ε' n) • s'' n - (s n + ε n • s' n + (ε n * ε' n) • z)‖ <
      ε n * ε' n * (r / 8) := by
    rw [← dist_eq_norm, dist_add_left, dist_smul₀, Real.norm_of_nonneg hκn.le]
    exact mul_lt_mul_of_pos_left hsn hκn
  rw [← setIntegral_preimage_equivRealProdCLM_symm]
  refine (setIntegral_le_sub_of_subset_sdiff hint hnn measurableSet_ball.nullMeasurableSet
    (ball_subset_ball (mul_le_mul_of_nonneg_left (by linarith) hκn.le))
    ((preimage_equivRealProdCLM_symm_setOf_le_norm_sub_le_subset hσc).trans
      (sdiff_le_sdiff (ball_subset_ball (by nlinarith)) (ball_subset_ball' ?_)))).trans_lt hEn
  rw [dist_comm, dist_eq_norm]
  linarith

/-- **The annulus about a child level.** Let `z ∈ Z` be a bubbling point of a level, with
eventually positive composed scales `κₙ = εₙ ε'ₙ`, carrying a child level at `z` with scales
`ε''ₙ`, centres `s''ₙ` and unit-disc energy `a''`. Suppose that, on small balls about the composed
centres `cₙ = sₙ + εₙ s'ₙ + κₙ z` of `z`, the energy densities of the `uₙ` are eventually
integrable and almost everywhere nonnegative. If `m' z ≤ a'' + η` and `η < δ`, then for small
`ρ > 0` the energy of `uₙ` over the annulus `2 κₙ ε''ₙ ≤ |w - σₙ| ≤ 2 ρ κₙ` of `ℂ` about
`σₙ = sₙ + εₙ s'ₙ + κₙ s''ₙ` is eventually less than `δ`.

The inner radius is twice the radius `κₙ ε''ₙ` of the unit disc of the child, a square of
`ℝ × ℝ` for its sup norm, so that the annulus of `ℂ` avoids that square. -/
theorem IsBubbleLevel.eventually_setIntegral_annulus_lt_of_isBubbleLevel
    (h : IsBubbleLevel ω Ks Kt J₀ e u s ε w₀ ε' s' Z v q m' a) {z : ℝ × ℝ} (hz : z ∈ Z)
    (hκ : ∀ᶠ n in atTop, 0 < ε n * ε' n) {ε'' : ℕ → ℝ} {s'' : ℕ → ℝ × ℝ}
    {Z'' : Finset (ℝ × ℝ)} {v'' : ℝ × ℝ → M} {q'' : M} {m'' : ℝ × ℝ → ℝ} {a'' : ℝ}
    (hc : IsBubbleLevel ω Ks Kt J₀ e u (fun n ↦ s n + ε n • s' n) (fun n ↦ ε n * ε' n) z ε'' s''
      Z'' v'' q'' m'' a'')
    {η δ : ℝ} (hmη : m' z ≤ a'' + η) (hηδ : η < δ)
    (hloc : ∀ᶠ r in 𝓝[>] 0, ∀ᶠ n in atTop,
      IntegrableOn (ω.floerEnergyDensity (Ks n) (Kt n) (u n))
        (ball (s n + ε n • s' n + (ε n * ε' n) • z) (ε n * ε' n * r)) ∧
      0 ≤ᵐ[volume.restrict (ball (s n + ε n • s' n + (ε n * ε' n) • z) (ε n * ε' n * r))]
        ω.floerEnergyDensity (Ks n) (Kt n) (u n)) :
    ∀ᶠ ρ in 𝓝[>] 0, ∀ᶠ n in atTop,
      ∫ w in {w : ℂ |
          2 * (ε n * ε' n * ε'' n) ≤
            ‖w - equivRealProdCLM.symm (s n + ε n • s' n + (ε n * ε' n) • s'' n)‖ ∧
          ‖w - equivRealProdCLM.symm (s n + ε n • s' n + (ε n * ε' n) • s'' n)‖ ≤
            2 * (ρ * (ε n * ε' n))},
        ω.floerEnergyDensity (Ks n) (Kt n) (u n) (equivRealProdCLM w) < δ := by
  -- The energies of the `uₙ` over the balls of radius `3 ρ κₙ` about `cₙ` converge to
  -- `m' z` plus an area of `v` that is small for small `ρ`.
  have hL := tendsto_setIntegral_ball_sdiff_singleton_nhdsGT_zero one_pos h.integrable.integrableOn
    (z := z)
  have h3 := tendsto_const_mul_nhdsGT_zero (three_pos : (0 : ℝ) < 3)
  filter_upwards [self_mem_nhdsWithin, h3.eventually (h.tendsto_setIntegral_ball_sdiff hz),
    h3.eventually hloc, (hL.comp h3).eventually (Iio_mem_nhds (sub_pos.2 hηδ))]
    with ρ (hρ : 0 < ρ) hm3 hloc3 (hL3 : _ < δ - η)
  simp only [comp_apply] at hL3
  have hlt : m' z + ∫ y in ball z (3 * ρ) \ {z},
      ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v y < a'' + δ := by
    linarith
  filter_upwards [hκ, hc.tendsto_center (ball_mem_nhds z hρ),
    (tendsto_nhds_of_tendsto_nhdsWithin hc.tendsto_scale).eventually (gt_mem_nhds hρ),
    hc.eventually_setIntegral_ball_eq, hloc3, hm3.eventually (gt_mem_nhds hlt)]
    with n hκn (hsn : dist _ _ < _) (hεn : ε'' n < ρ) han ⟨hint, hnn⟩ hEn
  -- The annulus about `σₙ` lies in `ball cₙ (3 ρ κₙ)` minus the unit disc `ball σₙ (κₙ ε''ₙ)` of
  -- the child, which carries the energy `a''`, since `|σₙ - cₙ| = κₙ |s''ₙ - z| < ρ κₙ`.
  have hσc : ‖s n + ε n • s' n + (ε n * ε' n) • s'' n - (s n + ε n • s' n + (ε n * ε' n) • z)‖ <
      ε n * ε' n * ρ := by
    rw [← dist_eq_norm, dist_add_left, dist_smul₀, Real.norm_of_nonneg hκn.le]
    exact mul_lt_mul_of_pos_left hsn hκn
  have hεκ : ε n * ε' n * ε'' n < ε n * ε' n * ρ := mul_lt_mul_of_pos_left hεn hκn
  rw [← setIntegral_preimage_equivRealProdCLM_symm]
  refine (setIntegral_le_sub_of_subset_sdiff hint hnn measurableSet_ball.nullMeasurableSet
    (B' := ball (s n + ε n • s' n + (ε n * ε' n) • s'' n) (ε n * ε' n * ε'' n))
    (ball_subset_ball' ?_)
    ((preimage_equivRealProdCLM_symm_setOf_le_norm_sub_le_subset hσc).trans
      (sdiff_le_sdiff (ball_subset_ball (by linarith))
        (ball_subset_ball (by linarith))))).trans_lt (by rw [han]; linarith)
  rw [dist_eq_norm]
  nlinarith

/-- **The inner collars of a level.** Let `IsBubbleLevel … u s ε w₀ ε' s' Z v q m' a` be a level
with eventually positive composed scales `κₙ = εₙ ε'ₙ` and composed centres `σₙ = sₙ + εₙ s'ₙ`.
Suppose that, for large `R`, the energy densities of the `uₙ` are eventually integrable on the
balls of radius `R κₙ` about `σₙ`, and that off the bubbling points `Z` the energy densities of
the rescaled maps `w ↦ uₙ(σₙ + κₙ w)`, for the rescaled data `κₙ K(σₙ + κₙ w)`, converge locally
uniformly to the area density of `v`. Then for every `η > 0` and large `R`, the energy of `uₙ` over
the annulus `R κₙ / 2 ≤ |w - σₙ| ≤ 3 R κₙ / 2` of `ℂ` about `σₙ` is eventually less than `η`.

Since `R ↦ c R` tends to infinity for `c > 0`, the same holds for the annuli
`R (c κₙ) / 2 ≤ |w - σₙ| ≤ 3 R (c κₙ) / 2`, such as at the scales `c κₙ` with `c = 8`.
`IsBubbleLevel.tendstoLocallyUniformlyOn_floerEnergyDensity_rescale_of_parametric` derives the
hypothesis on the energy densities from the `C¹` convergence of the level, for rescaled data that
move with converging parameters. -/
theorem IsBubbleLevel.eventually_setIntegral_annulus_lt_atTop
    (h : IsBubbleLevel ω Ks Kt J₀ e u s ε w₀ ε' s' Z v q m' a)
    (hκ : ∀ᶠ n in atTop, 0 < ε n * ε' n)
    (hloc : ∀ᶠ R in atTop, ∀ᶠ n in atTop,
      IntegrableOn (ω.floerEnergyDensity (Ks n) (Kt n) (u n))
        (ball (s n + ε n • s' n) (ε n * ε' n * R)))
    (hdens : TendstoLocallyUniformlyOn
      (fun n ↦ ω.floerEnergyDensity
        (fun w x ↦ (ε n * ε' n) * Ks n (s n + ε n • s' n + (ε n * ε' n) • w) x)
        (fun w x ↦ (ε n * ε' n) * Kt n (s n + ε n • s' n + (ε n * ε' n) • w) x)
        (fun w ↦ u n (s n + ε n • s' n + (ε n * ε' n) • w)))
      (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v) atTop (↑Z)ᶜ) :
    ∀ η > 0, ∀ᶠ R in atTop, ∀ᶠ n in atTop,
      ∫ w in {w : ℂ |
          R * (ε n * ε' n) / 2 ≤ ‖w - equivRealProdCLM.symm (s n + ε n • s' n)‖ ∧
          ‖w - equivRealProdCLM.symm (s n + ε n • s' n)‖ ≤ 3 * (R * (ε n * ε' n)) / 2},
        ω.floerEnergyDensity (Ks n) (Kt n) (u n) (equivRealProdCLM w) < η := by
  intro η hη
  set f := ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v
  -- The annulus `R / 2 ≤ |ζ| ≤ 3 R / 2` in the coordinate of the level.
  set A : ℝ → Set (ℝ × ℝ) := fun R ↦
    equivRealProdCLM.symm ⁻¹' Complex.closedAnnulus (R / 2) (3 * R / 2)
  -- The area of `v` outside the balls `ball 0 R` tends to `0`.
  have hT := tendsto_setIntegral_compl_ball h.integrable.norm (0 : ℝ × ℝ)
  -- For large `R`, the annulus avoids `Z` and the area of `v` over it is less than `η`.
  have hRZ : ∀ᶠ R in atTop, ∀ z ∈ Z, ‖equivRealProdCLM.symm z‖ < R / 2 :=
    (eventually_all_finset Z).2 fun z _ ↦
      (tendsto_id.atTop_div_const two_pos).eventually_gt_atTop _
  have hRA : ∀ᶠ R in atTop, ∫ y in A R, f y < η := by
    filter_upwards [(hT.comp (tendsto_id.atTop_div_const four_pos)).eventually
      (gt_mem_nhds hη)] with R hR
    refine ((Real.le_norm_self _).trans (norm_integral_le_integral_norm _)).trans_lt
      (lt_of_le_of_lt ?_ hR)
    refine setIntegral_mono_set h.integrable.norm.integrableOn
      (.of_forall fun _ ↦ norm_nonneg _) (.of_forall fun y (hy : y ∈ A R) ↦ ?_)
    have h1 : R / 2 ≤ ‖equivRealProdCLM.symm y‖ := (Complex.mem_closedAnnulus.1 hy).1
    have h2 := norm_equivRealProdCLM_symm_le_two_mul y
    simp only [mem_compl_iff, mem_ball_zero_iff, not_lt, id]
    linarith
  filter_upwards [hRZ, hRA, (tendsto_id.const_mul_atTop two_pos).eventually hloc,
    eventually_gt_atTop 0] with R hRZ hRA hloc2 hR0
  simp only [id] at hloc2
  -- The annulus is compact and lies off `Z`, so the rescaled densities converge uniformly on it.
  have hAc : IsCompact (A R) :=
    equivRealProdCLM.symm.toHomeomorph.isCompact_preimage.2 (Complex.isCompact_closedAnnulus _ _)
  have hAZ : A R ⊆ (↑Z)ᶜ := fun y hy hyZ ↦ (hRZ y hyZ).not_ge (Complex.mem_closedAnnulus.1 hy).1
  have hunif := (tendstoLocallyUniformlyOn_iff_forall_isCompact
    Z.finite_toSet.isClosed.isOpen_compl).1 hdens (A R) hAZ hAc
  -- The rescaled densities are eventually integrable on the annulus.
  have hint : ∀ᶠ n in atTop, IntegrableOn (ω.floerEnergyDensity
      (fun w x ↦ (ε n * ε' n) * Ks n (s n + ε n • s' n + (ε n * ε' n) • w) x)
      (fun w x ↦ (ε n * ε' n) * Kt n (s n + ε n • s' n + (ε n * ε' n) • w) x)
      (fun w ↦ u n (s n + ε n • s' n + (ε n * ε' n) • w))) (A R) := by
    filter_upwards [hκ, hloc2] with n hκn hn
    refine integrableOn_floerEnergyDensity_rescale ω (hn.mono_set ?_)
    rintro _ ⟨y, hy, rfl⟩
    have h1 := norm_le_norm_equivRealProdCLM_symm y
    have h2 : ‖equivRealProdCLM.symm y‖ ≤ 3 * R / 2 := (Complex.mem_closedAnnulus.1 hy).2
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hκn.le]
    exact mul_lt_mul_of_pos_left (by linarith) hκn
  have hlim := tendsto_integral_of_L1 (μ := volume.restrict (A R)) f
    h.integrable.integrableOn.aestronglyMeasurable hint
    (hunif.tendsto_setLIntegral_enorm_sub hAc.measure_lt_top.ne)
  filter_upwards [hκ, hlim.eventually (gt_mem_nhds hRA)] with n hκn hn
  -- The energy of the collar is that of the rescaled map over the annulus.
  have hset : {w : ℂ |
      R * (ε n * ε' n) / 2 ≤ ‖w - equivRealProdCLM.symm (s n + ε n • s' n)‖ ∧
      ‖w - equivRealProdCLM.symm (s n + ε n • s' n)‖ ≤ 3 * (R * (ε n * ε' n)) / 2} =
      {w : ℂ | (ε n * ε' n) * (R / 2) ≤ ‖w - equivRealProdCLM.symm (s n + ε n • s' n)‖ ∧
      ‖w - equivRealProdCLM.symm (s n + ε n • s' n)‖ ≤ (ε n * ε' n) * (3 * R / 2)} := by
    ext w
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  rw [hset, ← setIntegral_preimage_equivRealProdCLM_symm,
    preimage_equivRealProdCLM_symm_setOf_le_norm_sub_le_eq_image _ hκn,
    ← setIntegral_floerEnergyDensity_rescale]
  exact hn

/-- **The energy densities of a level, for data with converging parameters.** Let
`IsBubbleLevel … u s ε w₀ ε' s' Z v q m' a` be a level with composed scales `κₙ = εₙ ε'ₙ` and
composed centres `σₙ = sₙ + εₙ s'ₙ`. Suppose that:

* the rescaled data `κₙ K_s(σₙ + κₙ w)` and `κₙ K_t(σₙ + κₙ w)` are `K'_s(pₙ)` and `K'_t(pₙ)` for
  families `K'_s`, `K'_t` over a topological space `P` and parameters `pₙ → p₀`, with
  `K'_s(p₀) = K'_t(p₀) = 0`;
* the Hamiltonian vector fields of `K'_s` and `K'_t`, read in the chart at every point of a
  compact set `K ⊆ M`, are continuous on `W × (extChartAt I x).target`, where `W` is a
  neighbourhood of `(p₀, z)` for every `z ∉ Z`;
* `e` is continuous and injective on `K`;
* off `Z`, the rescaled maps `w ↦ uₙ(σₙ + κₙ w)` are differentiable and take values in `K`, and so
  does `v`.

Then off `Z`, the energy densities of the rescaled maps, for the rescaled data, converge locally
uniformly to the area density of `v`, as `IsBubbleLevel.eventually_setIntegral_annulus_lt_atTop`
asks. This is Tau Ceti's `tendstoLocallyUniformlyOn_floerEnergyDensity_of_mapsTo_parametric`,
applied to the `C¹` convergence of the level. -/
theorem IsBubbleLevel.tendstoLocallyUniformlyOn_floerEnergyDensity_rescale_of_parametric
    [I.Boundaryless] (h : IsBubbleLevel ω Ks Kt J₀ e u s ε w₀ ε' s' Z v q m' a)
    {P : Type*} [TopologicalSpace P] {Ks' Kt' : P → ℝ × ℝ → M → ℝ} {p : ℕ → P} {p₀ : P}
    (hp : Tendsto p atTop (𝓝 p₀))
    (hKs : ∀ n, Ks' (p n) = fun w x ↦ (ε n * ε' n) * Ks n (s n + ε n • s' n + (ε n * ε' n) • w) x)
    (hKt : ∀ n, Kt' (p n) = fun w x ↦ (ε n * ε' n) * Kt n (s n + ε n • s' n + (ε n * ε' n) • w) x)
    (hKs₀ : Ks' p₀ = fun _ _ ↦ 0) (hKt₀ : Kt' p₀ = fun _ _ ↦ 0)
    {K : Set M} (hK : IsCompact K) {W : Set (P × (ℝ × ℝ))}
    (hXs : ∀ x ∈ K, ContinuousOn (ω.hamiltonianVectorFieldInChartAt x (uncurry Ks'))
      (W ×ˢ (extChartAt I x).target))
    (hXt : ∀ x ∈ K, ContinuousOn (ω.hamiltonianVectorFieldInChartAt x (uncurry Kt'))
      (W ×ˢ (extChartAt I x).target))
    (hW : ∀ z ∉ Z, W ∈ 𝓝 (p₀, z)) (he : ContinuousOn e K) (he_inj : InjOn e K)
    (hu : ∀ n, MDifferentiableOn 𝓘(ℝ, ℝ × ℝ) I
      (fun w ↦ u n (s n + ε n • s' n + (ε n * ε' n) • w)) (↑Z)ᶜ)
    (huK : ∀ n, MapsTo (fun w ↦ u n (s n + ε n • s' n + (ε n * ε' n) • w)) (↑Z)ᶜ K)
    (hvK : MapsTo v (↑Z)ᶜ K) :
    TendstoLocallyUniformlyOn
      (fun n ↦ ω.floerEnergyDensity
        (fun w x ↦ (ε n * ε' n) * Ks n (s n + ε n • s' n + (ε n * ε' n) • w) x)
        (fun w x ↦ (ε n * ε' n) * Kt n (s n + ε n • s' n + (ε n * ε' n) • w) x)
        (fun w ↦ u n (s n + ε n • s' n + (ε n * ε' n) • w)))
      (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v) atTop (↑Z)ᶜ := by
  have hdens := tendstoLocallyUniformlyOn_floerEnergyDensity_of_mapsTo_parametric hK hXs hXt he
    he_inj Z.finite_toSet.isClosed.isOpen_compl hp (fun z hz ↦ hW z hz) hu huK
    h.contMDiff.contMDiffOn hvK h.tendstoLocallyUniformlyOn
    fun α _ ↦ h.tendstoLocallyUniformlyOn_fderiv α
  simp only [hKs, hKt, hKs₀, hKt₀] at hdens
  exact hdens

/-- **The inner collars of a level, for data with converging parameters.** Let
`IsBubbleLevel … u s ε w₀ ε' s' Z v q m' a` be a level with eventually positive composed scales
`κₙ = εₙ ε'ₙ` and composed centres `σₙ = sₙ + εₙ s'ₙ`, and suppose that, for large `R`, the energy
densities of the `uₙ` are eventually integrable on the balls of radius `R κₙ` about `σₙ`. Suppose
also that:

* the rescaled data `κₙ K_s(σₙ + κₙ w)` and `κₙ K_t(σₙ + κₙ w)` are `K'_s(pₙ)` and `K'_t(pₙ)` for
  families `K'_s`, `K'_t` over a topological space `P` and parameters `pₙ → p₀`, with
  `K'_s(p₀) = K'_t(p₀) = 0`;
* the Hamiltonian vector fields of `K'_s` and `K'_t`, read in the chart at every point of a
  compact set `K ⊆ M`, are continuous on `W × (extChartAt I x).target`, where `W` is a
  neighbourhood of `(p₀, z)` for every `z ∉ Z`;
* `e` is continuous and injective on `K`;
* off `Z`, the rescaled maps `w ↦ uₙ(σₙ + κₙ w)` are differentiable and take values in `K`, and so
  does `v`.

Then for every `η > 0` and large `R`, the energy of `uₙ` over the annulus
`R κₙ / 2 ≤ |w - σₙ| ≤ 3 R κₙ / 2` of `ℂ` about `σₙ` is eventually less than `η`. The energy
densities of the rescaled maps converge by
`IsBubbleLevel.tendstoLocallyUniformlyOn_floerEnergyDensity_rescale_of_parametric`, and
`IsBubbleLevel.eventually_setIntegral_annulus_lt_atTop` applies. -/
theorem IsBubbleLevel.eventually_setIntegral_annulus_lt_atTop_of_parametric [I.Boundaryless]
    (h : IsBubbleLevel ω Ks Kt J₀ e u s ε w₀ ε' s' Z v q m' a)
    (hκ : ∀ᶠ n in atTop, 0 < ε n * ε' n)
    (hloc : ∀ᶠ R in atTop, ∀ᶠ n in atTop,
      IntegrableOn (ω.floerEnergyDensity (Ks n) (Kt n) (u n))
        (ball (s n + ε n • s' n) (ε n * ε' n * R)))
    {P : Type*} [TopologicalSpace P] {Ks' Kt' : P → ℝ × ℝ → M → ℝ} {p : ℕ → P} {p₀ : P}
    (hp : Tendsto p atTop (𝓝 p₀))
    (hKs : ∀ n, Ks' (p n) = fun w x ↦ (ε n * ε' n) * Ks n (s n + ε n • s' n + (ε n * ε' n) • w) x)
    (hKt : ∀ n, Kt' (p n) = fun w x ↦ (ε n * ε' n) * Kt n (s n + ε n • s' n + (ε n * ε' n) • w) x)
    (hKs₀ : Ks' p₀ = fun _ _ ↦ 0) (hKt₀ : Kt' p₀ = fun _ _ ↦ 0)
    {K : Set M} (hK : IsCompact K) {W : Set (P × (ℝ × ℝ))}
    (hXs : ∀ x ∈ K, ContinuousOn (ω.hamiltonianVectorFieldInChartAt x (uncurry Ks'))
      (W ×ˢ (extChartAt I x).target))
    (hXt : ∀ x ∈ K, ContinuousOn (ω.hamiltonianVectorFieldInChartAt x (uncurry Kt'))
      (W ×ˢ (extChartAt I x).target))
    (hW : ∀ z ∉ Z, W ∈ 𝓝 (p₀, z)) (he : ContinuousOn e K) (he_inj : InjOn e K)
    (hu : ∀ n, MDifferentiableOn 𝓘(ℝ, ℝ × ℝ) I
      (fun w ↦ u n (s n + ε n • s' n + (ε n * ε' n) • w)) (↑Z)ᶜ)
    (huK : ∀ n, MapsTo (fun w ↦ u n (s n + ε n • s' n + (ε n * ε' n) • w)) (↑Z)ᶜ K)
    (hvK : MapsTo v (↑Z)ᶜ K) :
    ∀ η > 0, ∀ᶠ R in atTop, ∀ᶠ n in atTop,
      ∫ w in {w : ℂ |
          R * (ε n * ε' n) / 2 ≤ ‖w - equivRealProdCLM.symm (s n + ε n • s' n)‖ ∧
          ‖w - equivRealProdCLM.symm (s n + ε n • s' n)‖ ≤ 3 * (R * (ε n * ε' n)) / 2},
        ω.floerEnergyDensity (Ks n) (Kt n) (u n) (equivRealProdCLM w) < η :=
  h.eventually_setIntegral_annulus_lt_atTop hκ hloc
    (h.tendstoLocallyUniformlyOn_floerEnergyDensity_rescale_of_parametric hp hKs hKt hKs₀ hKt₀ hK
      hXs hXt hW he he_inj hu huK hvK)

/-- **The energy densities of a level whose centres converge, for solutions on an open set.** Let
`IsBubbleLevel … u s ε w₀ ε' s' Z v q m' a` be a level of data `K_{s,pₙ}`, `K_{t,pₙ}` at
parameters `pₙ → p₀`, whose composed centres `cₙ = sₙ + εₙ s'ₙ` tend to `c₀` and whose composed
scales `κₙ = εₙ ε'ₙ` tend to `0`. Suppose that:

* the Hamiltonian vector fields of `K_s` and `K_t`, read in the chart at every point of a compact
  set `K ⊆ M`, are continuous on `W × (extChartAt I x).target`, where `W` is a neighbourhood of
  `(p₀, c₀)`;
* `e` is continuous and injective on `K`;
* every `uₙ` is differentiable and takes values in `K` on a neighbourhood `U` of `c₀`, and `v`
  takes values in `K` off `Z`.

Then off `Z`, the energy densities of the rescaled maps `w ↦ uₙ(cₙ + κₙ w)`, for the rescaled data
`κₙ K_{pₙ}(cₙ + κₙ w)`, converge locally uniformly to the area density of `v`. Unlike in
`IsBubbleLevel.eventually_setIntegral_annulus_lt_atTop_of_parametric`, the rescaled maps need only
be differentiable where `cₙ + κₙ w ∈ U`, which eventually holds on every bounded set. -/
theorem IsBubbleLevel.tendstoLocallyUniformlyOn_floerEnergyDensity_of_tendsto [I.Boundaryless]
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {Ks Kt : P → ℝ × ℝ → M → ℝ}
    {p : ℕ → P} {p₀ : P}
    (h : IsBubbleLevel ω (fun n ↦ Ks (p n)) (fun n ↦ Kt (p n)) J₀ e u s ε w₀ ε' s' Z v q m' a)
    (hp : Tendsto p atTop (𝓝 p₀)) {c₀ : ℝ × ℝ}
    (hc : Tendsto (fun n ↦ s n + ε n • s' n) atTop (𝓝 c₀))
    (hκ : Tendsto (fun n ↦ ε n * ε' n) atTop (𝓝 0))
    {K : Set M} (hK : IsCompact K) {W : Set (P × (ℝ × ℝ))} (hW : W ∈ 𝓝 (p₀, c₀))
    (hXs : ∀ x ∈ K, ContinuousOn (ω.hamiltonianVectorFieldInChartAt x (uncurry Ks))
      (W ×ˢ (extChartAt I x).target))
    (hXt : ∀ x ∈ K, ContinuousOn (ω.hamiltonianVectorFieldInChartAt x (uncurry Kt))
      (W ×ˢ (extChartAt I x).target))
    (he : ContinuousOn e K) (he_inj : InjOn e K) {U : Set (ℝ × ℝ)} (hU : U ∈ 𝓝 c₀)
    (hu : ∀ n, MDifferentiableOn 𝓘(ℝ, ℝ × ℝ) I (u n) U) (huK : ∀ n, MapsTo (u n) U K)
    (hvK : MapsTo v (↑Z)ᶜ K) :
    TendstoLocallyUniformlyOn
      (fun n ↦ ω.floerEnergyDensity
        (fun w x ↦ (ε n * ε' n) * Ks (p n) (s n + ε n • s' n + (ε n * ε' n) • w) x)
        (fun w x ↦ (ε n * ε' n) * Kt (p n) (s n + ε n • s' n + (ε n * ε' n) • w) x)
        (fun w ↦ u n (s n + ε n • s' n + (ε n * ε' n) • w)))
      (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v) atTop (↑Z)ᶜ := by
  -- The rescaled data, as one family over the parameters `((p, c), κ)`.
  set g : ((P × (ℝ × ℝ)) × ℝ) × (ℝ × ℝ) → P × (ℝ × ℝ) := fun r ↦
    (r.1.1.1, r.1.1.2 + r.1.2 • r.2) with hg_def
  have hg : Continuous g := by fun_prop
  have hW' : ∀ z, g ⁻¹' W ∈ 𝓝 (((p₀, c₀), (0 : ℝ)), z) := fun z ↦
    hg.continuousAt.preimage_mem_nhds
      (by rwa [show g (((p₀, c₀), (0 : ℝ)), z) = (p₀, c₀) by simp [hg_def]])
  have hX : ∀ {L : P → ℝ × ℝ → M → ℝ}, ∀ x ∈ K,
      ContinuousOn (ω.hamiltonianVectorFieldInChartAt x (uncurry L))
        (W ×ˢ (extChartAt I x).target) →
      ContinuousOn (ω.hamiltonianVectorFieldInChartAt x (uncurry
        fun (r : (P × (ℝ × ℝ)) × ℝ) (w : ℝ × ℝ) (y : M) ↦ r.2 * L r.1.1 (r.1.2 + r.2 • w) y))
        ((g ⁻¹' W) ×ˢ (extChartAt I x).target) := fun x _ hL ↦
    contDiffOn_zero.1 (contDiffOn_hamiltonianVectorFieldInChartAt_rescale
      (contDiffOn_zero.2 hL) fun _ hr ↦ hr)
  have hq : Tendsto (fun n ↦ ((p n, s n + ε n • s' n), ε n * ε' n)) atTop
      (𝓝 ((p₀, c₀), (0 : ℝ))) := (hp.prodMk_nhds hc).prodMk_nhds hκ
  -- Off `Z`, local uniform convergence is that on the bounded open sets `ball 0 R \ Z`.
  have hZ : (↑Z)ᶜ = ⋃ R : ℕ, ball (0 : ℝ × ℝ) R ∩ (↑Z)ᶜ := by
    rw [← iUnion_inter, iUnion_ball_nat, univ_inter]
  have hS : ∀ R : ℕ, IsOpen (ball (0 : ℝ × ℝ) R ∩ (↑Z)ᶜ) := fun _ ↦
    isOpen_ball.inter Z.finite_toSet.isClosed.isOpen_compl
  rw [hZ]
  refine tendstoLocallyUniformlyOn_iUnion hS fun R ↦ ?_
  -- Eventually, the rescaling sends `ball 0 R` into `U`.
  have hev : ∀ᶠ n in atTop, ∀ w ∈ ball (0 : ℝ × ℝ) R,
      s n + ε n • s' n + (ε n * ε' n) • w ∈ U :=
    ((isCompact_closedBall 0 _).eventually_forall_add_smul_mem_of_tendsto hc hκ hU).mono
      fun _ h w hw ↦ h w (ball_subset_closedBall hw)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  rw [← map_add_atTop_eq_nat N, TauCeti.tendstoLocallyUniformlyOn_map_iff]
  have hNt := tendsto_add_atTop_nat N
  have hmaps : ∀ n, MapsTo (fun w ↦ s (n + N) + ε (n + N) • s' (n + N) +
      (ε (n + N) * ε' (n + N)) • w) (ball (0 : ℝ × ℝ) R ∩ (↑Z)ᶜ) U := fun n _ hw ↦
    hN (n + N) (Nat.le_add_left N n) _ hw.1
  have hdens := tendstoLocallyUniformlyOn_floerEnergyDensity_of_mapsTo_parametric hK
    (fun x hx ↦ hX x hx (hXs x hx)) (fun x hx ↦ hX x hx (hXt x hx)) he he_inj (hS R) (hq.comp hNt)
    (fun z _ ↦ hW' z)
    (u := fun n w ↦ u (n + N) (s (n + N) + ε (n + N) • s' (n + N) + (ε (n + N) * ε' (n + N)) • w))
    (fun n ↦ (hu (n + N)).comp
      ((by fun_prop : Differentiable ℝ fun w : ℝ × ℝ ↦
        s (n + N) + ε (n + N) • s' (n + N) + (ε (n + N) * ε' (n + N)) • w).mdifferentiable
        |>.mdifferentiableOn) (hmaps n))
    (fun n ↦ (huK (n + N)).comp (hmaps n)) h.contMDiff.contMDiffOn
    (hvK.mono_left inter_subset_right)
    ((h.tendstoLocallyUniformlyOn.comp_tendsto hNt).mono inter_subset_right)
    fun α _ ↦ ((h.tendstoLocallyUniformlyOn_fderiv α).comp_tendsto hNt).mono
      (inter_subset_inter_left _ inter_subset_right)
  simpa only [zero_mul, comp_def] using hdens

/-- **The inner collars of a level whose centres converge, for solutions on an open set.** Under
the hypotheses of `IsBubbleLevel.tendstoLocallyUniformlyOn_floerEnergyDensity_of_tendsto`, suppose
also that the composed scales `κₙ = εₙ ε'ₙ` are eventually positive and that, for large `R`, the
energy densities of the `uₙ` are eventually integrable on the balls of radius `R κₙ` about the
composed centres `cₙ = sₙ + εₙ s'ₙ`. Then for every `η > 0` and large `R`, the energy of `uₙ` over
the annulus `R κₙ / 2 ≤ |w - cₙ| ≤ 3 R κₙ / 2` of `ℂ` about `cₙ` is eventually less than `η`. -/
theorem IsBubbleLevel.eventually_setIntegral_annulus_lt_atTop_of_tendsto [I.Boundaryless]
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {Ks Kt : P → ℝ × ℝ → M → ℝ}
    {p : ℕ → P} {p₀ : P}
    (h : IsBubbleLevel ω (fun n ↦ Ks (p n)) (fun n ↦ Kt (p n)) J₀ e u s ε w₀ ε' s' Z v q m' a)
    (hp : Tendsto p atTop (𝓝 p₀)) {c₀ : ℝ × ℝ}
    (hc : Tendsto (fun n ↦ s n + ε n • s' n) atTop (𝓝 c₀))
    (hκ : Tendsto (fun n ↦ ε n * ε' n) atTop (𝓝 0)) (hκ₀ : ∀ᶠ n in atTop, 0 < ε n * ε' n)
    (hloc : ∀ᶠ R in atTop, ∀ᶠ n in atTop,
      IntegrableOn (ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n))
        (ball (s n + ε n • s' n) (ε n * ε' n * R)))
    {K : Set M} (hK : IsCompact K) {W : Set (P × (ℝ × ℝ))} (hW : W ∈ 𝓝 (p₀, c₀))
    (hXs : ∀ x ∈ K, ContinuousOn (ω.hamiltonianVectorFieldInChartAt x (uncurry Ks))
      (W ×ˢ (extChartAt I x).target))
    (hXt : ∀ x ∈ K, ContinuousOn (ω.hamiltonianVectorFieldInChartAt x (uncurry Kt))
      (W ×ˢ (extChartAt I x).target))
    (he : ContinuousOn e K) (he_inj : InjOn e K) {U : Set (ℝ × ℝ)} (hU : U ∈ 𝓝 c₀)
    (hu : ∀ n, MDifferentiableOn 𝓘(ℝ, ℝ × ℝ) I (u n) U) (huK : ∀ n, MapsTo (u n) U K)
    (hvK : MapsTo v (↑Z)ᶜ K) :
    ∀ η > 0, ∀ᶠ R in atTop, ∀ᶠ n in atTop,
      ∫ w in {w : ℂ |
          R * (ε n * ε' n) / 2 ≤ ‖w - equivRealProdCLM.symm (s n + ε n • s' n)‖ ∧
          ‖w - equivRealProdCLM.symm (s n + ε n • s' n)‖ ≤ 3 * (R * (ε n * ε' n)) / 2},
        ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) (equivRealProdCLM w) < η :=
  h.eventually_setIntegral_annulus_lt_atTop hκ₀ hloc
    (h.tendstoLocallyUniformlyOn_floerEnergyDensity_of_tendsto hp hc hκ hK hW hXs hXt he he_inj hU
      hu huK hvK)

/-! ### The necks of a whole bubble tree -/

/-- **A bubble tree with neck energy below `δ`.** A refinement of
`TauCeti.SmoothTwoForm.IsBubbleTree` with mass gap `η` that also records, at every level of the
tree and every bubbling point `z` of it, bounds on the energy of the neck between the level and
any child level at `z`, of scales `ε''ₙ`, centres `s''ₙ` and unit-disc energy `a''`. Write
`κₙ = εₙ ε'ₙ` for the composed scales of the level and `σₙ = sₙ + εₙ s'ₙ + κₙ s''ₙ` for the
composed centres of the child. For annuli of `ℂ` about `σₙ`, read through
`Complex.equivRealProdCLM`, the bounds are:

* `outer`: for every `η' > 0` and small `r > 0`, the annuli `r κₙ / 2 ≤ |w - σₙ| ≤ 3 r κₙ / 2`
  eventually carry energy less than `η'`;
* `annulus`: if `m' z ≤ a'' + η`, then for small `ρ > 0` the annuli
  `2 κₙ ε''ₙ ≤ |w - σₙ| ≤ 2 ρ κₙ` eventually carry energy less than `δ`;
* `inner`: for every `η' > 0` and large `R`, the annuli
  `R κₙ ε''ₙ / 2 ≤ |w - σₙ| ≤ 3 R κₙ ε''ₙ / 2` eventually carry energy less than `η'`.

The bounds are required for every child level at `z`, not only for the top level of the child
tree, so that they apply to any pair of levels given explicitly. At the pairs of the tree, the
condition `m' z ≤ a'' + η` of `annulus` is the unit condition of the child tree. With the child
scale `8 κₙ ε''ₙ`, and `8 R` in place of `R` in `inner`, the bounds have the form of the
hypotheses of Tau Ceti's
`IsNondegenerate.exists_pos_forall_eventually_setIntegral_annulus_lt_of_floer_nested`.
`IsBubbleTreeNeck.isBubbleTree` forgets the bounds, and `IsBubbleTree.isBubbleTreeNeck` proves
them from hypotheses on the levels. -/
inductive IsBubbleTreeNeck (ω : SmoothTwoForm I M) (Ks Kt : ℕ → ℝ × ℝ → M → ℝ)
    (J₀ : SmoothAlmostComplexStructure I M) (e : M → F) (η δ : ℝ) (u : ℕ → ℝ × ℝ → M) :
    (ℕ → ℝ × ℝ) → (ℕ → ℝ) → ℝ × ℝ → ℝ → Prop
  /-- A bubble tree with neck energy below `δ` is a level as in `IsBubbleTree`, with a bubble
  tree with neck energy below `δ` at each of its bubbling points, and the neck bounds between the
  level and every child level at each of them. -/
  | intro {s : ℕ → ℝ × ℝ} {ε : ℕ → ℝ} {w₀ : ℝ × ℝ} {m : ℝ} (ε' : ℕ → ℝ) (s' : ℕ → ℝ × ℝ)
      (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M) (q : M) (m' : ℝ × ℝ → ℝ) (a : ℝ)
      (level : IsBubbleLevel ω Ks Kt J₀ e u s ε w₀ ε' s' Z v q m' a)
      (unit : 0 < a ∧ m ≤ a + η)
      (mass : ∀ z ∈ Z, η ≤ m' z ∧ m' z + η ≤ m)
      (child : ∀ z ∈ Z, IsBubbleTreeNeck ω Ks Kt J₀ e η δ u (fun n ↦ s n + ε n • s' n)
        (fun n ↦ ε n * ε' n) z (m' z))
      (outer : ∀ z ∈ Z, ∀ ⦃ε'' : ℕ → ℝ⦄ ⦃s'' : ℕ → ℝ × ℝ⦄ ⦃Z'' : Finset (ℝ × ℝ)⦄
        ⦃v'' : ℝ × ℝ → M⦄ ⦃q'' : M⦄ ⦃m'' : ℝ × ℝ → ℝ⦄ ⦃a'' : ℝ⦄,
        IsBubbleLevel ω Ks Kt J₀ e u (fun n ↦ s n + ε n • s' n) (fun n ↦ ε n * ε' n) z ε'' s''
          Z'' v'' q'' m'' a'' →
        ∀ η' > 0, ∀ᶠ r in 𝓝[>] 0, ∀ᶠ n in atTop,
          ∫ w in {w : ℂ |
              r * (ε n * ε' n) / 2 ≤
                ‖w - equivRealProdCLM.symm (s n + ε n • s' n + (ε n * ε' n) • s'' n)‖ ∧
              ‖w - equivRealProdCLM.symm (s n + ε n • s' n + (ε n * ε' n) • s'' n)‖ ≤
                3 * (r * (ε n * ε' n)) / 2},
            ω.floerEnergyDensity (Ks n) (Kt n) (u n) (equivRealProdCLM w) < η')
      (annulus : ∀ z ∈ Z, ∀ ⦃ε'' : ℕ → ℝ⦄ ⦃s'' : ℕ → ℝ × ℝ⦄ ⦃Z'' : Finset (ℝ × ℝ)⦄
        ⦃v'' : ℝ × ℝ → M⦄ ⦃q'' : M⦄ ⦃m'' : ℝ × ℝ → ℝ⦄ ⦃a'' : ℝ⦄,
        IsBubbleLevel ω Ks Kt J₀ e u (fun n ↦ s n + ε n • s' n) (fun n ↦ ε n * ε' n) z ε'' s''
          Z'' v'' q'' m'' a'' → m' z ≤ a'' + η →
        ∀ᶠ ρ in 𝓝[>] 0, ∀ᶠ n in atTop,
          ∫ w in {w : ℂ |
              2 * (ε n * ε' n * ε'' n) ≤
                ‖w - equivRealProdCLM.symm (s n + ε n • s' n + (ε n * ε' n) • s'' n)‖ ∧
              ‖w - equivRealProdCLM.symm (s n + ε n • s' n + (ε n * ε' n) • s'' n)‖ ≤
                2 * (ρ * (ε n * ε' n))},
            ω.floerEnergyDensity (Ks n) (Kt n) (u n) (equivRealProdCLM w) < δ)
      (inner : ∀ z ∈ Z, ∀ ⦃ε'' : ℕ → ℝ⦄ ⦃s'' : ℕ → ℝ × ℝ⦄ ⦃Z'' : Finset (ℝ × ℝ)⦄
        ⦃v'' : ℝ × ℝ → M⦄ ⦃q'' : M⦄ ⦃m'' : ℝ × ℝ → ℝ⦄ ⦃a'' : ℝ⦄,
        IsBubbleLevel ω Ks Kt J₀ e u (fun n ↦ s n + ε n • s' n) (fun n ↦ ε n * ε' n) z ε'' s''
          Z'' v'' q'' m'' a'' →
        ∀ η' > 0, ∀ᶠ R in atTop, ∀ᶠ n in atTop,
          ∫ w in {w : ℂ |
              R * (ε n * ε' n * ε'' n) / 2 ≤
                ‖w - equivRealProdCLM.symm (s n + ε n • s' n + (ε n * ε' n) • s'' n)‖ ∧
              ‖w - equivRealProdCLM.symm (s n + ε n • s' n + (ε n * ε' n) • s'' n)‖ ≤
                3 * (R * (ε n * ε' n * ε'' n)) / 2},
            ω.floerEnergyDensity (Ks n) (Kt n) (u n) (equivRealProdCLM w) < η') :
      IsBubbleTreeNeck ω Ks Kt J₀ e η δ u s ε w₀ m

/-- A bubble tree with neck energy below `δ` is a bubble tree with the same mass gap. -/
theorem IsBubbleTreeNeck.isBubbleTree {η δ m : ℝ}
    (h : IsBubbleTreeNeck ω Ks Kt J₀ e η δ u s ε w₀ m) :
    IsBubbleTree ω Ks Kt J₀ e η u s ε w₀ m := by
  induction h with
  | intro ε' s' Z v q m' a hlevel hunit hmass _ _ _ _ ih =>
    exact .intro ε' s' Z v q m' a hlevel hunit hmass ih

/-- **The necks of a bubble tree, for a property of the roots kept by the tree.** Let `P` be a
property of the roots `(sₙ, εₙ, w₀)` of rescalings `w ↦ uₙ(sₙ + εₙ w)` at `w₀` such that, at every
level `IsBubbleLevel … u s ε w₀ ε' s' Z v q m' a` whose root has `P`, the composed scales
`κₙ = εₙ ε'ₙ` are eventually positive and the root `(cₙ, κₙ, z)` of the child at every `z ∈ Z`, with
`cₙ = sₙ + εₙ s'ₙ`, has `P`. Then a bubble tree with mass gap `η < δ` whose root has `P` has neck
energy below `δ` (`TauCeti.SmoothTwoForm.IsBubbleTreeNeck`), provided that every level of the data
whose root has `P` satisfies:

* `hloc`: at every `z ∈ Z`, for small `r > 0`, the energy densities of the `uₙ` are eventually
  integrable and almost everywhere nonnegative on the balls of radius `κₙ r` about `cₙ + κₙ z`;
* `hlocR`: for large `R`, the energy densities of the `uₙ` are eventually integrable on the balls
  of radius `R κₙ` about `cₙ`;
* `hdens`: off `Z`, the energy densities of the rescaled maps `w ↦ uₙ(cₙ + κₙ w)`, for the rescaled
  data `κₙ K(cₙ + κₙ w)`, converge locally uniformly to the area density of the map `v` of the
  level.

These are the hypotheses of `IsBubbleLevel.eventually_setIntegral_annulus_lt_of_tendsto`,
`IsBubbleLevel.eventually_setIntegral_annulus_lt_of_isBubbleLevel` and
`IsBubbleLevel.eventually_setIntegral_annulus_lt_atTop`, which give the bounds at each pair. The
proof is an induction on the tree, in which the unit condition of a child tree is the mass gap that
the annulus bound needs. -/
theorem IsBubbleTree.isBubbleTreeNeck_of_imp {η δ m : ℝ}
    (P : (ℕ → ℝ × ℝ) → (ℕ → ℝ) → ℝ × ℝ → Prop)
    (h : IsBubbleTree ω Ks Kt J₀ e η u s ε w₀ m) (hηδ : η < δ) (hP : P s ε w₀)
    (hchild : ∀ ⦃s : ℕ → ℝ × ℝ⦄ ⦃ε : ℕ → ℝ⦄ ⦃w₀ : ℝ × ℝ⦄ ⦃ε' : ℕ → ℝ⦄ ⦃s' : ℕ → ℝ × ℝ⦄
      ⦃Z : Finset (ℝ × ℝ)⦄ ⦃v : ℝ × ℝ → M⦄ ⦃q : M⦄ ⦃m' : ℝ × ℝ → ℝ⦄ ⦃a : ℝ⦄,
      IsBubbleLevel ω Ks Kt J₀ e u s ε w₀ ε' s' Z v q m' a → P s ε w₀ →
      (∀ᶠ n in atTop, 0 < ε n * ε' n) ∧
        ∀ z ∈ Z, P (fun n ↦ s n + ε n • s' n) (fun n ↦ ε n * ε' n) z)
    (hloc : ∀ ⦃s : ℕ → ℝ × ℝ⦄ ⦃ε : ℕ → ℝ⦄ ⦃w₀ : ℝ × ℝ⦄ ⦃ε' : ℕ → ℝ⦄ ⦃s' : ℕ → ℝ × ℝ⦄
      ⦃Z : Finset (ℝ × ℝ)⦄ ⦃v : ℝ × ℝ → M⦄ ⦃q : M⦄ ⦃m' : ℝ × ℝ → ℝ⦄ ⦃a : ℝ⦄,
      IsBubbleLevel ω Ks Kt J₀ e u s ε w₀ ε' s' Z v q m' a → P s ε w₀ →
      ∀ z ∈ Z, ∀ᶠ r in 𝓝[>] 0, ∀ᶠ n in atTop,
        IntegrableOn (ω.floerEnergyDensity (Ks n) (Kt n) (u n))
          (ball (s n + ε n • s' n + (ε n * ε' n) • z) (ε n * ε' n * r)) ∧
        0 ≤ᵐ[volume.restrict (ball (s n + ε n • s' n + (ε n * ε' n) • z) (ε n * ε' n * r))]
          ω.floerEnergyDensity (Ks n) (Kt n) (u n))
    (hlocR : ∀ ⦃s : ℕ → ℝ × ℝ⦄ ⦃ε : ℕ → ℝ⦄ ⦃w₀ : ℝ × ℝ⦄ ⦃ε' : ℕ → ℝ⦄ ⦃s' : ℕ → ℝ × ℝ⦄
      ⦃Z : Finset (ℝ × ℝ)⦄ ⦃v : ℝ × ℝ → M⦄ ⦃q : M⦄ ⦃m' : ℝ × ℝ → ℝ⦄ ⦃a : ℝ⦄,
      IsBubbleLevel ω Ks Kt J₀ e u s ε w₀ ε' s' Z v q m' a → P s ε w₀ →
      ∀ᶠ R in atTop, ∀ᶠ n in atTop,
        IntegrableOn (ω.floerEnergyDensity (Ks n) (Kt n) (u n))
          (ball (s n + ε n • s' n) (ε n * ε' n * R)))
    (hdens : ∀ ⦃s : ℕ → ℝ × ℝ⦄ ⦃ε : ℕ → ℝ⦄ ⦃w₀ : ℝ × ℝ⦄ ⦃ε' : ℕ → ℝ⦄ ⦃s' : ℕ → ℝ × ℝ⦄
      ⦃Z : Finset (ℝ × ℝ)⦄ ⦃v : ℝ × ℝ → M⦄ ⦃q : M⦄ ⦃m' : ℝ × ℝ → ℝ⦄ ⦃a : ℝ⦄,
      IsBubbleLevel ω Ks Kt J₀ e u s ε w₀ ε' s' Z v q m' a → P s ε w₀ →
      TendstoLocallyUniformlyOn
        (fun n ↦ ω.floerEnergyDensity
          (fun w x ↦ (ε n * ε' n) * Ks n (s n + ε n • s' n + (ε n * ε' n) • w) x)
          (fun w x ↦ (ε n * ε' n) * Kt n (s n + ε n • s' n + (ε n * ε' n) • w) x)
          (fun w ↦ u n (s n + ε n • s' n + (ε n * ε' n) • w)))
        (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v) atTop (↑Z)ᶜ) :
    IsBubbleTreeNeck ω Ks Kt J₀ e η δ u s ε w₀ m := by
  induction h with
  | intro ε' s' Z v q m' a hlevel hunit hmass _ ih =>
    obtain ⟨hκ, hPc⟩ := hchild hlevel hP
    refine .intro ε' s' Z v q m' a hlevel hunit hmass (fun z hz ↦ ih z hz (hPc z hz))
      (fun z hz _ _ _ _ _ _ _ hc ↦
        hlevel.eventually_setIntegral_annulus_lt_of_tendsto hz hκ hc.tendsto_center
          (hloc hlevel hP z hz))
      (fun z hz _ _ _ _ _ _ _ hc hmη ↦
        hlevel.eventually_setIntegral_annulus_lt_of_isBubbleLevel hz hκ hc hmη hηδ
          (hloc hlevel hP z hz))
      (fun z hz _ _ _ _ _ _ _ hc ↦ ?_)
    exact hc.eventually_setIntegral_annulus_lt_atTop (hchild hc (hPc z hz)).1
      (hlocR hc (hPc z hz)) (hdens hc (hPc z hz))

/-- **The necks of a bubble tree.** A bubble tree with mass gap `η < δ` and eventually positive
root scales `εₙ` has neck energy below `δ` (`TauCeti.SmoothTwoForm.IsBubbleTreeNeck`), provided
that every level `IsBubbleLevel … u s ε w₀ ε' s' Z v q m' a` of the data with eventually positive
composed scales `κₙ = εₙ ε'ₙ` and composed centres `cₙ = sₙ + εₙ s'ₙ` satisfies:

* `hloc`: at every `z ∈ Z`, for small `r > 0`, the energy densities of the `uₙ` are eventually
  integrable and almost everywhere nonnegative on the balls of radius `κₙ r` about `cₙ + κₙ z`;
* `hlocR`: for large `R`, the energy densities of the `uₙ` are eventually integrable on the balls
  of radius `R κₙ` about `cₙ`;
* `hdens`: off `Z`, the energy densities of the rescaled maps `w ↦ uₙ(cₙ + κₙ w)`, for the rescaled
  data `κₙ K(cₙ + κₙ w)`, converge locally uniformly to the area density of the map `v` of the
  level.

These are the hypotheses of `IsBubbleLevel.eventually_setIntegral_annulus_lt_of_tendsto`,
`IsBubbleLevel.eventually_setIntegral_annulus_lt_of_isBubbleLevel` and
`IsBubbleLevel.eventually_setIntegral_annulus_lt_atTop`, which give the bounds at each pair. -/
theorem IsBubbleTree.isBubbleTreeNeck {η δ m : ℝ}
    (h : IsBubbleTree ω Ks Kt J₀ e η u s ε w₀ m) (hηδ : η < δ) (hε : ∀ᶠ n in atTop, 0 < ε n)
    (hloc : ∀ ⦃s : ℕ → ℝ × ℝ⦄ ⦃ε : ℕ → ℝ⦄ ⦃w₀ : ℝ × ℝ⦄ ⦃ε' : ℕ → ℝ⦄ ⦃s' : ℕ → ℝ × ℝ⦄
      ⦃Z : Finset (ℝ × ℝ)⦄ ⦃v : ℝ × ℝ → M⦄ ⦃q : M⦄ ⦃m' : ℝ × ℝ → ℝ⦄ ⦃a : ℝ⦄,
      IsBubbleLevel ω Ks Kt J₀ e u s ε w₀ ε' s' Z v q m' a → (∀ᶠ n in atTop, 0 < ε n * ε' n) →
      ∀ z ∈ Z, ∀ᶠ r in 𝓝[>] 0, ∀ᶠ n in atTop,
        IntegrableOn (ω.floerEnergyDensity (Ks n) (Kt n) (u n))
          (ball (s n + ε n • s' n + (ε n * ε' n) • z) (ε n * ε' n * r)) ∧
        0 ≤ᵐ[volume.restrict (ball (s n + ε n • s' n + (ε n * ε' n) • z) (ε n * ε' n * r))]
          ω.floerEnergyDensity (Ks n) (Kt n) (u n))
    (hlocR : ∀ ⦃s : ℕ → ℝ × ℝ⦄ ⦃ε : ℕ → ℝ⦄ ⦃w₀ : ℝ × ℝ⦄ ⦃ε' : ℕ → ℝ⦄ ⦃s' : ℕ → ℝ × ℝ⦄
      ⦃Z : Finset (ℝ × ℝ)⦄ ⦃v : ℝ × ℝ → M⦄ ⦃q : M⦄ ⦃m' : ℝ × ℝ → ℝ⦄ ⦃a : ℝ⦄,
      IsBubbleLevel ω Ks Kt J₀ e u s ε w₀ ε' s' Z v q m' a → (∀ᶠ n in atTop, 0 < ε n * ε' n) →
      ∀ᶠ R in atTop, ∀ᶠ n in atTop,
        IntegrableOn (ω.floerEnergyDensity (Ks n) (Kt n) (u n))
          (ball (s n + ε n • s' n) (ε n * ε' n * R)))
    (hdens : ∀ ⦃s : ℕ → ℝ × ℝ⦄ ⦃ε : ℕ → ℝ⦄ ⦃w₀ : ℝ × ℝ⦄ ⦃ε' : ℕ → ℝ⦄ ⦃s' : ℕ → ℝ × ℝ⦄
      ⦃Z : Finset (ℝ × ℝ)⦄ ⦃v : ℝ × ℝ → M⦄ ⦃q : M⦄ ⦃m' : ℝ × ℝ → ℝ⦄ ⦃a : ℝ⦄,
      IsBubbleLevel ω Ks Kt J₀ e u s ε w₀ ε' s' Z v q m' a → (∀ᶠ n in atTop, 0 < ε n * ε' n) →
      TendstoLocallyUniformlyOn
        (fun n ↦ ω.floerEnergyDensity
          (fun w x ↦ (ε n * ε' n) * Ks n (s n + ε n • s' n + (ε n * ε' n) • w) x)
          (fun w x ↦ (ε n * ε' n) * Kt n (s n + ε n • s' n + (ε n * ε' n) • w) x)
          (fun w ↦ u n (s n + ε n • s' n + (ε n * ε' n) • w)))
        (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v) atTop (↑Z)ᶜ) :
    IsBubbleTreeNeck ω Ks Kt J₀ e η δ u s ε w₀ m := by
  -- The composed scales of a level with eventually positive scales are eventually positive.
  have hpos : ∀ {ε ε' : ℕ → ℝ}, (∀ᶠ n in atTop, 0 < ε n) → Tendsto ε' atTop (𝓝[>] 0) →
      ∀ᶠ n in atTop, 0 < ε n * ε' n := fun hε hε' ↦
    (hε.and (hε'.eventually self_mem_nhdsWithin)).mono fun _ hn ↦ mul_pos hn.1 hn.2
  refine h.isBubbleTreeNeck_of_imp (fun _ ε _ ↦ ∀ᶠ n in atTop, 0 < ε n) hηδ hε
    (fun _ _ _ _ _ _ _ _ _ _ hl hP ↦ ⟨hpos hP hl.tendsto_scale, fun _ _ ↦ hpos hP hl.tendsto_scale⟩)
    (fun _ _ _ _ _ _ _ _ _ _ hl hP ↦ hloc hl (hpos hP hl.tendsto_scale))
    (fun _ _ _ _ _ _ _ _ _ _ hl hP ↦ hlocR hl (hpos hP hl.tendsto_scale))
    (fun _ _ _ _ _ _ _ _ _ _ hl hP ↦ hdens hl (hpos hP hl.tendsto_scale))

/-- **The necks of a bubble tree, from hypotheses at the levels about one point.** Let a bubble
tree with mass gap `η < δ` have eventually positive root scales `εₙ → ε₀` and root centres with
`sₙ + εₙ w₀ → c₀`. Then it has neck energy below `δ` (`TauCeti.SmoothTwoForm.IsBubbleTreeNeck`),
provided that the hypotheses `hloc`, `hlocR` and `hdens` of `IsBubbleTree.isBubbleTreeNeck` hold
at every level `IsBubbleLevel … u s ε w₀ ε' s' Z v q m' a` of the data with eventually positive
composed scales `κₙ = εₙ ε'ₙ → 0` and composed centres `sₙ + εₙ s'ₙ → c₀`.

Every level of the tree is such a level. The hypotheses concern only the levels that concentrate
at `c₀`, so that they can hold for maps `uₙ` defined only on a neighbourhood of `c₀`. The proof is
`IsBubbleTree.isBubbleTreeNeck_of_imp`: the scales of each child tree are `κₙ → 0`, and its root
centres `cₙ + κₙ z`, with `cₙ = sₙ + εₙ s'ₙ`, tend to `c₀`
(`TauCeti.SmoothTwoForm.IsBubbleLevel.tendsto_add_smul`). -/
theorem IsBubbleTree.isBubbleTreeNeck_of_tendsto {η δ m ε₀ : ℝ} {c₀ : ℝ × ℝ}
    (h : IsBubbleTree ω Ks Kt J₀ e η u s ε w₀ m) (hηδ : η < δ) (hε : ∀ᶠ n in atTop, 0 < ε n)
    (hε₀ : Tendsto ε atTop (𝓝 ε₀)) (hsw : Tendsto (fun n ↦ s n + ε n • w₀) atTop (𝓝 c₀))
    (hloc : ∀ ⦃s : ℕ → ℝ × ℝ⦄ ⦃ε : ℕ → ℝ⦄ ⦃w₀ : ℝ × ℝ⦄ ⦃ε' : ℕ → ℝ⦄ ⦃s' : ℕ → ℝ × ℝ⦄
      ⦃Z : Finset (ℝ × ℝ)⦄ ⦃v : ℝ × ℝ → M⦄ ⦃q : M⦄ ⦃m' : ℝ × ℝ → ℝ⦄ ⦃a : ℝ⦄,
      IsBubbleLevel ω Ks Kt J₀ e u s ε w₀ ε' s' Z v q m' a → (∀ᶠ n in atTop, 0 < ε n * ε' n) →
      Tendsto (fun n ↦ s n + ε n • s' n) atTop (𝓝 c₀) →
      Tendsto (fun n ↦ ε n * ε' n) atTop (𝓝 0) →
      ∀ z ∈ Z, ∀ᶠ r in 𝓝[>] 0, ∀ᶠ n in atTop,
        IntegrableOn (ω.floerEnergyDensity (Ks n) (Kt n) (u n))
          (ball (s n + ε n • s' n + (ε n * ε' n) • z) (ε n * ε' n * r)) ∧
        0 ≤ᵐ[volume.restrict (ball (s n + ε n • s' n + (ε n * ε' n) • z) (ε n * ε' n * r))]
          ω.floerEnergyDensity (Ks n) (Kt n) (u n))
    (hlocR : ∀ ⦃s : ℕ → ℝ × ℝ⦄ ⦃ε : ℕ → ℝ⦄ ⦃w₀ : ℝ × ℝ⦄ ⦃ε' : ℕ → ℝ⦄ ⦃s' : ℕ → ℝ × ℝ⦄
      ⦃Z : Finset (ℝ × ℝ)⦄ ⦃v : ℝ × ℝ → M⦄ ⦃q : M⦄ ⦃m' : ℝ × ℝ → ℝ⦄ ⦃a : ℝ⦄,
      IsBubbleLevel ω Ks Kt J₀ e u s ε w₀ ε' s' Z v q m' a → (∀ᶠ n in atTop, 0 < ε n * ε' n) →
      Tendsto (fun n ↦ s n + ε n • s' n) atTop (𝓝 c₀) →
      Tendsto (fun n ↦ ε n * ε' n) atTop (𝓝 0) →
      ∀ᶠ R in atTop, ∀ᶠ n in atTop,
        IntegrableOn (ω.floerEnergyDensity (Ks n) (Kt n) (u n))
          (ball (s n + ε n • s' n) (ε n * ε' n * R)))
    (hdens : ∀ ⦃s : ℕ → ℝ × ℝ⦄ ⦃ε : ℕ → ℝ⦄ ⦃w₀ : ℝ × ℝ⦄ ⦃ε' : ℕ → ℝ⦄ ⦃s' : ℕ → ℝ × ℝ⦄
      ⦃Z : Finset (ℝ × ℝ)⦄ ⦃v : ℝ × ℝ → M⦄ ⦃q : M⦄ ⦃m' : ℝ × ℝ → ℝ⦄ ⦃a : ℝ⦄,
      IsBubbleLevel ω Ks Kt J₀ e u s ε w₀ ε' s' Z v q m' a → (∀ᶠ n in atTop, 0 < ε n * ε' n) →
      Tendsto (fun n ↦ s n + ε n • s' n) atTop (𝓝 c₀) →
      Tendsto (fun n ↦ ε n * ε' n) atTop (𝓝 0) →
      TendstoLocallyUniformlyOn
        (fun n ↦ ω.floerEnergyDensity
          (fun w x ↦ (ε n * ε' n) * Ks n (s n + ε n • s' n + (ε n * ε' n) • w) x)
          (fun w x ↦ (ε n * ε' n) * Kt n (s n + ε n • s' n + (ε n * ε' n) • w) x)
          (fun w ↦ u n (s n + ε n • s' n + (ε n * ε' n) • w)))
        (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v) atTop (↑Z)ᶜ) :
    IsBubbleTreeNeck ω Ks Kt J₀ e η δ u s ε w₀ m := by
  -- The roots that the induction keeps: eventually positive converging scales, and centres
  -- whose point at the root tends to `c₀`.
  set P : (ℕ → ℝ × ℝ) → (ℕ → ℝ) → ℝ × ℝ → Prop := fun s ε w₀ ↦
    (∀ᶠ n in atTop, 0 < ε n) ∧ (∃ ε₀, Tendsto ε atTop (𝓝 ε₀)) ∧
      Tendsto (fun n ↦ s n + ε n • w₀) atTop (𝓝 c₀)
  -- At a level whose root is in `P`, the composed scales tend to `0⁺` and the composed centres
  -- tend to `c₀`.
  have hlev : ∀ ⦃s : ℕ → ℝ × ℝ⦄ ⦃ε : ℕ → ℝ⦄ ⦃w₀ : ℝ × ℝ⦄ ⦃ε' : ℕ → ℝ⦄ ⦃s' : ℕ → ℝ × ℝ⦄
      ⦃Z : Finset (ℝ × ℝ)⦄ ⦃v : ℝ × ℝ → M⦄ ⦃q : M⦄ ⦃m' : ℝ × ℝ → ℝ⦄ ⦃a : ℝ⦄,
      IsBubbleLevel ω Ks Kt J₀ e u s ε w₀ ε' s' Z v q m' a → P s ε w₀ →
      Tendsto (fun n ↦ ε n * ε' n) atTop (𝓝[>] 0) ∧
        Tendsto (fun n ↦ s n + ε n • s' n) atTop (𝓝 c₀) := by
    rintro _ _ _ _ _ _ _ _ _ _ hl ⟨hP, ⟨_, hP₀⟩, hPs⟩
    exact ⟨hl.tendsto_mul_scale hP hP₀,
      tendsto_add_smul_of_tendsto_add_smul hP₀ hPs hl.tendsto_center⟩
  refine h.isBubbleTreeNeck_of_imp P hηδ ⟨hε, ⟨ε₀, hε₀⟩, hsw⟩
    (fun _ _ _ _ _ _ _ _ _ _ hl hP ↦ ?_)
    (fun _ _ _ _ _ _ _ _ _ _ hl hP ↦ hloc hl ((hlev hl hP).1.eventually self_mem_nhdsWithin)
      (hlev hl hP).2 (tendsto_nhds_of_tendsto_nhdsWithin (hlev hl hP).1))
    (fun _ _ _ _ _ _ _ _ _ _ hl hP ↦ hlocR hl ((hlev hl hP).1.eventually self_mem_nhdsWithin)
      (hlev hl hP).2 (tendsto_nhds_of_tendsto_nhdsWithin (hlev hl hP).1))
    (fun _ _ _ _ _ _ _ _ _ _ hl hP ↦ hdens hl ((hlev hl hP).1.eventually self_mem_nhdsWithin)
      (hlev hl hP).2 (tendsto_nhds_of_tendsto_nhdsWithin (hlev hl hP).1))
  -- The root of each child tree is in `P`.
  have hκ := (hlev hl hP).1
  refine ⟨hκ.eventually self_mem_nhdsWithin, fun z _ ↦
    ⟨hκ.eventually self_mem_nhdsWithin, ⟨0, tendsto_nhds_of_tendsto_nhdsWithin hκ⟩, ?_⟩⟩
  obtain ⟨_, ⟨_, hP₀⟩, hPs⟩ := hP
  exact hl.tendsto_add_smul hP₀ hPs z

/-- **The necks of a bubble tree of solutions of a family, on a neighbourhood of a point.** Let
`uₙ` solve the Floer equation for the data `K_{s,pₙ}`, `K_{t,pₙ}` at parameters `pₙ → p₀` and
structures `Jₙ`, on a neighbourhood `U` of a point `c₀`. Suppose that:

* `M` is compact and `e : M → F` is continuous and injective;
* the Hamiltonian vector fields of `K_s` and `K_t`, read in the chart at every point of `M`, are
  continuous on `W × (extChartAt I x).target`, where `W` is a neighbourhood of `(p₀, c₀)`;
* for all large `n`, `Jₙ(y, x)` is tamed by `ω` for all `y ∈ U` and all `x`;
* every `uₙ` is differentiable on `U`, and its energy density is integrable on `U`.

Then a bubble tree of the `uₙ` with mass gap `η < δ`, eventually positive root scales `εₙ → ε₀`
and root centres with `sₙ + εₙ w₀ → c₀`, has neck energy below `δ`
(`TauCeti.SmoothTwoForm.IsBubbleTreeNeck`). The trees of
`IsNondegenerate.exists_pos_forall_le_exists_strictMono_forall_mem_exists_isBubbleTree_parametric`,
of root scales `1` and root centres `0` at points `c₀` of an open set `U`, are such trees. -/
theorem IsBubbleTree.isBubbleTreeNeck_of_parametric [I.Boundaryless] [CompactSpace M]
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {Ks Kt : P → ℝ × ℝ → M → ℝ}
    {J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {p : ℕ → P} {p₀ : P} {η δ m ε₀ : ℝ} {c₀ : ℝ × ℝ}
    (h : IsBubbleTree ω (fun n ↦ Ks (p n)) (fun n ↦ Kt (p n)) J₀ e η u s ε w₀ m) (hηδ : η < δ)
    (hε : ∀ᶠ n in atTop, 0 < ε n) (hε₀ : Tendsto ε atTop (𝓝 ε₀))
    (hsw : Tendsto (fun n ↦ s n + ε n • w₀) atTop (𝓝 c₀)) (hp : Tendsto p atTop (𝓝 p₀))
    (hω : ω.IsNondegenerate) (he : Continuous e) (he_inj : Injective e)
    {W : Set (P × (ℝ × ℝ))} (hW : W ∈ 𝓝 (p₀, c₀))
    (hXs : ∀ x, ContinuousOn (ω.hamiltonianVectorFieldInChartAt x (uncurry Ks))
      (W ×ˢ (extChartAt I x).target))
    (hXt : ∀ x, ContinuousOn (ω.hamiltonianVectorFieldInChartAt x (uncurry Kt))
      (W ×ˢ (extChartAt I x).target))
    {U : Set (ℝ × ℝ)} (hU : U ∈ 𝓝 c₀)
    (hJt : ∀ᶠ n in atTop, ∀ y ∈ U, ∀ x, (hω.symplecticFormAt x).Tames (J n y x))
    (hu : ∀ n, MDifferentiableOn 𝓘(ℝ, ℝ × ℝ) I (u n) U)
    (hfl : ∀ n, ∀ y ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J n y (u n y))
      (ω.perturbedMFDeriv (Ks (p n)) (Kt (p n)) (u n) y).toLinearMap)
    (hint : ∀ n, IntegrableOn (ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n)) U) :
    IsBubbleTreeNeck ω (fun n ↦ Ks (p n)) (fun n ↦ Kt (p n)) J₀ e η δ u s ε w₀ m := by
  obtain ⟨ρ, hρ, hρU⟩ := Metric.mem_nhds_iff.1 hU
  -- Along centres `cₙ → c₀` and scales `κₙ → 0`, the balls about `cₙ + κₙ z` of radius `κₙ r`
  -- eventually lie in `U`, where the energy densities are integrable and nonnegative.
  have hball : ∀ ⦃c : ℕ → ℝ × ℝ⦄ ⦃κ : ℕ → ℝ⦄, Tendsto c atTop (𝓝 c₀) →
      Tendsto κ atTop (𝓝 0) → ∀ z r, ∀ᶠ n in atTop,
        IntegrableOn (ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n))
          (ball (c n + κ n • z) (κ n * r)) ∧
        0 ≤ᵐ[volume.restrict (ball (c n + κ n • z) (κ n * r))]
          ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) := fun c κ hc hκ z r ↦ by
    filter_upwards [TauCeti.eventually_ball_add_smul_subset_ball hρ hκ hc z r, hJt]
      with n hn hJn
    have hnU := hn.trans hρU
    exact ⟨(hint n).mono_set hnU, ae_restrict_of_forall_mem measurableSet_ball fun y hy ↦
      floerEnergyDensity_nonneg hω (hJn y (hnU hy) _) (hfl n y (hnU hy))⟩
  refine h.isBubbleTreeNeck_of_tendsto hηδ hε hε₀ hsw
    (fun _ _ _ _ _ _ _ _ _ _ _ _ hc hκ z _ ↦ Eventually.of_forall fun r ↦ hball hc hκ z r)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ hc hκ ↦ Eventually.of_forall fun R ↦ ?_)
    (fun _ _ _ _ _ _ _ _ _ _ hl _ hc hκ ↦
      hl.tendstoLocallyUniformlyOn_floerEnergyDensity_of_tendsto hp hc hκ isCompact_univ hW
        (fun x _ ↦ hXs x) (fun x _ ↦ hXt x) he.continuousOn he_inj.injOn hU hu
        (fun _ ↦ mapsTo_univ _ _) (mapsTo_univ _ _))
  simpa using (hball hc hκ 0 R).mono fun _ hn ↦ hn.1

end TauCeti.SmoothTwoForm

namespace TauCeti.SmoothTwoForm.IsNondegenerate

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {ω : SmoothTwoForm I M} {e : M → F}
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {Ks Kt : P → ℝ × ℝ → M → ℝ} {J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

/-- **Bubble trees with small neck energy at all the bubbling points at once, for a family of
data.** Under the hypotheses of
`IsNondegenerate.exists_pos_forall_le_exists_strictMono_forall_mem_exists_isBubbleTree_parametric`,
there is `η₁ > 0` such that for every threshold `δ` and every gap `η` with `0 < η ≤ η₁` and
`η < δ` there is one subsequence `φ` along which every point `z` of the finite set `Z` of bubbling
points carries a bubble tree of mass `m z` with mass gap `η` and neck energy below `δ`
(`TauCeti.SmoothTwoForm.IsBubbleTreeNeck`), for the structure `J₀ = J_{p₀}(z, ·)` frozen at `z`
and the energies of the data at the parameters `p_{φ n}`. The underlying bubble trees are given by
`IsBubbleTreeNeck.isBubbleTree`. -/
theorem exists_pos_forall_le_exists_strictMono_forall_mem_exists_isBubbleTreeNeck_parametric
    (hω : ω.IsNondegenerate)
    (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e) {W : Set (P × (ℝ × ℝ))}
    {C : Set P} {p₀ : P} {U : Set (ℝ × ℝ)} (hW : IsOpen W) (hC : C ∈ 𝓝 p₀) (hU : IsOpen U)
    (hCU : C ×ˢ U ⊆ W)
    (hJ : ∀ α, ContDiffOn ℝ 2 (Floer.almostComplexInChartAt I α (uncurry J))
      (W ×ˢ (extChartAt I α).target))
    (hXs : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α (uncurry Ks))
      (W ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContDiffOn ℝ 2 (ω.hamiltonianVectorFieldInChartAt α (uncurry Kt))
      (W ×ˢ (extChartAt I α).target))
    (hJt : ∀ p ∈ C, ∀ z ∈ U, ∀ x, (hω.symplecticFormAt x).Tames (J p z x))
    (hJc : ∀ D, IsCompact D → D ⊆ U → ∃ c > 0, ∀ p ∈ C, ∀ z ∈ D, ∀ x v,
      c * ‖mvfderiv I e x v‖ ^ 2 ≤ hω.symplecticFormAt x v (J p z x v))
    (hB : ∀ D, IsCompact D → D ⊆ U → ∃ B, ∀ p ∈ C, ∀ z ∈ D, ∀ x,
      ‖mvfderiv I e x (ω.hamiltonianVectorField (Ks p z) x)‖ ≤ B ∧
      ‖mvfderiv I e x (ω.hamiltonianVectorField (Kt p z) x)‖ ≤ B)
    {p : ℕ → P} (hp : Tendsto p atTop (𝓝 p₀)) {u : ℕ → ℝ × ℝ → M} {Z : Finset (ℝ × ℝ)}
    {m f : ℝ × ℝ → ℝ} (hu : ∀ n, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u n) U)
    (hfl : ∀ n, ∀ y ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (p n) y (u n y))
      (ω.perturbedMFDeriv (Ks (p n)) (Kt (p n)) (u n) y).toLinearMap)
    (hint : ∀ n, IntegrableOn (ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n)) U)
    (hZU : ↑Z ⊆ U)
    (hJ₀ : ∀ z ∈ Z, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J p₀ z x v = J₀ x v)
    (hf : IntegrableOn f (U \ ↑Z))
    (hm : ∀ z ∈ Z, ∀ᶠ r in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball z r,
      ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) y) atTop
      (𝓝 (m z + ∫ y in ball z r \ {z}, f y)))
    (hm₀ : ∀ z ∈ Z, 0 < m z) :
    ∃ η₁ > 0, ∀ ⦃δ η : ℝ⦄, 0 < η → η ≤ η₁ → η < δ → ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ z ∈ Z,
      ∃ J₀ : SmoothAlmostComplexStructure I M, (∀ x v, J p₀ z x v = J₀ x v) ∧
        IsBubbleTreeNeck ω (fun n ↦ Ks (p (φ n))) (fun n ↦ Kt (p (φ n))) J₀ e η δ (u ∘ φ)
          (fun _ ↦ 0) (fun _ ↦ 1) z (m z) := by
  obtain ⟨η₁, hη₁, htree⟩ :=
    hω.exists_pos_forall_le_exists_strictMono_forall_mem_exists_isBubbleTree_parametric he he_inj
      hW hC hU hCU hJ hXs hXt hJt hJc hB hp hu hfl hint hZU hJ₀ hf hm hm₀
  refine ⟨η₁, hη₁, fun δ η hη hηη₁ hηδ ↦ ?_⟩
  obtain ⟨φ, hφ, hT⟩ := htree hη hηη₁
  have hpφ : Tendsto (p ∘ φ) atTop (𝓝 p₀) := hp.comp hφ.tendsto_atTop
  refine ⟨φ, hφ, fun z hz ↦ ?_⟩
  obtain ⟨J₀, hJ₀z, hTz⟩ := hT z hz
  refine ⟨J₀, hJ₀z, ?_⟩
  -- The tree at `z` is rooted at `0 + 1 • z = z`, inside the open set `U`.
  exact hTz.isBubbleTreeNeck_of_parametric (p := p ∘ φ) (J := fun n ↦ J (p (φ n))) (c₀ := z)
    hηδ (.of_forall fun _ ↦ one_pos) tendsto_const_nhds (by simp) hpφ hω
    (continuous_iff_continuousAt.2 fun x ↦ (he x).continuousAt) he_inj
    (hW.mem_nhds (hCU ⟨mem_of_mem_nhds hC, hZU hz⟩)) (fun x ↦ (hXs x).continuousOn)
    (fun x ↦ (hXt x).continuousOn) (hU.mem_nhds (hZU hz))
    ((hpφ.eventually hC).mono fun n hn y hy x ↦ hJt _ hn y hy x)
    (fun n ↦ (hu (φ n)).mdifferentiableOn (by simp)) (fun n ↦ hfl (φ n)) (fun n ↦ hint (φ n))

end TauCeti.SmoothTwoForm.IsNondegenerate

end
