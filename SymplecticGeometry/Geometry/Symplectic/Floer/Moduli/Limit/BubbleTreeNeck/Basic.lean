/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Compactness.UniformData
public import SymplecticGeometry.Geometry.Symplectic.Floer.Rescaling.Tree.ConvergentRoot
public import SymplecticGeometry.Geometry.Symplectic.Floer.Rescaling.Tree.PairCondition
import TauCeti.Analysis.Complex.EquivRealProd
import TauCeti.Analysis.Normed.Module.Ball.Rescale.Basic
import TauCeti.Geometry.Symplectic.Floer.Compactness.EnergyDensity
import TauCeti.Geometry.Symplectic.Floer.Manifold
import TauCeti.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Integral.ShrinkingAffineImage
import TauCeti.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence
import SymplecticGeometry.Analysis.Complex.EquivRealProd
import SymplecticGeometry.Geometry.Symplectic.Floer.Rescaling.Tree.Gap
import SymplecticGeometry.MeasureTheory.Integral.Bochner.UniformLimit
import SymplecticGeometry.MeasureTheory.Integral.ConcentrationAnnulus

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

In the namespace `SymplecticGeometry`:

* `exists_pos_neck_of_annulus`: the bounds `annulus` and `inner` about centres `σₙ`, with the
  annuli in sets `Ωₙ`, give some `ρ > 0` for which they hold at the inner scale `8 κₙ ε''ₙ`, with
  the threshold `δ₀`.

In the namespace `TauCeti.SmoothTwoForm`:

* `IsBubbleLevel.eventually_mul_pos`: the composed scales `εₙ ε'ₙ` of a level are eventually
  positive when its root scales `εₙ` are;
* `IsBubbleLevel.eventually_setIntegral_annulus_lt_of_tendsto`: for every `η > 0` and small
  `r > 0`, the outer collars `r κₙ / 2 ≤ |w - σₙ| ≤ 3 r κₙ / 2` eventually carry less than `η`;
* `IsBubbleLevel.eventually_setIntegral_annulus_lt_of_isBubbleLevel`: if the mass `m' z` exceeds
  the energy `a''` of the unit disc of the child level by at most `η < δ`, then for small `ρ > 0`
  the annulus `2 κₙ ε''ₙ ≤ |w - σₙ| ≤ 2 ρ κₙ` eventually carries less than `δ`;
* `IsBubbleLevel.eventually_setIntegral_annulus_lt_of_tendsto_setIntegral_ball`: the first two
  bounds for a level of the rescalings at the centres `0` and the scales `1`, whose parent is the
  sequence `uₙ` itself, when the energies of the `uₙ` over small balls about its root point
  converge to a mass plus the integral of a function integrable there;
* `IsBubbleLevel.eventually_setIntegral_annulus_lt_atTop`: if the energy densities of the
  rescaled maps converge locally uniformly off `Z` to the area density of `v`, then for every
  `η > 0` and large `R`, the inner collars `R κₙ / 2 ≤ |w - (sₙ + εₙ s'ₙ)| ≤ 3 R κₙ / 2`
  eventually carry less than `η`;
* `IsBubbleLevel.tendstoLocallyUniformlyOn_floerEnergyDensity_of_tendsto`: for a level of data
  `K_{pₙ}` with parameters `pₙ → p₀`, whose composed centres converge and whose composed scales
  tend to `0`, of maps that are differentiable only on a neighbourhood of the limit centre, the
  energy densities of the rescaled maps converge off `Z` as the third bound asks;
  `IsBubbleLevel.eventually_setIntegral_annulus_lt_atTop_of_tendsto` is the third bound for such
  a level;
* `IsSmallNeck`: the three neck bounds above, with threshold `δ` for the annulus, between a level
  and every child level at one of its bubbling points;
  `IsBubbleLevel.isSmallNeck_of_tendstoLocallyUniformlyOn` proves them from the hypotheses of the
  three bounds; `IsSmallNeck.exists_pos_neck_of_isConvergentRoot` writes the bounds for the
  child scale `8 κₙ ε''ₙ` at a level whose root is an `IsConvergentRoot`, with a neck radius `ρ`
  small enough for the annulus bound;
  `IsBubbleLevel.eventually_forall_mem_of_isConvergentRoot`: at such a level, the discs
  `|w - σₙ| ≤ 2 ρ κₙ` eventually lie in each neighbourhood of the limit point, for every `ρ`,
  since `κₙ → 0` and `σₙ → c₀`;
* `IsBubbleTreeNeck`: a bubble tree (`TauCeti.SmoothTwoForm.IsBubbleTree`) with these bounds at
  every level and every bubbling point, the instance of `TauCeti.SmoothTwoForm.IsBubbleTreeWith`
  for `IsSmallNeck`; `IsBubbleTreeWith.isBubbleTree` forgets the bounds;
* `IsBubbleRootProperty`: for a property `P` of the roots of rescalings, the hypotheses at the
  levels whose root has `P` that the tree theorems share: `P` passes from a level to its
  children, and the integrability and convergence hypotheses of the bounds above hold;
* `IsNegligibleNeck`: the energy of the neck between a root and every level at it that keeps its
  mass vanishes; `IsNeckRootProperty` extends `IsBubbleRootProperty` by asking it at the roots of
  the children of every level whose root has `P`, as
  `IsBubbleTree.exists_eq_sum_integral_of_tendsto`
  (`SymplecticGeometry/Geometry/Symplectic/Floer/Moduli/Limit/BubbleTreeEnergy.lean`) needs;
* `IsBubbleTree.isBubbleTreeNeck_of_imp`: a bubble tree with mass gap `η < δ` is an
  `IsBubbleTreeNeck`, if the integrability and convergence hypotheses of the bounds above hold at
  every level of the data whose root has a property `P` that the root of the tree has and that
  passes from a level to its children (`IsBubbleRootProperty`). The proof is
  `IsBubbleTree.isBubbleTreeWith_of_imp`, in
  which the unit condition of a child tree is the mass gap that the annulus bound needs, with
  `IsBubbleRootProperty.isSmallNeck` at each level;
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
  every gap `η` with `0 < η ≤ η₁` and `η < δ`, every subsequence has a further subsequence that
  carries, at every point of the finite set `Z` of bubbling points, a bubble tree with mass gap `η`
  and neck energy below `δ`.

The first two bounds are the scaled bounds
`MeasureTheory.eventually_setIntegral_annulus_lt_of_tendsto_setIntegral_ball` and
`MeasureTheory.eventually_setIntegral_annulus_lt_of_setIntegral_ball_eq`
(`SymplecticGeometry/MeasureTheory/Integral/ConcentrationAnnulus.lean`), at the centres
`sₙ + εₙ s'ₙ` and the scales `κₙ`.

## Proof

The first two bounds come from the concentration of the mass `m' z` at `z`
(`TauCeti.SmoothTwoForm.IsBubbleLevel.tendsto_setIntegral_ball_sdiff`), on balls of `ℝ × ℝ` about
the centres `cₙ = sₙ + εₙ s'ₙ + κₙ z`, and from the integrability of the area density of the map
`v` of the level, by the scaled bounds above.

The balls of `ℝ × ℝ` are those of its sup norm, while the annuli are taken for the norm of `ℂ`,
which lies between the sup norm and twice it.
This is why the inner radius of the second annulus is `2 κₙ ε''ₙ`: an annulus of `ℂ` with inner
radius `κₙ ε''ₙ` meets the corners of the square `ball σₙ (κₙ ε''ₙ)`, which carries the energy
`a''`. Tau Ceti's neck theorems then apply with the child scale `8 κₙ ε''ₙ`.

For the third bound, the inner collar is the image of the annulus
`Complex.closedAnnulus (R / 2) (3 * R / 2)` under
`ζ ↦ sₙ + εₙ s'ₙ + κₙ ζ` (`Complex.preimage_equivRealProdCLM_symm_setOf_le_norm_sub_le_eq_image`),
so by the change of variables `TauCeti.SmoothTwoForm.setIntegral_floerEnergyDensity_rescale` its
energy is that of the rescaled map over this annulus. For large `R` the annulus is a compact set
that avoids `Z`, so the integrals of the rescaled densities over it converge to the area of `v`
over the annulus (`TendstoLocallyUniformlyOn.tendsto_setIntegral_of_subset_isCompact`).
That area is at most the integral of the absolute value of the area density of `v` outside the
ball of radius `R / 4`, which tends to `0` as `R → ∞` since the density is integrable
(`TauCeti.tendsto_setIntegral_compl_ball`). For data with converging parameters, Tau Ceti's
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
nonnegative for tame structures by Tau Ceti's `TauCeti.SmoothTwoForm.floerEnergyDensity_nonneg`
(`eventually_integrableOn_floerEnergyDensity_ball_add_smul_and_ae_nonneg`, through
`eventually_integrableOn_floerEnergyDensity_and_ae_nonneg_of_subset`). When the scales `κₙ`
only converge, to some `κ₀`, the balls of radius `κₙ r` about `cₙ` lie eventually in `U` for all
small `r > 0`, by Tau Ceti's `TauCeti.exists_mem_Ioc_eventually_ball_mul_subset_ball`; where
`κₙ ≤ 0` these balls are empty
(`eventually_eventually_integrableOn_floerEnergyDensity_ball_mul_and_ae_nonneg`).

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
  setIntegral_preimage_equivRealProdCLM_symm)

open SymplecticGeometry (IsConvergentRoot)

namespace SymplecticGeometry

/-- **The bounds of a neck about given centres, read at eight times the inner scale.** Let `gₙ`
be functions on `ℝ × ℝ`, such as the energy densities of maps `uₙ`, let `σₙ` be centres, `κₙ`
outer scales and `ε''ₙ` ratios, let `Ωₙ` be sets and let `δ ≤ δ₀`. Read the annuli of `ℂ` about
`σₙ`, and the integrals of `gₙ` over them, in the complex coordinate `w`. Suppose that for small
`ρ > 0` the annuli `2 κₙ ε''ₙ ≤ |w - σₙ| ≤ 2 ρ κₙ` eventually lie in `Ωₙ` and carry less than
`δ`, and that the inner collars `R κₙ ε''ₙ / 2 ≤ |w - σₙ| ≤ 3 R κₙ ε''ₙ / 2` (for large `R`)
eventually carry arbitrarily little. Then there is `ρ > 0` such that, for the inner scale
`8 κₙ ε''ₙ`, the annulus `8 κₙ ε''ₙ / 4 ≤ |w - σₙ| ≤ 2 ρ κₙ` eventually lies in `Ωₙ` and carries
less than `δ₀`, and the inner collars at the radii `R (8 κₙ ε''ₙ)` eventually carry arbitrarily
little. -/
theorem exists_pos_neck_of_annulus {g : ℕ → ℝ × ℝ → ℝ} {Ω : ℕ → Set (ℝ × ℝ)}
    {σ : ℕ → ℝ × ℝ} {κ ε'' : ℕ → ℝ} {δ δ₀ : ℝ} (hδ : δ ≤ δ₀)
    (hsub : ∀ᶠ ρ in 𝓝[>] 0, ∀ᶠ n in atTop,
      ∀ w ∈ {w : ℂ | 2 * (κ n * ε'' n) ≤ ‖w - equivRealProdCLM.symm (σ n)‖ ∧
          ‖w - equivRealProdCLM.symm (σ n)‖ ≤ 2 * (ρ * κ n)}, equivRealProdCLM w ∈ Ω n)
    (hann : ∀ᶠ ρ in 𝓝[>] 0, ∀ᶠ n in atTop,
      ∫ w in {w : ℂ | 2 * (κ n * ε'' n) ≤ ‖w - equivRealProdCLM.symm (σ n)‖ ∧
          ‖w - equivRealProdCLM.symm (σ n)‖ ≤ 2 * (ρ * κ n)}, g n (equivRealProdCLM w) < δ)
    (hin : ∀ η > 0, ∀ᶠ R in atTop, ∀ᶠ n in atTop,
      ∫ w in {w : ℂ | R * (κ n * ε'' n) / 2 ≤ ‖w - equivRealProdCLM.symm (σ n)‖ ∧
          ‖w - equivRealProdCLM.symm (σ n)‖ ≤ 3 * (R * (κ n * ε'' n)) / 2},
        g n (equivRealProdCLM w) < η) :
    ∃ ρ > 0,
      (∀ᶠ n in atTop, ∀ w ∈ {w : ℂ | 8 * (κ n * ε'' n) / 4 ≤
          ‖w - equivRealProdCLM.symm (σ n)‖ ∧ ‖w - equivRealProdCLM.symm (σ n)‖ ≤ 2 * (ρ * κ n)},
        equivRealProdCLM w ∈ Ω n) ∧
      (∀ᶠ n in atTop, ∫ w in {w : ℂ | 8 * (κ n * ε'' n) / 4 ≤
          ‖w - equivRealProdCLM.symm (σ n)‖ ∧ ‖w - equivRealProdCLM.symm (σ n)‖ ≤ 2 * (ρ * κ n)},
        g n (equivRealProdCLM w) < δ₀) ∧
      (∀ η > 0, ∀ᶠ R in atTop, ∀ᶠ n in atTop,
        ∫ w in {w : ℂ | R * (8 * (κ n * ε'' n)) / 2 ≤ ‖w - equivRealProdCLM.symm (σ n)‖ ∧
            ‖w - equivRealProdCLM.symm (σ n)‖ ≤ 3 * (R * (8 * (κ n * ε'' n))) / 2},
          g n (equivRealProdCLM w) < η) := by
  obtain ⟨ρ, ⟨hρs, hρa⟩, hρ⟩ := ((hsub.and hann).and self_mem_nhdsWithin).exists
  refine ⟨ρ, hρ, ?_, ?_, fun η hη ↦ ?_⟩
  · filter_upwards [hρs] with n hn
    rwa [show 8 * (κ n * ε'' n) / 4 = 2 * (κ n * ε'' n) by ring]
  · filter_upwards [hρa] with n hn
    rw [show 8 * (κ n * ε'' n) / 4 = 2 * (κ n * ε'' n) by ring]
    exact hn.trans_le hδ
  · -- The inner collars at `R` for the scale `8 κₙ ε''ₙ` are those of `hin` at `8 R`.
    filter_upwards [(tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 8)).eventually
      (hin η hη)] with R hR
    simpa only [fun x : ℝ ↦ show R * (8 * x) = 8 * R * x by ring, id] using hR

end SymplecticGeometry

namespace TauCeti.SmoothTwoForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (⊤ : ℕ∞) M] {F : Type*} [NormedAddCommGroup F]
  {ω : SmoothTwoForm I M} {J₀ : SmoothAlmostComplexStructure I M} {Ks Kt : ℕ → ℝ × ℝ → M → ℝ}
  {e : M → F} {u : ℕ → ℝ × ℝ → M} {s s' : ℕ → ℝ × ℝ} {ε ε' : ℕ → ℝ} {w₀ : ℝ × ℝ}
  {Z : Finset (ℝ × ℝ)} {v : ℝ × ℝ → M} {q : M} {m' : ℝ × ℝ → ℝ} {a : ℝ}

/-- The composed scales `εₙ ε'ₙ` of a level are eventually positive when its root scales `εₙ`
are, since `ε'ₙ → 0⁺` (the field `tendsto_scale` of `TauCeti.SmoothTwoForm.IsBubbleLevel`). -/
theorem IsBubbleLevel.eventually_mul_pos
    (h : IsBubbleLevel ω Ks Kt J₀ e u s ε w₀ ε' s' Z v q m' a) (hε : ∀ᶠ n in atTop, 0 < ε n) :
    ∀ᶠ n in atTop, 0 < ε n * ε' n := by
  filter_upwards [hε, h.tendsto_scale self_mem_nhdsWithin] with n h₁ h₂ using mul_pos h₁ h₂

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
        ω.floerEnergyDensity (Ks n) (Kt n) (u n) (equivRealProdCLM w) < η :=
  eventually_setIntegral_annulus_lt_of_tendsto_setIntegral_ball
    (c := fun n ↦ s n + ε n • s' n) (κ := fun n ↦ ε n * ε' n) hκ
    (h.integrable.integrableAtFilter _) (h.tendsto_setIntegral_ball_sdiff hz) hloc hs''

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
        ω.floerEnergyDensity (Ks n) (Kt n) (u n) (equivRealProdCLM w) < δ :=
  eventually_setIntegral_annulus_lt_of_setIntegral_ball_eq
    (c := fun n ↦ s n + ε n • s' n) (κ := fun n ↦ ε n * ε' n) hκ
    (h.integrable.integrableAtFilter _) (h.tendsto_setIntegral_ball_sdiff hz) hloc
    hc.tendsto_center (tendsto_nhds_of_tendsto_nhdsWithin hc.tendsto_scale)
    hc.eventually_setIntegral_ball_eq hmη hηδ

/-- **The outer collars and the annulus at a root level.** Let
`IsBubbleLevel … u (fun _ ↦ 0) (fun _ ↦ 1) w₀ ε' s' Z v q m' a` be a level of the rescalings of the
`uₙ` at the centres `0` and the scales `1`, such as the root level of a bubble tree whose parent
is the sequence `uₙ` itself rather than a level. Suppose that the energies of the `uₙ` over small
balls about `w₀` converge to `m` plus the integral over the punctured ball of a function `f`
integrable near `w₀`, and that on small balls about `w₀` the energy densities of the `uₙ` are
eventually integrable and almost everywhere nonnegative. Then, for annuli of `ℂ` about `s'ₙ`:

* for every `η > 0` and small `r > 0`, the outer collars `r / 2 ≤ |w - s'ₙ| ≤ 3 r / 2` eventually
  carry energy less than `η`;
* if `m ≤ a + η` and `η < δ`, then for small `ρ > 0` the annuli `2 ε'ₙ ≤ |w - s'ₙ| ≤ 2 ρ`
  eventually carry energy less than `δ`.

These are `IsBubbleLevel.eventually_setIntegral_annulus_lt_of_tendsto` and
`IsBubbleLevel.eventually_setIntegral_annulus_lt_of_isBubbleLevel` for the identity rescaling in
place of a parent level, with the mass at `w₀` given by the hypothesis on `f` in place of the
concentration of the mass of a level. -/
theorem IsBubbleLevel.eventually_setIntegral_annulus_lt_of_tendsto_setIntegral_ball
    (hc : IsBubbleLevel ω Ks Kt J₀ e u (fun _ ↦ 0) (fun _ ↦ 1) w₀ ε' s' Z v q m' a)
    {f : ℝ × ℝ → ℝ} {m : ℝ} (hf : IntegrableAtFilter f (𝓝 w₀))
    (hm : ∀ᶠ r in 𝓝[>] 0, Tendsto (fun n ↦ ∫ y in ball w₀ r,
      ω.floerEnergyDensity (Ks n) (Kt n) (u n) y) atTop (𝓝 (m + ∫ y in ball w₀ r \ {w₀}, f y)))
    (hloc : ∀ᶠ r in 𝓝[>] 0, ∀ᶠ n in atTop,
      IntegrableOn (ω.floerEnergyDensity (Ks n) (Kt n) (u n)) (ball w₀ r) ∧
      0 ≤ᵐ[volume.restrict (ball w₀ r)] ω.floerEnergyDensity (Ks n) (Kt n) (u n)) :
    (∀ η > 0, ∀ᶠ r in 𝓝[>] 0, ∀ᶠ n in atTop,
      ∫ w in {w : ℂ | r / 2 ≤ ‖w - equivRealProdCLM.symm (s' n)‖ ∧
          ‖w - equivRealProdCLM.symm (s' n)‖ ≤ 3 * r / 2},
        ω.floerEnergyDensity (Ks n) (Kt n) (u n) (equivRealProdCLM w) < η) ∧
    (∀ ⦃η δ : ℝ⦄, m ≤ a + η → η < δ → ∀ᶠ ρ in 𝓝[>] 0, ∀ᶠ n in atTop,
      ∫ w in {w : ℂ | 2 * ε' n ≤ ‖w - equivRealProdCLM.symm (s' n)‖ ∧
          ‖w - equivRealProdCLM.symm (s' n)‖ ≤ 2 * ρ},
        ω.floerEnergyDensity (Ks n) (Kt n) (u n) (equivRealProdCLM w) < δ) := by
  -- The general bounds at the centres `0` and the scales `1`, with `0 + 1 • w₀` and `1 * r`
  -- simplified.
  have h1 : ∀ᶠ _n : ℕ in atTop, (0 : ℝ) < 1 := .of_forall fun _ ↦ one_pos
  have hout := MeasureTheory.eventually_setIntegral_annulus_lt_of_tendsto_setIntegral_ball
    (g := fun n ↦ ω.floerEnergyDensity (Ks n) (Kt n) (u n)) (f := f) (z := w₀) (m := m)
    (c := fun _ ↦ 0) (κ := fun _ ↦ 1)
  have hann := eventually_setIntegral_annulus_lt_of_setIntegral_ball_eq
    (g := fun n ↦ ω.floerEnergyDensity (Ks n) (Kt n) (u n)) (f := f) (z := w₀) (m := m)
    (c := fun _ ↦ 0) (κ := fun _ ↦ 1)
  simp only [zero_add, one_smul, one_mul, mul_one] at hout hann
  exact ⟨hout h1 hf hm hloc hc.tendsto_center,
    fun η δ hmη hηδ ↦ hann h1 hf hm hloc hc.tendsto_center
      (tendsto_nhds_of_tendsto_nhdsWithin hc.tendsto_scale)
      (by simpa only [zero_add, one_smul, one_mul] using hc.eventually_setIntegral_ball_eq) hmη hηδ⟩

/-- **The inner collars of a level.** Let `IsBubbleLevel … u s ε w₀ ε' s' Z v q m' a` be a level
with eventually positive composed scales `κₙ = εₙ ε'ₙ` and composed centres `σₙ = sₙ + εₙ s'ₙ`.
Suppose that, for large `R`, the energy densities of the `uₙ` are eventually integrable on the
balls of radius `R κₙ` about `σₙ`, and that off the bubbling points `Z` the energy densities of
the rescaled maps `w ↦ uₙ(σₙ + κₙ w)`, for the rescaled data `κₙ K(σₙ + κₙ w)`, converge locally
uniformly to the area density of `v`. Then for every `η > 0` and large `R`, the energy of `uₙ` over
the annulus `R κₙ / 2 ≤ |w - σₙ| ≤ 3 R κₙ / 2` of `ℂ` about `σₙ` is eventually less than `η`.

Since `R ↦ c R` tends to infinity for `c > 0`, the same holds for the annuli
`R (c κₙ) / 2 ≤ |w - σₙ| ≤ 3 R (c κₙ) / 2`, such as at the scales `c κₙ` with `c = 8`.
`IsBubbleLevel.tendstoLocallyUniformlyOn_floerEnergyDensity_of_tendsto` derives the hypothesis on
the energy densities from the `C¹` convergence of the level, for data with converging parameters
and a level whose composed centres converge and whose composed scales tend to `0`. -/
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
  -- The annulus is compact and lies off `Z`.
  have hAc : IsCompact (A R) :=
    equivRealProdCLM.symm.toHomeomorph.isCompact_preimage.2 (Complex.isCompact_closedAnnulus _ _)
  have hAZ : A R ⊆ (↑Z)ᶜ := fun y hy hyZ ↦ (hRZ y hyZ).not_ge (Complex.mem_closedAnnulus.1 hy).1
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
  -- So the integrals of the rescaled densities over the annulus converge.
  have hlim := hdens.tendsto_setIntegral_of_subset_isCompact hAZ hAc subset_rfl
    hAc.measure_lt_top.ne h.integrable.integrableOn.aestronglyMeasurable hint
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

/-- **The energy densities of a level whose centres converge, for solutions on an open set.** Let
`IsBubbleLevel … u s ε w₀ ε' s' Z v q m' a` be a level of data `K_{s,pₙ}`, `K_{t,pₙ}` at
parameters `pₙ → p₀`, whose composed centres `cₙ = sₙ + εₙ s'ₙ` tend to `c₀` and whose composed
scales `κₙ = εₙ ε'ₙ` tend to `0`. Suppose that:

* the Hamiltonian vector fields of `K_s` and `K_t`, read in the chart at every point of a compact
  set `K ⊆ M`, are continuous on `W × (extChartAt I x).target`, where `W` is a neighbourhood of
  `(p₀, c₀)`;
* `e` is continuous and injective on `K`;
* for all large `n`, `uₙ` is differentiable and takes values in `K` on a neighbourhood `U` of
  `c₀`, and `v` takes values in `K` off `Z`.

Then off `Z`, the energy densities of the rescaled maps `w ↦ uₙ(cₙ + κₙ w)`, for the rescaled data
`κₙ K_{pₙ}(cₙ + κₙ w)`, converge locally uniformly to the area density of `v`. The rescaled
maps need only be differentiable where `cₙ + κₙ w ∈ U`, which eventually holds on every bounded
set. -/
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
    (hu : ∀ᶠ n in atTop, MDifferentiableOn 𝓘(ℝ, ℝ × ℝ) I (u n) U)
    (huK : ∀ᶠ n in atTop, MapsTo (u n) U K) (hvK : MapsTo v (↑Z)ᶜ K) :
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
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hev.and (hu.and huK))
  rw [← map_add_atTop_eq_nat N, TauCeti.tendstoLocallyUniformlyOn_map_iff]
  have hNt := tendsto_add_atTop_nat N
  have hmaps : ∀ n, MapsTo (fun w ↦ s (n + N) + ε (n + N) • s' (n + N) +
      (ε (n + N) * ε' (n + N)) • w) (ball (0 : ℝ × ℝ) R ∩ (↑Z)ᶜ) U := fun n _ hw ↦
    (hN (n + N) (Nat.le_add_left N n)).1 _ hw.1
  have hdens := tendstoLocallyUniformlyOn_floerEnergyDensity_of_mapsTo_parametric hK
    (fun x hx ↦ hX x hx (hXs x hx)) (fun x hx ↦ hX x hx (hXt x hx)) he he_inj (hS R) (hq.comp hNt)
    (fun z _ ↦ hW' z)
    (u := fun n w ↦ u (n + N) (s (n + N) + ε (n + N) • s' (n + N) + (ε (n + N) * ε' (n + N)) • w))
    (fun n ↦ (hN (n + N) (Nat.le_add_left N n)).2.1.comp
      ((by fun_prop : Differentiable ℝ fun w : ℝ × ℝ ↦
        s (n + N) + ε (n + N) • s' (n + N) + (ε (n + N) * ε' (n + N)) • w).mdifferentiable
        |>.mdifferentiableOn) (hmaps n))
    (fun n ↦ (hN (n + N) (Nat.le_add_left N n)).2.2.comp (hmaps n)) h.contMDiff.contMDiffOn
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
    (hu : ∀ᶠ n in atTop, MDifferentiableOn 𝓘(ℝ, ℝ × ℝ) I (u n) U)
    (huK : ∀ᶠ n in atTop, MapsTo (u n) U K) (hvK : MapsTo v (↑Z)ᶜ K) :
    ∀ η > 0, ∀ᶠ R in atTop, ∀ᶠ n in atTop,
      ∫ w in {w : ℂ |
          R * (ε n * ε' n) / 2 ≤ ‖w - equivRealProdCLM.symm (s n + ε n • s' n)‖ ∧
          ‖w - equivRealProdCLM.symm (s n + ε n • s' n)‖ ≤ 3 * (R * (ε n * ε' n)) / 2},
        ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n) (equivRealProdCLM w) < η :=
  h.eventually_setIntegral_annulus_lt_atTop hκ₀ hloc
    (h.tendstoLocallyUniformlyOn_floerEnergyDensity_of_tendsto hp hc hκ hK hW hXs hXt he he_inj hU
      hu huK hvK)

/-! ### The necks of a whole bubble tree -/

/-- **Small energy on the neck between a level and a child.** Let
`IsBubbleLevel … u s ε w₀ ε' s' Z v q m' a` be a level of a bubble tree with mass gap `η`, and `z`
one of its bubbling points. This records bounds on the energy of the neck between the level and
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

The bounds are required for every child level at `z`, not only for the top level of a child tree,
so that they apply to any pair of levels given explicitly. With the child scale `8 κₙ ε''ₙ`, and
`8 R` in place of `R` in `inner`, they have the form of the hypotheses of Tau Ceti's
`IsNondegenerate.exists_pos_forall_eventually_setIntegral_annulus_lt_of_floer_nested`. -/
structure IsSmallNeck (ω : SmoothTwoForm I M) (Ks Kt : ℕ → ℝ × ℝ → M → ℝ)
    (J₀ : SmoothAlmostComplexStructure I M) (e : M → F) (η δ : ℝ) (u : ℕ → ℝ × ℝ → M)
    (s : ℕ → ℝ × ℝ) (ε ε' : ℕ → ℝ) (s' : ℕ → ℝ × ℝ) (v : ℝ × ℝ → M) (m' : ℝ × ℝ → ℝ)
    (z : ℝ × ℝ) : Prop where
  /-- The outer collars of the neck eventually carry as little energy as asked. -/
  outer : ∀ ⦃ε'' : ℕ → ℝ⦄ ⦃s'' : ℕ → ℝ × ℝ⦄ ⦃Z'' : Finset (ℝ × ℝ)⦄
    ⦃v'' : ℝ × ℝ → M⦄ ⦃q'' : M⦄ ⦃m'' : ℝ × ℝ → ℝ⦄ ⦃a'' : ℝ⦄,
    IsBubbleLevel ω Ks Kt J₀ e u (fun n ↦ s n + ε n • s' n) (fun n ↦ ε n * ε' n) z ε'' s''
      Z'' v'' q'' m'' a'' →
    ∀ η' > 0, ∀ᶠ r in 𝓝[>] 0, ∀ᶠ n in atTop,
      ∫ w in {w : ℂ |
          r * (ε n * ε' n) / 2 ≤
            ‖w - equivRealProdCLM.symm (s n + ε n • s' n + (ε n * ε' n) • s'' n)‖ ∧
          ‖w - equivRealProdCLM.symm (s n + ε n • s' n + (ε n * ε' n) • s'' n)‖ ≤
            3 * (r * (ε n * ε' n)) / 2},
        ω.floerEnergyDensity (Ks n) (Kt n) (u n) (equivRealProdCLM w) < η'
  /-- The neck eventually carries energy less than `δ`, for a child level whose unit disc keeps
  the mass at `z` up to `η`. -/
  annulus : ∀ ⦃ε'' : ℕ → ℝ⦄ ⦃s'' : ℕ → ℝ × ℝ⦄ ⦃Z'' : Finset (ℝ × ℝ)⦄
    ⦃v'' : ℝ × ℝ → M⦄ ⦃q'' : M⦄ ⦃m'' : ℝ × ℝ → ℝ⦄ ⦃a'' : ℝ⦄,
    IsBubbleLevel ω Ks Kt J₀ e u (fun n ↦ s n + ε n • s' n) (fun n ↦ ε n * ε' n) z ε'' s''
      Z'' v'' q'' m'' a'' → m' z ≤ a'' + η →
    ∀ᶠ ρ in 𝓝[>] 0, ∀ᶠ n in atTop,
      ∫ w in {w : ℂ |
          2 * (ε n * ε' n * ε'' n) ≤
            ‖w - equivRealProdCLM.symm (s n + ε n • s' n + (ε n * ε' n) • s'' n)‖ ∧
          ‖w - equivRealProdCLM.symm (s n + ε n • s' n + (ε n * ε' n) • s'' n)‖ ≤
            2 * (ρ * (ε n * ε' n))},
        ω.floerEnergyDensity (Ks n) (Kt n) (u n) (equivRealProdCLM w) < δ
  /-- The inner collars of the neck eventually carry as little energy as asked. -/
  inner : ∀ ⦃ε'' : ℕ → ℝ⦄ ⦃s'' : ℕ → ℝ × ℝ⦄ ⦃Z'' : Finset (ℝ × ℝ)⦄
    ⦃v'' : ℝ × ℝ → M⦄ ⦃q'' : M⦄ ⦃m'' : ℝ × ℝ → ℝ⦄ ⦃a'' : ℝ⦄,
    IsBubbleLevel ω Ks Kt J₀ e u (fun n ↦ s n + ε n • s' n) (fun n ↦ ε n * ε' n) z ε'' s''
      Z'' v'' q'' m'' a'' →
    ∀ η' > 0, ∀ᶠ R in atTop, ∀ᶠ n in atTop,
      ∫ w in {w : ℂ |
          R * (ε n * ε' n * ε'' n) / 2 ≤
            ‖w - equivRealProdCLM.symm (s n + ε n • s' n + (ε n * ε' n) • s'' n)‖ ∧
          ‖w - equivRealProdCLM.symm (s n + ε n • s' n + (ε n * ε' n) • s'' n)‖ ≤
            3 * (R * (ε n * ε' n * ε'' n)) / 2},
        ω.floerEnergyDensity (Ks n) (Kt n) (u n) (equivRealProdCLM w) < η'

/-- **The necks below a level about one point lie near that point.** Let
`IsBubbleLevel … u s ε w₀ ε' s' Z v q m' a` be a level whose root is an `IsConvergentRoot` for
`c₀`, and take a child level at `z`, of centres `s''ₙ`. Write `κₙ = εₙ ε'ₙ` and
`σₙ = sₙ + εₙ s'ₙ + κₙ s''ₙ`. Then for every neighbourhood `U` of `c₀` and every `ρ`, eventually
every `w ∈ ℂ` with `|w - σₙ| ≤ 2 ρ κₙ` lies in `U`, read through `Complex.equivRealProdCLM`,
because `κₙ → 0` and `σₙ → c₀`. -/
theorem IsBubbleLevel.eventually_forall_mem_of_isConvergentRoot {c₀ z : ℝ × ℝ}
    {ε'' : ℕ → ℝ} {s'' : ℕ → ℝ × ℝ} {Z'' : Finset (ℝ × ℝ)} {v'' : ℝ × ℝ → M} {q'' : M}
    {m'' : ℝ × ℝ → ℝ} {a'' : ℝ} {U : Set (ℝ × ℝ)}
    (hlevel : IsBubbleLevel ω Ks Kt J₀ e u s ε w₀ ε' s' Z v q m' a)
    (hP : IsConvergentRoot c₀ s ε w₀)
    (hc : IsBubbleLevel ω Ks Kt J₀ e u (fun n ↦ s n + ε n • s' n) (fun n ↦ ε n * ε' n) z ε''
      s'' Z'' v'' q'' m'' a'')
    (hU : U ∈ 𝓝 c₀) (ρ : ℝ) :
    ∀ᶠ n in atTop, ∀ w : ℂ,
      ‖w - equivRealProdCLM.symm (s n + ε n • s' n + (ε n * ε' n) • s'' n)‖ ≤
        2 * (ρ * (ε n * ε' n)) → equivRealProdCLM w ∈ U :=
  Complex.eventually_forall_norm_sub_le_mem
    (hc.tendsto_mul_scale_and_tendsto_add_smul (hlevel.isConvergentRoot hP z)).2
    (by simpa using ((tendsto_nhds_of_tendsto_nhdsWithin
      (hlevel.tendsto_mul_scale_and_tendsto_add_smul hP).1).const_mul ρ).const_mul 2) hU

/-- **The bounds of `IsSmallNeck` for eight times the child scale.** Let
`IsBubbleLevel … u s ε w₀ ε' s' Z v q m' a` be a level whose root is an `IsConvergentRoot` for
`c₀`, with the bounds of `IsSmallNeck` at `z` for threshold `δ`, and let a child level at `z`, of
scales `ε''ₙ`, centres `s''ₙ` and unit-disc energy `a''`, have `m' z ≤ a'' + η`. Write
`κₙ = εₙ ε'ₙ` and `σₙ = sₙ + εₙ s'ₙ + κₙ s''ₙ`. Then there is `ρ > 0` such that the annuli
`8 κₙ ε''ₙ / 4 ≤ |w - σₙ| ≤ 2 ρ κₙ` of `ℂ`, read through `Complex.equivRealProdCLM`, eventually
lie in each neighbourhood of `c₀` and eventually carry energy less than `δ`, and such that for
every `η' > 0` and all large `R` the collars `R (8 κₙ ε''ₙ) / 2 ≤ |w - σₙ| ≤ 3 R (8 κₙ ε''ₙ) / 2`
eventually carry energy less than `η'`. The two energy bounds are the bounds `annulus` and
`inner` written for the child scale `8 κₙ ε''ₙ` (`SymplecticGeometry.exists_pos_neck_of_annulus`),
and only the first of them constrains `ρ`: the annuli of every radius lie in each neighbourhood
of `c₀` (`IsBubbleLevel.eventually_forall_mem_of_isConvergentRoot`). -/
theorem IsSmallNeck.exists_pos_neck_of_isConvergentRoot {η δ : ℝ} {c₀ z : ℝ × ℝ}
    {ε'' : ℕ → ℝ} {s'' : ℕ → ℝ × ℝ} {Z'' : Finset (ℝ × ℝ)} {v'' : ℝ × ℝ → M} {q'' : M}
    {m'' : ℝ × ℝ → ℝ} {a'' : ℝ}
    (hneck : IsSmallNeck ω Ks Kt J₀ e η δ u s ε ε' s' v m' z)
    (hlevel : IsBubbleLevel ω Ks Kt J₀ e u s ε w₀ ε' s' Z v q m' a)
    (hP : IsConvergentRoot c₀ s ε w₀)
    (hc : IsBubbleLevel ω Ks Kt J₀ e u (fun n ↦ s n + ε n • s' n) (fun n ↦ ε n * ε' n) z ε''
      s'' Z'' v'' q'' m'' a'')
    (hmη : m' z ≤ a'' + η) :
    ∃ ρ > 0,
      (∀ U ∈ 𝓝 c₀, ∀ᶠ n in atTop, ∀ w ∈ {w : ℂ | 8 * (ε n * ε' n * ε'' n) / 4 ≤
          ‖w - equivRealProdCLM.symm (s n + ε n • s' n + (ε n * ε' n) • s'' n)‖ ∧
          ‖w - equivRealProdCLM.symm (s n + ε n • s' n + (ε n * ε' n) • s'' n)‖ ≤
            2 * (ρ * (ε n * ε' n))}, equivRealProdCLM w ∈ U) ∧
      (∀ᶠ n in atTop, ∫ w in {w : ℂ | 8 * (ε n * ε' n * ε'' n) / 4 ≤
          ‖w - equivRealProdCLM.symm (s n + ε n • s' n + (ε n * ε' n) • s'' n)‖ ∧
          ‖w - equivRealProdCLM.symm (s n + ε n • s' n + (ε n * ε' n) • s'' n)‖ ≤
            2 * (ρ * (ε n * ε' n))},
        ω.floerEnergyDensity (Ks n) (Kt n) (u n) (equivRealProdCLM w) < δ) ∧
      (∀ η' > 0, ∀ᶠ R in atTop, ∀ᶠ n in atTop,
        ∫ w in {w : ℂ | R * (8 * (ε n * ε' n * ε'' n)) / 2 ≤
          ‖w - equivRealProdCLM.symm (s n + ε n • s' n + (ε n * ε' n) • s'' n)‖ ∧
          ‖w - equivRealProdCLM.symm (s n + ε n • s' n + (ε n * ε' n) • s'' n)‖ ≤
            3 * (R * (8 * (ε n * ε' n * ε'' n))) / 2},
          ω.floerEnergyDensity (Ks n) (Kt n) (u n) (equivRealProdCLM w) < η') := by
  obtain ⟨ρ, hρ, -, hE, hin⟩ := SymplecticGeometry.exists_pos_neck_of_annulus (Ω := fun _ ↦ univ)
    le_rfl (.of_forall fun _ ↦ .of_forall fun _ _ _ ↦ mem_univ _) (hneck.annulus hc hmη)
    (hneck.inner hc)
  exact ⟨ρ, hρ, fun U hU ↦ (hlevel.eventually_forall_mem_of_isConvergentRoot hP hc hU ρ).mono
    fun _ hn w hw ↦ hn w hw.2, hE, hin⟩

/-- **A bubble tree with neck energy below `δ`.** A bubble tree with mass gap `η`
(`TauCeti.SmoothTwoForm.IsBubbleTree`) with the neck bounds of `IsSmallNeck`, with threshold `δ`
for the annulus, at every level and every bubbling point `z` of it
(`TauCeti.SmoothTwoForm.IsBubbleTreeWith`). At the pairs of the tree, the condition
`m' z ≤ a'' + η` of the annulus bound is the unit condition of the child tree.
`IsBubbleTreeWith.isBubbleTree` forgets the bounds, and `IsBubbleTree.isBubbleTreeNeck_of_imp`
proves them from hypotheses on the levels. -/
abbrev IsBubbleTreeNeck (ω : SmoothTwoForm I M) (Ks Kt : ℕ → ℝ × ℝ → M → ℝ)
    (J₀ : SmoothAlmostComplexStructure I M) (e : M → F) (η δ : ℝ) (u : ℕ → ℝ × ℝ → M) :
    (ℕ → ℝ × ℝ) → (ℕ → ℝ) → ℝ × ℝ → ℝ → Prop :=
  IsBubbleTreeWith ω Ks Kt J₀ e η u (IsSmallNeck ω Ks Kt J₀ e η δ u)

/-- **Small energy on the neck between a level and its children at a point.** Let `z ∈ Z` be a
bubbling point of a level `IsBubbleLevel … u s ε w₀ ε' s' Z v q m' a`, with eventually positive
composed scales `κₙ = εₙ ε'ₙ` and composed centres `cₙ = sₙ + εₙ s'ₙ`, and let `η < δ`. Suppose
that, for small `r > 0`, the energy densities of the `uₙ` are eventually integrable and almost
everywhere nonnegative on the balls of radius `κₙ r` about `cₙ + κₙ z`. Suppose also that every
child level at `z`, of scales `ε''ₙ` and centres `s''ₙ`, has eventually positive composed scales
`κₙ ε''ₙ`, that for large `R` the energy densities are eventually integrable on the balls of
radius `κₙ ε''ₙ R` about `cₙ + κₙ s''ₙ`, and that off its bubbling points `Z''` the energy
densities of its rescaled maps converge locally uniformly to the area density of its map `v''`.
Then the neck between the level and its children at `z` has the bounds of `IsSmallNeck`, with
threshold `δ`. -/
theorem IsBubbleLevel.isSmallNeck_of_tendstoLocallyUniformlyOn {η δ : ℝ}
    (h : IsBubbleLevel ω Ks Kt J₀ e u s ε w₀ ε' s' Z v q m' a) {z : ℝ × ℝ} (hz : z ∈ Z)
    (hκ : ∀ᶠ n in atTop, 0 < ε n * ε' n) (hηδ : η < δ)
    (hloc : ∀ᶠ r in 𝓝[>] 0, ∀ᶠ n in atTop,
      IntegrableOn (ω.floerEnergyDensity (Ks n) (Kt n) (u n))
        (ball (s n + ε n • s' n + (ε n * ε' n) • z) (ε n * ε' n * r)) ∧
      0 ≤ᵐ[volume.restrict (ball (s n + ε n • s' n + (ε n * ε' n) • z) (ε n * ε' n * r))]
        ω.floerEnergyDensity (Ks n) (Kt n) (u n))
    (hchild : ∀ ⦃ε'' : ℕ → ℝ⦄ ⦃s'' : ℕ → ℝ × ℝ⦄ ⦃Z'' : Finset (ℝ × ℝ)⦄
      ⦃v'' : ℝ × ℝ → M⦄ ⦃q'' : M⦄ ⦃m'' : ℝ × ℝ → ℝ⦄ ⦃a'' : ℝ⦄,
      IsBubbleLevel ω Ks Kt J₀ e u (fun n ↦ s n + ε n • s' n) (fun n ↦ ε n * ε' n) z ε'' s''
        Z'' v'' q'' m'' a'' →
      (∀ᶠ n in atTop, 0 < ε n * ε' n * ε'' n) ∧
      (∀ᶠ R in atTop, ∀ᶠ n in atTop,
        IntegrableOn (ω.floerEnergyDensity (Ks n) (Kt n) (u n))
          (ball (s n + ε n • s' n + (ε n * ε' n) • s'' n) (ε n * ε' n * ε'' n * R))) ∧
      TendstoLocallyUniformlyOn
        (fun n ↦ ω.floerEnergyDensity
          (fun w x ↦ (ε n * ε' n * ε'' n) *
            Ks n (s n + ε n • s' n + (ε n * ε' n) • s'' n + (ε n * ε' n * ε'' n) • w) x)
          (fun w x ↦ (ε n * ε' n * ε'' n) *
            Kt n (s n + ε n • s' n + (ε n * ε' n) • s'' n + (ε n * ε' n * ε'' n) • w) x)
          (fun w ↦ u n (s n + ε n • s' n + (ε n * ε' n) • s'' n + (ε n * ε' n * ε'' n) • w)))
        (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v'') atTop (↑Z'')ᶜ) :
    IsSmallNeck ω Ks Kt J₀ e η δ u s ε ε' s' v m' z where
  outer _ _ _ _ _ _ _ hc :=
    h.eventually_setIntegral_annulus_lt_of_tendsto hz hκ hc.tendsto_center hloc
  annulus _ _ _ _ _ _ _ hc hmη :=
    h.eventually_setIntegral_annulus_lt_of_isBubbleLevel hz hκ hc hmη hηδ hloc
  inner _ _ _ _ _ _ _ hc :=
    hc.eventually_setIntegral_annulus_lt_atTop (hchild hc).1 (hchild hc).2.1 (hchild hc).2.2

/-- **Hypotheses at the levels of a bubble tree, for a property of the roots.** Let `P` be a
property of the roots `(sₙ, εₙ, w₀)` of rescalings `w ↦ uₙ(sₙ + εₙ w)` at `w₀`. This records
that the scales of every root with `P` are eventually positive, and that every level
`IsBubbleLevel … u s ε w₀ ε' s' Z v q m' a` of the data whose root has `P` satisfies, with
composed scales `κₙ = εₙ ε'ₙ` and composed centres `cₙ = sₙ + εₙ s'ₙ`:

* `child`: the root `(cₙ, κₙ, z)` of the child at every `z ∈ Z` has `P`;
* `loc`: at every `z ∈ Z`, for small `r > 0`, the energy densities of the `uₙ` are eventually
  integrable and almost everywhere nonnegative on the balls of radius `κₙ r` about `cₙ + κₙ z`;
* `dens`: off `Z`, the energy densities of the rescaled maps `w ↦ uₙ(cₙ + κₙ w)`, for the rescaled
  data `κₙ K(cₙ + κₙ w)`, converge locally uniformly to the area density of the map `v` of the
  level.

The composed scales of such a level are then eventually positive
(`IsBubbleLevel.eventually_mul_pos`). These are the hypotheses that the tree theorems
`IsBubbleTree.isBubbleTreeNeck_of_imp` and `IsBubbleTree.exists_eq_sum_integral_of_tendsto` ask
at every level, by an induction on the tree in which `child` hands `P` from a level to the roots
of its child trees. -/
structure IsBubbleRootProperty (ω : SmoothTwoForm I M) (Ks Kt : ℕ → ℝ × ℝ → M → ℝ)
    (J₀ : SmoothAlmostComplexStructure I M) (e : M → F) (u : ℕ → ℝ × ℝ → M)
    (P : (ℕ → ℝ × ℝ) → (ℕ → ℝ) → ℝ × ℝ → Prop) : Prop where
  /-- The scales of a root with `P` are eventually positive. -/
  pos : ∀ ⦃s : ℕ → ℝ × ℝ⦄ ⦃ε : ℕ → ℝ⦄ ⦃w₀ : ℝ × ℝ⦄, P s ε w₀ → ∀ᶠ n in atTop, 0 < ε n
  /-- The roots of the children of a level whose root has `P` have `P`. -/
  child : ∀ ⦃s : ℕ → ℝ × ℝ⦄ ⦃ε : ℕ → ℝ⦄ ⦃w₀ : ℝ × ℝ⦄ ⦃ε' : ℕ → ℝ⦄ ⦃s' : ℕ → ℝ × ℝ⦄
    ⦃Z : Finset (ℝ × ℝ)⦄ ⦃v : ℝ × ℝ → M⦄ ⦃q : M⦄ ⦃m' : ℝ × ℝ → ℝ⦄ ⦃a : ℝ⦄,
    IsBubbleLevel ω Ks Kt J₀ e u s ε w₀ ε' s' Z v q m' a → P s ε w₀ →
    ∀ z ∈ Z, P (fun n ↦ s n + ε n • s' n) (fun n ↦ ε n * ε' n) z
  /-- About the bubbling points of a level whose root has `P`, the energy densities are
  eventually integrable and almost everywhere nonnegative on small balls of the level's scale. -/
  loc : ∀ ⦃s : ℕ → ℝ × ℝ⦄ ⦃ε : ℕ → ℝ⦄ ⦃w₀ : ℝ × ℝ⦄ ⦃ε' : ℕ → ℝ⦄ ⦃s' : ℕ → ℝ × ℝ⦄
    ⦃Z : Finset (ℝ × ℝ)⦄ ⦃v : ℝ × ℝ → M⦄ ⦃q : M⦄ ⦃m' : ℝ × ℝ → ℝ⦄ ⦃a : ℝ⦄,
    IsBubbleLevel ω Ks Kt J₀ e u s ε w₀ ε' s' Z v q m' a → P s ε w₀ →
    ∀ z ∈ Z, ∀ᶠ r in 𝓝[>] 0, ∀ᶠ n in atTop,
      IntegrableOn (ω.floerEnergyDensity (Ks n) (Kt n) (u n))
        (ball (s n + ε n • s' n + (ε n * ε' n) • z) (ε n * ε' n * r)) ∧
      0 ≤ᵐ[volume.restrict (ball (s n + ε n • s' n + (ε n * ε' n) • z) (ε n * ε' n * r))]
        ω.floerEnergyDensity (Ks n) (Kt n) (u n)
  /-- Off the bubbling points of a level whose root has `P`, the rescaled energy densities
  converge locally uniformly to the area density of the level's map. -/
  dens : ∀ ⦃s : ℕ → ℝ × ℝ⦄ ⦃ε : ℕ → ℝ⦄ ⦃w₀ : ℝ × ℝ⦄ ⦃ε' : ℕ → ℝ⦄ ⦃s' : ℕ → ℝ × ℝ⦄
    ⦃Z : Finset (ℝ × ℝ)⦄ ⦃v : ℝ × ℝ → M⦄ ⦃q : M⦄ ⦃m' : ℝ × ℝ → ℝ⦄ ⦃a : ℝ⦄,
    IsBubbleLevel ω Ks Kt J₀ e u s ε w₀ ε' s' Z v q m' a → P s ε w₀ →
    TendstoLocallyUniformlyOn
      (fun n ↦ ω.floerEnergyDensity
        (fun w x ↦ (ε n * ε' n) * Ks n (s n + ε n • s' n + (ε n * ε' n) • w) x)
        (fun w x ↦ (ε n * ε' n) * Kt n (s n + ε n • s' n + (ε n * ε' n) • w) x)
        (fun w ↦ u n (s n + ε n • s' n + (ε n * ε' n) • w)))
      (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v) atTop (↑Z)ᶜ

/-- **The neck below a level whose root has a property kept by the tree.** Let `P` be a property
of the roots with the level hypotheses of `IsBubbleRootProperty`, and suppose moreover that, at
every level `IsBubbleLevel … u s ε w₀ ε' s' Z v q m' a` of the data whose root has `P`, with
composed scales `κₙ = εₙ ε'ₙ` and composed centres `cₙ = sₙ + εₙ s'ₙ`, the energy densities of
the `uₙ` are, for large `R`, eventually integrable on the balls of radius `R κₙ` about `cₙ`
(`hlocR`). Then for `η < δ`, at a level whose root has `P`, the neck between the level and its
children at each bubbling point `z ∈ Z` has the bounds of `IsSmallNeck`, with threshold `δ`. -/
theorem IsBubbleRootProperty.isSmallNeck {η δ : ℝ}
    {P : (ℕ → ℝ × ℝ) → (ℕ → ℝ) → ℝ × ℝ → Prop} (hP : IsBubbleRootProperty ω Ks Kt J₀ e u P)
    (hηδ : η < δ)
    (hlocR : ∀ ⦃s : ℕ → ℝ × ℝ⦄ ⦃ε : ℕ → ℝ⦄ ⦃w₀ : ℝ × ℝ⦄ ⦃ε' : ℕ → ℝ⦄ ⦃s' : ℕ → ℝ × ℝ⦄
      ⦃Z : Finset (ℝ × ℝ)⦄ ⦃v : ℝ × ℝ → M⦄ ⦃q : M⦄ ⦃m' : ℝ × ℝ → ℝ⦄ ⦃a : ℝ⦄,
      IsBubbleLevel ω Ks Kt J₀ e u s ε w₀ ε' s' Z v q m' a → P s ε w₀ →
      ∀ᶠ R in atTop, ∀ᶠ n in atTop,
        IntegrableOn (ω.floerEnergyDensity (Ks n) (Kt n) (u n))
          (ball (s n + ε n • s' n) (ε n * ε' n * R)))
    (hlevel : IsBubbleLevel ω Ks Kt J₀ e u s ε w₀ ε' s' Z v q m' a) (hPl : P s ε w₀)
    {z : ℝ × ℝ} (hz : z ∈ Z) :
    IsSmallNeck ω Ks Kt J₀ e η δ u s ε ε' s' v m' z := by
  have hPc := hP.child hlevel hPl z hz
  exact hlevel.isSmallNeck_of_tendstoLocallyUniformlyOn hz (hlevel.eventually_mul_pos (hP.pos hPl))
    hηδ (hP.loc hlevel hPl z hz)
    fun _ _ _ _ _ _ _ hc ↦ ⟨hc.eventually_mul_pos (hP.pos hPc), hlocR hc hPc, hP.dens hc hPc⟩

/-- **A neck of vanishing energy at a root.** For a root `(sₙ, εₙ, w₀)` at which a mass `m`
concentrates, this records that, for every level `IsBubbleLevel … u s ε w₀ ε' s' Z v q m' a` at
that root whose normalisation `a` has `m ≤ a + η`, the neck between the rescaling and the level,
the annulus `R κₙ ≤ |w - cₙ| ≤ r εₙ` of `ℂ` about the composed centres `cₙ = sₙ + εₙ s'ₙ`, with
the composed scales `κₙ = εₙ ε'ₙ` and read through `Complex.equivRealProdCLM`, carries vanishing
energy: for every `η' > 0`, for large `R` and then small `r > 0`, its energy is eventually less
than `η'`.

As for the bound `IsSmallNeck.annulus`, only levels whose unit disc keeps the mass up to `η` are
asked for, as every level of a bubble tree is (the field `unit` of `IsBubbleTree.intro`): for a
level that misses a bubble, the neck contains that bubble, and its energy does not vanish. At a
child of a level, the root is `(cₙ, κₙ, z)` and the mass is `m' z`
(`IsNeckRootProperty`). -/
structure IsNegligibleNeck (ω : SmoothTwoForm I M) (Ks Kt : ℕ → ℝ × ℝ → M → ℝ)
    (J₀ : SmoothAlmostComplexStructure I M) (e : M → F) (η : ℝ) (u : ℕ → ℝ × ℝ → M)
    (s : ℕ → ℝ × ℝ) (ε : ℕ → ℝ) (w₀ : ℝ × ℝ) (m : ℝ) : Prop where
  /-- The neck between the rescaling and a level that keeps the mass up to `η` eventually carries
  as little energy as asked. -/
  eventually_lt : ∀ ⦃ε' : ℕ → ℝ⦄ ⦃s' : ℕ → ℝ × ℝ⦄ ⦃Z : Finset (ℝ × ℝ)⦄ ⦃v : ℝ × ℝ → M⦄ ⦃q : M⦄
    ⦃m' : ℝ × ℝ → ℝ⦄ ⦃a : ℝ⦄, IsBubbleLevel ω Ks Kt J₀ e u s ε w₀ ε' s' Z v q m' a →
    m ≤ a + η → ∀ η' > 0, ∀ᶠ R in atTop, ∀ᶠ r in 𝓝[>] 0, ∀ᶠ n in atTop,
      ∫ w in {w : ℂ | R * (ε n * ε' n) ≤ ‖w - equivRealProdCLM.symm (s n + ε n • s' n)‖ ∧
          ‖w - equivRealProdCLM.symm (s n + ε n • s' n)‖ ≤ r * ε n},
        ω.floerEnergyDensity (Ks n) (Kt n) (u n) (equivRealProdCLM w) < η'

/-- **Hypotheses at the levels of a bubble tree, with vanishing necks.** A property `P` of the
roots as in `IsBubbleRootProperty`, such that moreover, at every level
`IsBubbleLevel … u s ε w₀ ε' s' Z v q m' a` of the data whose root has `P`, the root
`(cₙ, κₙ, z)` of the child at every bubbling point `z ∈ Z`, with `cₙ = sₙ + εₙ s'ₙ` and
`κₙ = εₙ ε'ₙ`, has a neck of vanishing energy for the mass `m' z` (`IsNegligibleNeck`). These are
the hypotheses that `IsBubbleTree.exists_eq_sum_integral_of_tendsto` asks at every level. -/
structure IsNeckRootProperty (ω : SmoothTwoForm I M) (Ks Kt : ℕ → ℝ × ℝ → M → ℝ)
    (J₀ : SmoothAlmostComplexStructure I M) (e : M → F) (η : ℝ) (u : ℕ → ℝ × ℝ → M)
    (P : (ℕ → ℝ × ℝ) → (ℕ → ℝ) → ℝ × ℝ → Prop) : Prop
    extends IsBubbleRootProperty ω Ks Kt J₀ e u P where
  /-- The neck between a level whose root has `P` and its children has vanishing energy. -/
  neck : ∀ ⦃s : ℕ → ℝ × ℝ⦄ ⦃ε : ℕ → ℝ⦄ ⦃w₀ : ℝ × ℝ⦄ ⦃ε' : ℕ → ℝ⦄ ⦃s' : ℕ → ℝ × ℝ⦄
    ⦃Z : Finset (ℝ × ℝ)⦄ ⦃v : ℝ × ℝ → M⦄ ⦃q : M⦄ ⦃m' : ℝ × ℝ → ℝ⦄ ⦃a : ℝ⦄,
    IsBubbleLevel ω Ks Kt J₀ e u s ε w₀ ε' s' Z v q m' a → P s ε w₀ →
    ∀ z ∈ Z, IsNegligibleNeck ω Ks Kt J₀ e η u (fun n ↦ s n + ε n • s' n) (fun n ↦ ε n * ε' n) z
      (m' z)

/-- **The necks of a bubble tree, for a property of the roots kept by the tree.** Let `P` be a
property of the roots `(sₙ, εₙ, w₀)` of rescalings `w ↦ uₙ(sₙ + εₙ w)` at `w₀` with the level
hypotheses `hP` of `IsBubbleRootProperty`: eventually positive scales, `P` handed from a level to
the roots of its children, and the local integrability (`IsBubbleRootProperty.loc`) and the
convergence of the energy densities (`IsBubbleRootProperty.dens`) at every level whose root has
`P`. Then a bubble tree with mass gap `η < δ` whose root has `P` has neck energy below `δ`
(`TauCeti.SmoothTwoForm.IsBubbleTreeNeck`), provided that moreover, at every level
`IsBubbleLevel … u s ε w₀ ε' s' Z v q m' a` of the data whose root has `P`, with composed scales
`κₙ = εₙ ε'ₙ` and composed centres `cₙ = sₙ + εₙ s'ₙ`, the energy densities of the `uₙ` are, for
large `R`, eventually integrable on the balls of radius `R κₙ` about `cₙ` (`hlocR`).

The fields `loc` and `dens` of `hP`, together with `hlocR`, are the hypotheses of
`IsBubbleLevel.eventually_setIntegral_annulus_lt_of_tendsto`,
`IsBubbleLevel.eventually_setIntegral_annulus_lt_of_isBubbleLevel` and
`IsBubbleLevel.eventually_setIntegral_annulus_lt_atTop`, which give the bounds at each pair. The
proof is an induction on the tree, in which the unit condition of a child tree is the mass gap that
the annulus bound needs. -/
theorem IsBubbleTree.isBubbleTreeNeck_of_imp {η δ m : ℝ}
    {P : (ℕ → ℝ × ℝ) → (ℕ → ℝ) → ℝ × ℝ → Prop} (hP : IsBubbleRootProperty ω Ks Kt J₀ e u P)
    (h : IsBubbleTree ω Ks Kt J₀ e η u s ε w₀ m) (hηδ : η < δ) (hPr : P s ε w₀)
    (hlocR : ∀ ⦃s : ℕ → ℝ × ℝ⦄ ⦃ε : ℕ → ℝ⦄ ⦃w₀ : ℝ × ℝ⦄ ⦃ε' : ℕ → ℝ⦄ ⦃s' : ℕ → ℝ × ℝ⦄
      ⦃Z : Finset (ℝ × ℝ)⦄ ⦃v : ℝ × ℝ → M⦄ ⦃q : M⦄ ⦃m' : ℝ × ℝ → ℝ⦄ ⦃a : ℝ⦄,
      IsBubbleLevel ω Ks Kt J₀ e u s ε w₀ ε' s' Z v q m' a → P s ε w₀ →
      ∀ᶠ R in atTop, ∀ᶠ n in atTop,
        IntegrableOn (ω.floerEnergyDensity (Ks n) (Kt n) (u n))
          (ball (s n + ε n • s' n) (ε n * ε' n * R))) :
    IsBubbleTreeNeck ω Ks Kt J₀ e η δ u s ε w₀ m := by
  refine h.isBubbleTreeWith_of_imp P hPr (fun _ _ _ _ _ _ _ _ _ _ hl hPl ↦ hP.child hl hPl)
    fun _ _ _ _ _ _ _ _ _ _ hlevel hPl _ hz ↦ hP.isSmallNeck hηδ hlocR hlevel hPl hz

/-- **The necks of a bubble tree, from hypotheses at the levels about one point.** Let a bubble
tree with mass gap `η < δ` have a root that is an `IsConvergentRoot` for `c₀`: eventually positive
root scales `εₙ → ε₀` and root centres with `sₙ + εₙ w₀ → c₀`. Then it has neck energy below `δ`
(`TauCeti.SmoothTwoForm.IsBubbleTreeNeck`), provided that the hypotheses of the fields `loc` and
`dens` of `IsBubbleRootProperty` and the hypothesis `hlocR` of
`IsBubbleTree.isBubbleTreeNeck_of_imp` hold at every level
`IsBubbleLevel … u s ε w₀ ε' s' Z v q m' a` of the data with eventually positive composed scales
`κₙ = εₙ ε'ₙ → 0` and composed centres `sₙ + εₙ s'ₙ → c₀`, these conditions taking
the place of the property `P` of the root there.

Every level of the tree is such a level. The hypotheses concern only the levels that concentrate
at `c₀`, so that they can hold for maps `uₙ` defined only on a neighbourhood of `c₀`. The proof is
`IsBubbleTree.isBubbleTreeNeck_of_imp`: the scales of each child tree are `κₙ → 0`, and its root
centres `cₙ + κₙ z`, with `cₙ = sₙ + εₙ s'ₙ`, tend to `c₀`
(`TauCeti.SmoothTwoForm.IsBubbleLevel.tendsto_add_smul`). -/
theorem IsBubbleTree.isBubbleTreeNeck_of_tendsto {η δ m : ℝ} {c₀ : ℝ × ℝ}
    (h : IsBubbleTree ω Ks Kt J₀ e η u s ε w₀ m) (hηδ : η < δ) (hr : IsConvergentRoot c₀ s ε w₀)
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
  -- The level hypotheses: the hypotheses `hloc` and `hdens` apply at every level whose root is an
  -- `IsConvergentRoot` for `c₀`, since there the composed scales tend to `0⁺` and the composed
  -- centres tend to `c₀`.
  have hP : IsBubbleRootProperty ω Ks Kt J₀ e u (IsConvergentRoot c₀) :=
    { pos := fun _ _ _ hP ↦ hP.eventually_pos
      child := fun _ _ _ _ _ _ _ _ _ _ hl hP z _ ↦ hl.isConvergentRoot hP z
      loc := fun _ _ _ _ _ _ _ _ _ _ hl hP ↦
        have hκc := hl.tendsto_mul_scale_and_tendsto_add_smul hP
        hloc hl (hκc.1.eventually self_mem_nhdsWithin) hκc.2
          (tendsto_nhds_of_tendsto_nhdsWithin hκc.1)
      dens := fun _ _ _ _ _ _ _ _ _ _ hl hP ↦
        have hκc := hl.tendsto_mul_scale_and_tendsto_add_smul hP
        hdens hl (hκc.1.eventually self_mem_nhdsWithin) hκc.2
          (tendsto_nhds_of_tendsto_nhdsWithin hκc.1) }
  exact h.isBubbleTreeNeck_of_imp hP hηδ hr fun _ _ _ _ _ _ _ _ _ _ hl hP ↦
    have hκc := hl.tendsto_mul_scale_and_tendsto_add_smul hP
    hlocR hl (hκc.1.eventually self_mem_nhdsWithin) hκc.2
      (tendsto_nhds_of_tendsto_nhdsWithin hκc.1)

/-- **The energy densities on sets inside a neighbourhood.** Let the maps `uₙ` eventually solve
the Floer equation for data `K_{s,n}`, `K_{t,n}` and structures `Jₙ` on a set `U`, with
`Jₙ(y, x)` tamed by `ω` for all `y ∈ U` and all `x`, and with energy densities integrable on `U`.
Then for measurable sets `Bₙ` that eventually lie in `U`, the energy densities are eventually
integrable and almost everywhere nonnegative on `Bₙ`. -/
theorem eventually_integrableOn_floerEnergyDensity_and_ae_nonneg_of_subset
    {J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hω : ω.IsNondegenerate) {U : Set (ℝ × ℝ)}
    (hJt : ∀ᶠ n in atTop, ∀ y ∈ U, ∀ x, (hω.symplecticFormAt x).Tames (J n y x))
    (hfl : ∀ᶠ n in atTop, ∀ y ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J n y (u n y)) (ω.perturbedMFDeriv (Ks n) (Kt n) (u n) y).toLinearMap)
    (hint : ∀ᶠ n in atTop, IntegrableOn (ω.floerEnergyDensity (Ks n) (Kt n) (u n)) U)
    {B : ℕ → Set (ℝ × ℝ)} (hB : ∀ n, MeasurableSet (B n)) (hBU : ∀ᶠ n in atTop, B n ⊆ U) :
    ∀ᶠ n in atTop,
      IntegrableOn (ω.floerEnergyDensity (Ks n) (Kt n) (u n)) (B n) ∧
      0 ≤ᵐ[volume.restrict (B n)] ω.floerEnergyDensity (Ks n) (Kt n) (u n) := by
  filter_upwards [hBU, hJt, hfl, hint] with n hn hJn hfln hintn
  exact ⟨hintn.mono_set hn, ae_restrict_of_forall_mem (hB n) fun y hy ↦
    floerEnergyDensity_nonneg hω (hJn y (hn hy) _) (hfln y (hn hy))⟩

/-- **The energy densities on shrinking balls near a point.** Let the maps `uₙ` eventually solve
the Floer equation for data `K_{s,n}`, `K_{t,n}` and structures `Jₙ` on a neighbourhood `U` of a
point `c₀`, with `Jₙ(y, x)` tamed by `ω` for all `y ∈ U` and all `x`, and with energy densities
integrable on `U`. Then along centres `cₙ → c₀` and scales `κₙ → 0`, for every `z` and every `r`,
the energy densities are eventually integrable and almost everywhere nonnegative on the balls of
radius `κₙ r` about `cₙ + κₙ z`. -/
theorem eventually_integrableOn_floerEnergyDensity_ball_add_smul_and_ae_nonneg
    {J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hω : ω.IsNondegenerate) {c₀ : ℝ × ℝ} {U : Set (ℝ × ℝ)} (hU : U ∈ 𝓝 c₀)
    (hJt : ∀ᶠ n in atTop, ∀ y ∈ U, ∀ x, (hω.symplecticFormAt x).Tames (J n y x))
    (hfl : ∀ᶠ n in atTop, ∀ y ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J n y (u n y)) (ω.perturbedMFDeriv (Ks n) (Kt n) (u n) y).toLinearMap)
    (hint : ∀ᶠ n in atTop, IntegrableOn (ω.floerEnergyDensity (Ks n) (Kt n) (u n)) U)
    {c : ℕ → ℝ × ℝ} {κ : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 c₀)) (hκ : Tendsto κ atTop (𝓝 0))
    (z : ℝ × ℝ) (r : ℝ) :
    ∀ᶠ n in atTop,
      IntegrableOn (ω.floerEnergyDensity (Ks n) (Kt n) (u n)) (ball (c n + κ n • z) (κ n * r)) ∧
      0 ≤ᵐ[volume.restrict (ball (c n + κ n • z) (κ n * r))]
        ω.floerEnergyDensity (Ks n) (Kt n) (u n) := by
  obtain ⟨ρ, hρ, hρU⟩ := Metric.mem_nhds_iff.1 hU
  -- The balls eventually lie in `U`.
  exact eventually_integrableOn_floerEnergyDensity_and_ae_nonneg_of_subset hω hJt hfl hint
    (fun _ ↦ measurableSet_ball)
    ((TauCeti.eventually_ball_add_smul_subset_ball hρ hκ hc z r).mono fun _ hn ↦ hn.trans hρU)

/-- **The energy densities on the balls about the centres of a level with a convergent root.**
Let the maps `uₙ` eventually solve the Floer equation for data `K_{s,n}`, `K_{t,n}` and structures
`Jₙ` on a neighbourhood `U` of a point `c₀`, with `Jₙ(y, x)` tamed by `ω` for all `y ∈ U` and all
`x`, and with energy densities integrable on `U`. Let `IsBubbleLevel … u s ε w₀ ε' s' Z v q m' a`
be a level whose root is an `IsConvergentRoot` for `c₀`. Then for every `R`, the energy densities
are eventually integrable on the balls of radius `R κₙ` about the composed centres
`cₙ = sₙ + εₙ s'ₙ`, with the composed scales `κₙ = εₙ ε'ₙ`: these are the hypotheses `hlocR` of
`IsBubbleTree.isBubbleTreeNeck_of_imp` and `IsBubbleRootProperty.isSmallNeck` for the property
`IsConvergentRoot c₀`. -/
theorem IsBubbleLevel.eventually_integrableOn_floerEnergyDensity_ball_of_isConvergentRoot
    {J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hω : ω.IsNondegenerate) {c₀ : ℝ × ℝ} {U : Set (ℝ × ℝ)} (hU : U ∈ 𝓝 c₀)
    (hJt : ∀ᶠ n in atTop, ∀ y ∈ U, ∀ x, (hω.symplecticFormAt x).Tames (J n y x))
    (hfl : ∀ᶠ n in atTop, ∀ y ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J n y (u n y)) (ω.perturbedMFDeriv (Ks n) (Kt n) (u n) y).toLinearMap)
    (hint : ∀ᶠ n in atTop, IntegrableOn (ω.floerEnergyDensity (Ks n) (Kt n) (u n)) U)
    (h : IsBubbleLevel ω Ks Kt J₀ e u s ε w₀ ε' s' Z v q m' a) (hr : IsConvergentRoot c₀ s ε w₀)
    (R : ℝ) :
    ∀ᶠ n in atTop, IntegrableOn (ω.floerEnergyDensity (Ks n) (Kt n) (u n))
      (ball (s n + ε n • s' n) (ε n * ε' n * R)) := by
  have hκc := h.tendsto_mul_scale_and_tendsto_add_smul hr
  simpa using (eventually_integrableOn_floerEnergyDensity_ball_add_smul_and_ae_nonneg hω hU hJt
    hfl hint hκc.2 (tendsto_nhds_of_tendsto_nhdsWithin hκc.1) 0 R).mono fun _ hn ↦ hn.1

/-- **The energy densities on small balls about converging centres, at converging scales.** Let
the maps `uₙ` eventually solve the Floer equation for data `K_{s,n}`, `K_{t,n}` and structures
`Jₙ` on a neighbourhood `U` of a point `c₀`, with `Jₙ(y, x)` tamed by `ω` for all `y ∈ U` and all
`x`, and with energy densities integrable on `U`. Then along centres `cₙ → c₀` and scales
`κₙ → κ₀`, for all small `r > 0`, the energy densities are eventually integrable and almost
everywhere nonnegative on the balls of radius `κₙ r` about `cₙ`. Unlike in
`eventually_integrableOn_floerEnergyDensity_ball_add_smul_and_ae_nonneg`, the scales need not
tend to `0`. -/
theorem eventually_eventually_integrableOn_floerEnergyDensity_ball_mul_and_ae_nonneg
    {J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hω : ω.IsNondegenerate) {c₀ : ℝ × ℝ} {U : Set (ℝ × ℝ)} (hU : U ∈ 𝓝 c₀)
    (hJt : ∀ᶠ n in atTop, ∀ y ∈ U, ∀ x, (hω.symplecticFormAt x).Tames (J n y x))
    (hfl : ∀ᶠ n in atTop, ∀ y ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J n y (u n y)) (ω.perturbedMFDeriv (Ks n) (Kt n) (u n) y).toLinearMap)
    (hint : ∀ᶠ n in atTop, IntegrableOn (ω.floerEnergyDensity (Ks n) (Kt n) (u n)) U)
    {c : ℕ → ℝ × ℝ} {κ : ℕ → ℝ} {κ₀ : ℝ} (hc : Tendsto c atTop (𝓝 c₀))
    (hκ₀ : Tendsto κ atTop (𝓝 κ₀)) :
    ∀ᶠ r in 𝓝[>] 0, ∀ᶠ n in atTop,
      IntegrableOn (ω.floerEnergyDensity (Ks n) (Kt n) (u n)) (ball (c n) (κ n * r)) ∧
      0 ≤ᵐ[volume.restrict (ball (c n) (κ n * r))] ω.floerEnergyDensity (Ks n) (Kt n) (u n) := by
  obtain ⟨ρ, hρ, hρU⟩ := Metric.mem_nhds_iff.1 hU
  -- A radius `r₁` for which the balls of radius `κₙ r₁` eventually lie in `ball c₀ ρ`; every
  -- smaller radius works too: where `κₙ > 0` the balls shrink, and where `κₙ ≤ 0` they are
  -- empty.
  obtain ⟨r₁, ⟨hr₁, -⟩, hr₁U⟩ :=
    TauCeti.exists_mem_Ioc_eventually_ball_mul_subset_ball hκ₀ hc hρ hρ
  filter_upwards [Ioo_mem_nhdsGT hr₁] with r hr
  refine eventually_integrableOn_floerEnergyDensity_and_ae_nonneg_of_subset hω hJt hfl hint
    (fun _ ↦ measurableSet_ball) ?_
  filter_upwards [hr₁U] with n hn
  rcases le_or_gt 0 (κ n) with hκn | hκn
  · exact ((ball_subset_ball (mul_le_mul_of_nonneg_left hr.2.le hκn)).trans hn).trans hρU
  · rw [ball_eq_empty.2 (mul_nonpos_of_nonpos_of_nonneg hκn.le hr.1.le)]
    exact empty_subset _

/-- **The necks of a bubble tree of solutions of a family, on a neighbourhood of a point.** Let
`uₙ` be maps into `M`, `pₙ → p₀` parameters, `Jₙ` structures and `U` a neighbourhood of a point
`c₀`. Suppose that:

* `M` is compact and `e : M → F` is continuous and injective;
* the Hamiltonian vector fields of `K_s` and `K_t`, read in the chart at every point of `M`, are
  continuous on `W × (extChartAt I x).target`, where `W` is a neighbourhood of `(p₀, c₀)`;
* for all large `n`, `Jₙ(y, x)` is tamed by `ω` for all `y ∈ U` and all `x`;
* for all large `n`, `uₙ` is differentiable on `U`, solves there the Floer equation for the data
  `K_{s,pₙ}`, `K_{t,pₙ}` and the structure `Jₙ`, and has energy density integrable on `U`.

Then a bubble tree of the `uₙ` with mass gap `η < δ` whose root is an `IsConvergentRoot` for
`c₀`, with eventually positive root scales `εₙ → ε₀` and root centres with `sₙ + εₙ w₀ → c₀`, has
neck energy below `δ`
(`TauCeti.SmoothTwoForm.IsBubbleTreeNeck`). The trees of
`IsNondegenerate.exists_pos_forall_le_exists_strictMono_forall_mem_exists_isBubbleTree_parametric`,
of root scales `1` and root centres `0` at points `c₀` of an open set `U`, are such trees. -/
theorem IsBubbleTree.isBubbleTreeNeck_of_parametric [I.Boundaryless] [CompactSpace M]
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {Ks Kt : P → ℝ × ℝ → M → ℝ}
    {J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {p : ℕ → P} {p₀ : P} {η δ m : ℝ} {c₀ : ℝ × ℝ}
    (h : IsBubbleTree ω (fun n ↦ Ks (p n)) (fun n ↦ Kt (p n)) J₀ e η u s ε w₀ m) (hηδ : η < δ)
    (hr : IsConvergentRoot c₀ s ε w₀) (hp : Tendsto p atTop (𝓝 p₀))
    (hω : ω.IsNondegenerate) (he : Continuous e) (he_inj : Injective e)
    {W : Set (P × (ℝ × ℝ))} (hW : W ∈ 𝓝 (p₀, c₀))
    (hXs : ∀ x, ContinuousOn (ω.hamiltonianVectorFieldInChartAt x (uncurry Ks))
      (W ×ˢ (extChartAt I x).target))
    (hXt : ∀ x, ContinuousOn (ω.hamiltonianVectorFieldInChartAt x (uncurry Kt))
      (W ×ˢ (extChartAt I x).target))
    {U : Set (ℝ × ℝ)} (hU : U ∈ 𝓝 c₀)
    (hJt : ∀ᶠ n in atTop, ∀ y ∈ U, ∀ x, (hω.symplecticFormAt x).Tames (J n y x))
    (hu : ∀ᶠ n in atTop, MDifferentiableOn 𝓘(ℝ, ℝ × ℝ) I (u n) U)
    (hfl : ∀ᶠ n in atTop, ∀ y ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J n y (u n y)) (ω.perturbedMFDeriv (Ks (p n)) (Kt (p n)) (u n) y).toLinearMap)
    (hint : ∀ᶠ n in atTop, IntegrableOn (ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n)) U) :
    IsBubbleTreeNeck ω (fun n ↦ Ks (p n)) (fun n ↦ Kt (p n)) J₀ e η δ u s ε w₀ m := by
  -- Along centres `cₙ → c₀` and scales `κₙ → 0`, the energy densities are eventually integrable
  -- and nonnegative on the balls about `cₙ + κₙ z` of radius `κₙ r`.
  have hball ⦃c : ℕ → ℝ × ℝ⦄ ⦃κ : ℕ → ℝ⦄ (hc : Tendsto c atTop (𝓝 c₀))
      (hκ : Tendsto κ atTop (𝓝 0)) (z : ℝ × ℝ) (r : ℝ) :=
    eventually_integrableOn_floerEnergyDensity_ball_add_smul_and_ae_nonneg
      (Ks := fun n ↦ Ks (p n)) (Kt := fun n ↦ Kt (p n)) hω hU hJt hfl hint hc hκ z r
  refine h.isBubbleTreeNeck_of_tendsto hηδ hr
    (fun _ _ _ _ _ _ _ _ _ _ _ _ hc hκ z _ ↦ Eventually.of_forall fun r ↦ hball hc hκ z r)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ hc hκ ↦ Eventually.of_forall fun R ↦ ?_)
    (fun _ _ _ _ _ _ _ _ _ _ hl _ hc hκ ↦
      hl.tendstoLocallyUniformlyOn_floerEnergyDensity_of_tendsto hp hc hκ isCompact_univ hW
        (fun x _ ↦ hXs x) (fun x _ ↦ hXt x) he.continuousOn he_inj.injOn hU hu
        (.of_forall fun _ ↦ mapsTo_univ _ _) (mapsTo_univ _ _))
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
`η < δ`, and every subsequence `ψ`, there is one further subsequence `ψ ∘ φ` along which every
point `z` of the finite set `Z` of bubbling points carries a bubble tree of mass `m z` with mass
gap `η` and neck energy below `δ` (`TauCeti.SmoothTwoForm.IsBubbleTreeNeck`), for the structure
`J₀ = J_{p₀}(z, ·)` frozen at `z` and the energies of the data at the parameters `p_{ψ (φ n)}`.
The threshold `η₁` does not depend on `ψ`. The underlying bubble trees are given by
`IsBubbleTreeWith.isBubbleTree`. -/
theorem exists_pos_forall_le_exists_strictMono_forall_mem_exists_isBubbleTreeNeck_parametric
    (hω : ω.IsNondegenerate)
    (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x) (he_inj : Injective e) {W : Set (P × (ℝ × ℝ))}
    {C : Set P} {p₀ : P} {U : Set (ℝ × ℝ)} (hC : C ∈ 𝓝 p₀) (hU : IsOpen U)
    (hF : ∀ D, IsCompact D → D ⊆ U → ∃ c B, hω.IsUniformFloerData e J Ks Kt W C D c B)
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
    ∃ η₁ > 0, ∀ ⦃δ η : ℝ⦄, 0 < η → η ≤ η₁ → η < δ → ∀ ψ : ℕ → ℕ, StrictMono ψ →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ z ∈ Z,
      ∃ J₀ : SmoothAlmostComplexStructure I M, (∀ x v, J p₀ z x v = J₀ x v) ∧
        IsBubbleTreeNeck ω (fun n ↦ Ks (p ((ψ ∘ φ) n))) (fun n ↦ Kt (p ((ψ ∘ φ) n))) J₀ e η δ
          (u ∘ (ψ ∘ φ)) (fun _ ↦ 0) (fun _ ↦ 1) z (m z) := by
  obtain ⟨η₁, hη₁, htree⟩ :=
    hω.exists_pos_forall_le_exists_strictMono_forall_mem_exists_isBubbleTree_parametric he he_inj
      hC hU hF hp hu hfl hint hZU hJ₀ hf hm hm₀
  -- The conditions over a single point of `U` give the regularity on `W` and the taming there.
  have hFpt (y : ℝ × ℝ) (hy : y ∈ U) : ∃ c B, hω.IsUniformFloerData e J Ks Kt W C {y} c B :=
    hF {y} isCompact_singleton (singleton_subset_iff.2 hy)
  refine ⟨η₁, hη₁, fun δ η hη hηη₁ hηδ ψ hψ ↦ ?_⟩
  obtain ⟨φ, hφ, hT⟩ := htree hη hηη₁ ψ hψ
  have hpφ : Tendsto (p ∘ (ψ ∘ φ)) atTop (𝓝 p₀) := hp.comp (hψ.comp hφ).tendsto_atTop
  refine ⟨φ, hφ, fun z hz ↦ ?_⟩
  obtain ⟨J₀, hJ₀z, hTz⟩ := hT z hz
  obtain ⟨_, _, hFz⟩ := hFpt z (hZU hz)
  refine ⟨J₀, hJ₀z, ?_⟩
  -- The tree at `z` is rooted at `0 + 1 • z = z`, inside the open set `U`.
  exact hTz.isBubbleTreeNeck_of_parametric (p := p ∘ (ψ ∘ φ)) (J := fun n ↦ J (p ((ψ ∘ φ) n)))
    (c₀ := z) hηδ (IsConvergentRoot.zero_one z) hpφ hω
    (continuous_iff_continuousAt.2 fun x ↦ (he x).continuousAt) he_inj
    (hFz.isOpen.mem_nhds (hFz.prod_subset ⟨mem_of_mem_nhds hC, rfl⟩))
    (fun x ↦ (hFz.contDiffOn_hamiltonianVectorField_s x).continuousOn)
    (fun x ↦ (hFz.contDiffOn_hamiltonianVectorField_t x).continuousOn) (hU.mem_nhds (hZU hz))
    ((hpφ.eventually hC).mono fun n hn y hy x ↦ by
      obtain ⟨_, _, hFy⟩ := hFpt y hy
      exact hFy.tames _ hn y rfl x)
    (.of_forall fun n ↦ (hu (ψ (φ n))).mdifferentiableOn (by simp))
    (.of_forall fun n ↦ hfl (ψ (φ n))) (.of_forall fun n ↦ hint (ψ (φ n)))

end TauCeti.SmoothTwoForm.IsNondegenerate

end
