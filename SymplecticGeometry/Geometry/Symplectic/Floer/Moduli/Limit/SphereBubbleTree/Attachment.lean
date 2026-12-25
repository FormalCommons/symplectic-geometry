/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeAttachment
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereBubbleTree.Basic
import SymplecticGeometry.Analysis.Complex.EquivRealProd
import SymplecticGeometry.Geometry.Manifold.Instances.OnePoint.Basic
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereData
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereRootNeck

/-!
# Attached bubble trees at the bubbling points of a sequence of spheres over the simplex

The trees of
`SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereBubbleTree.Basic` sit at the
bubbling points of the readings `u_k y = w_k (c y)`, in the real coordinates
`Complex.equivRealProdCLM`, of smooth spheres `w_k` that are pseudoholomorphic for the structures
`σ.J b_k` of a family of Floer data over the simplex, in the two charts `c` of the Riemann sphere:
the affine chart, with bubbling points `Z`, and the chart `OnePoint.invChart.symm` at `∞`, with
bubbling points `Z'`. This file shows that, for a gap small enough, these trees can be chosen along
one subsequence with all their levels attached (`TauCeti.SmoothTwoForm.IsAttachedBubbleTree`): at
every level and every bubbling point `z'` of it, the sphere of each child level at `z'` that keeps
the mass there up to the gap has, at infinity, the value of the parent at `z'`. It also shows that,
when moreover the readings converge off the bubbling points to a limit `v`, a level at a bubbling
point `z` that keeps the mass of `z` up to a small gap, such as the root of a tree there, is
attached to `v`: its limit at infinity is the limit of `v` at `z`.

## Main results

In the namespace `SymplecticGeometry.Floer.JHSimplex`:

* `exists_pos_forall_tendsto_nhdsNE_of_isBubbleLevel_onePoint`: for each radius `R` there is
  `δ₀ > 0`, depending only on `σ`, `e` and `R`, such that, in one chart, every level at a point
  `z ∈ Z` of the disc of radius `R` of the rescalings at centres `0` and scales `1` whose unit disc
  keeps the mass `m z` up to a gap below `δ₀`, with limit `q'` at infinity, is attached to the
  limit `v` of the readings: `v y → q'` as `y → z`, `y ≠ z`;
* `exists_pos_forall_isAttachedBubbleTree_of_isBubbleTreeNeck_onePoint`: for each radius `R`
  there is `δ₀ > 0`, depending only on `σ`, `e`, the structure `J₀` of the trees and `R`, such
  that, in either chart, a bubble tree of the readings at a point of the disc of radius `R` with
  neck energy below `δ₀` is attached;
* `exists_pos_forall_le_exists_strictMono_isAttachedBubbleTree_onePoint`: there is `η₁ > 0` such
  that for every gap `0 < η ≤ η₁` there is one subsequence along which the bubbling points of both
  charts carry attached bubble trees of their masses with gap `η`.

When `v` is the reading of a continuous sphere `w₀`, continuity of `w₀` makes the limit in the
first result the value of `w₀` at the bubbling point;
`SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereBubbleTree.Limit`
draws this conclusion for the roots of its trees.

## Proof

This follows the proofs of the two theorems of
`SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.CylinderBubbleTree.Attachment`, in the
namespace `Floer.Trajectory`, which do the same for the shifted cylinders of trajectories.

The readings solve the Floer equation for the data `σ.J (φ p)`, `0`, `0` of
`SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereData` at parameters `p_k` in a
compact set `C` with `φ p_k = b_k`, and these data are uniform over `C × closedBall 0 R`, a window
fixed before the spheres that holds the preimage of the complex disc of radius `R`
(`Floer.JHSimplex.exists_isCompact_forall_exists_tendsto_subseq_isUniformFloerData_closedBall`),
so that the thresholds do not depend on the spheres.
In the chart `c = (g • ·)`, the reading of `w_k` is the affine reading of the sphere
`x ↦ w_k (g • x)`, which is smooth and solves the equation on the whole plane
(`Floer.JHSimplex.eventually_contMDiffOn_and_isComplexLinearMap_and_integrableOn_onePoint`).
The levels of a tree with small neck energy are then attached by the library's
`IsNondegenerate.exists_pos_forall_isAttachedBubbleTree_of_isBubbleTreeNeck_parametric` (in the
namespace `TauCeti.SmoothTwoForm`), with root centres `0`, root scales `1` and `c₀ = z`, and the
trees with small neck energy are those of
`exists_pos_forall_le_exists_strictMono_isBubbleTreeNeck_onePoint`.

A level of the rescalings at centres `0` and scales `1` is attached to the limit `v` of the readings
by the library's `IsNondegenerate.exists_pos_forall_tendsto_nhdsNE_of_isBubbleLevel_zero_one`,
fed with the bounds of `eventually_setIntegral_annulus_lt_of_isBubbleLevel_onePoint`, which hold
along any subsequence.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Section 4.7 (bubbles connect) and the proof of Theorem 5.3.1 (the bubble tree).
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10, for Floer trajectories over families of Floer
  data indexed by simplices.
-/

public section

open Complex Filter Function MeasureTheory Metric OnePoint Set Topology TauCeti
open scoped Manifold TauCeti.ComplexManifold

namespace SymplecticGeometry.Floer.JHSimplex

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M]
  {ω : SmoothTwoForm I M} {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {e : M → F}

/-- **A root level is attached to the limit of the readings of spheres.** Let `σ` be a family of
Floer data over the `n`-simplex on a compact boundaryless manifold, `e : M → F` an injective `C¹`
map and `R` a radius. There is `δ₀ > 0` with the following property. Let the spheres `w_k`, the
chart `c`, the open set `V`, the finite set `Z`, the map `v` and the masses `m` be as in
`eventually_setIntegral_annulus_lt_of_isBubbleLevel_onePoint`, write `u_k y = w_k (c y)`, and
suppose that `u_k y → v y` at every `y ∈ V \ Z`. Let `χ` be a subsequence, `z ∈ Z ∩ V` a point
whose complex coordinate has norm less than `R`, and let a level of the rescalings
`y ↦ u_{χ k}(0 + 1 • y)` at `z`, for the zero Hamiltonians and a structure `J₀`, have unit-disc
energy `a` and limit `q'` at infinity. If `m z ≤ a + η` for some `η < δ₀`, then `v y → q'` as
`y → z`, `y ≠ z`.

No limit of `v` at `z` is assumed: it comes from the neck estimates. The threshold `δ₀` depends
only on `σ`, `e` and `R`: not on the spheres, the parameters `b_k`, `Z`, `J₀`, the subsequence or
the level. -/
theorem exists_pos_forall_tendsto_nhdsNE_of_isBubbleLevel_onePoint (σ : JHSimplex ω n)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (R : ℝ) :
    ∃ δ₀ > 0, ∀ ⦃b : ℕ → orderPolytope (Fin n)⦄ ⦃w : ℕ → OnePoint ℂ → M⦄,
      (∀ k, ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) (w k)) →
      (∀ k, IsPseudoholomorphic
        (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) (σ.J (b k)) (w k)) →
      ∀ ⦃c : ℂ → OnePoint ℂ⦄, (∃ g : GL (Fin 2) ℂ, ∀ z, c z = g • (z : OnePoint ℂ)) →
      ∀ ⦃V : Set (ℝ × ℝ)⦄, IsOpen V → ∀ ⦃Z : Finset (ℝ × ℝ)⦄ ⦃v : ℝ × ℝ → M⦄ ⦃m : ℝ × ℝ → ℝ⦄,
      IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v) (V \ ↑Z) →
      (∀ z ∈ Z, z ∈ V → ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun k ↦ ∫ y in ball z ε,
          ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0)
            (fun y ↦ w k (c (equivRealProdCLM.symm y))) y) atTop
        (𝓝 (m z + ∫ y in ball z ε \ {z}, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v y))) →
      (∀ y ∈ V \ ↑Z,
        Tendsto (fun k ↦ w k (c (equivRealProdCLM.symm y))) atTop (𝓝 (v y))) →
      ∀ ⦃χ : ℕ → ℕ⦄, StrictMono χ → ∀ ⦃z : ℝ × ℝ⦄, z ∈ Z → z ∈ V →
      z ∈ equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) R →
      ∀ ⦃J₀ : SmoothAlmostComplexStructure I M⦄ ⦃ε' : ℕ → ℝ⦄ ⦃s' : ℕ → ℝ × ℝ⦄
        ⦃Z' : Finset (ℝ × ℝ)⦄ ⦃v' : ℝ × ℝ → M⦄ ⦃q' : M⦄ ⦃m' : ℝ × ℝ → ℝ⦄ ⦃a : ℝ⦄,
      SmoothTwoForm.IsBubbleLevel ω (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) J₀ e
        (fun k y ↦ w (χ k) (c (equivRealProdCLM.symm y))) (fun _ ↦ 0) (fun _ ↦ 1) z ε' s' Z' v'
        q' m' a →
      ∀ ⦃η : ℝ⦄, m z ≤ a + η → η < δ₀ → Tendsto v (𝓝[≠] z) (𝓝 q') := by
  -- Data uniform over a window `C × closedBall 0 R` that does not depend on the spheres, for a
  -- parametrization `φ` of the simplex by a compact set `C`.
  obtain ⟨C, φ, c₁, B, _, hC, hφC, hF, hDR⟩ :=
    σ.exists_isCompact_forall_exists_tendsto_subseq_isUniformFloerData_closedBall he R
  -- The threshold for the attachment of a root level to the limit of the readings.
  obtain ⟨δ₀, hδ₀, hroot⟩ :=
    σ.isNondegenerate.exists_pos_forall_tendsto_nhdsNE_of_isBubbleLevel_zero_one
      (fun y ↦ he.mdifferentiableAt one_ne_zero) he_inj hC (isCompact_closedBall 0 R) hF
  refine ⟨δ₀, hδ₀, fun b w hw hhol c hc V hV Z v m hvint hm hv χ hχ z hz hzV hzR J₀ ε' s' Z' v' q'
    m' a hl η hmη hηδ ↦ ?_⟩
  obtain ⟨p, -, -, hpC, hφp, -⟩ := hφC b
  obtain ⟨hsm, hlin, -⟩ :=
    σ.eventually_contMDiffOn_and_isComplexLinearMap_and_integrableOn_onePoint
      (fun k ↦ hw (χ k)) (fun k ↦ hhol (χ k)) (fun k ↦ hφp (χ k)) hc
      (equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) R)
  obtain ⟨hout, hann, hin⟩ :=
    σ.eventually_setIntegral_annulus_lt_of_isBubbleLevel_onePoint he.continuous he_inj hw hhol hc
      hV hvint hm hχ hz hzV hl
  -- Near `z`, the points other than `z` lie in `V \ Z`.
  have hZz : ∀ᶠ y in 𝓝[≠] z, y ∈ V \ ↑Z :=
    nhdsNE_of_nhdsNE_sdiff_finite (nhdsWithin_le_nhds (hV.mem_nhds hzV)) inferInstance
  -- The level is attached to the identity rescaling, of centres `0` and scales `1`, whose limit
  -- off `z` is `v`.
  refine hroot (p := p ∘ χ) hl le_rfl (.of_forall fun k ↦ hpC (χ k))
    (isOpen_ball.preimage equivRealProdCLM.symm.continuous) hDR hzR hsm hlin hout
    (hann hmη hηδ) hin ?_
  -- Off `z`, the readings converge to `v`.
  filter_upwards [hZz] with y hy
  simpa only [comp_def] using ((he.continuous.tendsto _).comp (hv y hy)).comp hχ.tendsto_atTop

/-- **Bubble trees of the readings of spheres with small neck energy are attached.** Let `σ` be a
family of Floer data over the `n`-simplex on a compact boundaryless manifold `M`, `e : M → F` an
injective `C¹` map into a normed space, `J₀` a structure on `M` and `R` a radius. There is
`δ₀ > 0` with the following property. Let `w_k` be smooth spheres, pseudoholomorphic for the
complex structure of the Riemann sphere and the structures `σ.J b_k`, let `c : ℂ → OnePoint ℂ` be
the restriction to `ℂ` of a Möbius transformation, such as the affine chart or the chart
`invChart.symm` at `∞`, let `χ : ℕ → ℕ`, and write `u_k y = w_{χ k} (c y)` in the real coordinates
`Complex.equivRealProdCLM`. Then every bubble tree, at a point `z` whose complex coordinate has
norm less than `R`, of the rescalings `y ↦ u_k(0 + 1 • y)`, for the zero Hamiltonians and `J₀`,
with neck energy below a threshold `δ ≤ δ₀` (`TauCeti.SmoothTwoForm.IsBubbleTreeNeck`), is
attached (`TauCeti.SmoothTwoForm.IsAttachedBubbleTree`).

The threshold `δ₀` depends only on `σ`, `e`, `J₀` and `R`: not on the spheres, the parameters
`b_k`, the chart, the subsequence or the tree. -/
theorem exists_pos_forall_isAttachedBubbleTree_of_isBubbleTreeNeck_onePoint (σ : JHSimplex ω n)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (J₀ : SmoothAlmostComplexStructure I M)
    (R : ℝ) :
    ∃ δ₀ > 0, ∀ ⦃b : ℕ → orderPolytope (Fin n)⦄ ⦃w : ℕ → OnePoint ℂ → M⦄,
      (∀ k, ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) (w k)) →
      (∀ k, IsPseudoholomorphic
        (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) (σ.J (b k)) (w k)) →
      ∀ ⦃c : ℂ → OnePoint ℂ⦄, (∃ g : GL (Fin 2) ℂ, ∀ z, c z = g • (z : OnePoint ℂ)) →
      ∀ ⦃χ : ℕ → ℕ⦄ ⦃z : ℝ × ℝ⦄, z ∈ equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) R →
      ∀ ⦃η δ m : ℝ⦄,
      SmoothTwoForm.IsBubbleTreeNeck ω (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) J₀ e η δ
        (fun k y ↦ w (χ k) (c (equivRealProdCLM.symm y))) (fun _ ↦ 0) (fun _ ↦ 1) z m →
      δ ≤ δ₀ →
      SmoothTwoForm.IsAttachedBubbleTree ω (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) J₀ e η
        (fun k y ↦ w (χ k) (c (equivRealProdCLM.symm y))) (fun _ ↦ 0) (fun _ ↦ 1) z m := by
  -- The parametrization and the uniform data, as in the proof of the theorem above.
  obtain ⟨C, φ, c₁, B, _, hC, hφC, hF, hDR⟩ :=
    σ.exists_isCompact_forall_exists_tendsto_subseq_isUniformFloerData_closedBall he R
  obtain ⟨δ₀, hδ₀, hatt⟩ :=
    σ.isNondegenerate.exists_pos_forall_isAttachedBubbleTree_of_isBubbleTreeNeck_parametric
      (J₀ := J₀) (fun y ↦ he.mdifferentiableAt one_ne_zero) he_inj hC (isCompact_closedBall 0 R)
      hF
  refine ⟨δ₀, hδ₀, fun b w hw hhol c hc χ z hzR η δ m htree hδ ↦ ?_⟩
  obtain ⟨p, -, -, hpC, hφp, -⟩ := hφC b
  obtain ⟨hsm, hlin, -⟩ :=
    σ.eventually_contMDiffOn_and_isComplexLinearMap_and_integrableOn_onePoint
      (fun k ↦ hw (χ k)) (fun k ↦ hhol (χ k)) (fun k ↦ hφp (χ k)) hc
      (equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) R)
  exact hatt (p := p ∘ χ) htree hδ (.of_forall fun k ↦ hpC (χ k))
    (isOpen_ball.preimage equivRealProdCLM.symm.continuous) hDR hzR hsm hlin
    (IsConvergentRoot.zero_one z)

/-- **Attached bubble trees at the bubbling points of spheres over the simplex.** Under the
hypotheses of `exists_pos_forall_le_exists_strictMono_isBubbleTreeNeck_onePoint`, there is
`η₁ > 0` such that for every gap `η` with `0 < η ≤ η₁` there is one subsequence `χ` along which
every point `z` of `Z` in `V` carries a bubble tree of mass `m z` with mass gap `η` whose levels
are attached (`TauCeti.SmoothTwoForm.IsAttachedBubbleTree`), for the affine readings
`y ↦ w_{χ k} y`, and every point `z` of `Z'` in `V'` one of mass `m' z` for the readings
`y ↦ w_{χ k} (invChart.symm y)` at `∞`, for the zero Hamiltonians and the structure `σ.J b₀`. -/
theorem exists_pos_forall_le_exists_strictMono_isAttachedBubbleTree_onePoint
    (σ : JHSimplex ω n) (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    {b : ℕ → orderPolytope (Fin n)} {b₀ : orderPolytope (Fin n)} (hb : Tendsto b atTop (𝓝 b₀))
    {w : ℕ → OnePoint ℂ → M} (hw : ∀ k, ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) (w k))
    (hhol : ∀ k, IsPseudoholomorphic
      (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) (σ.J (b k)) (w k))
    {V V' : Set (ℝ × ℝ)} (hV : IsOpen V) (hV' : IsOpen V') {Z Z' : Finset (ℝ × ℝ)}
    {v v' : ℝ × ℝ → M} {m m' : ℝ × ℝ → ℝ}
    (hvint : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v) (V \ ↑Z))
    (hvint' : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v') (V' \ ↑Z'))
    (hm : ∀ z ∈ Z, z ∈ V → ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun k ↦ ∫ y in ball z ε,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0)
          (fun y ↦ w k (equivRealProdCLM.symm y)) y) atTop
      (𝓝 (m z + ∫ y in ball z ε \ {z}, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v y)))
    (hm' : ∀ z ∈ Z', z ∈ V' → ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun k ↦ ∫ y in ball z ε,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0)
          (fun y ↦ w k (invChart.symm (equivRealProdCLM.symm y))) y) atTop
      (𝓝 (m' z + ∫ y in ball z ε \ {z},
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v' y)))
    (hm₀ : ∀ z ∈ Z, z ∈ V → 0 < m z) (hm₀' : ∀ z ∈ Z', z ∈ V' → 0 < m' z) :
    ∃ η₁ > 0, ∀ ⦃η : ℝ⦄, 0 < η → η ≤ η₁ → ∃ χ : ℕ → ℕ, StrictMono χ ∧
      (∀ z ∈ Z, z ∈ V →
        SmoothTwoForm.IsAttachedBubbleTree ω (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (σ.J b₀) e η
          (fun k y ↦ w (χ k) (equivRealProdCLM.symm y)) (fun _ ↦ 0) (fun _ ↦ 1) z (m z)) ∧
      (∀ z ∈ Z', z ∈ V' →
        SmoothTwoForm.IsAttachedBubbleTree ω (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (σ.J b₀) e η
          (fun k y ↦ w (χ k) (invChart.symm (equivRealProdCLM.symm y))) (fun _ ↦ 0)
          (fun _ ↦ 1) z (m' z)) := by
  -- One attachment threshold for the points of both charts, over a disc of `ℂ` that holds them,
  -- and trees with neck energy below it.
  obtain ⟨R, hZR⟩ :=
    exists_subset_preimage_equivRealProdCLM_symm_ball (Z ∪ Z').finite_toSet.isBounded
  have hR {z : ℝ × ℝ} (hz : z ∈ Z ∪ Z') : z ∈ equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) R :=
    hZR (Finset.mem_coe.2 hz)
  obtain ⟨δ₀, hδ₀, hatt⟩ :=
    σ.exists_pos_forall_isAttachedBubbleTree_of_isBubbleTreeNeck_onePoint he he_inj (σ.J b₀) R
  obtain ⟨η₁, hη₁, htree⟩ := σ.exists_pos_forall_le_exists_strictMono_isBubbleTreeNeck_onePoint he
    he_inj hb hw hhol hV hV' hvint hvint' hm hm' hm₀ hm₀'
  refine ⟨min η₁ (δ₀ / 2), lt_min hη₁ (half_pos hδ₀), fun η hη hηη₁ ↦ ?_⟩
  obtain ⟨χ, hχ, hT, hT'⟩ := htree hη (hηη₁.trans (min_le_left _ _))
    ((hηη₁.trans (min_le_right _ _)).trans_lt (half_lt_self hδ₀))
  exact ⟨χ, hχ,
    fun z hz hzV ↦ hatt hw hhol (c := fun z : ℂ ↦ (z : OnePoint ℂ)) exists_forall_coe_eq_smul
      (hR (Finset.mem_union_left _ hz)) (hT z hz hzV) le_rfl,
    fun z hz hzV ↦ hatt hw hhol ⟨_, invChart_symm_eq_smul⟩ (hR (Finset.mem_union_right _ hz))
      (hT' z hz hzV) le_rfl⟩

end SymplecticGeometry.Floer.JHSimplex

end
