/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeAttachment
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereBubbleTree.Basic
import SymplecticGeometry.Analysis.Complex.EquivRealProd
import SymplecticGeometry.Analysis.Convex.OrderedSimplex
import SymplecticGeometry.Geometry.Manifold.Instances.OnePoint.Basic
import SymplecticGeometry.Geometry.Symplectic.Floer.Compactness.Sphere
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
the mass there up to the gap has, at infinity, the value of the parent at `z'`. When moreover the
readings converge off the bubbling points to the readings of a continuous sphere `w₀`, the root of
the tree at a bubbling point `z` is attached to `w₀`: the value of `w₀` at the point of the Riemann
sphere with coordinate `z` is the limit at infinity of the root.

## Main results

In the namespace `SymplecticGeometry.Floer.JHSimplex`:

* `exists_pos_forall_tendsto_nhdsNE_of_isBubbleLevel_onePoint`: in one chart, there is `δ₀ > 0`
  such that every level at `z ∈ Z` of the rescalings at centres `0` and scales `1` whose unit disc
  keeps the mass `m z` up to a gap below `δ₀`, with limit `q'` at infinity, is attached to the
  limit `v` of the readings: `v y → q'` as `y → z`, `y ≠ z`;
* `exists_pos_forall_isAttachedBubbleTree_of_isBubbleTreeNeck_onePoint`: there is `δ₀ > 0` such
  that, in either chart, a bubble tree of the readings at a point of a given finite set with neck
  energy below `δ₀` is attached;
* `exists_pos_forall_le_exists_strictMono_isAttachedBubbleTree_onePoint`: there is `η₁ > 0` such
  that for every gap `0 < η ≤ η₁` there is one subsequence along which the bubbling points of both
  charts carry attached bubble trees of their masses with gap `η`;
* `exists_pos_forall_le_exists_strictMono_isAttachedBubbleTree_and_eq_onePoint`: the same, and if
  the readings converge off the bubbling points to the readings of a continuous sphere `w₀`, every
  level at a bubbling point whose unit disc keeps the mass up to `η`, such as the root of the tree
  there, has the value of `w₀` at that point as its limit at infinity.

The sphere `V'` of a level, as in
`TauCeti.SmoothTwoForm.IsBubbleLevel.exists_contMDiff_isPseudoholomorphic_onePoint`, has `V' ∞`
equal to the limit `q'` of the level at infinity, so the last theorem says that `V' ∞` is the value
of `w₀` at the bubbling point.

## Proof

This follows the proofs of the two theorems of
`SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.CylinderBubbleTree.Attachment`, in the
namespace `Floer.Trajectory`, which do the same for the shifted cylinders of trajectories.

The readings solve the Floer equation for the data `σ.J (φ p)`, `0`, `0` of
`SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereData` at parameters `p_k` in a
compact set `C` with `φ p_k = b_k`
(`SymplecticGeometry.exists_contDiffOn_forall_exists_eq_orderPolytope`), and these data are
uniform over `C × D` for a closed ball `D` about `0` whose interior holds the bubbling points
(`SymplecticGeometry.Floer.JHSimplex.exists_isUniformFloerData_J_comp`). In the chart
`c = (g • ·)`, the reading of `w_k` is the affine reading of the sphere `x ↦ w_k (g • x)`, which is
smooth and solves the equation on the whole plane. The levels of a tree with small neck
energy are then attached by the library's
`IsNondegenerate.exists_pos_forall_isAttachedBubbleTree_of_isBubbleTreeNeck_parametric` (in the
namespace `TauCeti.SmoothTwoForm`), with root centres `0`, root scales `1` and `c₀ = z`, and the
trees with small neck energy are those of
`exists_pos_forall_le_exists_strictMono_isBubbleTreeNeck_onePoint`.

A level of the rescalings at centres `0` and scales `1` is attached to the limit `v` of the readings
by the library's `IsNondegenerate.exists_pos_forall_tendsto_nhdsNE_of_isBubbleLevel_parametric`,
for the outer rescaling with centres `0` and scales `1` and the constant `k = 8`, fed with the
bounds of `eventually_setIntegral_annulus_lt_of_isBubbleLevel_onePoint`: these hold along any
subsequence, and their annulus starts at `2 ε'ₖ`, a quarter of `8 ε'ₖ`. The value of `w₀` at the
bubbling point is then the limit at infinity of the level, by continuity of `w₀`, read through the
injective map `e` into a Hausdorff space.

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

/-- **A root level is attached to the limit of the readings of spheres.** Let `σ`, `e`, the
spheres `w_k`, the chart `c`, the open set `V`, the finite set `Z`, the map `v` and the masses `m`
be as in `eventually_setIntegral_annulus_lt_of_isBubbleLevel_onePoint`, with `e` moreover `C¹`,
write `u_k y = w_k (c y)`, and suppose that `u_k y → v y` at every `y ∈ V \ Z`. There is `δ₀ > 0`
with the following property. Let `χ` be a subsequence, `z ∈ Z ∩ V`, and let a level of the
rescalings `y ↦ u_{χ k}(0 + 1 • y)` at `z`, for the zero Hamiltonians and a structure `J₀`, have
unit-disc energy `a` and limit `q'` at infinity. If `m z ≤ a + η` for some `η < δ₀`, then
`v y → q'` as `y → z`, `y ≠ z`.

No limit of `v` at `z` is assumed: it comes from the neck estimates. The threshold `δ₀` does not
depend on `J₀`, the subsequence or the level. -/
theorem exists_pos_forall_tendsto_nhdsNE_of_isBubbleLevel_onePoint (σ : JHSimplex ω n)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) {b : ℕ → orderPolytope (Fin n)}
    {w : ℕ → OnePoint ℂ → M} (hw : ∀ k, ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) (w k))
    (hhol : ∀ k, IsPseudoholomorphic
      (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) (σ.J (b k)) (w k))
    {c : ℂ → OnePoint ℂ} (hc : ∃ g : GL (Fin 2) ℂ, ∀ z, c z = g • (z : OnePoint ℂ))
    {V : Set (ℝ × ℝ)} (hV : IsOpen V) {Z : Finset (ℝ × ℝ)} {v : ℝ × ℝ → M} {m : ℝ × ℝ → ℝ}
    (hvint : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v) (V \ ↑Z))
    (hm : ∀ z ∈ Z, z ∈ V → ∀ᶠ ε in 𝓝[>] 0, Tendsto (fun k ↦ ∫ y in ball z ε,
        ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0)
          (fun y ↦ w k (c (equivRealProdCLM.symm y))) y) atTop
      (𝓝 (m z + ∫ y in ball z ε \ {z}, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) v y)))
    (hv : ∀ y ∈ V \ ↑Z,
      Tendsto (fun k ↦ w k (c (equivRealProdCLM.symm y))) atTop (𝓝 (v y))) :
    ∃ δ₀ > 0, ∀ ⦃χ : ℕ → ℕ⦄, StrictMono χ → ∀ ⦃z : ℝ × ℝ⦄, z ∈ Z → z ∈ V →
      ∀ ⦃J₀ : SmoothAlmostComplexStructure I M⦄ ⦃ε' : ℕ → ℝ⦄ ⦃s' : ℕ → ℝ × ℝ⦄
        ⦃Z' : Finset (ℝ × ℝ)⦄ ⦃v' : ℝ × ℝ → M⦄ ⦃q' : M⦄ ⦃m' : ℝ × ℝ → ℝ⦄ ⦃a : ℝ⦄,
      SmoothTwoForm.IsBubbleLevel ω (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) J₀ e
        (fun k y ↦ w (χ k) (c (equivRealProdCLM.symm y))) (fun _ ↦ 0) (fun _ ↦ 1) z ε' s' Z' v'
        q' m' a →
      ∀ ⦃η : ℝ⦄, m z ≤ a + η → η < δ₀ → Tendsto v (𝓝[≠] z) (𝓝 q') := by
  -- A parametrization of the simplex, parameters `p k` in a compact set `C` with
  -- `φ (p k) = b k`, and data uniform over `C × D` for a closed ball `D` whose interior holds `Z`.
  obtain ⟨U, C, φ, hU, hCU, hC, hφ, hφC⟩ := exists_contDiffOn_forall_exists_eq_orderPolytope n
  choose p hpC hφp using fun k ↦ hφC (b k)
  obtain ⟨c₀, B, hF⟩ := σ.exists_isUniformFloerData_J_comp hU (hφ.of_le (by simp)) he
  obtain ⟨S, hS⟩ := Z.finite_toSet.isBounded.subset_ball (0 : ℝ × ℝ)
  -- The threshold for the attachment of a bubble to the limit of an outer rescaling.
  obtain ⟨δ₀, hδ₀, hroot⟩ :=
    σ.isNondegenerate.exists_pos_forall_tendsto_nhdsNE_of_isBubbleLevel_parametric
      (fun y ↦ he.mdifferentiableAt one_ne_zero) he_inj hC (isCompact_closedBall 0 S)
      (hF.mono hCU (subset_univ _))
  refine ⟨δ₀, hδ₀, fun χ hχ z hz hzV J₀ ε' s' Z' v' q' m' a hl η hmη hηδ ↦ ?_⟩
  obtain ⟨hout, hann, hin⟩ :=
    σ.eventually_setIntegral_annulus_lt_of_isBubbleLevel_onePoint he.continuous he_inj hw hhol hc
      hV hvint hm hχ hz hzV hl
  -- In the chart `c = (g • ·)`, the reading of `w_k` is the affine reading of `w_k ∘ (g • ·)`.
  obtain ⟨g, hg⟩ := hc
  have hwu (k : ℕ) (z : ℂ) : w k (g • (z : OnePoint ℂ)) =
      (fun y ↦ w k (c (equivRealProdCLM.symm y))) (equivRealProdCLM z) := by
    simp only [ContinuousLinearEquiv.symm_apply_apply, hg]
  -- The neck radius `ρ`, so small that the necks eventually lie in the ball `ball 0 S`.
  obtain ⟨ρ, hρE, hρ, hρS⟩ := ((hann hmη hηδ).and (eventually_mem_nhdsWithin.and
    (eventually_nhdsGT_zero_mul_left two_pos
      (Complex.eventually_nhdsGT_eventually_forall_norm_sub_le_mem hl.tendsto_center
        (isOpen_ball.mem_nhds (hS hz)))))).exists
  replace hρ : 0 < ρ := mem_Ioi.1 hρ
  have hAΩ : ∀ᶠ k in atTop, ∀ w ∈ {w : ℂ | 8 * ε' k / 4 ≤ ‖w - equivRealProdCLM.symm (s' k)‖ ∧
      ‖w - equivRealProdCLM.symm (s' k)‖ ≤ 2 * ρ}, equivRealProdCLM w ∈ ball (0 : ℝ × ℝ) S := by
    filter_upwards [hρS] with k hk w hw
    exact hk w hw.2
  have h8 : ∀ R x : ℝ, R * (8 * x) = 8 * R * x := fun _ _ ↦ by ring
  -- Near `z`, the points other than `z` lie in `V \ Z`.
  have hZz : ∀ᶠ y in 𝓝[≠] z, y ∈ V \ ↑Z :=
    nhdsNE_of_nhdsNE_sdiff_finite (nhdsWithin_le_nhds (hV.mem_nhds hzV)) inferInstance
  -- The level is attached to the identity rescaling, of centres `0` and scales `1`, whose limit
  -- off `z` is `v`, for the bubble scale `8 ε'ₖ`.
  refine hroot (p := p ∘ χ) (Ω := fun _ ↦ ball 0 S) (k := 8) hl
    (.of_forall fun _ ↦ one_pos) hρ (by norm_num) (.of_forall fun k ↦ hpC (χ k))
    (.of_forall fun _ ↦ isOpen_ball) (.of_forall fun _ ↦ ball_subset_closedBall)
    (.of_forall fun k ↦
      ((contMDiff_of_onePoint_of_forall_smul_eq (hw (χ k)) g (hwu (χ k))).of_le
        (by simp)).contMDiffOn)
    (.of_forall fun k y _ ↦ by
      simpa only [comp_apply, hφp] using
        SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_zero_of_forall_smul_eq ω (hhol (χ k)) g
          (hwu (χ k)) y)
    ?_ ?_ (fun η' hη' ↦ ?_) (fun η' hη' ↦ ?_) ?_
  · simpa only [zero_add, one_smul, one_mul, mul_one] using hAΩ
  · filter_upwards [hρE] with k hk
    simp only [zero_add, one_smul, one_mul, mul_one]
    rwa [show 8 * ε' k / 4 = 2 * ε' k by ring]
  · filter_upwards [(tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 8)).eventually
      (hin η' hη')] with R hR
    simpa only [zero_add, one_smul, one_mul, h8, id] using hR
  · simpa only [zero_add, one_smul, mul_one] using hout η' hη'
  · -- Off `z`, the readings converge to `v`.
    filter_upwards [hZz] with y hy
    simpa only [zero_add, one_smul, comp_def] using
      ((he.continuous.tendsto _).comp (hv y hy)).comp hχ.tendsto_atTop

/-- **Bubble trees of the readings of spheres with small neck energy are attached.** Let `σ` be a
family of Floer data over the `n`-simplex on a compact boundaryless manifold `M`, `e : M → F` an
injective `C¹` map into a normed space, `w_k` smooth spheres, pseudoholomorphic for the complex
structure of the Riemann sphere and the structures `σ.J b_k`, `J₀` a structure on `M` and `Z` a
finite set. There is `δ₀ > 0` with the following property. Let `c : ℂ → OnePoint ℂ` be the
restriction to `ℂ` of a Möbius transformation, such as the affine chart or the chart
`invChart.symm` at `∞`, let `χ : ℕ → ℕ`, and write `u_k y = w_{χ k} (c y)` in the real coordinates
`Complex.equivRealProdCLM`. Then every bubble tree at a point `z ∈ Z` of the rescalings
`y ↦ u_k(0 + 1 • y)`, for the zero Hamiltonians and `J₀`, with neck energy below a threshold
`δ ≤ δ₀` (`TauCeti.SmoothTwoForm.IsBubbleTreeNeck`), is attached
(`TauCeti.SmoothTwoForm.IsAttachedBubbleTree`). -/
theorem exists_pos_forall_isAttachedBubbleTree_of_isBubbleTreeNeck_onePoint (σ : JHSimplex ω n)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) {b : ℕ → orderPolytope (Fin n)}
    {w : ℕ → OnePoint ℂ → M} (hw : ∀ k, ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) (w k))
    (hhol : ∀ k, IsPseudoholomorphic
      (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) (σ.J (b k)) (w k))
    (J₀ : SmoothAlmostComplexStructure I M) (Z : Finset (ℝ × ℝ)) :
    ∃ δ₀ > 0, ∀ ⦃c : ℂ → OnePoint ℂ⦄, (∃ g : GL (Fin 2) ℂ, ∀ z, c z = g • (z : OnePoint ℂ)) →
      ∀ ⦃χ : ℕ → ℕ⦄ ⦃z : ℝ × ℝ⦄, z ∈ Z → ∀ ⦃η δ m : ℝ⦄,
      SmoothTwoForm.IsBubbleTreeNeck ω (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) J₀ e η δ
        (fun k y ↦ w (χ k) (c (equivRealProdCLM.symm y))) (fun _ ↦ 0) (fun _ ↦ 1) z m →
      δ ≤ δ₀ →
      SmoothTwoForm.IsAttachedBubbleTree ω (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) J₀ e η
        (fun k y ↦ w (χ k) (c (equivRealProdCLM.symm y))) (fun _ ↦ 0) (fun _ ↦ 1) z m := by
  -- The parametrization, the parameters and the uniform data, as in the proof of the theorem
  -- above.
  obtain ⟨U, C, φ, hU, hCU, hC, hφ, hφC⟩ := exists_contDiffOn_forall_exists_eq_orderPolytope n
  choose p hpC hφp using fun k ↦ hφC (b k)
  obtain ⟨c₀, B, hF⟩ := σ.exists_isUniformFloerData_J_comp hU (hφ.of_le (by simp)) he
  obtain ⟨S, hS⟩ := Z.finite_toSet.isBounded.subset_ball (0 : ℝ × ℝ)
  obtain ⟨δ₀, hδ₀, hatt⟩ :=
    σ.isNondegenerate.exists_pos_forall_isAttachedBubbleTree_of_isBubbleTreeNeck_parametric
      (J₀ := J₀) (fun y ↦ he.mdifferentiableAt one_ne_zero) he_inj hC (isCompact_closedBall 0 S)
      (hF.mono hCU (subset_univ _))
  refine ⟨δ₀, hδ₀, fun c hc χ z hz η δ m htree hδ ↦ ?_⟩
  obtain ⟨g, hg⟩ := hc
  have hwu (k : ℕ) (z : ℂ) : w k (g • (z : OnePoint ℂ)) =
      (fun y ↦ w k (c (equivRealProdCLM.symm y))) (equivRealProdCLM z) := by
    simp only [ContinuousLinearEquiv.symm_apply_apply, hg]
  exact hatt (p := p ∘ χ) htree hδ (.of_forall fun k ↦ hpC (χ k)) isOpen_ball
    ball_subset_closedBall (hS hz)
    (.of_forall fun k ↦
      ((contMDiff_of_onePoint_of_forall_smul_eq (hw (χ k)) g (hwu (χ k))).of_le
        (by simp)).contMDiffOn)
    (.of_forall fun k y _ ↦ by
      simpa only [comp_apply, hφp] using
        SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_zero_of_forall_smul_eq ω (hhol (χ k)) g
          (hwu (χ k)) y)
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
  -- One attachment threshold for the points of both charts, and trees with neck energy below it.
  obtain ⟨δ₀, hδ₀, hatt⟩ :=
    σ.exists_pos_forall_isAttachedBubbleTree_of_isBubbleTreeNeck_onePoint he he_inj hw hhol
      (σ.J b₀) (Z ∪ Z')
  obtain ⟨η₁, hη₁, htree⟩ := σ.exists_pos_forall_le_exists_strictMono_isBubbleTreeNeck_onePoint he
    he_inj hb hw hhol hV hV' hvint hvint' hm hm' hm₀ hm₀'
  refine ⟨min η₁ (δ₀ / 2), lt_min hη₁ (half_pos hδ₀), fun η hη hηη₁ ↦ ?_⟩
  obtain ⟨χ, hχ, hT, hT'⟩ := htree hη (hηη₁.trans (min_le_left _ _))
    ((hηη₁.trans (min_le_right _ _)).trans_lt (half_lt_self hδ₀))
  exact ⟨χ, hχ,
    fun z hz hzV ↦ hatt (c := fun z : ℂ ↦ (z : OnePoint ℂ)) ⟨1, fun z ↦ (one_smul _ _).symm⟩
      (Finset.mem_union_left _ hz) (hT z hz hzV) le_rfl,
    fun z hz hzV ↦ hatt ⟨_, invChart_symm_eq_smul⟩ (Finset.mem_union_right _ hz)
      (hT' z hz hzV) le_rfl⟩

/-- **The root of each attached bubble tree is attached to the limit sphere.** Under the
hypotheses of `exists_pos_forall_le_exists_strictMono_isAttachedBubbleTree_onePoint`, let
`w₀ : OnePoint ℂ → M` be continuous, and suppose that, at every `y ∈ V \ Z`, the affine readings
`w_k y` converge to `v y` and `w₀ y = v y`, and that, at every `y ∈ V' \ Z'`, the readings
`w_k (invChart.symm y)` at `∞` converge to `v' y` and `w₀ (invChart.symm y) = v' y`. There is
`η₁ > 0` such that for every gap `0 < η ≤ η₁` there is one subsequence `χ` along which:

* every point `z` of `Z` in `V` carries a bubble tree of mass `m z` with mass gap `η` whose levels
  are attached, for the affine readings of the `w_{χ k}`, the zero Hamiltonians and the structure
  `σ.J b₀`; and every level at `z` of these readings, with limit `q'` at infinity, whose unit disc
  carries an energy `a` with `m z ≤ a + η`, such as the root of that tree, is attached to `w₀`:
  `w₀ z = q'`;
* likewise at every point `z` of `Z'` in `V'`, for the readings at `∞` and the masses `m'`, with
  `w₀ (invChart.symm z) = q'`.

Here `z` is read in `ℂ` through `Complex.equivRealProdCLM`. In terms of the sphere `V''` of such a
level, as in `TauCeti.SmoothTwoForm.IsBubbleLevel.exists_contMDiff_isPseudoholomorphic_onePoint`,
which has `V'' ∞ = q'`, the conclusion says that `V'' ∞` is the value of `w₀` at the bubbling
point. -/
theorem exists_pos_forall_le_exists_strictMono_isAttachedBubbleTree_and_eq_onePoint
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
    (hm₀ : ∀ z ∈ Z, z ∈ V → 0 < m z) (hm₀' : ∀ z ∈ Z', z ∈ V' → 0 < m' z)
    {w₀ : OnePoint ℂ → M} (hw₀ : Continuous w₀)
    (hv : ∀ y ∈ V \ ↑Z,
      Tendsto (fun k ↦ w k (equivRealProdCLM.symm y)) atTop (𝓝 (v y)))
    (hv' : ∀ y ∈ V' \ ↑Z',
      Tendsto (fun k ↦ w k (invChart.symm (equivRealProdCLM.symm y))) atTop (𝓝 (v' y)))
    (hw₀v : ∀ y ∈ V \ ↑Z, w₀ (equivRealProdCLM.symm y) = v y)
    (hw₀v' : ∀ y ∈ V' \ ↑Z', w₀ (invChart.symm (equivRealProdCLM.symm y)) = v' y) :
    ∃ η₁ > 0, ∀ ⦃η : ℝ⦄, 0 < η → η ≤ η₁ → ∃ χ : ℕ → ℕ, StrictMono χ ∧
      (∀ z ∈ Z, z ∈ V →
        SmoothTwoForm.IsAttachedBubbleTree ω (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (σ.J b₀) e η
          (fun k y ↦ w (χ k) (equivRealProdCLM.symm y)) (fun _ ↦ 0) (fun _ ↦ 1) z (m z) ∧
        ∀ ⦃ε' : ℕ → ℝ⦄ ⦃s' : ℕ → ℝ × ℝ⦄ ⦃Z'' : Finset (ℝ × ℝ)⦄ ⦃v'' : ℝ × ℝ → M⦄ ⦃q' : M⦄
          ⦃m'' : ℝ × ℝ → ℝ⦄ ⦃a : ℝ⦄,
          SmoothTwoForm.IsBubbleLevel ω (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (σ.J b₀) e
            (fun k y ↦ w (χ k) (equivRealProdCLM.symm y)) (fun _ ↦ 0) (fun _ ↦ 1) z ε' s' Z''
            v'' q' m'' a →
          m z ≤ a + η → w₀ (equivRealProdCLM.symm z) = q') ∧
      (∀ z ∈ Z', z ∈ V' →
        SmoothTwoForm.IsAttachedBubbleTree ω (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (σ.J b₀) e η
          (fun k y ↦ w (χ k) (invChart.symm (equivRealProdCLM.symm y))) (fun _ ↦ 0)
          (fun _ ↦ 1) z (m' z) ∧
        ∀ ⦃ε' : ℕ → ℝ⦄ ⦃s' : ℕ → ℝ × ℝ⦄ ⦃Z'' : Finset (ℝ × ℝ)⦄ ⦃v'' : ℝ × ℝ → M⦄ ⦃q' : M⦄
          ⦃m'' : ℝ × ℝ → ℝ⦄ ⦃a : ℝ⦄,
          SmoothTwoForm.IsBubbleLevel ω (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (σ.J b₀) e
            (fun k y ↦ w (χ k) (invChart.symm (equivRealProdCLM.symm y))) (fun _ ↦ 0)
            (fun _ ↦ 1) z ε' s' Z'' v'' q' m'' a →
          m' z ≤ a + η → w₀ (invChart.symm (equivRealProdCLM.symm z)) = q') := by
  -- The thresholds for the attachment of a level to the limit, in each chart.
  have hc : ∃ g : GL (Fin 2) ℂ, ∀ z : ℂ, (z : OnePoint ℂ) = g • (z : OnePoint ℂ) :=
    ⟨1, fun z ↦ (one_smul _ _).symm⟩
  obtain ⟨δr, hδr, hroot⟩ := σ.exists_pos_forall_tendsto_nhdsNE_of_isBubbleLevel_onePoint he
    he_inj hw hhol hc hV hvint hm hv
  obtain ⟨δr', hδr', hroot'⟩ := σ.exists_pos_forall_tendsto_nhdsNE_of_isBubbleLevel_onePoint he
    he_inj hw hhol ⟨_, invChart_symm_eq_smul⟩ hV' hvint' hm' hv'
  obtain ⟨η₁, hη₁, htree⟩ := σ.exists_pos_forall_le_exists_strictMono_isAttachedBubbleTree_onePoint
    he he_inj hb hw hhol hV hV' hvint hvint' hm hm' hm₀ hm₀'
  -- A limit of `v` at `z` along the punctured neighbourhoods is the value of `w₀` there, for `v`
  -- the reading of `w₀` in a chart `c = (g • ·)` off `Z`.
  have key : ∀ {c : ℂ → OnePoint ℂ}, (∃ g : GL (Fin 2) ℂ, ∀ z, c z = g • (z : OnePoint ℂ)) →
      ∀ {V : Set (ℝ × ℝ)}, IsOpen V → ∀ {Z : Finset (ℝ × ℝ)} {v : ℝ × ℝ → M},
      (∀ y ∈ V \ ↑Z, w₀ (c (equivRealProdCLM.symm y)) = v y) → ∀ {z : ℝ × ℝ}, z ∈ V →
      ∀ {q' : M}, Tendsto v (𝓝[≠] z) (𝓝 q') → w₀ (c (equivRealProdCLM.symm z)) = q' := by
    intro c hc V hV Z v hwv z hzV q' hq
    obtain ⟨g, hg⟩ := hc
    have hcont : Continuous fun y : ℝ × ℝ ↦ w₀ (c (equivRealProdCLM.symm y)) := by
      simp only [hg]
      exact hw₀.comp ((contMDiff_const_smul (I := 𝓘(ℝ, ℂ)) (n := 1) g).continuous.comp
        (continuous_coe.comp equivRealProdCLM.symm.continuous))
    have hZz : ∀ᶠ y in 𝓝[≠] z, y ∈ V \ ↑Z :=
      nhdsNE_of_nhdsNE_sdiff_finite (nhdsWithin_le_nhds (hV.mem_nhds hzV)) inferInstance
    have hq' : Tendsto (fun y : ℝ × ℝ ↦ w₀ (c (equivRealProdCLM.symm y))) (𝓝[≠] z) (𝓝 q') :=
      hq.congr' (hZz.mono fun y hy ↦ (hwv y hy).symm)
    exact he_inj (tendsto_nhds_unique
      ((he.continuous.tendsto _).comp ((hcont.tendsto z).mono_left nhdsWithin_le_nhds))
      ((he.continuous.tendsto _).comp hq'))
  have hδ : 0 < min δr δr' := lt_min hδr hδr'
  refine ⟨min η₁ (min δr δr' / 2), lt_min hη₁ (half_pos hδ), fun η hη hηη₁ ↦ ?_⟩
  have hηδ : η < min δr δr' := (hηη₁.trans (min_le_right _ _)).trans_lt (half_lt_self hδ)
  obtain ⟨χ, hχ, hT, hT'⟩ := htree hη (hηη₁.trans (min_le_left _ _))
  exact ⟨χ, hχ,
    fun z hz hzV ↦ ⟨hT z hz hzV, fun ε' s' Z'' v'' q' m'' a hl hmη ↦ key hc hV hw₀v hzV
      (hroot hχ hz hzV hl hmη (hηδ.trans_le (min_le_left _ _)))⟩,
    fun z hz hzV ↦ ⟨hT' z hz hzV, fun ε' s' Z'' v'' q' m'' a hl hmη ↦
      key ⟨_, invChart_symm_eq_smul⟩ hV' hw₀v' hzV
        (hroot' hχ hz hzV hl hmη (hηδ.trans_le (min_le_right _ _)))⟩⟩

end SymplecticGeometry.Floer.JHSimplex

end
