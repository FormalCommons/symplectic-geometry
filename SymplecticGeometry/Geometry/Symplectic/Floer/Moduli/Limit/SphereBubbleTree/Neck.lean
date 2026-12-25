/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.MovingPoint
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereBubbleTree.Limit
import SymplecticGeometry.Analysis.Convex.OrderedSimplex
import SymplecticGeometry.Geometry.Manifold.Instances.OnePoint.Basic
import SymplecticGeometry.Geometry.Symplectic.Floer.Compactness.Sphere
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeNeck.Point
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.NeckPoint
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereData
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereRootNeck
import TauCeti.Analysis.Complex.EquivRealProd

/-!
# Points in the necks of the trees of spheres of a limit in one chart

Let `w_k` be smooth spheres, pseudoholomorphic for the structures `σ.J b_k` of a family `σ` of
Floer data over the simplex, read in a map `c` that is the restriction to `ℂ` of a Möbius
transformation, in the real coordinates `Complex.equivRealProdCLM`; these are the maps of the
trees of a `SymplecticGeometry.Floer.ChartBubbleTreeLimit` in either chart of the Riemann sphere.
This file gives the limits of the values of the readings at moving points that fall in a neck of
a balanced tree `T` at a bubbling point `z`, for a gap of the tree below a threshold that depends
only on `σ`, `e` and, between levels, the structure `J₀` of the tree:

* in the neck between the limit sphere and the root level, where the points tend to `z` and their
  reading at the root tends to infinity, the values tend to the sphere of the root at `∞`; for
  the tree of `ChartBubbleTreeLimit.hasAttachedBubbleTree`, this is the value of the limit sphere
  at `z`;
* in the neck between a level `i` and a child level `j`, where the reading at `i` tends to the
  point `T.w j` at which `j` is found and the reading at `j` tends to infinity, the values tend
  to the sphere of `i` at `T.w j`, which is the sphere of `j` at `∞`.

## Main results

In the namespace `SymplecticGeometry.Floer.JHSimplex`:

* `exists_pos_forall_tendsto_sphere_root_of_chartBubbleTreeLimit`: the case of the root neck, for
  the trees at the bubbling points of a `ChartBubbleTreeLimit` of the readings;
* `exists_pos_forall_tendsto_sphere_of_parent_eq_some_onePoint`: the case between a level and a
  child level, for any balanced tree of the readings at a point of the disc of radius `2`;
* `exists_pos_forall_exists_bubbleTreeSpheres_tendsto_of_chartBubbleTreeLimit`: both cases at
  once, for the tree that `ChartBubbleTreeLimit.hasAttachedBubbleTree` gives at a bubbling point,
  with the limits read as the value of the limit sphere at `z` and the sphere of `j` at `∞`.

## Proof

The bubbling points of a `ChartBubbleTreeLimit` lie in the disc of radius `2`, so the data
`σ.J (φ p)` are taken uniform over a fixed window `C × closedBall 0 2`
(`Floer.JHSimplex.exists_isUniformFloerData_J_comp_closedBall`), with the parametrization `φ` of
`SymplecticGeometry.exists_contDiffOn_forall_exists_eq_orderPolytope`; the thresholds are those
of the neck theorems for these data, and so do not depend on the spheres.

The root case follows the proof of the library's
`Floer.JHSimplex.exists_pos_forall_tendsto_of_isBubbleLevel_onePoint`
(`SymplecticGeometry/Geometry/Symplectic/Floer/Moduli/Limit/SphereRootNeck.lean`), on this fixed
window in place of one that depends on the bubbling points: the three bounds of
`Floer.JHSimplex.eventually_setIntegral_annulus_lt_of_isBubbleLevel_onePoint` feed the library's
`TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_tendsto_of_isBubbleLevel_zero_one`
(`SymplecticGeometry/Geometry/Symplectic/Floer/Moduli/Limit/NeckPoint.lean`), for the root level
of the tree, which keeps the mass of `z` up to the gap.

The case between levels applies the library's, in the namespace `TauCeti`,
`SmoothTwoForm.IsNondegenerate.exists_pos_forall_tendsto_sphere_of_parent_eq_some_parametric`
(`SymplecticGeometry/Geometry/Symplectic/Floer/Moduli/Limit/BubbleTreeNeck/Point.lean`), which
needs converging parameters. Parameters `p_k ∈ C` with `φ p_k = b_k` converge along a further
subsequence of every subsequence, since `C` is compact; the theorem applies to the tree along it
(`TauCeti.SmoothTwoForm.BubbleTreeSpheres.compStrictMono`), and the limit along the whole
sequence follows (`Filter.tendsto_of_subseq_tendsto`).

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  the proof of Theorem 5.3.1 (the bubble tree).
-/

public section

open Complex Filter Function MeasureTheory Metric OnePoint Set Topology TauCeti
open scoped Manifold TauCeti.ComplexManifold
open SymplecticGeometry (IsConvergentRoot)

namespace SymplecticGeometry.Floer.JHSimplex

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M]
  {ω : SmoothTwoForm I M} {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {e : M → F}

/-- **Points in the root neck of a tree of a limit in one chart tend to the root sphere at `∞`.**
Let `σ` be a family of Floer data over the simplex and `e : M → F` an injective `C¹` map. There is
`δ₀ > 0` with the following property. Let `w_k` be smooth spheres, pseudoholomorphic for the
structures `σ.J b_k`, and `c` the restriction to `ℂ` of a Möbius transformation, and let `L` be a
`ChartBubbleTreeLimit` of the readings `y ↦ w_k (c y)`, for a structure `J₀`, a limit `v`, a
radius `ρ` and a gap `η < δ₀`. Let `z` be a bubbling point of `L` in the disc of radius `ρ`, and
`T` a balanced tree of spheres of the readings for `η`, with the root at `z`, centres `0`,
scales `1` and the mass of `z`, as `ChartBubbleTreeLimit.hasAttachedBubbleTree` gives. If points
`yₖ → z` have readings at the root of `T` that tend to infinity in norm, then the values of the
readings at `yₖ` tend to the sphere of the root at `∞`. -/
theorem exists_pos_forall_tendsto_sphere_root_of_chartBubbleTreeLimit (σ : JHSimplex ω n)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ₀ > 0, ∀ ⦃b : ℕ → orderPolytope (Fin n)⦄ ⦃w : ℕ → OnePoint ℂ → M⦄,
      (∀ k, ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) (w k)) →
      (∀ k, IsPseudoholomorphic
        (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) (σ.J (b k)) (w k)) →
      ∀ ⦃c : ℂ → OnePoint ℂ⦄, (∃ g : GL (Fin 2) ℂ, ∀ z, c z = g • (z : OnePoint ℂ)) →
      ∀ ⦃J₀ : SmoothAlmostComplexStructure I M⦄ ⦃δ η : ℝ⦄ ⦃v : ℂ → M⦄ ⦃ρ : ℝ⦄
        (L : ChartBubbleTreeLimit ω J₀ e δ η (fun k y ↦ w k (c (equivRealProdCLM.symm y))) v ρ),
      η < δ₀ → ∀ ⦃z : ℝ × ℝ⦄, z ∈ L.Z → z ∈ equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) ρ →
      ∀ T : SmoothTwoForm.BubbleTreeSpheres ω (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) J₀ e
          (fun k y ↦ w k (c (equivRealProdCLM.symm y))) (IsConvergentRoot z) (fun _ ↦ 0)
          (fun _ ↦ 1) z (L.m z), T.IsBalanced η →
      ∀ ⦃y : ℕ → ℝ × ℝ⦄, Tendsto y atTop (𝓝 z) →
      Tendsto (fun k ↦ ‖T.levelCoord T.root k (y k)‖) atTop atTop →
      Tendsto (fun k ↦ e (w k (c (equivRealProdCLM.symm (y k))))) atTop
        (𝓝 (e (T.sphere T.root ∞))) := by
  -- Data uniform over a fixed window `C × closedBall 0 2`, which does not depend on the spheres.
  obtain ⟨U, C, φ, hU, hCU, hC, hφ, hφC⟩ := exists_contDiffOn_forall_exists_eq_orderPolytope n
  obtain ⟨c₁, B, hF⟩ := σ.exists_isUniformFloerData_J_comp_closedBall hU hCU (hφ.of_le (by simp))
    he 2
  obtain ⟨δ₀, hδ₀, hneck⟩ :=
    σ.isNondegenerate.exists_pos_forall_tendsto_of_isBubbleLevel_zero_one
      (fun y ↦ he.mdifferentiableAt one_ne_zero) he_inj hC (isCompact_closedBall 0 2) hF
  refine ⟨δ₀, hδ₀, fun b w hw hhol c hc J₀ δ η v ρ L hη z hz hzρ T hT y hy hy' ↦ ?_⟩
  choose p hpC hφp using fun k ↦ hφC (b k)
  have hΩ : IsOpen (equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) 2) :=
    isOpen_ball.preimage equivRealProdCLM.symm.continuous
  have hΩD : equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) 2 ⊆ closedBall (0 : ℝ × ℝ) 2 := fun y hy ↦
    setOf_norm_equivRealProdCLM_symm_le_subset_closedBall 2 (mem_ball_zero_iff.1 hy).le
  -- The root level of `T` is a level of the identity rescaling at `z` that keeps the mass of `z`
  -- up to `η`.
  have hl := T.isBubbleLevel T.root
  rw [T.s_root, T.ε_root, T.w_root] at hl
  have hunit := (hT.unit T.root).2
  rw [T.mass_root] at hunit
  -- The bounds on the root neck, on the open set of the points of `L` in the disc of radius `ρ`.
  have hV : IsOpen (equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) ρ ∩
      equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) 2) :=
    (isOpen_ball.preimage equivRealProdCLM.symm.continuous).inter hΩ
  obtain ⟨hout, hann, hin⟩ :=
    σ.eventually_setIntegral_annulus_lt_of_isBubbleLevel_onePoint he.continuous he_inj hw hhol hc
      hV (L.integrableOn.mono_set (sdiff_subset_sdiff_left inter_subset_right))
      (fun z hz hzV ↦ L.tendsto_setIntegral_ball z hz hzV.1) strictMono_id hz
      ⟨hzρ, L.subset_ball hz⟩ hl
  have hy'' : Tendsto (fun k ↦ ‖(T.ε' T.root k)⁻¹ • (y k - T.s' T.root k)‖) atTop atTop := by
    simpa only [SmoothTwoForm.BubbleTreeLevels.levelCoord_def, T.s_root, T.ε_root, one_mul,
      one_smul, zero_add] using hy'
  rw [T.sphere_infty]
  exact hneck (p := p) (U := equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) 2) hl le_rfl
    (.of_forall hpC) hΩ hΩD (L.subset_ball hz)
    (.of_forall fun k ↦
      ((contMDiff_of_onePoint_of_exists_forall_eq_smul (hw k) hc).of_le (by simp)).contMDiffOn)
    (.of_forall fun k y _ ↦ by
      simpa only [hφp] using
        SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_zero_of_exists_forall_eq_smul ω
          (hhol k) hc y)
    hout (hann hunit hη) hin hy hy''

/-- **Points in the neck between a level and a child level of a tree of spheres of the readings
of spheres tend to the child's sphere at `∞`.** Let `σ` be a family of Floer data over the simplex,
`e : M → F` an injective `C¹` map and `J₀` a structure on `M`. There is `δ₀ > 0` with the
following property. Let `w_k` be smooth spheres, pseudoholomorphic for the structures `σ.J b_k`,
and `c` the restriction to `ℂ` of a Möbius transformation. Let `T` be a tree of spheres of the
readings `y ↦ w_k (c y)`, for `J₀`, with the root at a point `z` whose complex coordinate has norm
less than `2`, centres `0`, scales `1` and a mass `m`, that is balanced for a gap `η < δ₀`, and let
`i`, `j` be levels with `T.parent j = some i`. If the readings at `i` of points `yₖ` tend to the
point `T.w j` at which `j` is found, and their readings at `j` tend to infinity in norm, then the
values of the readings at `yₖ` tend to the sphere of `i` at `T.w j`, read in the complex
coordinate; that is the sphere of `j` at `∞` (`BubbleTreeSpheres.isAttached_sphere`).

The parameters `b_k` need not converge. -/
theorem exists_pos_forall_tendsto_sphere_of_parent_eq_some_onePoint (σ : JHSimplex ω n)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (J₀ : SmoothAlmostComplexStructure I M) :
    ∃ δ₀ > 0, ∀ ⦃b : ℕ → orderPolytope (Fin n)⦄ ⦃w : ℕ → OnePoint ℂ → M⦄,
      (∀ k, ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) (w k)) →
      (∀ k, IsPseudoholomorphic
        (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) (σ.J (b k)) (w k)) →
      ∀ ⦃c : ℂ → OnePoint ℂ⦄, (∃ g : GL (Fin 2) ℂ, ∀ z, c z = g • (z : OnePoint ℂ)) →
      ∀ ⦃η : ℝ⦄ ⦃z : ℝ × ℝ⦄ ⦃m : ℝ⦄, η < δ₀ → z ∈ equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) 2 →
      ∀ T : SmoothTwoForm.BubbleTreeSpheres ω (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) J₀ e
          (fun k y ↦ w k (c (equivRealProdCLM.symm y))) (IsConvergentRoot z) (fun _ ↦ 0)
          (fun _ ↦ 1) z m, T.IsBalanced η →
      ∀ ⦃i j : T.ι⦄, T.parent j = Option.some i → ∀ ⦃y : ℕ → ℝ × ℝ⦄,
      Tendsto (fun k ↦ T.levelCoord i k (y k)) atTop (𝓝 (T.w j)) →
      Tendsto (fun k ↦ ‖T.levelCoord j k (y k)‖) atTop atTop →
      Tendsto (fun k ↦ e (w k (c (equivRealProdCLM.symm (y k))))) atTop
        (𝓝 (e (T.sphere i (equivRealProdCLM.symm (T.w j))))) := by
  -- Data uniform over a fixed window `C × closedBall 0 2`, which does not depend on the spheres.
  obtain ⟨U, C, φ, hU, hCU, hC, hφ, hφC⟩ := exists_contDiffOn_forall_exists_eq_orderPolytope n
  obtain ⟨c₁, B, hF⟩ := σ.exists_isUniformFloerData_J_comp_closedBall hU hCU (hφ.of_le (by simp))
    he 2
  obtain ⟨δ₀, hδ₀, hlim⟩ :=
    σ.isNondegenerate.exists_pos_forall_tendsto_sphere_of_parent_eq_some_parametric (J₀ := J₀)
      (fun y ↦ he.mdifferentiableAt one_ne_zero) he_inj hC (isCompact_closedBall 0 2) hF
  refine ⟨δ₀, hδ₀, fun b w hw hhol c hc η z m hη hz T hT i j hij y hy hy' ↦ ?_⟩
  choose p hpC hφp using fun k ↦ hφC (b k)
  have hΩ : IsOpen (equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) 2) :=
    isOpen_ball.preimage equivRealProdCLM.symm.continuous
  have hΩD : equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) 2 ⊆ closedBall (0 : ℝ × ℝ) 2 := fun y hy ↦
    setOf_norm_equivRealProdCLM_symm_le_subset_closedBall 2 (mem_ball_zero_iff.1 hy).le
  have hP : ∀ ⦃χ : ℕ → ℕ⦄, StrictMono χ → ∀ ⦃s : ℕ → ℝ × ℝ⦄ ⦃ε : ℕ → ℝ⦄ ⦃w' : ℝ × ℝ⦄,
      IsConvergentRoot z s ε w' → IsConvergentRoot z (s ∘ χ) (ε ∘ χ) w' :=
    fun _ hχ _ _ _ h ↦ h.comp_tendsto hχ.tendsto_atTop
  -- Along a further subsequence of every subsequence, the parameters converge in `C`, and the
  -- theorem for converging parameters applies to the tree along it.
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  obtain ⟨ψ₁, -, hψ₁⟩ := strictMono_subseq_of_tendsto_atTop hns
  obtain ⟨p₀, -, ψ₂, hψ₂, hp₀⟩ := hC.tendsto_subseq fun k ↦ hpC (ns (ψ₁ (k)))
  have hχ : StrictMono (ns ∘ ψ₁ ∘ ψ₂) := hψ₁.comp hψ₂
  refine ⟨ψ₁ ∘ ψ₂, ?_⟩
  -- The tree along the subsequence has the same levels, points and spheres, and its readings
  -- are those of `T` along the subsequence.
  have hcoord (l : T.ι) (k : ℕ) (x : ℝ × ℝ) :
      (T.compStrictMono hχ (hP hχ)).levelCoord l k x = T.levelCoord l ((ns ∘ ψ₁ ∘ ψ₂) k) x :=
    -- `rw [compStrictMono_toBubbleTreeLevels]` fails here, as the index type of the levels
    -- depends on the tree; the levels of `T.compStrictMono` are by definition
    -- `T.toBubbleTreeLevels.compStrictMono`.
    T.toBubbleTreeLevels.levelCoord_compStrictMono hχ (hP hχ) l k x
  have hw' : (T.compStrictMono hχ (hP hχ)).w j = T.w j :=
    -- The same: `T.compStrictMono` keeps the tree of levels of `T`
    -- (`BubbleTreeLevels.compStrictMono_toBubbleLevelTree`), whose index type `w j` depends on.
    rfl
  have h := hlim (p := p ∘ ns ∘ ψ₁ ∘ ψ₂) (p₀ := p₀)
    (u := fun k y ↦ w ((ns ∘ ψ₁ ∘ ψ₂) k) (c (equivRealProdCLM.symm y))) hη hp₀
    (.of_forall fun k ↦ hpC _) hΩ hΩD hz
    (.of_forall fun k ↦
      ((contMDiff_of_onePoint_of_exists_forall_eq_smul (hw _) hc).of_le (by simp)).contMDiffOn)
    (.of_forall fun k y _ ↦ by
      simpa only [comp_apply, hφp] using
        SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_zero_of_exists_forall_eq_smul ω
          (hhol _) hc y)
    (.of_forall fun k ↦ (SmoothTwoForm.integrable_floerEnergyDensity_zero_of_exists_forall_eq_smul
      (hw _) hc).integrableOn)
    (T.compStrictMono hχ (hP hχ)) ((T.isBalanced_compStrictMono_iff hχ (hP hχ)).2 hT) hij
    (y := y ∘ ns ∘ ψ₁ ∘ ψ₂)
    (by simpa only [hcoord, hw', comp_def] using hy.comp hχ.tendsto_atTop)
    (by simpa only [hcoord, comp_def] using hy'.comp hχ.tendsto_atTop)
  simpa only [SmoothTwoForm.BubbleTreeSpheres.compStrictMono_sphere, hw', comp_def] using h

/-- **Points in the necks of the trees of a limit in one chart.** Let `σ` be a family of Floer data
over the simplex, `e : M → F` an injective `C¹` map and `J₀` a structure on `M`. There is
`δ₀ > 0` with the following property. Let `w_k` be smooth spheres, pseudoholomorphic for the
structures `σ.J b_k`, `c` the restriction to `ℂ` of a Möbius transformation, and `L` a
`ChartBubbleTreeLimit` of the readings `y ↦ w_k (c y)`, for `J₀`, a limit `v`, a radius `ρ` and a
gap `η < δ₀`. Then every bubbling point `z` of `L` in the disc of radius `ρ` carries a tree `T` of
spheres of the readings, with the root at `z`, centres `0`, scales `1` and the mass of `z`, that is
balanced for `η` and stable, whose spheres are attached to each other and whose root sphere takes
the value `v z` at `∞`, such that:

* points `yₖ → z` whose readings at the root tend to infinity in norm have values of the readings
  tending to `v z`;
* for levels `i`, `j` with `T.parent j = some i`, points whose readings at `i` tend to `T.w j` and
  whose readings at `j` tend to infinity in norm have values of the readings tending to the
  sphere of `j` at `∞`. -/
theorem exists_pos_forall_exists_bubbleTreeSpheres_tendsto_of_chartBubbleTreeLimit
    (σ : JHSimplex ω n) (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (J₀ : SmoothAlmostComplexStructure I M) :
    ∃ δ₀ > 0, ∀ ⦃b : ℕ → orderPolytope (Fin n)⦄ ⦃w : ℕ → OnePoint ℂ → M⦄,
      (∀ k, ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) (w k)) →
      (∀ k, IsPseudoholomorphic
        (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) (σ.J (b k)) (w k)) →
      ∀ ⦃c : ℂ → OnePoint ℂ⦄, (∃ g : GL (Fin 2) ℂ, ∀ z, c z = g • (z : OnePoint ℂ)) →
      ∀ ⦃δ η : ℝ⦄ ⦃v : ℂ → M⦄ ⦃ρ : ℝ⦄
        (L : ChartBubbleTreeLimit ω J₀ e δ η (fun k y ↦ w k (c (equivRealProdCLM.symm y))) v ρ),
      η < δ₀ → ∀ ⦃z : ℝ × ℝ⦄, z ∈ L.Z → z ∈ equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) ρ →
      ∃ T : SmoothTwoForm.BubbleTreeSpheres ω (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) J₀ e
          (fun k y ↦ w k (c (equivRealProdCLM.symm y))) (IsConvergentRoot z) (fun _ ↦ 0)
          (fun _ ↦ 1) z (L.m z),
        T.IsBalanced η ∧ T.IsStable ∧ T.IsAttached T.sphere ∧
        T.sphere T.root ∞ = v (equivRealProdCLM.symm z) ∧
        (∀ ⦃y : ℕ → ℝ × ℝ⦄, Tendsto y atTop (𝓝 z) →
          Tendsto (fun k ↦ ‖T.levelCoord T.root k (y k)‖) atTop atTop →
          Tendsto (fun k ↦ e (w k (c (equivRealProdCLM.symm (y k))))) atTop
            (𝓝 (e (v (equivRealProdCLM.symm z))))) ∧
        ∀ ⦃i j : T.ι⦄, T.parent j = Option.some i → ∀ ⦃y : ℕ → ℝ × ℝ⦄,
          Tendsto (fun k ↦ T.levelCoord i k (y k)) atTop (𝓝 (T.w j)) →
          Tendsto (fun k ↦ ‖T.levelCoord j k (y k)‖) atTop atTop →
          Tendsto (fun k ↦ e (w k (c (equivRealProdCLM.symm (y k))))) atTop
            (𝓝 (e (T.sphere j ∞))) := by
  obtain ⟨δ₁, hδ₁, hroot⟩ :=
    exists_pos_forall_tendsto_sphere_root_of_chartBubbleTreeLimit σ he he_inj
  obtain ⟨δ₂, hδ₂, hpar⟩ :=
    exists_pos_forall_tendsto_sphere_of_parent_eq_some_onePoint σ he he_inj J₀
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun b w hw hhol c hc δ η v ρ L hη z hz hzρ ↦ ?_⟩
  obtain ⟨T, hTb, hTs, hTa, hTr⟩ := hasAttachedBubbleTree_iff.1 (L.hasAttachedBubbleTree z hz hzρ)
  refine ⟨T, hTb, hTs, hTa, hTr, fun y hy hy' ↦ ?_, fun i j hij y hy hy' ↦ ?_⟩
  · rw [← hTr]
    exact hroot hw hhol hc L (hη.trans_le (min_le_left _ _)) hz hzρ T hTb hy hy'
  · rw [BubbleLevelTree.isAttached_iff.1 hTa hij]
    exact hpar hw hhol hc (hη.trans_le (min_le_right _ _)) (L.subset_ball hz) T hTb hij hy hy'

end SymplecticGeometry.Floer.JHSimplex

end
