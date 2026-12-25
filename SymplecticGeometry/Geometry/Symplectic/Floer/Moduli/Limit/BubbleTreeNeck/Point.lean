/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Compactness.UniformData
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeNeck.Basic
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.MovingPoint
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.NeckPoint
import SymplecticGeometry.Analysis.Complex.EquivRealProd

/-!
# Points in the neck between a level of a tree of spheres and a child level

Let `uₙ` solve the Floer equation for data at parameters `pₙ → p₀` in a compact window `C`, under
the uniform hypotheses `IsNondegenerate.IsUniformFloerData` over `C × D`, on an open set `Ω ⊆ D`
that contains a point `c₀`. For a tree of spheres of the `uₙ` whose roots are
`IsConvergentRoot c₀`, and a level `j` whose parent is `i`, a point `yₙ` lies in the neck between
the two levels when its reading at `i` (`BubbleTreeLevels.levelCoord`) tends to the point `T.w j`
at which `j` is found, while its reading at `j` tends to infinity. This file shows that, for a
balanced tree with a small mass gap, the values `uₙ(yₙ)` at such points tend to the sphere of `i`
at `T.w j`, which is the sphere of `j` at `∞` (`BubbleTreeSpheres.isAttached_sphere`).

## Main results

In the namespace `TauCeti.SmoothTwoForm`:

* `IsNondegenerate.exists_pos_forall_tendsto_parent_of_isSmallNeck_parametric`: for a level whose
  root is an `IsConvergentRoot c₀`, with the bounds of `IsSmallNeck` at a point `z` for a threshold
  `δ' ≤ δ`, and a child level at `z` whose unit disc keeps the mass of `z` up to the gap, points
  in the neck between the two levels have `e (uₙ yₙ) → e (v z)`;
* `IsNondegenerate.exists_pos_forall_tendsto_sphere_of_parent_eq_some_parametric`: for a
  `BubbleTreeSpheres` for the property `IsConvergentRoot c₀` that is `BubbleTreeLevels.IsBalanced`
  for a gap below a threshold that depends only on the data, and levels `i`, `j` with
  `T.parent j = some i`, points `yₙ` with `T.levelCoord i n (yₙ) → T.w j` and
  `‖T.levelCoord j n (yₙ)‖ → ∞` have
  `e (uₙ yₙ) → e (T.sphere i (equivRealProdCLM.symm (T.w j)))`.

## Proof

The first theorem takes the hypotheses on the neck of the library's
`IsNondegenerate.exists_pos_forall_tendsto_parent_of_isBubbleLevel_parametric`
(`SymplecticGeometry/Geometry/Symplectic/Floer/Moduli/Limit/NeckPoint.lean`) from the bounds of
`IsSmallNeck`, for the child scale `8 κₙ ε''ₙ`, as the proof of the library's
`IsNondegenerate.exists_pos_forall_isAttachedChild_of_isSmallNeck_parametric`
(`SymplecticGeometry/Geometry/Symplectic/Floer/Moduli/Limit/BubbleTreeAttachment.lean`) does for
`IsNondegenerate.exists_pos_forall_eq_of_isBubbleLevel_parametric`: the composed centres of the
child tend to `c₀`, so the annuli about them eventually lie in `Ω`. The second gets the bounds of
`IsSmallNeck` at the level `i` and the point `T.w j` from `IsBubbleRootProperty.isSmallNeck`,
for the `IsNeckRootProperty` of `IsNondegenerate.exists_pos_forall_isNeckRootProperty_parametric`,
as the proof of the library's `IsNondegenerate.exists_pos_forall_isAttachedChild_parametric`
does. The level `j` is a child level of `i` at `T.w j`, and the field `unit` of
`BubbleTreeLevels.IsBalanced` says that its unit disc keeps the mass of `T.w j` up to the gap.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  the proof of Theorem 5.3.1 (the bubble tree).
-/

public section

open Complex Filter Function MeasureTheory Metric Set Topology
open scoped Manifold

open SymplecticGeometry (IsConvergentRoot)

namespace TauCeti.SmoothTwoForm

variable {E H M F P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {ω : SmoothTwoForm I M} {Ks Kt : P → ℝ × ℝ → M → ℝ}
  {J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {J₀ : SmoothAlmostComplexStructure I M}

/-- **Points in the neck between a level and a child level with small neck energy tend to the
level's value at the bubbling point, for data at parameters in a compact window.** Under the
hypotheses on the data of
`IsNondegenerate.exists_pos_forall_tendsto_parent_of_isBubbleLevel_parametric`, there is
`δ > 0` with the following property. Let `uₙ` be eventually `C³` solutions of the Floer
equation for the data at parameters `pₙ`, eventually in `C`, on an open set `Ω ⊆ D`. Let
`IsBubbleLevel … u s ε w₀ ε' s' Z v q m' a` be a level whose root is an `IsConvergentRoot` for some
`c₀ ∈ Ω`, with composed centres `cₙ = sₙ + εₙ s'ₙ` and scales `κₙ = εₙ ε'ₙ`, and let `z` be a point
at which the neck between the level and its children has the bounds of `IsSmallNeck`, with
threshold `δ' ≤ δ` for the annulus. Let a child level at `z` have centres `s''ₙ`, scales `ε''ₙ`
and unit-disc energy `a''` with `m' z ≤ a'' + η`, and let `yₙ` be points with
`κₙ⁻¹ (yₙ - cₙ) → z` and `‖(κₙ ε''ₙ)⁻¹ (yₙ - (cₙ + κₙ s''ₙ))‖ → ∞`. Then `e (uₙ yₙ) → e (v z)`. -/
theorem IsNondegenerate.exists_pos_forall_tendsto_parent_of_isSmallNeck_parametric
    (hω : ω.IsNondegenerate) {e : M → F} (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x)
    (he_inj : Injective e) {W : Set (P × (ℝ × ℝ))} {C : Set P} {D : Set (ℝ × ℝ)} (hC : IsCompact C)
    (hD : IsCompact D) {c B : ℝ} (hF : hω.IsUniformFloerData e J Ks Kt W C D c B) :
    ∃ δ > 0, ∀ ⦃p : ℕ → P⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃s : ℕ → ℝ × ℝ⦄
      ⦃ε : ℕ → ℝ⦄ ⦃w₀ : ℝ × ℝ⦄ ⦃ε' : ℕ → ℝ⦄ ⦃s' : ℕ → ℝ × ℝ⦄ ⦃Z : Finset (ℝ × ℝ)⦄
      ⦃v : ℝ × ℝ → M⦄ ⦃q : M⦄ ⦃m' : ℝ × ℝ → ℝ⦄ ⦃a η δ' : ℝ⦄ ⦃c₀ z : ℝ × ℝ⦄ ⦃ε'' : ℕ → ℝ⦄
      ⦃s'' : ℕ → ℝ × ℝ⦄ ⦃Z'' : Finset (ℝ × ℝ)⦄ ⦃v'' : ℝ × ℝ → M⦄ ⦃q'' : M⦄
      ⦃m'' : ℝ × ℝ → ℝ⦄ ⦃a'' : ℝ⦄ ⦃y : ℕ → ℝ × ℝ⦄,
      IsBubbleLevel ω (fun n ↦ Ks (p n)) (fun n ↦ Kt (p n)) J₀ e u s ε w₀ ε' s' Z v q m' a →
      IsConvergentRoot c₀ s ε w₀ →
      IsSmallNeck ω (fun n ↦ Ks (p n)) (fun n ↦ Kt (p n)) J₀ e η δ' u s ε ε' s' v m' z →
      δ' ≤ δ → (∀ᶠ n in atTop, p n ∈ C) → IsOpen Ω → Ω ⊆ D → c₀ ∈ Ω →
      (∀ᶠ n in atTop, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u n) Ω) →
      (∀ᶠ n in atTop, ∀ y ∈ Ω, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J (p n) y (u n y)) (ω.perturbedMFDeriv (Ks (p n)) (Kt (p n)) (u n) y).toLinearMap) →
      IsBubbleLevel ω (fun n ↦ Ks (p n)) (fun n ↦ Kt (p n)) J₀ e u (fun n ↦ s n + ε n • s' n)
        (fun n ↦ ε n * ε' n) z ε'' s'' Z'' v'' q'' m'' a'' →
      m' z ≤ a'' + η →
      Tendsto (fun n ↦ (ε n * ε' n)⁻¹ • (y n - (s n + ε n • s' n))) atTop (𝓝 z) →
      Tendsto (fun n ↦ ‖(ε n * ε' n * ε'' n)⁻¹ •
        (y n - (s n + ε n • s' n + (ε n * ε' n) • s'' n))‖) atTop atTop →
      Tendsto (fun n ↦ e (u n (y n))) atTop (𝓝 (e (v z))) := by
  obtain ⟨δ, hδ, hlim⟩ :=
    hω.exists_pos_forall_tendsto_parent_of_isBubbleLevel_parametric (J₀ := J₀) he he_inj hC hD hF
  refine ⟨δ, hδ, fun p u Ω s ε w₀ ε' s' Z v q m' a η δ' c₀ z ε'' s'' Z'' v'' q'' m'' a'' y hlevel
    hP hneck hδ' hp hΩ hΩD hc₀ hu hfl hc hmη hy hy' ↦ ?_⟩
  have h8 : ∀ R x : ℝ, R * (8 * x) = 8 * R * x := fun _ _ ↦ by ring
  have h84 : ∀ x : ℝ, 8 * x / 4 = 2 * x := fun _ ↦ by ring
  -- The composed scales `κₙ = εₙ ε'ₙ` tend to `0⁺`, and the root of the child level at `z` is
  -- again an `IsConvergentRoot` for `c₀`.
  have hκ := (hlevel.tendsto_mul_scale_and_tendsto_add_smul hP).1
  have hPc := hlevel.isConvergentRoot hP
  obtain ⟨ρ, hρE, hρ⟩ := ((hneck.annulus hc hmη).and self_mem_nhdsWithin).exists
  -- The composed centres `σₙ = cₙ + κₙ s''ₙ` of the child tend to `c₀`, so the annuli about them
  -- of radii at most `2 ρ κₙ` eventually lie in `Ω`.
  have hAΩ : ∀ᶠ n in atTop, ∀ w ∈ {w : ℂ | 8 * (ε n * ε' n * ε'' n) / 4 ≤
      ‖w - equivRealProdCLM.symm (s n + ε n • s' n + (ε n * ε' n) • s'' n)‖ ∧
      ‖w - equivRealProdCLM.symm (s n + ε n • s' n + (ε n * ε' n) • s'' n)‖ ≤
        2 * (ρ * (ε n * ε' n))}, equivRealProdCLM w ∈ Ω :=
    (Complex.eventually_forall_norm_sub_le_mem
      (hc.tendsto_mul_scale_and_tendsto_add_smul (hPc z)).2
      (by simpa using ((tendsto_nhds_of_tendsto_nhdsWithin hκ).const_mul ρ).const_mul 2)
      (hΩ.mem_nhds hc₀)).mono fun _ hn w hw ↦ hn w hw.2
  refine hlim hlevel hc hP.eventually_pos hρ (by norm_num : (0 : ℝ) < 8) hp
    (.of_forall fun _ ↦ hΩ) (.of_forall fun _ ↦ hΩD) hu hfl hAΩ ?_ (fun η' hη' ↦ ?_)
    (hneck.outer hc) hy hy'
  · filter_upwards [hρE] with n hn
    simp only [h84]
    exact hn.trans_le hδ'
  · filter_upwards [(tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 8)).eventually
      (hneck.inner hc η' hη')] with R hR
    simpa only [h8, id] using hR

/-- **Points in the neck between a level of a balanced tree of spheres and a child level tend to
the sphere of the child at `∞`, for data at converging parameters in a compact window.** With the
Floer data of `IsNondegenerate.exists_pos_forall_isAttached_sphere_parametric`, there is `δ₀ > 0`
with the following property. Let `uₙ` be maps that, for all large `n`, are `C³` on an open set
`Ω ⊆ D` and solve the Floer equation there for the data at parameters `pₙ → p₀`, eventually in
`C`, with energy densities eventually integrable on `Ω`, and let `c₀ ∈ Ω` and `η < δ₀`. Let `T`
be a `BubbleTreeSpheres` for the property `IsConvergentRoot c₀` of the roots that is
`BubbleTreeLevels.IsBalanced` for `η`, and let `i` and `j` be levels with `T.parent j = some i`.
If points `yₙ` of the plane, read at `i` (`BubbleTreeLevels.levelCoord`), tend to the point
`T.w j` at which `j` is found, and their readings at `j` tend to infinity in norm, then
`e (uₙ yₙ)` tends to `e` of the sphere of `i` at `T.w j`, read in the complex coordinate. That
value is the sphere of `j` at `∞`, by `BubbleTreeSpheres.isAttached_sphere`. -/
theorem IsNondegenerate.exists_pos_forall_tendsto_sphere_of_parent_eq_some_parametric
    (hω : ω.IsNondegenerate) {e : M → F} (he : ∀ x, MDifferentiableAt I 𝓘(ℝ, F) e x)
    (he_inj : Injective e) {W : Set (P × (ℝ × ℝ))} {C : Set P} {D : Set (ℝ × ℝ)} (hC : IsCompact C)
    (hD : IsCompact D) {c B : ℝ} (hF : hω.IsUniformFloerData e J Ks Kt W C D c B) :
    ∃ δ₀ > 0, ∀ ⦃p : ℕ → P⦄ ⦃p₀ : P⦄ ⦃u : ℕ → ℝ × ℝ → M⦄ ⦃Ω : Set (ℝ × ℝ)⦄ ⦃η : ℝ⦄
      ⦃c₀ : ℝ × ℝ⦄ ⦃s₀ : ℕ → ℝ × ℝ⦄ ⦃ε₀ : ℕ → ℝ⦄ ⦃w₀ : ℝ × ℝ⦄ ⦃m : ℝ⦄, η < δ₀ →
      Tendsto p atTop (𝓝 p₀) → (∀ᶠ n in atTop, p n ∈ C) → IsOpen Ω → Ω ⊆ D → c₀ ∈ Ω →
      (∀ᶠ n in atTop, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (u n) Ω) →
      (∀ᶠ n in atTop, ∀ y ∈ Ω, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J (p n) y (u n y)) (ω.perturbedMFDeriv (Ks (p n)) (Kt (p n)) (u n) y).toLinearMap) →
      (∀ᶠ n in atTop, IntegrableOn (ω.floerEnergyDensity (Ks (p n)) (Kt (p n)) (u n)) Ω) →
      ∀ (T : BubbleTreeSpheres ω (fun n ↦ Ks (p n)) (fun n ↦ Kt (p n)) J₀ e u
        (IsConvergentRoot c₀) s₀ ε₀ w₀ m), T.IsBalanced η →
      ∀ ⦃i j : T.ι⦄, T.parent j = some i → ∀ ⦃y : ℕ → ℝ × ℝ⦄,
      Tendsto (fun n ↦ T.levelCoord i n (y n)) atTop (𝓝 (T.w j)) →
      Tendsto (fun n ↦ ‖T.levelCoord j n (y n)‖) atTop atTop →
      Tendsto (fun n ↦ e (u n (y n))) atTop
        (𝓝 (e (T.sphere i (equivRealProdCLM.symm (T.w j))))) := by
  obtain ⟨δ₁, hδ₁, hP⟩ := hω.exists_pos_forall_isNeckRootProperty_parametric he he_inj hC hD hF
  obtain ⟨δ₂, hδ₂, hlim⟩ :=
    hω.exists_pos_forall_tendsto_parent_of_isSmallNeck_parametric (J₀ := J₀) he he_inj hC hD hF
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun p p₀ u Ω η c₀ s₀ ε₀ w₀ m hη hp hpC hΩ hΩD hc₀ hu hfl
    hint T hT i j hij y hy hy' ↦ ?_⟩
  have hPη := hP (J₀ := J₀) (hη.trans_le (min_le_left _ _)) hp hpC hΩ hΩD hc₀ hu hfl hint
  have hJt : ∀ᶠ n in atTop, ∀ y ∈ Ω, ∀ x, (hω.symplecticFormAt x).Tames (J (p n) y x) :=
    hpC.mono fun n hn y hy x ↦ hF.tames _ hn y (hΩD hy) x
  -- The bounds of `IsSmallNeck` on the necks below the level `i` at `T.w j`, with threshold
  -- `min δ₁ δ₂`, as in `IsNondegenerate.exists_pos_forall_isAttachedChild_parametric`.
  have hsn := hPη.isSmallNeck hη (fun _ _ _ _ _ _ _ _ _ _ hc hPc ↦ .of_forall
    (hc.eventually_integrableOn_floerEnergyDensity_ball_of_isConvergentRoot hω (hΩ.mem_nhds hc₀)
      hJt hfl hint hPc)) (T.isBubbleLevel i) (T.prop i) (T.mapsTo_w i hij)
  -- The level `j` is a child level of `i` at `T.w j`, whose unit disc keeps the mass of `T.w j`
  -- up to `η`.
  have hc := T.isBubbleLevel j
  rw [T.s_eq_of_parent_eq_some hij, T.ε_eq_of_parent_eq_some hij] at hc
  have hunit : T.m' i (T.w j) ≤ T.a j + η := by
    rw [← T.mass_eq_of_parent_eq_some hij]
    exact (hT.unit j).2
  simp only [BubbleTreeLevels.levelCoord_def, T.s_eq_of_parent_eq_some hij,
    T.ε_eq_of_parent_eq_some hij] at hy hy'
  rw [T.sphere_coe, ContinuousLinearEquiv.apply_symm_apply]
  exact hlim (T.isBubbleLevel i) (T.prop i) hsn (min_le_right _ _) hpC hΩ hΩD hc₀ hu hfl hc hunit
    hy hy'

end TauCeti.SmoothTwoForm

end
