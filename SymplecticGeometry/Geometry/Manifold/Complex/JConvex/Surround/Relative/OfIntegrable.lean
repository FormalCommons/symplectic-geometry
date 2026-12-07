/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.Relative.Basic
public import SymplecticGeometry.Geometry.Manifold.Complex.OfIntegrable
import TauCeti.LinearAlgebra.Complex.Module

/-!
# The relative J-convex surrounding where an almost complex structure is integrable

Let `J` be a smooth almost complex structure on a real manifold `M` modelled on `𝓘(ℝ, E)`,
integrable on an open set `O`, with complex manifold `N` and map `e : N → M`
(`TauCeti.SmoothAlmostComplexStructure.IntegrableModel.val`). This file states the relative
surrounding `SymplecticGeometry.IsJOrthogonallyAttached.exists_surround_eqOn_steinGerm` on `M`:
its data live on `M`, inside `O`, its plurisubharmonicity is read through `e`
(`IntegrableModel.compVal`), the attachment of the disc `ι` through its lift to `N`
(`IntegrableModel.lift`), and the complex complement `C` of the tangent image of the disc at its
centre is a real subspace of the tangent space of `M` invariant under `J`. The new function is
the extension to `M` of the function on `N`, equal to the given `φ` off `O`.

The proof applies the theorem on `N` to `φ ∘ e`, the lift of `ι`, `φ' ∘ e` and the preimages
under `e` of the given sets, and moves each hypothesis to `N` and each conclusion back to `M`:
critical points by `IsLocalDiffeomorphAt.mem_criticalPoints_comp_iff` and Hessians by
`criticalHessian_comp_apply`, for the local diffeomorphism `e`, tangent images by
`IntegrableModel.range_mfderiv_val_comp` and `IntegrableModel.toEndomorphism_comp_mfderivValEquiv`,
and sets by the open embedding `e`.

## Main results

* `SymplecticGeometry.exists_surround_eqOn_steinGerm_of_isIntegrable`.

## References

* [K. Cieliebak, Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Theorem 8.5 and the proof of Proposition 13.12.
-/

public section

open Manifold Set Filter Metric TauCeti TauCeti.SmoothAlmostComplexStructure
open scoped ContDiff Topology Pointwise

namespace SymplecticGeometry

/-- The complex complement on the side of the complex manifold. Let `L` be a real-linear
automorphism of a complex vector space `E` with `j ∘ L = L ∘ (i •)`, `T` a real subspace, and
`C` a real subspace invariant under `j` and complementary to `L T ⊔ j (L T)`. Then
`L⁻¹ C` is a complex subspace complementary to the complex span of `T`, and `L` maps the real
span of `i • T` and `L⁻¹ C` into `j (L T) ⊔ C`. -/
private theorem exists_isCompl_span_complex_of_isCompl {E : Type*} [AddCommGroup E]
    [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E] (L : E ≃ₗ[ℝ] E) (j : E →ₗ[ℝ] E)
    (hjL : ∀ v, j (L v) = L (Complex.I • v)) (T : Submodule ℝ E) {C : Submodule ℝ E}
    (hCj : ∀ v ∈ C, j v ∈ C) (hC : IsCompl (T.map L.toLinearMap ⊔ (T.map L.toLinearMap).map j) C) :
    ∃ C' : Submodule ℂ E, IsCompl (Submodule.span ℂ (T : Set E)) C' ∧
      ∀ w ∈ Submodule.span ℝ (Complex.I • (T : Set E) ∪ (C' : Set E)),
        L w ∈ (T.map L.toLinearMap).map j ⊔ C := by
  obtain ⟨C', hC'⟩ := (C.comap L.toLinearMap).exists_restrictScalars_eq_iff_I_smul_mem.2
    fun v hv ↦ by
      simp only [Submodule.mem_comap, LinearEquiv.coe_coe] at hv ⊢
      rw [← hjL]
      exact hCj _ hv
  have hC'mem (v : E) : v ∈ C' ↔ L v ∈ C := by
    rw [← Submodule.restrictScalars_mem ℝ, hC']
    rfl
  -- The points of `L⁻¹ (L T ⊔ j (L T))` are the sums `t + i • t'` with `t, t' ∈ T`.
  have hmem (v : E) : L v ∈ T.map L.toLinearMap ⊔ (T.map L.toLinearMap).map j ↔
      ∃ t ∈ T, ∃ t' ∈ T, t + Complex.I • t' = v := by
    simp only [Submodule.mem_sup, Submodule.mem_map, LinearEquiv.coe_coe]
    constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, _, ⟨_, ⟨t', ht', rfl⟩, rfl⟩, h⟩
      refine ⟨t, ht, t', ht', L.injective ?_⟩
      rw [map_add, ← hjL, h]
    · rintro ⟨t, ht, t', ht', rfl⟩
      exact ⟨L t, ⟨t, ht, rfl⟩, j (L t'), ⟨L t', ⟨t', ht', rfl⟩, rfl⟩, by rw [hjL, map_add]⟩
  obtain ⟨S, hS⟩ := ((T.map L.toLinearMap ⊔ (T.map L.toLinearMap).map j).comap
    L.toLinearMap).exists_restrictScalars_eq_iff_I_smul_mem.2 fun v hv ↦ by
      simp only [Submodule.mem_comap, LinearEquiv.coe_coe] at hv ⊢
      obtain ⟨t, ht, t', ht', rfl⟩ := (hmem v).1 hv
      refine (hmem _).2 ⟨-t', T.neg_mem ht', t, ht, ?_⟩
      rw [smul_add, smul_smul, Complex.I_mul_I, neg_one_smul, neg_add_eq_sub, sub_eq_add_neg,
        add_comm]
  have hSmem (v : E) : v ∈ S ↔ L v ∈ T.map L.toLinearMap ⊔ (T.map L.toLinearMap).map j := by
    rw [← Submodule.restrictScalars_mem ℝ, hS]
    rfl
  have hspan : Submodule.span ℂ (T : Set E) = S := by
    refine le_antisymm (Submodule.span_le.2 fun t ht ↦ (hSmem t).2 ((hmem t).2
      ⟨t, ht, 0, T.zero_mem, by rw [smul_zero, add_zero]⟩)) fun v hv ↦ ?_
    obtain ⟨t, ht, t', ht', rfl⟩ := (hmem v).1 ((hSmem v).1 hv)
    exact Submodule.add_mem _ (Submodule.subset_span ht)
      (Submodule.smul_mem _ _ (Submodule.subset_span ht'))
  refine ⟨C', ?_, fun w hw ↦ ?_⟩
  · rw [hspan, ← Submodule.isCompl_restrictScalars_iff ℝ, hS, hC']
    rw [Submodule.comap_equiv_eq_map_symm, Submodule.comap_equiv_eq_map_symm]
    exact Submodule.isCompl_map L.symm hC
  · have hle : Submodule.span ℝ (Complex.I • (T : Set E) ∪ (C' : Set E)) ≤
        ((T.map L.toLinearMap).map j ⊔ C).comap L.toLinearMap := by
      refine Submodule.span_le.2 (union_subset ?_ fun v hv ↦ ?_)
      · rintro _ ⟨t, ht, rfl⟩
        refine Submodule.mem_sup_left ⟨L t, ⟨t, ht, rfl⟩, ?_⟩
        rw [hjL]
        rfl
      · exact Submodule.mem_sup_right ((hC'mem v).1 hv)
    exact hle hw

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {J : SmoothAlmostComplexStructure 𝓘(ℝ, E) M} {O : TopologicalSpace.Opens M}

open IntegrableModel in
/-- **The J-convex surrounding relative to a Stein germ, where `J` is integrable.** Let `J` be
a smooth almost complex structure on a Hausdorff real manifold `M`, integrable on an open set
`O`, with complex manifold `N` and map `e : N → M` (`IntegrableModel.val`). Let `φ : M → ℝ` be
smooth on `O`, with `{φ ≤ δ₀} ⊆ O` compact for some `δ₀ > 0`, `φ ∘ e` strictly
plurisubharmonic over it, and no critical point in `{0 ≤ φ ≤ δ₀}`. Let `ι : F → M` be a smooth
embedding into `O` with tangent images totally real for `J`, whose lift to `N` is attached
J-orthogonally to `{φ ∘ e ≤ 0}`. Let `φ'` be smooth on `O` with `φ' ∘ e` strictly
plurisubharmonic, equal to `φ` on `{φ ≤ 0}`, with every critical point in `O` equal to `ι 0` or
in `{φ < 0}`, and with `φ' (ι x) = φ' (ι 0) * (1 - ‖x‖ ^ 2)` on `ball 0 r`, where `1 < r` and
`0 < φ' (ι 0)`. Let `ι 0` be a critical point of `φ'`, `T` the tangent image of `ι` at `0`, and
`C` a real subspace invariant under `J (ι 0)` and complementary to `T ⊔ J (ι 0) T`, such that
the critical Hessian of `φ'` at `ι 0` is negative definite on `T`, positive definite on
`J (ι 0) T ⊔ C`, and zero on `T × (J (ι 0) T ⊔ C)`. Let `a₀ < a₂ < 0`, let
`K ⊆ {a₀ ≤ φ ≤ 0}` be compact with every point `y` of `K` where
`φ' (ι 0) * (1 - r ^ 2) < φ y` in `ι '' ball 0 r`, and let `U₀` be an open set containing
`ι '' closedBall 0 1`.

Then there are an open `U` with compact closure, `ι '' closedBall 0 1 ⊆ U ⊆ U₀ ∩ O`, a smooth
`κ : ℝ → ℝ` with `κ' > 0`, `κ'' ≥ 0`, `κ = id` on `[a₀, 0]` and `κ 0 = 0`, a function
`ψ' : M → ℝ`, smooth on `O` and equal to `φ` off `O`, a level `c₀ > φ' (ι 0)` and an open
`V' ⊆ O` such that:

* `ψ' = φ'` on `V'`, which contains `ι '' closedBall 0 1`, the points of `{a₀ ≤ φ ≤ 0}` off
  `U`, and `K`;
* `ψ' = κ ∘ φ` near every point off `U` where `φ < 0`;
* `a₂ ≤ ψ'` wherever `a₂ ≤ φ`;
* `ψ' ∘ e` is strictly plurisubharmonic at every point where `ψ' ∘ e ≤ c₀`, the set
  `{x ∈ O | ψ' x ≤ c₀}` is compact, no point of `O` at the level `c₀` is a critical point of
  `ψ'`, and `{ψ' < c₀}` contains the disc and the points of `{φ ≤ 0}` off `U`;
* every critical point `x ∈ O` of `ψ'` with `ψ' x ≤ c₀` is `ι 0`, or lies off `U` and is a
  critical point of `φ` with `φ x < 0`, near which `ψ' = κ ∘ φ`. -/
theorem exists_surround_eqOn_steinGerm_of_isIntegrable (hJ : (J.restrictOpen O).IsIntegrable)
    {φ : M → ℝ} (hφ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ φ O) {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hφO : φ ⁻¹' Iic δ₀ ⊆ O)
    (hφs : ∀ p, φ (val hJ p) ≤ δ₀ → IsManifoldStrictlyPlurisubharmonicAt E (compVal hJ hφ) p)
    (hK : IsCompact (φ ⁻¹' Iic δ₀))
    (hφc : ∀ x, φ x ∈ Icc 0 δ₀ → x ∉ criticalPoints 𝓘(ℝ, E) φ) {ι : F → M}
    (hι : IsSmoothEmbedding 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ ι) (hιO : ∀ x, ι x ∈ O)
    (hιR : ∀ x, IsTotallyReal (J.toEndomorphism (ι x)).toLinearMap
      (LinearMap.range (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι x).toLinearMap))
    (h : IsJOrthogonallyAttached E (φ ∘ val hJ) (lift hJ ι hιO)) {φ' : M → ℝ} {r : ℝ}
    (hr : 1 < r) (hφ'O : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ φ' O)
    (hφ's : ∀ p, IsManifoldStrictlyPlurisubharmonicAt E (compVal hJ hφ'O) p)
    (hφ'φ : EqOn φ' φ (φ ⁻¹' Iic 0))
    (hφ'c : ∀ x ∈ O, x ∈ criticalPoints 𝓘(ℝ, E) φ' → x = ι 0 ∨ φ x < 0)
    (hφ'ι : ∀ x ∈ ball (0 : F) r, φ' (ι x) = φ' (ι 0) * (1 - ‖x‖ ^ 2)) (hφ'0 : 0 < φ' (ι 0))
    (hcrit : ι 0 ∈ criticalPoints 𝓘(ℝ, E) φ') {C : Submodule ℝ E}
    (hCJ : ∀ v ∈ C, J.toEndomorphism (ι 0) v ∈ C)
    (hC : IsCompl (LinearMap.range (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι 0).toLinearMap ⊔
      (LinearMap.range (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι 0).toLinearMap).map
        (J.toEndomorphism (ι 0)).toLinearMap) C)
    (hT : ((-(criticalHessian 𝓘(ℝ, E) φ' (ι 0)).toBilinForm.toQuadraticMap).restrict
      (LinearMap.range (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι 0).toLinearMap)).PosDef)
    (hNpos : ((criticalHessian 𝓘(ℝ, E) φ' (ι 0)).toBilinForm.toQuadraticMap.restrict
      ((LinearMap.range (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι 0).toLinearMap).map
        (J.toEndomorphism (ι 0)).toLinearMap ⊔ C)).PosDef)
    (hTN : ∀ v ∈ LinearMap.range (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι 0).toLinearMap,
      ∀ w ∈ (LinearMap.range (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι 0).toLinearMap).map
        (J.toEndomorphism (ι 0)).toLinearMap ⊔ C,
        criticalHessian 𝓘(ℝ, E) φ' (ι 0) v w = 0)
    {a₀ a₂ : ℝ} (ha₂ : a₂ ∈ Ioo a₀ 0) {K : Set M} (hKc : IsCompact K) (hKφ : K ⊆ φ ⁻¹' Icc a₀ 0)
    (hKι : ∀ y ∈ K, φ' (ι 0) * (1 - r ^ 2) < φ y → y ∈ ι '' ball 0 r)
    {U₀ : Set M} (hU₀ : IsOpen U₀) (hιU₀ : ι '' closedBall 0 1 ⊆ U₀) :
    ∃ U : Set M, IsOpen U ∧ IsCompact (closure U) ∧ ι '' closedBall 0 1 ⊆ U ∧ U ⊆ U₀ ∩ O ∧
    ∃ κ : ℝ → ℝ, ContDiff ℝ ∞ κ ∧ (∀ y, 0 < deriv κ y) ∧ (∀ y, 0 ≤ iteratedDeriv 2 κ y) ∧
      EqOn κ id (Icc a₀ 0) ∧ κ 0 = 0 ∧
    ∃ ψ' : M → ℝ, ∃ hψ' : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ ψ' O, EqOn ψ' φ (O : Set M)ᶜ ∧
    ∃ c₀ : ℝ, φ' (ι 0) < c₀ ∧
    ∃ V' : Set M, IsOpen V' ∧ V' ⊆ O ∧ EqOn ψ' φ' V' ∧
      ι '' closedBall 0 1 ∪ (φ ⁻¹' Icc a₀ 0 \ U) ⊆ V' ∧ K ⊆ V' ∧
      (∀ x ∉ U, φ x < 0 → ψ' =ᶠ[𝓝 x] κ ∘ φ) ∧ (∀ x, a₂ ≤ φ x → a₂ ≤ ψ' x) ∧
      (∀ p, ψ' (val hJ p) ≤ c₀ → IsManifoldStrictlyPlurisubharmonicAt E (compVal hJ hψ') p) ∧
      IsCompact {x | x ∈ O ∧ ψ' x ≤ c₀} ∧
      (∀ x ∈ O, ψ' x = c₀ → x ∉ criticalPoints 𝓘(ℝ, E) ψ') ∧
      ι '' closedBall 0 1 ∪ (φ ⁻¹' Iic 0 \ U) ⊆ {x | ψ' x < c₀} ∧
      ∀ x ∈ O, x ∈ criticalPoints 𝓘(ℝ, E) ψ' → ψ' x ≤ c₀ →
        x = ι 0 ∨ x ∉ U ∧ x ∈ criticalPoints 𝓘(ℝ, E) φ ∧ φ x < 0 ∧ ψ' =ᶠ[𝓝 x] κ ∘ φ := by
  classical
  have he : Topology.IsOpenEmbedding (val hJ) := isOpenEmbedding_val hJ
  have hre : range (val hJ) = O := range_val hJ
  have hcrite (f : M → ℝ) (p : (J.restrictOpen O).IntegrableModel hJ) :
      p ∈ criticalPoints 𝓘(ℝ, E) (f ∘ val hJ) ↔ val hJ p ∈ criticalPoints 𝓘(ℝ, E) f :=
    (isLocalDiffeomorph_val hJ p).mem_criticalPoints_comp_iff (by simp)
  have hmemO {x : M} (hx : x ∈ O) : ∃ p, val hJ p = x := ⟨ofModel ⟨x, hx⟩, val_ofModel hJ ⟨x, hx⟩⟩
  have heι (x : F) : val hJ (lift hJ ι hιO x) = ι x := val_lift hJ ι hιO x
  have hφ0O : φ ⁻¹' Iic 0 ⊆ O := fun x hx ↦ hφO (le_trans (a := φ x) hx hδ₀.le)
  -- The hypotheses on `N`.
  have hφN : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (φ ∘ val hJ) := coe_compVal hJ hφ ▸ (compVal hJ hφ).contMDiff
  have hφsN : ∀ p, (φ ∘ val hJ) p ≤ δ₀ →
      IsManifoldStrictlyPlurisubharmonicAt E (φ ∘ val hJ) p := by
    intro p hp
    simpa only [coe_compVal] using hφs p hp
  have hKN : IsCompact ((φ ∘ val hJ) ⁻¹' Iic δ₀) := by
    rw [preimage_comp, he.isInducing.isCompact_preimage_iff (hre ▸ hφO)]
    exact hK
  have hφcN : ∀ p, (φ ∘ val hJ) p ∈ Icc 0 δ₀ → p ∉ criticalPoints 𝓘(ℝ, E) (φ ∘ val hJ) := by
    intro p hp
    rw [hcrite]
    exact hφc _ hp
  have hιN : IsSmoothEmbedding 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ (lift hJ ι hιO) :=
    isSmoothEmbedding_lift hJ hι hιO
  have hιRN : ∀ x, IsTotallyReal
      ((ofComplexManifold E ((J.restrictOpen O).IntegrableModel hJ)).toEndomorphism
        (lift hJ ι hιO x)).toLinearMap
      (LinearMap.range (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) (lift hJ ι hιO) x).toLinearMap) := by
    intro x
    rw [← isTotallyReal_range_mfderiv_val_comp_iff hJ]
    have := hιR x
    rw [← val_comp_lift hJ ι hιO] at this
    exact this
  have hφ'N : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (φ' ∘ val hJ) :=
    coe_compVal hJ hφ'O ▸ (compVal hJ hφ'O).contMDiff
  have hφ'sN : ∀ p ∈ univ, IsManifoldStrictlyPlurisubharmonicAt E (φ' ∘ val hJ) p := by
    intro p _
    simpa only [coe_compVal] using hφ's p
  have hφ'cN : ∀ p ∈ univ, p ∈ criticalPoints 𝓘(ℝ, E) (φ' ∘ val hJ) →
      p = lift hJ ι hιO 0 ∨ (φ ∘ val hJ) p < 0 := by
    intro p _ hp
    rcases hφ'c _ (val_mem hJ p) ((hcrite _ _).1 hp) with hp | hp
    · exact .inl (val_injective hJ (hp.trans (heι 0).symm))
    · exact .inr hp
  have hφ'ιN : ∀ x ∈ ball (0 : F) r, (φ' ∘ val hJ) (lift hJ ι hιO x) =
      (φ' ∘ val hJ) (lift hJ ι hιO 0) * (1 - ‖x‖ ^ 2) := by
    intro x hx
    simp only [Function.comp_apply, heι]
    exact hφ'ι x hx
  have hφ'0N : 0 < (φ' ∘ val hJ) (lift hJ ι hιO 0) := by
    rw [Function.comp_apply, heι]
    exact hφ'0
  have hcritN : lift hJ ι hιO 0 ∈ criticalPoints 𝓘(ℝ, E) (φ' ∘ val hJ) := by
    rw [hcrite, heι]
    exact hcrit
  -- The tangent data at the centre of the disc, read through the derivative `L` of `e`.
  set p₀ := lift hJ ι hιO 0
  let L : E ≃ₗ[ℝ] E := (mfderivValEquiv hJ p₀).toLinearEquiv
  have hL (v : E) : L v = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (val hJ) p₀ v := mfderivValEquiv_apply hJ p₀ v
  have hjL (v : E) : (J.toEndomorphism (ι 0)).toLinearMap (L v) = L (Complex.I • v) := by
    have := LinearMap.congr_fun (toEndomorphism_comp_mfderivValEquiv hJ p₀) v
    rw [toEndomorphism_ofComplexManifold] at this
    rw [heι 0] at this
    exact this
  set TN : Submodule ℝ E :=
    LinearMap.range (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) (lift hJ ι hιO) 0).toLinearMap
  have hTM : LinearMap.range (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι 0).toLinearMap =
      TN.map L.toLinearMap := by
    have := range_mfderiv_val_comp hJ (I' := 𝓘(ℝ, F)) (f := lift hJ ι hιO) (x := 0)
    rw [val_comp_lift hJ ι hιO] at this
    exact this
  have hTNset : (TN : Set E) = (range (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) (lift hJ ι hιO) 0) : Set E) :=
    LinearMap.coe_range _
  obtain ⟨C', hC', hspan⟩ := exists_isCompl_span_complex_of_isCompl L _ hjL TN hCJ (hTM ▸ hC)
  rw [hTNset, ← hTM] at hspan
  rw [hTNset] at hC'
  have hφ'2 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 φ' (ι 0) :=
    (hφ'O.contMDiffAt (O.isOpen.mem_nhds (hιO 0))).of_le (by norm_cast)
  have hH (u w : TangentSpace 𝓘(ℝ, E) p₀) : criticalHessian 𝓘(ℝ, E) (φ' ∘ val hJ) p₀ u w =
      criticalHessian 𝓘(ℝ, E) φ' (ι 0) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (val hJ) p₀ u)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (val hJ) p₀ w) :=
    criticalHessian_comp_apply (heι 0) hφ'2 ((contMDiff_val hJ).contMDiffAt.of_le
      (by norm_cast)) hcrit u w
  have hLT {v : E} (hv : v ∈ (range (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) (lift hJ ι hιO) 0) : Set E)) :
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (val hJ) p₀ v ∈
        LinearMap.range (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι 0).toLinearMap := by
    have h1 : L v ∈ TN.map L.toLinearMap :=
      Submodule.mem_map_of_mem (by rwa [← SetLike.mem_coe, hTNset])
    rw [← hTM, hL] at h1
    exact h1
  have hLne {v : E} (hv : v ≠ 0) : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (val hJ) p₀ v ≠ 0 := by
    intro h0
    exact hv (L.injective (by rw [map_zero, hL]; exact h0))
  have hTN' : ((-(criticalHessian 𝓘(ℝ, E) (φ' ∘ val hJ) p₀).toBilinForm.toQuadraticMap).restrict
      (LinearMap.range (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) (lift hJ ι hιO) 0).toLinearMap)).PosDef := by
    intro v hv
    have := hT ⟨_, hLT (hTNset ▸ v.property)⟩
      (fun h0 ↦ hLne (fun h ↦ hv (Subtype.ext h)) (congrArg Subtype.val h0))
    simp only [QuadraticMap.restrict_apply, _root_.neg_apply,
      LinearMap.BilinMap.toQuadraticMap_apply, ContinuousLinearMap.toBilinForm_apply]
    rw [hH]
    exact this
  have hNposN : ((criticalHessian 𝓘(ℝ, E) (φ' ∘ val hJ) p₀).toBilinForm.toQuadraticMap.restrict
      (Submodule.span ℝ (Complex.I • (range (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) (lift hJ ι hιO) 0) : Set E) ∪
        (C' : Set E)))).PosDef := by
    intro v hv
    have := hNpos ⟨_, hL v.val ▸ hspan v.val v.property⟩
      (fun h0 ↦ hLne (fun h ↦ hv (Subtype.ext h)) (congrArg Subtype.val h0))
    simp only [QuadraticMap.restrict_apply, LinearMap.BilinMap.toQuadraticMap_apply,
      ContinuousLinearMap.toBilinForm_apply]
    rw [hH]
    exact this
  have hTNN : ∀ v ∈ range (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) (lift hJ ι hιO) 0),
      ∀ w ∈ Submodule.span ℝ
        (Complex.I • (range (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) (lift hJ ι hιO) 0) : Set E) ∪ (C' : Set E)),
        criticalHessian 𝓘(ℝ, E) (φ' ∘ val hJ) p₀ v w = 0 := by
    intro v hv w hw
    exact (hH v w).trans (hTN _ (hLT hv) _ (hL w ▸ hspan w hw))
  -- The sets on `N`.
  have hKO : K ⊆ range (val hJ) := hre ▸ fun x hx ↦ hφ0O (hKφ hx).2
  have hKcN : IsCompact (val hJ ⁻¹' K) := (he.isInducing.isCompact_preimage_iff hKO).2 hKc
  have hKιN : ∀ p ∈ val hJ ⁻¹' K, (φ' ∘ val hJ) p₀ * (1 - r ^ 2) < (φ ∘ val hJ) p →
      p ∈ lift hJ ι hιO '' ball 0 r := by
    intro p hp hlt
    rw [Function.comp_apply, Function.comp_apply, heι] at hlt
    obtain ⟨x, hx, hxe⟩ := hKι _ hp hlt
    exact ⟨x, hx, val_injective hJ (by rw [heι, hxe])⟩
  have hιU₀N : lift hJ ι hιO '' closedBall 0 1 ⊆ val hJ ⁻¹' U₀ := by
    rintro _ ⟨x, hx, rfl⟩
    rw [mem_preimage, heι]
    exact hιU₀ ⟨x, hx, rfl⟩
  obtain ⟨U, hUo, hUc, hιU, hUsub, κ, hκ, hκ', hκ'', hκid, hκ0, ψ, hψ, c₀, hc₀, V', hV'o, hψV',
      hV'sub, hKV', hψκ, ha₂ψ, hψs, hψc, hψreg, hψlt, hψcrit⟩ :=
    IsJOrthogonallyAttached.exists_surround_eqOn_steinGerm hφN hδ₀ hφsN hKN hφcN hιN hιRN h
      isOpen_univ hr (subset_univ _) hφ'N.contMDiffOn hφ'sN (fun p hp ↦ hφ'φ hp) hφ'cN hφ'ιN
      hφ'0N hcritN hC' hTN' hNposN hTNN ha₂ hKcN (fun p hp ↦ hKφ hp) hKιN
      (hU₀.preimage he.continuous) hιU₀N
  -- The conclusions on `M`, for the extension `ψM` of `ψ` by `φ`.
  set ψN : C^∞⟮𝓘(ℝ, E), (J.restrictOpen O).IntegrableModel hJ; ℝ⟯ := ⟨ψ, hψ⟩
  set ψM := extend hJ ψN φ
  have hψMe (p) : ψM (val hJ p) = ψ p := extend_val hJ ψN φ p
  have hψMcomp : ψM ∘ val hJ = ψ := funext hψMe
  have hev {p} {g : M → ℝ} (hp : ψ =ᶠ[𝓝 p] g ∘ val hJ) : ψM =ᶠ[𝓝 (val hJ p)] g := by
    rw [← he.map_nhds_eq p, EventuallyEq, eventually_map]
    filter_upwards [hp] with q hq
    rw [hψMe, hq, Function.comp_apply]
  have hcU {x : M} (hx : x ∈ O) (hxU : x ∉ val hJ '' U) : ∃ p, val hJ p = x ∧ p ∉ U := by
    obtain ⟨p, rfl⟩ := hmemO hx
    exact ⟨p, rfl, fun hp ↦ hxU ⟨p, hp, rfl⟩⟩
  have hcUc : IsCompact (val hJ '' closure U) := hUc.image he.continuous
  refine ⟨val hJ '' U, he.isOpenMap _ hUo, hcUc.of_isClosed_subset isClosed_closure
      (closure_minimal (image_mono subset_closure) hcUc.isClosed), ?_, ?_, κ, hκ, hκ', hκ'', hκid,
      hκ0, ψM, contMDiffOn_extend hJ ψN φ, fun x hx ↦ extend_of_notMem hJ ψN φ hx, c₀,
      by rwa [Function.comp_apply, heι] at hc₀, val hJ '' V', he.isOpenMap _ hV'o,
      hre ▸ image_subset_range _ _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨lift hJ ι hιO x, hιU ⟨x, hx, rfl⟩, heι x⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨(hUsub hp).1, val_mem hJ p⟩
  · rintro _ ⟨p, hp, rfl⟩
    rw [hψMe]
    exact hψV' hp
  · rintro x (⟨y, hy, rfl⟩ | ⟨hx, hxU⟩)
    · exact ⟨lift hJ ι hιO y, hV'sub (.inl ⟨y, hy, rfl⟩), heι y⟩
    · obtain ⟨p, rfl, hpU⟩ := hcU (hφ0O hx.2) hxU
      exact ⟨p, hV'sub (.inr ⟨hx, hpU⟩), rfl⟩
  · intro x hx
    obtain ⟨p, rfl⟩ := hmemO (hφ0O (hKφ hx).2)
    exact ⟨p, hKV' hx, rfl⟩
  · intro x hxU hx
    obtain ⟨p, rfl, hpU⟩ := hcU (hφ0O hx.le) hxU
    exact hev (hψκ p hpU hx)
  · intro x hx
    by_cases hxO : x ∈ O
    · obtain ⟨p, rfl⟩ := hmemO hxO
      rw [hψMe]
      exact ha₂ψ p hx
    · rw [show ψM x = φ x from extend_of_notMem hJ ψN φ hxO]
      exact hx
  · intro p hp
    rw [compVal_extend]
    exact hψs p (by rwa [hψMe] at hp)
  · have : {x | x ∈ O ∧ ψM x ≤ c₀} = val hJ '' {p | ψ p ≤ c₀} := by
      ext x
      refine ⟨fun ⟨hx, hxc⟩ ↦ ?_, ?_⟩
      · obtain ⟨p, rfl⟩ := hmemO hx
        exact ⟨p, show ψ p ≤ c₀ by rwa [← hψMe], rfl⟩
      · rintro ⟨p, hp, rfl⟩
        exact ⟨val_mem hJ p, show ψM (val hJ p) ≤ c₀ by rwa [hψMe]⟩
    rw [this]
    exact hψc.image he.continuous
  · intro x hx hxc hcr
    obtain ⟨p, rfl⟩ := hmemO hx
    rw [← hcrite, hψMcomp] at hcr
    exact isRegularValue_iff_notMem_image_criticalPoints.1 hψreg ⟨p, hcr, by rw [← hψMe, hxc]⟩
  · rintro x (⟨y, hy, rfl⟩ | ⟨hx, hxU⟩)
    · rw [mem_ofPred_eq, ← heι, hψMe]
      exact hψlt (.inl ⟨y, hy, rfl⟩)
    · obtain ⟨p, rfl, hpU⟩ := hcU (hφ0O hx) hxU
      rw [mem_ofPred_eq, hψMe]
      exact hψlt (.inr ⟨hx, hpU⟩)
  · intro x hx hcr hxc
    obtain ⟨p, rfl⟩ := hmemO hx
    rw [← hcrite, hψMcomp] at hcr
    rcases hψcrit p hcr (by rwa [← hψMe]) with rfl | ⟨hpU, hpφ, hpneg, hpκ⟩
    · exact .inl (heι 0)
    · refine .inr ⟨fun hxU ↦ hpU ?_, (hcrite _ _).1 hpφ, hpneg, hev hpκ⟩
      obtain ⟨q, hq, hqp⟩ := hxU
      rwa [← val_injective hJ hqp]

end SymplecticGeometry

end
