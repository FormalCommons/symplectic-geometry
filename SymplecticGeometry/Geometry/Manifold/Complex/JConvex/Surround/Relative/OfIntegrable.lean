/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.Attached
public import TauCeti.Geometry.Manifold.Complex.LeviForm
public import TauCeti.Geometry.Manifold.Morse.Hessian
public import SymplecticGeometry.Geometry.Manifold.Complex.OfIntegrable
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.Relative.Basic
import SymplecticGeometry.LinearAlgebra.Complex.Span
import SymplecticGeometry.LinearAlgebra.QuadraticForm.Basic
import SymplecticGeometry.LinearAlgebra.QuadraticForm.PosDef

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
`criticalHessian_comp_apply`, for the local diffeomorphism `e`, with positive definiteness pulled
back by `QuadraticMap.PosDef.comp_restrict`, tangent images by
`IntegrableModel.range_mfderiv_val_comp` and `IntegrableModel.toEndomorphism_comp_mfderivValEquiv`,
the complex complement by `Submodule.exists_isCompl_span_complex_of_isCompl`
(`LinearAlgebra/Complex/Span.lean`), and sets by the open embedding `e`, with
`IntegrableModel.extend_eventuallyEq_of_eventuallyEq_comp` and
`IntegrableModel.inter_preimage_extend` for the extension.

## Main results

* `SymplecticGeometry.exists_surround_eqOn_steinGerm_of_isIntegrable`.
* `SymplecticGeometry.isJOrthogonallyAttached_lift`: the conditions of a J-orthogonal attachment,
  stated on `M` with `J`, make the lift of the disc to `N` attached J-orthogonally to
  `{φ ∘ e ≤ 0}`.

## References

* [K. Cieliebak, Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Theorem 8.5 and the proof of Proposition 13.12.
-/

public section

open Manifold Set Filter Metric TauCeti TauCeti.SmoothAlmostComplexStructure
open scoped ContDiff Topology Pointwise

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {J : SmoothAlmostComplexStructure 𝓘(ℝ, E) M} {O : TopologicalSpace.Opens M}

omit [T2Space M] [FiniteDimensional ℝ F] in
open IntegrableModel in
/-- The data at the centre `p₀ = lift hJ ι hιO 0` of the lifted disc that the relative
surrounding on `N` asks for, read off the data at `ι 0` on `M` through the derivative of
`e : N → M` at `p₀`: a complex complement of the complex span of the tangent image of the lift,
and the definiteness and orthogonality of the critical Hessian of `φ' ∘ e` at `p₀`. -/
private theorem exists_isCompl_criticalHessian_comp_val (hJ : (J.restrictOpen O).IsIntegrable)
    {ι : F → M} (hιO : ∀ x, ι x ∈ O) {φ' : M → ℝ} (hφ'O : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ φ' O)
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
        criticalHessian 𝓘(ℝ, E) φ' (ι 0) v w = 0) :
    ∃ C' : Submodule ℂ E,
      IsCompl (Submodule.span ℂ (range (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) (lift hJ ι hιO) 0) : Set E))
        C' ∧
      ((-(criticalHessian 𝓘(ℝ, E) (φ' ∘ val hJ) (lift hJ ι hιO 0)).toBilinForm.toQuadraticMap
        ).restrict
          (LinearMap.range (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) (lift hJ ι hιO) 0).toLinearMap)).PosDef ∧
      ((criticalHessian 𝓘(ℝ, E) (φ' ∘ val hJ) (lift hJ ι hιO 0)).toBilinForm.toQuadraticMap.restrict
        (Submodule.span ℝ (Complex.I • (range (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) (lift hJ ι hιO) 0) :
          Set E) ∪ (C' : Set E)))).PosDef ∧
      ∀ v ∈ range (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) (lift hJ ι hιO) 0),
        ∀ w ∈ Submodule.span ℝ (Complex.I • (range (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) (lift hJ ι hιO) 0) :
          Set E) ∪ (C' : Set E)),
          criticalHessian 𝓘(ℝ, E) (φ' ∘ val hJ) (lift hJ ι hιO 0) v w = 0 := by
  set p₀ := lift hJ ι hιO 0
  have heι : val hJ p₀ = ι 0 := val_lift hJ ι hιO 0
  -- The derivative `L` of `e` at `p₀`, which carries multiplication by `i` to `J (ι 0)`.
  let L : E ≃ₗ[ℝ] E := (mfderivValEquiv hJ p₀).toLinearEquiv
  have hL (v : E) : L v = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (val hJ) p₀ v := mfderivValEquiv_apply hJ p₀ v
  have hjL (v : E) : (J.toEndomorphism (ι 0)).toLinearMap (L v) = L (Complex.I • v) := by
    have := LinearMap.congr_fun (toEndomorphism_comp_mfderivValEquiv hJ p₀) v
    rw [toEndomorphism_ofComplexManifold, heι] at this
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
  obtain ⟨C', hC', hspan⟩ :=
    Submodule.exists_isCompl_span_complex_of_isCompl L _ hjL TN hCJ (hTM ▸ hC)
  rw [hTNset, ← hTM] at hspan
  rw [hTNset] at hC'
  -- The critical Hessian of `φ' ∘ e` at `p₀` is that of `φ'` at `ι 0`, pulled back by `L`.
  have hφ'2 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 φ' (ι 0) :=
    (hφ'O.contMDiffAt (O.isOpen.mem_nhds (hιO 0))).of_le (by norm_cast)
  have hH (u w : E) : criticalHessian 𝓘(ℝ, E) (φ' ∘ val hJ) p₀ u w =
      criticalHessian 𝓘(ℝ, E) φ' (ι 0) (L u) (L w) := by
    rw [hL, hL]
    exact criticalHessian_comp_apply heι hφ'2 ((contMDiff_val hJ).contMDiffAt.of_le
      (by norm_cast)) hcrit u w
  have hQ : (criticalHessian 𝓘(ℝ, E) (φ' ∘ val hJ) p₀).toBilinForm.toQuadraticMap =
      (criticalHessian 𝓘(ℝ, E) φ' (ι 0)).toBilinForm.toQuadraticMap.comp L.toLinearMap :=
    QuadraticMap.ext fun v ↦ by
      simp only [LinearMap.BilinMap.toQuadraticMap_apply, ContinuousLinearMap.toBilinForm_apply]
      exact hH v v
  have hLT {v : E} (hv : v ∈ (range (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) (lift hJ ι hιO) 0) : Set E)) :
      L v ∈ LinearMap.range (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι 0).toLinearMap := by
    rw [hTM]
    exact Submodule.mem_map_of_mem (by rwa [← SetLike.mem_coe, hTNset])
  refine ⟨C', hC', ?_, ?_, fun v hv w hw ↦ (hH v w).trans (hTN _ (hLT hv) _ (hspan w hw))⟩
  · have hQ' : -(criticalHessian 𝓘(ℝ, E) (φ' ∘ val hJ) p₀).toBilinForm.toQuadraticMap =
        (-(criticalHessian 𝓘(ℝ, E) φ' (ι 0)).toBilinForm.toQuadraticMap).comp L.toLinearMap := by
      rw [hQ]
      exact (QuadraticMap.neg_comp _ _).symm
    rw [hQ']
    exact QuadraticMap.PosDef.comp_restrict hT L.toLinearMap L.injective
      fun v hv ↦ hLT (hTNset ▸ hv)
  · rw [hQ]
    exact QuadraticMap.PosDef.comp_restrict hNpos L.toLinearMap L.injective hspan

omit [T2Space M] in
/-- A disc attached `J`-orthogonally to `{φ ≤ 0}` on `M`, inside an open set `O` where `J` is
integrable, lifts to a disc attached J-orthogonally to `{φ ∘ e ≤ 0}` on the complex manifold of
`J` on `O`, with `e : N → M` its map: the conditions on values move along `e ∘ lift = ι`, and
those on derivatives along `de`, which carries `i` to `J`. -/
theorem isJOrthogonallyAttached_lift {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {J : SmoothAlmostComplexStructure 𝓘(ℝ, E) M} {O : TopologicalSpace.Opens M}
    (hJ : (J.restrictOpen O).IsIntegrable) {φ : M → ℝ} {ι : F → M} (hιO : ∀ x, ι x ∈ O)
    (hφ : ∀ x : F, ‖x‖ = 1 → MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) φ (ι x))
    (hpos : ∀ x : F, ‖x‖ < 1 → 0 < φ (ι x)) (heq : ∀ x : F, ‖x‖ = 1 → φ (ι x) = 0)
    (hrad : ∀ x : F, ‖x‖ = 1 →
      mvfderiv 𝓘(ℝ, E) φ (ι x) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι x x) < 0)
    (hker : ∀ x : F, ‖x‖ = 1 → ∀ v : F,
      mvfderiv 𝓘(ℝ, E) φ (ι x) (J.toEndomorphism (ι x) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι x v)) = 0) :
    IsJOrthogonallyAttached E (φ ∘ IntegrableModel.val hJ) (IntegrableModel.lift hJ ι hιO) := by
  have hv := IntegrableModel.val_lift hJ ι hιO
  -- The chain rule through `e` at the points of the lifted sphere.
  have hchain : ∀ x : F, ‖x‖ = 1 → ∀ w,
      mvfderiv 𝓘(ℝ, E) (φ ∘ IntegrableModel.val hJ) (IntegrableModel.lift hJ ι hιO x) w =
        mvfderiv 𝓘(ℝ, E) φ (ι x)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (IntegrableModel.val hJ) (IntegrableModel.lift hJ ι hιO x) w) :=
    fun x hx w ↦ by
      rw [mvfderiv_comp_apply _ (by rw [hv]; exact hφ x hx)
        ((IntegrableModel.contMDiff_val hJ).mdifferentiableAt (by simp)), hv]
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx v ↦ ?_⟩
  · rw [Function.comp_apply, hv]
    exact hpos x hx
  · rw [Function.comp_apply, hv]
    exact heq x hx
  · -- `rw` cannot move the vector from the tangent space at `e (lift x)` to that at `ι x`.
    rw [hchain x hx]
    exact (congrArg (mvfderiv 𝓘(ℝ, E) φ (ι x))
      (IntegrableModel.mfderiv_val_mfderiv_lift hJ hιO x)).trans_lt (hrad x hx)
  · -- `de` carries `i` to `J`.
    have hI := (isPseudoholomorphic_iff.1 (IntegrableModel.isPseudoholomorphic_val hJ)
      (IntegrableModel.lift hJ ι hιO x)).mfderiv_apply_commute
        (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) (IntegrableModel.lift hJ ι hιO) x v)
    refine (hchain x hx _).trans ?_
    refine (congrArg (mvfderiv 𝓘(ℝ, E) φ (ι x))
      ((congrArg
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (IntegrableModel.val hJ) (IntegrableModel.lift hJ ι hιO x))
        (ofComplexManifold_apply (E := E) (IntegrableModel.lift hJ ι hιO x)
          (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) (IntegrableModel.lift hJ ι hιO) x v : E)).symm).trans
        (hI.trans ?_))).trans (hker x hx v)
    exact (congrArg (fun w ↦ J.toEndomorphism (IntegrableModel.val hJ
      (IntegrableModel.lift hJ ι hιO x)) w)
        (IntegrableModel.mfderiv_val_mfderiv_lift hJ hιO v)).trans (by rw [hv])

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
  -- The tangent data at the centre of the disc.
  set p₀ := lift hJ ι hιO 0
  obtain ⟨C', hC', hTN', hNposN, hTNN⟩ :=
    exists_isCompl_criticalHessian_comp_val hJ hιO hφ'O hcrit hCJ hC hT hNpos hTN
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
  have hψMo {x} (hx : x ∉ O) : ψM x = φ x := extend_of_notMem hJ ψN φ hx
  have hcU {x : M} (hx : x ∈ O) (hxU : x ∉ val hJ '' U) : ∃ p, val hJ p = x ∧ p ∉ U := by
    obtain ⟨p, rfl⟩ := hmemO hx
    exact ⟨p, rfl, fun hp ↦ hxU ⟨p, hp, rfl⟩⟩
  have hcUc : IsCompact (val hJ '' closure U) := hUc.image he.continuous
  refine ⟨val hJ '' U, he.isOpenMap _ hUo, hcUc.of_isClosed_subset isClosed_closure
      (closure_minimal (image_mono subset_closure) hcUc.isClosed), ?_, ?_, κ, hκ, hκ', hκ'', hκid,
      hκ0, ψM, contMDiffOn_extend hJ ψN φ, fun x hx ↦ hψMo hx, c₀,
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
    exact extend_eventuallyEq_of_eventuallyEq_comp hJ φ (hψκ p hpU hx)
  · intro x hx
    by_cases hxO : x ∈ O
    · obtain ⟨p, rfl⟩ := hmemO hxO
      rw [hψMe]
      exact ha₂ψ p hx
    · rw [hψMo hxO]
      exact hx
  · intro p hp
    rw [compVal_extend]
    exact hψs p (by rwa [hψMe] at hp)
  · have : {x | x ∈ O ∧ ψM x ≤ c₀} = (O : Set M) ∩ ψM ⁻¹' Iic c₀ := by
      ext
      simp
    rw [this, inter_preimage_extend]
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
    · refine .inr ⟨fun hxU ↦ hpU ?_, (hcrite _ _).1 hpφ, hpneg,
        extend_eventuallyEq_of_eventuallyEq_comp hJ φ hpκ⟩
      obtain ⟨q, hq, hqp⟩ := hxU
      rwa [← val_injective hJ hqp]

end SymplecticGeometry

end
