/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Handle.SteinGerm
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.Relative.OfIntegrable
import SymplecticGeometry.Geometry.Symplectic.Weinstein.Handle.Cobordism
import SymplecticGeometry.Geometry.Symplectic.Weinstein.Handle.LevelDisc
import SymplecticGeometry.Geometry.Symplectic.Weinstein.Stein.Union

/-!
# The relative surrounding at the end of the Stein germ along the stable disc

Let `(σ, X, f)` be a Weinstein structure, Stein for `J₀` near `{f ≤ 0}`, and `p` a
nondegenerate critical point of `f` with `f p > 0`. The theorem
`IsWeinsteinStructure.exists_isWeinsteinHomotopy_isSteinStructureOn_nhds_stableDisc`
(`Handle/SteinGerm.lean`) deforms it to a structure `E = (ωE, XE, fE)` that is Stein for an
almost complex structure `J'` near the stable disc of `p` and near `{f ≤ 0}`. This file applies
the relative J-convex surrounding `exists_surround_eqOn_steinGerm_of_isIntegrable` to `J'` on an
open set `O₇` where it is integrable: the union of a neighbourhood `W₁` of `{f ≤ 0}`, where
`J' = J₀`, and a neighbourhood `W₂` of the closed disc of radius `R > 1`, where `E` is Stein.
It gives a function `ψ'`, a level `c₀ > f p` and a Stein structure `(σS, XS, ψ')` on an open set
`W`, which agrees with `E` on an open set around `{f < -2ε}`, the lower part `Δ⁻` of the stable
set of `p`, and the closed unit disc, and whose critical points below `c₀` are critical points
of `fE` with their stable sets for `E` in that set. These are the data that
`IsWeinsteinStructure.exists_conjugation` (`Handle/Conjugation.lean`) reads.

## Main results

* `SymplecticGeometry.IsWeinsteinStructure.exists_isWeinsteinHomotopy_eqOn_steinSurround`.

## References

* [K. Cieliebak, Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Theorem 8.5 and the proof of Proposition 13.12.
-/

public section

open scoped Manifold ContDiff Topology

open Module TauCeti TauCeti.SmoothAlmostComplexStructure

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

open Metric in
/-- **The relative J-convex surrounding at the end of the Stein germ along the stable disc.**
Under the hypotheses of
`IsWeinsteinStructure.exists_isWeinsteinHomotopy_isSteinStructureOn_nhds_stableDisc`, with
levels `a₁ < a₂ < -3ε` such that `p` is the only critical point of `f` in
`f ⁻¹' [a₁, f p + ε]`, its conclusion holds, with end structure `E = (ωE, XE, fE)`, and
moreover there are a function `ψ'`, a level `c₀ > f p`, an open set `W` and a Stein structure
`(σS, XS, ψ')` for `J'` on `W` with `{x ∈ W | ψ' x ≤ c₀}` compact, and an open set `O₈ ⊆ W`
around `{f < -2ε}`, `Δ⁻` and the closed unit disc, such that

* `(σS, XS, ψ')` equals `E` over `O₈`;
* `ψ' < -2ε` exactly where `f < -2ε`;
* each critical point `q ∈ W` of `ψ'` with `ψ' q ≤ c₀` is a critical point of `fE` whose stable
  set for `XE` lies in `O₈`. -/
theorem IsWeinsteinStructure.exists_isWeinsteinHomotopy_eqOn_steinSurround
    [T2Space M] {σ : SmoothTwoForm 𝓘(ℝ, E) M} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}
    {f : M → ℝ} (hW : IsWeinsteinStructure σ X f) {J₀ : SmoothAlmostComplexStructure 𝓘(ℝ, E) M}
    {O : TopologicalSpace.Opens M} (hS : IsSteinStructureOn J₀ σ X f O)
    (hO : f ⁻¹' Set.Iic 0 ⊆ O) {p : M} (hpf : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p)
    (hp : 0 < f p) {a₁ a₂ : ℝ} (ha : a₁ < a₂) {ε : ℝ} (hε : 0 < ε) (hεp : ε < f p)
    (ha₂ : a₂ < -3 * ε)
    (hc : criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' Set.Icc a₁ (f p + ε) ⊆ {p}) :
    ∃ (ωt : unitInterval → SmoothTwoForm 𝓘(ℝ, E) M)
      (Xt : unitInterval → (x : M) → TangentSpace 𝓘(ℝ, E) x) (ft : unitInterval → M → ℝ),
      ∃ hH : IsWeinsteinHomotopy ωt Xt ft, ωt 0 = σ ∧ Xt 0 = X ∧ ft 0 = f ∧
    ∃ C : Set M, IsCompact C ∧ (∀ x ∈ C, -ε < f x) ∧
      (∀ t, ∀ x ∉ C, (ωt t).val x = σ.val x ∧ Xt t x = X x ∧ ft t x = f x) ∧
      (∀ t, criticalPoints 𝓘(ℝ, E) (ft t) ⊆ criticalPoints 𝓘(ℝ, E) f) ∧
      (∀ t, ft t '' C ⊆ Set.Ioo (-ε) (f p + ε)) ∧
      (∀ c, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f c → c ∉ Set.Ioo (-ε) (f p + ε) →
        ∀ t, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (ft t) c) ∧
    ∃ (σ₁ : SmoothTwoForm 𝓘(ℝ, E) M) (X₁ : (x : M) → TangentSpace 𝓘(ℝ, E) x) (f₁ : M → ℝ)
      (hW₁ : IsWeinsteinStructure σ₁ X₁ f₁),
    ∃ K ⊆ C, IsCompact K ∧ (∀ x ∈ K, 0 < f x) ∧ (∀ x ∈ K, 0 < f₁ x) ∧
      (∀ x ∉ K, σ₁.val x = σ.val x ∧ X₁ x = X x ∧ f₁ x = f x) ∧
      IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f₁ p ∧ f₁ p = f p ∧
    ∃ k : ℕ, manifoldMorseIndex 𝓘(ℝ, E) f p = k ∧ manifoldMorseIndex 𝓘(ℝ, E) f₁ p = k ∧
    ∃ (ι : EuclideanSpace ℝ (Fin k) → M) (r : ℝ),
      Manifold.IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, E) (⊤ : ℕ∞) ι ∧
      ι 0 = p ∧ 1 < r ∧ ι '' ball 0 r ⊆ hW₁.flow.stableSet p ∧
      (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin k)) r, f₁ (ι x) = f p * (1 - ‖x‖ ^ 2)) ∧
      hW₁.flow.stableSet p ∩ f₁ ⁻¹' Set.Ici 0 = ι '' closedBall 0 1 ∧
      IsCompact (hW₁.flow.stableSet p ∩ f₁ ⁻¹' Set.Icc a₂ 0) ∧
    ∃ N' : Set M, IsOpen N' ∧ hW₁.flow.stableSet p ∩ f₁ ⁻¹' Set.Icc a₂ 0 ⊆ N' ∧ p ∈ N' ∧
      ι '' sphere 0 1 ⊆ N' ∧
      (∀ x ∈ N', (ωt 1).val x = σ₁.val x ∧ Xt 1 x = X₁ x ∧ ft 1 x = f₁ x) ∧
    ∃ (J' : SmoothAlmostComplexStructure 𝓘(ℝ, E) M) (U' : TopologicalSpace.Opens M),
      (∃ C₁ : Submodule ℝ E, (∀ v ∈ C₁, J'.toEndomorphism p v ∈ C₁) ∧
        IsCompl ((mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, E) ι 0 :
            EuclideanSpace ℝ (Fin k) →L[ℝ] E).range ⊔
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, E) ι 0 :
            EuclideanSpace ℝ (Fin k) →L[ℝ] E).range.map
              (J'.toEndomorphism p : E →L[ℝ] E).toLinearMap) C₁ ∧
        (∀ v ∈ Set.range (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, E) ι 0 :
            EuclideanSpace ℝ (Fin k) →L[ℝ] E), v ≠ 0 → criticalHessian 𝓘(ℝ, E) f₁ p v v < 0) ∧
        (∀ v ∈ Submodule.span ℝ ((J'.toEndomorphism p : E →L[ℝ] E) ''
            Set.range (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, E) ι 0 :
              EuclideanSpace ℝ (Fin k) →L[ℝ] E) ∪ (C₁ : Set E)), v ≠ 0 →
          0 < criticalHessian 𝓘(ℝ, E) f₁ p v v) ∧
        (∀ v ∈ Set.range (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, E) ι 0 :
            EuclideanSpace ℝ (Fin k) →L[ℝ] E),
          ∀ w ∈ Submodule.span ℝ ((J'.toEndomorphism p : E →L[ℝ] E) ''
            Set.range (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, E) ι 0 :
              EuclideanSpace ℝ (Fin k) →L[ℝ] E) ∪ (C₁ : Set E)),
          criticalHessian 𝓘(ℝ, E) f₁ p v w = 0)) ∧
      ι '' closedBall 0 1 ⊆ U' ∧ N' ⊆ U' ∧ IsSteinStructureOn J' (ωt 1) (Xt 1) (ft 1) U' ∧
      (∀ x ∈ ι '' closedBall 0 1, Xt 1 x = X₁ x ∧ ft 1 x = f₁ x) ∧
      ∃ G' : Set M, IsOpen G' ∧ hW₁.flow.stableSet p ∩ f₁ ⁻¹' Set.Icc a₂ 0 ⊆ G' ∧
        f ⁻¹' Set.Iic 0 ⊆ G' ∧ (∀ x ∈ G', J'.toEndomorphism x = J₀.toEndomorphism x) ∧
    ∃ (ψ' : M → ℝ) (c₀ : ℝ), f p < c₀ ∧
    ∃ (W : TopologicalSpace.Opens M) (σS : SmoothTwoForm 𝓘(ℝ, E) W)
      (XS : (x : W) → TangentSpace 𝓘(ℝ, E) x),
      IsSteinStructureOn (J'.restrictOpen W) σS XS (ψ' ∘ Subtype.val) ⊤ ∧
      IsCompact {x : W | ψ' x ≤ c₀} ∧
    ∃ O₈ : Set M, IsOpen O₈ ∧ O₈ ⊆ W ∧
      f ⁻¹' Set.Iio (-2 * ε) ∪ (hW₁.flow.stableSet p ∩ f₁ ⁻¹' Set.Icc a₂ 0) ∪
        ι '' closedBall 0 1 ⊆ O₈ ∧
      (∀ x : W, (x : M) ∈ O₈ →
        σS.val x = (ωt 1).val x ∧ XS x = Xt 1 x ∧ ψ' x = ft 1 x) ∧
      {x | ψ' x < -2 * ε} = {x | f x < -2 * ε} ∧
      ∀ q ∈ criticalPoints 𝓘(ℝ, E) (ψ' ∘ Subtype.val : W → ℝ) ∩ {x | ψ' x ≤ c₀},
        (q : M) ∈ criticalPoints 𝓘(ℝ, E) (ft 1) ∧
          (hH.isWeinsteinStructure 1).flow.stableSet q ⊆ O₈ := by
  have ha₂0 : a₂ < 0 := by linarith
  have hc' : criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' Set.Ico a₁ (f p) = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun x ⟨hx, hxa⟩ ↦ ?_
    obtain rfl : x = p := hc ⟨hx, hxa.1, by linarith [hxa.2]⟩
    exact lt_irrefl _ hxa.2
  obtain ⟨ωt, Xt, ft, hH, hω0, hX0, hf0, C, hC, hCf, hCfix, hCcrit, hCim, hreg, σ₁, X₁, f₁, hW₁,
    K₁, hK₁C, hK₁, hK₁f, hK₁f₁, hK₁fix, hnd₁, hp₁, k, hidx, hidx₁, ι, r, hι, hι0, hr, hιs, hιf,
    hιc, hΔc, N', hN', hΔN', hpN', hsN', hN'fix, J', U', hHess, hιU', hN'U', hSU', hιE, G', hG',
    hΔG', hfG', hJG'⟩ :=
    hW.exists_isWeinsteinHomotopy_isSteinStructureOn_nhds_stableDisc hS hO hpf hp ha ha₂0 hc' hε
      hεp
  refine ⟨ωt, Xt, ft, hH, hω0, hX0, hf0, C, hC, hCf, hCfix, hCcrit, hCim, hreg, σ₁, X₁, f₁, hW₁,
    K₁, hK₁C, hK₁, hK₁f, hK₁f₁, hK₁fix, hnd₁, hp₁, k, hidx, hidx₁, ι, r, hι, hι0, hr, hιs, hιf,
    hιc, hΔc, N', hN', hΔN', hpN', hsN', hN'fix, J', U', hHess, hιU', hN'U', hSU', hιE, G', hG',
    hΔG', hfG', hJG', ?_⟩
  sorry

end SymplecticGeometry

end
