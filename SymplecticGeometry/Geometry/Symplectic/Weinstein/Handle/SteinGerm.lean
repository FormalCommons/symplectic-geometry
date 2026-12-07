/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Weinstein.OfStein
public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.Shape.ModelLevel
import SymplecticGeometry.Analysis.Complex.Pseudoconvex
import SymplecticGeometry.Geometry.Manifold.Complex.LeviForm
import SymplecticGeometry.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import SymplecticGeometry.Geometry.Symplectic.Weinstein.Handle.Linearization
import TauCeti.Geometry.Manifold.Diffeomorph.NormedSpace
import TauCeti.Geometry.Manifold.Morse.LocalDiffeomorph
import TauCeti.Geometry.Symplectic.WittExtension

/-!
# The point model of a handle, read through a chart

Let `M` be a manifold modelled on a finite-dimensional complex space `E`, seen as a real space,
with a nondegenerate two-form `σ`, and let `L : E ≃L[ℂ] ℂᵏ × ℂᵐ` be a complex linear isomorphism.
For `0 < a < b` and a constant `c`, the function `φ = c + Q ∘ L` on `E`, with `Q` the model handle
function `b t - a s` of `ℂᵏ × ℂᵐ`, is strictly plurisubharmonic, so its form
`ω_φ = d(-dφ ∘ J)` is the symplectic form of the Stein structure of
`SymplecticGeometry.isSteinStructureOn_top`, and `0` is a nondegenerate critical point of `φ` of
Morse index `k`.

This file reads this point model near a point `p` of `M` through a map `q`, defined on an open
neighbourhood `W` of `p`, that sends `p` to `0` and pulls `ω_φ` back to a form whose symplectic
orientation at `p` is that of `σ`. That orientation condition is the hypothesis of
`IsWeinsteinStructure.exists_isWeinsteinHomotopy_eq_nhds_of_isManifoldNondegenerateCriticalPoint`,
so the pulled-back model is a structure to which that theorem can deform a Weinstein structure
near a nondegenerate critical point of index `k`.

The map `q` is the chart at `p`, centred at `p`, followed by a linear symplectomorphism `T` from
the form of `σ` at `p` to the form of `ω_φ` at `0`, which exists by Tau Ceti's linear Darboux
theorem `TauCeti.SymplecticForm.exists_isSymplectomorphism`. The derivative of `q` at `p` is `T`,
so the pullback of `ω_φ` along `q` agrees with `σ` at `p`, and in particular the two have the same
symplectic orientation there. In dimension zero this holds as well, with no separate argument.
The Morse data move along the local diffeomorphism `L ∘ q` as in the proof of
`IsWeinsteinStructure.exists_isWeinsteinHomotopy_eq_modelHandle_nhds`, by Tau Ceti's
`IsLocalDiffeomorphAt.isManifoldNondegenerateCriticalPoint_comp_iff` and
`IsLocalDiffeomorphAt.manifoldMorseIndex_comp`.

## Main results

* `SymplecticGeometry.isManifoldStrictlyPlurisubharmonicAt_const_add_modelHandle_comp`:
  `c + Q ∘ L` is strictly plurisubharmonic at every point of `E`.
* `SymplecticGeometry.IsWeinsteinStructure.manifoldMorseIndex_le_finrank_complex`: the Morse index
  of a nondegenerate critical point of the function of a Weinstein structure is at most the
  complex dimension of `E`, so that `m` with `k + m = finrank ℂ E` exists.
* `SymplecticGeometry.exists_isLocalDiffeomorph_orientation_eq_modelHandle`: the map `q` above,
  with the orientation of the pulled-back form at `p` and the Morse data of `φ ∘ q` at `p`.

## References

* [K. Cieliebak, Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  proof of Proposition 12.12
-/

public section

open scoped Manifold ContDiff

open Module TauCeti TauCeti.SmoothAlmostComplexStructure

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {k m : ℕ}

omit [FiniteDimensional ℂ E] in
/-- For `0 < b`, `a < b`, a constant `c` and a complex linear isomorphism `L : E ≃ ℂᵏ × ℂᵐ`, the
function `y ↦ c + Q (L y)`, with `Q` the model handle function `b t - a s`, is strictly
plurisubharmonic at every point of `E`. -/
theorem isManifoldStrictlyPlurisubharmonicAt_const_add_modelHandle_comp (c : ℝ)
    (L : E ≃L[ℂ] EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) {a b : ℝ} (hb : 0 < b)
    (hab : a < b) (z : E) :
    IsManifoldStrictlyPlurisubharmonicAt E (fun y ↦ c + modelHandle k m a b (L y)) z := by
  rw [isManifoldStrictlyPlurisubharmonicAt_iff_isStrictlyPlurisubharmonicAt,
    isStrictlyPlurisubharmonicAt_const_add_iff]
  exact (isStrictlyPlurisubharmonicAt_modelHandle hb hab (L z)).comp
    (contDiff_modelHandle a b).contDiffAt L.contDiff.contDiffAt
    (by rw [L.fderiv]; exact L.injective)

/-- **The index bound in complex dimension.** At a nondegenerate critical point of the function of
a Weinstein structure on a manifold modelled on a complex space `E`, the Morse index is at most
the complex dimension of `E`. -/
theorem IsWeinsteinStructure.manifoldMorseIndex_le_finrank_complex
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {f : M → ℝ}
    (hW : IsWeinsteinStructure σ X f) {p : M}
    (hp : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p) :
    manifoldMorseIndex 𝓘(ℝ, E) f p ≤ finrank ℂ E := by
  have h := hW.two_mul_manifoldMorseIndex_le hp
  rw [finrank_real_of_complex] at h
  omega

/-- **The point model of a handle, read through a chart with the orientation of `σ`.** Let `M`
be modelled on a finite-dimensional complex space `E`, with a fiberwise nondegenerate form `σ`,
`p ∈ U` with `U` open, `L : E ≃L[ℂ] ℂᵏ × ℂᵐ` a complex linear isomorphism, `0 < a < b`, and `φ`
a smooth function on `E` equal to `c + Q ∘ L`, with `Q` the model handle function `b t - a s`.
Write `ω_φ = d(-dφ ∘ J)` for the form of `φ`, the form of `isSteinStructureOn_top`. Then there
are an open `W` with `p ∈ W ≤ U` and a smooth local diffeomorphism `q : W → E` with `q p = 0`
such that

* the pullback of `ω_φ` along `q` is nondegenerate, and its symplectic orientation at `p` is that
  of `σ`;
* `p` is a nondegenerate critical point of `φ ∘ q`, of value `c` and of Morse index `k`. -/
theorem exists_isLocalDiffeomorph_orientation_eq_modelHandle
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsNondegenerate) {p : M} {U : TopologicalSpace.Opens M}
    (hp : p ∈ U) (L : E ≃L[ℂ] EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) {a b c : ℝ}
    (ha : 0 < a) (hab : a < b) {φ : C^∞⟮𝓘(ℝ, E), E; ℝ⟯}
    (hφ : ∀ z, φ z = c + modelHandle k m a b (L z)) :
    ∃ (W : TopologicalSpace.Opens M) (hpW : p ∈ W), W ≤ U ∧
      ∃ (q : W → E) (hq : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ q), q ⟨p, hpW⟩ = 0 ∧
      ∃ hnd : SmoothTwoForm.IsNondegenerate (SmoothForm.mpullback q hq.contMDiff
          (mextDerivₗ 𝓘(ℝ, E) 1 ((ofComplexManifold E E).covectorComplexStructure
            (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ))))),
        (hnd.symplecticFormAt ⟨p, hpW⟩).orientation (k := finrank ℝ E) rfl =
          (hσ.symplecticFormAt p).orientation rfl ∧
        IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) (φ ∘ q) ⟨p, hpW⟩ ∧
        (φ ∘ q) ⟨p, hpW⟩ = c ∧ manifoldMorseIndex 𝓘(ℝ, E) (φ ∘ q) ⟨p, hpW⟩ = k := by
  have hb : 0 < b := ha.trans hab
  have hpsh (z : E) : IsManifoldStrictlyPlurisubharmonicAt E φ z := by
    rw [show ⇑φ = fun y ↦ c + modelHandle k m a b (L y) from funext hφ]
    exact isManifoldStrictlyPlurisubharmonicAt_const_add_modelHandle_comp _ L hb hab z
  have hnd₀ := (isKahler_mextDerivₗ_covectorComplexStructure hpsh).isNondegenerate
  -- The part `W` of `U` in the chart at `p`.
  set e := chartAt E p
  set W : TopologicalSpace.Opens M := U ⊓ ⟨e.source, e.open_source⟩
  have hpW : p ∈ W := ⟨hp, mem_chart_source E p⟩
  -- A linear symplectomorphism `T` from the form of `σ` at `p` to that of `ω_φ` at `0`.
  obtain ⟨T, hT⟩ := SymplecticForm.exists_isSymplectomorphism (hσ.symplecticFormAt p)
    (hnd₀.symplecticFormAt (0 : E)) rfl
  set T' : E ≃L[ℝ] E := T.toContinuousLinearEquiv
  set A : E ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E :=
    (Diffeomorph.smulAdd ∞ (1 : ℝ) (-e p) one_ne_zero).trans T'.toDiffeomorph
  have hA : ⇑A = fun z ↦ T' (z - e p) := funext fun z ↦ by
    simp [A, sub_eq_add_neg]
  set q : W → E := fun x ↦ A (e x)
  have he : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun x : W ↦ e x) :=
    e.isLocalDiffeomorph_restrict_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p)
      fun _ hx ↦ hx.2
  have hq : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ q := fun x ↦
    (he x).comp (hg := A.isLocalDiffeomorph _)
  have hq0 : q ⟨p, hpW⟩ = 0 := by simp [q, hA]
  -- The differential of `q` at `p` is `T`.
  have hdq (v : TangentSpace 𝓘(ℝ, E) (⟨p, hpW⟩ : W)) :
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) q ⟨p, hpW⟩ v = T v := by
    have hAd : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) A (e p) (T' : E →L[ℝ] E) := by
      rw [hA]
      simpa [Function.comp_def] using
        (T'.hasFDerivAt.comp (e p) ((hasFDerivAt_id (e p)).sub_const (e p))).hasMFDerivAt
    have hc := mfderiv_comp (⟨p, hpW⟩ : W) hAd.mdifferentiableAt
      ((he _).mdifferentiableAt (by simp))
    rw [show q = A ∘ (fun x : W ↦ e x) from rfl, hc, ContinuousLinearMap.comp_apply,
      show (fun x : W ↦ e x) = e ∘ Subtype.val from rfl,
      TauCeti.Manifold.mfderiv_comp_subtype_val_apply,
      mfderiv_chartAt_eq_tangentCoordChange (mem_chart_source E p),
      hAd.mfderiv]
    exact congrArg T (tangentCoordChange_self (I := 𝓘(ℝ, E)) (x := p) (by simp))
  set L' : E ≃L[ℝ] EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m) :=
    { L.toLinearEquiv.restrictScalars ℝ with
      continuous_toFun := L.continuous, continuous_invFun := L.symm.continuous }
  set ψ : W → EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m) := fun x ↦ L (q x)
  set g : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m) → ℝ :=
    fun z ↦ c + modelHandle k m a b z
  have hφq : ⇑φ ∘ q = g ∘ ψ := funext fun x ↦ by simp [ψ, g, hφ]
  have hψp : ψ ⟨p, hpW⟩ = 0 := by simp [ψ, hq0]
  have hψ : IsLocalDiffeomorphAt 𝓘(ℝ, E)
      𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) ∞ ψ ⟨p, hpW⟩ :=
    (hq _).comp (hg := L'.toDiffeomorph.isLocalDiffeomorph _)
  have hg : IsManifoldNondegenerateCriticalPoint
      𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) g (ψ ⟨p, hpW⟩) := by
    rw [hψp, isManifoldNondegenerateCriticalPoint_modelSpace_iff,
      show g = fun z ↦ modelHandle k m a b z + c from funext fun z ↦ add_comm _ _]
    exact (isNondegenerateCriticalPoint_add_const_iff _).2
      (isNondegenerateCriticalPoint_modelHandle_zero ha hb)
  have hnd := hnd₀.isNondegenerate_mpullback_of_isLocalDiffeomorph hq
  -- The forms of `ω_φ` at `q p = 0` and at `0` agree, as functions on `E`.
  have key : ∀ y : E, y = 0 → ∀ u u' : E, SmoothBundleForm.eval₂ (mextDerivₗ 𝓘(ℝ, E) 1
      ((ofComplexManifold E E).covectorComplexStructure
        (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ)))) y u u' =
      SmoothBundleForm.eval₂ (mextDerivₗ 𝓘(ℝ, E) 1
        ((ofComplexManifold E E).covectorComplexStructure
          (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ)))) 0 u u' := by
    rintro _ rfl u u'
    rfl
  refine ⟨W, hpW, inf_le_left, q, hq, hq0, hnd, ?_, ?_, ?_, ?_⟩
  · refine congrArg (fun s : SymplecticForm E ↦ s.orientation (k := finrank ℝ E) rfl)
      (SymplecticForm.toBilinForm_injective (LinearMap.ext₂ fun v w ↦ ?_))
    rw [SmoothTwoForm.IsNondegenerate.toBilinForm_symplecticFormAt, SmoothForm.bilinFormAt_apply,
      SmoothForm.eval₂_mpullback, hdq, hdq]
    exact (key _ hq0 _ _).trans ((hnd₀.symplecticFormAt_apply 0 _ _).symm.trans
      (SymplecticForm.isSymplectomorphism_iff.1 hT v w))
  · rw [hφq]
    exact (hψ.isManifoldNondegenerateCriticalPoint_comp_iff (by simp)).2 hg
  · simp [hq0, hφ, modelHandle_def]
  · rw [hφq, hψ.manifoldMorseIndex_comp (by simp) hg.contMDiffAt hg.mem_criticalPoints, hψp,
      manifoldMorseIndex_modelSpace, morseIndex_const_add, ← manifoldMorseIndex_modelSpace,
      manifoldMorseIndex_modelHandle ha hb]

end SymplecticGeometry

end
