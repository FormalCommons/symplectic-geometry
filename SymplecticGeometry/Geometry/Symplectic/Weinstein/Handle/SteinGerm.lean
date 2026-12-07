/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Weinstein.OfStein
public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Handle.Model
public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.Shape.ModelLevel
import SymplecticGeometry.Geometry.Manifold.VectorField.Chart
import SymplecticGeometry.Geometry.Manifold.VectorField.Pullback
import SymplecticGeometry.Geometry.Manifold.LocalDiffeomorph.OpenSubset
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
neighbourhood `W` of `p`, that sends `p` to `0` and pulls `ω_φ` back to a form that agrees with
`σ` at `p`. The two then have the same symplectic orientation at `p`, which is the hypothesis of
`IsWeinsteinStructure.exists_isWeinsteinHomotopy_eq_nhds_of_isManifoldNondegenerateCriticalPoint`,
so the pulled-back model is a structure to which that theorem can deform a Weinstein structure
near a nondegenerate critical point of index `k`.

The theorem also says how `q` reads in a chart, in the form that
`IsWeinsteinStructure.exists_isSmoothEmbedding_stableSet_inter_preimage_Ici_eq_image_closedBall`
takes as its hypotheses: `W` lies in the source of a chart `e` of `M`, and with the real linear
isomorphism `L' = L ∘ T`, the function `φ ∘ q` is `x ↦ c + Q (L' (e x - e p))` on `W`. For
`a = 1` and `b = 2`, a vector field on `M` that agrees near `p` with the pullback along `q` of
the Liouville field of `φ` reads in `e`, near `e p`, as `z ↦ L'⁻¹ (H (L' (z - e p)))`, with `H`
the handle field `SymplecticGeometry.modelHandleField`. Here the Liouville field of `φ` at `y` is
`L⁻¹ (H (L y))` (`SymplecticGeometry.dCLiouvilleField_const_add_modelHandle_comp`), since the
Liouville field of `Q` is `H` (`SymplecticGeometry.dCLiouvilleField_modelHandle_one_two`) and
the Liouville field is natural under the biholomorphism `L`
(`SymplecticGeometry.mfderiv_dCLiouvilleField_of_eq_comp`); the derivative of `q ∘ e⁻¹` is `T`.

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

* `SymplecticGeometry.exists_isLocalDiffeomorph_symplecticFormAt_eq_modelHandle`: the map `q`
  above, with the pulled-back form equal to that of `σ` at `p`, and the Morse data of `φ ∘ q`
  at `p`, together with the chart `e` and the isomorphism `L'` in which `φ ∘ q` and the
  pulled-back Liouville field of `φ` read as the model.
* `SymplecticGeometry.dCLiouvilleField_const_add_modelHandle_comp`: the Liouville field of
  `c + (2 t - s) ∘ L` on `E` is the handle field carried back by `L`.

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

/-- **The Liouville field of the point model.** For a complex linear isomorphism
`L : E ≃L[ℂ] ℂᵏ × ℂᵐ` and a smooth function `φ = c + Q ∘ L` on `E`, with `Q` the model handle
function `2 t - s`, the Liouville field of `φ` at `y` is the handle field at `L y` carried back by
`L`. -/
theorem dCLiouvilleField_const_add_modelHandle_comp
    (L : E ≃L[ℂ] EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) {c : ℝ}
    {φ : C^∞⟮𝓘(ℝ, E), E; ℝ⟯} (hφ : ∀ z, φ z = c + modelHandle k m 1 2 (L z)) (y : E) :
    dCLiouvilleField φ y = (L.restrictScalars' ℝ).symm (modelHandleField k m (L y)) := by
  have hL : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) ∞ L :=
    ContinuousLinearEquiv.coe_restrictScalars' ℝ L ▸ (L.restrictScalars' ℝ).contDiff.contMDiff
  set ψ : C^∞⟮𝓘(ℝ, E), E; ℝ⟯ := ⟨fun z ↦ modelHandle k m 1 2 (L z),
    by simpa [Function.comp_def] using (modelHandleSmoothMap k m 1 2).contMDiff.comp hL⟩
  have hψ : ⇑ψ = fun z ↦ modelHandle k m 1 2 (L z) := ContMDiffMap.coeFn_mk _ _
  have h₁ : dCLiouvilleField φ = dCLiouvilleField ψ :=
    dCLiouvilleField_eq_of_eq_mul_add (c₀ := c) one_ne_zero fun z ↦ by
      rw [hφ, one_mul, add_comm, hψ]
  have hhol : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m))
      L := L.mdifferentiable
  have h₂ := mfderiv_dCLiouvilleField_of_eq_comp hhol (ψ := modelHandleSmoothMap k m 1 2)
    (φ := ψ) (by rw [hψ, coe_modelHandleSmoothMap, Function.comp_def]) (x := y)
    (by simpa using isManifoldStrictlyPlurisubharmonicAt_modelHandle two_pos one_lt_two (L y))
    (by rw [L.mfderiv_eq]; exact L.bijective)
  rw [dCLiouvilleField_modelHandle_one_two] at h₂
  rw [h₁, ← h₂]
  have h₃ := (L.restrictScalars' ℝ).mfderiv_eq (x := y)
  rw [ContinuousLinearEquiv.coe_restrictScalars'] at h₃
  rw [h₃]
  exact ((L.restrictScalars' ℝ).symm_apply_apply _).symm

/-- **The point model of a handle, read through a chart with the orientation of `σ`.** Let `M`
be modelled on a finite-dimensional complex space `E`, with a fiberwise nondegenerate form `σ`,
`p ∈ U` with `U` open, `L : E ≃L[ℂ] ℂᵏ × ℂᵐ` a complex linear isomorphism, `0 < a < b`, and `φ`
a smooth function on `E` equal to `c + Q ∘ L`, with `Q` the model handle function `b t - a s`.
Write `ω_φ = d(-dφ ∘ J)` for the form of `φ`, the form of `isSteinStructureOn_top`. Then there
are an open `W` with `p ∈ W ≤ U` and a smooth local diffeomorphism `q : W → E` with `q p = 0`
such that

* the pullback of `ω_φ` along `q` is nondegenerate, and its symplectic form at `p` is that of
  `σ`;
* `p` is a nondegenerate critical point of `φ ∘ q`, of value `c` and of Morse index `k`;
* `W` lies in the source of a chart `e` of the maximal atlas of `M`, and for the real linear
  isomorphism `L' : E ≃L[ℝ] ℂᵏ × ℂᵐ`, `L' = L ∘ T` with `T` the differential of `q` at `p`, the
  function `φ ∘ q` equals `x ↦ c + Q (L' (e x - e p))` on `W`;
* if `a = 1` and `b = 2`, every vector field `Y` on `M` that agrees near `p`, on `W`, with the
  pullback along `q` of the Liouville field of `φ` reads in `e`, near `e p`, as
  `z ↦ L'⁻¹ (H (L' (z - e p)))`, with `H` the handle field `modelHandleField`. -/
theorem exists_isLocalDiffeomorph_symplecticFormAt_eq_modelHandle
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsNondegenerate) {p : M} {U : TopologicalSpace.Opens M}
    (hp : p ∈ U) (L : E ≃L[ℂ] EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) {a b c : ℝ}
    (ha : 0 < a) (hab : a < b) {φ : C^∞⟮𝓘(ℝ, E), E; ℝ⟯}
    (hφ : ∀ z, φ z = c + modelHandle k m a b (L z)) :
    ∃ (W : TopologicalSpace.Opens M) (hpW : p ∈ W), W ≤ U ∧
      ∃ (q : W → E) (hq : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ q), q ⟨p, hpW⟩ = 0 ∧
      ∃ hnd : SmoothTwoForm.IsNondegenerate (SmoothForm.mpullback q hq.contMDiff
          (mextDerivₗ 𝓘(ℝ, E) 1 ((ofComplexManifold E E).covectorComplexStructure
            (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ))))),
        hnd.symplecticFormAt ⟨p, hpW⟩ = hσ.symplecticFormAt p ∧
        IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) (φ ∘ q) ⟨p, hpW⟩ ∧
        (φ ∘ q) ⟨p, hpW⟩ = c ∧ manifoldMorseIndex 𝓘(ℝ, E) (φ ∘ q) ⟨p, hpW⟩ = k ∧
      ∃ e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) (⊤ : ℕ∞) M, p ∈ e.source ∧ (W : Set M) ⊆ e.source ∧
      ∃ L' : E ≃L[ℝ] EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m),
        (∀ x, (φ ∘ q) x = c + modelHandle k m a b (L' (e x - e p))) ∧
        (a = 1 → b = 2 → ∀ Y : (x : M) → TangentSpace 𝓘(ℝ, E) x,
          (∀ᶠ x in nhds p, ∀ hx : x ∈ W,
            Y x = VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) q (dCLiouvilleField φ) ⟨x, hx⟩) →
          VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm Y =ᶠ[nhds (e p)]
            fun z ↦ L'.symm (modelHandleField k m (L' (z - e p)))) := by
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
  -- The differential of `A` is `T` everywhere.
  have hAd' (z : E) : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) A z (T' : E →L[ℝ] E) := by
    rw [hA]
    simpa [Function.comp_def] using
      (T'.hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const (e p))).hasMFDerivAt
  -- The differential of `q` at `p` is `T`.
  have hdq (v : TangentSpace 𝓘(ℝ, E) (⟨p, hpW⟩ : W)) :
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) q ⟨p, hpW⟩ v = T v := by
    have hAd := hAd' (e p)
    have hc := mfderiv_comp (⟨p, hpW⟩ : W) hAd.mdifferentiableAt
      ((he _).mdifferentiableAt (by simp))
    rw [show q = A ∘ (fun x : W ↦ e x) from rfl, hc, ContinuousLinearMap.comp_apply,
      show (fun x : W ↦ e x) = e ∘ Subtype.val from rfl,
      TauCeti.Manifold.mfderiv_comp_subtype_val_apply,
      mfderiv_chartAt_eq_tangentCoordChange (mem_chart_source E p),
      hAd.mfderiv]
    exact congrArg T (tangentCoordChange_self (I := 𝓘(ℝ, E)) (x := p) (by simp))
  set ψ : W → EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m) := fun x ↦ L (q x)
  set g : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m) → ℝ :=
    fun z ↦ c + modelHandle k m a b z
  have hφq : ⇑φ ∘ q = g ∘ ψ := funext fun x ↦ by simp [ψ, g, hφ]
  have hψp : ψ ⟨p, hpW⟩ = 0 := by simp [ψ, hq0]
  have hψ : IsLocalDiffeomorphAt 𝓘(ℝ, E)
      𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) ∞ ψ ⟨p, hpW⟩ :=
    (hq _).comp (hg := ContinuousLinearEquiv.coe_restrictScalars' ℝ L ▸
      (L.restrictScalars' ℝ).toDiffeomorph.isLocalDiffeomorph _)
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
  -- `φ ∘ q` and the Liouville field of `φ`, read in the chart `e` through `L' = L ∘ T`.
  set L' : E ≃L[ℝ] EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m) :=
    T'.trans (L.restrictScalars' ℝ)
  have hL' (z : E) : L' z = L (T' z) := by simp [L']
  have hL'symm (w : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) :
      L'.symm w = T'.symm ((L.restrictScalars' ℝ).symm w) := by simp [L']
  have hf (x : W) : (φ ∘ q) x = c + modelHandle k m a b (L' (e x - e p)) := by
    simp [q, hA, hφ, hL']
  have hX (ha1 : a = 1) (hb2 : b = 2) (Y : (x : M) → TangentSpace 𝓘(ℝ, E) x)
      (hY : ∀ᶠ x in nhds p, ∀ hx : x ∈ W,
        Y x = VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) q (dCLiouvilleField φ) ⟨x, hx⟩) :
      VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm Y =ᶠ[nhds (e p)]
        fun z ↦ L'.symm (modelHandleField k m (L' (z - e p))) := by
    subst ha1 hb2
    obtain ⟨t, htY, ht, hpt⟩ := eventually_nhds_iff.1 hY
    -- On `U' = W ∩ t`, the field `Y` is the pullback along `e` of the field `Z` below.
    set U' : TopologicalSpace.Opens M := W ⊓ ⟨t, ht⟩
    have hU' : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun x : U' ↦ e x) :=
      e.isLocalDiffeomorph_restrict_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p)
        fun _ hx ↦ hx.1.2
    set Z : (z : E) → TangentSpace 𝓘(ℝ, E) z :=
      fun z ↦ L'.symm (modelHandleField k m (L' (z - e p)))
    refine VectorField.mpullback_symm_eventuallyEq_of_forall_eq_mpullback (U := U')
      (IsManifold.maximalAtlas_subset_of_le (m := 1) (n := ∞) (by simp)
        (IsManifold.chart_mem_maximalAtlas p)) (fun _ hx ↦ hx.1.2) Z (fun x hx ↦ ?_)
      (show p ∈ U' from ⟨hpW, hpt⟩)
    have hxW : x ∈ W := hx.1
    rw [htY x hx.2 hxW]
    refine (VectorField.mpullback_apply_eq_iff ((hq ⟨x, hxW⟩).isInvertible_mfderiv (by simp))
      _ _).2 ?_
    -- The chain rule for `q = A ∘ e`, and `de` sends the pullback of `Z` to `Z`.
    have hc := mfderiv_comp (⟨x, hxW⟩ : W) (hAd' (e x)).mdifferentiableAt
      ((he _).mdifferentiableAt (by simp))
    have h₁ := (hU' ⟨x, hx⟩).mfderiv_apply_mpullback (by simp) Z
    have h₂ : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e x
        (VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) (fun y : U' ↦ e y) Z ⟨x, hx⟩) = Z (e x) :=
      (TauCeti.Manifold.mfderiv_comp_subtype_val_apply (U := U') (f := e) _).symm.trans h₁
    have hdq' (v : TangentSpace 𝓘(ℝ, E) (⟨x, hxW⟩ : W)) :
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) q ⟨x, hxW⟩ v =
          (T' : E →L[ℝ] E) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e x v) := by
      rw [show q = A ∘ (fun x : W ↦ e x) from rfl, hc, ContinuousLinearMap.comp_apply,
        show (fun x : W ↦ e x) = e ∘ Subtype.val from rfl,
        TauCeti.Manifold.mfderiv_comp_subtype_val_apply, (hAd' (e x)).mfderiv]
      -- `↑⟨x, hxW⟩` is `x` by the reduction of the projection `Subtype.val`.
      rfl
    refine (hdq' _).trans ?_
    rw [h₂, dCLiouvilleField_const_add_modelHandle_comp L hφ]
    have hZ : (T' : E →L[ℝ] E) (Z (e x)) =
        (L.restrictScalars' ℝ).symm (modelHandleField k m (L (T' (e x - e p)))) := by
      simp only [Z, hL', hL'symm, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.apply_symm_apply]
    have hqx : q ⟨x, hxW⟩ = T' (e x - e p) := by simp [q, hA]
    exact hZ.trans (congrArg (fun y ↦ (L.restrictScalars' ℝ).symm (modelHandleField k m (L y)))
      hqx.symm)
  refine ⟨W, hpW, inf_le_left, q, hq, hq0, hnd, ?_, ?_, ?_, ?_, e,
    IsManifold.chart_mem_maximalAtlas p, mem_chart_source E p, fun _ hx ↦ hx.2, L', hf, hX⟩
  · refine SymplecticForm.toBilinForm_injective (LinearMap.ext₂ fun v w ↦ ?_)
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
