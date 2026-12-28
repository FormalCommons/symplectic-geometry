/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Symplectic.AlmostComplex.Unitarization
public import TauCeti.Geometry.Symplectic.Complex.ImInner.Basic
public import TauCeti.Geometry.Symplectic.Manifold.ConleyZehnder
public import TauCeti.LinearAlgebra.Complex.LinearPart
public import TauCeti.Topology.Algebra.Module.ComplexSmulI
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.UnitaryFrame
import TauCeti.Topology.VectorBundle.Section.Basic
import TauCeti.Topology.VectorBundle.Smul

/-!
# Unitary frames from symplectic frames along a map

Let `σ` be a smooth two-form on a manifold `M` and `J` a smooth almost complex structure, and let
`G` be a finite-dimensional complex inner product space with its symplectic form `Im ⟪·, ·⟫`.
Along a map `f : Y → M` from a topological space, let `ψ` be a symplectic frame with model
`(G, Im ⟪·, ·⟫)`: real-linear isomorphisms `ψ y : G ≃ T_(f y) M`, continuous into the tangent
bundle, carrying `Im ⟪·, ·⟫` to `σ`.

When `σ` tames `J`, the `J`-linear part `θ y v = ½ (ψ y v - J (ψ y (i v)))` of `ψ y` is again a
frame along `f`, continuous into the tangent bundle and complex linear for `J`
(`TauCeti.SmoothTwoForm.Tames.exists_complex_frame_of_isSymplecticFrame`). It is bijective by
Tau Ceti's `TauCeti.bijective_complexLinearPart_of_tames`: `ψ y` pulls `σ` back to `Im ⟪·, ·⟫`,
which multiplication by `i` tames, while `σ` tames `J`. The construction of `θ` as an isomorphism
and the proof of its continuity follow the step for the complex-linear part in the proof of Tau
Ceti's `TauCeti.SmoothTwoForm.IsNondegenerate.exists_continuous_unitary_frame_of_family`, where
`ψ` is a complex frame for another structure instead of a symplectic frame.

When `σ` is compatible with `J`, Tau Ceti's
`TauCeti.SmoothTwoForm.IsNondegenerate.exists_continuous_unitary_frame_of_frame` normalizes `θ` to
a unitary frame `φ`, with `φ y` the unitarization `TauCeti.SymplecticForm.unitarization` of
`θ y`. So every symplectic frame along `f` gives a symplectic frame `φ` along `f` that is complex
linear for `J` and an isometry for the metric `σ(·, J ·)`, and the statement gives `φ y` by an
explicit formula in the point `f y` and the map `ψ y`
(`TauCeti.SmoothTwoForm.Compatible.exists_unitary_isSymplecticFrame_of_isSymplecticFrame`). By
that formula, two symplectic frames, along the same map or along two maps, that agree at some
points are replaced by unitary frames that agree at the same points: the formula only depends on
the point and on the map there
(`TauCeti.SmoothTwoForm.IsNondegenerate.unitarization_complexLinearPart_apply_congr`). That step
follows the proof of Tau Ceti's
`TauCeti.SmoothTwoForm.Compatible.exists_continuous_unitary_frame_of_frame`.

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017],
  Section 2.6 (symplectic vector bundles and their unitary trivializations).
-/

public section

noncomputable section

open Bundle
open scoped ContDiff Manifold

-- The real inner product `Re ⟪·, ·⟫` of the model fibre, for which the frames are normalized.
attribute [local instance] InnerProductSpace.complexToReal

namespace TauCeti.SmoothTwoForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {σ : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}
  {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]
  {Y : Type*} [TopologicalSpace Y] {f : Y → M}

/-- **The `J`-linear part of a symplectic frame.** Let `σ` be a smooth two-form on `M` that tames a
smooth almost complex structure `J`, and `ψ` a symplectic frame along `f : Y → M` with model
`(G, Im ⟪·, ·⟫)`. Then the `J`-linear parts `θ y v = ½ (ψ y v - J (ψ y (i v)))` of the maps
`ψ y` are real-linear isomorphisms `θ y : G ≃ T_(f y) M`, continuous into the tangent bundle and
complex linear for `J`. -/
theorem Tames.exists_complex_frame_of_isSymplecticFrame (hJ : σ.Tames J)
    {ψ : ∀ y, G ≃L[ℝ] TangentSpace I (f y)}
    (hψ : IsSymplecticFrame σ (imInnerSymplecticForm G) f ψ) :
    ∃ θ : ∀ y, G ≃L[ℝ] TangentSpace I (f y),
      Continuous (fun q : Y × G ↦ (⟨f q.1, θ q.1 q.2⟩ : TangentBundle I M)) ∧
      (∀ y v, θ y (Complex.I • v) = J (f y) (θ y v)) ∧
      ∀ y v, θ y v = (2⁻¹ : ℝ) • (ψ y v - J (f y) (ψ y (Complex.I • v))) := by
  -- The `J`-linear part of `ψ y`, as a linear map.
  let A (y : Y) : G →ₗ[ℝ] TangentSpace I (f y) :=
    complexLinearPart (Complex.smulIEquiv G).toLinearEquiv.toLinearMap
      (J.almostComplexStructureAt (f y)).toLinearMap (ψ y).toLinearMap
  have hA (y : Y) (v : G) :
      A y v = (2⁻¹ : ℝ) • (ψ y v - J (f y) (ψ y (Complex.I • v))) := by
    simp [A, Complex.smulIEquiv_apply]
  have hAbij (y : Y) : Function.Bijective (A y) := by
    have : FiniteDimensional ℝ (TangentSpace I (f y)) :=
      (ψ y).toLinearEquiv.finiteDimensional
    refine bijective_complexLinearPart_of_tames (β := σ.bilinFormAt (f y)) (fun v hv ↦ ?_)
      (SmoothForm.isAlt_bilinFormAt σ (f y)) (fun w hw ↦ ?_) (ψ y).surjective
    · have h := hψ.apply_apply y v (Complex.I • v)
      rw [imInnerSymplecticForm_apply, inner_smul_right, inner_self_eq_norm_sq_to_K] at h
      simp only [LinearEquiv.coe_toLinearMap, ContinuousLinearEquiv.coe_toLinearEquiv,
        Complex.smulIEquiv_apply, SmoothForm.bilinFormAt_apply, h]
      rw [Complex.I_mul_im]
      norm_cast
      exact pow_pos (norm_pos_iff.2 hv) 2
    · simpa using tames_iff.1 hJ (f y) w hw
  let θ (y : Y) : G ≃L[ℝ] TangentSpace I (f y) :=
    (LinearEquiv.ofBijective (A y) (hAbij y)).toContinuousLinearEquiv
  have hθ (y : Y) (v : G) :
      θ y v = (2⁻¹ : ℝ) • (ψ y v - J (f y) (ψ y (Complex.I • v))) := by
    rw [LinearEquiv.coe_toContinuousLinearEquiv', LinearEquiv.ofBijective_apply, hA]
  refine ⟨θ, ?_, fun y v ↦ ?_, hθ⟩
  · -- `J` applied to a continuous family of tangent vectors along `f` is continuous.
    have hf : Continuous fun q : Y × G ↦ f q.1 :=
      (FiberBundle.continuous_proj E (TangentSpace I)).comp hψ.continuous
    have hJψ : Continuous fun q : Y × G ↦
        (⟨f q.1, J (f q.1) (ψ q.1 (Complex.I • q.2))⟩ : TangentBundle I M) :=
      (J.toEndomorphism.contMDiff.continuous.comp hf).clm_bundle_apply
        (hψ.continuous.comp (continuous_fst.prodMk (continuous_const_smul Complex.I |>.comp
          continuous_snd)))
    simp only [hθ]
    exact continuous_const.smul_totalSpace (hψ.continuous.sub_totalSpace ℝ hJψ)
  · have h2 : ψ y (Complex.I • Complex.I • v) = -ψ y v := by
      rw [smul_smul, Complex.I_mul_I, neg_one_smul, map_neg]
    simp only [hθ, h2, map_smul, map_sub, map_neg, SmoothAlmostComplexStructure.apply_apply]
    module

/-- **The unitarization of the `J`-linear part only depends on the point and the frame there.**
Let `σ` be a fibrewise nondegenerate smooth two-form on `M` and `J` a smooth almost complex
structure. If two real-linear isomorphisms `L : G ≃ T_a M` and `L' : G ≃ T_b M` at points `a = b`
agree, then so do the unitarizations, for `σ` and `J` at `a` and at `b`, of their `J`-linear
parts. -/
theorem IsNondegenerate.unitarization_complexLinearPart_apply_congr (h : σ.IsNondegenerate)
    {a b : M} (hab : a = b) {L : G ≃L[ℝ] TangentSpace I a} {L' : G ≃L[ℝ] TangentSpace I b}
    (hL : ∀ v, L v = L' v) (v : G) :
    (h.symplecticFormAt a).unitarization (J.almostComplexStructureAt a)
        (complexLinearPart (Complex.smulIEquiv G).toLinearEquiv.toLinearMap
          (J.almostComplexStructureAt a).toLinearMap L.toLinearMap) v =
      (h.symplecticFormAt b).unitarization (J.almostComplexStructureAt b)
        (complexLinearPart (Complex.smulIEquiv G).toLinearEquiv.toLinearMap
          (J.almostComplexStructureAt b).toLinearMap L'.toLinearMap) v := by
  subst hab
  obtain rfl : L = L' := ContinuousLinearEquiv.ext (funext hL)
  rfl

/-- **Unitary frames from symplectic frames.** Let `σ` be a smooth two-form on `M` compatible
with a smooth almost complex structure `J`, and `ψ` a symplectic frame along `f : Y → M` with
model `(G, Im ⟪·, ·⟫)`. Then there is a symplectic frame `φ` along `f` with the same model such
that

* every `φ y` is complex linear for `J`: `φ y (i v) = J (φ y v)`;
* every `φ y` carries the real inner product `Re ⟪·, ·⟫` of `G` to the metric `σ(·, J ·)`;
* every `φ y` is the unitarization, for `σ` and `J` at `f y`, of the `J`-linear part
  `½ (ψ y - J ∘ ψ y ∘ i)` of `ψ y`;
* in particular, wherever `f` and `ψ` take the same values, so does `φ`. -/
theorem Compatible.exists_unitary_isSymplecticFrame_of_isSymplecticFrame (hJ : σ.Compatible J)
    {ψ : ∀ y, G ≃L[ℝ] TangentSpace I (f y)}
    (hψ : IsSymplecticFrame σ (imInnerSymplecticForm G) f ψ) :
    ∃ φ : ∀ y, G ≃L[ℝ] TangentSpace I (f y),
      IsSymplecticFrame σ (imInnerSymplecticForm G) f φ ∧
      (∀ y v, φ y (Complex.I • v) = J (f y) (φ y v)) ∧
      (∀ y v w, σ.eval₂ (f y) (φ y v) (J (f y) (φ y w)) = (inner ℂ v w).re) ∧
      (∀ y v, φ y v = (hJ.isNondegenerate.symplecticFormAt (f y)).unitarization
        (J.almostComplexStructureAt (f y))
        (complexLinearPart (Complex.smulIEquiv G).toLinearEquiv.toLinearMap
          (J.almostComplexStructureAt (f y)).toLinearMap (ψ y).toLinearMap) v) ∧
      ∀ y y', f y = f y' → (∀ v, ψ y v = ψ y' v) → ∀ v, φ y v = φ y' v := by
  obtain ⟨θ, hθc, hθJ, hθ⟩ := hJ.tames.exists_complex_frame_of_isSymplecticFrame hψ
  have hf : Continuous f :=
    ((FiberBundle.continuous_proj E (TangentSpace I)).comp hψ.continuous).comp
      (continuous_id.prodMk continuous_const : Continuous fun y : Y ↦ (y, (0 : G)))
  obtain ⟨φ, hφc, hφJ, hφg, hφσ, hφ⟩ := hJ.isNondegenerate.exists_continuous_unitary_frame_of_frame
    hf (K := fun y ↦ J.almostComplexStructureAt (f y)) (fun y ↦ hJ.compatibleAt (f y)) hθc
    (by simpa only [SmoothAlmostComplexStructure.almostComplexStructureAt_apply] using hθJ)
  simp only [SmoothAlmostComplexStructure.almostComplexStructureAt_apply] at hφJ hφg
  -- `θ y` is the `J`-linear part of `ψ y`.
  have hθψ (y : Y) : (θ y : G →ₗ[ℝ] TangentSpace I (f y)) =
      complexLinearPart (Complex.smulIEquiv G).toLinearEquiv.toLinearMap
        (J.almostComplexStructureAt (f y)).toLinearMap (ψ y).toLinearMap := by
    ext v
    simp [hθ, complexLinearPart_apply, Complex.smulIEquiv_apply]
  have hφψ (y : Y) (v : G) := (hφ y v).trans (by rw [hθψ])
  refine ⟨φ, ⟨hφc, fun y v w ↦ ?_⟩, hφJ, hφg, hφψ, fun y y' hy hψy v ↦ ?_⟩
  · rw [hφσ, imInnerSymplecticForm_apply]
  · rw [hφψ, hφψ]
    exact hJ.isNondegenerate.unitarization_complexLinearPart_apply_congr hy hψy v

end TauCeti.SmoothTwoForm

end
