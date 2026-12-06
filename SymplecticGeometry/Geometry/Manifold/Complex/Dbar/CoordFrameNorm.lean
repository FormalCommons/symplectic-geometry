/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Riemannian.ComplexFormMetric
public import SymplecticGeometry.Geometry.Manifold.DifferentialForm.CoordFrameReading
public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
public import TauCeti.Topology.Algebra.Module.Alternating.AlmostComplexType
import SymplecticGeometry.Geometry.Manifold.Complex.AlmostComplexStructure
import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars
import SymplecticGeometry.Topology.Algebra.Module.Alternating.Complex

/-!
# The Gram norm of a `(0,k)`-covector against its readings on coordinate vectors

Let `M` be a complex manifold modelled on a finite-dimensional complex normed space `E`, with a
continuous Riemannian metric, `b` a complex basis of `E` indexed by a finite type, `p` a point of
`M`, `φ = extChartAt 𝓘(ℝ, E) p`, and `K` a compact subset of the target of `φ`. This file compares,
uniformly for `z ∈ K`, the Hermitian Gram norm of a complex covector at `φ.symm z` with the values
of the covector on the images of the vectors `b k` under the differential of `φ.symm`, which for
`1`- and `2`-forms are the readings `TauCeti.RoughForm.coordFrameReading` and
`TauCeti.RoughForm.coordFrameReading₂` (`DifferentialForm/CoordFrameReading.lean`).

One direction holds for every form: the readings are bounded by a constant times the Gram norm.
This is
`SymplecticGeometry.WithHermitianGram.exists_norm_symm_apply_mfderivWithin_extChartAt_symm_le`.

For the other direction the form must have type `(0,k)`. Such a form is conjugate linear in each
argument for multiplication by `i` (Tau Ceti's
`ContinuousAlternatingMap.IsOfType.map_smul_univ_conj`), and the differential of `φ.symm` is
complex linear (Tau Ceti's `mfderivWithin_extChartAt_symm_smul`), so its pullback to `E` is a form
of type `(0,k)` on `E`. Such a form is the sum of its values on families of vectors of `b`
weighted by conjugated coordinates
(`ContinuousAlternatingMap.IsOfType.apply_eq_sum_prod_conj_smul_basis`, the proof of Tau Ceti's
`ContinuousAlternatingMap.IsOfType.apply_eq_sum_prod_conj_smul` for the coordinate vectors of
`ι → ℂ`, carried out for a basis of `E`), so these values bound it
(`ContinuousAlternatingMap.IsOfType.exists_norm_apply_le_sum_norm_apply_basis`). Read in a
trivialization of the bundle of forms over the compact set `φ.symm '' K`, the Gram norm is
bounded by a constant times the operator norm of that pullback, by
`SymplecticGeometry.WithHermitianGram.exists_norm_le_of_norm_apply_mfderivWithin_extChartAt_symm_le`
(from Tau Ceti's `Bundle.Trivialization.exists_norm_symm_le_and_norm_le_of_isCompact`, as in the
proof of `exists_norm_symm_apply_mfderivWithin_extChartAt_symm_le`).

These are the pointwise comparisons behind the local `L²` estimates of Hörmander, §5.2.

## Main results

* `SymplecticGeometry.exists_norm_coordFrameReading_le_norm_toWithHermitianGram`,
  `SymplecticGeometry.exists_norm_coordFrameReading₂_le_norm_toWithHermitianGram`: the readings
  of every `1`-form (resp. `2`-form) are bounded by a constant times its Gram norm, on `K`.
* `SymplecticGeometry.exists_norm_toWithHermitianGram_le_norm_coordFrameReading`,
  `SymplecticGeometry.exists_norm_toWithHermitianGram_le_norm_coordFrameReading₂`: the Gram norm
  of a form of type `(0,1)` (resp. `(0,2)`) is bounded by a constant times its readings, on `K`.

## References

* L. Hörmander, *An introduction to complex analysis in several variables*, 3rd ed.,
  North-Holland, 1990, §5.2.
-/

public section

open Bundle Set
open scoped Manifold ComplexConjugate ContDiff

namespace ContinuousAlternatingMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {ι : Type*} [Fintype ι]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {k : ℕ}

/-- A form of type `(0,k)` for multiplication by `i` on a complex vector space with a finite
complex basis `b` is determined by its values on families of vectors of `b`: its value on `v` is
the sum, over all families `f` of indices, of its value on `b ∘ f`, weighted by the product of
the conjugates of the coordinates `b.repr (v a) (f a)`. -/
theorem IsOfType.apply_eq_sum_prod_conj_smul_basis (b : Module.Basis ι ℂ E)
    {α : E [⋀^Fin k]→L[ℝ] F} (h : α.IsOfType (Complex.I • ContinuousLinearMap.id ℝ E) 0 k)
    (v : Fin k → E) :
    α v = ∑ f : Fin k → ι, (∏ a, conj (b.repr (v a) (f a))) • α fun a ↦ b (f a) := by
  have hv : v = fun a ↦ ∑ j, b.repr (v a) j • b j := by
    ext a : 1
    exact (b.sum_repr (v a)).symm
  calc α v = α fun a ↦ ∑ j, b.repr (v a) j • b j := congrArg α hv
    _ = ∑ f : Fin k → ι, α fun a ↦ b.repr (v a) (f a) • b (f a) :=
      α.toMultilinearMap.map_sum _
    _ = _ := Finset.sum_congr rfl fun f _ ↦ h.map_smul_univ_conj _ _

/-- A form of type `(0,k)` for multiplication by `i` on a complex normed space `E` with a finite
complex basis `b` is bounded by its values on the families of vectors of `b`: there is a constant
`C`, depending only on `b` and `k`, such that `‖α v‖ ≤ C * (∑ f, ‖α (b ∘ f)‖) * ∏ a, ‖v a‖` for
every such form `α` and all vectors `v a`. -/
theorem IsOfType.exists_norm_apply_le_sum_norm_apply_basis (b : Module.Basis ι ℂ E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ α : E [⋀^Fin k]→L[ℝ] F,
      α.IsOfType (Complex.I • ContinuousLinearMap.id ℝ E) 0 k → ∀ v : Fin k → E,
        ‖α v‖ ≤ C * (∑ f : Fin k → ι, ‖α (fun a ↦ b (f a))‖) * ∏ a, ‖v a‖ := by
  classical
  have : FiniteDimensional ℂ E := b.finiteDimensional_of_finite
  -- The coordinate map of `b`, as a continuous linear map, bounds every coordinate.
  let L : E →L[ℂ] ι → ℂ := LinearMap.toContinuousLinearMap b.equivFun.toLinearMap
  have hL (w : E) (j : ι) : ‖b.repr w j‖ ≤ ‖L‖ * ‖w‖ :=
    (norm_le_pi_norm (L w) j).trans (L.le_opNorm w)
  refine ⟨‖L‖ ^ k, by positivity, fun α h v ↦ ?_⟩
  rw [h.apply_eq_sum_prod_conj_smul_basis b, mul_assoc, mul_comm (∑ f : Fin k → ι, _),
    ← mul_assoc, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun f _ ↦ ?_)
  rw [norm_smul, norm_prod]
  gcongr
  calc ∏ a, ‖conj (b.repr (v a) (f a))‖ ≤ ∏ a, ‖L‖ * ‖v a‖ := by
        gcongr with a
        rw [Complex.norm_conj]
        exact hL _ _
    _ = ‖L‖ ^ k * ∏ a, ‖v a‖ := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end ContinuousAlternatingMap

namespace SymplecticGeometry

namespace WithHermitianGram

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {k : ℕ} [FiniteDimensional ℝ E]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- Over a compact subset `K` of the target of the extended chart at `x`, the Hermitian Gram norm
of a form is bounded by a constant times a bound on its pullback by the inverse chart: there is `C`
such that, at every `y ∈ K`, if a form `η` at `φ⁻¹ y` satisfies
`‖η (dφ⁻¹ v₁, …, dφ⁻¹ vₖ)‖ ≤ B ∏ ‖vᵢ‖` for all vectors `vᵢ` of the model, with `0 ≤ B`, then
`‖η‖ ≤ C B`. This is the converse of `exists_norm_symm_apply_mfderivWithin_extChartAt_symm_le`. -/
theorem exists_norm_le_of_norm_apply_mfderivWithin_extChartAt_symm_le (x : M) {K : Set E}
    (hK : IsCompact K) (hKt : K ⊆ (extChartAt I x).target) :
    ∃ C : NNReal, ∀ y ∈ K, ∀ (η : WithHermitianGram I M k ((extChartAt I x).symm y)) (B : ℝ),
      0 ≤ B → (∀ v : Fin k → E,
        ‖(toWithHermitianGram I M k ((extChartAt I x).symm y)).symm η
          (fun i ↦ mfderivWithin 𝓘(ℝ, E) I (extChartAt I x).symm (Set.range I) y (v i))‖ ≤
        B * ∏ i, ‖v i‖) → ‖η‖ ≤ C * B := by
  set e := trivializationAt (E [⋀^Fin k]→L[ℝ] ℂ) (WithHermitianGram I M k) x
  have hbase : ∀ y ∈ (extChartAt I x).target, (extChartAt I x).symm y ∈ e.baseSet := by
    intro y hy
    rw [trivializationAt_baseSet]
    exact TauCeti.extChartAt_symm_mem_chart_source hy
  -- Over the image of `K`, the fibre norm is at most `C` times the model norm of the coordinates.
  obtain ⟨C, _, hC⟩ := e.exists_norm_symm_le_and_norm_le_of_isCompact ℂ
    (hK.image_of_continuousOn ((continuousOn_extChartAt_symm x).mono hKt))
    (by rintro _ ⟨y, hy, rfl⟩; exact hbase y (hKt hy))
  refine ⟨C, fun y hy η B hB hη ↦ ?_⟩
  have hc := (hC _ ⟨y, hy, rfl⟩ (e ⟨(extChartAt I x).symm y, η⟩).2).1
  rw [e.symm_apply_apply_mk (hbase y (hKt hy))] at hc
  refine hc.trans ?_
  gcongr
  refine ContinuousAlternatingMap.opNorm_le_bound _ hB fun v ↦ ?_
  rw [trivializationAt_extChartAt_symm_apply_snd_apply x (hKt hy)]
  exact hη v

end WithHermitianGram

open TauCeti WithHermitianGram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {ι : Type*}
  [Fintype ι] {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  (b : Module.Basis ι ℂ E) (p : M)
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

attribute [local instance] TauCeti.ComplexManifold.isManifold_real

variable [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

/-- **The Gram norm of a `(0,k)`-covector against its values on coordinate vectors.** Let `φ` be
the chart at `p` and `K` a compact subset of its target. There is a constant `C` such that, for
every `z ∈ K` and every complex `k`-form `α` at `φ.symm z` of type `(0,k)` for the complex
structure of `M`, the Hermitian Gram norm of `α` is at most `C` times the sum, over all families
`f` of indices, of `‖α (dφ⁻¹ (b (f 1)), …, dφ⁻¹ (b (f k)))‖`. -/
theorem exists_norm_toWithHermitianGram_le_sum_norm_apply_mfderivWithin (k : ℕ) {K : Set E}
    (hK : IsCompact K) (hKt : K ⊆ (extChartAt 𝓘(ℝ, E) p).target) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ K,
      ∀ α : TangentSpace 𝓘(ℝ, E) ((extChartAt 𝓘(ℝ, E) p).symm z) [⋀^Fin k]→L[ℝ] ℂ,
      α.IsOfType ((SmoothAlmostComplexStructure.ofComplexManifold E M).toEndomorphism
        ((extChartAt 𝓘(ℝ, E) p).symm z)) 0 k →
      ‖toWithHermitianGram 𝓘(ℝ, E) M k ((extChartAt 𝓘(ℝ, E) p).symm z) α‖ ≤
        C * ∑ f : Fin k → ι, ‖α (fun a ↦
          mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm (range 𝓘(ℝ, E)) z
            (b (f a)))‖ := by
  obtain ⟨C₁, hC₁⟩ := exists_norm_le_of_norm_apply_mfderivWithin_extChartAt_symm_le (k := k)
    (M := M) p hK hKt
  obtain ⟨C₂, hC₂, hb⟩ :=
    ContinuousAlternatingMap.IsOfType.exists_norm_apply_le_sum_norm_apply_basis (F := ℂ) (k := k) b
  refine ⟨C₁ * C₂, by positivity, fun z hz α hα ↦ ?_⟩
  set d : E →L[ℝ] E :=
    mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm (range 𝓘(ℝ, E)) z
  -- The pullback of `α` to `E` by the complex linear map `d` has type `(0,k)` on `E`.
  let β : E [⋀^Fin k]→L[ℝ] ℂ := α.compContinuousLinearMap d
  have hβ : β.IsOfType (Complex.I • ContinuousLinearMap.id ℝ E) 0 k :=
    hα.compContinuousLinearMap fun w ↦ by
      rw [SmoothAlmostComplexStructure.toEndomorphism_ofComplexManifold_apply]
      exact (mfderivWithin_extChartAt_symm_smul ℝ (hKt hz) Complex.I w).symm
  have h := hC₁ z hz (toWithHermitianGram 𝓘(ℝ, E) M k _ α) (C₂ * ∑ f : Fin k → ι,
    ‖β (fun a ↦ b (f a))‖) (by positivity) fun v ↦ by
      rw [ContinuousLinearEquiv.symm_apply_apply]
      exact hb β hβ v
  calc _ ≤ (C₁ : ℝ) * (C₂ * ∑ f : Fin k → ι, ‖β (fun a ↦ b (f a))‖) := h
    _ = _ := by rw [mul_assoc]; rfl

/-- **The readings of a `1`-form against its Gram norm.** Let `φ` be the chart at `p` and `K` a
compact subset of its target. There is a constant `C` such that, for every `z ∈ K` and every rough
`1`-form `f`, the readings `RoughForm.coordFrameReading b p f z` of `f` on the vectors `b k` have
norm at most `C` times the Hermitian Gram norm of `f` at `φ.symm z`. -/
theorem exists_norm_coordFrameReading_le_norm_toWithHermitianGram {K : Set E}
    (hK : IsCompact K) (hKt : K ⊆ (extChartAt 𝓘(ℝ, E) p).target) :
    ∃ C : ℝ, ∀ z ∈ K, ∀ f : RoughForm 𝓘(ℝ, E) M ℂ 1,
      ‖RoughForm.coordFrameReading b p f z‖ ≤
        C * ‖toWithHermitianGram 𝓘(ℝ, E) M 1 ((extChartAt 𝓘(ℝ, E) p).symm z)
          (f ((extChartAt 𝓘(ℝ, E) p).symm z))‖ := by
  obtain ⟨C, hC⟩ := exists_norm_symm_apply_mfderivWithin_extChartAt_symm_le (k := 1) (M := M) p hK
    hKt
  refine ⟨C * ∑ l, ‖b l‖, fun z hz f ↦ (pi_norm_le_iff_of_nonneg (by positivity)).2 fun l ↦ ?_⟩
  have h := hC z hz (toWithHermitianGram 𝓘(ℝ, E) M 1 _ (f ((extChartAt 𝓘(ℝ, E) p).symm z)))
    ![b l]
  rw [ContinuousLinearEquiv.symm_apply_apply] at h
  rw [RoughForm.coordFrameReading_apply_eq_apply_mfderivWithin]
  have hl : ‖b l‖ ≤ ∑ l, ‖b l‖ :=
    Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ l)
  calc _ ≤ C * ‖toWithHermitianGram 𝓘(ℝ, E) M 1 _ (f ((extChartAt 𝓘(ℝ, E) p).symm z))‖ *
        ∏ i, ‖![b l] i‖ := by
        convert h using 3
        ext i
        fin_cases i
        rfl
    _ ≤ _ := by
        rw [Fin.prod_univ_one, Matrix.cons_val_zero, mul_right_comm]
        gcongr

/-- **The readings of a `2`-form against its Gram norm.** Let `φ` be the chart at `p` and `K` a
compact subset of its target. There is a constant `C` such that, for every `z ∈ K` and every rough
`2`-form `h`, the readings `RoughForm.coordFrameReading₂ b p h z` of `h` on the pairs of vectors
`(b i, b l)` have norm at most `C` times the Hermitian Gram norm of `h` at `φ.symm z`. -/
theorem exists_norm_coordFrameReading₂_le_norm_toWithHermitianGram {K : Set E}
    (hK : IsCompact K) (hKt : K ⊆ (extChartAt 𝓘(ℝ, E) p).target) :
    ∃ C : ℝ, ∀ z ∈ K, ∀ h : RoughForm 𝓘(ℝ, E) M ℂ 2,
      ‖RoughForm.coordFrameReading₂ b p h z‖ ≤
        C * ‖toWithHermitianGram 𝓘(ℝ, E) M 2 ((extChartAt 𝓘(ℝ, E) p).symm z)
          (h ((extChartAt 𝓘(ℝ, E) p).symm z))‖ := by
  obtain ⟨C, hC⟩ := exists_norm_symm_apply_mfderivWithin_extChartAt_symm_le (k := 2) (M := M) p hK
    hKt
  refine ⟨C * (∑ l, ‖b l‖) ^ 2, fun z hz h ↦ (pi_norm_le_iff_of_nonneg (by positivity)).2
    fun i ↦ (pi_norm_le_iff_of_nonneg (by positivity)).2 fun l ↦ ?_⟩
  have h' := hC z hz (toWithHermitianGram 𝓘(ℝ, E) M 2 _ (h ((extChartAt 𝓘(ℝ, E) p).symm z)))
    ![b i, b l]
  rw [ContinuousLinearEquiv.symm_apply_apply] at h'
  rw [RoughForm.coordFrameReading₂_apply_eq_apply_mfderivWithin]
  have hl (l : ι) : ‖b l‖ ≤ ∑ l, ‖b l‖ :=
    Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ l)
  calc _ ≤ C * ‖toWithHermitianGram 𝓘(ℝ, E) M 2 _ (h ((extChartAt 𝓘(ℝ, E) p).symm z))‖ *
        ∏ j, ‖![b i, b l] j‖ := by
        convert h' using 3
        ext j
        fin_cases j <;> rfl
    _ ≤ _ := by
        rw [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero,
          mul_right_comm, sq]
        gcongr
        · exact hl i
        · exact hl l

/-- **The Gram norm of a `(0,1)`-form against its readings.** Let `φ` be the chart at `p` and `K` a
compact subset of its target. There is a constant `C` such that, for every `z ∈ K` and every rough
`1`-form `f` whose value at `φ.symm z` has type `(0,1)` for the complex structure of `M`, the
Hermitian Gram norm of `f` at `φ.symm z` is at most `C` times the norm of its readings
`RoughForm.coordFrameReading b p f z`. -/
theorem exists_norm_toWithHermitianGram_le_norm_coordFrameReading {K : Set E}
    (hK : IsCompact K) (hKt : K ⊆ (extChartAt 𝓘(ℝ, E) p).target) :
    ∃ C : ℝ, ∀ z ∈ K, ∀ f : RoughForm 𝓘(ℝ, E) M ℂ 1,
      (f ((extChartAt 𝓘(ℝ, E) p).symm z)).IsOfType
        ((SmoothAlmostComplexStructure.ofComplexManifold E M).toEndomorphism
          ((extChartAt 𝓘(ℝ, E) p).symm z)) 0 1 →
      ‖toWithHermitianGram 𝓘(ℝ, E) M 1 ((extChartAt 𝓘(ℝ, E) p).symm z)
          (f ((extChartAt 𝓘(ℝ, E) p).symm z))‖ ≤
        C * ‖RoughForm.coordFrameReading b p f z‖ := by
  obtain ⟨C, hC0, hC⟩ :=
    exists_norm_toWithHermitianGram_le_sum_norm_apply_mfderivWithin b p 1 hK hKt
  refine ⟨C * Fintype.card (Fin 1 → ι), fun z hz f hf ↦ (hC z hz _ hf).trans ?_⟩
  rw [mul_assoc]
  gcongr
  refine (Finset.sum_le_card_nsmul _ _ ‖RoughForm.coordFrameReading b p f z‖
    fun g _ ↦ ?_).trans (by simp)
  refine le_of_eq_of_le ?_ (norm_le_pi_norm (RoughForm.coordFrameReading b p f z) (g 0))
  rw [RoughForm.coordFrameReading_apply_eq_apply_mfderivWithin]
  congr 2
  ext a
  fin_cases a
  rfl

/-- **The Gram norm of a `(0,2)`-form against its readings.** Let `φ` be the chart at `p` and `K` a
compact subset of its target. There is a constant `C` such that, for every `z ∈ K` and every rough
`2`-form `h` whose value at `φ.symm z` has type `(0,2)` for the complex structure of `M`, the
Hermitian Gram norm of `h` at `φ.symm z` is at most `C` times the norm of its readings
`RoughForm.coordFrameReading₂ b p h z`. -/
theorem exists_norm_toWithHermitianGram_le_norm_coordFrameReading₂ {K : Set E}
    (hK : IsCompact K) (hKt : K ⊆ (extChartAt 𝓘(ℝ, E) p).target) :
    ∃ C : ℝ, ∀ z ∈ K, ∀ h : RoughForm 𝓘(ℝ, E) M ℂ 2,
      (h ((extChartAt 𝓘(ℝ, E) p).symm z)).IsOfType
        ((SmoothAlmostComplexStructure.ofComplexManifold E M).toEndomorphism
          ((extChartAt 𝓘(ℝ, E) p).symm z)) 0 2 →
      ‖toWithHermitianGram 𝓘(ℝ, E) M 2 ((extChartAt 𝓘(ℝ, E) p).symm z)
          (h ((extChartAt 𝓘(ℝ, E) p).symm z))‖ ≤
        C * ‖RoughForm.coordFrameReading₂ b p h z‖ := by
  obtain ⟨C, hC0, hC⟩ :=
    exists_norm_toWithHermitianGram_le_sum_norm_apply_mfderivWithin b p 2 hK hKt
  refine ⟨C * Fintype.card (Fin 2 → ι), fun z hz h hh ↦ (hC z hz _ hh).trans ?_⟩
  rw [mul_assoc]
  gcongr
  refine (Finset.sum_le_card_nsmul _ _ ‖RoughForm.coordFrameReading₂ b p h z‖
    fun g _ ↦ ?_).trans (by simp)
  refine le_of_eq_of_le ?_ ((norm_le_pi_norm (RoughForm.coordFrameReading₂ b p h z (g 0))
    (g 1)).trans (norm_le_pi_norm (RoughForm.coordFrameReading₂ b p h z) (g 0)))
  rw [RoughForm.coordFrameReading₂_apply_eq_apply_mfderivWithin]
  congr 2
  ext a
  fin_cases a <;> rfl

end SymplecticGeometry

end
