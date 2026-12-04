/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import SymplecticGeometry.Analysis.Complex.Pi
public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.Shape.Basic
public import TauCeti.Analysis.InnerProductSpace.Euclidean.Complex
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Basic
public import TauCeti.LinearAlgebra.TotallyReal.Basic

import SymplecticGeometry.LinearAlgebra.Projection
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.Chart
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.ComplexFrame
import SymplecticGeometry.Geometry.Manifold.Complex.TotallyReal.Stability
import SymplecticGeometry.Geometry.Manifold.LocalDiffeomorph.Basic
import SymplecticGeometry.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.LinearAlgebra.TotallyReal.Frame

/-!
# A chart around a totally real disc, thickened to full dimension

Let `V` be a real manifold modelled on a complex space `E` of complex dimension `n`, with a smooth
almost complex structure `J`, and let `ι : F → V` be a smooth embedding of a finite-dimensional
real space whose tangent images are totally real for `J`. Given a linear injection
`L₀ : F → ℝⁿ`, this file builds a partial diffeomorphism `Ψ` from an open subset of `ℂⁿ`
(`Fin n → ℂ`) into `V` that sends the real point `L₀ x` to `ι x` and whose differential at those
points carries multiplication by `i` to `J`. Its restriction to the real points `ℝⁿ` is then a
maximal totally real embedding near the image of `L₀`, which is how Cieliebak and Eliashberg
thicken a totally real disc to a totally real submanifold of full dimension before making the
complex structure integrable near it.

The construction:

1. `F` is identified with `ℝᵏ`, `k = dim F`, by a linear isomorphism `e`. The complex frame
   along `ι ∘ e` of `SymplecticGeometry.exists_complexFrame_mfderiv` gives `J`-linear isomorphisms
   `A x : ℂᵏ × ℂᵐ → T_(ι (e x)) V`, `m = n - k`, extending the differential of `ι ∘ e` along the
   model disc `SymplecticGeometry.modelDisc k m`. That `k ≤ n` follows from the injectivity of
   the extension of `dι` along `J` (`SymplecticGeometry.complexExtensionOf_mfderiv_injective`).
2. The chart `SymplecticGeometry.exists_partialDiffeomorph_modelDisc` realizes these frames as the
   differential of a partial diffeomorphism `Φ₀` from `ℂᵏ × ℂᵐ` along the model disc.
3. A complex-linear isomorphism `T : ℂⁿ → ℂᵏ × ℂᵐ` sends the real point `L₀ (e x)` to the point
   `x` of the model disc
   (`SymplecticGeometry.exists_continuousLinearEquiv_piOfRealCLM_eq_modelDisc`):
   it is the complexification (`ContinuousLinearEquiv.complexifyPi`) of a real-linear isomorphism
   `ℝᵏ × ℝᵐ ≃ ℝⁿ` extending `L₀ ∘ e` (`LinearMap.exists_linearEquiv_prod_apply_inl`), followed
   by `EuclideanSpace.sumEquivProd`. Then `Ψ = Φ₀ ∘ T`.
4. At the real points `L₀ x`, the differential of `Ψ` is `A (e⁻¹ x) ∘ T`, so it is bijective and
   carries multiplication by `i` to `J`. Such a map carries the real points `ℝⁿ` onto a maximal
   totally real subspace (`SymplecticGeometry.isMaximalTotallyReal_range_comp_piOfRealCLM`, from
   Tau Ceti's `TauCeti.isMaximalTotallyReal_range_of_bijective_coprod`), and maximal total reality
   of tangent images is open (the library's
   `TauCeti.ContMDiffAlmostComplexStructure.eventually_nhdsSet_isMaximalTotallyReal_range_mfderiv`),
   so it holds on an open neighbourhood of the image of `L₀` in `ℝⁿ`
   (`PartialDiffeomorph.exists_isOpen_isMaximalTotallyReal_comp_piOfRealCLM`).

## Main definitions

* `ContinuousLinearEquiv.complexifyPi`: the complexification `ℂ^ι ≃ ℂ^κ`,
  `x + i y ↦ R x + i R y`, of a real-linear equivalence `R : ℝ^ι ≃ ℝ^κ`.

## Main results

* `SymplecticGeometry.isMaximalTotallyReal_range_comp_piOfRealCLM`: a real-linear bijection
  `ℂ^ι → W` carrying multiplication by `i` to `J` maps the real points onto a maximal totally
  real subspace for `J`.
* `PartialDiffeomorph.exists_isOpen_isMaximalTotallyReal_comp_piOfRealCLM`: if the differential
  of a partial diffeomorphism from `ℂ^ι` is bijective and carries `i` to `J` at the real points of
  a set `K`, its restriction to the real points is maximal totally real near `K`.
* `SymplecticGeometry.exists_continuousLinearEquiv_piOfRealCLM_eq_modelDisc`: complex coordinates
  on `ℂⁿ` in which the real points of an injective `L : ℝᵏ → ℝⁿ` are the model disc.
* `SymplecticGeometry.exists_partialDiffeomorph_piOfRealCLM_of_isTotallyReal`: the chart around a
  totally real embedding, thickened to full dimension.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Proposition 5.55 and its proof, and Chapter 8.
-/

public section

noncomputable section

open Manifold Set Function Module
open scoped ContDiff Topology

namespace ContinuousLinearEquiv

variable {ι κ : Type*} [Fintype κ]

/-- The complexification of a real-linear equivalence `R : (ι → ℝ) ≃ ℝ^κ`: the real-linear
equivalence `(ι → ℂ) ≃ ℂ^κ` sending `x + i y` to `R x + i R y`, for real `x` and `y`. -/
def complexifyPi (R : (ι → ℝ) ≃L[ℝ] EuclideanSpace ℝ κ) : (ι → ℂ) ≃L[ℝ] EuclideanSpace ℂ κ :=
  ofContinuousLinearMap
    ((TauCeti.complexEuclideanEquivRealProd κ).symm.toContinuousLinearMap.comp
      ((R.toContinuousLinearMap.comp (Complex.piReCLM ι)).prod
        (R.toContinuousLinearMap.comp (Complex.piImCLM ι))))
    ((Complex.piOfRealCLM ι).comp (R.symm.toContinuousLinearMap.comp
        ((ContinuousLinearMap.fst ℝ _ _).comp
          (TauCeti.complexEuclideanEquivRealProd κ).toContinuousLinearMap)) +
      Complex.I • (Complex.piOfRealCLM ι).comp (R.symm.toContinuousLinearMap.comp
        ((ContinuousLinearMap.snd ℝ _ _).comp
          (TauCeti.complexEuclideanEquivRealProd κ).toContinuousLinearMap)))
    (ContinuousLinearMap.ext fun w ↦ by
      simp only [ContinuousLinearMap.comp_apply, _root_.add_apply, _root_.smul_apply,
        ContinuousLinearMap.prod_apply, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        Complex.piReCLM_piOfRealCLM_add_I_smul, Complex.piImCLM_piOfRealCLM_add_I_smul,
        ContinuousLinearEquiv.apply_symm_apply, Prod.mk.eta, ContinuousLinearEquiv.symm_apply_apply,
        ContinuousLinearMap.id_apply])
    (ContinuousLinearMap.ext fun z ↦ by
      simpa using congrArg (· z) (Complex.piOfRealCLM_comp_piReCLM_add_I_smul (ι := ι)))

/-- The complexification of `R` sends `z` to the point with real part `R (re z)` and imaginary
part `R (im z)`. -/
theorem complexifyPi_apply (R : (ι → ℝ) ≃L[ℝ] EuclideanSpace ℝ κ) (z : ι → ℂ) :
    R.complexifyPi z = (TauCeti.complexEuclideanEquivRealProd κ).symm
      (R (Complex.piReCLM ι z), R (Complex.piImCLM ι z)) :=
  (rfl)

/-- The complexification of `R` sends the real point `x` to the real point `R x`. -/
theorem complexifyPi_apply_piOfRealCLM (R : (ι → ℝ) ≃L[ℝ] EuclideanSpace ℝ κ) (x : ι → ℝ) :
    R.complexifyPi (Complex.piOfRealCLM ι x) =
      (TauCeti.complexEuclideanEquivRealProd κ).symm (R x, 0) := by
  rw [complexifyPi_apply]
  congr 3
  · ext i; simp [Complex.piReCLM_apply, Complex.piOfRealCLM_apply]
  · rw [← map_zero R]; congr 1; ext i; simp [Complex.piImCLM_apply, Complex.piOfRealCLM_apply]

/-- The complexification of `R` is complex linear: it commutes with multiplication by `i`. -/
theorem complexifyPi_I_smul (R : (ι → ℝ) ≃L[ℝ] EuclideanSpace ℝ κ) (z : ι → ℂ) :
    R.complexifyPi (Complex.I • z) = Complex.I • R.complexifyPi z := by
  have hre : Complex.piReCLM ι (Complex.I • z) = -Complex.piImCLM ι z := by
    ext i; simp [Complex.piReCLM_apply, Complex.piImCLM_apply]
  have him : Complex.piImCLM ι (Complex.I • z) = Complex.piReCLM ι z := by
    ext i; simp [Complex.piReCLM_apply, Complex.piImCLM_apply]
  rw [complexifyPi_apply, complexifyPi_apply, hre, him, map_neg]
  ext i
  simp only [TauCeti.complexEuclideanEquivRealProd_symm_apply, PiLp.smul_apply, smul_eq_mul,
    PiLp.neg_apply, Complex.ofReal_neg]
  ring_nf
  simp only [Complex.I_sq]
  ring

end ContinuousLinearEquiv

namespace SymplecticGeometry

open TauCeti ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {V : Type*} [TopologicalSpace V] [ChartedSpace E V] [IsManifold 𝓘(ℝ, E) ∞ V] [T2Space V]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- Let `D : ℂ^ι → W` be a real-linear bijection that carries multiplication by `i` to a linear
map `J` of `W`. Then `D` carries the real points `ℝ^ι` onto a maximal totally real subspace for
`J`. -/
theorem isMaximalTotallyReal_range_comp_piOfRealCLM {ι W : Type*} [AddCommGroup W] [Module ℝ W]
    {D : (ι → ℂ) →ₗ[ℝ] W} (hD : Bijective D) {J : W →ₗ[ℝ] W}
    (hDJ : ∀ v, D (Complex.I • v) = J (D v)) :
    IsMaximalTotallyReal J (LinearMap.range (D ∘ₗ (Complex.piOfRealCLM ι).toLinearMap)) := by
  refine isMaximalTotallyReal_range_of_bijective_coprod ?_
  -- The doubled frame is `D` after the bijection `(x, y) ↦ x + i y` of `ℝ^ι × ℝ^ι` with `ℂ^ι`.
  have hg : Bijective fun p : (ι → ℝ) × (ι → ℝ) ↦
      Complex.piOfRealCLM ι p.1 + Complex.I • Complex.piOfRealCLM ι p.2 := by
    refine bijective_iff_has_inverse.2 ⟨fun z ↦ (Complex.piReCLM ι z, Complex.piImCLM ι z),
      fun p ↦ ?_, fun z ↦ ?_⟩
    · simp
    · simpa using congrArg (· z) (Complex.piOfRealCLM_comp_piReCLM_add_I_smul (ι := ι))
  have h : ⇑((D ∘ₗ (Complex.piOfRealCLM ι).toLinearMap).coprod
      (J ∘ₗ D ∘ₗ (Complex.piOfRealCLM ι).toLinearMap)) =
      D ∘ fun p : (ι → ℝ) × (ι → ℝ) ↦
        Complex.piOfRealCLM ι p.1 + Complex.I • Complex.piOfRealCLM ι p.2 := by
    ext p
    simp [hDJ]
  rw [h]
  exact hD.comp hg

section RealPoints

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {M : Type*} [TopologicalSpace M] [ChartedSpace E' M] [IsManifold 𝓘(ℝ, E') ∞ M]
  {ι : Type*} [Fintype ι]

/-- **Maximal total reality of the real points near a set.** Let `J` be a smooth almost complex
structure on `M`, `Ψ` a smooth partial diffeomorphism from `ℂ^ι` to `M`, and `K ⊆ ℝ^ι` a set
whose real points lie in the source of `Ψ`, at which the differential of `Ψ` is bijective and
carries multiplication by `i` to `J`. Then on an open neighbourhood `U` of `K` the real points
lie in the source of `Ψ`, and the tangent images of the restriction of `Ψ` to the real points
are maximal totally real for `J`. -/
theorem _root_.PartialDiffeomorph.exists_isOpen_isMaximalTotallyReal_comp_piOfRealCLM
    (J : SmoothAlmostComplexStructure 𝓘(ℝ, E') M)
    (Ψ : PartialDiffeomorph 𝓘(ℝ, ι → ℂ) 𝓘(ℝ, E') (ι → ℂ) M ∞) {K : Set (ι → ℝ)}
    (hK : ∀ y ∈ K, Complex.piOfRealCLM ι y ∈ Ψ.source)
    (hD : ∀ y ∈ K, Bijective (mfderiv 𝓘(ℝ, ι → ℂ) 𝓘(ℝ, E') Ψ (Complex.piOfRealCLM ι y)))
    (hJ : ∀ y ∈ K, ∀ v : ι → ℂ,
      mfderiv 𝓘(ℝ, ι → ℂ) 𝓘(ℝ, E') Ψ (Complex.piOfRealCLM ι y) (Complex.I • v) =
        J.toEndomorphism (Ψ (Complex.piOfRealCLM ι y))
          (mfderiv 𝓘(ℝ, ι → ℂ) 𝓘(ℝ, E') Ψ (Complex.piOfRealCLM ι y) v)) :
    ∃ U : Set (ι → ℝ), IsOpen U ∧ K ⊆ U ∧ ∀ y ∈ U, Complex.piOfRealCLM ι y ∈ Ψ.source ∧
      IsMaximalTotallyReal (J.toEndomorphism (Ψ (Complex.piOfRealCLM ι y))).toLinearMap
        (LinearMap.range (mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E')
          (Ψ ∘ Complex.piOfRealCLM ι) y).toLinearMap) := by
  set re := Complex.piOfRealCLM ι
  -- The differential of `Ψ ∘ re` is that of `Ψ` on the real vectors.
  have hdr (y : ι → ℝ) (hy : re y ∈ Ψ.source) (w : ι → ℝ) :
      mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E') (Ψ ∘ re) y w =
        mfderiv 𝓘(ℝ, ι → ℂ) 𝓘(ℝ, E') Ψ (re y) (re w) :=
    mfderiv_comp_continuousLinearMap_apply re ((Ψ.contMDiffAt hy).mdifferentiableAt (by simp)) w
  have hinj (y : ι → ℝ) (hy : y ∈ K) :
      Injective (mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E') (Ψ ∘ re) y) := fun w w' h ↦
    Complex.piOfRealCLM_injective ((hD y hy).injective
      ((hdr _ (hK y hy) w).symm.trans (h.trans (hdr _ (hK y hy) w'))))
  have hmax (y : ι → ℝ) (hy : y ∈ K) :
      IsMaximalTotallyReal (J.toEndomorphism (Ψ (re y))).toLinearMap
        (LinearMap.range (mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E') (Ψ ∘ re) y).toLinearMap) := by
    have h : (mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E') (Ψ ∘ re) y).toLinearMap =
        (mfderiv 𝓘(ℝ, ι → ℂ) 𝓘(ℝ, E') Ψ (re y)).toLinearMap ∘ₗ re.toLinearMap :=
      LinearMap.ext (hdr _ (hK y hy))
    rw [h]
    exact isMaximalTotallyReal_range_comp_piOfRealCLM (hD y hy) (hJ y hy)
  -- Maximal total reality is open.
  have hev := (J.toContMDiff 1).eventually_nhdsSet_isMaximalTotallyReal_range_mfderiv
    (I' := 𝓘(ℝ, ι → ℝ)) (f := Ψ ∘ re) (K := K)
    (fun y hy ↦ ((Ψ.contMDiffAt (hK y hy)).of_le (by simp)).comp _
      re.contDiff.contMDiff.contMDiffAt)
    hinj (fun y hy ↦ by simpa using hmax y hy)
  obtain ⟨U, hUo, hKU, hU⟩ := mem_nhdsSet_iff_exists.1 (hev.and
    ((Ψ.open_source.preimage re.continuous).mem_nhdsSet.2 hK))
  exact ⟨U, hUo, hKU, fun y hy ↦ ⟨(hU hy).2, by simpa using (hU hy).1⟩⟩

end RealPoints

/-- **Complex coordinates in which a real subspace is the model disc.** For an injective linear
map `L : ℝᵏ → ℝⁿ`, there is a real-linear isomorphism `T : ℂⁿ ≃ ℂᵏ × ℂⁿ⁻ᵏ` that commutes with
multiplication by `i` and sends each real point `L a` to the point `modelDisc k (n - k) a` of the
model disc. -/
theorem exists_continuousLinearEquiv_piOfRealCLM_eq_modelDisc {k n : ℕ} (hkn : k ≤ n)
    {L : EuclideanSpace ℝ (Fin k) →L[ℝ] Fin n → ℝ} (hL : Injective L) :
    ∃ T : (Fin n → ℂ) ≃L[ℝ] EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin (n - k)),
      (∀ z, T (Complex.I • z) = Complex.I • T z) ∧
        ∀ a, T (Complex.piOfRealCLM (Fin n) (L a)) = modelDisc k (n - k) a := by
  -- A real isomorphism `ℝᵏ × ℝⁿ⁻ᵏ ≃ ℝⁿ` extending `L`, complexified.
  obtain ⟨P₀, hP₀⟩ := LinearMap.exists_linearEquiv_prod_apply_inl
    (V₂ := EuclideanSpace ℝ (Fin (n - k))) (L := L.toLinearMap) hL (by simp; omega)
  let P : EuclideanSpace ℝ (Fin k ⊕ Fin (n - k)) ≃L[ℝ] (Fin n → ℝ) :=
    EuclideanSpace.sumEquivProd.trans P₀.toContinuousLinearEquiv
  have hP (a : EuclideanSpace ℝ (Fin k)) :
      P.symm (L a) = EuclideanSpace.sumEquivProd.symm (a, 0) := by
    rw [P.symm_apply_eq]
    simp [P, hP₀]
  refine ⟨P.symm.complexifyPi.trans
      ((EuclideanSpace.sumEquivProd (𝕜 := ℂ)).toLinearEquiv.restrictScalars
        ℝ).toContinuousLinearEquiv, fun z ↦ ?_, fun a ↦ ?_⟩
  · simp [ContinuousLinearEquiv.complexifyPi_I_smul]
  · simp only [ContinuousLinearEquiv.trans_apply,
      ContinuousLinearEquiv.complexifyPi_apply_piOfRealCLM, hP]
    ext j
    · simp [modelDisc_apply, TauCeti.complexEuclideanEquivRealProd_symm_apply]
    · simp [modelDisc_apply, TauCeti.complexEuclideanEquivRealProd_symm_apply]

/-- **A chart around a totally real disc, thickened to full dimension.** Let `V` be a real
manifold modelled on a finite-dimensional complex space `E` with `dim_ℂ E = n`, `J` a smooth
almost complex structure on `V`, `ι : F → V` a smooth embedding of a finite-dimensional real space
whose tangent images are totally real for `J`, and `L₀ : F → ℝⁿ` an injective linear map. Then,
there is a smooth partial diffeomorphism `Ψ` from `ℂⁿ` to `V` whose target contains the image of
`ι` and lies in a given open neighbourhood `O` of it, such that, writing `re y = (y i : ℂ)ᵢ`:
* the real points `re (L₀ x)` lie in the source of `Ψ`, and `Ψ (re (L₀ x)) = ι x`;
* at these points the differential of `Ψ` carries multiplication by `i` to `J`;
* on an open neighbourhood `U` of the image of `L₀` in `ℝⁿ`, `re` maps into the source of `Ψ`
  and the tangent images of `Ψ ∘ re` are maximal totally real for `J`. -/
theorem exists_partialDiffeomorph_piOfRealCLM_of_isTotallyReal
    (J : SmoothAlmostComplexStructure 𝓘(ℝ, E) V) {n : ℕ} (hn : finrank ℂ E = n)
    {ι : F → V} (hι : IsSmoothEmbedding 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ ι)
    (hιJ : ∀ x, IsTotallyReal (J.toEndomorphism (ι x)).toLinearMap
      (LinearMap.range (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι x).toLinearMap))
    {L₀ : F →L[ℝ] Fin n → ℝ} (hL₀ : Injective L₀)
    {O : Set V} (hO : IsOpen O) (hιO : range ι ⊆ O) :
    ∃ Ψ : PartialDiffeomorph 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, E) (Fin n → ℂ) V ∞,
      range ι ⊆ Ψ.target ∧ Ψ.target ⊆ O ∧ (∀ x, Complex.piOfRealCLM (Fin n) (L₀ x) ∈ Ψ.source) ∧
      (∀ x, Ψ (Complex.piOfRealCLM (Fin n) (L₀ x)) = ι x) ∧
      (∀ x (v : Fin n → ℂ), mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, E) Ψ (Complex.piOfRealCLM (Fin n) (L₀ x))
          (Complex.I • v) =
        J.toEndomorphism (ι x)
          (mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, E) Ψ (Complex.piOfRealCLM (Fin n) (L₀ x)) v)) ∧
      ∃ U : Set (Fin n → ℝ), IsOpen U ∧ range L₀ ⊆ U ∧
        ∀ y ∈ U, Complex.piOfRealCLM (Fin n) y ∈ Ψ.source ∧
          IsMaximalTotallyReal (J.toEndomorphism (Ψ (Complex.piOfRealCLM (Fin n) y))).toLinearMap
            (LinearMap.range (mfderiv 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, E)
              (Ψ ∘ Complex.piOfRealCLM (Fin n)) y).toLinearMap) := by
  classical
  set re := Complex.piOfRealCLM (Fin n)
  -- Step 1: the disc read on `ℝᵏ`, and its complex frame.
  set k := finrank ℝ F
  let e : EuclideanSpace ℝ (Fin k) ≃L[ℝ] F := ContinuousLinearEquiv.ofFinrankEq (by simp [k])
  let eL : EuclideanSpace ℝ (Fin k) →L[ℝ] F := e
  have hιs : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ ι := hι.contMDiff
  have hιes : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, E) ∞ (ι ∘ e) :=
    hιs.comp e.contDiff.contMDiff
  have hd (a w : EuclideanSpace ℝ (Fin k)) :
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, E) (ι ∘ e) a w =
        mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι (e a) (e w) :=
    mfderiv_comp_continuousLinearMap_apply eL ((hιs (e a)).mdifferentiableAt (by simp)) w
  have hinj (a : EuclideanSpace ℝ (Fin k)) :
      Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, E) (ι ∘ e) a) := fun w w' h ↦
    e.injective (hι.isImmersion.mfderiv_injective (by simp) (e a)
      ((hd a w).symm.trans (h.trans (hd a w'))))
  have hR (a : EuclideanSpace ℝ (Fin k)) : IsTotallyReal (J.toEndomorphism ((ι ∘ e) a)).toLinearMap
      (LinearMap.range (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, E) (ι ∘ e) a).toLinearMap) := by
    have hr : LinearMap.range (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, E) (ι ∘ e) a).toLinearMap
        = LinearMap.range (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι (e a)).toLinearMap := by
      ext v
      simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe]
      exact ⟨fun ⟨w, hw⟩ ↦ ⟨e w, (hd a w).symm.trans hw⟩,
        fun ⟨w, hw⟩ ↦ ⟨e.symm w, (hd a (e.symm w)).trans
          ((congrArg (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι (e a)) (e.apply_symm_apply w)).trans hw)⟩⟩
    rw [hr]
    exact hιJ (e a)
  have hkn : k ≤ n := by
    have h := LinearMap.finrank_le_finrank_of_injective
      (complexExtensionOf_mfderiv_injective J (hinj 0) (hR 0))
    rw [finrank_real_of_complex, finrank_real_of_complex, hn] at h
    simpa using h
  obtain ⟨A, hA, hAinv, hAI, hAι⟩ := exists_complexFrame_mfderiv J (m := n - k)
    (hιes.isImmersion_of_injective_mfderiv (by simp) hinj) hR (by omega)
  -- Step 2: the chart along the model disc.
  obtain ⟨Φ₀, hsrc, htgt, hval, hdΦ⟩ := exists_partialDiffeomorph_modelDisc hιes
    (hι.isEmbedding.isInducing.comp e.toHomeomorph.isInducing) hA hAinv hAι hO
    ((range_comp_subset_range _ _).trans hιO)
  -- Step 3: complex coordinates on `ℂⁿ` in which `L₀ ∘ e` is the model disc, and `Ψ = Φ₀ ∘ T`.
  obtain ⟨T, hTI, hTre⟩ := exists_continuousLinearEquiv_piOfRealCLM_eq_modelDisc hkn
    (L := L₀.comp eL) (hL₀.comp e.injective)
  have hTre' (x : F) : T (re (L₀ x)) = modelDisc k (n - k) (e.symm x) := by
    have h := hTre (e.symm x)
    simp only [eL, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      e.apply_symm_apply] at h
    exact h
  let Ψ := T.toPartialDiffeomorph.trans Φ₀
  have hΨ : ⇑Ψ = Φ₀ ∘ T := by
    rw [PartialDiffeomorph.coe_trans, ContinuousLinearEquiv.coe_toPartialDiffeomorph]
  have hTsrc (x : F) : T (re (L₀ x)) ∈ Φ₀.source := hTre' x ▸ hsrc (mem_range_self _)
  have hsrcre (x : F) : re (L₀ x) ∈ Ψ.source := by
    rw [PartialDiffeomorph.trans_source]
    exact ⟨by simp, by simpa using hTsrc x⟩
  have hΨre (x : F) : Ψ (re (L₀ x)) = ι x := by
    rw [hΨ, Function.comp_apply, hTre', hval, Function.comp_apply, e.apply_symm_apply]
  -- Step 4: the differential of `Ψ` at the real points `L₀ x` is `A (e⁻¹ x) ∘ T`.
  have hdre (x : F) (v : Fin n → ℂ) :
      mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, E) Ψ (re (L₀ x)) v = A (e.symm x) (T v) := by
    let TL : (Fin n → ℂ) →L[ℝ] EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin (n - k)) := T
    have h := mfderiv_comp_continuousLinearMap_apply TL
      ((Φ₀.contMDiffAt (hTsrc x)).mdifferentiableAt (by simp)) v
    rw [hΨ, ← hdΦ (e.symm x)]
    exact h.trans (congrArg (fun p ↦ mfderiv
      𝓘(ℝ, EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin (n - k))) 𝓘(ℝ, E) Φ₀ p (T v))
      (hTre' x))
  have hJ (x : F) (v : Fin n → ℂ) :
      mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, E) Ψ (re (L₀ x)) (Complex.I • v) =
        J.toEndomorphism (ι x) (mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, E) Ψ (re (L₀ x)) v) := by
    rw [hdre, hdre, hTI, hAI]
    exact congrArg (fun y ↦ J.toEndomorphism y (A (e.symm x) (T v)))
      (by rw [Function.comp_apply, e.apply_symm_apply])
  have hDbij (x : F) : Bijective (mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, E) Ψ (re (L₀ x))) := by
    rw [show ⇑(mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, E) Ψ (re (L₀ x))) = A (e.symm x) ∘ T from
      funext (hdre x)]
    exact (hAinv _).bijective.comp T.bijective
  -- Step 5: maximal total reality near the image of `L₀`.
  obtain ⟨U, hUo, hKU, hU⟩ := Ψ.exists_isOpen_isMaximalTotallyReal_comp_piOfRealCLM J
    (K := range L₀) (by rintro _ ⟨x, rfl⟩; exact hsrcre x)
    (by rintro _ ⟨x, rfl⟩; exact hDbij x)
    (by
      rintro _ ⟨x, rfl⟩ v
      exact (hJ x v).trans (congrArg (fun y ↦ J.toEndomorphism y
        (mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, E) Ψ (re (L₀ x)) v)) (hΨre x).symm))
  refine ⟨Ψ, ?_, ?_, hsrcre, hΨre, hJ, U, hUo, hKU, hU⟩
  · rintro _ ⟨x, rfl⟩
    rw [← hΨre x]
    exact Ψ.toPartialEquiv.map_source (hsrcre x)
  · rw [PartialDiffeomorph.trans_target]
    exact inter_subset_left.trans htgt

end SymplecticGeometry
