/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Homotopy.Contractible
public import SymplecticGeometry.Analysis.InnerProductSpace.Euclidean.ComplexExtension
public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure

import SymplecticGeometry.Geometry.Manifold.Complex.FamilyFrame
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Tangent.Coordinates
import SymplecticGeometry.LinearAlgebra.Complex.Finrank
import SymplecticGeometry.Logic.Equiv.Basic
import SymplecticGeometry.Topology.VectorBundle.Complement
import SymplecticGeometry.Topology.VectorBundle.Frame
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.ComplexTangentBundle

/-!
# Frames along a map for a smooth almost complex structure

Let `V` be a real manifold modelled on `E`, with a smooth almost complex structure `J`. This file
gathers the linear algebra along a map into `V` that a complex frame along a totally real map is
built from: the extension of the differential of a map `ι : ℝᵏ → V` to `ℂᵏ` along `J`, and a
`J`-linear complement of a family of injective `J`-linear maps into the tangent spaces. Nothing
here uses complex charts.

The extension is `x + i y ↦ dι x + J (dι y)` (`ContinuousLinearMap.complexExtensionOf`), which
takes multiplication by `i` to `J` (`ContinuousLinearMap.complexExtensionOf_apply_I_smul`, with
`J² = -1` given by `TauCeti.SmoothAlmostComplexStructure.square_neg`). It is injective when `dι`
is and its image is totally real for `J` (`ContinuousLinearMap.complexExtensionOf_injective`). In
tangent coordinates it is the doubled frame `(dι, J ∘ dι)` after the splitting of `ℂᵏ` into real
and imaginary parts, so it is smooth since `dι` and `J` are
(`ContMDiffAt.inTangentCoordinates_comp`).

The other factor of a complex frame is a complement of these images. For it, `M` is a real
manifold modelled on a finite-dimensional complex space `E`, with a smooth almost complex
structure `J`, and complex linearity of a map into a tangent space means that it carries
`Complex.I •` to `J`. For a complex manifold, `J` is
`TauCeti.SmoothAlmostComplexStructure.ofComplexManifold`, multiplication by `i` on each tangent
space. For `f : Y → M` a continuous map from a contractible paracompact R₁ space, such as a
disc, the file completes a continuous family of injective `J`-linear maps `L y : G₁ → T_(f y) M`
to a continuous family of `J`-linear isomorphisms `G₁ × G₂ → T_(f y) M`, for `G₂` of the
complementary dimension.

Tau Ceti's `TauCeti.ContMDiffAlmostComplexStructure.exists_continuous_frame` gives a continuous
frame `φ y : E ≃ T_(f y) M` along `f` carrying `Complex.I •` to `J`. The maps
`(φ y)⁻¹ ∘ L y : G₁ → E` are then a continuous family of injective complex-linear maps into the
fixed space `E` (`SymplecticGeometry.Bundle.continuous_frame_symm_comp`), and a continuous
complement of their ranges (`Continuous.exists_continuous_isInvertible_coprod`), carried back by
`φ y`, gives the second factor.

For `ι` smooth, such a complement can be taken smooth in tangent coordinates when `L` is. This
is the case `j x = J (ι x)` of
`exists_contMDiffAt_inTangentCoordinates_isInvertible_coprod_of_continuous_of_family`
(`Geometry/Manifold/Complex/FamilyFrame.lean`), for a family of complex structures `j x` on the
tangent spaces along `ι` that is smooth in tangent coordinates.

## Main results

* `SymplecticGeometry.complexExtensionOf_mfderiv_injective`: for a smooth almost complex
  structure `J`, the extension along `J` of an injective differential whose image is totally real
  for `J` is injective.
* `SymplecticGeometry.contMDiffAt_inTangentCoordinates_complexExtensionOf_mfderiv`: the extension
  along `J` of the differential of a map `ι` smooth at a point is smooth in tangent coordinates
  there.
* `SymplecticGeometry.exists_continuous_isInvertible_coprod_tangentSpace`: for a smooth almost
  complex structure `J`, a continuous family of injective `J`-linear maps into the tangent spaces
  along a map from a contractible space extends to a continuous family of `J`-linear
  isomorphisms.
* `SymplecticGeometry.exists_contMDiffAt_inTangentCoordinates_isInvertible_coprod_of_continuous`:
  along a smooth map, a continuous `J`-linear complement of a family smooth in tangent
  coordinates can be replaced by one smooth in tangent coordinates.
* `SymplecticGeometry.exists_contMDiffAt_inTangentCoordinates_isInvertible_coprod`: over a
  contractible manifold, a family of injective `J`-linear maps into the tangent spaces, smooth
  in tangent coordinates, extends to a family of `J`-linear isomorphisms smooth in tangent
  coordinates.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Proposition 5.55 and its proof (a chart along a totally real disc).
-/

public section

noncomputable section

open Manifold Set Filter
open scoped ContDiff Topology

namespace SymplecticGeometry

open TauCeti ContinuousLinearMap

section AlmostComplex

variable {k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {V : Type*} [TopologicalSpace V] [ChartedSpace E V] [IsManifold 𝓘(ℝ, E) ∞ V]
  (J : SmoothAlmostComplexStructure 𝓘(ℝ, E) V)

/-- For a smooth almost complex structure `J` on `V` and a map `ι : ℝᵏ → V` whose differential at
`x` is injective with image totally real for `J`, the extension `x + i y ↦ dι x + J (dι y)` of the
differential is injective. -/
theorem complexExtensionOf_mfderiv_injective {ι : EuclideanSpace ℝ (Fin k) → V}
    {x : EuclideanSpace ℝ (Fin k)}
    (hι : Function.Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, E) ι x))
    (hιR : IsTotallyReal (J.toEndomorphism (ι x)).toLinearMap
      (LinearMap.range (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, E) ι x).toLinearMap)) :
    Function.Injective (complexExtensionOf (W := E) (Fin k) (J.toEndomorphism (ι x))
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, E) ι x)) :=
  complexExtensionOf_injective (W := E) ((J.injective (ι x)).comp hι) hιR

/-- For a smooth almost complex structure `J` on `V` and a map `ι : ℝᵏ → V` smooth at `x₀`, the
extensions `x + i y ↦ dι x + J (dι y)` of its differentials form a smooth family of maps
`ℂᵏ → T V` along `ι`: read in tangent coordinates at `x₀`, they are smooth at `x₀`. -/
theorem contMDiffAt_inTangentCoordinates_complexExtensionOf_mfderiv
    {ι : EuclideanSpace ℝ (Fin k) → V} {x₀ : EuclideanSpace ℝ (Fin k)}
    (hι : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, E) ∞ ι x₀)
    (f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℂ (Fin k)) :
    ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, EuclideanSpace ℂ (Fin k) →L[ℝ] E) ∞
      (inTangentCoordinates 𝓘(ℝ, EuclideanSpace ℂ (Fin k)) 𝓘(ℝ, E) f ι
        (fun x ↦ complexExtensionOf (W := E) (Fin k) (J.toEndomorphism (ι x))
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, E) ι x)) x₀) x₀ := by
  have hD := hι.mfderiv_const (m := ∞) (by simp)
  -- `J` along `ι`, read in tangent coordinates, is smooth.
  have hJ : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, E →L[ℝ] E) ∞
      (inTangentCoordinates 𝓘(ℝ, E) 𝓘(ℝ, E) ι ι (fun x ↦ J.toEndomorphism (ι x)) x₀) x₀ :=
    ((contMDiffAt_hom_bundle _).1 ((J.toEndomorphism.contMDiff (ι x₀)).comp x₀ hι)).2
  have hJD := hJ.inTangentCoordinates_comp 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) hι.continuousAt hD
  have h := (hD.inTangentCoordinates_clm_coprod 𝓘(ℝ, E) (f := fun _ ↦ 0)
    hJD).inTangentCoordinates_clm_comp 𝓘(ℝ, E) (f := fun _ ↦ 0) (f' := f)
    (contMDiffAt_const (c := (complexEuclideanEquivRealProd (Fin k)).toContinuousLinearMap))
  refine h.congr_of_eventuallyEq (.of_forall fun x ↦ ?_)
  -- The families are typed with `TangentSpace 𝓘(ℝ, E) (ι x)`, which is `E` only up to unfolding,
  -- so `rw` cannot rewrite inside them; they are compared after unfolding `inTangentCoordinates`.
  simp only [inTangentCoordinates]
  congr 1
  exact complexExtensionOf_eq_coprod_comp (ι := Fin k) (W := E) _ _

end AlmostComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

section ContinuousComplement

open _root_.Bundle Function Module TauCeti.SmoothAlmostComplexStructure

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℝ, E) ∞ M]
  (J : SmoothAlmostComplexStructure 𝓘(ℝ, E) M)
  {Y : Type*} [TopologicalSpace Y] [R1Space Y] [ParacompactSpace Y] [ContractibleSpace Y]
  {G₁ G₂ : Type*} [NormedAddCommGroup G₁] [NormedSpace ℂ G₁] [FiniteDimensional ℂ G₁]
  [NormedAddCommGroup G₂] [NormedSpace ℂ G₂] [FiniteDimensional ℂ G₂]

/-- **A continuous complex complement along a map from a contractible space.** Let `M` be a
real manifold modelled on a finite-dimensional complex space `E`, with a smooth almost complex
structure `J`, `Y` a contractible paracompact R₁ space and `L y : G₁ → T_(f y) M` injective maps,
complex linear for `J` and continuous as a map `Y × G₁ → TM`. If `dim G₁ + dim G₂ = dim E`, there
are maps `K y : G₂ → T_(f y) M`, complex linear for `J` and continuous as a map `Y × G₂ → TM`,
such that each `(L y, K y) : G₁ × G₂ → T_(f y) M` is an isomorphism.

For a complex manifold, `J` is `ofComplexManifold E M`, multiplication by `i` on each tangent
space (`ofComplexManifold_apply`). -/
theorem exists_continuous_isInvertible_coprod_tangentSpace
    (hdim : finrank ℂ E = finrank ℂ G₁ + finrank ℂ G₂) {f : Y → M}
    {L : ∀ y, G₁ →L[ℝ] TangentSpace 𝓘(ℝ, E) (f y)}
    (hL : Continuous fun q : Y × G₁ ↦ (⟨f q.1, L q.1 q.2⟩ : TangentBundle 𝓘(ℝ, E) M))
    (hLI : ∀ y v, L y (Complex.I • v) = J.toEndomorphism (f y) (L y v))
    (hinj : ∀ y, Injective (L y)) :
    ∃ K : ∀ y, G₂ →L[ℝ] TangentSpace 𝓘(ℝ, E) (f y),
      Continuous (fun q : Y × G₂ ↦ (⟨f q.1, K q.1 q.2⟩ : TangentBundle 𝓘(ℝ, E) M)) ∧
      (∀ y v, K y (Complex.I • v) = J.toEndomorphism (f y) (K y v)) ∧
      ∀ y, ((L y).coprod (K y)).IsInvertible := by
  have hf : Continuous f := (FiberBundle.continuous_proj E _).comp (hL.curry_left (y := 0))
  have := Complex.fact_finrank_real_eq_two_mul_finrank E
  -- A continuous frame of `TM` along `f` carrying multiplication by `i` to `J`.
  obtain ⟨φ, hφ, hφI⟩ := (J.toContMDiff ⊤).exists_continuous_frame (G := E) hf
  simp only [toContMDiff_toEndomorphism_apply] at hφI
  -- In the frame, `L` becomes a continuous family of injective complex-linear maps `G₁ → E`.
  have hjI (y : Y) (v : G₁) : (φ y).symm (L y (Complex.I • v)) =
      Complex.I • (φ y).symm (L y v) := by
    simpa [hLI] using
      (Equiv.symm_apply_comm_of_apply_comm (φ y).toEquiv (φ y).toEquiv (hφI y · |>.symm) _).symm
  let j : Y → G₁ →L[ℂ] E := fun y ↦
    ((φ y).symm.toContinuousLinearMap.comp (L y)).complexOfMapISmul (hjI y)
  have hjv (y : Y) : ⇑(j y) = (φ y).symm ∘ L y :=
    ContinuousLinearMap.coe_complexOfMapISmul _ (hjI y)
  have hjR := Bundle.continuous_frame_symm_comp hφ hL
  have hj : Continuous j := continuous_clm_apply.2 fun v ↦
    (hjR.clm_apply (continuous_const (y := v))).congr fun y ↦ by simp [hjv]
  have hjinj (y : Y) : Injective (j y) := by
    rw [hjv]
    exact (φ y).symm.injective.comp (hinj y)
  obtain ⟨k, hk, hkj⟩ := hj.exists_continuous_isInvertible_coprod hdim.symm hjinj
  refine ⟨fun y ↦ (φ y).toContinuousLinearMap.comp ((k y).restrictScalars ℝ),
    (hφ.comp (continuous_fst.prodMk ((hk.comp continuous_fst).clm_apply continuous_snd))).congr
      fun q ↦ rfl, fun y v ↦ ?_, fun y ↦ ?_⟩
  · simp [hφI]
  · obtain ⟨e, he⟩ := hkj y
    refine ⟨(e.restrictScalars' ℝ).trans (φ y), ?_⟩
    have he' (p : G₁ × G₂) : e p = (j y).coprod (k y) p := congrArg (· p) he
    ext v <;> simp [he', hjv]

end ContinuousComplement

section Smoothing

open _root_.Bundle Function Module

variable {EX HX X : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX]
  {IX : ModelWithCorners ℝ EX HX} [TopologicalSpace X] [ChartedSpace HX X]
  [IsManifold 𝓘(ℝ, E) ∞ M] (J : SmoothAlmostComplexStructure 𝓘(ℝ, E) M)

/-- **Smoothing a complex complement.** Let `ι : X → M` be a smooth map from a σ-compact
Hausdorff finite-dimensional manifold into a real manifold modelled on a complex space `E`, with a
smooth almost complex structure `J`. Let `L x : G₁ → T_(ι x) M` be a family of real-linear maps
smooth in tangent coordinates, and `B₀ x : G₂ → T_(ι x) M` maps complex linear for `J`,
continuous as a map `X × G₂ → TM`, such that each `(L x, B₀ x) : G₁ × G₂ → T_(ι x) M` is an
isomorphism. Then there are maps `B x : G₂ → T_(ι x) M`, complex linear for `J` and smooth in
tangent coordinates, such that each `(L x, B x)` is again an isomorphism.

This is `exists_contMDiffAt_inTangentCoordinates_isInvertible_coprod_of_continuous_of_family`
for the complex structures `J` at the points `ι x`. -/
theorem exists_contMDiffAt_inTangentCoordinates_isInvertible_coprod_of_continuous
    [IsManifold IX ∞ X] [FiniteDimensional ℝ EX] [T2Space X] [SigmaCompactSpace X]
    {G₁ G₂ : Type*} [NormedAddCommGroup G₁] [NormedSpace ℝ G₁] [FiniteDimensional ℝ G₁]
    [NormedAddCommGroup G₂] [NormedSpace ℂ G₂] [FiniteDimensional ℂ G₂]
    {ι : X → M} (hι : ContMDiff IX 𝓘(ℝ, E) ∞ ι) {f₁ : X → G₁}
    {L : ∀ x, G₁ →L[ℝ] TangentSpace 𝓘(ℝ, E) (ι x)}
    (hL : ∀ x₀, ContMDiffAt IX 𝓘(ℝ, G₁ →L[ℝ] E) ∞
      (inTangentCoordinates 𝓘(ℝ, G₁) 𝓘(ℝ, E) f₁ ι L x₀) x₀)
    {B₀ : ∀ x, G₂ →L[ℝ] TangentSpace 𝓘(ℝ, E) (ι x)}
    (hB₀ : Continuous fun q : X × G₂ ↦ (⟨ι q.1, B₀ q.1 q.2⟩ : TangentBundle 𝓘(ℝ, E) M))
    (hB₀I : ∀ x v, B₀ x (Complex.I • v) = J.toEndomorphism (ι x) (B₀ x v))
    (hB₀L : ∀ x, ((L x).coprod (B₀ x)).IsInvertible) :
    ∃ B : ∀ x, G₂ →L[ℝ] TangentSpace 𝓘(ℝ, E) (ι x),
      (∀ (f₂ : X → G₂) x₀, ContMDiffAt IX 𝓘(ℝ, G₂ →L[ℝ] E) ∞
        (inTangentCoordinates 𝓘(ℝ, G₂) 𝓘(ℝ, E) f₂ ι B x₀) x₀) ∧
      (∀ x v, B x (Complex.I • v) = J.toEndomorphism (ι x) (B x v)) ∧
      ∀ x, ((L x).coprod (B x)).IsInvertible :=
  exists_contMDiffAt_inTangentCoordinates_isInvertible_coprod_of_continuous_of_family hι
    (j := fun x ↦ J.toEndomorphism (ι x))
    (fun x₀ ↦ ((contMDiffAt_hom_bundle _).1
      ((J.toEndomorphism.contMDiff (ι x₀)).comp x₀ (hι x₀))).2)
    (fun x ↦ J.square_neg (ι x)) hL hB₀ hB₀I hB₀L

/-- **A smooth complex complement along a map from a contractible manifold.** Let `ι : X → M` be
a smooth map from a contractible σ-compact Hausdorff finite-dimensional manifold into a real
manifold modelled on a finite-dimensional complex space `E`, with a smooth almost complex
structure `J`, and `L x : G₁ → T_(ι x) M` injective maps, complex linear for `J` and smooth in
tangent coordinates. If `dim G₁ + dim G₂ = dim E`, there are maps `B x : G₂ → T_(ι x) M`, complex
linear for `J` and smooth in tangent coordinates, such that each
`(L x, B x) : G₁ × G₂ → T_(ι x) M` is an isomorphism.

This is `exists_continuous_isInvertible_coprod_tangentSpace`, made smooth by
`exists_contMDiffAt_inTangentCoordinates_isInvertible_coprod_of_continuous`. The continuity of
`L` as a map `X × G₁ → TM` that the former asks for follows from its smoothness in tangent
coordinates (`continuous_of_continuousAt_inTangentCoordinates`). -/
theorem exists_contMDiffAt_inTangentCoordinates_isInvertible_coprod
    [IsManifold IX ∞ X] [FiniteDimensional ℝ EX] [T2Space X] [SigmaCompactSpace X]
    [ContractibleSpace X] [FiniteDimensional ℂ E]
    {G₁ G₂ : Type*} [NormedAddCommGroup G₁] [NormedSpace ℂ G₁] [FiniteDimensional ℂ G₁]
    [NormedAddCommGroup G₂] [NormedSpace ℂ G₂] [FiniteDimensional ℂ G₂]
    (hdim : finrank ℂ E = finrank ℂ G₁ + finrank ℂ G₂)
    {ι : X → M} (hι : ContMDiff IX 𝓘(ℝ, E) ∞ ι) {f₁ : X → G₁}
    {L : ∀ x, G₁ →L[ℝ] TangentSpace 𝓘(ℝ, E) (ι x)}
    (hL : ∀ x₀, ContMDiffAt IX 𝓘(ℝ, G₁ →L[ℝ] E) ∞
      (inTangentCoordinates 𝓘(ℝ, G₁) 𝓘(ℝ, E) f₁ ι L x₀) x₀)
    (hLI : ∀ x v, L x (Complex.I • v) = J.toEndomorphism (ι x) (L x v))
    (hinj : ∀ x, Injective (L x)) :
    ∃ B : ∀ x, G₂ →L[ℝ] TangentSpace 𝓘(ℝ, E) (ι x),
      (∀ (f₂ : X → G₂) x₀, ContMDiffAt IX 𝓘(ℝ, G₂ →L[ℝ] E) ∞
        (inTangentCoordinates 𝓘(ℝ, G₂) 𝓘(ℝ, E) f₂ ι B x₀) x₀) ∧
      (∀ x v, B x (Complex.I • v) = J.toEndomorphism (ι x) (B x v)) ∧
      ∀ x, ((L x).coprod (B x)).IsInvertible := by
  have := Manifold.locallyCompact_of_finiteDimensional IX (M := X)
  have hLc : Continuous fun q : X × G₁ ↦ (⟨ι q.1, L q.1 q.2⟩ : TangentBundle 𝓘(ℝ, E) M) :=
    continuous_of_continuousAt_inTangentCoordinates 𝓘(ℝ, E) hι.continuous fun x₀ ↦
      (hL x₀).continuousAt
  obtain ⟨B₀, hB₀, hB₀I, hB₀L⟩ :=
    exists_continuous_isInvertible_coprod_tangentSpace J (G₂ := G₂) hdim hLc hLI hinj
  exact exists_contMDiffAt_inTangentCoordinates_isInvertible_coprod_of_continuous J hι hL hB₀
    hB₀I hB₀L

end Smoothing

end SymplecticGeometry
