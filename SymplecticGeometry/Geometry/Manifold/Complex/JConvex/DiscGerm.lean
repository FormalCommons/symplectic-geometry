/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Weinstein.OfStein
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
public import TauCeti.LinearAlgebra.TotallyReal.Basic
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.LiouvilleField
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.NormalQuadratic
import SymplecticGeometry.Geometry.Manifold.Complex.LeviForm
import SymplecticGeometry.Geometry.Manifold.Complex.TotallyReal.NormalDerivative
import TauCeti.Geometry.Manifold.Complex.LeviForm
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact

/-!
# A Stein germ along a totally real disc with a prescribed Liouville field

Let `M` be a Hausdorff complex manifold with complex structure `J`, and `ι : F → M` a smooth
embedding of a finite-dimensional real normed space whose tangent images are totally real at the
points of the closed unit ball `D`. Let `Y` be a smooth vector field on `F` along which `f ∘ ι`
increases wherever `Y` does not vanish, and `φ₀` a function that is strictly plurisubharmonic on
an open set `O` containing the zeros of `Y` in `D`, has value `f` and Liouville field `dι Y` at the
points of the disc in `O`, and whose form `-dφ₀ ∘ J` vanishes on the tangent images of the disc
there. This file builds a smooth function `φ`, strictly plurisubharmonic on an open set around
`ι '' D` and equal to `φ₀` near a given compact `L ⊆ O`, whose value along the disc is that of `f`
and whose Liouville field there is `dι Y`.

The construction follows Cieliebak–Eliashberg, Lemma 8.7.

1. With a cut-off `χ` equal to `1` near `L` and near the zeros of `Y`, and supported in `O`, the
   function `h = χ φ₀ + (1 - χ) f` agrees with `f` along the disc.
2. `Manifold.IsSmoothEmbedding.exists_eq_comp_and_mvfderiv_toEndomorphism_eq_zero` corrects `h`,
   away from the set where `χ = 1`, to `φ₁` whose form `-dφ₁ ∘ J` vanishes along the disc.
3. At each point of the compact part of the disc away from that set, `Y ≠ 0`, and
   `Manifold.IsImmersionAt.exists_dCLiouvilleField_add_eq` gives a local correction `qᵢ`; a finite
   partition of unity `ρᵢ` (Tau Ceti's `IsCompact.exists_finset_contMDiff_sum_eq_one`) glues them
   to `φ = φ₁ + ∑ ρᵢ qᵢ`.
4. `isManifoldStrictlyPlurisubharmonicAt_add_sum_mul_and_dCLiouvilleField_eq` gives strict
   plurisubharmonicity and the field at the points of the disc, and openness of strict
   plurisubharmonicity (`TauCeti.IsManifoldStrictlyPlurisubharmonicAt.eventually`) an open set.

## Main results

* `Manifold.IsSmoothEmbedding.exists_isManifoldStrictlyPlurisubharmonicAt_dCLiouvilleField_eq`:
  the Stein germ along the disc.

## References

* [K. Cieliebak, Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Lemma 8.7
-/

public section

open Set Filter Function Topology Metric
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace Manifold.IsSmoothEmbedding

open SymplecticGeometry TauCeti TauCeti.SmoothAlmostComplexStructure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **A Stein germ along a totally real disc with a prescribed Liouville field.** Let
`ι : F → M` be a smooth embedding of a finite-dimensional real normed space into a Hausdorff complex
manifold, totally real at the points of the closed unit ball `D`, `f` a smooth function on `M`,
and `Y` a smooth vector field on `F` with `d(f ∘ ι)(Y) > 0` at the points of `D` where `Y ≠ 0`.
Let `φ₀` be strictly plurisubharmonic on an open set `O` that contains `ι x` for every zero `x` of
`Y` in `D`, and suppose that at every point `ι x ∈ O` the function `φ₀` has value `f (ι x)`,
Liouville field `dι (Y x)`, and a differential that vanishes on `J (range dι)`. Then for every
compact `L ⊆ O` there are a smooth function `φ` and an open set `V ⊇ ι '' D` on which `φ` is
strictly plurisubharmonic, such that `φ = φ₀` near `L`, and at every point of `D`, `φ (ι x) =
f (ι x)` and the Liouville field of `φ` at `ι x` is `dι (Y x)`. -/
theorem exists_isManifoldStrictlyPlurisubharmonicAt_dCLiouvilleField_eq
    [T2Space M] {ι : F → M} (hι : IsSmoothEmbedding 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ ι)
    (hιJ : ∀ x ∈ closedBall (0 : F) 1,
      IsTotallyReal ((ofComplexManifold E M).toEndomorphism (ι x)).toLinearMap
        (LinearMap.range (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι x).toLinearMap))
    {f : M → ℝ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f)
    {Y : F → F} (hY : ContDiff ℝ ∞ Y)
    (hYf : ∀ x ∈ closedBall (0 : F) 1, Y x ≠ 0 → 0 < fderiv ℝ (f ∘ ι) x (Y x))
    {φ₀ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯} {O : Set M} (hO : IsOpen O)
    (hφ₀ : ∀ y ∈ O, IsManifoldStrictlyPlurisubharmonicAt E φ₀ y)
    (hφ₀f : ∀ x, ι x ∈ O → φ₀ (ι x) = f (ι x) ∧
      dCLiouvilleField φ₀ (ι x) = mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι x (Y x))
    (hφ₀J : ∀ x, ι x ∈ O → ∀ u : F, mvfderiv 𝓘(ℝ, E) φ₀ (ι x)
      ((ofComplexManifold E M).toEndomorphism (ι x) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι x u)) = 0)
    (hY0 : ∀ x ∈ closedBall (0 : F) 1, Y x = 0 → ι x ∈ O)
    {L : Set M} (hL : IsCompact L) (hLO : L ⊆ O) :
    ∃ (φ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (V : Set M), IsOpen V ∧ ι '' closedBall 0 1 ⊆ V ∧
      (∀ y ∈ V, IsManifoldStrictlyPlurisubharmonicAt E φ y) ∧
      (φ : M → ℝ) =ᶠ[𝓝ˢ L] φ₀ ∧
      ∀ x ∈ closedBall (0 : F) 1, φ (ι x) = f (ι x) ∧
        dCLiouvilleField φ (ι x) = mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι x (Y x) := by
  classical
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  have hιc : Continuous ι := hι.isEmbedding.continuous
  set D : Set F := closedBall 0 1
  have hD : IsCompact D := isCompact_closedBall 0 1
  -- The compact set `B` of `L` and the zeros of `Y` on the disc, inside `O`.
  set Z : Set F := D ∩ {x | Y x = 0}
  have hZ : IsCompact Z := hD.inter_right (isClosed_eq hY.continuous continuous_const)
  set B : Set M := L ∪ ι '' Z
  have hB : IsCompact B := hL.union (hZ.image hιc)
  have hBO : B ⊆ O := union_subset hLO (by rintro _ ⟨x, hx, rfl⟩; exact hY0 x hx.1 hx.2)
  -- Step 1: a cut-off `χ`, equal to `1` on an open set `A ⊇ B` and supported in `O`, and
  -- `h = χ φ₀ + (1 - χ) f`.
  obtain ⟨χ, hχ, hχ1, -, hχO, -⟩ := hB.exists_contMDiff_one_nhds_tsupport_subset 𝓘(ℝ, E) hO hBO
  set A : Set M := interior {y | χ y = 1}
  have hAo : IsOpen A := isOpen_interior
  have hBA : B ⊆ A := fun y hy ↦ mem_interior_iff_mem_nhds.2 (hχ1.filter_mono (nhds_le_nhdsSet hy))
  have hAO : A ⊆ O := fun y hy ↦ hχO (subset_tsupport _ (mem_support.2 (by
    rw [(interior_subset hy : χ y = 1)]; exact one_ne_zero)))
  let h : C^∞⟮𝓘(ℝ, E), M; ℝ⟯ := ⟨fun y ↦ χ y * φ₀ y + (1 - χ y) * f y,
    (hχ.mul φ₀.contMDiff).add ((contMDiff_const.sub hχ).mul hf)⟩
  have hh' : (h : M → ℝ) = fun y ↦ χ y * φ₀ y + (1 - χ y) * f y := ContMDiffMap.coeFn_mk _ _
  have hh (y : M) : h y = χ y * φ₀ y + (1 - χ y) * f y := congrFun hh' y
  have hhA (y : M) (hy : y ∈ A) : (h : M → ℝ) =ᶠ[𝓝 y] φ₀ := by
    filter_upwards [mem_interior_iff_mem_nhds.1 hy] with z (hz : χ z = 1)
    rw [hh, hz]
    ring
  have hhι (x : F) : h (ι x) = f (ι x) := by
    rw [hh]
    by_cases hx : ι x ∈ O
    · rw [(hφ₀f x hx).1]
      ring
    · rw [image_eq_zero_of_notMem_tsupport fun h' ↦ hx (hχO h')]
      ring
  -- Step 2: the correction `φ₁` of `h` off a compact `C ⊆ A` around `B`, whose form `-dφ₁ ∘ J`
  -- vanishes along the disc. A second compact `C₂` sits between `B` and `C`.
  obtain ⟨C, hC, hBC, hCA⟩ := exists_compact_between hB hAo hBA
  obtain ⟨C₂, hC₂, hBC₂, hC₂C⟩ := exists_compact_between hB isOpen_interior hBC
  have hhU (x : F) (hx : x ∈ ι ⁻¹' A) (u : F) : mvfderiv 𝓘(ℝ, E) h (ι x)
      ((ofComplexManifold E M).toEndomorphism (ι x) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι x u)) = 0 := by
    rw [(hhA _ hx).mvfderiv_eq]
    exact hφ₀J x (hAO hx) u
  have hKW : ι '' (D \ ι ⁻¹' A) ⊆ Cᶜ := by
    rintro _ ⟨x, ⟨-, hx⟩, rfl⟩ hxC
    exact hx (hCA hxC)
  obtain ⟨φ₁, hφ₁W, hφ₁D⟩ := hι.exists_eq_comp_and_mvfderiv_toEndomorphism_eq_zero hD
    hιJ (hAo.preimage hιc) hhU hC.isClosed.isOpen_compl hKW
  have hφ₁C (y : M) (hy : y ∈ C) : (φ₁ : M → ℝ) =ᶠ[𝓝 y] φ₀ :=
    (hφ₁W y (not_not.2 hy)).trans (hhA y (hCA hy))
  -- Step 3: local corrections at the points of the compact `K' = D \ ι⁻¹' (interior C)`.
  set K' : Set F := D \ ι ⁻¹' interior C
  have hK' : IsCompact K' := hD.diff (isOpen_interior.preimage hιc)
  have hK'Y (x : F) (hx : x ∈ K') : Y x ≠ 0 := fun hY0x ↦
    hx.2 (hBC (Or.inr ⟨x, ⟨hx.1, hY0x⟩, rfl⟩))
  have hloc (x₀ : F) (hx₀ : x₀ ∈ K') : ∃ q : C^∞⟮𝓘(ℝ, E), M; ℝ⟯, ∀ᶠ x in 𝓝 x₀,
      q (ι x) = 0 ∧ mvfderiv 𝓘(ℝ, E) q (ι x) = 0 ∧
      IsManifoldStrictlyPlurisubharmonicAt E (φ₁ + q) (ι x) ∧
      dCLiouvilleField (φ₁ + q) (ι x) = mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι x (Y x) := by
    have hev := hφ₁D.filter_mono (nhds_le_nhdsSet hx₀.1)
    refine IsImmersionAt.exists_dCLiouvilleField_add_eq hι.isImmersion.contMDiff
      (hι.isImmersion.isImmersionAt x₀) hY (hιJ x₀ hx₀.1) (hev.mono fun x hx ↦ hx.2) ?_
    have heq : (φ₁ : M → ℝ) ∘ ι =ᶠ[𝓝 x₀] f ∘ ι := hev.mono fun x hx ↦ hx.1.trans (hhι x)
    rw [heq.fderiv_eq]
    exact hYf x₀ hx₀.1 (hK'Y x₀ hx₀)
  choose q hq using fun x₀ : K' ↦ hloc x₀ x₀.property
  -- Open sets of `M` on whose points of the disc the corrections do their work.
  have hO' (x₀ : K') : ∃ O' : Set M, IsOpen O' ∧ ι x₀ ∈ O' ∧ ∀ x, ι x ∈ O' →
      q x₀ (ι x) = 0 ∧ mvfderiv 𝓘(ℝ, E) (q x₀) (ι x) = 0 ∧
      IsManifoldStrictlyPlurisubharmonicAt E (φ₁ + q x₀) (ι x) ∧
      dCLiouvilleField (φ₁ + q x₀) (ι x) = mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι x (Y x) := by
    obtain ⟨S, hSP, hSo, hx₀S⟩ := _root_.eventually_nhds_iff.1 (hq x₀)
    obtain ⟨O', hO', hO'S⟩ := hι.isEmbedding.isInducing.isOpen_iff.1 hSo
    refine ⟨O', hO', ?_, fun x hx ↦ hSP x ?_⟩
    · rw [← mem_preimage, hO'S]
      exact hx₀S
    · rw [← hO'S]
      exact hx
  choose O' hO'o hxO' hO'P using hO'
  -- A partition of unity on `ι '' K'`, subordinate to the `O' x₀` and supported off `C₂`.
  obtain ⟨s, ρ, hρU, -, hρ0, hρ1, hρK⟩ := (hK'.image hιc).exists_finset_contMDiff_sum_eq_one
    𝓘(ℝ, E) (n := (∞ : ℕ∞ω)) le_rfl (U := fun j : K' ↦ O' j ∩ C₂ᶜ)
    (fun j ↦ (hO'o j).inter hC₂.isClosed.isOpen_compl) (by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, hxO' _, fun hxC₂ ↦ hx.2 (hC₂C hxC₂)⟩)
  set φ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯ := φ₁ + ∑ j ∈ s, ρ j * q j
  have hφ (y : M) : φ y = φ₁ y + ∑ j ∈ s, ρ j y * q j y := by
    simp only [φ, ContMDiffMap.coe_add, ContMDiffMap.coe_sum, ContMDiffMap.coe_mul, Pi.add_apply,
      Finset.sum_apply, Pi.mul_apply]
  -- Step 4: the points of the disc.
  have hdisc (x : F) (hx : x ∈ D) : IsManifoldStrictlyPlurisubharmonicAt E φ (ι x) ∧
      dCLiouvilleField φ (ι x) = mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι x (Y x) := by
    refine isManifoldStrictlyPlurisubharmonicAt_add_sum_mul_and_dCLiouvilleField_eq
      (fun j _ ↦ hρ0 j _) (hρ1 _) (fun j _ hj ↦ ?_) (fun hlt ↦ ?_) (fun j _ hj ↦ ?_)
    · exact ⟨(hO'P j x (hρU j hj).1).1, (hO'P j x (hρU j hj).1).2.1⟩
    · have hxC : ι x ∈ interior C := by
        by_contra hn
        rw [hρK _ ⟨x, ⟨hx, hn⟩, rfl⟩] at hlt
        exact lt_irrefl _ hlt
      have he := hφ₁C (ι x) (interior_subset hxC)
      have hpsh₀ := hφ₀ _ (hAO (hCA (interior_subset hxC)))
      refine ⟨hpsh₀.congr_of_eventuallyEq he, ?_⟩
      rw [dCLiouvilleField_congr_of_eventuallyEq hpsh₀ he]
      exact (hφ₀f x (hAO (hCA (interior_subset hxC)))).2
    · exact (hO'P j x (hρU j (subset_tsupport _ hj.ne')).1).2.2
  refine ⟨φ, interior {y | IsManifoldStrictlyPlurisubharmonicAt E φ y}, isOpen_interior, ?_,
    fun y hy ↦ interior_subset hy, ?_, fun x hx ↦ ⟨?_, (hdisc x hx).2⟩⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact mem_interior_iff_mem_nhds.2
      ((hdisc x hx).1.eventually (φ.contMDiff.contMDiffAt.of_le (by simp)))
  · -- Near `L`, every `ρ j` vanishes and `φ₁ = φ₀`.
    refine eventually_nhdsSet_iff_forall.2 fun y hy ↦ ?_
    have hyC₂ : y ∈ interior C₂ := hBC₂ (Or.inl hy)
    filter_upwards [hφ₁C y (interior_subset (hC₂C (interior_subset hyC₂))),
      isOpen_interior.mem_nhds hyC₂] with z hz hzC₂
    rw [hφ, Finset.sum_eq_zero fun j _ ↦ by
      rw [image_eq_zero_of_notMem_tsupport fun h' ↦ (hρU j h').2 (interior_subset hzC₂),
        zero_mul], add_zero, hz]
  · -- Along the disc, each term `ρ j * q j` vanishes and `φ₁ = f`.
    rw [hφ, Finset.sum_eq_zero fun j _ ↦ ?_, add_zero,
      ((hφ₁D.filter_mono (nhds_le_nhdsSet hx)).self_of_nhds).1, hhι]
    by_cases hj : ρ j (ι x) = 0
    · rw [hj, zero_mul]
    · rw [(hO'P j x (hρU j (subset_tsupport _ hj)).1).1, mul_zero]

end Manifold.IsSmoothEmbedding

end
