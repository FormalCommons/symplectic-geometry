/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Weinstein.OfStein
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.LiouvilleField
import SymplecticGeometry.Geometry.Manifold.ContMDiff.Opens
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.NormalQuadratic
import SymplecticGeometry.Geometry.Manifold.Complex.LeviForm
import SymplecticGeometry.Geometry.Manifold.Complex.TotallyReal.NormalDerivative
import TauCeti.Geometry.Manifold.Immersion.LocalDiffeomorph
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact
import TauCeti.Geometry.Manifold.SmoothEmbedding.Diffeomorph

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

The same holds on a real manifold for an almost complex structure `J` that is integrable only on
an open set `O ⊇ ι(F)`, with functions on `O` read on the complex manifold `N` of `J` on `O`
through `e : N → M` (`TauCeti.SmoothAlmostComplexStructure.IntegrableModel.val` and `compVal`),
as the fields of `SymplecticGeometry.IsSteinStructureOn` read them. The embedding lifts to `N`,
where total reality holds since `de` is bijective and carries the complex structure of `N` to
`J`; the germ built on `N` is pushed back to `O` through the injective map `e`.

## Main results

* `Manifold.IsSmoothEmbedding.exists_isManifoldStrictlyPlurisubharmonicAt_dCLiouvilleField_eq`:
  the Stein germ along the disc.
* `exists_isManifoldStrictlyPlurisubharmonicAt_compVal_dCLiouvilleField_eq`, in the same namespace:
  the same for a structure integrable on an open set containing the image of the disc.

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
      rw [dCLiouvilleField_congr_of_eventuallyEq he]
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

namespace Manifold.IsSmoothEmbedding

open SymplecticGeometry TauCeti TauCeti.SmoothAlmostComplexStructure TopologicalSpace
  TauCeti.SmoothAlmostComplexStructure.IntegrableModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **A Stein germ along a totally real disc, for a structure integrable on an open set.** Let `J`
be a smooth almost complex structure on a Hausdorff real manifold `M`, integrable on an open set
`O`, with complex manifold `N` and map `e : N → M` (`IntegrableModel.val`); a function `g` smooth
on `O` is read on `N` as `g ∘ e` (`IntegrableModel.compVal`). Let `ι : F → M` be a smooth
embedding with image in `O`, totally real for `J` at the points of the closed unit ball `D`, `f`
smooth on `O`, and `Y` a smooth vector field on `F` with `d(f ∘ ι)(Y) > 0` at the points of `D`
where `Y ≠ 0`. Let `φ₀` be smooth on `O` and `O₀ ⊆ O` an open set containing `ι x` for every zero
`x` of `Y` in `D`, such that `φ₀ ∘ e` is strictly plurisubharmonic at the points over `O₀`, and at
every point `ι x ∈ O₀`, `φ₀ (ι x) = f (ι x)`, `de` maps the Liouville field of `φ₀ ∘ e` at the
point over `ι x` to `dι (Y x)`, and `dφ₀` vanishes on `J (range dι)`. Then for every compact
`L ⊆ O₀` there are a function `φ` smooth on `O` and an open set `V` with `ι '' D ⊆ V ⊆ O`, such
that `φ ∘ e` is strictly plurisubharmonic at the points over `V`, `φ = φ₀` near `L`, and at every
point of `D`, `φ (ι x) = f (ι x)` and `de` maps the Liouville field of `φ ∘ e` at the point over
`ι x` to `dι (Y x)`. -/
theorem exists_isManifoldStrictlyPlurisubharmonicAt_compVal_dCLiouvilleField_eq
    [T2Space M] {J : SmoothAlmostComplexStructure 𝓘(ℝ, E) M} {O : Opens M}
    (hJ : (J.restrictOpen O).IsIntegrable)
    {ι : F → M} (hι : IsSmoothEmbedding 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ ι) (hιO : range ι ⊆ O)
    (hιJ : ∀ x ∈ closedBall (0 : F) 1,
      IsTotallyReal (J.toEndomorphism (ι x)).toLinearMap
        (LinearMap.range (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι x).toLinearMap))
    {f : M → ℝ} (hf : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ f O)
    {Y : F → F} (hY : ContDiff ℝ ∞ Y)
    (hYf : ∀ x ∈ closedBall (0 : F) 1, Y x ≠ 0 → 0 < fderiv ℝ (f ∘ ι) x (Y x))
    {φ₀ : M → ℝ} (hφ₀ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ φ₀ O) {O₀ : Set M} (hO₀ : IsOpen O₀)
    (hO₀O : O₀ ⊆ O)
    (hφ₀psh : ∀ p, val hJ p ∈ O₀ → IsManifoldStrictlyPlurisubharmonicAt E (compVal hJ hφ₀) p)
    (hφ₀f : ∀ x, ι x ∈ O₀ → φ₀ (ι x) = f (ι x) ∧ ∀ p, val hJ p = ι x →
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (val hJ) p (dCLiouvilleField (compVal hJ hφ₀) p) =
        mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι x (Y x))
    (hφ₀J : ∀ x, ι x ∈ O₀ → ∀ u : F,
      mvfderiv 𝓘(ℝ, E) φ₀ (ι x) (J.toEndomorphism (ι x) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι x u)) = 0)
    (hY0 : ∀ x ∈ closedBall (0 : F) 1, Y x = 0 → ι x ∈ O₀)
    {L : Set M} (hL : IsCompact L) (hLO₀ : L ⊆ O₀) :
    ∃ (φ : M → ℝ) (hφ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ φ O) (V : Set M), IsOpen V ∧
      ι '' closedBall 0 1 ⊆ V ∧ V ⊆ O ∧
      (∀ p, val hJ p ∈ V → IsManifoldStrictlyPlurisubharmonicAt E (compVal hJ hφ) p) ∧
      φ =ᶠ[𝓝ˢ L] φ₀ ∧
      ∀ x ∈ closedBall (0 : F) 1, φ (ι x) = f (ι x) ∧ ∀ p, val hJ p = ι x →
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (val hJ) p (dCLiouvilleField (compVal hJ hφ) p) =
          mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι x (Y x) := by
  classical
  set N := (J.restrictOpen O).IntegrableModel hJ
  have he : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (val hJ) := contMDiff_val hJ
  -- The lift `ι'` of `ι` to `N`.
  let g : F → O := fun x ↦ ⟨ι x, hιO (mem_range_self x)⟩
  let ι' : F → N := (diffeomorph hJ).symm ∘ g
  have hι'e (x : F) : val hJ (ι' x) = ι x := by
    simp [ι', g]
  have hι' : IsSmoothEmbedding 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ ι' :=
    (diffeomorph hJ).symm.isSmoothEmbedding_comp (by simp)
      (TauCeti.isSmoothEmbedding_subtypeVal_comp_iff.1 hι)
  have hι'e' : val hJ ∘ ι' = ι := funext hι'e
  have hdι (x u : F) : mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι x u =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (val hJ) (ι' x) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι' x u) := by
    refine (congrArg (fun g : F → M ↦ (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) g x u : E)) hι'e').symm.trans ?_
    exact mfderiv_comp_apply x (he.mdifferentiableAt (by simp))
      (hι'.contMDiff.mdifferentiableAt (by simp)) u
  have hinj (p : N) := (bijective_mfderiv_val hJ p).1
  have hJe (p : N) (y : M) (hp : val hJ p = y) (w : E) :
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (val hJ) p ((ofComplexManifold E N).toEndomorphism p w) =
        J.toEndomorphism y (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (val hJ) p w) := by
    subst hp
    exact (isPseudoholomorphic_iff.1 (isPseudoholomorphic_val hJ) p).mfderiv_apply_commute w
  -- Total reality moves to `N`, since `de` is bijective and carries the structure of `N` to `J`.
  have hιJ' (x : F) (hx : x ∈ closedBall (0 : F) 1) :
      IsTotallyReal ((ofComplexManifold E N).toEndomorphism (ι' x)).toLinearMap
        (LinearMap.range (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι' x).toLinearMap) := by
    rw [isTotallyReal_iff, Submodule.disjoint_def]
    rintro _ ⟨a, rfl⟩ ⟨_, ⟨b, rfl⟩, hb⟩
    refine hinj (ι' x) ((Submodule.disjoint_def.1 ((isTotallyReal_iff _ _).1 (hιJ x hx)) _ ⟨a, ?_⟩
      ⟨_, ⟨b, rfl⟩, ?_⟩).trans (map_zero _).symm)
    · exact hdι x a
    · rw [← hb]
      exact (congrArg (J.toEndomorphism (ι x)) (hdι x b)).trans (hJe _ _ (hι'e x) _).symm
  -- The Stein germ on `N`, for `f ∘ e`, `φ₀ ∘ e`, the preimages of `O₀` and `L`, and `ι'`.
  have hL' : IsCompact (val hJ ⁻¹' L) :=
    (isOpenEmbedding_val hJ).isInducing.isCompact_preimage_iff
      (by rw [range_val]; exact hLO₀.trans hO₀O) |>.2 hL
  have hφ₀f' (x : F) (hx : ι' x ∈ val hJ ⁻¹' O₀) : compVal hJ hφ₀ (ι' x) = compVal hJ hf (ι' x) ∧
      dCLiouvilleField (compVal hJ hφ₀) (ι' x) = mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι' x (Y x) := by
    rw [mem_preimage, hι'e] at hx
    refine ⟨by rw [compVal_apply, compVal_apply, hι'e, (hφ₀f x hx).1], hinj (ι' x) ?_⟩
    rw [(hφ₀f x hx).2 _ (hι'e x), hdι]
  have hφ₀J' (x : F) (hx : ι' x ∈ val hJ ⁻¹' O₀) (u : F) : mvfderiv 𝓘(ℝ, E) (compVal hJ hφ₀) (ι' x)
      ((ofComplexManifold E N).toEndomorphism (ι' x) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι' x u)) = 0 := by
    rw [mem_preimage, hι'e] at hx
    have hφ₀d : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) φ₀ (val hJ (ι' x)) :=
      ((hφ₀ _ (val_mem hJ _)).contMDiffAt (O.isOpen.mem_nhds (val_mem hJ _))).mdifferentiableAt
        (by simp)
    -- `val hJ (ι' x)` is `ι x` only up to `hι'e`, so the base point is generalized first.
    have key (y : M) (hy : val hJ (ι' x) = y) :
        mvfderiv 𝓘(ℝ, E) φ₀ (val hJ (ι' x)) (J.toEndomorphism y
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (val hJ) (ι' x) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι' x u))) =
          mvfderiv 𝓘(ℝ, E) φ₀ y (J.toEndomorphism y (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι x u)) := by
      subst hy
      rw [hdι]
    rw [coe_compVal, mvfderiv_comp_apply _ hφ₀d (he.mdifferentiableAt (by simp))]
    exact (congrArg _ (hJe _ _ (hι'e x) _)).trans ((key _ (hι'e x)).trans (hφ₀J x hx u))
  obtain ⟨φN, VN, hVNo, hDVN, hVNpsh, hφNL, hφND⟩ :=
    hι'.exists_isManifoldStrictlyPlurisubharmonicAt_dCLiouvilleField_eq hιJ'
      (compVal hJ hf).contMDiff hY (fun x hx hYx ↦ by
        rw [coe_compVal, Function.comp_assoc, hι'e']
        exact hYf x hx hYx)
      (hO₀.preimage he.continuous) hφ₀psh hφ₀f' hφ₀J'
      (fun x hx hYx ↦ by rw [mem_preimage, hι'e]; exact hY0 x hx hYx) hL'
      (preimage_mono hLO₀)
  -- Extend `φN` from `N` to `M`, by `φ₀` off `O`.
  set φ : M → ℝ := Function.extend (val hJ) φN φ₀
  have hφe (p : N) : φ (val hJ p) = φN p := (val_injective hJ).extend_apply _ _ _
  have hφ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ φ O := by
    refine contMDiff_subtype_iff.1 ((φN.contMDiff.comp (diffeomorph hJ).symm.contMDiff).congr
      fun y ↦ ?_)
    rw [Function.comp_apply, ← hφe, coe_diffeomorph_symm, val_def, Function.comp_apply,
      Homeomorph.apply_symm_apply]
  have hφN : compVal hJ hφ = φN := ContMDiffMap.ext fun p ↦ by rw [compVal_apply, hφe]
  refine ⟨φ, hφ, val hJ '' VN, (isLocalDiffeomorph_val hJ).isOpenMap _ hVNo, ?_,
    (image_subset_range _ _).trans (range_val hJ).subset, fun p hp ↦ ?_, ?_,
    fun x hx ↦ ⟨?_, fun p hp ↦ ?_⟩⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨ι' x, hDVN ⟨x, hx, rfl⟩, hι'e x⟩
  · obtain ⟨q, hq, hqp⟩ := hp
    rw [← val_injective hJ hqp, hφN]
    exact hVNpsh q hq
  · -- Near a point `val p` of `L`, `φ ∘ e = φN = φ₀ ∘ e` near `p`, and `e` is open.
    refine eventually_nhdsSet_iff_forall.2 fun y hy ↦ ?_
    obtain ⟨p, rfl⟩ : y ∈ range (val hJ) := by
      rw [range_val]
      exact hO₀O (hLO₀ hy)
    rw [← (isOpenEmbedding_val hJ).map_nhds_eq]
    refine Filter.eventually_map.2 ?_
    filter_upwards [hφNL.filter_mono (nhds_le_nhdsSet (mem_preimage.2 hy : p ∈ val hJ ⁻¹' L))]
      with q hq
    rw [hφe, hq, compVal_apply]
  · rw [← hι'e, hφe, (hφND x hx).1, compVal_apply]
  · obtain rfl : p = ι' x := val_injective hJ (hp.trans (hι'e x).symm)
    rw [hφN, (hφND x hx).2, hdι]

end Manifold.IsSmoothEmbedding

end
