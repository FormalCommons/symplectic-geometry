/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Homotopy
public import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold
import SymplecticGeometry.Geometry.Manifold.ContMDiff.Indicator
import SymplecticGeometry.Geometry.Manifold.Flow.Complete
import SymplecticGeometry.Geometry.Manifold.Morse.BirthDeath.Removal
import SymplecticGeometry.Geometry.Manifold.Morse.ChartEstimates
import SymplecticGeometry.Geometry.Manifold.Morse.GradientLike
import SymplecticGeometry.Geometry.Manifold.Morse.LocalCoordinates
import SymplecticGeometry.Geometry.Symplectic.Hamiltonian.Chart
import SymplecticGeometry.Geometry.Symplectic.Liouville.VectorField
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Regularity
import SymplecticGeometry.Geometry.Manifold.RegularValue.CriticalSet
import SymplecticGeometry.Geometry.Symplectic.Hamiltonian.Manifold
import SymplecticGeometry.Topology.Maps.Proper
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Removing one birth–death point of a Weinstein structure

Let `(ω, X, f)` be a Weinstein structure on a Hausdorff manifold `M` and `φ` a birth–death chart
of `f` at `p`, with chart `e`, normal form `N` and cubic coordinate vector `v₀`. This file builds
a Weinstein homotopy `t ↦ (ω, X t, f t)` that starts at `(ω, X, f)`, changes the field and the
function only on a compact neighbourhood `K` of `p` inside a given open set, keeps the values of
`f t` on `K` within `ε` of `f p`, has no critical point in `K` other than `p`, and none at all
in `K` at `t = 1`.

The construction perturbs the field and the function together, with the form fixed:

* `BirthDeathChart.exists_mul_le_fderiv_normalForm_add_smul_apply_mvfderiv_add_smul` gives a
  covector `μ` with `μ v₀ = 1`;
* in the namespace `TauCeti.SmoothTwoForm`,
  `IsNondegenerate.exists_hasCompactSupport_mvfderiv_hamiltonianVectorField_eq` gives a
  compactly supported Hamiltonian `G` whose Hamiltonian field `X_G`, read in `e`, is `v₀` at the
  origin;
* a smooth function `h`, supported in the chart, equals `μ ∘ e` near `p`
  (`OpenPartialHomeomorph.exists_contMDiff_tsupport_subset_apply_symm_eq_smul` with a smooth
  bump function);
* the family is `X + (s λ) X_G` and `f + s h`, for `s = s₀ t` with `s₀` small.

Near `p`, the chart inequality of the removing family makes the fields gradient-like for the
functions (`isGradientLikeAt_of_mul_le_fderiv_comp_symm`), and
`BirthDeathChart.fderiv_normalForm_add_smul_apply_pos` shows that the functions have no critical
point there for `s > 0`. On the compact annulus around it, `df (X) > 0`, and this stays true for
the perturbed pair when `s` is small
(`IsCompact.exists_pos_forall_mvfderiv_add_mul_apply_add_smul_pos`), which makes the fields
gradient-like (`isGradientLikeAt_of_mvfderiv_apply_pos`) and the points regular. Off `K` nothing
changes. The Weinstein homotopy is then assembled by
`IsWeinsteinStructure.isWeinsteinHomotopy_add_smul_hamiltonianVectorField_add_mul`, which adapts
the proofs of `IsWeinsteinStructure.isWeinsteinHomotopy_add_smul_hamiltonianVectorField` and
`IsWeinsteinStructure.isWeinsteinHomotopy_of_eqOn_compl` to a field and a function that change
together.

The library's Weinstein structures allow birth–death points, while those of Cieliebak and
Eliashberg do not (Definition 11.10 of [CieliebakEliashberg2012]); this file is the local step
that removes one such point. It does not follow the embryonic case of Proposition 12.12 of
[CieliebakEliashberg2012], which brings the structure to a model through a stable half-disc:
it perturbs the given field and function directly.

## Main results

* `IsCompact.exists_pos_forall_mvfderiv_add_mul_apply_add_smul_pos`: on a compact set where
  `df (X) > 0`, also `d(f + s h) (X + (s l) Z) > 0` for small `s ≥ 0`.

The others are in the namespace `SymplecticGeometry`.

* `IsWeinsteinStructure.isWeinsteinHomotopy_add_smul_hamiltonianVectorField_add_mul`: adding
  `(a t) X_G` to the field and `(b t) h` to the function, for `G` with compact support and `h`
  vanishing off a compact set `C`, gives a Weinstein homotopy as soon as every pair is
  gradient-like and every critical point in `C` is nondegenerate or a birth–death point; every
  regular value of `f` outside a set containing the values on `C` stays regular.
* `BirthDeathChart.exists_isGradientLike_add_smul_hamiltonianVectorField_add_mul`: the
  perturbation near a birth–death point, with its properties.
* `IsWeinsteinStructure.exists_isWeinsteinHomotopy_notMem_criticalPoints_of_birthDeathChart`:
  the removal of a birth–death point.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Definition 11.10 and Proposition 12.12
-/

public section

open Bundle Set Metric Filter TopologicalSpace TauCeti TauCeti.Manifold
open scoped Manifold Topology

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) (⊤ : ℕ∞) M]
  [T2Space M]

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- **Positivity of `dF (Y)` survives a small perturbation on a compact set.** Let `f`, `h` be
`C¹` functions and `X`, `Z` continuous vector fields on `M`, and `A` a compact set on which
`df (X) > 0`. Then for every `l ∈ ℝ` there is `s₁ > 0` such that `d(f + s h) (X + (s l) Z) > 0` on
`A` for every `s ∈ [0, s₁]`. -/
theorem _root_.IsCompact.exists_pos_forall_mvfderiv_add_mul_apply_add_smul_pos {f h : M → ℝ}
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 1 f) (hh : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 1 h)
    {X Z : (x : M) → TangentSpace 𝓘(ℝ, E) x}
    (hX : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 0 (T% X))
    (hZ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 0 (T% Z)) (l : ℝ) {A : Set M} (hA : IsCompact A)
    (hpos : ∀ y ∈ A, 0 < mvfderiv 𝓘(ℝ, E) f y (X y)) :
    ∃ s₁ > 0, ∀ s ∈ Icc (0 : ℝ) s₁, ∀ y ∈ A,
      0 < mvfderiv 𝓘(ℝ, E) (fun x ↦ f x + s * h x) y (X y + (s * l) • Z y) := by
  have hc {g : M → ℝ} (hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 1 g)
      {V : (x : M) → TangentSpace 𝓘(ℝ, E) x}
      (hV : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 0 (T% V)) :
      Continuous fun y ↦ mvfderiv 𝓘(ℝ, E) g y (V y) :=
    continuous_iff_continuousAt.2 fun y ↦
      (ContMDiffAt.comp
        (g := fun q : TangentBundle 𝓘(ℝ, E) M ↦ mvfderiv 𝓘(ℝ, E) g q.proj q.snd) y
        (ContMDiffAt.contMDiffAt_mvfderiv_apply (p := (⟨y, V y⟩ : TangentBundle 𝓘(ℝ, E) M))
          (m := 0) (hg y) le_rfl) (hV y)).continuousAt
  rcases A.eq_empty_or_nonempty with rfl | hA₀
  · exact ⟨1, one_pos, by simp⟩
  obtain ⟨y₀, hy₀, hmin⟩ := hA.exists_isMinOn hA₀ (hc hf hX).continuousOn
  have hm : 0 < mvfderiv 𝓘(ℝ, E) f y₀ (X y₀) := hpos y₀ hy₀
  obtain ⟨B, hB⟩ := hA.exists_bound_of_continuousOn
    (((hc hf hZ).abs.add ((hc hh hX).abs.add (hc hh hZ).abs))).continuousOn
  set m := mvfderiv 𝓘(ℝ, E) f y₀ (X y₀)
  refine ⟨min 1 (m / (2 * ((|l| + 1) * (|B| + 1)))), by positivity, fun s hs y hy ↦ ?_⟩
  have hs₂ : s * ((|l| + 1) * (|B| + 1)) ≤ m / 2 := by
    have := hs.2.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have hs₁ : s ≤ 1 := hs.2.trans (min_le_left _ _)
  have hfd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) f y := (hf y).mdifferentiableAt one_ne_zero
  have hhd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) h y := (hh y).mdifferentiableAt one_ne_zero
  have hF : (fun x ↦ f x + s * h x) = f + (fun _ ↦ s) * h := rfl
  rw [hF, mvfderiv_add hfd (mdifferentiableAt_const.mul hhd),
    mvfderiv_mul mdifferentiableAt_const hhd, mvfderiv_const]
  simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_zero, add_zero,
    map_add, map_smul, smul_eq_mul]
  set P := mvfderiv 𝓘(ℝ, E) f y (X y)
  set Q₁ := mvfderiv 𝓘(ℝ, E) f y (Z y)
  set Q₂ := mvfderiv 𝓘(ℝ, E) h y (X y)
  set Q₃ := mvfderiv 𝓘(ℝ, E) h y (Z y)
  have hP : m ≤ P := hmin hy
  have hQ : |Q₁| + (|Q₂| + |Q₃|) ≤ |B| := by
    exact (Real.le_norm_self _).trans ((hB y hy).trans (le_abs_self B))
  have h₀ : 0 ≤ s := hs.1
  have h₁ : -(s * l * Q₁) ≤ s * (|l| * |Q₁|) := by
    have : |s * l * Q₁| ≤ s * (|l| * |Q₁|) := by
      rw [abs_mul, abs_mul, abs_of_nonneg h₀, mul_assoc]
    linarith [neg_abs_le (s * l * Q₁)]
  have h₂ : -(s * Q₂) ≤ s * |Q₂| := by nlinarith [neg_abs_le Q₂]
  have h₃ : -(s * (s * l * Q₃)) ≤ s * (|l| * |Q₃|) := by
    have : |s * l * Q₃| ≤ |l| * |Q₃| := by
      rw [abs_mul, abs_mul, abs_of_nonneg h₀]
      nlinarith [abs_nonneg l, abs_nonneg Q₃, mul_nonneg (abs_nonneg l) (abs_nonneg Q₃)]
    nlinarith [neg_abs_le (s * l * Q₃)]
  have h₄ : s * (|l| * |Q₁| + |Q₂| + |l| * |Q₃|) ≤ s * ((|l| + 1) * (|B| + 1)) := by
    refine mul_le_mul_of_nonneg_left ?_ h₀
    nlinarith [abs_nonneg l, abs_nonneg Q₁, abs_nonneg Q₂, abs_nonneg Q₃, abs_nonneg B]
  nlinarith

variable {ω : SmoothTwoForm 𝓘(ℝ, E) M} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {f : M → ℝ}

namespace IsWeinsteinStructure

/-- **Changing the field by a Hamiltonian field and the function on a compact set.** Let
`(ω, X, f)` be a Weinstein structure, `G` a smooth function with compact support and Hamiltonian
field `X_G`, `h` a smooth function vanishing off a compact set `C`, and `a, b ∈ ℝ`. Suppose that,
for every `t ∈ [0, 1]`, the field `X + (a t) X_G` is gradient-like for `f + (b t) h`, whose
critical points in `C` are nondegenerate or birth–death points, and whose values on `C` lie in a
set `S` bounded above. Then `t ↦ (ω, X + (a t) X_G, f + (b t) h)` is a Weinstein homotopy, and
every regular value of `f` outside `S` is a regular value of every `f + (b t) h`. -/
theorem isWeinsteinHomotopy_add_smul_hamiltonianVectorField_add_mul
    (hW : IsWeinsteinStructure ω X f) {G h : M → ℝ} (hG : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) (⊤ : ℕ∞) G)
    (hG' : HasCompactSupport G) (hh : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) (⊤ : ℕ∞) h) {C : Set M}
    (hC : IsCompact C) (hhC : ∀ x ∉ C, h x = 0) (a b : ℝ)
    (hgl : ∀ t : unitInterval, IsGradientLike (fun x ↦ f x + b * t * h x)
      (X + (a * t) • ω.hamiltonianVectorField G))
    (hcrit : ∀ t : unitInterval, ∀ x ∈ C,
      x ∈ criticalPoints 𝓘(ℝ, E) (fun x ↦ f x + b * t * h x) →
        IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) (fun x ↦ f x + b * t * h x) x ∨
          Nonempty (BirthDeathChart E (fun x ↦ f x + b * t * h x) x))
    {S : Set ℝ} (hS : BddAbove S)
    (hCS : ∀ t : unitInterval, (fun x ↦ f x + b * t * h x) '' C ⊆ S) :
    IsWeinsteinHomotopy (fun _ ↦ ω) (fun t ↦ X + (a * t) • ω.hamiltonianVectorField G)
        (fun t x ↦ f x + b * t * h x) ∧
      ∀ c, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f c → c ∉ S →
        ∀ t : unitInterval, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (fun x ↦ f x + b * t * h x) c := by
  have hωn := hW.isSymplectic.isNondegenerate
  have hf := hW.isGeneralizedMorse.contMDiff
  have hXs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent (⊤ : ℕ∞) (T% X) := hW.contMDiff_field
  have hZs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent (⊤ : ℕ∞) (T% (ω.hamiltonianVectorField G)) :=
    hωn.contMDiff_hamiltonianVectorField le_rfl (hG.of_le (by simp))
  have hYs (u : ℝ) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent (⊤ : ℕ∞)
      (T% (X + u • ω.hamiltonianVectorField G)) :=
    hXs.add_section hZs.const_smul_section
  have hF (u : ℝ) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) (⊤ : ℕ∞) fun x ↦ f x + u * h x :=
    hf.add (contMDiff_const.mul hh)
  have hFC (u : ℝ) : EqOn (fun x ↦ f x + u * h x) f Cᶜ := fun x hx ↦ by
    simp [hhC x hx]
  have hreg (c : ℝ) (hc : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f c) (hcS : c ∉ S) (t : unitInterval) :
      IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (fun x ↦ f x + b * t * h x) c :=
    hc.of_eqOn_compl hC.isClosed (hFC _) fun hx ↦ hcS (hCS t hx)
  obtain ⟨β, hβ, hβ', hβS, hβreg⟩ :=
    hW.isGeneralizedMorse.exists_strictMono_isRegularValue_notMem hW.isProperMap hS
  have ht : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, E)) 𝓘(ℝ) (⊤ : ℕ∞)
      fun q : unitInterval × M ↦ (q.1 : ℝ) := contMDiff_subtypeVal_Icc.comp contMDiff_fst
  refine ⟨⟨isSmoothFamily_const ω, ?_, ?_, fun t ↦ ⟨hW.isSymplectic, hYs _, ?_, ?_, ?_, ?_, ?_,
    hgl t⟩, ⟨_, isRegularBarrier_const hβ hβ' fun k ↦ hreg _ (hβreg k) (hβS k)⟩⟩, hreg⟩
  · exact (hXs.comp contMDiff_snd).add_sectionAlong
      ((contMDiff_const.mul ht).smul_totalSpace (hZs.comp contMDiff_snd))
  · exact (hf.comp contMDiff_snd).add ((contMDiff_const.mul ht).mul (hh.comp contMDiff_snd))
  · exact hW.isLiouvilleVectorField.add_smul_of_isHamiltonianVectorField
      hW.isSymplectic.isClosed (hXs.mdifferentiable (by simp)) (hG.of_le (by simp))
      (hωn.isHamiltonianVectorField_hamiltonianVectorField G) (hZs.mdifferentiable (by simp)) _
  · exact hW.isCompleteVectorField.of_eqOn_compl (hXs.of_le (by simp)) ((hYs _).of_le (by simp))
      hG'.isCompact fun x hx ↦ by
        rw [Pi.add_apply, Pi.smul_apply,
          SmoothTwoForm.hamiltonianVectorField_eq_zero_of_notMem_tsupport hx, smul_zero, add_zero]
  · exact hW.isProperMap.congr_cocompact (hF _).continuous
      (Filter.eventuallyEq_of_mem hC.compl_mem_cocompact (hFC _))
  · refine ((hC.bddBelow_image (hF (b * t)).continuous.continuousOn).union hW.bddBelow).mono ?_
    rintro _ ⟨x, rfl⟩
    by_cases hxC : x ∈ C
    · exact .inl ⟨x, hxC, rfl⟩
    · exact .inr ⟨x, (hFC _ hxC).symm⟩
  · exact hW.isGeneralizedMorse.of_eqOn_compl hC.isClosed (hF _) (hFC _) (hcrit t)

end IsWeinsteinStructure

/-- **The removing pair near a birth–death point.** Let `φ` be a birth–death chart of `f` at `p`
on a σ-compact Hausdorff manifold, with `f` smooth, `X` smooth and gradient-like for `f`, and `ω`
nondegenerate. For every neighbourhood `U` of `p` and `ε > 0` there are a compact `K ⊆ U` with
`p` in its interior, a smooth `G` with compact support in `K`, a smooth `h` vanishing off `K` and
`a, b ∈ ℝ` such that, for every `t ∈ [0, 1]`, the field `X + (a t) X_G` is gradient-like for
`f + (b t) h`, the values of `f + (b t) h` on `K` lie within `ε` of `f p`, and a critical point
of `f + (b t) h` in `K` occurs only for `t = 0`, at `p`. -/
theorem BirthDeathChart.exists_isGradientLike_add_smul_hamiltonianVectorField_add_mul
    [SigmaCompactSpace M] {p : M} (φ : BirthDeathChart E f p) (hωn : ω.IsNondegenerate)
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) (⊤ : ℕ∞) f)
    (hXs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent (⊤ : ℕ∞) (T% X)) (hX : IsGradientLike f X)
    {U : Set M} (hU : U ∈ 𝓝 p) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : Set M, IsCompact K ∧ K ⊆ U ∧ p ∈ interior K ∧
      ∃ G h : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) (⊤ : ℕ∞) G ∧ HasCompactSupport G ∧
        tsupport G ⊆ K ∧ ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) (⊤ : ℕ∞) h ∧ (∀ x ∉ K, h x = 0) ∧
        ∃ a b : ℝ, ∀ t : unitInterval,
          IsGradientLike (fun x ↦ f x + b * t * h x)
            (X + (a * t) • ω.hamiltonianVectorField G) ∧
          (fun x ↦ f x + b * t * h x) '' K ⊆ Ioo (f p - ε) (f p + ε) ∧
          ∀ x ∈ K, x ∈ criticalPoints 𝓘(ℝ, E) (fun x ↦ f x + b * t * h x) →
            (t : ℝ) = 0 ∧ x = p := by
  set e := φ.toMorseBottChart.toChart
  have he := φ.toMorseBottChart.mem_maximalAtlas
  have he₁ : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M := φ.toMorseBottChart.mem_maximalAtlas_one
  have hpe : p ∈ e.source := φ.toMorseBottChart.mem_source
  have hep : e p = 0 := φ.toMorseBottChart.apply_self
  have hsymm0 : e.symm 0 = p := by rw [← hep, e.left_inv hpe]
  have h0t : (0 : E) ∈ e.target := hep ▸ e.map_source hpe
  set v₀ := φ.toMorseBottChart.coord.symm (Pi.single φ.cubicIndex 1)
  obtain ⟨μ, hμ, hμY⟩ := φ.exists_mul_le_fderiv_normalForm_add_smul_apply_mvfderiv_add_smul
    ((hXs p).of_le (by simp)) (hX.isGradientLikeAt p)
  -- A radius `ρ` such that the closed ball lies in the target, is sent into `U`, and on which
  -- `f ∘ e.symm` stays within `ε / 2` of `f p`.
  have hnhds : e.target ∩ e.symm ⁻¹' U ∩ (fun z ↦ f (e.symm z)) ⁻¹' ball (f p) (ε / 2) ∈
      𝓝 (0 : E) := by
    refine inter_mem (inter_mem (e.open_target.mem_nhds h0t) ?_) ?_
    · exact (e.continuousAt_symm h0t).preimage_mem_nhds (by rwa [hsymm0])
    · refine ((hf.continuous.continuousAt).comp (e.continuousAt_symm h0t)).preimage_mem_nhds ?_
      rw [Function.comp_apply, hsymm0]
      exact ball_mem_nhds _ (half_pos hε)
  obtain ⟨ρ, hρ, hρs⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hnhds
  have hρt : closedBall (0 : E) ρ ⊆ e.target := fun z hz ↦ (hρs hz).1.1
  set K := e.symm '' closedBall 0 ρ
  have hKc : IsCompact K :=
    (isCompact_closedBall 0 ρ).image_of_continuousOn (e.continuousOn_symm.mono hρt)
  have hKU : K ⊆ U := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hρs hz).1.2
  have hopen {r : ℝ} (hr : r ≤ ρ) : IsOpen (e.symm '' ball 0 r) :=
    e.isOpen_image_symm_of_subset_target isOpen_ball
      ((ball_subset_closedBall.trans (closedBall_subset_closedBall hr)).trans hρt)
  have hmem {r : ℝ} (hr : 0 < r) (hr' : r ≤ ρ) : e.symm '' ball 0 r ∈ 𝓝 p :=
    (hopen hr').mem_nhds ⟨0, mem_ball_self hr, hsymm0⟩
  have hpK : p ∈ interior K :=
    interior_mono (image_mono (ball_subset_closedBall.trans (closedBall_subset_closedBall le_rfl)))
      (mem_interior_iff_mem_nhds.2 (hmem hρ le_rfl))
  -- The function `h`, equal to `μ ∘ e` on the ball of radius `ρ / 4` and supported in the image
  -- of the closed ball of radius `ρ / 2`.
  let β : ContDiffBump (0 : E) := ⟨ρ / 4, ρ / 2, by positivity, by linarith⟩
  obtain ⟨h, hhs, hhK, hhe⟩ := e.exists_contMDiff_tsupport_subset_apply_symm_eq_smul he
    (s := ball 0 ρ) isOpen_ball (ball_subset_closedBall.trans hρt)
    (isCompact_closedBall 0 (ρ / 2)) (closedBall_subset_ball (by linarith))
    (g := fun x ↦ μ (e x))
    (μ.contDiff.contDiffOn.congr fun z hz ↦ by
      simp [e.right_inv (hρt (ball_subset_closedBall hz))])
    β.contDiff (by rw [β.tsupport_eq])
  have hKρ : e.symm '' closedBall 0 (ρ / 2) ⊆ K := image_mono (closedBall_subset_closedBall
    (by linarith))
  have hhK' : ∀ x ∉ K, h x = 0 := fun x hx ↦
    image_eq_zero_of_notMem_tsupport fun h' ↦ hx (hKρ (hhK h'))
  -- The Hamiltonian `G`, supported in the image of the ball of radius `ρ / 2`, whose field read
  -- in the chart is `v₀` at the origin.
  obtain ⟨G, hGs, hGc, hGK, hGcont, hGv⟩ :=
    hωn.exists_hasCompactSupport_mvfderiv_hamiltonianVectorField_eq he₁ hpe
      (hmem (half_pos hρ) (by linarith)) v₀
  have hGK' : tsupport G ⊆ K := fun x hx ↦
    hKρ (image_mono ball_subset_closedBall (hGK hx).1)
  set Y : E → E := fun z ↦ mvfderiv 𝓘(ℝ, E) e (e.symm z) (ω.hamiltonianVectorField G (e.symm z))
  have hY0 : Y 0 = v₀ := by rw [hep] at hGv; exact hGv
  obtain ⟨l, -, r, hr, s₀, hs₀, c', hc', hineq⟩ :=
    hμY Y (hGcont.continuousAt (e.open_target.mem_nhds h0t)) hY0
  set r' := min r (ρ / 4)
  have hr' : 0 < r' := lt_min hr (by positivity)
  have hr'r : r' ≤ r := min_le_left _ _
  have hr'ρ : r' ≤ ρ / 4 := min_le_right _ _
  -- The annulus where the model may fail, and where `df (X) > 0`.
  set A := e.symm '' (closedBall 0 ρ \ ball 0 (r' / 2))
  have hAc : IsCompact A :=
    ((isCompact_closedBall 0 ρ).diff isOpen_ball).image_of_continuousOn
      (e.continuousOn_symm.mono (sdiff_subset.trans hρt))
  have hne {z : E} (hz : z ∈ e.target) (hz0 : z ≠ 0) : e.symm z ≠ p := fun h' ↦
    hz0 (by rw [← e.right_inv hz, h', hep])
  have hApos : ∀ y ∈ A, 0 < mvfderiv 𝓘(ℝ, E) f y (X y) := by
    rintro _ ⟨z, ⟨hz, hz'⟩, rfl⟩
    have hzt := hρt hz
    refine hX.mvfderiv_apply_pos fun hcrit ↦ hne hzt ?_ <|
      (φ.mfderiv_eq_zero_iff (e.map_target hzt)).1 (mem_criticalPoints_iff_mfderiv_eq_zero.1 hcrit)
    rintro rfl
    exact hz' (mem_ball_self (half_pos hr'))
  have hZs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent (⊤ : ℕ∞) (T% (ω.hamiltonianVectorField G)) :=
    hωn.contMDiff_hamiltonianVectorField le_rfl (hGs.of_le (by simp))
  obtain ⟨s₁, hs₁, hpos⟩ := hAc.exists_pos_forall_mvfderiv_add_mul_apply_add_smul_pos
    (hf.of_le (by simp)) (hhs.of_le (by simp)) (hXs.of_le (by simp)) (hZs.of_le (by simp)) l hApos
  -- A bound for `h`.
  have hhc : HasCompactSupport h :=
    ((isCompact_closedBall 0 (ρ / 2)).image_of_continuousOn
      (e.continuousOn_symm.mono ((closedBall_subset_closedBall (by linarith)).trans hρt))
      ).of_isClosed_subset (isClosed_tsupport h) hhK
  obtain ⟨Bh, hBh⟩ := hhc.exists_bound_of_continuous hhs.continuous
  set b := min (min s₀ s₁) (ε / (2 * (|Bh| + 1)))
  have hb : 0 < b := lt_min (lt_min hs₀ hs₁) (by positivity)
  have hb' : b * (|Bh| + 1) ≤ ε / 2 := by
    have := min_le_right (min s₀ s₁) (ε / (2 * (|Bh| + 1)))
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  refine ⟨K, hKc, hKU, hpK, G, h, hGs, hGc, hGK', hhs, hhK', b * l, b, fun t ↦ ?_⟩
  set s := b * (t : ℝ)
  have hs0 : 0 ≤ s := mul_nonneg hb.le (unitInterval.nonneg t)
  have hsb : s ≤ b := mul_le_of_le_one_right hb.le (unitInterval.le_one t)
  have hss₀ : s ∈ Icc 0 s₀ := ⟨hs0, hsb.trans ((min_le_left _ _).trans (min_le_left _ _))⟩
  have hss₁ : s ∈ Icc 0 s₁ := ⟨hs0, hsb.trans ((min_le_left _ _).trans (min_le_right _ _))⟩
  have hcoef : b * l * (t : ℝ) = s * l := by ring
  have hFs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) (⊤ : ℕ∞) (fun x ↦ f x + s * h x) :=
    hf.add (contMDiff_const.mul hhs)
  -- On the ball of radius `r'`, the function read in the chart is `N + s μ`.
  have hFN (w : E) (hw : w ∈ ball (0 : E) r') :
      (fun x ↦ f x + s * h x) ∘ e.symm =ᶠ[𝓝 w] fun z ↦ φ.normalForm z + s * μ z := by
    filter_upwards [isOpen_ball.mem_nhds hw] with z hz
    have hzρ : z ∈ closedBall (0 : E) (ρ / 4) := ball_subset_closedBall (ball_subset_ball hr'ρ hz)
    have hzt : z ∈ e.target := hρt (closedBall_subset_closedBall (by linarith) hzρ)
    have hβ1 : β z = 1 := β.one_of_mem_closedBall hzρ
    simp only [Function.comp_apply]
    rw [hhe z hzt, hβ1, e.right_inv hzt, one_smul, ← φ.eqOn_comp_symm_normalForm hzt]
    rfl
  -- The gradient-like inequality in the chart, on the ball of radius `r'`.
  have hchart (w : E) (hw : w ∈ ball (0 : E) r') :
      c' * (‖mvfderiv 𝓘(ℝ, E) e (e.symm w)
            ((X + (b * l * t) • ω.hamiltonianVectorField G) (e.symm w))‖ ^ 2 +
          ‖fderiv ℝ ((fun x ↦ f x + s * h x) ∘ e.symm) w‖ ^ 2) ≤
        fderiv ℝ ((fun x ↦ f x + s * h x) ∘ e.symm) w
          (mvfderiv 𝓘(ℝ, E) e (e.symm w)
            ((X + (b * l * t) • ω.hamiltonianVectorField G) (e.symm w))) := by
    rw [(hFN w hw).fderiv_eq, hcoef, Pi.add_apply, Pi.smul_apply, map_add, map_smul]
    exact hineq s hss₀ w ((mem_ball_zero_iff.1 hw).trans_le hr'r)
  have hball : ball (0 : E) r' ⊆ e.target :=
    (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))).trans hρt
  have hcover {z : E} (hz : z ∈ closedBall (0 : E) ρ) (hz' : z ∉ ball (0 : E) r') :
      e.symm z ∈ A :=
    ⟨z, ⟨hz, fun h' ↦ hz' (ball_subset_ball (half_le_self hr'.le) h')⟩, rfl⟩
  have hposA (y : M) (hy : y ∈ A) : 0 < mvfderiv 𝓘(ℝ, E) (fun x ↦ f x + s * h x) y
      ((X + (b * l * t) • ω.hamiltonianVectorField G) y) := by
    rw [hcoef]
    exact hpos s hss₁ y hy
  refine ⟨isGradientLike_of_forall_isGradientLikeAt fun x ↦ ?_, ?_, ?_⟩
  · by_cases hx₁ : x ∈ e.symm '' ball 0 r'
    · obtain ⟨z, hz, rfl⟩ := hx₁
      have hzt := hball hz
      refine isGradientLikeAt_of_mul_le_fderiv_comp_symm he (e.map_target hzt)
        (sub_pos.2 (mem_ball_zero_iff.1 hz)) hc' fun w hw ↦ hchart w ?_
      rw [e.right_inv hzt, mem_ball, dist_eq_norm] at hw
      rw [mem_ball_zero_iff]
      linarith [norm_sub_norm_le w z]
    by_cases hx₂ : x ∈ A
    · exact isGradientLikeAt_of_mvfderiv_apply_pos ((hFs x).of_le (by simp))
        (((hXs.add_section hZs.const_smul_section) x).of_le (by simp)) (hposA x hx₂)
    have hxK : x ∉ K := by
      rintro ⟨z, hz, rfl⟩
      by_cases hz' : z ∈ ball (0 : E) r'
      · exact hx₁ ⟨z, hz', rfl⟩
      · exact hx₂ (hcover hz hz')
    have hev : ∀ᶠ y in 𝓝 x, y ∉ K := hKc.isClosed.isOpen_compl.mem_nhds hxK
    refine ((hX.isGradientLikeAt x).congr_of_eventuallyEq ?_).congr_field ?_
    · filter_upwards [hev] with y hy
      simp [hhK' y hy]
    · filter_upwards [hev] with y hy
      simp only [Pi.add_apply, Pi.smul_apply]
      rw [SmoothTwoForm.hamiltonianVectorField_eq_zero_of_notMem_tsupport
        (fun h' ↦ hy (hGK' h')), smul_zero, add_zero]
  · rintro _ ⟨x, ⟨z, hz, rfl⟩, rfl⟩
    have hfz : f (e.symm z) ∈ ball (f p) (ε / 2) := (hρs hz).2
    rw [mem_ball, Real.dist_eq, abs_lt] at hfz
    have hsh : |s * h (e.symm z)| < ε / 2 := by
      rw [abs_mul, abs_of_nonneg hs0]
      have := (Real.norm_eq_abs _ ▸ hBh (e.symm z)).trans (le_abs_self Bh)
      nlinarith [abs_nonneg (h (e.symm z))]
    rw [abs_lt] at hsh
    constructor <;> linarith
  · intro x hxK hcrit
    have hd : mvfderiv 𝓘(ℝ, E) (fun x ↦ f x + s * h x) x = 0 := TauCeti.mem_criticalPoints.1 hcrit
    obtain ⟨z, hz, rfl⟩ := hxK
    by_cases hz' : z ∈ ball (0 : E) r'
    · have hzt := hball hz'
      by_cases ht0 : (t : ℝ) = 0
      · refine ⟨ht0, ?_⟩
        have hF0 : (fun x ↦ f x + b * t * h x) = f := by
          funext y
          simp [ht0]
        rw [hF0] at hcrit
        exact (φ.mfderiv_eq_zero_iff (e.map_target hzt)).1
          (mem_criticalPoints_iff_mfderiv_eq_zero.1 hcrit)
      exfalso
      have hspos : 0 < s := mul_pos hb (lt_of_le_of_ne (unitInterval.nonneg t) (Ne.symm ht0))
      set O := e.source ∩ e ⁻¹' ball 0 r'
      have hO : IsOpen O := e.isOpen_inter_preimage isOpen_ball
      have he' : e.restr O ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M :=
        restr_mem_maximalAtlas _ he₁ hO
      have hsrc : (e.restr O).source = e.source ∩ O := e.restr_source' O hO
      have hyO : e.symm z ∈ (e.restr O).source := by
        rw [hsrc]
        exact ⟨e.map_target hzt, e.map_target hzt, by simpa [e.right_inv hzt] using hz'⟩
      have hEq : EqOn (fun x ↦ f x + s * h x)
          ((fun z ↦ φ.normalForm z + s * μ z) ∘ e.restr O) (e.restr O).source := by
        intro y hy
        rw [hsrc] at hy
        have := (hFN (e y) hy.2.2).self_of_nhds
        simp only [Function.comp_apply, e.left_inv hy.1] at this
        exact this
      have h0 := (mfderiv_eq_zero_iff_of_eqOn he' hEq hyO).1
        (mem_criticalPoints_iff_mfderiv_eq_zero.1 hcrit)
      have := φ.fderiv_normalForm_add_smul_apply_pos hμ hspos (e.restr O (e.symm z))
      rw [h0] at this
      simp at this
    · exfalso
      have := hposA _ (hcover hz hz')
      rw [hd] at this
      simp at this

namespace IsWeinsteinStructure

/-- **Removing a birth–death point.** Let `(ω, X, f)` be a Weinstein structure on a Hausdorff
manifold, `φ` a birth–death chart of `f` at `p`, `U` an open set containing `p` and `ε > 0`.
There are a compact `K ⊆ U` with `p` in its interior and a Weinstein homotopy
`t ↦ (ω, X t, f t)` with `X 0 = X` and `f 0 = f`, such that every `X t` equals `X` and every
`f t` equals `f` off `K`, the values of every `f t` on `K` lie within `ε` of `f p`, the only
critical point of any `f t` in `K` is `p`, `f 1` has no critical point in `K`, and every regular
value of `f` farther than `ε` from `f p` is a regular value of every `f t`. -/
theorem exists_isWeinsteinHomotopy_notMem_criticalPoints_of_birthDeathChart
    (hW : IsWeinsteinStructure ω X f) {p : M} (φ : BirthDeathChart E f p) {U : Set M}
    (hU : IsOpen U) (hpU : p ∈ U) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : Set M, IsCompact K ∧ K ⊆ U ∧ p ∈ interior K ∧
      ∃ (Xt : unitInterval → (x : M) → TangentSpace 𝓘(ℝ, E) x) (Ft : unitInterval → M → ℝ),
        IsWeinsteinHomotopy (fun _ ↦ ω) Xt Ft ∧ Xt 0 = X ∧ Ft 0 = f ∧
        (∀ t, ∀ x ∉ K, Xt t x = X x) ∧ (∀ t, ∀ x ∉ K, Ft t x = f x) ∧
        (∀ t, Ft t '' K ⊆ Ioo (f p - ε) (f p + ε)) ∧
        (∀ t, ∀ x ∈ K, x ∈ criticalPoints 𝓘(ℝ, E) (Ft t) → x = p) ∧
        (∀ x ∈ K, x ∉ criticalPoints 𝓘(ℝ, E) (Ft 1)) ∧
        ∀ c, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f c → c ∉ Ioo (f p - ε) (f p + ε) →
          ∀ t, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (Ft t) c := by
  have := hW.isProperMap.sigmaCompactSpace
  obtain ⟨K, hKc, hKU, hpK, G, h, hGs, hGc, hGK, hhs, hhK, a, b, H⟩ :=
    φ.exists_isGradientLike_add_smul_hamiltonianVectorField_add_mul
      hW.isSymplectic.isNondegenerate hW.isGeneralizedMorse.contMDiff hW.contMDiff_field
      hW.isGradientLike (hU.mem_nhds hpU) hε
  obtain ⟨hWt, hreg⟩ := hW.isWeinsteinHomotopy_add_smul_hamiltonianVectorField_add_mul hGs hGc hhs
    hKc hhK a b (fun t ↦ (H t).1) (fun t x hxK hx ↦ by
      obtain ⟨ht, rfl⟩ := (H t).2.2 x hxK hx
      exact .inr ⟨φ.congr fun y _ ↦ by simp [ht]⟩) bddAbove_Ioo (fun t ↦ (H t).2.1)
  refine ⟨K, hKc, hKU, hpK, fun t ↦ X + (a * t) • ω.hamiltonianVectorField G,
    fun t x ↦ f x + b * t * h x, hWt, by simp, by simp, fun t x hx ↦ ?_,
      fun t x hx ↦ by simp [hhK x hx], fun t ↦ (H t).2.1, fun t x hxK hx ↦ ((H t).2.2 x hxK hx).2,
      fun x hxK hx ↦ one_ne_zero ((H 1).2.2 x hxK hx).1, hreg⟩
  simp only [Pi.add_apply, Pi.smul_apply]
  rw [
      SmoothTwoForm.hamiltonianVectorField_eq_zero_of_notMem_tsupport (fun h ↦ hx (hGK h)),
      smul_zero, add_zero]

end IsWeinsteinStructure

end SymplecticGeometry

end
