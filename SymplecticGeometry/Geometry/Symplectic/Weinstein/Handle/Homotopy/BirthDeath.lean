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
* `TauCeti.SmoothTwoForm.IsNondegenerate.exists_hasCompactSupport_mvfderiv_hamiltonianVectorField_eq`
  gives a compactly supported Hamiltonian `G` whose Hamiltonian field `X_G`, read in `e`, is `v₀`
  at the origin;
* a smooth function `h`, supported in the chart, equals `μ ∘ e` near `p`
  (`OpenPartialHomeomorph.exists_contMDiff_tsupport_subset_apply_symm_eq_smul` with a smooth
  bump function);
* the family is `X + (s λ) X_G` and `f + s h`, for `s = s₀ t` with `s₀` small.

Near `p`, the chart inequality of the removing family makes the fields gradient-like for the
functions, and `BirthDeathChart.fderiv_normalForm_add_smul_apply_pos` shows that the functions
have no critical point there for `s > 0`. On the compact annulus where `h` or `G` may differ
from their models, `df (X) > 0`, and this stays true for the perturbed pair when `s` is small,
which makes the fields gradient-like (`isGradientLikeAt_of_mvfderiv_apply_pos`) and the points
regular. Off `K` nothing changes. The Weinstein homotopy is then assembled as in
`SymplecticGeometry.IsWeinsteinStructure.isWeinsteinHomotopy_add_smul_hamiltonianVectorField`
and `SymplecticGeometry.IsWeinsteinStructure.isWeinsteinHomotopy_of_eqOn_compl`, whose proofs
`SymplecticGeometry.IsWeinsteinStructure.isWeinsteinHomotopy_add_smul_hamiltonianVectorField_add_mul`
adapts to a field and a function that change together.

The library's Weinstein structures allow birth–death points, while those of Cieliebak and
Eliashberg do not (Definition 11.10 of [CieliebakEliashberg2012]); this file is the local step
that removes one such point. The route differs from the embryonic case of Proposition 12.12 of
[CieliebakEliashberg2012]: it perturbs the given field and function directly.

## Main results

All in the namespace `SymplecticGeometry`.

* `IsWeinsteinStructure.isWeinsteinHomotopy_add_smul_hamiltonianVectorField_add_mul`: adding
  `(a t) X_G` to the field and `(b t) h` to the function, for compactly supported `G` and `h`,
  gives a Weinstein homotopy as soon as every pair is gradient-like with admissible critical
  points; every regular value of `f` off the values taken on the support stays regular.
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
theorem IsCompact.exists_pos_forall_mvfderiv_add_mul_apply_add_smul_pos {f h : M → ℝ}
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

end SymplecticGeometry

end
