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
import SymplecticGeometry.Geometry.Manifold.Morse.LocalCoordinates
import SymplecticGeometry.Geometry.Symplectic.Hamiltonian.Chart
import SymplecticGeometry.Geometry.Symplectic.Liouville.VectorField
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Regularity
import SymplecticGeometry.Geometry.Manifold.RegularValue.CriticalSet
import SymplecticGeometry.Geometry.Manifold.VectorField.Perturbation
import SymplecticGeometry.Geometry.Symplectic.Hamiltonian.Manifold
import SymplecticGeometry.Topology.Maps.Proper
import SymplecticGeometry.Topology.Compactness.Paracompact
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Removing the birth–death points of a Weinstein structure

Let `(ω, X, f)` be a Weinstein structure on a Hausdorff manifold `M` and `φ` a birth–death chart
of `f` at `p`, with chart `e`, normal form `N` and cubic coordinate vector `v₀`. This file first
builds a Weinstein homotopy `t ↦ (ω, X t, f t)` that starts at `(ω, X, f)`, changes the field and
the function only on a compact neighbourhood `K` of `p` inside a given open set, keeps the values
of `f t` on `K` within `ε` of `f p`, has no critical point in `K` other than `p`, and none at all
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
(`IsCompact.eventually_forall_mvfderiv_add_mul_apply_add_smul_pos`), which makes the fields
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

All birth–death points are removed at once by applying this step at each of them and gluing the
local homotopies (`IsWeinsteinStructure.exists_isWeinsteinHomotopy_of_locallyFinite`). The points
form a set that is finite in each sublevel set of the proper function `f`, so their singletons are
a locally finite family; `LocallyFinite.exists_isOpen_superset_pairwise_disjoint` gives them
pairwise disjoint, locally finite open neighbourhoods, which are cut down to windows of values that
miss the given barrier and to sets that the flow of `X` does not leave within a unit of time
(`TauCeti.eventually_forall_mem_of_eq_zero`). At the end, every critical point lies off the
changed sets, where the function is `f`, and is a nondegenerate critical point of `f`.

## Main results

All are in the namespace `SymplecticGeometry`.

* `IsWeinsteinStructure.isWeinsteinHomotopy_add_smul_hamiltonianVectorField_add_mul`: adding
  `(a t) X_G` to the field and `(b t) h` to the function, for `G` with compact support and `h`
  vanishing off a compact set `C`, gives a Weinstein homotopy as soon as every pair is
  gradient-like and every critical point in `C` is nondegenerate or a birth–death point; every
  regular value of `f` outside a set containing the values on `C` stays regular.
* `BirthDeathChart.exists_isGradientLike_add_smul_hamiltonianVectorField_add_mul`: the
  perturbation near a birth–death point, with its properties.
* `IsWeinsteinStructure.exists_isWeinsteinHomotopy_notMem_criticalPoints_of_birthDeathChart`:
  the removal of a birth–death point.
* `IsWeinsteinStructure.exists_isWeinsteinHomotopy_isMorse`: the removal of all birth–death
  points, ending at a Morse function.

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
  obtain ⟨s₁, hs₁, hsub⟩ := mem_nhdsGE_iff_exists_Icc_subset.1 <| nhdsWithin_le_nhds <|
    hAc.eventually_forall_mvfderiv_add_mul_apply_add_smul_pos (hf.of_le (by simp))
      (hhs.of_le (by simp)) (hXs.of_le (by simp)) (hZs.of_le (by simp)) l hApos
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
    exact hsub hss₁ y hy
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
      -- Read in the chart, the derivative of the function at `z` is that of `N + s μ`.
      have h0 := (mvfderiv_eq_zero_iff_fderiv_comp_extend_symm_eq_zero he₁ (e.map_target hzt)).1 hd
      simp only [OpenPartialHomeomorph.extend_coe_symm, OpenPartialHomeomorph.extend_coe,
        modelWithCornersSelf_coe_symm, modelWithCornersSelf_coe,
        CompTriple.comp_eq, e.right_inv hzt] at h0
      rw [(hFN z hz').fderiv_eq] at h0
      have := φ.fderiv_normalForm_add_smul_apply_pos hμ hspos z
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
`f t` equals `f` off `K`, the values of every `f t` on `K` lie within `ε` of `f p`, a critical
point of an `f t` in `K` can only be `p`, `f 1` has no critical point in `K`, and every regular
value of `f` at distance at least `ε` from `f p` is a regular value of every `f t`. -/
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

/-- **Removing the birth–death points of a Weinstein structure.** Let `(ω, X, f)` be a Weinstein
structure on a Hausdorff manifold, `b` a strictly increasing sequence of regular values of `f`
tending to infinity, `U` an open set containing every birth–death point of `f`, and `ε > 0`.
There is a Weinstein homotopy `t ↦ (ω, X t, f t)` with `X 0 = X` and `f 0 = f`, such that every
`X t` equals `X` and every `f t` equals `f` off `U`, `|f t - f| < ε`, each `b k` is a regular
value of every `f t`, every critical point of an `f t` is one of `f`, and `f 1` is a Morse
function. -/
theorem exists_isWeinsteinHomotopy_isMorse (hW : IsWeinsteinStructure ω X f) {b : ℕ → ℝ}
    (hb : StrictMono b) (hb' : Tendsto b atTop atTop)
    (hbf : ∀ k, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f (b k)) {U : Set M} (hU : IsOpen U)
    (hPU : ∀ p, Nonempty (BirthDeathChart E f p) → p ∈ U) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Xt : unitInterval → (x : M) → TangentSpace 𝓘(ℝ, E) x) (Ft : unitInterval → M → ℝ),
      IsWeinsteinHomotopy (fun _ ↦ ω) Xt Ft ∧ Xt 0 = X ∧ Ft 0 = f ∧
      (∀ t, ∀ x ∉ U, Xt t x = X x ∧ Ft t x = f x) ∧ (∀ t x, |Ft t x - f x| < ε) ∧
      (∀ k t, IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (Ft t) (b k)) ∧
      (∀ t, criticalPoints 𝓘(ℝ, E) (Ft t) ⊆ criticalPoints 𝓘(ℝ, E) f) ∧
      IsMorse 𝓘(ℝ, E) (Ft 1) := by
  classical
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have := hW.isProperMap.sigmaCompactSpace
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, E)
  have hfc := hW.isGeneralizedMorse.contMDiff.continuous
  -- The birth–death points, finitely many in each sublevel set.
  set P : Set M := {p | Nonempty (BirthDeathChart E f p)}
  have hPc : P ⊆ criticalPoints 𝓘(ℝ, E) f := fun p ⟨φ⟩ ↦ φ.mem_criticalPoints
  have hPfin (c : ℝ) : (P ∩ f ⁻¹' Iic c).Finite :=
    (hW.isGeneralizedMorse.finite_criticalPoints_inter_preimage_Iic hW.isProperMap hW.bddBelow
      c).subset (inter_subset_inter_left _ hPc)
  -- The barrier has finitely many terms below each level, and none at a critical value, so a
  -- window around the value at each point misses it.
  have hbfin (c : ℝ) : (range b ∩ Iic c).Finite := by
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hb'.eventually_gt_atTop c)
    refine ((finite_Iio N).image b).subset ?_
    rintro _ ⟨⟨k, rfl⟩, hc⟩
    exact ⟨k, not_le.1 fun hk ↦ (hN k hk).not_ge hc, rfl⟩
  have hwin (p : M) (hp : p ∈ P) :
      ∃ w > 0, w ≤ ε / 2 ∧ ∀ k, b k ∉ Ioo (f p - w) (f p + w) := by
    obtain ⟨δ, hδ, hδs⟩ := Metric.isOpen_iff.1 (hbfin (f p + 1)).isClosed.isOpen_compl (f p)
      fun h ↦ by
        obtain ⟨k, hk⟩ := h.1
        exact isRegularValue_iff_notMem_image_criticalPoints.1 (hbf k) ⟨p, hPc hp, hk.symm⟩
    have h₁ := min_le_left (min δ 1) (ε / 2)
    have h₂ := min_le_left δ 1
    have h₃ := min_le_right δ 1
    refine ⟨min (min δ 1) (ε / 2), lt_min (lt_min hδ one_pos) (half_pos hε), min_le_right _ _,
      fun k hk ↦ hδs ?_ ⟨⟨k, rfl⟩, mem_Iic.2 (by linarith [hk.2])⟩⟩
    rw [mem_ball, Real.dist_eq, abs_sub_lt_iff]
    constructor <;> linarith [hk.1, hk.2]
  choose! w hw hwε hbw using hwin
  -- Pairwise disjoint, locally finite open sets around the points, inside `U` and the windows.
  have hlf : LocallyFinite fun i : P ↦ ({(i : M)} : Set M) := by
    intro x
    refine ⟨f ⁻¹' Iio (f x + 1), (isOpen_Iio.preimage hfc).mem_nhds (by simp),
      ((hPfin (f x + 1)).preimage Subtype.val_injective.injOn).subset ?_⟩
    rintro i ⟨y, hy, hyx⟩
    rw [mem_singleton_iff] at hy
    subst hy
    exact ⟨i.property, (mem_Iio.1 hyx).le⟩
  obtain ⟨O, hOo, hOp, hOd, -, hOlf⟩ := hlf.exists_isOpen_superset_pairwise_disjoint
    (fun _ ↦ isClosed_singleton)
    (fun i j hij ↦ disjoint_singleton.2 (Subtype.coe_injective.ne hij)) isClosed_empty
    (fun _ ↦ disjoint_empty _)
  set V : P → Set M := fun i ↦ U ∩ f ⁻¹' Ioo (f i - w i) (f i + w i) ∩ O i
  have hVo (i : P) : IsOpen (V i) := (hU.inter (isOpen_Ioo.preimage hfc)).inter (hOo i)
  have hpV (i : P) : (i : M) ∈ V i :=
    ⟨⟨hPU _ i.property, by simpa using hw i i.property⟩, hOp i rfl⟩
  have hVd : Pairwise fun i j ↦ Disjoint (V i) (V j) := fun i j hij ↦
    (hOd hij).mono inter_subset_right inter_subset_right
  have hVlf : LocallyFinite V := hOlf.subset fun i ↦ inter_subset_right
  -- Near each point, the integral curves of `X` stay in its open set for a unit of time.
  have hflow (i : P) : ∀ᶠ y in 𝓝 (i : M), ∀ γ : ℝ → M, IsMIntegralCurve γ X → γ 0 = y →
      ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ V i :=
    eventually_forall_mem_of_eq_zero (hW.contMDiff_field.of_le (by simp))
      (hW.isGradientLike.eq_zero_iff.2 (hPc i.property)) ((hVo i).mem_nhds (hpV i))
      isCompact_Icc
  -- Remove each point.
  have hloc (i : P) := hW.exists_isWeinsteinHomotopy_notMem_criticalPoints_of_birthDeathChart
    i.property.some (isOpen_interior.inter (hVo i))
    ⟨mem_interior_iff_mem_nhds.2 (hflow i), hpV i⟩ (hw i i.property)
  choose K hK hKV hpK Xi Fi hi hXi0 hFi0 hXi hFi hFiK hcrit hcrit1 hreg using hloc
  have hKV' (i : P) : K i ⊆ V i := (hKV i).trans inter_subset_right
  have hFlt (i : P) (t : unitInterval) (x : M) : |Fi i t x - f x| < ε := by
    by_cases hx : x ∈ K i
    · have h1 := hFiK i t ⟨x, hx, rfl⟩
      have h2 := (hKV' i hx).1.2
      simp only [mem_preimage, mem_Ioo] at h1 h2
      rw [abs_sub_lt_iff]
      constructor <;> linarith [hwε i i.property]
    · rw [hFi i t x hx, sub_self, abs_zero]
      exact hε
  obtain ⟨Xt, Ft, hH, hon, hoff, hbreg⟩ := hW.exists_isWeinsteinHomotopy_of_locallyFinite
    (U := V) hVo hVd hK (hVlf.subset hKV')
    (fun i γ hγ h0 t ht ↦ interior_subset (hKV i h0).1 γ hγ rfl t ht) hi hXi hFi
    (fun i t x ↦ (hFlt i t x).le) hb hb' hbf
    (fun i k t ↦ hreg i (b k) (hbf k) (hbw i i.property k) t)
  -- Where the glued family agrees with a local one, and where with `f`.
  have hKcl : IsClosed (⋃ i, K i) :=
    (hVlf.subset hKV').isClosed_iUnion fun i ↦ (hK i).isClosed
  have hFV (i : P) (t : unitInterval) {x : M} (hx : x ∈ K i) : Ft t =ᶠ[𝓝 x] Fi i t := by
    filter_upwards [(hVo i).mem_nhds (hKV' i hx)] with y hy
    by_cases hyK : y ∈ K i
    · exact (hon i t y hyK).2
    · rw [(hoff t y fun h ↦ ?_).2, hFi i t y hyK]
      obtain ⟨j, hj⟩ := mem_iUnion.1 h
      have hji : j ≠ i := fun hji ↦ hyK (hji ▸ hj)
      exact Set.disjoint_left.1 (hVd hji) (hKV' j hj) hy
  have hFf (t : unitInterval) {x : M} (hx : x ∉ ⋃ i, K i) : Ft t =ᶠ[𝓝 x] f := by
    filter_upwards [hKcl.isOpen_compl.mem_nhds hx] with y hy using (hoff t y hy).2
  have hUK {x : M} (hx : x ∉ U) : x ∉ ⋃ i, K i := fun h ↦ by
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    exact hx (hKV' i hi).1.1
  refine ⟨Xt, Ft, hH, ?_, ?_, fun t x hx ↦ hoff t x (hUK hx), fun t x ↦ ?_, hbreg,
    fun t x hx ↦ ?_, ?_⟩
  · funext x
    by_cases hx : x ∈ ⋃ i, K i
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      rw [(hon i 0 x hi).1, hXi0 i]
    · exact (hoff 0 x hx).1
  · funext x
    by_cases hx : x ∈ ⋃ i, K i
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      rw [(hon i 0 x hi).2, hFi0 i]
    · exact (hoff 0 x hx).2
  · by_cases hx : x ∈ ⋃ i, K i
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      rw [(hon i t x hi).2]
      exact hFlt i t x
    · rw [(hoff t x hx).2, sub_self, abs_zero]
      exact hε
  · by_cases hxK : x ∈ ⋃ i, K i
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hxK
      rw [hcrit i t x hi ((hFV i t hi).mem_criticalPoints_iff.1 hx)]
      exact hPc i.property
    · exact (hFf t hxK).mem_criticalPoints_iff.1 hx
  · refine isMorseOn_univ.1 (isMorseOn_iff_criticalPoints.2
      ⟨(hH.isWeinsteinStructure 1).isGeneralizedMorse.contMDiff.contMDiffOn, fun x _ hx ↦ ?_⟩)
    by_cases hxK : x ∈ ⋃ i, K i
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hxK
      exact (hcrit1 i x hi ((hFV i 1 hi).mem_criticalPoints_iff.1 hx)).elim
    · have hxf := (hFf 1 hxK).mem_criticalPoints_iff.1 hx
      rcases hW.isGeneralizedMorse.isManifoldNondegenerateCriticalPoint_or_nonempty hxf with
        hnd | hbd
      · exact hnd.congr_of_eventuallyEq (hFf 1 hxK).symm
      · exact (hxK (mem_iUnion.2 ⟨⟨x, hbd⟩, interior_subset (hpK ⟨x, hbd⟩)⟩)).elim

end IsWeinsteinStructure

end SymplecticGeometry

end
