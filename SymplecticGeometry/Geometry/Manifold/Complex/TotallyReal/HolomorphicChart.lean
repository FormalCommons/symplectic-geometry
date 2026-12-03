/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.MFDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import TauCeti.Analysis.Calculus.ApproximatesLinearOn.Basic
import TauCeti.Geometry.Manifold.Complex.Analytic
import TauCeti.Geometry.Manifold.Complex.InverseFunction
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars

/-!
# A holomorphic chart near a compact set of real points

Let `M` be a complex manifold modelled on `𝓘(ℂ, E)`, with `E` of complex dimension `n`, and let
`φ : (ι → ℝ) → M` with `ι` of cardinality `n`. A holomorphic map `G : M → ι → ℂ` whose composite
with `φ` is close in `C¹` to the inclusion `x ↦ (x i : ℂ)ᵢ` of the real points is, near the image
of a compact set, injective with bijective complex differential: it is a holomorphic chart there.

## Main results

* `ContinuousLinearMap.norm_piMap_le`: for the sup norms, the operator norm of a product map is
  at most a common bound on the norms of its components.
* `ContinuousLinearMap.surjective_of_norm_restrictScalars_comp_sub_lt`: a complex-linear map
  `D : E → ι → ℂ` is surjective once, composed with some real-linear `T : (ι → ℝ) → E`, it is
  within `1 / 2` of the inclusion of the real points.
* `MDifferentiableOn.exists_pos_injOn_of_near`: given `K` compact inside the interior of `K'`,
  there is `ε > 0` such that every `G` holomorphic near `φ '' K'` with `G ∘ φ` within `ε` in `C¹`
  of the inclusion on `K'` is injective with bijective differential on an open neighbourhood of
  `φ '' K`.

The differential is bijective at the points of `φ '' K` since the complex-linear extension of
the derivative of `G ∘ φ` is within `1` of the identity, hence invertible. `G ∘ φ` is injective
on `K`: two points far apart have far apart images, and on small balls Tau Ceti's
`Convex.injOn_and_injective_of_norm_hasFDerivWithin_sub_le`, applied with the real part as left
inverse, makes it injective. Tau Ceti's holomorphic inverse function theorem
`MDifferentiableOn.isLocalDiffeomorphAt_of_bijective_mfderiv` and
`Set.InjOn.exists_isOpen_superset_isLocalDiffeomorphOn` then give the neighbourhood.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  proof of Theorem 5.53.
-/

public section

open Set Metric Function
open scoped Manifold Topology

namespace ContinuousLinearMap

/-- For finitely many continuous linear maps `T i`, the operator norm of their product map
`piMap T` on the product spaces with the sup norms is at most any common bound `C ≥ 0` on the
operator norms of the `T i`. -/
theorem norm_piMap_le {𝕜 ι : Type*} [NontriviallyNormedField 𝕜] [Fintype ι] {E F : ι → Type*}
    [∀ i, SeminormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
    [∀ i, SeminormedAddCommGroup (F i)] [∀ i, NormedSpace 𝕜 (F i)]
    {T : ∀ i, E i →L[𝕜] F i} {C : ℝ} (hC : 0 ≤ C) (hT : ∀ i, ‖T i‖ ≤ C) : ‖piMap T‖ ≤ C :=
  opNorm_le_bound _ hC fun x ↦ (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦
    ((T i).le_opNorm (x i)).trans (mul_le_mul (hT i) (norm_le_pi_norm x i) (norm_nonneg _) hC)

variable {ι : Type*} [Fintype ι] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A complex-linear map `D : E → ι → ℂ` is surjective if, for some real-linear
`T : (ι → ℝ) → E`, the composite `D ∘ T` is within `1 / 2` in operator norm of the inclusion
`x ↦ (x i : ℂ)ᵢ` of the real points. -/
theorem surjective_of_norm_restrictScalars_comp_sub_lt {D : E →L[ℂ] ι → ℂ}
    {T : (ι → ℝ) →L[ℝ] E}
    (h : ‖(D.restrictScalars ℝ).comp T - piMap fun _ : ι ↦ Complex.ofRealCLM‖ < 1 / 2) :
    Surjective D := by
  set A : (ι → ℝ) →L[ℝ] ι → ℂ := piMap fun _ : ι ↦ Complex.ofRealCLM
  set S := (D.restrictScalars ℝ).comp T
  let R : (ι → ℂ) →L[ℝ] ι → ℝ := piMap fun _ : ι ↦ Complex.reCLM
  let J : (ι → ℂ) →L[ℝ] ι → ℝ := piMap fun _ : ι ↦ Complex.imCLM
  have hR : ‖R‖ ≤ 1 := norm_piMap_le zero_le_one fun _ ↦ Complex.reCLM_norm.le
  have hJ : ‖J‖ ≤ 1 := norm_piMap_le zero_le_one fun _ ↦ Complex.imCLM_norm.le
  -- the complex-linear extension `Q` of `S`, which is within `1` of the identity
  let Q : (ι → ℂ) →L[ℝ] ι → ℂ := S.comp R + Complex.I • S.comp J
  have hQ : ‖1 - Q‖ < 1 := by
    have hid : (1 : (ι → ℂ) →L[ℝ] ι → ℂ) = A.comp R + Complex.I • A.comp J := by
      ext z i
      simp [A, R, J, mul_comm Complex.I, Complex.re_add_im]
    have : 1 - Q = (A - S).comp R + Complex.I • (A - S).comp J := by
      rw [hid]
      simp only [Q, sub_comp]
      module
    rw [this]
    calc ‖(A - S).comp R + Complex.I • (A - S).comp J‖
        ≤ ‖A - S‖ * ‖R‖ + ‖A - S‖ * ‖J‖ := by
          refine (norm_add_le _ _).trans (add_le_add (opNorm_comp_le _ _) ?_)
          rw [norm_smul, Complex.norm_I, one_mul]
          exact opNorm_comp_le _ _
      _ ≤ ‖A - S‖ * 1 + ‖A - S‖ * 1 := by gcongr
      _ < 1 := by rw [norm_sub_rev]; linarith
  have hQs : Surjective Q := by
    obtain ⟨u, hu⟩ : IsUnit Q := sub_sub_self 1 Q ▸ (Units.oneSub (1 - Q) hQ).isUnit
    intro z
    refine ⟨(u⁻¹ : Units _).val z, ?_⟩
    rw [← hu, ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, Units.mul_inv,
      one_apply_eq_self]
  intro z
  obtain ⟨w, rfl⟩ := hQs z
  exact ⟨T (R w) + Complex.I • T (J w), by simp [Q, S]⟩

end ContinuousLinearMap

variable {ι : Type*} [Fintype ι]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) 1 M]

/-- **A holomorphic chart near a compact set of real points.** Let `M` be a complex manifold of
dimension `Fintype.card ι`, `φ : (ι → ℝ) → M` differentiable on `K'`, and `K` a compact set
inside the interior of `K'`. There is `ε > 0` with the following property. Let `G : M → ι → ℂ`
be holomorphic on an open set `V` containing `φ '' K'`, such that at every point `x` of `K'` the
value of `G ∘ φ` is within `ε` of `(x i : ℂ)ᵢ` and its real derivative is within `ε` of the
inclusion of the real points. Then `G` is injective, with bijective complex differential, on an
open set `V'` with `φ '' K ⊆ V' ⊆ V`. -/
theorem MDifferentiableOn.exists_pos_injOn_of_near (hcard : Fintype.card ι = Module.finrank ℂ E)
    {φ : (ι → ℝ) → M} {K K' : Set (ι → ℝ)} (hφ : MDifferentiableOn 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E) φ K')
    (hK : IsCompact K) (hKK' : K ⊆ interior K') :
    ∃ ε > (0 : ℝ), ∀ (G : M → ι → ℂ) (V : Set M), IsOpen V → φ '' K' ⊆ V →
      MDifferentiableOn 𝓘(ℂ, E) 𝓘(ℂ, ι → ℂ) G V →
      (∀ x ∈ K', ‖G (φ x) - (fun i ↦ (x i : ℂ))‖ < ε ∧
        ‖fderiv ℝ (G ∘ φ) x - ContinuousLinearMap.piMap fun _ : ι ↦ Complex.ofRealCLM‖ < ε) →
      ∃ V', IsOpen V' ∧ φ '' K ⊆ V' ∧ V' ⊆ V ∧ InjOn G V' ∧
        ∀ y ∈ V', Bijective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, ι → ℂ) G y) := by
  have : IsManifold 𝓘(ℝ, E) 1 M := IsManifold.restrictScalars_of_ne_zero 1 one_ne_zero inferInstance
  obtain ⟨δ, hδ, hδK⟩ := hK.exists_thickening_subset_open isOpen_interior hKK'
  refine ⟨min (1 / 2) (δ / 2), by positivity, fun G V hV hφV hG hclose ↦ ?_⟩
  set A : (ι → ℝ) →L[ℝ] ι → ℂ := ContinuousLinearMap.piMap fun _ : ι ↦ Complex.ofRealCLM
  let R : (ι → ℂ) →L[ℝ] ι → ℝ := ContinuousLinearMap.piMap fun _ : ι ↦ Complex.reCLM
  have hRA : LeftInverse R A := fun x ↦ by ext i; simp [R, A]
  have hR : ‖R‖ ≤ 1 := ContinuousLinearMap.norm_piMap_le zero_le_one fun _ ↦ Complex.reCLM_norm.le
  have hφK' (u) (hu : u ∈ interior K') : MDifferentiableAt 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E) φ u :=
    (hφ u (interior_subset hu)).mdifferentiableAt (mem_interior_iff_mem_nhds.1 hu)
  have hGV (u) (hu : u ∈ K') : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, ι → ℂ) G (φ u) :=
    (hG _ (hφV (mem_image_of_mem φ hu))).mdifferentiableAt (hV.mem_nhds (hφV ⟨u, hu, rfl⟩))
  -- the differentials of `G` and `φ`, read in the model spaces
  let D : M → E →L[ℂ] ι → ℂ := fun y ↦
    (NormedSpace.fromTangentSpace (G y)).toContinuousLinearMap.comp
      ((mfderiv 𝓘(ℂ, E) 𝓘(ℂ, ι → ℂ) G y).comp
        (tangentSpaceCastModel 𝓘(ℂ, E) y).symm.toContinuousLinearMap)
  let T : (ι → ℝ) → (ι → ℝ) →L[ℝ] E := fun u ↦
    (tangentSpaceCastModel 𝓘(ℝ, E) (φ u)).toContinuousLinearMap.comp
      ((mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E) φ u).comp
        (NormedSpace.fromTangentSpace u).symm.toContinuousLinearMap)
  -- the chain rule: the real derivative of `G ∘ φ` is the complex differential of `G` after the
  -- derivative of `φ`
  have hchain (u) (hu : u ∈ interior K') :
      HasFDerivAt (G ∘ φ) (((D (φ u)).restrictScalars ℝ).comp (T u)) u := by
    have hG' := hGV u (interior_subset hu)
    have hGR : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ι → ℂ) G (φ u) := by
      simpa only [modelWithCornersSelf_restrictScalars] using hG'.restrictScalars ℝ
    refine (mdifferentiableAt_iff_differentiableAt.1
      (hGR.comp u (hφK' u hu))).hasFDerivAt.congr_fderiv ?_
    ext1 v
    have h := mfderiv_comp_apply u hGR (hφK' u hu) ((NormedSpace.fromTangentSpace u).symm v)
    rw [mfderiv_eq_fderiv] at h
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply, Function.comp_apply] at h
    rw [ContinuousLinearEquiv.symm_apply_eq] at h
    simp only [D, T, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearMap.coe_restrictScalars']
    rw [h]
    -- the two sides differ by the identifications of the tangent spaces with the model spaces
    exact hG'.mfderiv_modelWithCornersSelf_restrictScalars_apply (R := ℝ) _
  -- the complex differential of `G` is bijective at the points of `φ '' K`
  have hbij (x) (hx : x ∈ K) : Bijective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, ι → ℂ) G (φ x)) := by
    have hs : Surjective (D (φ x)) :=
      ContinuousLinearMap.surjective_of_norm_restrictScalars_comp_sub_lt (T := T x) (by
        rw [← (hchain x (hKK' hx)).fderiv]
        exact (hclose x (interior_subset (hKK' hx))).2.trans_le (min_le_left _ _))
    have hb : Bijective (D (φ x)) :=
      ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
        rw [Module.finrank_fintype_fun_eq_card, hcard])).2 hs, hs⟩
    simp only [D, ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe] at hb
    rwa [EquivLike.comp_bijective, EquivLike.bijective_comp] at hb
  -- `G ∘ φ` is injective on `K`
  have hinj : InjOn (G ∘ φ) K := by
    intro x hx y hy hxy
    by_cases hd : dist y x < δ
    · have hball : ball x δ ⊆ interior K' := (ball_subset_thickening hx δ).trans hδK
      refine ((convex_ball x δ).injOn_and_injective_of_norm_hasFDerivWithin_sub_le hRA
        (fun u hu ↦ (hchain u (hball hu)).differentiableAt.hasFDerivAt.hasFDerivWithinAt)
        (fun u hu ↦ ?_)).1 (mem_ball_self hδ) hd hxy
      have := (hclose u (interior_subset (hball hu))).2
      calc ‖R‖ * ‖fderiv ℝ (G ∘ φ) u - A‖ ≤ 1 * (1 / 2) := by
            gcongr
            exact this.le.trans (min_le_left _ _)
        _ = 1 / 2 := one_mul _
    · exfalso
      have hx' := (hclose x (interior_subset (hKK' hx))).1
      have hy' := (hclose y (interior_subset (hKK' hy))).1
      have hAx (z : ι → ℝ) : A z = fun i ↦ (z i : ℂ) := by ext i; simp [A]
      have : dist y x ≤ ‖A y - A x‖ := by
        rw [dist_eq_norm, ← hRA (y - x), map_sub]
        exact (R.le_opNorm _).trans (by simpa using mul_le_mul_of_nonneg_right hR (norm_nonneg _))
      have h2 : ‖A y - A x‖ < δ := by
        have : A y - A x = (G (φ x) - A x) - (G (φ y) - A y) := by
          simp only [comp_apply] at hxy
          rw [hxy]
          abel
        rw [this, hAx, hAx]
        calc _ ≤ ‖G (φ x) - fun i ↦ (x i : ℂ)‖ + ‖G (φ y) - fun i ↦ (y i : ℂ)‖ := norm_sub_le _ _
          _ < δ / 2 + δ / 2 := add_lt_add (hx'.trans_le (min_le_right _ _))
              (hy'.trans_le (min_le_right _ _))
          _ = δ := add_halves δ
      linarith
  have hφKV : φ '' K ⊆ V := (image_mono (hKK'.trans interior_subset)).trans hφV
  obtain ⟨W, hWo, hKW, hinjW, hloc⟩ :=
    Set.InjOn.exists_isOpen_superset_isLocalDiffeomorphOn (n := 1) hinj.image_of_comp
      (hK.image_of_continuousOn fun x hx ↦ (hφK' x (hKK' hx)).continuousAt.continuousWithinAt)
      (by
        rintro _ ⟨x, hx, rfl⟩
        exact hG.isLocalDiffeomorphAt_of_bijective_mfderiv (hV.mem_nhds (hφKV ⟨x, hx, rfl⟩))
          (hbij x hx))
  refine ⟨W ∩ V, hWo.inter hV, subset_inter hKW hφKV, inter_subset_right,
    hinjW.mono inter_subset_left, fun y hy ↦ ?_⟩
  exact (hG.isLocalDiffeomorphAt_iff_bijective_mfderiv (hV.mem_nhds hy.2) one_ne_zero).1
    (hloc ⟨y, hy.1⟩)

end
