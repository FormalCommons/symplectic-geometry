/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.MFDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Geometry.Manifold.Complex.Stein.Basic
public import TauCeti.Geometry.Manifold.Morse.Basic
public import TauCeti.Geometry.Manifold.Morse.CriticalPoints
import SymplecticGeometry.Analysis.Complex.CauchyEstimate
import SymplecticGeometry.Geometry.Manifold.Complex.MorsePersistence
import SymplecticGeometry.Geometry.Manifold.Complex.MorsePerturbation
import SymplecticGeometry.Geometry.Manifold.MFDeriv.RestrictScalars
import SymplecticGeometry.Geometry.Manifold.Morse.FixedCriticalPoints
import TauCeti.Geometry.Manifold.Complex.Analytic
import TauCeti.Geometry.Manifold.Complex.Stein.Interpolation
import TauCeti.Geometry.Manifold.Immersion.Family
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Holomorphic approximation with Morse real part on a Stein manifold

Let `M` be a Stein manifold modelled on a finite-dimensional complex normed space `E`. This file
shows that every holomorphic function `f : M → ℂ` can be approximated, on finitely many compact
sets `C k` lying in the sources of charts `e k`, in value and in first derivative read in these
charts, by a holomorphic `g : M → ℂ` whose real part is a Morse function on `⋃ k, C k`: every
critical point of `x ↦ Re (g x)` there is nondegenerate. Moreover `g` can be chosen to take
distinct values at these critical points.

The proof has three steps.

1. `TauCeti.IsSteinManifold.exists_finset_isCompact_forall_injective_mfderiv`: a compact set `K`
   is covered by finitely many compact pieces `P x`, each with `n = dim_ℂ E` global holomorphic
   functions whose differentials are jointly injective on `P x`. At every point, a global
   holomorphic map `M → E` has injective differential (the definition of
   `TauCeti.IsSteinManifold`); its coordinates in a basis are such functions, the injectivity
   persists nearby (`ContMDiffAt.eventually_injective_mfderiv_of_injective`), and compact
   neighbourhoods of finitely many points cover `K`.
2. Piece by piece, add `∑ i, a i * h i` with `a` small, taken from the dense set of coefficients
   for which the critical points of the real part on the new piece are nondegenerate
   (`SymplecticGeometry.dense_setOf_isManifoldNondegenerateCriticalPoint_re_add_sum_mul`, a Sard
   argument). Each change is small enough on a compact set, in sup norm, to keep the earlier
   pieces nondegenerate
   (`MDifferentiableOn.exists_isCompact_forall_isManifoldNondegenerateCriticalPoint_re`) and to
   keep the total change below a tolerance `η` on a compact neighbourhood of the `C k` in each
   chart; Cauchy's estimate (`IsCompact.exists_norm_fderiv_le_mul`) turns this into the bound on
   the derivatives.
3. Distinct values (`SymplecticGeometry.exists_mdifferentiable_near_isMorseOn_injOn`). The
   critical points of the real part `φ` of the approximant `g₀` of step 2 in `K = ⋃ k, C k`
   are nondegenerate, hence finitely many
   (`TauCeti.finite_criticalPoints_inter_of_forall_isManifoldNondegenerateCriticalPoint`).
   Tau Ceti's interpolation on Stein manifolds
   (`TauCeti.IsSteinManifold.exists_mdifferentiable_forall_mvfderiv_eq`) gives a holomorphic
   `h` with distinct values and vanishing derivative at them, so that they stay critical points
   of the real part `φ + t ψ` of `g₀ + t h` for every real `t`. For `t` small, no other
   critical point appears in `K`, and these stay nondegenerate
   (`TauCeti.eventually_forall_mem_criticalPoints_add_smul_imp_mem`). The values
   `g₀ p + t h p` at two of these points agree for at most one `t`, so a small `t ≠ 0` separates
   them all.

The first step starts as Tau Ceti's proof of the private `exists_coordinate_family`
(`TauCeti/Geometry/Manifold/Complex/Stein/Exhaustion.lean`) does, with a compact set in place of an
exhaustion. The last result is the approximation of a holomorphic function by one with
nondegenerate critical points and distinct critical values that Giroux and Pardon use to build
Lefschetz fibrations [GirouxPardon2017, §5], stated on finitely many chart compacta. The proof
uses only the global holomorphic functions of `TauCeti.IsSteinManifold`, with the Sard argument
of [Milnor1963, §6] in each piece.

## Main results

* `TauCeti.IsSteinManifold.exists_finset_isCompact_forall_injective_mfderiv`: holomorphic
  coordinates by global functions on finitely many compact pieces covering a compact set.
* `SymplecticGeometry.exists_mdifferentiable_near_isMorseOn`: holomorphic approximation with
  Morse real part on finitely many chart compacta.
* `SymplecticGeometry.exists_mdifferentiable_near_isMorseOn_injOn`: the same, with `g` injective
  on the critical points of its real part in `⋃ k, C k`.

## References

* [E. Giroux and J. Pardon, *Existence of Lefschetz fibrations on Stein and Weinstein
  domains*][GirouxPardon2017], §5.
* [J. Milnor, *Morse Theory*][Milnor1963], Princeton University Press, 1963.
-/

public section

open Function Metric Set TauCeti
open scoped Manifold Topology

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]

namespace TauCeti.IsSteinManifold

/-- **Global holomorphic coordinates on the pieces of a compact set.** On a Stein manifold
modelled on a finite-dimensional complex normed space `E`, every compact set `K` is covered by
finitely many compact sets `P x`, `x ∈ s`, each with `n = dim_ℂ E` global holomorphic functions
`h x i : M → ℂ` whose differentials `v ↦ (mfderiv (h x i) y v)ᵢ` are jointly injective at every
point `y` of `P x`. -/
theorem exists_finset_isCompact_forall_injective_mfderiv [IsManifold 𝓘(ℂ, E) 1 M]
    [IsSteinManifold 𝓘(ℂ, E) M] {K : Set M} (hK : IsCompact K) :
    ∃ (s : Finset M) (P : M → Set M) (h : M → Fin (Module.finrank ℂ E) → M → ℂ),
      K ⊆ ⋃ x ∈ s, P x ∧ (∀ x, IsCompact (P x)) ∧
        (∀ x i, MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ) (h x i)) ∧
        ∀ x, ∀ y ∈ P x, Injective fun v i ↦ mfderiv 𝓘(ℂ, E) 𝓘(ℂ) (h x i) y v := by
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  choose F hF hFx using exists_mdifferentiable_injective_mfderiv (I := 𝓘(ℂ, E)) (M := M)
  -- The coordinates of `F x` in a basis of `E`.
  set L := (Module.finBasis ℂ E).equivFunL
  let ℓ : Fin (Module.finrank ℂ E) → E →L[ℂ] ℂ := fun i ↦
    (ContinuousLinearMap.proj i).comp L.toContinuousLinearMap
  have hℓ (i : Fin (Module.finrank ℂ E)) (u : E) : ℓ i u = L u i := rfl
  have hU (x : M) : {y | Injective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (F x) y)} ∈ 𝓝 x :=
    ((hF x).contMDiff (n := 1)).contMDiffAt.eventually_injective_mfderiv_of_injective le_rfl
      (hFx x)
  choose P hPx hPU hPc using fun x ↦ local_compact_nhds (hU x)
  obtain ⟨s, -, hKs⟩ := hK.elim_nhds_subcover P fun x _ ↦ hPx x
  refine ⟨s, P, fun x i ↦ ℓ i ∘ F x, hKs, hPc, fun x i ↦ (ℓ i).mdifferentiable.comp (hF x),
    fun x y hy v w hvw ↦ hPU x hy (L.injective (funext fun i ↦ ?_))⟩
  have hv := (ℓ i).mvfderiv_comp_apply (hF x y) v
  have hw := (ℓ i).mvfderiv_comp_apply (hF x y) w
  rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply,
    mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply,
    NormedSpace.fromTangentSpace_apply] at hv hw
  exact (hℓ i _).symm.trans (hv.symm.trans ((congrFun hvw i).trans (hw.trans (hℓ i _))))

end TauCeti.IsSteinManifold

namespace SymplecticGeometry

variable [IsManifold 𝓘(ℂ, E) 1 M]

/-- One step of the approximation: a holomorphic `g` within `η` of `f` on a compact set `D`, with
nondegenerate critical points of its real part on a compact set `Q`, is changed, still within `η`
of `f` on `D`, so that these critical points are nondegenerate on `Q ∪ P` as well, for a compact
`P` with `n` global holomorphic functions whose differentials are jointly injective on `P`. -/
private theorem exists_step [T2Space M] {f g : M → ℂ} {D Q P : Set M} {η : ℝ}
    (hf : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ) f) (hg : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ) g)
    (hD : IsCompact D) (hgD : ∀ x ∈ D, ‖g x - f x‖ < η) (hQ : IsCompact Q)
    (hgQ : ∀ x ∈ Q, x ∈ criticalPoints 𝓘(ℝ, E) (fun y ↦ (g y).re) →
      IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) (fun y ↦ (g y).re) x)
    (hP : IsCompact P) {h : Fin (Module.finrank ℂ E) → M → ℂ}
    (hh : ∀ i, MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ) (h i))
    (hinj : ∀ y ∈ P, Injective fun v i ↦ mfderiv 𝓘(ℂ, E) 𝓘(ℂ) (h i) y v) :
    ∃ g' : M → ℂ, MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ) g' ∧ (∀ x ∈ D, ‖g' x - f x‖ < η) ∧
      ∀ x ∈ Q ∪ P, x ∈ criticalPoints 𝓘(ℝ, E) (fun y ↦ (g' y).re) →
        IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) (fun y ↦ (g' y).re) x := by
  obtain ⟨L, hL, -, δ, hδ, hpert⟩ :=
    hg.mdifferentiableOn.exists_isCompact_forall_isManifoldNondegenerateCriticalPoint_re hQ
      isOpen_univ (subset_univ Q) hgQ
  have hdense := dense_setOf_isManifoldNondegenerateCriticalPoint_re_add_sum_mul
    (Fintype.card_fin _) isOpen_univ hP (subset_univ P) hg.mdifferentiableOn
    (fun i ↦ (hh i).mdifferentiableOn) hinj
  have hfc := hf.continuous
  have hgc := hg.continuous
  have hhc := fun i ↦ (hh i).continuous
  -- Small coefficients change `g` by less than `δ` on `L` and keep it within `η` of `f` on `D`.
  have hsmall : ∀ᶠ a in 𝓝 (0 : Fin (Module.finrank ℂ E) → ℂ),
      (∀ x ∈ L, ‖∑ i, a i * h i x‖ < δ) ∧ ∀ x ∈ D, ‖g x + ∑ i, a i * h i x - f x‖ < η := by
    refine (hL.eventually_forall_of_forall_eventually fun x _ ↦ ?_).and
      (hD.eventually_forall_of_forall_eventually fun x hx ↦ ?_)
    · refine ContinuousAt.eventually_lt (by fun_prop) continuousAt_const ?_
      simpa using hδ
    · refine ContinuousAt.eventually_lt (by fun_prop) continuousAt_const ?_
      simpa using hgD x hx
  obtain ⟨a, haP, haL, haD⟩ := hdense.inter_nhds_nonempty hsmall
  have hsum : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ) fun y ↦ ∑ i, a i * h i y := by
    have := MDifferentiable.sum (t := Finset.univ) (f := fun i y ↦ a i * h i y)
      fun i _ y ↦ (mdifferentiableAt_const (c := a i)).mul (hh i y)
    convert this using 1
    ext y
    simp [Finset.sum_apply]
  refine ⟨fun y ↦ g y + ∑ i, a i * h i y, hg.add hsum, haD, fun x hx ↦ ?_⟩
  rcases hx with hx | hx
  · exact hpert _ (hg.add hsum).mdifferentiableOn (fun y hy ↦ by simpa using haL y hy) x hx
  · exact haP x hx

/-- **Holomorphic approximation with Morse real part on finitely many chart compacta.** Let `M`
be a Stein manifold modelled on a finite-dimensional complex normed space `E`, `f : M → ℂ`
holomorphic, `e k` finitely many holomorphic charts with compact sets `C k ⊆ (e k).source`, and
`ε > 0`. Then there is a holomorphic `g : M → ℂ` with `‖g x - f x‖ < ε` and
`‖fderiv ℂ (g ∘ (e k).symm) (e k x) - fderiv ℂ (f ∘ (e k).symm) (e k x)‖ < ε` for all `k` and
`x ∈ C k`, whose real part is a Morse function on `⋃ k, C k`: smooth there, with only
nondegenerate critical points. -/
theorem exists_mdifferentiable_near_isMorseOn [TauCeti.IsSteinManifold 𝓘(ℂ, E) M]
    {f : M → ℂ} (hf : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ) f) {ι : Type*} [Finite ι]
    {e : ι → OpenPartialHomeomorph M E} (he : ∀ k, e k ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) 1 M)
    {C : ι → Set M} (hC : ∀ k, IsCompact (C k)) (hCe : ∀ k, C k ⊆ (e k).source) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ g : M → ℂ, MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ) g ∧
      (∀ k, ∀ x ∈ C k, ‖g x - f x‖ < ε ∧
        ‖fderiv ℂ (g ∘ (e k).symm) (e k x) - fderiv ℂ (f ∘ (e k).symm) (e k x)‖ < ε) ∧
      IsMorseOn 𝓘(ℝ, E) (fun x ↦ (g x).re) (⋃ k, C k) := by
  classical
  have := Fintype.ofFinite ι
  have := IsSteinManifold.t2Space (I := 𝓘(ℂ, E)) (M := M)
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  have : IsManifold 𝓘(ℝ, E) 1 M :=
    IsManifold.restrictScalars_of_ne_zero 1 one_ne_zero ‹IsManifold 𝓘(ℂ, E) 1 M›
  -- A compact neighbourhood `cthickening (r k) (e k '' C k)` of each `C k`, read in its chart.
  have hK (k : ι) : IsCompact (e k '' C k) :=
    (hC k).image_of_continuousOn ((e k).continuousOn.mono (hCe k))
  choose r hr hrK using fun k ↦ (hK k).exists_cthickening_subset_open (e k).open_target
    ((image_mono (hCe k)).trans (e k).image_source_eq_target.subset)
  -- Cauchy's estimate on `e k '' C k`, from a bound on `thickening (r k) (e k '' C k)`.
  choose B hB0 hB using fun k ↦ (hK k).exists_norm_fderiv_le_mul (F := ℂ) isOpen_thickening
    (self_subset_thickening (hr k) _)
  set D := (⋃ k, C k) ∪ ⋃ k, (e k).symm '' cthickening (r k) (e k '' C k)
  have hD : IsCompact D := (isCompact_iUnion hC).union (isCompact_iUnion fun k ↦
    (hK k).cthickening.image_of_continuousOn ((e k).continuousOn_symm.mono (hrK k)))
  -- The tolerance on `D`.
  set η := ε / (1 + ∑ k, B k)
  have hBs : 0 ≤ ∑ k, B k := Finset.sum_nonneg fun k _ ↦ hB0 k
  have hη : 0 < η := div_pos hε (by linarith)
  have hηε : η ≤ ε := div_le_self hε.le (by linarith)
  have hBη (k : ι) : B k * η < ε := by
    have hle : B k ≤ ∑ k, B k := Finset.single_le_sum (fun k _ ↦ hB0 k) (Finset.mem_univ k)
    calc B k * η ≤ (∑ k, B k) * η := mul_le_mul_of_nonneg_right hle hη.le
      _ < (1 + ∑ k, B k) * η := by nlinarith
      _ = ε := by rw [mul_div_cancel₀ _ (by linarith)]
  -- The pieces of step 1, and the induction over them.
  obtain ⟨s, P, h, hCP, hPc, hh, hinj⟩ :=
    IsSteinManifold.exists_finset_isCompact_forall_injective_mfderiv (E := E)
      (isCompact_iUnion hC)
  have key (t : Finset M) : ∃ g : M → ℂ, MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ) g ∧
      (∀ x ∈ D, ‖g x - f x‖ < η) ∧ ∀ x ∈ ⋃ y ∈ t, P y,
        x ∈ criticalPoints 𝓘(ℝ, E) (fun y ↦ (g y).re) →
          IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) (fun y ↦ (g y).re) x := by
    induction t using Finset.induction_on with
    | empty => exact ⟨f, hf, fun x _ ↦ by simpa using hη, by simp⟩
    | insert y t _ ih =>
      obtain ⟨g, hg, hgD, hgQ⟩ := ih
      obtain ⟨g', hg', hg'D, hg'Q⟩ := exists_step hf hg hD hgD
        (t.isCompact_biUnion fun x _ ↦ hPc x) hgQ (hPc y) (hh y) (hinj y)
      refine ⟨g', hg', hg'D, fun x hx ↦ hg'Q x ?_⟩
      rw [Finset.set_biUnion_insert] at hx
      exact hx.symm
  obtain ⟨g, hg, hgD, hgP⟩ := key s
  refine ⟨g, hg, fun k x hx ↦ ⟨(hgD x (Or.inl (mem_iUnion_of_mem k hx))).trans_le hηε, ?_⟩,
    isMorseOn_iff_criticalPoints.2 ⟨?_, fun x hx ↦ hgP x (hCP hx)⟩⟩
  · -- The derivative of the change, read in `e k`, is bounded by Cauchy's estimate.
    have hdiff (φ : M → ℂ) (hφ : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ) φ) :
        DifferentiableOn ℂ (φ ∘ (e k).symm) (e k).target := fun z hz ↦
      (mdifferentiableAt_iff_differentiableAt.1
        ((hφ _).comp z (mdifferentiableAt_symm_of_mem_maximalAtlas (he k) hz)))
        |>.differentiableWithinAt
    have hz : e k x ∈ (e k).target := (e k).map_source (hCe k hx)
    have hdx (φ : M → ℂ) (hφ : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ) φ) :
        DifferentiableAt ℂ (φ ∘ (e k).symm) (e k x) :=
      (hdiff φ hφ).differentiableAt ((e k).open_target.mem_nhds hz)
    rw [← fderiv_sub (hdx g hg) (hdx f hf)]
    refine (hB k (g ∘ (e k).symm - f ∘ (e k).symm) η ?_ (fun z hz ↦ ?_) (e k x)
      (mem_image_of_mem _ hx)).trans_lt (hBη k)
    · exact ((hdiff g hg).sub (hdiff f hf)).mono
        (thickening_subset_cthickening _ _ |>.trans (hrK k))
    · exact (hgD _ (Or.inr (mem_iUnion_of_mem k
        (mem_image_of_mem _ (thickening_subset_cthickening _ _ hz))))).le
  · -- The real part of a holomorphic function is smooth.
    exact (Complex.reCLM.contMDiff.comp hg.contMDiff_real).contMDiffOn

/-- The derivative of a holomorphic function, read in a holomorphic chart `e`, is continuous at
every point of the source of `e`. -/
theorem _root_.MDifferentiable.continuousAt_fderiv_comp_symm {φ : M → ℂ}
    (hφ : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ) φ)
    {e : OpenPartialHomeomorph M E} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) 1 M) {x : M}
    (hx : x ∈ e.source) :
    ContinuousAt (fun y ↦ fderiv ℂ (φ ∘ e.symm) (e y)) x := by
  have hd : ContDiffOn ℂ 1 (φ ∘ e.symm) e.target :=
    contMDiffOn_iff_contDiffOn.1 ((hφ.contMDiff (n := 1)).comp_contMDiffOn
      (contMDiffOn_symm_of_mem_maximalAtlas he))
  exact ((hd.continuousOn_fderiv_of_isOpen e.open_target le_rfl).continuousAt
    (e.open_target.mem_nhds (e.map_source hx))).comp (e.continuousAt hx)

/-- **Holomorphic approximation with Morse real part and distinct critical values.** Let `M` be a
Stein manifold modelled on a finite-dimensional complex normed space `E`, `f : M → ℂ`
holomorphic, `e k` finitely many holomorphic charts with compact sets `C k ⊆ (e k).source`, and
`ε > 0`. Then there is a holomorphic `g : M → ℂ` with `‖g x - f x‖ < ε` and
`‖fderiv ℂ (g ∘ (e k).symm) (e k x) - fderiv ℂ (f ∘ (e k).symm) (e k x)‖ < ε` for all `k` and
`x ∈ C k`, whose real part is a Morse function on `⋃ k, C k`, and which takes distinct values at
the critical points of its real part in `⋃ k, C k`. -/
theorem exists_mdifferentiable_near_isMorseOn_injOn [TauCeti.IsSteinManifold 𝓘(ℂ, E) M]
    {f : M → ℂ} (hf : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ) f) {ι : Type*} [Finite ι]
    {e : ι → OpenPartialHomeomorph M E} (he : ∀ k, e k ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) 1 M)
    {C : ι → Set M} (hC : ∀ k, IsCompact (C k)) (hCe : ∀ k, C k ⊆ (e k).source) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ g : M → ℂ, MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ) g ∧
      (∀ k, ∀ x ∈ C k, ‖g x - f x‖ < ε ∧
        ‖fderiv ℂ (g ∘ (e k).symm) (e k x) - fderiv ℂ (f ∘ (e k).symm) (e k x)‖ < ε) ∧
      IsMorseOn 𝓘(ℝ, E) (fun x ↦ (g x).re) (⋃ k, C k) ∧
      InjOn g (criticalPoints 𝓘(ℝ, E) (fun x ↦ (g x).re) ∩ ⋃ k, C k) := by
  classical
  have := Fintype.ofFinite ι
  have := IsSteinManifold.t2Space (I := 𝓘(ℂ, E)) (M := M)
  have : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  have : IsManifold 𝓘(ℝ, E) 2 M :=
    IsManifold.restrictScalars_of_ne_zero 2 one_ne_zero ‹IsManifold 𝓘(ℂ, E) 1 M›
  have : IsManifold 𝓘(ℝ, E) 1 M :=
    IsManifold.restrictScalars_of_ne_zero 1 one_ne_zero ‹IsManifold 𝓘(ℂ, E) 1 M›
  obtain ⟨g₀, hg₀, hclose, hmorse⟩ := exists_mdifferentiable_near_isMorseOn hf he hC hCe hε
  set K := ⋃ k, C k
  have hK : IsCompact K := isCompact_iUnion hC
  -- The real part `φ` of `g₀`, and its finitely many critical points in `K`.
  set φ : M → ℝ := fun x ↦ (g₀ x).re
  have hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 φ := Complex.reCLM.contMDiff.comp hg₀.contMDiff_real
  set S := criticalPoints 𝓘(ℝ, E) φ ∩ K
  have hS : S.Finite :=
    finite_criticalPoints_inter_of_forall_isManifoldNondegenerateCriticalPoint
      (hφ.of_le one_le_two) hK fun x hx ↦
        hmorse.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints hx.2 hx.1
  have := hS.to_subtype
  -- A holomorphic `h` with distinct values and vanishing derivative at the points of `S`.
  obtain ⟨h, hh, hhS⟩ := IsSteinManifold.exists_mdifferentiable_forall_mvfderiv_eq
    (I := 𝓘(ℂ, E)) (x := ((↑) : S → M)) Subtype.val_injective
    (fun i ↦ ((Finite.equivFin S i : ℕ) : ℂ)) (fun _ ↦ 0)
  have hhinj : ∀ p ∈ S, ∀ q ∈ S, h p = h q → p = q := by
    intro p hp q hq hpq
    rw [(hhS ⟨p, hp⟩).1, (hhS ⟨q, hq⟩).1, Nat.cast_inj, Fin.val_inj,
      (Finite.equivFin S).injective.eq_iff] at hpq
    exact congrArg Subtype.val hpq
  set ψ : M → ℝ := fun x ↦ (h x).re
  have hψ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 ψ := Complex.reCLM.contMDiff.comp hh.contMDiff_real
  -- For small `t`, the critical points of `φ + t • ψ` in `K` are those of `S`, nondegenerate.
  have hcritK := eventually_forall_mem_criticalPoints_add_smul_imp_mem hφ hψ hK
    (fun x hx hxc ↦ hmorse.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints hx hxc)
    fun x hx hxc ↦ mem_criticalPoints_iff_mfderiv_eq_zero.2 ((hh x).mfderiv_re_eq_zero_iff.2
      (mvfderiv_eq_zero_iff.1 (hhS ⟨x, hxc, hx⟩).2))
  -- For small `t`, `g₀ + t h` is still close to `f`.
  have hnear : ∀ᶠ t : ℝ in 𝓝 0, ∀ k, ∀ x ∈ C k, ‖g₀ x - f x‖ + |t| * ‖h x‖ < ε ∧
      ‖fderiv ℂ (g₀ ∘ (e k).symm) (e k x) - fderiv ℂ (f ∘ (e k).symm) (e k x)‖ +
        |t| * ‖fderiv ℂ (h ∘ (e k).symm) (e k x)‖ < ε := by
    refine Filter.eventually_all.2 fun k ↦ (hC k).eventually_forall_of_forall_eventually
      (P := fun (t : ℝ) (x : M) ↦ ‖g₀ x - f x‖ + |t| * ‖h x‖ < ε ∧
        ‖fderiv ℂ (g₀ ∘ (e k).symm) (e k x) - fderiv ℂ (f ∘ (e k).symm) (e k x)‖ +
          |t| * ‖fderiv ℂ (h ∘ (e k).symm) (e k x)‖ < ε) fun x hx ↦ ?_
    have hxe := hCe k hx
    have hc := (hg₀.continuousAt_fderiv_comp_symm (he k) hxe).sub
      (hf.continuousAt_fderiv_comp_symm (he k) hxe)
    have hch := hh.continuousAt_fderiv_comp_symm (he k) hxe
    have habs : ContinuousAt (fun q : ℝ × M ↦ |q.1|) (0, x) :=
      continuous_abs.continuousAt.comp continuousAt_fst
    refine (ContinuousAt.eventually_lt ?_ continuousAt_const
      (by simpa using (hclose k x hx).1)).and
      (ContinuousAt.eventually_lt ?_ continuousAt_const (by simpa using (hclose k x hx).2))
    · exact ((hg₀.continuous.sub hf.continuous).norm.continuousAt.comp continuousAt_snd).add
        (habs.mul (hh.continuous.norm.continuousAt.comp continuousAt_snd))
    · exact (hc.norm.comp continuousAt_snd).add (habs.mul (hch.norm.comp continuousAt_snd))
  -- For `t ≠ 0` small, the values `g₀ p + t h p`, `p ∈ S`, are distinct.
  have hdist : ∀ᶠ t : ℝ in 𝓝[≠] 0, ∀ p ∈ S, ∀ q ∈ S, p ≠ q →
      g₀ p + (t : ℂ) * h p ≠ g₀ q + (t : ℂ) * h q := by
    refine (hS.eventually_all).2 fun p hp ↦ (hS.eventually_all).2 fun q hq ↦ ?_
    by_cases hpq : p = q
    · exact Filter.Eventually.of_forall fun _ h ↦ absurd hpq h
    have hd : h p - h q ≠ 0 := sub_ne_zero.2 fun h' ↦ hpq (hhinj p hp q hq h')
    by_cases hc : g₀ p - g₀ q = 0
    · filter_upwards [self_mem_nhdsWithin] with t ht _ heq
      refine hd ?_
      have : (t : ℂ) * (h p - h q) = 0 := by linear_combination heq - hc
      exact (mul_eq_zero.1 this).resolve_left (by exact_mod_cast ht)
    · have hcont : ContinuousAt (fun t : ℝ ↦ g₀ p - g₀ q + (t : ℂ) * (h p - h q)) 0 := by fun_prop
      filter_upwards [(hcont.eventually_ne (by simpa using hc)).filter_mono nhdsWithin_le_nhds]
        with t ht _ heq
      exact ht (by linear_combination heq)
  obtain ⟨t, hcritt, hneart, hdistt⟩ :=
    ((hcritK.filter_mono nhdsWithin_le_nhds).and
      ((hnear.filter_mono nhdsWithin_le_nhds).and hdist)).exists
  -- The approximant `g = g₀ + t h`.
  set g : M → ℂ := fun x ↦ g₀ x + (t : ℂ) * h x
  have hg : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ) g := fun x ↦
    (hg₀ x).add ((mdifferentiableAt_const (c := (t : ℂ))).mul (hh x))
  have hgre : (fun x ↦ (g x).re) = φ + t • ψ := funext fun x ↦ by simp [g, φ, ψ]
  -- The critical points of the real part of `g` in `K` are the points of `S`, nondegenerate.
  have hcritK : ∀ x ∈ K, x ∈ criticalPoints 𝓘(ℝ, E) (fun x ↦ (g x).re) →
      x ∈ S ∧ IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) (fun x ↦ (g x).re) x := by
    intro x hx hxc
    rw [hgre] at hxc ⊢
    exact ⟨⟨(hcritt x hx hxc).1, hx⟩, (hcritt x hx hxc).2⟩
  refine ⟨g, hg, fun k x hx ↦ ?_, isMorseOn_iff_criticalPoints.2
    ⟨(Complex.reCLM.contMDiff.comp hg.contMDiff_real).contMDiffOn,
      fun x hx hxc ↦ (hcritK x hx hxc).2⟩, fun x hx y hy hxy ↦ ?_⟩
  · obtain ⟨h1, h2⟩ := hneart k x hx
    refine ⟨?_, ?_⟩
    · calc ‖g x - f x‖ = ‖(g₀ x - f x) + (t : ℂ) * h x‖ := by congr 1; simp only [g]; ring
        _ ≤ ‖g₀ x - f x‖ + |t| * ‖h x‖ := by
          grw [norm_add_le, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        _ < ε := h1
    have hz : e k x ∈ (e k).target := (e k).map_source (hCe k hx)
    have hdx (φ : M → ℂ) (hφ : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ) φ) :
        DifferentiableAt ℂ (φ ∘ (e k).symm) (e k x) :=
      mdifferentiableAt_iff_differentiableAt.1
        ((hφ _).comp _ (mdifferentiableAt_symm_of_mem_maximalAtlas (he k) hz))
    have hgk : g ∘ (e k).symm = fun z ↦ (g₀ ∘ (e k).symm) z + (t : ℂ) * (h ∘ (e k).symm) z :=
      rfl
    rw [hgk, fderiv_fun_add (hdx g₀ hg₀) ((hdx h hh).const_mul _), fderiv_const_mul (hdx h hh),
      add_sub_right_comm]
    grw [norm_add_le, norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact h2
  · by_contra hne
    exact hdistt x (hcritK x hx.2 hx.1).1 y (hcritK y hy.2 hy.1).1 hne hxy

end SymplecticGeometry

end
