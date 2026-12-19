/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Mathlib.LinearAlgebra.QuadraticForm.Signature
public import TauCeti.Geometry.Manifold.Morse.Basic
public import TauCeti.Geometry.Manifold.Morse.CriticalPoints
public import TauCeti.Geometry.Manifold.Morse.Index
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import SymplecticGeometry.Analysis.Calculus.Morse.QuadraticModel
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Chart
import SymplecticGeometry.Geometry.Manifold.Morse.Hessian
import SymplecticGeometry.Geometry.Manifold.Morse.LinearFieldChange
import SymplecticGeometry.Geometry.Manifold.Morse.LinearGradientLike
import SymplecticGeometry.Geometry.Manifold.Morse.QuadraticChain
import SymplecticGeometry.LinearAlgebra.QuadraticForm.DefiniteSplitting
import SymplecticGeometry.Topology.OpenPartialHomeomorph.EventuallyEq
import TauCeti.Analysis.Calculus.FDeriv.QuadraticMap
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# Making a function a prescribed quadratic form near a nondegenerate critical point

Let `p` be a nondegenerate critical point of a smooth `f : M → ℝ` on a σ-compact Hausdorff
boundaryless manifold modelled on a finite-dimensional `E`, let `e` be a chart of the maximal atlas
at `p`, and let `Q` be a nondegenerate quadratic form on `E` whose negative index is the Morse
index of `f` at `p`. Then `f` can be changed inside any neighbourhood of `p` into a smooth function
equal to `y ↦ f p + Q (e y - e p)` near `p`, without new critical points. The point `p` stays a
nondegenerate critical point, with the same Morse index.

A function equal near `p` to `y ↦ a + Q (e y - e p)` has, in `e`, the second derivative
`fderiv ℝ Q` at `e p`. If `Q` is nondegenerate, `p` is a nondegenerate critical point of it of
Morse index `sigNeg Q`
(`SymplecticGeometry.isManifoldNondegenerateCriticalPoint_of_eventuallyEq_quadraticForm`,
`SymplecticGeometry.manifoldMorseIndex_eq_sigNeg_of_eventuallyEq_quadraticForm`).

## Main results

* `TauCeti.IsManifoldNondegenerateCriticalPoint.exists_isCompact_eventuallyEq_quadraticForm`: the
  change of function.
* `exists_isCompact_eventuallyEq_quadraticForm_and_manifoldMorseIndex_eq`, in the same namespace:
  the same, with `p` a nondegenerate critical point of the new function of the same Morse index.

## Implementation notes

Let `P₀ z = B z z / 2`, where `B` is the second derivative of `f ∘ e.symm` at `e p`; it is
nondegenerate with negative index the Morse index. Join `P₀` to `Q` by the chain of
`SymplecticGeometry.exists_gradientLike_chain_of_sigNeg_eq`. A first change makes `f` equal to
`y ↦ f p + P₀ (e y - e p)` near `p`, with the linear field of a splitting adapted to `P₀`
(`SymplecticGeometry.exists_pos_mul_le_fderiv_apply_projection_sub_projection_pair`); each link of
the chain then moves the function from one quadratic model to the next, with the linear field of
the link. Each step is the change of
`TauCeti.IsManifoldNondegenerateCriticalPoint.exists_isCompact_eventuallyEq_of_mul_le_apply`
(`Morse/LinearFieldChange.lean`), made inside the interior of the compact set of the steps
before, so that all changes stay in the first one.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Proposition 9.23, used at each step
-/

public section

open Set Filter
open scoped ContDiff Manifold Topology
open TauCeti SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

namespace SymplecticGeometry

section Model

variable {e : OpenPartialHomeomorph M E} {g : M → ℝ} {p : M} {Q : QuadraticForm ℝ E} {a : ℝ}

/-- For a chart `e` of the maximal atlas, the function `y ↦ a + Q (e y - z₀)` is smooth on the
source of `e`. -/
theorem contMDiffOn_const_add_quadraticForm_sub {n : WithTop ℕ∞}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) n M) (Q : QuadraticForm ℝ E) (a : ℝ) (z₀ : E) :
    ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) n (fun y ↦ a + Q (e y - z₀)) e.source :=
  (contDiff_const.add (Q.contDiff.comp (contDiff_id.sub contDiff_const))).contMDiff.comp_contMDiffOn
    (contMDiffOn_of_mem_maximalAtlas he)

omit [ChartedSpace E M] in
/-- In a chart `e`, the second derivative at `e p` of a function equal near `p` to
`y ↦ a + Q (e y - e p)` is the derivative of `Q`. -/
theorem fderiv_fderiv_comp_symm_apply_of_eventuallyEq_quadraticForm (hpe : p ∈ e.source)
    (hg : g =ᶠ[𝓝 p] fun y ↦ a + Q (e y - e p)) (v : E) :
    fderiv ℝ (fderiv ℝ (g ∘ e.symm)) (e p) v = fderiv ℝ Q v := by
  have hg' := e.comp_symm_eventuallyEq_of_eventuallyEq_comp (h := fun z ↦ a + Q (z - e p)) hpe hg
  rw [hg'.fderiv.fderiv_eq,
    Q.fderiv_fderiv_const_add_comp_sub_apply]

/-- For a chart `e` of the `C¹` maximal atlas at `p`, a function equal near `p` to
`y ↦ a + Q (e y - e p)` has a critical point at `p`. -/
theorem mem_criticalPoints_of_eventuallyEq_quadraticForm
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M) (hpe : p ∈ e.source)
    (hg : g =ᶠ[𝓝 p] fun y ↦ a + Q (e y - e p)) :
    p ∈ criticalPoints 𝓘(ℝ, E) g :=
  mem_criticalPoints.2 ((mvfderiv_modelWithCornersSelf_eq_zero_iff_fderiv_comp_symm_eq_zero he
    hpe).2 ((e.comp_symm_eventuallyEq_of_eventuallyEq_comp (h := fun z ↦ a + Q (z - e p)) hpe
      hg).fderiv_eq.trans (Q.fderiv_const_add_comp_sub_self a (e p))))

/-- If `Q` is nondegenerate, then for a chart `e` of the `C²` maximal atlas at `p`, a function
equal near `p` to `y ↦ a + Q (e y - e p)` has a nondegenerate critical point at `p`. -/
theorem isManifoldNondegenerateCriticalPoint_of_eventuallyEq_quadraticForm
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 2 M) (hpe : p ∈ e.source)
    (hQ : (QuadraticMap.associated Q).Nondegenerate)
    (hg : g =ᶠ[𝓝 p] fun y ↦ a + Q (e y - e p)) :
    IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) g p :=
  (isManifoldNondegenerateCriticalPoint_modelWithCornersSelf_iff_of_mem_maximalAtlas he hpe).2
    ((Q.isNondegenerateCriticalPoint_const_add_comp_sub hQ a (e p)).congr_of_eventuallyEq
      (e.comp_symm_eventuallyEq_of_eventuallyEq_comp (h := fun z ↦ a + Q (z - e p)) hpe
        hg).symm)

/-- For a chart `e` of the `C²` maximal atlas at `p`, the Morse index at `p` of a function equal
near `p` to `y ↦ a + Q (e y - e p)` is the negative index of `Q`. -/
theorem manifoldMorseIndex_eq_sigNeg_of_eventuallyEq_quadraticForm
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 2 M) (hpe : p ∈ e.source)
    (hg : g =ᶠ[𝓝 p] fun y ↦ a + Q (e y - e p)) :
    manifoldMorseIndex 𝓘(ℝ, E) g p = sigNeg Q := by
  have he₁ := IsManifold.maximalAtlas_subset_of_le (m := 1) (by simp) he
  rw [manifoldMorseIndex_modelWithCornersSelf_eq_morseIndex_of_mem_maximalAtlas he hpe
      (((contMDiffOn_const_add_quadraticForm_sub he Q a (e p)).contMDiffAt
        (e.open_source.mem_nhds hpe)).congr_of_eventuallyEq hg)
      (mem_criticalPoints.1 (mem_criticalPoints_of_eventuallyEq_quadraticForm he₁ hpe hg)),
    morseIndex_congr_of_eventuallyEq
      (e.comp_symm_eventuallyEq_of_eventuallyEq_comp (h := fun z ↦ a + Q (z - e p)) hpe hg),
    Q.morseIndex_const_add_comp_sub]

end Model

end SymplecticGeometry

namespace TauCeti

namespace IsManifoldNondegenerateCriticalPoint

variable [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M] {e : OpenPartialHomeomorph M E}
  {p : M}

/-- One step: a function `g` with a nondegenerate critical point at `p`, whose second derivative
in `e` at `e p` is the derivative of `P`, is changed near `p` into `y ↦ g p + P' (e y - e p)`,
given one linear field gradient-like for `P` and for `P'`. -/
private theorem exists_isCompact_eventuallyEq_quadraticForm_of_mul_le {g : M → ℝ}
    (hp : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) g p) (hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ g)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M) (hpe : p ∈ e.source)
    {P P' : QuadraticForm ℝ E}
    (hgP : ∀ z, fderiv ℝ (fderiv ℝ (g ∘ e.symm)) (e p) z = fderiv ℝ P z)
    {A : E →L[ℝ] E} {c : ℝ} (hc : 0 < c)
    (hA : ∀ z, c * (‖A z‖ ^ 2 + ‖fderiv ℝ P z‖ ^ 2) ≤ fderiv ℝ P z (A z))
    (hA' : ∀ z, c * (‖A z‖ ^ 2 + ‖fderiv ℝ P' z‖ ^ 2) ≤ fderiv ℝ P' z (A z))
    {U : Set M} (hU : U ∈ 𝓝 p) :
    ∃ K : Set M, IsCompact K ∧ K ⊆ U ∩ e.source ∧ p ∈ interior K ∧
      ∃ g' : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ g' ∧ (∀ x ∉ K, g' x = g x) ∧
        g' =ᶠ[𝓝 p] (fun y ↦ g p + P' (e y - e p)) ∧
        ∀ x ∈ K, x ∈ criticalPoints 𝓘(ℝ, E) g' → x = p := by
  have hmod : (fun y ↦ g p + P' (e y - e p)) =ᶠ[𝓝 p] fun y ↦ g p + P' (e y - e p) :=
    EventuallyEq.rfl
  refine hp.exists_isCompact_eventuallyEq_of_mul_le_apply hg he hpe
    (contMDiffOn_const_add_quadraticForm_sub he P' (g p) (e p)) (by simp)
    (mem_criticalPoints_of_eventuallyEq_quadraticForm
      (IsManifold.maximalAtlas_subset_of_le (by simp) he) hpe hmod) (A := A) hc (fun z ↦ ?_)
    (fun z ↦ ?_) hU
  · rw [hgP]
    exact hA z
  · rw [fderiv_fderiv_comp_symm_apply_of_eventuallyEq_quadraticForm hpe hmod]
    exact hA' z

/-- **Making a function a prescribed quadratic form near a nondegenerate critical point.** On a
σ-compact Hausdorff manifold modelled on a finite-dimensional `E`, let `p` be a nondegenerate
critical point of a smooth `f`, let `e` be a chart of the maximal atlas at `p`, and let `Q` be a
quadratic form on `E` with nondegenerate associated bilinear form and with negative index the
Morse index of `f` at `p`. Then for every neighbourhood `U` of `p` there are a compact
`K ⊆ U ∩ e.source`, with `p` in its interior, and a smooth `g : M → ℝ` equal to `f` outside `K`
and to `y ↦ f p + Q (e y - e p)` near `p`, with no critical point in `K` other than `p`. -/
theorem exists_isCompact_eventuallyEq_quadraticForm {f : M → ℝ}
    (hp : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M) (hpe : p ∈ e.source)
    {Q : QuadraticForm ℝ E} (hQ : (QuadraticMap.associated Q).Nondegenerate)
    (hQp : sigNeg Q = manifoldMorseIndex 𝓘(ℝ, E) f p) {U : Set M} (hU : U ∈ 𝓝 p) :
    ∃ K : Set M, IsCompact K ∧ K ⊆ U ∩ e.source ∧ p ∈ interior K ∧
      ∃ g : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ g ∧ (∀ x ∉ K, g x = f x) ∧
        g =ᶠ[𝓝 p] (fun y ↦ f p + Q (e y - e p)) ∧
        ∀ x ∈ K, x ∈ criticalPoints 𝓘(ℝ, E) g → x = p := by
  have he₂ := IsManifold.maximalAtlas_subset_of_le (m := 2) (by simp) he
  have hpc := (isManifoldNondegenerateCriticalPoint_modelWithCornersSelf_iff_of_mem_maximalAtlas
    he₂ hpe).1 hp
  -- The quadratic part `P₀` of `f` in `e`, whose derivative is the second derivative `B` of `f`.
  set P₀ : QuadraticForm ℝ E := (2⁻¹ : ℝ) • hessianQuadraticForm (f ∘ e.symm) (e p)
  have hB (z : E) : fderiv ℝ (fderiv ℝ (f ∘ e.symm)) (e p) z = fderiv ℝ P₀ z := by
    ext w
    have hsymm := hpc.contDiffAt.isSymmSndFDerivAt (by simp) w z
    rw [P₀.fderiv_apply, QuadraticMap.polar]
    simp [P₀, hessianQuadraticForm_apply, hsymm]
    ring
  have hP₀ : (QuadraticMap.associated P₀).Nondegenerate := by
    refine QuadraticMap.nondegenerate_associated_iff.2
      (QuadraticMap.nondegenerate_iff_radical_eq_bot.2 ?_)
    rw [QuadraticMap.radical_eq_ker_polarBilin, LinearMap.ker_eq_bot']
    refine fun v hv ↦ hpc.separatingLeft v fun w ↦ ?_
    simpa [← P₀.fderiv_apply, ← hB] using LinearMap.congr_fun hv w
  have hsig : sigNeg P₀ = sigNeg Q := by
    rw [hQp, QuadraticForm.sigNeg_smul_of_pos _ (by norm_num), ← morseIndex_def,
      manifoldMorseIndex_modelWithCornersSelf_eq_morseIndex_of_mem_maximalAtlas he₂ hpe
        hp.contMDiffAt (TauCeti.mem_criticalPoints.1 hp.mem_criticalPoints)]
  obtain ⟨m, P, hP0, hPm, hPnd, hPA⟩ := exists_gradientLike_chain_of_sigNeg_eq hP₀ hQ hsig
  -- A linear field gradient-like for `P₀`, for the first step.
  obtain ⟨U₀, W₀, h₀, hU₀, hW₀, -⟩ := QuadraticForm.exists_isCompl_posDef_negDef hP₀
  obtain ⟨c₀, hc₀, hA₀⟩ := exists_pos_mul_le_fderiv_apply_projection_sub_projection_pair h₀ hU₀
    hW₀ hU₀ hW₀
  -- Each function of the chain is reached inside every neighbourhood of `p`.
  have key (j : ℕ) (hj : j ≤ m) (V : Set M) (hV : V ∈ 𝓝 p) :
      ∃ K : Set M, IsCompact K ∧ K ⊆ V ∩ e.source ∧ p ∈ interior K ∧
        ∃ g : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ g ∧ (∀ x ∉ K, g x = f x) ∧
          g =ᶠ[𝓝 p] (fun y ↦ f p + P j (e y - e p)) ∧
          ∀ x ∈ K, x ∈ criticalPoints 𝓘(ℝ, E) g → x = p := by
    induction j generalizing V with
    | zero =>
      rw [hP0]
      exact exists_isCompact_eventuallyEq_quadraticForm_of_mul_le hp hf he hpe hB hc₀
        (fun z ↦ (hA₀ z).1) (fun z ↦ (hA₀ z).2) hV
    | succ j ih =>
      obtain ⟨K, hK, hKV, hpK, g, hg, hgK, hgP, hgc⟩ := ih (by omega) V hV
      obtain ⟨A, c, hc, hA⟩ := hPA j (by omega)
      have hgp : g p = f p := by simpa using hgP.self_of_nhds
      obtain ⟨K', hK', hK'K, -, g', hg', hg'K', hg'P, hg'c⟩ :=
        exists_isCompact_eventuallyEq_quadraticForm_of_mul_le
          (isManifoldNondegenerateCriticalPoint_of_eventuallyEq_quadraticForm he₂ hpe
            (hPnd j (by omega)) hgP) hg he hpe
          (fderiv_fderiv_comp_symm_apply_of_eventuallyEq_quadraticForm hpe hgP) hc
          (fun z ↦ (hA z).1) (fun z ↦ (hA z).2) (isOpen_interior.mem_nhds hpK)
      rw [hgp] at hg'P
      refine ⟨K, hK, hKV, hpK, g', hg', fun x hx ↦ ?_, hg'P, fun x hx hxc ↦ ?_⟩
      · rw [hg'K' x fun h ↦ hx (interior_subset (hK'K h).1), hgK x hx]
      · by_cases hxK' : x ∈ K'
        · exact hg'c x hxK' hxc
        · have heq : g' =ᶠ[𝓝 x] g :=
            eventually_of_mem (hK'.isClosed.isOpen_compl.mem_nhds hxK') fun y hy ↦ hg'K' y hy
          exact hgc x hx (heq.mem_criticalPoints_iff.1 hxc)
  exact hPm ▸ key m le_rfl U hU

/-- **Making a function a prescribed quadratic form near a nondegenerate critical point**, with
the Morse index. Under the hypotheses of `exists_isCompact_eventuallyEq_quadraticForm`, the new
function `g` can moreover be taken with `p` a nondegenerate critical point of the same Morse index
as for `f`. -/
theorem exists_isCompact_eventuallyEq_quadraticForm_and_manifoldMorseIndex_eq {f : M → ℝ}
    (hp : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M) (hpe : p ∈ e.source)
    {Q : QuadraticForm ℝ E} (hQ : (QuadraticMap.associated Q).Nondegenerate)
    (hQp : sigNeg Q = manifoldMorseIndex 𝓘(ℝ, E) f p) {U : Set M} (hU : U ∈ 𝓝 p) :
    ∃ K : Set M, IsCompact K ∧ K ⊆ U ∩ e.source ∧ p ∈ interior K ∧
      ∃ g : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ g ∧ (∀ x ∉ K, g x = f x) ∧
        g =ᶠ[𝓝 p] (fun y ↦ f p + Q (e y - e p)) ∧
        (∀ x ∈ K, x ∈ criticalPoints 𝓘(ℝ, E) g → x = p) ∧
        IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) g p ∧
        manifoldMorseIndex 𝓘(ℝ, E) g p = manifoldMorseIndex 𝓘(ℝ, E) f p := by
  have he₂ := IsManifold.maximalAtlas_subset_of_le (m := 2) (by simp) he
  obtain ⟨K, hK, hKU, hpK, g, hg, hgK, hgQ, hgc⟩ :=
    hp.exists_isCompact_eventuallyEq_quadraticForm hf he hpe hQ hQp hU
  exact ⟨K, hK, hKU, hpK, g, hg, hgK, hgQ, hgc,
    isManifoldNondegenerateCriticalPoint_of_eventuallyEq_quadraticForm he₂ hpe hQ hgQ,
    (manifoldMorseIndex_eq_sigNeg_of_eventuallyEq_quadraticForm he₂ hpe hgQ).trans hQp⟩

end IsManifoldNondegenerateCriticalPoint

end TauCeti

end
