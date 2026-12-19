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
public import TauCeti.Geometry.Manifold.Morse.Lemma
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

/-!
# Making a function a prescribed quadratic form near a nondegenerate critical point

Let `p` be a nondegenerate critical point of a smooth `f : M → ℝ` on a σ-compact Hausdorff
boundaryless manifold modelled on a finite-dimensional `E`, let `e` be a chart of the maximal atlas
at `p`, and let `Q` be a nondegenerate quadratic form on `E` whose negative index is the Morse
index of `f` at `p`. Then `f` can be changed inside any neighbourhood of `p` into a smooth function
equal to `y ↦ f p + Q (e y - e p)` near `p`, without new critical points. The point `p` stays a
nondegenerate critical point, with the same Morse index.

Repeating this at finitely many critical points of a Morse function in turn, each change made away
from the other critical points, gives a Morse function with the same critical points that is a
prescribed quadratic form in a prescribed chart near each of them; on a compact manifold, near all
of them.

A function equal near `p` to `y ↦ a + Q (e y - e p)` has, in `e`, the second derivative
`fderiv ℝ Q` at `e p`. If `Q` is nondegenerate, `p` is a nondegenerate critical point of it of
Morse index `sigNeg Q`
(`TauCeti.isManifoldNondegenerateCriticalPoint_of_eventuallyEq_quadraticForm`,
`TauCeti.manifoldMorseIndex_eq_sigNeg_of_eventuallyEq_quadraticForm`).

## Main results

* `TauCeti.IsManifoldNondegenerateCriticalPoint.exists_isCompact_eventuallyEq_quadraticForm`: the
  change of function.
* `exists_isCompact_eventuallyEq_quadraticForm_and_manifoldMorseIndex_eq`, in the same namespace:
  the same, with `p` a nondegenerate critical point of the new function of the same Morse index.
* `TauCeti.IsMorse.exists_isMorse_eventuallyEq_quadraticForm`: a Morse function made a prescribed
  quadratic form near each point of a finite set of its critical points.
* `TauCeti.IsMorse.exists_isMorse_forall_eventuallyEq_quadraticForm`: on a compact manifold, near
  every critical point.
* `TauCeti.exists_morseChart_of_eventuallyEq_sum_weight_mul_sq`: a function that is a diagonal
  quadratic form with weights `±1` in a chart near a point has a Morse chart there.

## Implementation notes

Let `P₀` be half the Hessian quadratic form of `f ∘ e.symm` at `e p`, so `P₀ z = B z z / 2`,
where `B` is the second derivative of `f ∘ e.symm` at `e p`. Its derivative is `B`, it is
nondegenerate, and its negative index is the Morse index
(`TauCeti.fderiv_inv_two_smul_hessianQuadraticForm_apply`,
`TauCeti.IsNondegenerateCriticalPoint.associated_inv_two_smul_hessianQuadraticForm_nondegenerate`,
`TauCeti.sigNeg_inv_two_smul_hessianQuadraticForm`). Join `P₀` to `Q` by the
chain of `SymplecticGeometry.exists_gradientLike_chain_of_sigNeg_eq`. A first change makes
`f` equal to `y ↦ f p + P₀ (e y - e p)` near `p`, with the linear field of a splitting adapted
to `P₀` (`SymplecticGeometry.exists_pos_mul_le_fderiv_apply_projection_sub_projection_pair`);
each link of the chain then moves the function from one quadratic model to the next, with the
linear field of the link. Each step is the change of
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

namespace QuadraticForm

omit [FiniteDimensional ℝ E] in
/-- The negative index of the quadratic form `z ↦ Σᵢ (wᵢ / 2) (L z)ᵢ²`, for linear coordinates
`L : E ≃ (ι → ℝ)`, is the number of negative weights `wᵢ`. -/
theorem sigNeg_weightedSumSquares_inv_two_mul_comp {ι : Type*} [Fintype ι] (w : ι → ℝ)
    (L : E ≃ₗ[ℝ] (ι → ℝ)) :
    sigNeg ((QuadraticMap.weightedSumSquares ℝ fun i ↦ (2 : ℝ)⁻¹ * w i).comp L.toLinearMap) =
      {i | w i < 0}.ncard := by
  rw [sigNeg_of_equiv_weightedSumSquares
    ⟨(QuadraticMap.isometryEquivOfCompLinearEquiv _ L).symm⟩]
  congr 1
  ext i
  simp [mul_neg_iff, show ¬(2 : ℝ) < 0 by norm_num]

end QuadraticForm

namespace TauCeti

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

/-- **A Morse chart from a diagonal quadratic model.** Let `e` be a chart of the maximal atlas with
`e p = 0`, `L : E ≃ (Fin n → ℝ)` linear coordinates and `w` weights in `{-1, 1}`. A function equal
near `p` to `y ↦ g p + (1/2) Σᵢ wᵢ (L (e y))ᵢ²` has a Morse chart at `p` with the coordinates `L`
and the weights `w`, whose chart agrees with `e` on a source contained in that of `e`. -/
theorem exists_morseChart_of_eventuallyEq_sum_weight_mul_sq [IsManifold 𝓘(ℝ, E) ∞ M]
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M) (hpe : p ∈ e.source) (hep : e p = 0)
    (L : E ≃ₗ[ℝ] (Fin (Module.finrank ℝ E) → ℝ)) {w : Fin (Module.finrank ℝ E) → ℝ}
    (hw : ∀ i, w i = -1 ∨ w i = 1)
    (hg : g =ᶠ[𝓝 p] fun y ↦ g p + (2 : ℝ)⁻¹ * ∑ i, w i * L (e y) i ^ 2) :
    ∃ φ : MorseChart E g p, φ.toChart.source ⊆ e.source ∧ ⇑φ.toChart = e ∧ φ.coord = L ∧
      φ.weight = w := by
  -- The model as the quadratic form `z ↦ Σᵢ (wᵢ / 2) (L z)ᵢ²`, to read off the Morse index.
  set P := (QuadraticMap.weightedSumSquares ℝ fun i ↦ (2 : ℝ)⁻¹ * w i).comp L.toLinearMap
  have hgP : g =ᶠ[𝓝 p] fun y ↦ g p + P (e y - e p) := by
    filter_upwards [hg] with y hy
    simp [hy, hep, P, QuadraticMap.weightedSumSquares_apply, Finset.mul_sum, mul_assoc, sq]
  obtain ⟨s, hgs, hs, hps⟩ := eventually_nhds_iff.1 hg
  have hsrc : (e.restr s).source = e.source ∩ s := e.restr_source' s hs
  refine ⟨{ toChart := e.restr s
            mem_maximalAtlas := restr_mem_maximalAtlas _ he hs
            mem_source := hsrc ▸ ⟨hpe, hps⟩
            apply_self := hep
            coord := L
            weight := w
            eq_quadratic := fun y hy ↦ hgs y (hsrc ▸ hy).2
            weight_eq_neg_one_or_eq_one := hw
            ncard_weight_neg := by
              rw [← QuadraticForm.sigNeg_weightedSumSquares_inv_two_mul_comp w L,
                manifoldMorseIndex_eq_sigNeg_of_eventuallyEq_quadraticForm
                (IsManifold.maximalAtlas_subset_of_le (by simp) he) hpe hgP] },
    hsrc ▸ inter_subset_left, e.restr_coe s, rfl, rfl⟩

end Model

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
  -- The quadratic part `P₀` of `f` in `e`, half its Hessian quadratic form, whose derivative is
  -- the second derivative of `f` in `e`.
  have hP₀ := hpc.associated_inv_two_smul_hessianQuadraticForm_nondegenerate
  have hB (z : E) := (fderiv_inv_two_smul_hessianQuadraticForm_apply hpc.contDiffAt z).symm
  have hsig := sigNeg_inv_two_smul_hessianQuadraticForm (f := f ∘ e.symm) (x := e p)
  rw [← manifoldMorseIndex_modelWithCornersSelf_eq_morseIndex_of_mem_maximalAtlas he₂ hpe
    hp.contMDiffAt (TauCeti.mem_criticalPoints.1 hp.mem_criticalPoints), ← hQp] at hsig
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

namespace IsMorse

variable [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] {f : M → ℝ}

/-- One step of `exists_isMorse_eventuallyEq_quadraticForm`: a Morse function `g` is changed near
one of its critical points `p` into `y ↦ g p + Q (e y - e p)`, into a Morse function with the same
critical points, equal to `g` at `p` and near every other critical point. -/
private theorem exists_isMorse_eventuallyEq_quadraticForm_of_mem [SigmaCompactSpace M]
    {g : M → ℝ} (hg : IsMorse 𝓘(ℝ, E) g) {p : M} (hp : p ∈ criticalPoints 𝓘(ℝ, E) g)
    {e : OpenPartialHomeomorph M E} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M)
    (hpe : p ∈ e.source) {Q : QuadraticForm ℝ E} (hQ : (QuadraticMap.associated Q).Nondegenerate)
    (hQp : sigNeg Q = manifoldMorseIndex 𝓘(ℝ, E) g p) :
    ∃ g' : M → ℝ, IsMorse 𝓘(ℝ, E) g' ∧ criticalPoints 𝓘(ℝ, E) g' = criticalPoints 𝓘(ℝ, E) g ∧
      g' p = g p ∧ (∀ x ∈ criticalPoints 𝓘(ℝ, E) g, x ≠ p → g' =ᶠ[𝓝 x] g) ∧
      g' =ᶠ[𝓝 p] (fun y ↦ g p + Q (e y - e p)) := by
  have he₂ := IsManifold.maximalAtlas_subset_of_le (m := 2) (by simp) he
  have hpnd := hg.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints hp
  -- Make the change away from the other critical points of `g`.
  have hU : {y | y = p ∨ y ∉ criticalPoints 𝓘(ℝ, E) g} ∈ 𝓝 p := by
    filter_upwards [eventually_nhdsWithin_iff.1 hpnd.eventually_notMem_criticalPoints] with y hy
    by_cases hyp : y = p
    exacts [Or.inl hyp, Or.inr (hy hyp)]
  obtain ⟨K, hK, hKU, -, g', hg', hg'K, hg'Q, hg'c⟩ :=
    hpnd.exists_isCompact_eventuallyEq_quadraticForm hg.contMDiff he hpe hQ hQp hU
  have hout (x : M) (hx : x ∉ K) : g' =ᶠ[𝓝 x] g :=
    eventually_of_mem (hK.isClosed.isOpen_compl.mem_nhds hx) hg'K
  have hpg' : p ∈ criticalPoints 𝓘(ℝ, E) g' := mem_criticalPoints_of_eventuallyEq_quadraticForm
    (IsManifold.maximalAtlas_subset_of_le (by simp) he) hpe hg'Q
  -- In `K`, the only critical point of `g` is `p`.
  have hKc (x : M) (hxK : x ∈ K) (hx : x ∈ criticalPoints 𝓘(ℝ, E) g) : x = p :=
    (hKU hxK).1.resolve_right (not_not.2 hx)
  have hcrit : criticalPoints 𝓘(ℝ, E) g' = criticalPoints 𝓘(ℝ, E) g := by
    ext x
    by_cases hxK : x ∈ K
    · exact ⟨fun hx ↦ hg'c x hxK hx ▸ hp, fun hx ↦ hKc x hxK hx ▸ hpg'⟩
    · exact (hout x hxK).mem_criticalPoints_iff
  refine ⟨g', isMorseOn_univ.1 (isMorseOn_iff_criticalPoints.2 ⟨hg'.contMDiffOn, fun x _ hx ↦ ?_⟩),
    hcrit, by simpa using hg'Q.self_of_nhds, fun x hx hxp ↦ hout x fun hxK ↦ hxp (hKc x hxK hx),
    hg'Q⟩
  by_cases hxK : x ∈ K
  · rw [hg'c x hxK hx]
    exact isManifoldNondegenerateCriticalPoint_of_eventuallyEq_quadraticForm he₂ hpe hQ hg'Q
  · exact (hg.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints
      ((hout x hxK).mem_criticalPoints_iff.1 hx)).congr_of_eventuallyEq (hout x hxK).symm

/-- **Making a Morse function a prescribed quadratic form near finitely many critical points.** On
a σ-compact Hausdorff manifold modelled on a finite-dimensional `E`, let `f` be a Morse function
and `S` a finite set of critical points of `f`. For each `x ∈ S`, let `e x` be a chart of the
maximal atlas at `x`, and `Q x` a quadratic form on `E` with nondegenerate associated bilinear form
and with negative index the Morse index of `f` at `x`. Then there is a Morse function `g` with the
same critical points as `f` and the same values at them, equal to `f` near every critical point
outside `S`, and to `y ↦ f x + Q x (e x y - e x x)` near every `x ∈ S`. -/
theorem exists_isMorse_eventuallyEq_quadraticForm [SigmaCompactSpace M] (hf : IsMorse 𝓘(ℝ, E) f)
    (S : Finset M) (hS : ∀ x ∈ S, x ∈ criticalPoints 𝓘(ℝ, E) f)
    (e : M → OpenPartialHomeomorph M E) (he : ∀ x ∈ S, e x ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M)
    (hxe : ∀ x ∈ S, x ∈ (e x).source) (Q : M → QuadraticForm ℝ E)
    (hQ : ∀ x ∈ S, (QuadraticMap.associated (Q x)).Nondegenerate)
    (hQf : ∀ x ∈ S, sigNeg (Q x) = manifoldMorseIndex 𝓘(ℝ, E) f x) :
    ∃ g : M → ℝ, IsMorse 𝓘(ℝ, E) g ∧ criticalPoints 𝓘(ℝ, E) g = criticalPoints 𝓘(ℝ, E) f ∧
      (∀ x ∈ criticalPoints 𝓘(ℝ, E) f, g x = f x) ∧
      (∀ x ∈ criticalPoints 𝓘(ℝ, E) f, x ∉ S → g =ᶠ[𝓝 x] f) ∧
      ∀ x ∈ S, g =ᶠ[𝓝 x] (fun y ↦ f x + Q x (e x y - e x x)) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨f, hf, rfl, fun _ _ ↦ rfl, fun _ _ _ ↦ EventuallyEq.rfl, by simp⟩
  | insert p S hpS ih =>
    simp only [Finset.mem_insert, forall_eq_or_imp] at hS he hxe hQ hQf
    obtain ⟨g, hg, hgc, hgv, hgf, hgQ⟩ := ih hS.2 he.2 hxe.2 hQ.2 hQf.2
    have hgp := hgf p hS.1 hpS
    obtain ⟨g', hg', hg'c, hg'p, hg'g, hg'Q⟩ :=
      exists_isMorse_eventuallyEq_quadraticForm_of_mem hg (hgc ▸ hS.1) he.1 hxe.1 hQ.1
        (hQf.1.trans (manifoldMorseIndex_congr_of_eventuallyEq hgp.symm))
    have hgp' : g p = f p := hgp.self_of_nhds
    have hne (x : M) (hx : x ∈ S) : x ≠ p := fun h ↦ hpS (h ▸ hx)
    refine ⟨g', hg', hg'c.trans hgc, fun x hx ↦ ?_, fun x hx hxS ↦ ?_, ?_⟩
    · by_cases hxp : x = p
      · rw [hxp, hg'p, hgp']
      · rw [(hg'g x (hgc ▸ hx) hxp).self_of_nhds, hgv x hx]
    · simp only [Finset.mem_insert, not_or] at hxS
      exact (hg'g x (hgc ▸ hx) hxS.1).trans (hgf x hx hxS.2)
    · simp only [Finset.mem_insert, forall_eq_or_imp]
      refine ⟨hgp' ▸ hg'Q, fun x hx ↦ ?_⟩
      exact (hg'g x (hgc ▸ hS.2 x hx) (hne x hx)).trans (hgQ x hx)

/-- **Making a Morse function on a compact manifold a prescribed quadratic form near every critical
point.** On a compact Hausdorff manifold modelled on a finite-dimensional `E`, let `f` be a Morse
function. For each critical point `x`, let `e x` be a chart of the maximal atlas at `x`, and `Q x`
a quadratic form on `E` with nondegenerate associated bilinear form and with negative index the
Morse index of `f` at `x`. Then there is a Morse function `g` with the same critical points as `f`
and the same values at them, equal to `y ↦ f x + Q x (e x y - e x x)` near every critical point
`x`. -/
theorem exists_isMorse_forall_eventuallyEq_quadraticForm [CompactSpace M]
    (hf : IsMorse 𝓘(ℝ, E) f) (e : M → OpenPartialHomeomorph M E)
    (he : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f, e x ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M)
    (hxe : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f, x ∈ (e x).source) (Q : M → QuadraticForm ℝ E)
    (hQ : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f, (QuadraticMap.associated (Q x)).Nondegenerate)
    (hQf : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f, sigNeg (Q x) = manifoldMorseIndex 𝓘(ℝ, E) f x) :
    ∃ g : M → ℝ, IsMorse 𝓘(ℝ, E) g ∧ criticalPoints 𝓘(ℝ, E) g = criticalPoints 𝓘(ℝ, E) f ∧
      (∀ x ∈ criticalPoints 𝓘(ℝ, E) f, g x = f x) ∧
      ∀ x ∈ criticalPoints 𝓘(ℝ, E) f, g =ᶠ[𝓝 x] (fun y ↦ f x + Q x (e x y - e x x)) := by
  have hfin : (criticalPoints 𝓘(ℝ, E) f).Finite := by
    simpa using hf.finite_criticalPoints_inter isCompact_univ
  obtain ⟨g, hg, hgc, hgv, -, hgQ⟩ := hf.exists_isMorse_eventuallyEq_quadraticForm hfin.toFinset
    (by simp) e (by simpa using he) (by simpa using hxe) Q (by simpa using hQ)
    (by simpa using hQf)
  exact ⟨g, hg, hgc, hgv, by simpa using hgQ⟩

end IsMorse

end TauCeti

end
