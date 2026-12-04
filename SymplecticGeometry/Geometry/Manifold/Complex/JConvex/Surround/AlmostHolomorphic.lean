/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import TauCeti.Analysis.Complex.Wirtinger.Basic
public import TauCeti.Analysis.InnerProductSpace.Euclidean.Complex
public import SymplecticGeometry.Analysis.Complex.TaylorExtension

import Mathlib.Analysis.Calculus.ContDiff.Operations
import SymplecticGeometry.Analysis.Calculus.IteratedFDeriv.ImaginaryCoordinate
import SymplecticGeometry.Analysis.Calculus.FDeriv.Comp
import SymplecticGeometry.Analysis.Complex.Wirtinger.Basic
import SymplecticGeometry.Analysis.Complex.Wirtinger.VanishingOrder
import SymplecticGeometry.Analysis.InnerProductSpace.Euclidean.ComplexExtension
import TauCeti.Analysis.Calculus.InverseFunctionTheorem
import TauCeti.Analysis.Calculus.IteratedFDeriv.SymmetricFinite

/-!
# Maps with small ∂̄ that vanish on the real points

For a finite type `ι'`, write a point `z` of `EuclideanSpace ℂ ι'` as `x + i y`, with `x` and
`y` in `EuclideanSpace ℝ ι'` the two components of Tau Ceti's
`TauCeti.complexEuclideanEquivRealProd ι' z`, and call `z` real when `y = 0`. This file shows
that a map whose conjugate Wirtinger derivative is `O(‖y‖ ^ N)` and which vanishes at the real
points vanishes there to order `N + 1`, and builds from the truncated Taylor extensions of
`SymplecticGeometry.Analysis.Complex.TaylorExtension` the local changes of coordinates that make
a smooth map almost holomorphic along the real points.

## Main results

* `SymplecticGeometry.iteratedFDeriv_eq_zero_of_norm_conjWirtingerDeriv_le`: a map `D` into a
  complex normed space that is `C^N` on an open set `U`, vanishes at the real points of
  `U`, and has `‖∂̄ D (x + i y)‖ ≤ C * ‖y‖ ^ N` on `U`, has derivatives of every order `j ≤ N`
  zero at the real points of `U`; `SymplecticGeometry.fderiv_eq_zero_of_norm_conjWirtingerDeriv_le`
  is the case `j = 1`;
* `SymplecticGeometry.exists_norm_iteratedFDeriv_le_of_norm_conjWirtingerDeriv_le`: the result
  above together with `SymplecticGeometry.exists_norm_iteratedFDeriv_le_of_iteratedFDeriv_eq_zero`
  (in `SymplecticGeometry.Analysis.Calculus.IteratedFDeriv.ImaginaryCoordinate`). If `D` is
  moreover `C^(N + 1)`, then
  `‖D^j D (x + i y)‖ ≤ C' * ‖y‖ ^ (N + 1 - j)` for `j ≤ N + 1` near any compact set of real
  points in `U`;
* `SymplecticGeometry.exists_norm_conjWirtingerDeriv_le_of_norm_iteratedFDeriv_sub_le`: if the
  first two derivatives of `e₁ - e₂` are `O(‖y‖ ^ (N + 1 - j))` on an open set, as
  `SymplecticGeometry.exists_norm_iteratedFDeriv_le_of_norm_conjWirtingerDeriv_le` gives them
  for `1 ≤ N`, then the bounds `C₁ * ‖y‖ ^ N` on `∂̄ e₁` and `C₁ * ‖y‖ ^ (N - 1)` on its
  derivative pass to `e₂`, with another constant;
* `SymplecticGeometry.exists_localInverse_comp_taylorExtension`: for `h : ℂⁿ → W` smooth near a
  real point `z₀` with invertible real derivative there, and `1 ≤ N`, there is a map `G`, smooth
  near `z₀`, that fixes the real points, has derivative the identity at the real points where the
  derivative of `h` is complex linear, and makes `h ∘ G` a truncated Taylor extension
  `taylorExtension N f` near `z₀`, with bounds `C * ‖y‖ ^ N` on `∂̄ (h ∘ G)` and
  `C * ‖y‖ ^ (N - 1)` on its derivative.
  It is `h⁻¹ ∘ taylorExtension N f`, for the local inverse `h⁻¹` that Tau Ceti's
  `TauCeti.ContDiffOn.exists_openPartialHomeomorph` gives, smooth on its target, and `f` a
  globally smooth map that agrees with `y ↦ h (y + i 0)` near the real part of `z₀`; the
  derivative at the real points comes from
  `SymplecticGeometry.fderiv_comp_eq_id_of_eventuallyEq_id`.

For `SymplecticGeometry.iteratedFDeriv_eq_zero_of_norm_conjWirtingerDeriv_le`, fix a real point
`x` of `U`. The iterated derivative `D^j D(x)` vanishes on real arguments, since `D` vanishes on
the real points of `U`. In its last argument it is `D^(j-1) (DD)(x)`, and the complex antilinear
part of `DD`, which is `∂̄ D`, is `O(‖z - x‖ ^ N)`, so its derivatives of order `j - 1 < N`
vanish at `x` (`ContDiffAt.iteratedFDeriv_fderiv_apply_I_smul_of_isBigO_conjWirtingerDeriv`):
hence `D^j D(x)` is complex linear in its last argument, and by symmetry in each argument. Such a
multilinear map is zero (`ContinuousMultilinearMap.eq_zero_of_map_update_I_smul`).

## References

* [K. Cieliebak, Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012]:
  the proof of Proposition 5.55 builds its charts from such extensions.
-/

public section

namespace SymplecticGeometry

open TauCeti Topology
open scoped ContDiff

variable {ι' : Type*} [Fintype ι'] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- A map `D` that is `C^N` over `ℝ` on an open set `U`, vanishes at the real points of `U`,
and whose conjugate Wirtinger derivative satisfies `‖∂̄ D (x + i y)‖ ≤ C * ‖y‖ ^ N` on `U`, has
iterated derivatives of every order `j ≤ N` equal to zero at each real point of `U`. -/
theorem iteratedFDeriv_eq_zero_of_norm_conjWirtingerDeriv_le {N : ℕ} {C : ℝ}
    {D : EuclideanSpace ℂ ι' → W} {U : Set (EuclideanSpace ℂ ι')} (hU : IsOpen U)
    (hD : ContDiffOn ℝ N D U)
    (hD0 : ∀ x ∈ U, (complexEuclideanEquivRealProd ι' x).2 = 0 → D x = 0)
    (hC : ∀ z ∈ U,
      ‖conjWirtingerDeriv D z‖ ≤ C * ‖(complexEuclideanEquivRealProd ι' z).2‖ ^ N)
    {x : EuclideanSpace ℂ ι'} (hxU : x ∈ U) (hx : (complexEuclideanEquivRealProd ι' x).2 = 0)
    {j : ℕ} (hj : j ≤ N) :
    iteratedFDeriv ℝ j D x = 0 := by
  set e := complexEuclideanEquivRealProd ι'
  have hDx : ContDiffAt ℝ N D x := hD.contDiffAt (hU.mem_nhds hxU)
  refine ContinuousMultilinearMap.eq_zero_of_map_update_I_smul ?_ fun y ↦ ?_
  · -- Complex linearity in each argument.
    intro m i v
    obtain _ | k := j
    · exact i.elim0
    -- `∂̄ D z` is `O(‖z - x‖ ^ N)`, since `x` is real.
    have hO : (fun z ↦ conjWirtingerDeriv D z) =O[𝓝 x] fun z ↦ ‖z - x‖ ^ N := by
      refine Asymptotics.IsBigO.of_bound (max C 0) ?_
      filter_upwards [hU.mem_nhds hxU] with z hz
      have him : (e z).2 = (e (z - x)).2 := by rw [map_sub, Prod.snd_sub, hx, sub_zero]
      calc _ ≤ max C 0 * ‖(e z).2‖ ^ N := (hC z hz).trans (by gcongr; exact le_max_left _ _)
        _ ≤ max C 0 * ‖‖z - x‖ ^ N‖ := by
            rw [norm_pow, norm_norm, him]
            gcongr
            exact norm_complexEuclideanEquivRealProd_snd_le _
    -- So the derivative of order `k` of `fderiv ℝ D` at `x` takes complex-linear values.
    have hQ := ContDiffAt.iteratedFDeriv_fderiv_apply_I_smul_of_isBigO_conjWirtingerDeriv
      (hDx.of_le (by exact_mod_cast hj)) hO (by omega)
    -- By symmetry, the argument `i` can be moved to the last place.
    have hlast (w : EuclideanSpace ℂ ι') : iteratedFDeriv ℝ (k + 1) D x (Function.update m i w) =
        iteratedFDeriv ℝ k (fderiv ℝ D) x (Fin.init (m ∘ Equiv.swap i (Fin.last k))) w := by
      rw [← hDx.iteratedFDeriv_comp_perm_of_le
          (by rw [minSmoothness_of_isRCLikeNormedField]; exact_mod_cast (by omega)) _
          (Equiv.swap i (Fin.last k)),
        Function.update_comp_equiv, Equiv.symm_swap, Equiv.swap_apply_left,
        iteratedFDeriv_succ_apply_right, Fin.init_update_last, Function.update_self]
    rw [hlast, hlast, hQ]
  · -- Vanishing on real arguments: `D` vanishes on the real points `y + i 0` of `U`.
    set L : EuclideanSpace ℝ ι' →L[ℝ] EuclideanSpace ℂ ι' :=
      e.symm.toContinuousLinearMap ∘L .inl ℝ _ _
    have hL (y) : L y = e.symm (y, 0) := by simp [L]
    have hLx : L (e x).1 = x := by rw [hL, ← hx]; simp
    have hxL : (e x).1 ∈ L ⁻¹' U := by simpa [hLx]
    have hU' : IsOpen (L ⁻¹' U) := hU.preimage L.continuous
    have h := L.iteratedFDerivWithin_comp_right hD hU.uniqueDiffOn hU'.uniqueDiffOn hxL
      (i := j) (by exact_mod_cast hj)
    rw [iteratedFDerivWithin_congr (f := 0) (f₁ := D ∘ L)
        (fun y hy ↦ hD0 (L y) hy (by simp [hL, e])) hxL,
      iteratedFDerivWithin_zero, hLx, iteratedFDerivWithin_of_isOpen j hU hxU] at h
    simpa [hL] using congr($h.symm y)

/-- Under the hypotheses of `iteratedFDeriv_eq_zero_of_norm_conjWirtingerDeriv_le`, with
`1 ≤ N`, the derivative of `D` vanishes at each real point of `U`. -/
theorem fderiv_eq_zero_of_norm_conjWirtingerDeriv_le {N : ℕ} {C : ℝ}
    {D : EuclideanSpace ℂ ι' → W} {U : Set (EuclideanSpace ℂ ι')} (hU : IsOpen U)
    (hD : ContDiffOn ℝ N D U)
    (hD0 : ∀ x ∈ U, (complexEuclideanEquivRealProd ι' x).2 = 0 → D x = 0)
    (hC : ∀ z ∈ U,
      ‖conjWirtingerDeriv D z‖ ≤ C * ‖(complexEuclideanEquivRealProd ι' z).2‖ ^ N)
    {x : EuclideanSpace ℂ ι'} (hxU : x ∈ U) (hx : (complexEuclideanEquivRealProd ι' x).2 = 0)
    (hN : 1 ≤ N) :
    fderiv ℝ D x = 0 := by
  rw [← norm_eq_zero, ← norm_iteratedFDeriv_one,
    iteratedFDeriv_eq_zero_of_norm_conjWirtingerDeriv_le hU hD hD0 hC hxU hx hN, norm_zero]

/-- A map `D` into a complex normed space that is `C^(N + 1)` over `ℝ` on an open set `U`,
vanishes at the real points of `U`, and whose conjugate Wirtinger derivative satisfies
`‖∂̄ D (x + i y)‖ ≤ C * ‖y‖ ^ N` on `U`, vanishes to order `N + 1` near a compact set `K ⊆ U` of
real points: there are a neighbourhood `U'` of `K` and a constant `C'` with
`‖D^j D (x + i y)‖ ≤ C' * ‖y‖ ^ (N + 1 - j)` for all `x + i y ∈ U'` and `j ≤ N + 1`. -/
theorem exists_norm_iteratedFDeriv_le_of_norm_conjWirtingerDeriv_le {N : ℕ} {C : ℝ}
    {D : EuclideanSpace ℂ ι' → W} {U K : Set (EuclideanSpace ℂ ι')} (hU : IsOpen U)
    (hD : ContDiffOn ℝ (N + 1) D U)
    (hD0 : ∀ x ∈ U, (complexEuclideanEquivRealProd ι' x).2 = 0 → D x = 0)
    (hC : ∀ z ∈ U,
      ‖conjWirtingerDeriv D z‖ ≤ C * ‖(complexEuclideanEquivRealProd ι' z).2‖ ^ N)
    (hK : IsCompact K) (hKU : K ⊆ U)
    (hKre : ∀ z ∈ K, (complexEuclideanEquivRealProd ι' z).2 = 0) :
    ∃ U' ∈ 𝓝ˢ K, ∃ C', ∀ z ∈ U', ∀ j ≤ N + 1,
      ‖iteratedFDeriv ℝ j D z‖ ≤ C' * ‖(complexEuclideanEquivRealProd ι' z).2‖ ^ (N + 1 - j) :=
  exists_norm_iteratedFDeriv_le_of_iteratedFDeriv_eq_zero hU hD hK hKU hKre
    fun _ hxU hx _ hj ↦ iteratedFDeriv_eq_zero_of_norm_conjWirtingerDeriv_le hU
      (hD.of_le (by exact_mod_cast N.le_succ)) hD0 hC hxU hx hj

/-- **Agreement of order `N + 1` carries the `∂̄` bounds.** Let `e₁ e₂` be `C²` over `ℝ` on an
open set `U`, with `‖D^j (e₁ - e₂) (x + i y)‖ ≤ C * ‖y‖ ^ (N + 1 - j)` on `U` for `j = 1, 2`.
If `‖∂̄ e₁ (x + i y)‖ ≤ C₁ * ‖y‖ ^ N` and the derivative of `∂̄ e₁` (in the bundled real-linear
form `ContinuousLinearMap.complexAntilinearPartL` of the derivative) is at most
`C₁ * ‖y‖ ^ (N - 1)` on `U`, then `e₂` has the same two bounds on `U` with some constant `C₂`. -/
theorem exists_norm_conjWirtingerDeriv_le_of_norm_iteratedFDeriv_sub_le {N : ℕ} {C C₁ : ℝ}
    {e₁ e₂ : EuclideanSpace ℂ ι' → W} {U : Set (EuclideanSpace ℂ ι')} (hU : IsOpen U)
    (he₁ : ContDiffOn ℝ 2 e₁ U) (he₂ : ContDiffOn ℝ 2 e₂ U)
    (hC : ∀ z ∈ U, ∀ j ∈ Finset.Icc 1 2, ‖iteratedFDeriv ℝ j (e₁ - e₂) z‖ ≤
      C * ‖(complexEuclideanEquivRealProd ι' z).2‖ ^ (N + 1 - j))
    (hC₁ : ∀ z ∈ U,
      ‖conjWirtingerDeriv e₁ z‖ ≤ C₁ * ‖(complexEuclideanEquivRealProd ι' z).2‖ ^ N)
    (hC₁' : ∀ z ∈ U,
      ‖fderiv ℝ (fun w ↦ ContinuousLinearMap.complexAntilinearPartL (fderiv ℝ e₁ w)) z‖ ≤
        C₁ * ‖(complexEuclideanEquivRealProd ι' z).2‖ ^ (N - 1)) :
    ∃ C₂, ∀ z ∈ U,
      ‖conjWirtingerDeriv e₂ z‖ ≤ C₂ * ‖(complexEuclideanEquivRealProd ι' z).2‖ ^ N ∧
      ‖fderiv ℝ (fun w ↦ ContinuousLinearMap.complexAntilinearPartL (fderiv ℝ e₂ w)) z‖ ≤
        C₂ * ‖(complexEuclideanEquivRealProd ι' z).2‖ ^ (N - 1) := by
  set t := fun z ↦ ‖(complexEuclideanEquivRealProd ι' z).2‖
  refine ⟨C₁ + max C 0, fun z hz ↦ ?_⟩
  have h₁ := he₁.contDiffAt (hU.mem_nhds hz)
  have h₂ := he₂.contDiffAt (hU.mem_nhds hz)
  have hC' : C ≤ max C 0 := le_max_left _ _
  have h1 := hC z hz 1 (by simp)
  rw [norm_iteratedFDeriv_one, Nat.add_sub_cancel] at h1
  have h2 := hC z hz 2 (by simp)
  rw [show N + 1 - 2 = N - 1 by omega] at h2
  constructor
  · calc _ ≤ _ := norm_conjWirtingerDeriv_le_add_norm_fderiv_sub
          (h₁.differentiableAt two_ne_zero) (h₂.differentiableAt two_ne_zero)
      _ ≤ C₁ * t z ^ N + max C 0 * t z ^ N := by
        gcongr
        · exact hC₁ z hz
        · exact h1.trans (by gcongr)
      _ = _ := by rw [add_mul]
  · calc _ ≤ _ := norm_fderiv_complexAntilinearPartL_fderiv_le_add_norm_iteratedFDeriv_sub h₁ h₂
      _ ≤ C₁ * t z ^ (N - 1) + max C 0 * t z ^ (N - 1) := by
        gcongr
        · exact hC₁' z hz
        · exact h2.trans (by gcongr)
      _ = _ := by rw [add_mul]

open Metric Set in
/-- Let `h : ℂⁿ → W` be smooth on an open set `S`, with an invertible real derivative at a real
point `z₀ ∈ S`, and let `1 ≤ N`. Then there are an open neighbourhood `U ⊆ S` of `z₀`, a map
`G : ℂⁿ → ℂⁿ`, smooth on `U` with `G '' U ⊆ S`, a smooth map `f : ℝⁿ → W` and a constant `C`
such that:
* `G` fixes the real points of `U`;
* `G` has derivative the identity at each real point `z ∈ U` where the derivative of `h`
  commutes with multiplication by `i`;
* `h ∘ G` is the truncated Taylor extension `taylorExtension N f` on `U`, where `f` agrees
  with `y ↦ h (y + i 0)` on the real parts of the points of `U`;
* on `U`, writing `z = x + i y`, the conjugate Wirtinger derivative of `h ∘ G` has norm at most
  `C * ‖y‖ ^ N`, and its derivative, taken in the bundled form
  `w ↦ complexAntilinearPartL (fderiv ℝ (h ∘ G) w)`, has norm at most `C * ‖y‖ ^ (N - 1)`. -/
theorem exists_localInverse_comp_taylorExtension {N : ℕ} (hN : 1 ≤ N)
    {h : EuclideanSpace ℂ ι' → W} {S : Set (EuclideanSpace ℂ ι')} (hS : IsOpen S)
    (hh : ContDiffOn ℝ ∞ h S) {z₀ : EuclideanSpace ℂ ι'} (hz₀S : z₀ ∈ S)
    (hz₀ : (complexEuclideanEquivRealProd ι' z₀).2 = 0) (hinv : (fderiv ℝ h z₀).IsInvertible) :
    ∃ U, IsOpen U ∧ z₀ ∈ U ∧ U ⊆ S ∧
    ∃ (G : EuclideanSpace ℂ ι' → EuclideanSpace ℂ ι') (f : EuclideanSpace ℝ ι' → W) (C : ℝ),
      ContDiffOn ℝ ∞ G U ∧ G '' U ⊆ S ∧
      (∀ z ∈ U, (complexEuclideanEquivRealProd ι' z).2 = 0 → G z = z) ∧
      (∀ z ∈ U, (complexEuclideanEquivRealProd ι' z).2 = 0 →
        (∀ v, fderiv ℝ h z (Complex.I • v) = Complex.I • fderiv ℝ h z v) →
        fderiv ℝ G z = ContinuousLinearMap.id ℝ _) ∧
      (∀ z ∈ U, ‖conjWirtingerDeriv (h ∘ G) z‖ ≤
        C * ‖(complexEuclideanEquivRealProd ι' z).2‖ ^ N) ∧
      (∀ z ∈ U, ‖fderiv ℝ (fun w ↦ ContinuousLinearMap.complexAntilinearPartL
          (fderiv ℝ (h ∘ G) w)) z‖ ≤ C * ‖(complexEuclideanEquivRealProd ι' z).2‖ ^ (N - 1)) ∧
      ContDiff ℝ ∞ f ∧ (∀ z ∈ U, h (G z) = taylorExtension N f z) ∧
      ∀ z ∈ U, f (complexEuclideanEquivRealProd ι' z).1 =
        h ((complexEuclideanEquivRealProd ι').symm
          ((complexEuclideanEquivRealProd ι' z).1, 0)) := by
  set e := complexEuclideanEquivRealProd ι'
  have hre : ∀ z, (e z).2 = 0 → e.symm ((e z).1, 0) = z := fun _ ↦
    complexEuclideanEquivRealProd_symm_fst_zero_of_snd_eq_zero
  have hhS : ∀ z ∈ S, ContDiffAt ℝ ∞ h z := fun z hz ↦ hh.contDiffAt (hS.mem_nhds hz)
  -- `P`: the local homeomorphism of the inverse function theorem, `P.symm` the local inverse.
  obtain ⟨A, hA⟩ := hinv
  obtain ⟨P, hP, hz₀P, hPS, hPc⟩ :=
    TauCeti.ContDiffOn.exists_openPartialHomeomorph hh hS hz₀S (by simp) hA
  have hPsymm : ∀ a ∈ P.target, ContDiffAt ℝ ∞ P.symm a := fun a ha ↦
    hPc.contDiffAt (P.open_target.mem_nhds ha)
  -- `f`: a smooth map on `ℝⁿ` that agrees with `y ↦ h (y + i 0)` on `ball (e z₀).1 δ`.
  have hofR : Continuous fun y : EuclideanSpace ℝ ι' ↦ e.symm (y, 0) := by fun_prop
  obtain ⟨f, δ, C, hδ, hf, hfh, hC⟩ :=
    exists_contDiff_eqOn_ball_norm_conjWirtingerDeriv_taylorExtension_le (N := N)
      (g := fun y ↦ h (e.symm (y, 0)))
      (hS.preimage hofR) (hh.comp (e.symm.contDiff.comp (contDiff_prodMk_left _)).contDiffOn
        fun _ hy ↦ hy) (show e.symm ((e z₀).1, 0) ∈ S by rwa [hre _ hz₀])
  set T := taylorExtension N f
  have hT : ContDiff ℝ ∞ T := contDiff_infty_taylorExtension hf
  -- At the real points of `U`, `T` agrees with `h`.
  have hreal : ∀ z, (e z).1 ∈ ball (e z₀).1 δ → (e z).2 = 0 → T z = h z := fun z hz hz0 ↦ by
    rw [← hre _ hz0]
    simp only [T]
    rw [taylorExtension_ofReal, hfh hz]
  set U := {z | (e z).1 ∈ ball (e z₀).1 δ} ∩ {z | ‖(e z).2‖ < 1} ∩ P.source ∩ T ⁻¹' P.target
  have hU : IsOpen U :=
    (((isOpen_ball.preimage (by fun_prop)).inter (isOpen_lt (by fun_prop) continuous_const)).inter
      P.open_source).inter (P.open_target.preimage hT.continuous)
  have hz₀U : z₀ ∈ U := by
    refine ⟨⟨⟨mem_ball_self hδ, by simp [hz₀]⟩, hz₀P⟩, ?_⟩
    rw [mem_preimage, hreal z₀ (mem_ball_self hδ) hz₀, ← hP]
    exact P.map_source hz₀P
  set G := fun z ↦ P.symm (T z)
  have hGT : ∀ z ∈ U, h (G z) = T z := fun z hz ↦ hP ▸ P.right_inv hz.2
  have hev : ∀ z ∈ U, h ∘ G =ᶠ[𝓝 z] T := fun z hz ↦ by
    filter_upwards [hU.mem_nhds hz] with w hw using hGT w hw
  refine ⟨U, hU, hz₀U, fun z hz ↦ hPS hz.1.2, G, f, C,
    fun z hz ↦ ((hPsymm _ hz.2).comp z hT.contDiffAt).contDiffWithinAt, ?_, ?_, ?_, ?_, ?_, hf,
    hGT, fun z hz ↦ hfh hz.1.1.1⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact hPS (P.map_target hz.2)
  · intro z hz hz0
    simp only [G, hreal z hz.1.1.1 hz0, ← hP]
    exact P.left_inv hz.1.2
  · -- The derivative of `T` at `z` is that of `h`, and `P.symm` inverts `h` near `z`.
    intro z hz hz0 hI
    have hhz : DifferentiableAt ℝ h z := (hhS z (hPS hz.1.2)).differentiableAt (by simp)
    have hTz : fderiv ℝ T z = fderiv ℝ h z := by
      rw [← hre _ hz0] at hhz hI ⊢
      refine fderiv_taylorExtension_comp_ofReal hN (hf.of_le (mod_cast le_top)) ?_ hhz hI
      filter_upwards [isOpen_ball.mem_nhds hz.1.1.1] with y hy using hfh hy
    have hPd : DifferentiableAt ℝ P.symm (h z) :=
      (hPsymm _ (hreal z hz.1.1.1 hz0 ▸ hz.2)).differentiableAt (by simp)
    exact fderiv_comp_eq_id_of_eventuallyEq_id hPd hhz (hT.differentiable (by simp) z)
      (hreal z hz.1.1.1 hz0) hTz (hP ▸ P.eventually_left_inverse hz.1.2)
  · intro z hz
    rw [(hev z hz).conjWirtingerDeriv_eq]
    exact (hC z hz.1.1.1).1
  · intro z hz
    have : (fun w ↦ ContinuousLinearMap.complexAntilinearPartL (fderiv ℝ (h ∘ G) w)) =ᶠ[𝓝 z]
        fun w ↦ ContinuousLinearMap.complexAntilinearPartL (fderiv ℝ T w) := by
      filter_upwards [(hev z hz).fderiv (𝕜 := ℝ)] with w hw
      rw [hw]
    rw [this.fderiv_eq]
    exact (hC z hz.1.1.1).2 hz.1.1.2.le

end SymplecticGeometry

end
