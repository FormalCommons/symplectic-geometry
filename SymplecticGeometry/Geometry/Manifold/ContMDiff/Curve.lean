/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import TauCeti.Geometry.Manifold.ContMDiff.Curve
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Cylinder
public import TauCeti.Topology.PathSpace.CollaredTrans
public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.One.Basic
import SymplecticGeometry.Topology.Homotopy.Path
import TauCeti.Geometry.Manifold.SmoothApprox.Basic
import TauCeti.GroupTheory.Abelianization.Basic

/-!
# Joining smooth curves end to end

A complement to Tau Ceti's `TauCeti/Geometry/Manifold/ContMDiff/Curve.lean`, for smooth curves
`γ : ℝ → M` that are only asked to satisfy `γ 0 = x` and `γ 1 = y`, without being constant near
their ends. Composing such a curve with `Real.smoothTransition` keeps its values at `0` and `1`
and makes it constant on `(-∞, 0]` and on `[1, ∞)`, so two of them that meet can be concatenated
with `TauCeti.curveConcat`: the curve `curveConcat (γ₁ ∘ smoothTransition) (γ₂ ∘ smoothTransition)`
is smooth (`ContMDiff.curveConcat_comp_smoothTransition`), starts at `γ₁ 0` and ends at `γ₂ 1`.

Hence being joined by a smooth curve is transitive (`TauCeti.exists_contMDiff_curve_trans`) and
symmetric (`TauCeti.exists_contMDiff_curve_symm`). The concatenation step is the one in the proof
of Tau Ceti's `TauCeti.exists_contMDiff_curve`, preceded by the flattening.

Two curves `γ₁` and `γ₂` with `γ₁ 1 = γ₂ 0` and `γ₂ 1 = γ₁ 0` form a loop. Their loop
concatenation `SymplecticGeometry.loopConcat γ₁ γ₂` is Tau Ceti's loopwise concatenation
`TauCeti.loopwiseTrans` of the two curves, seen as maps on `ℝ × ℝ` that ignore the first
coordinate: a `1`-periodic curve that runs through `γ₁` and then through `γ₂`, as smooth as they
are (`ContMDiff.loopConcat`, from `TauCeti.contMDiff_loopwiseTrans`).

## Main results

* `TauCeti.curveConcat_zero`, `TauCeti.curveConcat_one`: a concatenation of two curves starts
  where the first one starts and ends where the second one ends.
* `TauCeti.apply_curveConcat`: a map applied to a concatenation is the concatenation of the
  composites.
* `ContMDiffOn.curveConcat`: two `C^n` families of curves that rest at a common point near the
  junction concatenate to a `C^n` family. The proof follows that of Tau Ceti's
  `ContMDiff.curveConcat`, gluing smooth pieces over two open intervals of time.
* `ContMDiff.curveConcat_comp_smoothTransition`: two smooth curves that meet, flattened at their
  ends and concatenated, give a smooth curve.
* `TauCeti.exists_contMDiff_curve_trans`, `TauCeti.exists_contMDiff_curve_symm`: transitivity and
  symmetry of being joined by a `C^n` curve.
* `TauCeti.exists_contMDiff_curve_of_isOpen`: two points of a preconnected open set are joined
  by a `C^n` curve inside it, constant near its ends.
* `TauCeti.curveConcat_comp_smoothTransition_apply_eq_trans_reparam`,
  `TauCeti.homotopic_trans_of_apply_eq_curveConcat_comp_smoothTransition`: on `[0, 1]`, two curves
  flattened and concatenated as above are the concatenation of paths that agree with them,
  reparametrized by Tau Ceti's `Path.transReparam id id`, so as a path it is homotopic to that
  concatenation. The case analysis follows the private lemma `trans_reparam_apply` of Tau Ceti's
  `TauCeti/Geometry/Symplectic/Floer/Cap/Area.lean` and `Path.collaredTrans_apply_of_lt`.
* `SymplecticGeometry.loopConcat`: the `1`-periodic concatenation of two curves that form a loop,
  with `loopConcat_periodic`, `loopConcat_zero`, `loopConcat_one`, `eqOn_loopConcat` (on
  `[0, 1]` it is a concatenation of reparametrizations of `γ₁` and `γ₂`),
  `loopConcat_of_le` and `loopConcat_of_lt` (its values on the two halves of `[0, 1]`),
  `range_loopConcat_subset` (its values are values of `γ₁` or of `γ₂` on `[0, 1]`),
  `apply_loopConcat` (it commutes with applying a map, from `TauCeti.apply_loopwiseTrans`) and
  `ContMDiff.loopConcat`.
* `SymplecticGeometry.loopConcat_apply_eq_collaredTrans`: on `[0, 1]`, the loop concatenation of
  two curves is the collared concatenation `Path.collaredTrans` of paths that agree with them, so
  as a based loop it is homotopic to their concatenation. The case analysis follows the private
  lemma `loopwiseTrans_apply` of Tau Ceti's `TauCeti/Geometry/Symplectic/Floer/Cap/Area.lean`,
  stated there for smooth based homotopies. Hence a loop that agrees with a loop concatenation
  on `[0, 1]` is homotopic to the concatenation of the two paths
  (`SymplecticGeometry.homotopic_trans_of_apply_eq_loopConcat`).
* `Path.exists_homotopic_contMDiff_periodic`: every loop in a Hausdorff boundaryless manifold is
  homotopic to the restriction to `[0, 1]` of a `C^n` `1`-periodic curve: the loop concatenation
  of a smooth representative from Tau Ceti's `Path.exists_homotopic_contMDiff_extend` with a
  constant curve.
* `FundamentalGroup.exists_contMDiff_periodic_rep`: so every element of the fundamental group is
  the class of such a loop.
* `TauCeti.HurewiczOne.exists_contMDiff_periodic_loopClass_eq`: on a path-connected manifold,
  so is every class of `H₁(M; ℤ)`, through the Hurewicz isomorphism
  `TauCeti.HurewiczOne.hurewiczHomologyAddEquiv`.
-/

public section

open Function Set
open scoped Manifold ContDiff

namespace TauCeti

section Concat

variable {X : Type*}

/-- The concatenation of two curves takes at `0` the value of the first curve at `0`. -/
theorem curveConcat_zero (γ₁ γ₂ : ℝ → X) : curveConcat γ₁ γ₂ 0 = γ₁ 0 := by
  rw [curveConcat_of_le (by norm_num), mul_zero]

/-- The concatenation of two curves takes at `1` the value of the second curve at `1`. -/
@[simp]
theorem curveConcat_one (γ₁ γ₂ : ℝ → X) : curveConcat γ₁ γ₂ 1 = γ₂ 1 := by
  rw [curveConcat_of_lt (by norm_num)]
  norm_num

/-- A map applied to a concatenation of two curves is the concatenation of the two curves
followed by the map. -/
theorem apply_curveConcat {Y : Type*} (f : X → Y) (γ₁ γ₂ : ℝ → X) (t : ℝ) :
    f (curveConcat γ₁ γ₂ t) = curveConcat (fun s ↦ f (γ₁ s)) (fun s ↦ f (γ₂ s)) t := by
  rcases le_or_gt t 2⁻¹ with ht | ht
  · rw [curveConcat_of_le ht, curveConcat_of_le ht]
  · rw [curveConcat_of_lt ht, curveConcat_of_lt ht]

/-- On `[0, 1]`, the concatenation of two curves `γ₁` and `γ₂` flattened at their ends by
`Real.smoothTransition` is the concatenation `p₁.trans p₂` of paths that agree with them on
`[0, 1]`, reparametrized by Tau Ceti's `Path.transReparam id id`. -/
theorem curveConcat_comp_smoothTransition_apply_eq_trans_reparam [TopologicalSpace X]
    {x y z : X} {γ₁ γ₂ : ℝ → X} {p₁ : Path x y} {p₂ : Path y z}
    (hp₁ : ∀ t : unitInterval, p₁ t = γ₁ t) (hp₂ : ∀ t : unitInterval, p₂ t = γ₂ t)
    (t : unitInterval) :
    curveConcat (γ₁ ∘ Real.smoothTransition) (γ₂ ∘ Real.smoothTransition) t =
      (p₁.trans p₂).reparam (Path.transReparam id id)
        (Path.continuous_transReparam continuous_id continuous_id (fun _ h ↦ h) fun _ h ↦ h)
        (Path.transReparam_zero le_rfl) (Path.transReparam_one le_rfl) t := by
  have hext₁ (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : γ₁ r = p₁.extend r := by
    rw [Path.extend_apply _ hr, hp₁]
  have hext₂ (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : γ₂ r = p₂.extend r := by
    rw [Path.extend_apply _ hr, hp₂]
  have hβ (r : ℝ) : Real.smoothTransition r ∈ Icc (0 : ℝ) 1 :=
    unitInterval.coe_smoothTransition r ▸ (unitInterval.smoothTransition r).property
  have hs := (Path.transReparam id id t).property
  rw [Path.coe_reparam, comp_apply, Path.trans_apply]
  rcases le_or_gt (t : ℝ) (1 / 2) with ht | ht
  · have hc : (Path.transReparam id id t : ℝ) ≤ 1 / 2 := by
      rw [Path.coe_transReparam_of_le ht, id]
      linarith [(hβ (3 * (t : ℝ))).2]
    rw [dite_eq_left hc, curveConcat_of_le (by linarith), comp_apply, hext₁ _ (hβ _),
      ← Path.extend_apply _ ⟨by linarith [hs.1], by linarith⟩]
    congr 1
    rw [Path.coe_transReparam_of_le ht, id]
    ring
  · rw [curveConcat_of_lt (by linarith), comp_apply, hext₂ _ (hβ _)]
    split_ifs with hc
    · rw [Path.coe_transReparam_of_lt ht, id] at hc
      have hz : Real.smoothTransition (3 * (t : ℝ) - 2) = 0 := by
        linarith [(hβ (3 * (t : ℝ) - 2)).1]
      have h1 : (⟨2 * (Path.transReparam id id t : ℝ), by linarith [hs.1], by linarith⟩ :
          unitInterval) = 1 :=
        Subtype.ext <| by
          simp only [Icc.coe_one, Path.coe_transReparam_of_lt ht, id, hz]; norm_num
      rw [hz, Path.extend_zero, h1, Path.target]
    · rw [← Path.extend_apply _ ⟨by linarith, by linarith [hs.2]⟩]
      congr 1
      rw [Path.coe_transReparam_of_lt ht, id]
      ring

/-- A path `r` that agrees on `[0, 1]` with the concatenation of two curves `γ₁` and `γ₂`
flattened at their ends by `Real.smoothTransition` is homotopic, relative to its endpoints, to
the concatenation `p₁.trans p₂` of paths that agree with `γ₁` and `γ₂` on `[0, 1]`. -/
theorem homotopic_trans_of_apply_eq_curveConcat_comp_smoothTransition [TopologicalSpace X]
    {x y z : X} {γ₁ γ₂ : ℝ → X} {p₁ : Path x y} {p₂ : Path y z} {r : Path x z}
    (hp₁ : ∀ t : unitInterval, p₁ t = γ₁ t) (hp₂ : ∀ t : unitInterval, p₂ t = γ₂ t)
    (hr : ∀ t : unitInterval,
      r t = curveConcat (γ₁ ∘ Real.smoothTransition) (γ₂ ∘ Real.smoothTransition) t) :
    r.Homotopic (p₁.trans p₂) := by
  obtain rfl : r = _ := Path.ext <| funext fun t ↦
    (hr t).trans (curveConcat_comp_smoothTransition_apply_eq_trans_reparam hp₁ hp₂ t)
  exact (Path.Homotopic.reparam _ _ _ _ _).symm

end Concat

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞}

/-- Two `C^n` curves `γ₁` and `γ₂` with `γ₁ 1 = γ₂ 0`, each composed with
`Real.smoothTransition` and then concatenated, give a `C^n` curve. -/
theorem _root_.ContMDiff.curveConcat_comp_smoothTransition {γ₁ γ₂ : ℝ → M}
    (hγ₁ : ContMDiff 𝓘(ℝ, ℝ) I n γ₁) (hγ₂ : ContMDiff 𝓘(ℝ, ℝ) I n γ₂) (h : γ₁ 1 = γ₂ 0) :
    ContMDiff 𝓘(ℝ, ℝ) I n
      (curveConcat (γ₁ ∘ Real.smoothTransition) (γ₂ ∘ Real.smoothTransition)) :=
  (hγ₁.comp Real.smoothTransition.contDiff.contMDiff).curveConcat
    (hγ₂.comp Real.smoothTransition.contDiff.contMDiff)
    (fun t ht ↦ by rw [comp_apply, Real.smoothTransition.one_of_one_le ht, h])
    fun t ht ↦ by rw [comp_apply, Real.smoothTransition.zero_of_nonpos ht]

/-- **Joining by smooth curves is transitive.** If a `C^n` curve runs from `x` at time `0` to `y`
at time `1`, and another from `y` to `z`, then a `C^n` curve runs from `x` to `z`. -/
theorem exists_contMDiff_curve_trans {x y z : M}
    (h₁ : ∃ γ : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I n γ ∧ γ 0 = x ∧ γ 1 = y)
    (h₂ : ∃ γ : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I n γ ∧ γ 0 = y ∧ γ 1 = z) :
    ∃ γ : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I n γ ∧ γ 0 = x ∧ γ 1 = z := by
  obtain ⟨γ₁, hγ₁, h₁₀, h₁₁⟩ := h₁
  obtain ⟨γ₂, hγ₂, h₂₀, h₂₁⟩ := h₂
  exact ⟨_, hγ₁.curveConcat_comp_smoothTransition hγ₂ (h₁₁.trans h₂₀.symm),
    by simp [h₁₀], by simp [h₂₁]⟩

/-- **Joining by smooth curves is symmetric.** If a `C^n` curve runs from `x` at time `0` to `y`
at time `1`, then a `C^n` curve runs from `y` to `x`: the same curve run backwards. -/
theorem exists_contMDiff_curve_symm {n : WithTop ℕ∞} {x y : M}
    (h : ∃ γ : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I n γ ∧ γ 0 = x ∧ γ 1 = y) :
    ∃ γ : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I n γ ∧ γ 0 = y ∧ γ 1 = x := by
  obtain ⟨γ, hγ, h₀, h₁⟩ := h
  refine ⟨γ ∘ fun s ↦ 1 - s, hγ.comp (by fun_prop : ContDiff ℝ n fun s : ℝ ↦ 1 - s).contMDiff,
    ?_, ?_⟩ <;> simp [h₀, h₁]

/-- **Smooth curves inside a preconnected open set.** Two points of a preconnected open set `U` of
a `C^n` manifold are joined by a `C^n` curve `γ : ℝ → M` with values in `U`, which is constant on
`(-∞, 0]` and on `[1, ∞)`: Tau Ceti's `TauCeti.exists_contMDiff_curve` on `U` as a manifold. -/
theorem exists_contMDiff_curve_of_isOpen [IsManifold I n M] {U : Set M} (hU : IsOpen U)
    (hU' : IsPreconnected U) {x y : M} (hx : x ∈ U) (hy : y ∈ U) :
    ∃ γ : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I n γ ∧ (∀ t ≤ 0, γ t = x) ∧ (∀ t, 1 ≤ t → γ t = y) ∧
      ∀ t, γ t ∈ U := by
  let V : TopologicalSpace.Opens M := ⟨U, hU⟩
  have : PreconnectedSpace V := Subtype.preconnectedSpace hU'
  obtain ⟨γ, hγ, h₀, h₁⟩ := exists_contMDiff_curve (I := I) (n := n) (⟨x, hx⟩ : V) ⟨y, hy⟩
  exact ⟨Subtype.val ∘ γ, contMDiff_subtypeVal.comp hγ, fun t ht ↦ by simp [h₀ t ht],
    fun t ht ↦ by simp [h₁ t ht], fun t ↦ (γ t).property⟩

section Family

variable {E' H' X E'' H'' Y : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {I : ModelWithCorners ℝ E' H'} [TopologicalSpace X] [ChartedSpace H' X]
  [NormedAddCommGroup E''] [NormedSpace ℝ E''] [TopologicalSpace H'']
  {J : ModelWithCorners ℝ E'' H''} [TopologicalSpace Y] [ChartedSpace H'' Y]

/-- **Concatenation of families of curves.** Let `H₁ H₂ : ℝ → X → Y` be two families of curves,
`C^n` jointly in the time and the parameter for parameters in a set `U`. If for each
`x ∈ U` the curve `H₁ · x` rests from time `1` on, and `H₂ · x` rests up to time `0`, at the
same point `H₁ 1 x`, then the family of concatenations `curveConcat (H₁ · x) (H₂ · x)` is `C^n`
on `ℝ × U`. This is the family form of `ContMDiff.curveConcat`. -/
theorem _root_.ContMDiffOn.curveConcat {n : WithTop ℕ∞} {H₁ H₂ : ℝ → X → Y} {U : Set X}
    (h₁ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) J n (fun p : ℝ × X ↦ H₁ p.1 p.2) (univ ×ˢ U))
    (h₂ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) J n (fun p : ℝ × X ↦ H₂ p.1 p.2) (univ ×ˢ U))
    (hr₁ : ∀ x ∈ U, ∀ t, 1 ≤ t → H₁ t x = H₁ 1 x)
    (hr₂ : ∀ x ∈ U, ∀ t ≤ 0, H₂ t x = H₁ 1 x) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) J n
      (fun p : ℝ × X ↦ TauCeti.curveConcat (H₁ · p.2) (H₂ · p.2) p.1) (univ ×ˢ U) := by
  have hs₁ : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) n fun p : ℝ × X ↦ (3 * p.1, p.2) :=
    ((by fun_prop : ContDiff ℝ n fun s : ℝ ↦ 3 * s).contMDiff.comp contMDiff_fst).prodMk
      contMDiff_snd
  have hs₂ : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) n
      fun p : ℝ × X ↦ (3 * p.1 - 2, p.2) :=
    ((by fun_prop : ContDiff ℝ n fun s : ℝ ↦ 3 * s - 2).contMDiff.comp contMDiff_fst).prodMk
      contMDiff_snd
  have hV₁ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) J n
      (fun p : ℝ × X ↦ TauCeti.curveConcat (H₁ · p.2) (H₂ · p.2) p.1) (Iio (2 / 3) ×ˢ U) :=
    (h₁.comp hs₁.contMDiffOn fun p (hp : p ∈ Iio (2 / 3) ×ˢ U) ↦ ⟨trivial, hp.2⟩).congr fun p hp ↦
      eqOn_curveConcat_left (hr₁ p.2 hp.2) (hr₂ p.2 hp.2) hp.1
  have hV₂ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) J n
      (fun p : ℝ × X ↦ TauCeti.curveConcat (H₁ · p.2) (H₂ · p.2) p.1) (Ioi (1 / 3) ×ˢ U) :=
    (h₂.comp hs₂.contMDiffOn fun p (hp : p ∈ Ioi (1 / 3) ×ˢ U) ↦ ⟨trivial, hp.2⟩).congr fun p hp ↦
      eqOn_curveConcat_right (hr₁ p.2 hp.2) (hr₂ p.2 hp.2) hp.1
  -- Glue pointwise: near each point, one of the two pieces is a neighbourhood in time.
  rintro p ⟨-, hx⟩
  rcases lt_or_ge p.1 (2 / 3) with ht | ht
  · exact (hV₁ p ⟨ht, hx⟩).mono_of_mem_nhdsWithin (mem_nhdsWithin.2 ⟨Iio (2 / 3) ×ˢ univ,
      isOpen_Iio.prod isOpen_univ, ⟨ht, trivial⟩, fun q hq ↦ ⟨hq.1.1, hq.2.2⟩⟩)
  · have ht' : 1 / 3 < p.1 := by linarith
    exact (hV₂ p ⟨ht', hx⟩).mono_of_mem_nhdsWithin (mem_nhdsWithin.2 ⟨Ioi (1 / 3) ×ˢ univ,
      isOpen_Ioi.prod isOpen_univ, ⟨ht', trivial⟩, fun q hq ↦ ⟨hq.1.1, hq.2.2⟩⟩)

end Family

end TauCeti

namespace SymplecticGeometry

open TauCeti

section Loop

variable {X : Type*}

/-- The loop concatenation of two curves `γ₁ γ₂ : ℝ → X`: the `1`-periodic curve that runs
through `γ₁` over `[0, 1]` and then through `γ₂` over `[0, 1]`. It is Tau Ceti's loopwise
concatenation `TauCeti.loopwiseTrans` of `γ₁` and `γ₂`, seen as maps `ℝ × ℝ → X` that do not
depend on the first coordinate, at first coordinate `0`. When `γ₂ 1 = γ₁ 0`, on `[0, 1]` it is the
concatenation `TauCeti.curveConcat` of reparametrizations of `γ₁` and `γ₂`
(`SymplecticGeometry.eqOn_loopConcat`). -/
noncomputable def loopConcat (γ₁ γ₂ : ℝ → X) (t : ℝ) : X :=
  loopwiseTrans (γ₁ ∘ Prod.snd) (γ₂ ∘ Prod.snd) (0, t)

theorem loopConcat_def (γ₁ γ₂ : ℝ → X) (t : ℝ) :
    loopConcat γ₁ γ₂ t = loopwiseTrans (γ₁ ∘ Prod.snd) (γ₂ ∘ Prod.snd) (0, t) := (rfl)

/-- On `[0, 1/2]`, the loop concatenation of two curves runs through the first one,
reparametrized by `t ↦ Real.smoothTransition (6 t - 1)`. -/
theorem loopConcat_of_le (γ₁ γ₂ : ℝ → X) {t : ℝ} (h₀ : 0 ≤ t) (h : t ≤ 1 / 2) :
    loopConcat γ₁ γ₂ t = γ₁ (Real.smoothTransition (6 * t - 1)) := by
  rw [loopConcat_def, loopwiseTrans_of_le _ _ h₀ h, comp_apply]

/-- On `(1/2, 1)`, the loop concatenation of two curves runs through the second one,
reparametrized by `t ↦ Real.smoothTransition (6 t - 4)`. -/
theorem loopConcat_of_lt (γ₁ γ₂ : ℝ → X) {t : ℝ} (h : 1 / 2 < t) (h₁ : t < 1) :
    loopConcat γ₁ γ₂ t = γ₂ (Real.smoothTransition (6 * t - 4)) := by
  rw [loopConcat_def, loopwiseTrans_of_lt _ _ h h₁, comp_apply]

/-- The loop concatenation of two curves is `1`-periodic. -/
theorem loopConcat_periodic (γ₁ γ₂ : ℝ → X) : Periodic (loopConcat γ₁ γ₂) 1 :=
  fun t ↦ loopwiseTrans_apply_add_one _ _ 0 t

/-- The loop concatenation of two curves starts where the first one starts. -/
@[simp]
theorem loopConcat_zero (γ₁ γ₂ : ℝ → X) : loopConcat γ₁ γ₂ 0 = γ₁ 0 := by
  rw [loopConcat_of_le _ _ le_rfl (by norm_num), Real.smoothTransition.zero_of_nonpos (by norm_num)]

/-- The loop concatenation of two curves ends where the first one starts. -/
@[simp]
theorem loopConcat_one (γ₁ γ₂ : ℝ → X) : loopConcat γ₁ γ₂ 1 = γ₁ 0 :=
  (loopConcat_periodic γ₁ γ₂).eq.trans (loopConcat_zero γ₁ γ₂)

/-- Halfway through, the loop concatenation of two curves is where the first one ends. -/
theorem loopConcat_half (γ₁ γ₂ : ℝ → X) : loopConcat γ₁ γ₂ (1 / 2) = γ₁ 1 := by
  rw [loopConcat_of_le _ _ (by norm_num) le_rfl, Real.smoothTransition.one_of_one_le (by norm_num)]

/-- On `[0, 1/2]`, the loop concatenation of two curves takes values of the first one. -/
theorem mapsTo_loopConcat_Icc_zero_half (γ₁ γ₂ : ℝ → X) :
    MapsTo (loopConcat γ₁ γ₂) (Icc 0 (1 / 2)) (range γ₁) := fun _ ht ↦ by
  rw [loopConcat_of_le _ _ ht.1 ht.2]
  exact mem_range_self _

/-- On `[1/2, 1]`, the loop concatenation of two curves `γ₁`, `γ₂` with `γ₁ 1 = γ₂ 0` and
`γ₂ 1 = γ₁ 0` takes values of the second one. -/
theorem mapsTo_loopConcat_Icc_half_one {γ₁ γ₂ : ℝ → X} (h₁ : γ₁ 1 = γ₂ 0) (h₂ : γ₂ 1 = γ₁ 0) :
    MapsTo (loopConcat γ₁ γ₂) (Icc (1 / 2) 1) (range γ₂) := by
  rintro t ⟨ht₀, ht₁⟩
  rw [loopConcat_def, loopwiseTrans_eq_right (fun _ ↦ h₁) (fun _ ↦ h₂)
    (z := (0, t)) ⟨by linarith, ht₁⟩]
  exact mem_range_self _

/-- Every value of the loop concatenation of two curves is a value of one of them at a time in
`[0, 1]`. -/
theorem range_loopConcat_subset (γ₁ γ₂ : ℝ → X) :
    range (loopConcat γ₁ γ₂) ⊆ γ₁ '' Icc 0 1 ∪ γ₂ '' Icc 0 1 := by
  rintro _ ⟨t, rfl⟩
  exact loopwiseTrans_mem (fun r hr ↦ Or.inl (mem_image_of_mem γ₁ hr))
    fun r hr ↦ Or.inr (mem_image_of_mem γ₂ hr)

/-- A map applied to the loop concatenation of two curves is the loop concatenation of the two
curves followed by the map. -/
theorem apply_loopConcat {Y : Type*} (f : X → Y) (γ₁ γ₂ : ℝ → X) (t : ℝ) :
    f (loopConcat γ₁ γ₂ t) = loopConcat (fun s ↦ f (γ₁ s)) (fun s ↦ f (γ₂ s)) t :=
  apply_loopwiseTrans f _ _ (0, t)

/-- For two curves with `γ₂ 1 = γ₁ 0`, on `[0, 1]` their loop concatenation is the concatenation
of `γ₁ ∘ fun r ↦ β (2 r - 1)` and `γ₂ ∘ fun r ↦ β (2 r)`, where `β = Real.smoothTransition`. -/
theorem eqOn_loopConcat {γ₁ γ₂ : ℝ → X} (h : γ₂ 1 = γ₁ 0) :
    EqOn (loopConcat γ₁ γ₂)
      (curveConcat (γ₁ ∘ fun r ↦ Real.smoothTransition (2 * r - 1))
        (γ₂ ∘ fun r ↦ Real.smoothTransition (2 * r))) (Icc 0 1) := by
  rintro t ⟨ht₀, ht₁⟩
  rcases ht₁.lt_or_eq with ht₁ | rfl
  · rcases le_or_gt t 2⁻¹ with ht | ht
    · rw [loopConcat_of_le _ _ ht₀ (by simpa using ht), curveConcat_of_le ht, comp_apply]
      ring_nf
    · rw [loopConcat_of_lt _ _ (by simpa using ht) ht₁, curveConcat_of_lt ht, comp_apply]
      ring_nf
  · rw [loopConcat_one, curveConcat_one, comp_apply,
      Real.smoothTransition.one_of_one_le (by norm_num), h]

/-- On `[0, 1]`, the loop concatenation of two curves `γ₁` and `γ₂` is the collared
concatenation of paths `p₁` and `p₂` that agree with `γ₁` and `γ₂` on `[0, 1]`. -/
theorem loopConcat_apply_eq_collaredTrans [TopologicalSpace X] {x y : X} {γ₁ γ₂ : ℝ → X}
    {p₁ : Path x y} {p₂ : Path y x} (hp₁ : ∀ t : unitInterval, p₁ t = γ₁ t)
    (hp₂ : ∀ t : unitInterval, p₂ t = γ₂ t) (t : unitInterval) :
    loopConcat γ₁ γ₂ t = p₁.collaredTrans p₂ t := by
  have hext₁ (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : γ₁ r = p₁.extend r := by
    rw [Path.extend_apply _ hr, hp₁]
  have hext₂ (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : γ₂ r = p₂.extend r := by
    rw [Path.extend_apply _ hr, hp₂]
  have hβ (r : ℝ) : Real.smoothTransition r ∈ Icc (0 : ℝ) 1 :=
    unitInterval.coe_smoothTransition r ▸ (unitInterval.smoothTransition r).property
  rcases le_or_gt (t : ℝ) (1 / 2) with ht | ht
  · rw [Path.collaredTrans_apply_of_le _ _ ht, loopConcat_of_le _ _ t.property.1 ht,
      hext₁ _ (hβ _)]
  rcases t.property.2.lt_or_eq with ht₁ | ht₁
  · rw [Path.collaredTrans_apply_of_lt _ _ ht, loopConcat_of_lt _ _ ht ht₁, hext₂ _ (hβ _)]
  · rw [show t = 1 from Subtype.ext ht₁, Path.target, Set.Icc.coe_one, loopConcat_one,
      hext₁ 0 ⟨le_rfl, zero_le_one⟩, Path.extend_zero]

/-- A loop `r` that agrees on `[0, 1]` with the loop concatenation of two curves `γ₁` and `γ₂` is
homotopic, relative to its endpoints, to the concatenation `p₁.trans p₂` of paths that agree with
`γ₁` and `γ₂` on `[0, 1]`. -/
theorem homotopic_trans_of_apply_eq_loopConcat [TopologicalSpace X] {x y : X} {γ₁ γ₂ : ℝ → X}
    {p₁ : Path x y} {p₂ : Path y x} {r : Path x x} (hp₁ : ∀ t : unitInterval, p₁ t = γ₁ t)
    (hp₂ : ∀ t : unitInterval, p₂ t = γ₂ t)
    (hr : ∀ t : unitInterval, r t = loopConcat γ₁ γ₂ t) : r.Homotopic (p₁.trans p₂) := by
  obtain rfl : r = p₁.collaredTrans p₂ := Path.ext <| funext fun t ↦
    (hr t).trans (loopConcat_apply_eq_collaredTrans hp₁ hp₂ t)
  exact Path.Homotopic.collaredTrans p₁ p₂

end Loop

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞}

/-- The loop concatenation of two `C^n` curves `γ₁` and `γ₂` with `γ₁ 1 = γ₂ 0` and
`γ₂ 1 = γ₁ 0` is `C^n`. -/
theorem _root_.ContMDiff.loopConcat {γ₁ γ₂ : ℝ → M} (hγ₁ : ContMDiff 𝓘(ℝ, ℝ) I n γ₁)
    (hγ₂ : ContMDiff 𝓘(ℝ, ℝ) I n γ₂) (h₁ : γ₁ 1 = γ₂ 0) (h₂ : γ₂ 1 = γ₁ 0) :
    ContMDiff 𝓘(ℝ, ℝ) I n (loopConcat γ₁ γ₂) :=
  (contMDiff_loopwiseTrans (hγ₁.comp contDiff_snd.contMDiff) (hγ₂.comp contDiff_snd.contMDiff)
    (fun _ ↦ h₁) fun _ ↦ h₂).comp (contDiff_const.prodMk contDiff_id).contMDiff

end SymplecticGeometry

namespace Path

open SymplecticGeometry

variable {F G M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  [TopologicalSpace M] [ChartedSpace G M] [IsManifold J ∞ M] [BoundarylessManifold J M]
  [T2Space M] {x : M}

/-- **Smooth periodic representatives of loops.** Every loop `p` at `x` in a Hausdorff manifold
without boundary points is homotopic, relative to its endpoints, to a loop `q` that agrees on
`[0, 1]` with a `C^n` `1`-periodic curve `γ : ℝ → M`. -/
theorem exists_homotopic_contMDiff_periodic (n : ℕ∞) (p : Path x x) :
    ∃ γ : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) J n γ ∧ Periodic γ 1 ∧
      ∃ q : Path x x, (∀ t : unitInterval, q t = γ t) ∧ p.Homotopic q := by
  obtain ⟨p', hp, hs⟩ := p.exists_homotopic_contMDiff_extend (J := J) n
  have hext (t : unitInterval) : p' t = p'.extend t := (p'.extend_extends' t).symm
  refine ⟨loopConcat p'.extend fun _ ↦ x, hs.loopConcat contMDiff_const (by simp) (by simp),
    loopConcat_periodic _ _, p'.collaredTrans (refl x),
    fun t ↦ (loopConcat_apply_eq_collaredTrans hext (fun _ ↦ rfl) t).symm, ?_⟩
  exact hp.trans ((Homotopic.trans_refl p').symm.trans
    (Homotopic.collaredTrans p' (refl x)).symm)

end Path

namespace FundamentalGroup

variable {F G M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  [TopologicalSpace M] [ChartedSpace G M] [IsManifold J ∞ M] [BoundarylessManifold J M]
  [T2Space M] {x : M}

/-- Every element of the fundamental group at `x` of a Hausdorff manifold without boundary points
is the class of a loop at `x` that agrees on `[0, 1]` with a `C^n` `1`-periodic curve. -/
theorem exists_contMDiff_periodic_rep (n : ℕ∞) (g : FundamentalGroup M x) :
    ∃ γ : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) J n γ ∧ Periodic γ 1 ∧ ∃ q : Path x x,
      (∀ t : unitInterval, q t = γ t) ∧ fromPath (Path.Homotopic.Quotient.mk q) = g := by
  obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
  obtain ⟨γ, hγ, hγp, q, hq, hpq⟩ := p.exists_homotopic_contMDiff_periodic (J := J) n
  exact ⟨γ, hγ, hγp, q, hq, by rw [← Path.Homotopic.Quotient.eq.2 hpq, hp]⟩

end FundamentalGroup

namespace TauCeti.HurewiczOne

variable {F G : Type*} {M : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  [TopologicalSpace M] [ChartedSpace G M] [IsManifold J ∞ M] [BoundarylessManifold J M]
  [T2Space M] [PathConnectedSpace M]

/-- Every class of the first singular homology group `H₁(M; ℤ)` of a path-connected Hausdorff
manifold without boundary points is the class of a loop at any given point `x` that agrees on
`[0, 1]` with a `C^n` `1`-periodic curve. -/
theorem exists_contMDiff_periodic_loopClass_eq (n : ℕ∞) (x : M)
    (c : ((singularChains ℤ).obj (TopCat.of M)).homology 1) :
    ∃ γ : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) J n γ ∧ Periodic γ 1 ∧ ∃ q : Path x x,
      (∀ t : unitInterval, q t = γ t) ∧
        H₁AddEquivHomology ℤ (TopCat.of M) (loopClass ℤ q) = c := by
  obtain ⟨a, rfl⟩ := (hurewiczHomologyAddEquiv (X := TopCat.of M) x (.refl ℤ)).surjective c
  obtain ⟨g, rfl⟩ := Group.Abelianization.exists_eq_ofMul_of a
  obtain ⟨γ, hγ, hγp, q, hq, rfl⟩ :=
    FundamentalGroup.exists_contMDiff_periodic_rep (J := J) n g
  exact ⟨γ, hγ, hγp, q, hq, (hurewiczHomologyAddEquiv_ofMul_of_mk (X := TopCat.of M) _ q).symm⟩

end TauCeti.HurewiczOne
