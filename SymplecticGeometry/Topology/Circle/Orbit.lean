/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.GroupTheory.GroupAction.SubMulAction
import Mathlib.Analysis.Complex.Tietze
import Mathlib.MeasureTheory.Group.Circle
import Mathlib.Topology.Algebra.MulAction
import SymplecticGeometry.Geometry.Manifold.GroupAction.Average
import SymplecticGeometry.Topology.Algebra.MulAction

/-!
# Circle actions near an orbit with finite stabilizer

Let `Circle` act continuously on a locally compact Hausdorff space `X`, and let `p : X` have a
finite stabilizer, of order `n`. Then the stabilizer consists of `n`-th roots of unity, so
`z • p ↦ z ^ n` is a well defined function on the orbit of `p`. This file extends it to an
invariant compact neighbourhood of the orbit as a map to `Circle` that is equivariant of weight
`n` (`exists_continuousMap_circle_pow_equivariant_orbit`).

The proof follows Pardon's proof of [Pardon2016, Lemma 8.1.3], which cites Tietze and averaging.
The function on the orbit is continuous since the orbit map of a compact group into a Hausdorff
space is a quotient map onto the orbit. It extends to an invariant compact neighbourhood by
Tietze's theorem (`ContinuousMap.exists_restrict_eq`). Its orbit average twisted by the character
`z ↦ z ^ n` (`SymplecticGeometry.twistedOrbitAverage`) is equivariant of weight `n` and still
agrees with it on the orbit, so it does not vanish on a smaller invariant compact neighbourhood
(`MulAction.exists_isCompact_subMulAction_mem_nhdsSet`), where dividing by its norm gives the
map.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Lemma 8.1.3
-/

public section

noncomputable section

open MulAction Set Topology Pointwise

namespace SymplecticGeometry

variable {X : Type*} [MulAction Circle X]

/-- The function `z • p ↦ z ^ n` on the orbit of `p`, extended by zero, for `n` the order of the
stabilizer of `p`. -/
private def orbitPow (p : X) (x : X) : ℂ :=
  open Classical in
  if h : x ∈ orbit Circle p then (h.choose : ℂ) ^ Nat.card (stabilizer Circle p) else 0

private theorem orbitPow_smul (p : X) [Finite (stabilizer Circle p)] (z : Circle) :
    orbitPow p (z • p) = (z : ℂ) ^ Nat.card (stabilizer Circle p) := by
  have h : z • p ∈ orbit Circle p := mem_orbit p z
  have hc : h.choose • p = z • p := h.choose_spec
  rw [orbitPow, dite_eq_left_of_eq_true (eq_true h), ← Circle.coe_pow, ← Circle.coe_pow,
    Circle.coe_inj]
  -- `z⁻¹ * h.choose` fixes `p`, so its power to the order of the stabilizer is `1`.
  have hs : z⁻¹ * h.choose ∈ stabilizer Circle p := by
    rw [mem_stabilizer_iff, mul_smul, hc, inv_smul_smul]
  have := congrArg Subtype.val (pow_card_eq_one' (x := (⟨_, hs⟩ : stabilizer Circle p)))
  rw [SubgroupClass.coe_pow, OneMemClass.coe_one, mul_pow, inv_pow, inv_mul_eq_one] at this
  exact this.symm

variable [TopologicalSpace X] [ContinuousSMul Circle X]

private theorem continuousOn_orbitPow [T2Space X] (p : X) [Finite (stabilizer Circle p)] :
    ContinuousOn (orbitPow p) (orbit Circle p) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let q : Circle → orbit Circle p := fun z ↦ ⟨z • p, mem_orbit p z⟩
  have hq : Topology.IsQuotientMap q :=
    .of_surjective_continuous (fun ⟨_, z, hz⟩ ↦ ⟨z, Subtype.ext hz⟩)
      ((continuous_id.smul continuous_const).subtype_mk _)
  refine hq.continuous_iff.2 ?_
  have : (orbit Circle p).domRestrict (orbitPow p) ∘ q =
      fun z : Circle ↦ (z : ℂ) ^ Nat.card (stabilizer Circle p) :=
    funext fun z ↦ orbitPow_smul p z
  rw [this]
  exact continuous_subtypeVal.pow _

/-- **An equivariant circle-valued map of weight `n` near an orbit.** Let `Circle` act
continuously on a locally compact Hausdorff space `X`, and let the stabilizer of `p : X` be
finite, of order `n`. Then the orbit of `p` has a compact invariant neighbourhood `K` with a
continuous map `f : K → Circle` such that `f (g • x) = g ^ n * f x` for all `g` and `x`, and
`f p = 1`. In particular `f (z • p) = z ^ n`. This is the first step of the proof of
[Pardon2016, Lemma 8.1.3]. -/
theorem exists_continuousMap_circle_pow_equivariant_orbit [LocallyCompactSpace X] [T2Space X]
    (p : X) [Finite (stabilizer Circle p)] :
    ∃ K : SubMulAction Circle X, IsCompact (K : Set X) ∧ (K : Set X) ∈ 𝓝ˢ (orbit Circle p) ∧
      ∃ f : C(K, Circle), (∀ (g : Circle) (x : K),
        f (g • x) = g ^ Nat.card (stabilizer Circle p) * f x) ∧ ∀ x : K, (x : X) = p → f x = 1 := by
  set n := Nat.card (stabilizer Circle p) with hn
  have hO : IsCompact (orbit Circle p) :=
    isCompact_range (continuous_id.smul continuous_const : Continuous fun z : Circle ↦ z • p)
  -- A compact invariant neighbourhood `K₀` of the orbit, and a Tietze extension `F` to it.
  obtain ⟨K₀, hK₀, hOK₀, -⟩ :=
    exists_isCompact_subMulAction_mem_nhdsSet (G := Circle) hO isOpen_univ
      (subset_univ _) fun _ _ _ ↦ mem_univ _
  have : CompactSpace K₀ := isCompact_iff_compactSpace.1 hK₀
  have hOcl : IsClosed (Subtype.val ⁻¹' orbit Circle p : Set K₀) :=
    hO.isClosed.preimage continuous_subtypeVal
  obtain ⟨F, hF⟩ := ContinuousMap.exists_restrict_eq hOcl
    ⟨fun y ↦ orbitPow p y.val.val, ((continuousOn_orbitPow p).comp_continuous
      (continuous_subtypeVal.comp continuous_subtypeVal) fun y ↦ y.property)⟩
  have hFO (y : K₀) (hy : (y : X) ∈ orbit Circle p) : F y = orbitPow p y :=
    DFunLike.congr_fun hF ⟨y, hy⟩
  -- The twisted orbit average `A` of `F`.
  let χ : Circle →* Circle := powMonoidHom n
  let A : K₀ → ℂ := twistedOrbitAverage χ F
  have hA : Continuous A := (continuous_pow n).twistedOrbitAverage F.continuous
  have hAsmul (g : Circle) (y : K₀) : A (g • y) = (g : ℂ) ^ n * A y := by
    simp only [A, twistedOrbitAverage_smul, smul_eq_mul, χ, powMonoidHom_apply, Circle.coe_pow]
  have hAO (z : Circle) (hz : z • p ∈ K₀) : A ⟨z • p, hz⟩ = (z : ℂ) ^ n := by
    have hF' (g : Circle) : F (g • ⟨z • p, hz⟩) = (χ g : ℂ) • F ⟨z • p, hz⟩ := by
      rw [hFO ⟨z • p, hz⟩ (mem_orbit p z), hFO (g • ⟨z • p, hz⟩) ⟨g * z, mul_smul g z p⟩]
      simp only [SubMulAction.val_smul, smul_smul, orbitPow_smul, χ, powMonoidHom_apply,
        Circle.coe_pow, Circle.coe_mul, mul_pow, smul_eq_mul, ← hn]
    exact (twistedOrbitAverage_eq_of_smul_eq hF').trans (by rw [hFO _ (mem_orbit p z),
      orbitPow_smul])
  -- The open invariant set `W` where `A` does not vanish, and `K` inside it.
  have hint (g : Circle) {x : X} (hx : x ∈ interior (K₀ : Set X)) :
      g • x ∈ interior (K₀ : Set X) := by
    refine interior_mono ?_ (by rw [interior_smul g]; exact smul_mem_smul_set hx)
    rintro _ ⟨y, hy, rfl⟩
    exact K₀.smul_mem g hy
  let W : Set X := ((↑) : interior (K₀ : Set X) → X) ''
    {y | A (inclusion interior_subset y) ≠ 0}
  have hmemW (x : X) : x ∈ W ↔ ∃ hx : x ∈ interior (K₀ : Set X), A ⟨x, interior_subset hx⟩ ≠ 0 :=
    ⟨fun ⟨y, hy, e⟩ ↦ e ▸ ⟨y.property, hy⟩, fun ⟨hx, h⟩ ↦ ⟨⟨x, hx⟩, h, rfl⟩⟩
  have hW : IsOpen W := isOpen_interior.isOpenMap_subtypeVal _
    (isOpen_ne_fun (hA.comp (continuous_inclusion _)) continuous_const)
  have hOW : orbit Circle p ⊆ W := by
    rintro _ ⟨z, rfl⟩
    have hz : z • p ∈ interior (K₀ : Set X) :=
      subset_interior_iff_mem_nhdsSet.2 hOK₀ (mem_orbit p z)
    exact (hmemW _).2 ⟨hz, by rw [hAO]; exact pow_ne_zero _ (Circle.coe_ne_zero z)⟩
  have hgK₀ (g : Circle) (x : X) (hx : x ∈ K₀) :
      (⟨g • x, K₀.smul_mem g hx⟩ : K₀) = g • ⟨x, hx⟩ := Subtype.ext (K₀.val_smul g ⟨x, hx⟩).symm
  have hWinv (g : Circle) (x : X) (hx : x ∈ W) : g • x ∈ W := by
    obtain ⟨hx, h⟩ := (hmemW x).1 hx
    refine (hmemW _).2 ⟨hint g hx, ?_⟩
    rw [hgK₀ g x (interior_subset hx), hAsmul]
    exact mul_ne_zero (pow_ne_zero _ (Circle.coe_ne_zero g)) h
  obtain ⟨K, hK, hOK, hKW⟩ := exists_isCompact_subMulAction_mem_nhdsSet hO hW hOW hWinv
  have hKK₀ : (K : Set X) ⊆ K₀ := fun x hx ↦ interior_subset ((hmemW x).1 (hKW hx)).1
  let B : K → ℂ := fun x ↦ A (inclusion hKK₀ x)
  have hB : Continuous B := hA.comp (continuous_inclusion hKK₀)
  have hB0 (x : K) : B x ≠ 0 := ((hmemW x).1 (hKW x.property)).2
  -- `f` is `B` divided by its norm.
  obtain ⟨f, hf⟩ : ∃ f : C(K, Circle), ∀ x, (f x : ℂ) = B x / ‖B x‖ :=
    ⟨⟨fun x ↦ ⟨B x / ‖B x‖, mem_sphere_zero_iff_norm.2 (by simp [hB0 x])⟩,
      (hB.div (Complex.continuous_ofReal.comp hB.norm) fun x ↦ by simp [hB0 x]).subtype_mk _⟩,
      fun _ ↦ rfl⟩
  refine ⟨K, hK, hOK, f, fun g x ↦ Circle.ext ?_, fun x hx ↦ Circle.ext ?_⟩
  · have hBg : B (g • x) = (g : ℂ) ^ n * B x := by
      rw [← hAsmul]
      exact congrArg A (Subtype.ext (by simp))
    simp [hf, hBg, mul_div_assoc]
  · have hBp : B x = 1 := by
      have := hAO 1 (by simpa [hx] using hKK₀ x.property)
      simp only [one_smul, Circle.coe_one, one_pow] at this
      rw [← this]
      exact congrArg A (Subtype.ext hx)
    simp [hf, hBp]

end SymplecticGeometry

end
