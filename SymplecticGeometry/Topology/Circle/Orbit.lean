/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.GroupTheory.GroupAction.SubMulAction
public import Mathlib.Topology.Algebra.MulAction
public import Mathlib.Topology.Homeomorph.Defs
public import SymplecticGeometry.Topology.Algebra.GroupAction.Orbit
import Mathlib.Analysis.Complex.Tietze
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Group.Circle
import TauCeti.Analysis.Normed.Module.Normalize
import TauCeti.Topology.Algebra.ConstMulAction
import TauCeti.Topology.Algebra.GroupAction.CharacterAverage
import SymplecticGeometry.Topology.Algebra.MulAction
import Mathlib.Topology.Homeomorph.Lemmas
import TauCeti.Analysis.Complex.Circle.Basic

/-!
# Circle actions near an orbit

Let `Circle` act continuously on a locally compact Hausdorff space `X`, let `p : X`, and let
`n = Nat.card (stabilizer Circle p)`: the order of the stabilizer if it is finite, and `0` if it
is infinite. Every element of the stabilizer is an `n`-th root of unity, so `z • p ↦ z ^ n` is a
well defined function on the orbit of `p`. This file extends it to an invariant compact
neighbourhood of the orbit as a map to `Circle` that is equivariant of weight `n`
(`exists_continuousMap_circle_pow_equivariant_orbit`). For an infinite stabilizer the map is
invariant.

The proof follows Pardon's proof of [Pardon2016, Lemma 8.1.3], which cites Tietze and averaging.
The function on the orbit is `Circle.orbitPow`. It is continuous since the orbit map of a compact
group into a Hausdorff space is a quotient map onto the orbit (`MulAction.isQuotientMap_toOrbit`).
It extends to an invariant compact neighbourhood by Tietze's theorem
(`ContinuousMap.exists_restrict_eq`). Its average against the character `z ↦ z ^ n` (Tau Ceti's
`TauCeti.characterAverage`) is equivariant of weight `n` and equal to `1` at `p`, so it does not
vanish on a smaller invariant compact neighbourhood
(`MulAction.exists_isCompact_subMulAction_mem_nhdsSet`), where dividing by its norm gives the
map. These steps adapt the proof of Tau Ceti's
`TauCeti.exists_continuousOn_smul_eq_mul_of_stabilizer_eq_bot`, which does the same for a torus
acting with trivial stabilizer on a normal space; here the stabilizer is arbitrary, and local
compactness gives the compact neighbourhood on which Tietze's theorem applies.

When the stabilizer is finite, it is the group of `n`-th roots of unity of `Circle` (Tau Ceti's
`Circle.mem_iff_pow_natCard_eq_one`), so `a • p = b • p` exactly when `a ^ n = b ^ n`
(`Circle.smul_eq_smul_iff_pow_eq_pow`). Then `Circle.orbitPow` is a continuous bijection from the
compact orbit onto `Circle`, hence a homeomorphism, whose inverse `Circle.orbitHomeomorph` sends
`z ^ n` to `z • p`. Composed with the map of weight `n`, the inverse is a continuous
equivariant retraction of the neighbourhood onto the orbit (`exists_equivariant_retraction_orbit`),
as in the same proof of Pardon.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Lemma 8.1.3
-/

public section

noncomputable section

open MulAction Set Topology Pointwise

namespace Circle

variable {X : Type*} [MulAction Circle X]

/-- If the stabilizer of `p` is finite, of order `n`, then `a • p = b • p` if and only if
`a ^ n = b ^ n`: the stabilizer is the group of `n`-th roots of unity. -/
theorem smul_eq_smul_iff_pow_eq_pow (p : X) [Finite (stabilizer Circle p)] (a b : Circle) :
    a • p = b • p ↔ a ^ Nat.card (stabilizer Circle p) = b ^ Nat.card (stabilizer Circle p) := by
  rw [← inv_smul_eq_iff, smul_smul, ← mem_stabilizer_iff, Circle.mem_iff_pow_natCard_eq_one,
    mul_pow, inv_pow, inv_mul_eq_one, eq_comm]

/-- If `a • p = b • p`, then `a ^ n = b ^ n` for `n = Nat.card (stabilizer Circle p)`, which is
the order of the stabilizer if it is finite and `0` if it is infinite. -/
theorem pow_eq_pow_of_smul_eq_smul {p : X} {a b : Circle} (h : a • p = b • p) :
    a ^ Nat.card (stabilizer Circle p) = b ^ Nat.card (stabilizer Circle p) := by
  cases finite_or_infinite (stabilizer Circle p)
  · exact (smul_eq_smul_iff_pow_eq_pow p a b).1 h
  · rw [Nat.card_eq_zero_of_infinite, pow_zero, pow_zero]

variable [TopologicalSpace X] [ContinuousSMul Circle X] [T2Space X]

/-- For a continuous action of `Circle` on a Hausdorff space, the continuous map
`orbit Circle p → Circle` that sends `z • p` to `z ^ n`, for `n = Nat.card (stabilizer Circle p)`.
It is well defined by `pow_eq_pow_of_smul_eq_smul`, and continuous since the orbit map is a
quotient map. -/
def orbitPow (p : X) : C(orbit Circle p, Circle) :=
  (isQuotientMap_toOrbit p).lift (f := ⟨toOrbit Circle p, continuous_toOrbit p⟩)
    ⟨(· ^ Nat.card (stabilizer Circle p)), continuous_pow _⟩
    -- The `show` keeps the hypothesis in the form `IsQuotientMap.lift` takes; without it the
    -- function is elaborated against the unfolded statement and `IsQuotientMap.lift_comp` no
    -- longer rewrites `orbitPow` in `orbitPow_toOrbit`.
    (show Function.FactorsThrough _ _ from fun _ _ h ↦
      pow_eq_pow_of_smul_eq_smul (by simpa using congrArg Subtype.val h))

@[simp]
theorem orbitPow_toOrbit (p : X) (z : Circle) :
    orbitPow p (toOrbit Circle p z) = z ^ Nat.card (stabilizer Circle p) := by
  rw [← ContinuousMap.coe_mk (toOrbit Circle p) (continuous_toOrbit p), ← ContinuousMap.comp_apply,
    orbitPow, IsQuotientMap.lift_comp, ContinuousMap.coe_mk]

/-- `orbitPow` is equivariant of weight `n = Nat.card (stabilizer Circle p)`:
`orbitPow p (g • x) = g ^ n * orbitPow p x`. -/
theorem orbitPow_smul (p : X) (g : Circle) (x : orbit Circle p) :
    orbitPow p (g • x) = g ^ Nat.card (stabilizer Circle p) * orbitPow p x := by
  obtain ⟨a, rfl⟩ := toOrbit_surjective p x
  rw [← toOrbit_mul, orbitPow_toOrbit, orbitPow_toOrbit, mul_pow]

/-- If the stabilizer of `p` is finite, then `z • p ↦ z ^ n` is a bijection from the orbit of `p`
onto `Circle`. -/
theorem orbitPow_bijective (p : X) [Finite (stabilizer Circle p)] :
    Function.Bijective (orbitPow p) := by
  have : NeZero (Nat.card (stabilizer Circle p)) := ⟨Nat.card_pos.ne'⟩
  refine ⟨fun x y hxy ↦ ?_, fun w ↦ ?_⟩
  · obtain ⟨a, rfl⟩ := toOrbit_surjective p x
    obtain ⟨b, rfl⟩ := toOrbit_surjective p y
    rw [orbitPow_toOrbit, orbitPow_toOrbit] at hxy
    exact Subtype.ext (by simpa using (smul_eq_smul_iff_pow_eq_pow p a b).2 hxy)
  · obtain ⟨z, hz⟩ := (Circle.isQuotientCoveringMap_npow (Nat.card (stabilizer Circle p)))
      |>.toIsQuotientMap.surjective w
    exact ⟨toOrbit Circle p z, (orbitPow_toOrbit p z).trans hz⟩

/-- For a continuous action of `Circle` on a Hausdorff space and a point `p` whose stabilizer is
finite, of order `n`, the homeomorphism from `Circle` onto the orbit of `p` that sends `z ^ n` to
`z • p`. -/
def orbitHomeomorph (p : X) [Finite (stabilizer Circle p)] : Circle ≃ₜ orbit Circle p :=
  have : CompactSpace (orbit Circle p) := isCompact_iff_compactSpace.1 (TauCeti.isCompact_orbit p)
  (Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ (orbitPow_bijective p))
    (orbitPow p).continuous).symm

@[simp]
theorem orbitHomeomorph_symm_apply (p : X) [Finite (stabilizer Circle p)] (x : orbit Circle p) :
    (orbitHomeomorph p).symm x = orbitPow p x :=
  (rfl)

@[simp]
theorem orbitPow_orbitHomeomorph (p : X) [Finite (stabilizer Circle p)] (w : Circle) :
    orbitPow p (orbitHomeomorph p w) = w := by
  rw [← orbitHomeomorph_symm_apply, Homeomorph.symm_apply_apply]

@[simp]
theorem orbitHomeomorph_orbitPow (p : X) [Finite (stabilizer Circle p)] (x : orbit Circle p) :
    orbitHomeomorph p (orbitPow p x) = x := by
  rw [← orbitHomeomorph_symm_apply, Homeomorph.apply_symm_apply]

theorem orbitHomeomorph_pow (p : X) [Finite (stabilizer Circle p)] (z : Circle) :
    orbitHomeomorph p (z ^ Nat.card (stabilizer Circle p)) = toOrbit Circle p z := by
  rw [← Homeomorph.eq_symm_apply, orbitHomeomorph_symm_apply, orbitPow_toOrbit]

/-- `orbitHomeomorph` is equivariant of weight `n = Nat.card (stabilizer Circle p)`: it sends
`g ^ n * w` to `g • orbitHomeomorph p w`. -/
theorem orbitHomeomorph_pow_mul (p : X) [Finite (stabilizer Circle p)] (g w : Circle) :
    orbitHomeomorph p (g ^ Nat.card (stabilizer Circle p) * w) = g • orbitHomeomorph p w := by
  rw [← Homeomorph.eq_symm_apply, orbitHomeomorph_symm_apply, orbitPow_smul,
    orbitPow_orbitHomeomorph]

end Circle

namespace SymplecticGeometry

variable {X : Type*} [MulAction Circle X] [TopologicalSpace X] [ContinuousSMul Circle X]

/-- The first two steps: a Tietze extension of `z • p ↦ z ^ n` to an invariant compact
neighbourhood `K₀` of the orbit, averaged against the character `z ↦ z ^ n`, is a continuous
function `A : K₀ → ℂ` with `A (g • y) = g ^ n * A y` and `A p = 1`. -/
private theorem exists_continuousMap_complex_pow_equivariant_orbit [LocallyCompactSpace X]
    [T2Space X] (p : X) :
    ∃ K₀ : SubMulAction Circle X, (K₀ : Set X) ∈ 𝓝ˢ (orbit Circle p) ∧ ∃ hp : p ∈ K₀,
      ∃ A : C(K₀, ℂ), (∀ (g : Circle) (y : K₀),
        A (g • y) = (g : ℂ) ^ Nat.card (stabilizer Circle p) * A y) ∧ A ⟨p, hp⟩ = 1 := by
  set n := Nat.card (stabilizer Circle p)
  have hO : IsCompact (orbit Circle p) := TauCeti.isCompact_orbit p
  obtain ⟨K₀, hK₀, hOK₀, -⟩ :=
    exists_isCompact_subMulAction_mem_nhdsSet (G := Circle) hO isOpen_univ
      (subset_univ _) fun _ _ _ ↦ mem_univ _
  have : CompactSpace K₀ := isCompact_iff_compactSpace.1 hK₀
  have hOcl : IsClosed (Subtype.val ⁻¹' orbit Circle p : Set K₀) :=
    hO.isClosed.preimage continuous_subtypeVal
  obtain ⟨F, hF⟩ := ContinuousMap.exists_restrict_eq hOcl
    ⟨fun y ↦ (Circle.orbitPow p ⟨y.val.val, y.property⟩ : ℂ), continuous_subtypeVal.comp
      ((Circle.orbitPow p).continuous.comp
        ((continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _))⟩
  have hFO (y : K₀) (hy : (y : X) ∈ orbit Circle p) : F y = Circle.orbitPow p ⟨y, hy⟩ :=
    DFunLike.congr_fun hF ⟨y, hy⟩
  let χ : Circle →* Circle := powMonoidHom n
  have hpK₀ : p ∈ K₀ := subset_of_mem_nhdsSet hOK₀ (mem_orbit_self p)
  refine ⟨K₀, hOK₀, hpK₀,
    ⟨TauCeti.characterAverage χ F, TauCeti.continuous_characterAverage (continuous_pow n)
      F.continuous⟩, fun g y ↦ ?_, TauCeti.characterAverage_eq_one χ fun t ↦ ?_⟩
  · simp only [ContinuousMap.coe_mk, TauCeti.characterAverage_smul, χ, powMonoidHom_apply,
      Circle.coe_pow]
  · rw [hFO _ (mem_orbit p t)]
    have : (⟨((t • ⟨p, hpK₀⟩ : K₀) : X), mem_orbit p t⟩ : orbit Circle p) = toOrbit Circle p t :=
      Subtype.ext ((SubMulAction.val_smul t _).trans (coe_toOrbit p t).symm)
    rw [this, Circle.orbitPow_toOrbit, powMonoidHom_apply]

/-- **An equivariant circle-valued map of weight `n` near an orbit.** Let `Circle` act
continuously on a locally compact Hausdorff space `X`, let `p : X`, and let
`n = Nat.card (stabilizer Circle p)`: the order of the stabilizer of `p` if it is finite, and `0`
otherwise. Then the orbit of `p` has a compact invariant neighbourhood `K` with a continuous map
`f : K → Circle` such that `f (g • x) = g ^ n * f x` for all `g` and `x`, and `f p = 1`; so
`f (z • p) = z ^ n`. This is the first step of the proof of [Pardon2016, Lemma 8.1.3], which
assumes the stabilizer finite; for an infinite stabilizer, `n = 0` and the statement is
elementary. -/
theorem exists_continuousMap_circle_pow_equivariant_orbit [LocallyCompactSpace X] [T2Space X]
    (p : X) :
    ∃ K : SubMulAction Circle X, IsCompact (K : Set X) ∧ (K : Set X) ∈ 𝓝ˢ (orbit Circle p) ∧
      ∃ f : C(K, Circle), (∀ (g : Circle) (x : K),
        f (g • x) = g ^ Nat.card (stabilizer Circle p) * f x) ∧ ∀ x : K, (x : X) = p → f x = 1 := by
  set n := Nat.card (stabilizer Circle p)
  have hO : IsCompact (orbit Circle p) := TauCeti.isCompact_orbit p
  obtain ⟨K₀, hOK₀, hpK₀, A, hAsmul, hAp⟩ := exists_continuousMap_complex_pow_equivariant_orbit p
  -- The open invariant set `W` where `A` does not vanish, and `K` inside it.
  have hint (g : Circle) {x : X} (hx : x ∈ interior (K₀ : Set X)) :
      g • x ∈ interior (K₀ : Set X) :=
    (isOpenMap_smul g).mapsTo_interior (fun _ ↦ K₀.smul_mem g) hx
  let W : Set X := ((↑) : interior (K₀ : Set X) → X) ''
    {y | A (inclusion interior_subset y) ≠ 0}
  have hmemW (x : X) : x ∈ W ↔ ∃ hx : x ∈ interior (K₀ : Set X), A ⟨x, interior_subset hx⟩ ≠ 0 :=
    ⟨fun ⟨y, hy, e⟩ ↦ e ▸ ⟨y.property, hy⟩, fun ⟨hx, h⟩ ↦ ⟨⟨x, hx⟩, h, rfl⟩⟩
  have hW : IsOpen W := isOpen_interior.isOpenMap_subtypeVal _
    (isOpen_ne_fun (A.continuous.comp (continuous_inclusion _)) continuous_const)
  have hOW : orbit Circle p ⊆ W := by
    rintro _ ⟨z, rfl⟩
    refine (hmemW _).2 ⟨subset_interior_iff_mem_nhdsSet.2 hOK₀ (mem_orbit p z), ?_⟩
    rw [← SetLike.mk_smul_mk (s := K₀) z p hpK₀, hAsmul, hAp, mul_one]
    exact pow_ne_zero _ (Circle.coe_ne_zero z)
  have hWinv (g : Circle) (x : X) (hx : x ∈ W) : g • x ∈ W := by
    obtain ⟨hx, h⟩ := (hmemW x).1 hx
    refine (hmemW _).2 ⟨hint g hx, ?_⟩
    rw [← SetLike.mk_smul_mk (s := K₀) g x (interior_subset hx), hAsmul]
    exact mul_ne_zero (pow_ne_zero _ (Circle.coe_ne_zero g)) h
  obtain ⟨K, hK, hOK, hKW⟩ := exists_isCompact_subMulAction_mem_nhdsSet hO hW hOW hWinv
  have hKK₀ : (K : Set X) ⊆ K₀ := fun x hx ↦ interior_subset ((hmemW x).1 (hKW hx)).1
  let B : K → ℂ := fun x ↦ A (inclusion hKK₀ x)
  have hB : Continuous B := A.continuous.comp (continuous_inclusion hKK₀)
  have hB0 (x : K) : B x ≠ 0 := ((hmemW x).1 (hKW x.property)).2
  -- `f` is `B` divided by its norm, as a map to the unit sphere of `ℂ`, which is `Circle`.
  obtain ⟨f, hf⟩ : ∃ f : C(K, Circle), ∀ x, (f x : ℂ) = B x / ‖B x‖ :=
    ⟨TauCeti.normalizeToSphere B hB hB0, fun x ↦
      (TauCeti.coe_normalizeToSphere_apply B hB hB0 x).trans (NormedSpace.normalize_eq_div_norm _)⟩
  refine ⟨K, hK, hOK, f, fun g x ↦ Circle.ext ?_, fun x hx ↦ Circle.ext ?_⟩
  · have hBg : B (g • x) = (g : ℂ) ^ n * B x := by
      rw [← hAsmul]
      exact congrArg A (Subtype.ext (by simp))
    simp [hf, hBg, mul_div_assoc]
  · have hBp : B x = 1 := (congrArg A (Subtype.ext hx)).trans hAp
    simp [hf, hBp]

/-- **An equivariant retraction onto an orbit with finite stabilizer.** Let `Circle` act
continuously on a locally compact Hausdorff space `X`, and let `p : X` have a finite stabilizer.
Then the orbit of `p` has a compact invariant neighbourhood `K` with a continuous equivariant map
`r : K → orbit Circle p` that is the identity on the orbit. This is the retraction in the proof
of [Pardon2016, Lemma 8.1.3]: for `f : K → Circle` equivariant of weight `n`, the order of the
stabilizer (`exists_continuousMap_circle_pow_equivariant_orbit`), `r x = z • p` for any `z` with
`z ^ n = f x`. -/
theorem exists_equivariant_retraction_orbit [LocallyCompactSpace X] [T2Space X] (p : X)
    [Finite (stabilizer Circle p)] :
    ∃ K : SubMulAction Circle X, IsCompact (K : Set X) ∧ (K : Set X) ∈ 𝓝ˢ (orbit Circle p) ∧
      ∃ r : C(K, orbit Circle p), (∀ (g : Circle) (x : K), r (g • x) = g • r x) ∧
        ∀ x : K, (x : X) ∈ orbit Circle p → (r x : X) = x := by
  have : NeZero (Nat.card (stabilizer Circle p)) := ⟨Nat.card_pos.ne'⟩
  obtain ⟨K, hK, hOK, f, hf, hfp⟩ := exists_continuousMap_circle_pow_equivariant_orbit p
  refine ⟨K, hK, hOK, (Circle.orbitHomeomorph p).toContinuousMap.comp f, fun g x ↦ ?_,
    fun x hx ↦ ?_⟩
  · rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply, Homeomorph.coe_toContinuousMap, hf,
      Circle.orbitHomeomorph_pow_mul]
  · obtain ⟨z, hz⟩ := hx
    have hpK : p ∈ K := subset_of_mem_nhdsSet hOK (mem_orbit_self p)
    have hzp : z • p = ((z • (⟨p, hpK⟩ : K) : K) : X) :=
      (SubMulAction.val_smul (p := K) z ⟨p, hpK⟩).symm
    have hx : x = z • (⟨p, hpK⟩ : K) := Subtype.ext (hz.symm.trans hzp)
    rw [ContinuousMap.comp_apply, Homeomorph.coe_toContinuousMap, hx, hf, hfp _ rfl, mul_one,
      Circle.orbitHomeomorph_pow, coe_toOrbit]
    exact hzp

end SymplecticGeometry

end
