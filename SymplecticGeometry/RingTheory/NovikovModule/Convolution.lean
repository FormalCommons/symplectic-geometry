/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.RingTheory.NovikovModule.Basic
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Group.Action.Sigma
import SymplecticGeometry.RingTheory.NovikovSeries.Finsum

/-!
# The convolution action of Novikov series on a completed module

Let an additive group `H` act on a type `S`, let `N : H →+ ℝ` be a period homomorphism and let
`F : S → ℝ` be a potential with `F (h +ᵥ p) = F p - N h`. Tau Ceti's completed module
`TauCeti.NovikovModule R F` consists of the coefficient functions on `S` with finitely many
nonzero coefficients above every potential level. A Novikov series `b` acts on it by
convolution,

`(b • x) p = ∑ᶠ h, b.coeff h * x (-h +ᵥ p)`.

For each `p` only finitely many `h` contribute, since `b` has finitely many nonzero coefficients
below each period level and `F (-h +ᵥ p) = F p + N h` is bounded above on the support of `x`;
and `b • x` is again a completed combination. This makes `NovikovModule R F` a module over
`NovikovSeries R H N` (`TauCeti.NovikovModule.convolutionModule`), with no assumption on the
orbits: there may be infinitely many, and they need not be torsors.

The associativity `(b * c) • x = b • c • x` is `TauCeti.NovikovSeries.finsum_coeff_mul_mul`
applied to the coefficient function of `x`. The proof that `b • x` is a completed combination
(`TauCeti.NovikovModule.finsum_coeff_mul_mem`) follows Tau Ceti's
`TauCeti.NovikovModule.finsum_mul_mem`.

Tau Ceti's `TauCeti.NovikovModule.module` is defined only when `S` is a finite union of torsors,
by transport along lift coordinates. On such an `S` the two structures agree
(`TauCeti.NovikovModule.convolutionModule_eq_module`). Neither is an instance, since they would
clash where both exist: install this one with `letI := NovikovModule.convolutionModule hF`.

## Main definitions

* `TauCeti.NovikovModule.convolutionModule`: the module structure given by convolution.

## Main results

* `TauCeti.NovikovModule.finite_setOfPred_coeff_ne_zero_and_ne_zero`: the finiteness behind the
  convolution.
* `TauCeti.NovikovModule.convolutionModule_smul_val`,
  `TauCeti.NovikovModule.convolutionModule_single_smul_val`: the coefficients of `b • x`, and of
  `single h c • x`.
* `TauCeti.NovikovModule.exists_of_convolutionModule_smul_val_ne_zero`: where `b • x` has a
  nonzero coefficient.
* `TauCeti.NovikovModule.isScalarTower_convolutionModule`: the action is compatible with the
  ground-ring action.
* `TauCeti.NovikovModule.convolutionModule_eq_module`: on a finite union of torsors the
  convolution action is Tau Ceti's `TauCeti.NovikovModule.module`. Its proof follows Tau Ceti's
  `TauCeti.NovikovModule.single_smul_apply`, reading a coefficient off `coordinates_smul`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], the Novikov rings and modules of §7.
-/

public section

noncomputable section

namespace TauCeti

namespace NovikovModule

variable {R H S : Type*} [Semiring R] [AddGroup H] [AddAction H S] {N : H →+ ℝ} {F : S → ℝ}

section Convolution

variable (hF : ∀ (h : H) (p : S), F (h +ᵥ p) = F p - N h)

include hF

/-- Translating a generator by `-h` raises its potential by the period of `h`. -/
theorem potential_neg_vadd (h : H) (p : S) : F (-h +ᵥ p) = F p + N h := by
  rw [hF, map_neg, sub_neg_eq_add]

/-- For a Novikov series `b`, a completed combination `x` and a generator `p`, only finitely many
`h` have both `b.coeff h` and the coefficient of `x` at `-h +ᵥ p` nonzero. -/
theorem finite_setOfPred_coeff_ne_zero_and_ne_zero (b : NovikovSeries R H N)
    (x : NovikovModule R F) (p : S) :
    {h | b.coeff h ≠ 0 ∧ x.val (-h +ᵥ p) ≠ 0}.Finite := by
  obtain ⟨M, hM⟩ := bddAbove_image_support x
  refine (b.finite_le (M - F p)).subset fun h hh => ⟨hh.1, ?_⟩
  have := hM ⟨_, hh.2, rfl⟩
  rw [potential_neg_vadd hF] at this
  linarith

/-- The terms of the convolution sum at a generator have finite support. -/
theorem hasFiniteSupport_coeff_mul (b : NovikovSeries R H N) (x : NovikovModule R F) (p : S) :
    Function.HasFiniteSupport fun h => b.coeff h * x.val (-h +ᵥ p) :=
  (finite_setOfPred_coeff_ne_zero_and_ne_zero hF b x p).subset fun _ hh =>
    ⟨left_ne_zero_of_mul hh, right_ne_zero_of_mul hh⟩

/-- The convolution of a Novikov series with a completed combination is again a completed
combination. -/
theorem finsum_coeff_mul_mem (b : NovikovSeries R H N) (x : NovikovModule R F) :
    (fun p => ∑ᶠ h, b.coeff h * x.val (-h +ᵥ p)) ∈ NovikovModule R F := by
  refine mem_iff.2 fun C => ?_
  refine (Set.Finite.biUnion (finite_gt x (C + b.order)) fun q _ =>
    (b.finite_lt (F q - C)).image (· +ᵥ q)).subset fun p hp => ?_
  obtain ⟨h, hh⟩ : ∃ h, b.coeff h * x.val (-h +ᵥ p) ≠ 0 := by
    by_contra! H
    exact hp.1 (finsum_eq_zero_of_forall_eq_zero H)
  have hb := left_ne_zero_of_mul hh
  have hq : F (-h +ᵥ p) = F p + N h := potential_neg_vadd hF h p
  have ho := NovikovSeries.order_le_of_coeff_ne_zero hb
  refine Set.mem_iUnion₂.2 ⟨-h +ᵥ p, ⟨right_ne_zero_of_mul hh, ?_⟩, h, ⟨hb, ?_⟩, ?_⟩
  · linarith [hp.2]
  · linarith [hp.2]
  · exact vadd_neg_vadd h p

/-- The scalar action by convolution, `(b • x) p = ∑ᶠ h, b.coeff h * x (-h +ᵥ p)`: the `smul`
field of `convolutionModule`. -/
@[instance_reducible]
private def convolutionSMul : SMul (NovikovSeries R H N) (NovikovModule R F) where
  smul b x := ⟨_, finsum_coeff_mul_mem hF b x⟩

private theorem convolutionSMul_smul_val (b : NovikovSeries R H N) (x : NovikovModule R F)
    (p : S) :
    letI := convolutionSMul (R := R) hF
    (b • x).val p = ∑ᶠ h, b.coeff h * x.val (-h +ᵥ p) :=
  (rfl)

/-- The pairs of exponents that contribute to the coefficient at `p` of an iterated convolution
`b • c • x` are finitely many. -/
private theorem finite_setOfPred_mul_smul (b c : NovikovSeries R H N) (x : NovikovModule R F)
    (p : S) :
    {uv : H × H | b.coeff uv.1 ≠ 0 ∧ c.coeff uv.2 ≠ 0 ∧ x.val (-(uv.1 + uv.2) +ᵥ p) ≠ 0}.Finite :=
  by
  obtain ⟨M, hM⟩ := bddAbove_image_support x
  refine (NovikovSeries.finite_setOf_period_add_lt b c (M - F p + 1)).subset fun uv huv =>
    ⟨?_, huv.1, huv.2.1⟩
  have := hM ⟨_, huv.2.2, rfl⟩
  rw [potential_neg_vadd hF] at this
  linarith

/-- **Novikov series act on a completed module by convolution.** For an action of `H` on `S` and
a potential with `F (h +ᵥ p) = F p - N h`, the Novikov series act on `NovikovModule R F` by
`(b • x) p = ∑ᶠ h, b.coeff h * x (-h +ᵥ p)` (`convolutionModule_smul_val`). The orbits may be
infinitely many and need not be torsors. Install it with
`letI := NovikovModule.convolutionModule hF`; on a finite union of torsors it is Tau Ceti's
`NovikovModule.module` (`convolutionModule_eq_module`). -/
@[instance_reducible]
def convolutionModule : Module (NovikovSeries R H N) (NovikovModule R F) :=
  letI := convolutionSMul (R := R) hF
  { one_smul x := Subtype.ext <| funext fun p => by
      rw [convolutionSMul_smul_val hF, ← NovikovSeries.single_zero_one,
        finsum_eq_single _ 0 fun h hh => by rw [NovikovSeries.coeff_single_of_ne hh, zero_mul],
        NovikovSeries.coeff_single_same, one_mul, neg_zero, zero_vadd]
    mul_smul b c x := Subtype.ext <| funext fun p => by
      simp only [convolutionSMul_smul_val hF, vadd_vadd, ← neg_add_rev]
      exact NovikovSeries.finsum_coeff_mul_mul b c (fun h => x.val (-h +ᵥ p))
        (finite_setOfPred_mul_smul hF b c x p)
    smul_zero b := Subtype.ext <| funext fun p => by
      simp [convolutionSMul_smul_val hF]
    smul_add b x y := Subtype.ext <| funext fun p => by
      simp only [convolutionSMul_smul_val hF, Submodule.coe_add, Pi.add_apply, mul_add]
      exact finsum_add_distrib (hasFiniteSupport_coeff_mul hF b x p)
        (hasFiniteSupport_coeff_mul hF b y p)
    add_smul b c x := Subtype.ext <| funext fun p => by
      simp only [convolutionSMul_smul_val hF, NovikovSeries.coeff_add, Submodule.coe_add,
        Pi.add_apply, add_mul]
      exact finsum_add_distrib (hasFiniteSupport_coeff_mul hF b x p)
        (hasFiniteSupport_coeff_mul hF c x p)
    zero_smul x := Subtype.ext <| funext fun p => by
      simp [convolutionSMul_smul_val hF] }

/-- The coefficients of `b • x` for the convolution action. -/
theorem convolutionModule_smul_val (b : NovikovSeries R H N) (x : NovikovModule R F) (p : S) :
    letI := convolutionModule (R := R) hF
    (b • x).val p = ∑ᶠ h, b.coeff h * x.val (-h +ᵥ p) :=
  (rfl)

/-- A nonzero coefficient of `b • x` at `p` comes from an exponent `h` at which `b` has a nonzero
coefficient and `x` has a nonzero coefficient at `-h +ᵥ p`. -/
theorem exists_of_convolutionModule_smul_val_ne_zero {b : NovikovSeries R H N}
    {x : NovikovModule R F} {p : S}
    (hp : (letI := convolutionModule (R := R) hF; b • x).val p ≠ 0) :
    ∃ h, b.coeff h ≠ 0 ∧ x.val (-h +ᵥ p) ≠ 0 := by
  rw [convolutionModule_smul_val hF] at hp
  obtain ⟨h, hh⟩ : ∃ h, b.coeff h * x.val (-h +ᵥ p) ≠ 0 := by
    by_contra! H
    exact hp (finsum_eq_zero_of_forall_eq_zero H)
  exact ⟨h, left_ne_zero_of_mul hh, right_ne_zero_of_mul hh⟩

/-- A monomial `c e^h` acts by translation by `h`, with its coefficient multiplying on the
left. -/
theorem convolutionModule_single_smul_val (h : H) (c : R) (x : NovikovModule R F) (p : S) :
    letI := convolutionModule (R := R) hF
    (NovikovSeries.single (N := N) h c • x).val p = c * x.val (-h +ᵥ p) := by
  rw [convolutionModule_smul_val hF,
    finsum_eq_single _ h fun g hg => by rw [NovikovSeries.coeff_single_of_ne hg, zero_mul],
    NovikovSeries.coeff_single_same]

/-- The convolution action is compatible with the ground-ring action:
`(r • b) • x = r • (b • x)`. -/
theorem isScalarTower_convolutionModule :
    letI := convolutionModule (R := R) hF
    IsScalarTower R (NovikovSeries R H N) (NovikovModule R F) := by
  let := convolutionModule (R := R) hF
  refine ⟨fun r b x => Subtype.ext <| funext fun p => ?_⟩
  simp only [convolutionModule_smul_val hF, NovikovSeries.coeff_smul, smul_eq_mul,
    Submodule.coe_smul, Pi.smul_apply, mul_assoc]
  exact (mul_finsum' _ r (hasFiniteSupport_coeff_mul hF b x p)).symm

end Convolution

section Torsor

variable {ι : Type*} [Finite ι] {P : ι → Type*} [∀ i, AddTorsor H (P i)]
    {F : (Σ i, P i) → ℝ} (hF : ∀ i h (p : P i), F ⟨i, h +ᵥ p⟩ = F ⟨i, p⟩ - N h)

/-- **Comparison with Tau Ceti's Novikov action.** On a finite disjoint union of torsors, the
convolution action of Novikov series is Tau Ceti's `NovikovModule.module`, the action transported
along lift coordinates. -/
theorem convolutionModule_eq_module :
    convolutionModule (R := R) (fun h (s : Σ i, P i) => hF s.1 h s.2) = module hF := by
  have hF' : ∀ (h : H) (s : Σ i, P i), F (h +ᵥ s) = F s - N h := fun h s => hF s.1 h s.2
  refine Module.ext' _ _ fun b x => Subtype.ext <| funext fun ⟨i, p⟩ => ?_
  let := module (R := R) hF
  let r := fun i => Classical.arbitrary (P i)
  -- `Module.ext'` states the goal with the two `SMul.smul` fields; name the actions they give.
  change (letI := convolutionModule (R := R) hF'; b • x).val ⟨i, p⟩ = (b • x).val ⟨i, p⟩
  have hc := congrArg (fun y : ι → NovikovSeries R H N => (y i).coeff (p -ᵥ r i))
    (coordinates_smul hF r b x)
  simp only [coordinates_coeff, vsub_vadd, Pi.smul_apply, smul_eq_mul] at hc
  have hfin := finite_setOfPred_coeff_ne_zero_and_ne_zero hF' b x ⟨i, p⟩
  rw [convolutionModule_smul_val hF', hc, finsum_eq_sum_of_support_subset _ (s := hfin.toFinset)
    fun h hh => hfin.mem_toFinset.2 ⟨left_ne_zero_of_mul hh, right_ne_zero_of_mul hh⟩,
    NovikovSeries.coeff_mul_eq_sum_of_injOn (f := fun h => (h, -h + (p -ᵥ r i)))
      (fun h _ => add_neg_cancel_left h _) (fun u v huv hu hv => ⟨u, ?_, ?_⟩)
      fun g _ g' _ hgg' => congrArg Prod.fst hgg']
  · refine Finset.sum_congr rfl fun h _ => ?_
    rw [coordinates_coeff, add_vadd, vsub_vadd, Sigma.vadd_mk]
  · have hv' : v = -u + (p -ᵥ r i) := eq_neg_add_of_add_eq huv
    refine hfin.mem_toFinset.2 ⟨hu, ?_⟩
    rwa [coordinates_coeff, hv', add_vadd, vsub_vadd, ← Sigma.vadd_mk] at hv
  · rw [← eq_neg_add_of_add_eq huv]

end Torsor

end NovikovModule

end TauCeti
