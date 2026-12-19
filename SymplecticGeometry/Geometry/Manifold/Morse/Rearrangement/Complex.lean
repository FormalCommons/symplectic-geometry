/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Rearrangement.Sign
public import TauCeti.Geometry.Manifold.Morse.Boundary.SignedCochainComplex
import SymplecticGeometry.Geometry.Manifold.Morse.Rearrangement.Slice

/-!
# The integral Morse complex under a change of function with a fixed pseudo-gradient

Let `X` be a Morse–Smale pseudo-gradient adapted to a Morse function `f` on a compact manifold,
and let `g` be a smooth function that strictly decreases along `X` wherever `df ≠ 0` and is `f`
plus a constant near each critical point of `f`. Then `f` and `g` have the same critical points,
with the same Morse indices, `X` is a Morse–Smale pseudo-gradient adapted to `g`, and orientation
data `𝔬` for `(f, X)` give orientation data `𝔬.congrEventuallyAddConst hdg hloc` for `(g, X)`
(`SymplecticGeometry.Geometry.Manifold.Morse.Rearrangement.Basic` and `…Rearrangement.Sign`).

This file shows that the integral Morse complexes of `(f, X, 𝔬)` and of `(g, X)` with these data
are the same up to the identification of the critical points. The flows agree, so the signed
count of the trajectories from `p` to `q` defined with `f` can be read on the middle level of `g`
(`TauCeti.IsAdaptedPseudoGradient.signedTrajectoryCount_eq_finsum_morseTrajectorySlice`), and
there each trajectory has the same sign for `f` and for `g`
(`TauCeti.IsAdaptedPseudoGradient.trajectorySign_congrEventuallyAddConst`). So the boundary
coefficients agree, and the free modules on the critical points of each index are identified
compatibly with the boundaries.

## Main definitions

* `TauCeti.criticalPointsOfIndexEquivOfForallEventuallyEqAddConst`: the identification of the
  critical points of index `n` of `f` with those of `g`; it is the identity on points.
In the namespace `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale`:

* `signedMorseComplexIsoOfForallEventuallyEqAddConst`: the isomorphism of the integral Morse
  chain complexes, over any ring of coefficients.
* `signedMorseCochainComplexIsoOfForallEventuallyEqAddConst`: the isomorphism of the Morse
  cochain complexes `Hom_ℤ(CM_*(·; ℤ), R)`.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale`:

* `signedMorseBoundaryCoeff_congrEventuallyAddConst`: the boundary coefficients of `(g, X)` agree
  with those of `(f, X)`.
* `domLCongr_comp_signedMorseBoundaryAt_congrEventuallyAddConst`: the identification of the
  critical points intertwines the graded integral Morse boundaries.

The proof of `domLCongr_comp_signedMorseBoundaryAt_congrEventuallyAddConst` follows that of Tau
Ceti's `TauCeti.IsAdaptedPseudoGradient.domLCongr_comp_signedMorseBoundary_pullback`, and the two
isomorphisms are built as Tau Ceti's
`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseComplexIso` and
`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseCochainComplexOrientationIso` are, from
the equality of the boundaries.

## References

* [M. Audin and M. Damian, *Morse Theory and Floer Homology*][AudinDamian2014], Chapter 4.
* [J. Milnor, *Lectures on the h-cobordism theorem*][Milnor1965], §4.
-/

public section

open CategoryTheory Filter Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {f g : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  (hdg : ∀ x, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x ≠ 0 → mvfderiv 𝓘(ℝ, E) g x (X x) < 0)
  (hloc : ∀ p, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f p = 0 → ∃ c, g =ᶠ[𝓝 p] fun x ↦ f x + c)

/-! ### The critical points of each index -/

/-- **The critical points of index `n` of `f` and of `g`.** If `g` strictly decreases along `X`
wherever `df ≠ 0`, and is `f` plus a constant near each critical point of `f`, the critical points
of `f` of Morse index `n` are identified with those of `g` of Morse index `n`, each point with
itself. -/
noncomputable def criticalPointsOfIndexEquivOfForallEventuallyEqAddConst (n : ℕ) :
    {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} ≃
      {p : criticalPoints 𝓘(ℝ, E) g // manifoldMorseIndex 𝓘(ℝ, E) g p = n} :=
  (Set.equivOfEq (criticalPoints_eq_of_forall_eventuallyEq_add_const hdg hloc).symm).subtypeEquiv
    fun p ↦ by
      rw [Set.equivOfEq_apply, manifoldMorseIndex_eq_of_forall_eventuallyEq_add_const hloc
        p.property]

/-- The identification of the critical points of index `n` keeps each point. -/
@[simp]
theorem coe_criticalPointsOfIndexEquivOfForallEventuallyEqAddConst_apply (n : ℕ)
    (p : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n}) :
    (criticalPointsOfIndexEquivOfForallEventuallyEqAddConst hdg hloc n p :
        criticalPoints 𝓘(ℝ, E) g) =
      Set.equivOfEq (criticalPoints_eq_of_forall_eventuallyEq_add_const hdg hloc).symm p :=
  (rfl)

/-- The inverse identification of the critical points of index `n` keeps each point. -/
@[simp]
theorem coe_criticalPointsOfIndexEquivOfForallEventuallyEqAddConst_symm_apply (n : ℕ)
    (p : {p : criticalPoints 𝓘(ℝ, E) g // manifoldMorseIndex 𝓘(ℝ, E) g p = n}) :
    ((criticalPointsOfIndexEquivOfForallEventuallyEqAddConst hdg hloc n).symm p :
        criticalPoints 𝓘(ℝ, E) f) =
      Set.equivOfEq (criticalPoints_eq_of_forall_eventuallyEq_add_const hdg hloc) p :=
  (rfl)

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M]

namespace IsAdaptedPseudoGradient.IsMorseSmale

variable {hX : IsAdaptedPseudoGradient f X} (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
  (𝔬 : MorseOrientation f X)

/-! ### The boundary coefficients -/

include h hf in
/-- **The boundary coefficients do not change with the function.** Let `X` be a Morse–Smale
pseudo-gradient adapted to a Morse function `f`, and let `g` strictly decrease along `X` wherever
`df ≠ 0` and be `f` plus a constant near each critical point of `f`. For critical points `p` and
`q`, the coefficient of `q` in the integral Morse boundary of `p` for `(g, X)` and the orientation
data `𝔬.congrEventuallyAddConst hdg hloc` is its coefficient for `(f, X)` and `𝔬`. -/
theorem signedMorseBoundaryCoeff_congrEventuallyAddConst (p q : criticalPoints 𝓘(ℝ, E) f) :
    (hX.of_forall_eventuallyEq_add_const hdg hloc).signedMorseBoundaryCoeff
        (𝔬.congrEventuallyAddConst hdg hloc)
        (Set.equivOfEq (criticalPoints_eq_of_forall_eventuallyEq_add_const hdg hloc).symm p)
        (Set.equivOfEq (criticalPoints_eq_of_forall_eventuallyEq_add_const hdg hloc).symm q) =
      hX.signedMorseBoundaryCoeff 𝔬 p q := by
  have hX' := hX.of_forall_eventuallyEq_add_const hdg hloc
  have hp := manifoldMorseIndex_eq_of_forall_eventuallyEq_add_const hloc p.property
  have hq := manifoldMorseIndex_eq_of_forall_eventuallyEq_add_const hloc q.property
  by_cases hpq : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q + 1
  · have hpq' : manifoldMorseIndex 𝓘(ℝ, E) g
          (Set.equivOfEq (criticalPoints_eq_of_forall_eventuallyEq_add_const hdg hloc).symm p) =
        manifoldMorseIndex 𝓘(ℝ, E) g
          (Set.equivOfEq (criticalPoints_eq_of_forall_eventuallyEq_add_const hdg hloc).symm q) +
            1 := by
      simp only [Set.equivOfEq_apply, hp, hq, hpq]
    rw [signedMorseBoundaryCoeff_of_morseIndex_eq_add_one hpq,
      signedMorseBoundaryCoeff_of_morseIndex_eq_add_one hpq',
      signedTrajectoryCount_eq_finsum_morseTrajectorySlice (𝔬.coord_mfderiv_chart p)
        (𝔬.coord_mfderiv_chart q) h hf hX', signedTrajectoryCount_def]
    refine finsum_mem_congr rfl fun y hy ↦ ?_
    rw [mem_morseTrajectorySlice, ← hX.flow_congr hX'] at hy
    exact hX.trajectorySign_congrEventuallyAddConst hf 𝔬 hdg hloc hpq hpq' ⟨hy.1, hy.2.1⟩
  · rw [signedMorseBoundaryCoeff_eq_zero_of_morseIndex_ne_add_one hpq,
      signedMorseBoundaryCoeff_eq_zero_of_morseIndex_ne_add_one]
    rwa [Set.equivOfEq_apply, Set.equivOfEq_apply, hp, hq]

/-! ### The graded boundaries -/

variable (hg : IsMorse 𝓘(ℝ, E) g)

include h in
/-- **The identification of the critical points intertwines the graded boundaries.** Under the
hypotheses of `signedMorseBoundaryCoeff_congrEventuallyAddConst`, with `g` Morse, the
identification of the critical points of each index of `f` with those of `g` carries the graded
integral Morse boundary of `(f, X, 𝔬)` to that of `(g, X)` with the orientation data
`𝔬.congrEventuallyAddConst hdg hloc`, over every ring of coefficients. -/
theorem domLCongr_comp_signedMorseBoundaryAt_congrEventuallyAddConst (R : Type*) [Ring R]
    (n : ℕ) :
    (Finsupp.domLCongr (criticalPointsOfIndexEquivOfForallEventuallyEqAddConst hdg hloc n)
        ).toLinearMap ∘ₗ hX.signedMorseBoundaryAt 𝔬 hf R n =
      (hX.of_forall_eventuallyEq_add_const hdg hloc).signedMorseBoundaryAt
          (𝔬.congrEventuallyAddConst hdg hloc) hg R n ∘ₗ
        (Finsupp.domLCongr
          (criticalPointsOfIndexEquivOfForallEventuallyEqAddConst hdg hloc (n + 1))
          ).toLinearMap := by
  refine Finsupp.lhom_ext fun p a ↦ Finsupp.ext fun q ↦ ?_
  obtain ⟨q, rfl⟩ :=
    (criticalPointsOfIndexEquivOfForallEventuallyEqAddConst hdg hloc n).surjective q
  simp only [Finsupp.domLCongr_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    Finsupp.domCongr_apply, Finsupp.equivMapDomain_single, signedMorseBoundaryAt_single_apply,
    Finsupp.equivMapDomain_apply, Equiv.symm_apply_apply,
    coe_criticalPointsOfIndexEquivOfForallEventuallyEqAddConst_apply,
    signedMorseBoundaryCoeff_congrEventuallyAddConst hdg hloc h hf 𝔬]

/-! ### The isomorphisms of complexes -/

variable (R : Type*) [Ring R]

/-- **The integral Morse chain complex under a change of function with a fixed
pseudo-gradient.** Let `X` be a Morse–Smale pseudo-gradient adapted to a Morse function `f`, and
let `g` be a Morse function that strictly decreases along `X` wherever `df ≠ 0` and is `f` plus a
constant near each critical point of `f`. The integral Morse chain complex of `(f, X, 𝔬)` with
coefficients in `R` is isomorphic to that of `(g, X)` with the orientation data
`𝔬.congrEventuallyAddConst hdg hloc`. In each degree the isomorphism is the map of free modules
induced by the identification of the critical points of that index. -/
noncomputable def signedMorseComplexIsoOfForallEventuallyEqAddConst :
    h.signedMorseComplex 𝔬 hf R ≅
      (h.congr (hX.of_forall_eventuallyEq_add_const hdg hloc)).signedMorseComplex
        (𝔬.congrEventuallyAddConst hdg hloc) hg R :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ (Finsupp.domLCongr
      (criticalPointsOfIndexEquivOfForallEventuallyEqAddConst hdg hloc n)).toModuleIso) <| by
    rintro _ n rfl
    rw [signedMorseComplex_d, signedMorseComplex_d]
    refine ModuleCat.hom_ext (LinearMap.ext fun (c : {p : criticalPoints 𝓘(ℝ, E) f //
      manifoldMorseIndex 𝓘(ℝ, E) f p = n + 1} →₀ R) ↦ ?_)
    -- The terms of `signedMorseComplex` are the graded chain modules only by definition, so the
    -- goal is stated on the underlying chains.
    change (hX.of_forall_eventuallyEq_add_const hdg hloc).signedMorseBoundaryAt
        (𝔬.congrEventuallyAddConst hdg hloc) hg R n (Finsupp.domLCongr (M := R) (R := R) _ c) =
      Finsupp.domLCongr (M := R) (R := R) _ (hX.signedMorseBoundaryAt 𝔬 hf R n c)
    exact (LinearMap.congr_fun
      (domLCongr_comp_signedMorseBoundaryAt_congrEventuallyAddConst hdg hloc h hf 𝔬 hg R n) c).symm

/-- In each degree, the isomorphism of integral Morse chain complexes moves a chain along the
identification of the critical points. -/
@[simp]
theorem signedMorseComplexIsoOfForallEventuallyEqAddConst_hom_f_apply (n : ℕ)
    (c : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} →₀ R) :
    (h.signedMorseComplexIsoOfForallEventuallyEqAddConst hdg hloc hf 𝔬 hg R).hom.f n c =
      Finsupp.domLCongr (M := R) (R := R)
        (criticalPointsOfIndexEquivOfForallEventuallyEqAddConst hdg hloc n) c :=
  (rfl)

/-- In each degree, the inverse isomorphism of integral Morse chain complexes moves a chain back
along the identification of the critical points. -/
@[simp]
theorem signedMorseComplexIsoOfForallEventuallyEqAddConst_inv_f_apply (n : ℕ)
    (c : {p : criticalPoints 𝓘(ℝ, E) g // manifoldMorseIndex 𝓘(ℝ, E) g p = n} →₀ R) :
    (h.signedMorseComplexIsoOfForallEventuallyEqAddConst hdg hloc hf 𝔬 hg R).inv.f n c =
      (Finsupp.domLCongr (M := R) (R := R)
        (criticalPointsOfIndexEquivOfForallEventuallyEqAddConst hdg hloc n)).symm c :=
  (rfl)

/-- **The Morse cochain complex under a change of function with a fixed pseudo-gradient.** Under
the hypotheses of `signedMorseComplexIsoOfForallEventuallyEqAddConst`, the Morse cochain complex
`Hom_ℤ(CM_*(f; ℤ), R)` of `(f, X, 𝔬)` is isomorphic to that of `(g, X)` with the orientation data
`𝔬.congrEventuallyAddConst hdg hloc`. In each degree the isomorphism composes a cochain with the
inverse of the map of integral chains induced by the identification of the critical points. -/
noncomputable def signedMorseCochainComplexIsoOfForallEventuallyEqAddConst :
    h.signedMorseCochainComplex 𝔬 hf R ≅
      (h.congr (hX.of_forall_eventuallyEq_add_const hdg hloc)).signedMorseCochainComplex
        (𝔬.congrEventuallyAddConst hdg hloc) hg R :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ (LinearEquiv.congrLeft R R (Finsupp.domLCongr
      (criticalPointsOfIndexEquivOfForallEventuallyEqAddConst hdg hloc n))).toModuleIso) <| by
    rintro n _ rfl
    rw [signedMorseCochainComplex_d, signedMorseCochainComplex_d]
    refine ModuleCat.hom_ext (LinearMap.ext fun (a : ({p : criticalPoints 𝓘(ℝ, E) f //
      manifoldMorseIndex 𝓘(ℝ, E) f p = n} →₀ ℤ) →ₗ[ℤ] R) ↦ LinearMap.ext fun c ↦ ?_)
    -- The terms of the cochain complexes are the modules of additive maps on the integral chains
    -- only by definition (`signedMorseCochainComplex_X`), so the goal is stated on those maps.
    change a ((Finsupp.domLCongr _).symm
        ((hX.of_forall_eventuallyEq_add_const hdg hloc).signedMorseBoundaryAt
          (𝔬.congrEventuallyAddConst hdg hloc) hg ℤ n c)) =
      a (hX.signedMorseBoundaryAt 𝔬 hf ℤ n ((Finsupp.domLCongr _).symm c))
    congr 1
    rw [LinearEquiv.symm_apply_eq]
    have hc := LinearMap.congr_fun
      (domLCongr_comp_signedMorseBoundaryAt_congrEventuallyAddConst hdg hloc h hf 𝔬 hg ℤ n)
      ((Finsupp.domLCongr (M := ℤ) (R := ℤ)
        (criticalPointsOfIndexEquivOfForallEventuallyEqAddConst hdg hloc (n + 1))).symm c)
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply] at hc
    exact hc.symm

/-- In each degree, the isomorphism of Morse cochain complexes composes a cochain with the inverse
of the map of integral chains induced by the identification of the critical points. -/
@[simp]
theorem signedMorseCochainComplexIsoOfForallEventuallyEqAddConst_hom_f_apply (n : ℕ)
    (a : ({p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} →₀ ℤ) →ₗ[ℤ] R) :
    (h.signedMorseCochainComplexIsoOfForallEventuallyEqAddConst hdg hloc hf 𝔬 hg R).hom.f n a =
      a ∘ₗ (Finsupp.domLCongr (M := ℤ) (R := ℤ)
        (criticalPointsOfIndexEquivOfForallEventuallyEqAddConst hdg hloc n)).symm.toLinearMap :=
  (rfl)

/-- In each degree, the inverse isomorphism of Morse cochain complexes composes a cochain with the
map of integral chains induced by the identification of the critical points. -/
@[simp]
theorem signedMorseCochainComplexIsoOfForallEventuallyEqAddConst_inv_f_apply (n : ℕ)
    (a : ({p : criticalPoints 𝓘(ℝ, E) g // manifoldMorseIndex 𝓘(ℝ, E) g p = n} →₀ ℤ) →ₗ[ℤ] R) :
    (h.signedMorseCochainComplexIsoOfForallEventuallyEqAddConst hdg hloc hf 𝔬 hg R).inv.f n a =
      a ∘ₗ (Finsupp.domLCongr (M := ℤ) (R := ℤ)
        (criticalPointsOfIndexEquivOfForallEventuallyEqAddConst hdg hloc n)).toLinearMap :=
  (rfl)

end IsAdaptedPseudoGradient.IsMorseSmale

end TauCeti

end
