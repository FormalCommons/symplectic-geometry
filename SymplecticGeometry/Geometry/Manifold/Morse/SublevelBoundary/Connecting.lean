/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.SublevelBoundary.SignedCount
public import TauCeti.Geometry.Manifold.Morse.Boundary.GradedIntegral
public import SymplecticGeometry.Geometry.Manifold.Morse.SublevelComplex

/-!
# The connecting maps of the sublevel triples are the integral Morse boundary

Let `X` be a Morse–Smale pseudo-gradient adapted to the Morse function `f` on a compact manifold,
with orientation data `𝔬 : TauCeti.MorseOrientation f X`. Take two consecutive bands
`f⁻¹[a, b]` and `f⁻¹[b, c]` whose critical points lie on single levels `c₀` and `c₁`, and suppose
that every critical point of index `m` lies on the level `c₀` and every one of index `m + 1` on
the level `c₁`. The oriented cell bases `TauCeti.MorseOrientation.bandCellEquiv` identify
`H_{m+1}(M_c, M_b; ℤ)` and `H_m(M_b, M_a; ℤ)` with the free abelian groups on these critical
points. We show that, under these identifications, the connecting map of the triple
`M_a ⊆ M_b ⊆ M_c` is `(-1) ^ m` times the graded integral Morse boundary
`TauCeti.IsAdaptedPseudoGradient.signedMorseBoundaryAt ℤ m`
(`TauCeti.MorseOrientation.bandCellEquiv_comp_singularHomologyδ_comp_bandCellEquiv_symm`). For a
self-indexing `f` this is the triple `M_{m - 1/2} ⊆ M_{m + 1/2} ⊆ M_{m + 3/2}`, in the namespace
`TauCeti.MorseOrientation`:
(`bandCellEquiv_comp_singularHomologyδ_comp_bandCellEquiv_symm_of_apply_eq_manifoldMorseIndex`).

The proof reads the formula for the coefficients of the connecting map on the basis vectors, in
the namespace `TauCeti.MorseOrientation`:
(`bandCellEquiv_singularHomologyδ_bandCellEquiv_symm_single_eq_neg_one_pow_mul_boundaryCoeff`).
The cell bases are indexed by the critical points of the right index on the level of the band, the
graded boundary by all critical points of that index; the two index sets are matched by
`Equiv.subtypeSubtypeEquivSubtype`.

## The sign

The sign `(-1) ^ m` depends on the degree, but not on the critical points, so it does not change
the homology. More precisely, `(-1) ^ m` times the graded boundary of `𝔬` is the graded boundary
of the orientations reversed at the critical points `p` with `ind p / 2` odd, that is with
`ind p ≡ 2, 3 (mod 4)` (`TauCeti.IsAdaptedPseudoGradient.neg_one_pow_smul_signedMorseBoundaryAt`).
So the connecting maps are, without a sign, the integral Morse boundary of the data
`𝔬.reverse {p | Odd (ind p / 2)}`, which is conjugate to that of `𝔬` by
`TauCeti.IsAdaptedPseudoGradient.signedMorseBoundaryAt_reverse`.

Milnor (§7) computes the boundary of the chain complex of the sublevels as intersection numbers
of the attaching sphere of `p` with the belt sphere of `q`, and Banyaga and Hurtubise compare the
Morse complex with that cellular complex. Here the cells are oriented through
`TauCeti.diskFundamentalClass` and `𝔬`, and the trajectories are counted with the signs of Tau
Ceti, which follow Hutchings (§2.3); with these choices the sign is `(-1) ^ m`. The orientation
conventions of Milnor and of Banyaga and Hurtubise were not compared with these.

## References

* [J. Milnor, *Lectures on the h-cobordism theorem*][Milnor1965],
  Princeton University Press, 1965, §7.
* [A. Banyaga and D. Hurtubise, *Lectures on Morse homology*][BanyagaHurtubise2004],
  Kluwer, 2004.
* [M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*][Hutchings2002], 2002, §2.3.
-/

public section

noncomputable section

open CategoryTheory Set
open scoped ContDiff Manifold

universe u

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace IsAdaptedPseudoGradient

variable {hX : IsAdaptedPseudoGradient f X} (𝔬 : MorseOrientation f X) (hf : IsMorse 𝓘(ℝ, E) f)
  {R : Type*} [Ring R] (n : ℕ)

/-- **A sign in each degree is a change of orientations.** The graded integral Morse boundary of
degree `n`, multiplied by `(-1) ^ n`, is the graded boundary for the orientations reversed at the
critical points `p` with `ind p / 2` odd, that is with `ind p ≡ 2` or `3` modulo `4`. -/
theorem neg_one_pow_smul_signedMorseBoundaryAt :
    ((-1 : ℤ) ^ n) • hX.signedMorseBoundaryAt 𝔬 hf R n =
      hX.signedMorseBoundaryAt
        (𝔬.reverse {p | Odd (manifoldMorseIndex 𝓘(ℝ, E) f (p : M) / 2)}) hf R n := by
  classical
  ext p q
  -- The two reversal signs multiply to `(-1) ^ ((n + 1) / 2 + n / 2) = (-1) ^ n`.
  have hsign : ((if Odd ((n + 1) / 2) then -1 else 1) * (if Odd (n / 2) then -1 else 1) : ℤ) =
      (-1) ^ n := by
    have h : (n + 1) / 2 + n / 2 = n := by omega
    conv_rhs => rw [← h, pow_add]
    congr 1 <;> split_ifs with h' <;>
      simp_all [Odd.neg_one_pow, Nat.not_odd_iff_even]
  simp only [LinearMap.smul_apply, LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply,
    smul_apply,
    signedMorseBoundaryAt_single_apply, signedMorseBoundaryCoeff_reverse,
    mem_ofPred_eq, p.property, q.property, one_mul, zsmul_eq_mul, ← hsign]
  push_cast
  split_ifs <;> simp

end IsAdaptedPseudoGradient

namespace MorseOrientation

variable {𝔬 : MorseOrientation f X} {a b c c₀ c₁ : ℝ}
  (D' : 𝔬.BandCellChoice a b c₀) (D : 𝔬.BandCellChoice b c c₁) {m : ℕ}
  (hf : IsMorse 𝓘(ℝ, E) f)
  (hcrit' : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f, f x ∈ Icc a b → f x = c₀)
  (hcrit : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f, f x ∈ Icc b c → f x = c₁)
  (hidx' : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f, manifoldMorseIndex 𝓘(ℝ, E) f x = m → f x = c₀)
  (hidx : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f, manifoldMorseIndex 𝓘(ℝ, E) f x = m + 1 → f x = c₁)
  (hX : IsAdaptedPseudoGradient f X) (h : hX.IsMorseSmale)

include h in
/-- **The connecting maps of the sublevel triples are the integral Morse boundary.** Let `X` be
Morse–Smale, let the critical points of `f` in the band `f⁻¹[a, b]` lie on the level `c₀` and
those in `f⁻¹[b, c]` on the level `c₁`, and suppose that every critical point of index `m` lies on
the level `c₀` and every one of index `m + 1` on the level `c₁`. Read the connecting map
`H_{m+1}(M_c, M_b; ℤ) ⟶ H_m(M_b, M_a; ℤ)` of the triple `M_a ⊆ M_b ⊆ M_c` in the oriented cell
bases `TauCeti.MorseOrientation.bandCellEquiv` of the two bands, whose index sets are identified
with all critical points of index `m + 1` and of index `m`. Then it is `(-1) ^ m` times the graded
integral Morse boundary `hX.signedMorseBoundaryAt 𝔬 hf ℤ m`.

Milnor (§7) computes these connecting maps as intersection numbers of attaching and belt spheres;
this theorem counts the trajectories from `p` to `q` instead, with Tau Ceti's signs and with the
cells oriented through `TauCeti.diskFundamentalClass` and `𝔬`, which gives the sign
`(-1) ^ m`. -/
theorem bandCellEquiv_comp_singularHomologyδ_comp_bandCellEquiv_symm :
    (bandCellEquiv D' m ((isClosed_Icc.preimage hf.contMDiff.continuous).isCompact) hcrit'
        hf).toLinearMap ∘ₗ
      ((TopTriple.ofInclusions (X := TopCat.of M)
          (sublevel_mono f (D'.le_sub_ε.trans D'.sub_ε_le))
          (sublevel_mono f (D.le_sub_ε.trans D.sub_ε_le))).singularHomologyδ
        (ModuleCat.of ℤ (ULift.{u} ℤ)) (m + 1) m rfl).hom ∘ₗ
      (bandCellEquiv D (m + 1) ((isClosed_Icc.preimage hf.contMDiff.continuous).isCompact)
        hcrit hf).symm.toLinearMap =
      ((-1 : ℤ) ^ m) •
        ((Finsupp.domLCongr (Equiv.subtypeSubtypeEquivSubtype
            (p := fun x : criticalPoints 𝓘(ℝ, E) f ↦ f x = c₀)
            (q := fun x ↦ manifoldMorseIndex 𝓘(ℝ, E) f (x : M) = m)
            fun {x} hx ↦ hidx' x x.property hx)).symm.toLinearMap ∘ₗ
          hX.signedMorseBoundaryAt 𝔬 hf ℤ m ∘ₗ
          (Finsupp.domLCongr (Equiv.subtypeSubtypeEquivSubtype
            (p := fun x : criticalPoints 𝓘(ℝ, E) f ↦ f x = c₁)
            (q := fun x ↦ manifoldMorseIndex 𝓘(ℝ, E) f (x : M) = m + 1)
            fun {x} hx ↦ hidx x x.property hx)).toLinearMap) := by
  ext p q
  refine (bandCellEquiv_singularHomologyδ_bandCellEquiv_symm_single_eq_neg_one_pow_mul_boundaryCoeff
    D' D hf hcrit' hcrit hX h p q).trans ?_
  simp [Finsupp.equivMapDomain_apply]

omit hcrit' hcrit hidx' hidx in
include h in
/-- **The connecting maps of a self-indexing Morse function are the integral Morse boundary.** Let
`X` be Morse–Smale and let the value of `f` at each critical point be its Morse index. Read the
connecting map `H_{m+1}(M_{m+3/2}, M_{m+1/2}; ℤ) ⟶ H_m(M_{m+1/2}, M_{m-1/2}; ℤ)` of the triple
`M_{m-1/2} ⊆ M_{m+1/2} ⊆ M_{m+3/2}` in the oriented cell bases of the two bands, whose index sets
are identified with all critical points of index `m + 1` and of index `m`. Then it is `(-1) ^ m`
times the graded integral Morse boundary `hX.signedMorseBoundaryAt 𝔬 hf ℤ m`. -/
theorem bandCellEquiv_comp_singularHomologyδ_comp_bandCellEquiv_symm_of_apply_eq_manifoldMorseIndex
    (hself : ∀ p ∈ criticalPoints 𝓘(ℝ, E) f, f p = manifoldMorseIndex 𝓘(ℝ, E) f p)
    (D' : 𝔬.BandCellChoice ((m : ℝ) - 1 / 2) (m + 1 / 2) m)
    (D : 𝔬.BandCellChoice ((m : ℝ) + 1 / 2) (m + 3 / 2) (m + 1)) :
    (bandCellEquiv D' m ((isClosed_Icc.preimage hf.contMDiff.continuous).isCompact)
        (apply_eq_of_apply_eq_manifoldMorseIndex hself m) hf).toLinearMap ∘ₗ
      ((TopTriple.ofInclusions (X := TopCat.of M)
          (sublevel_mono f (D'.le_sub_ε.trans D'.sub_ε_le))
          (sublevel_mono f (D.le_sub_ε.trans D.sub_ε_le))).singularHomologyδ
        (ModuleCat.of ℤ (ULift.{u} ℤ)) (m + 1) m rfl).hom ∘ₗ
      (bandCellEquiv D (m + 1) ((isClosed_Icc.preimage hf.contMDiff.continuous).isCompact)
        (fun x hx hfx ↦ by
          have := apply_eq_of_apply_eq_manifoldMorseIndex hself (m + 1) x hx
            (by push_cast; constructor <;> linarith [hfx.1, hfx.2])
          push_cast at this
          exact this) hf).symm.toLinearMap =
      ((-1 : ℤ) ^ m) •
        ((Finsupp.domLCongr (Equiv.subtypeSubtypeEquivSubtype
            (p := fun x : criticalPoints 𝓘(ℝ, E) f ↦ f x = m)
            (q := fun x ↦ manifoldMorseIndex 𝓘(ℝ, E) f (x : M) = m)
            fun {x} hx ↦ by rw [hself x x.property, hx])).symm.toLinearMap ∘ₗ
          hX.signedMorseBoundaryAt 𝔬 hf ℤ m ∘ₗ
          (Finsupp.domLCongr (Equiv.subtypeSubtypeEquivSubtype
            (p := fun x : criticalPoints 𝓘(ℝ, E) f ↦ f x = m + 1)
            (q := fun x ↦ manifoldMorseIndex 𝓘(ℝ, E) f (x : M) = m + 1)
            fun {x} hx ↦ by rw [hself x x.property, hx, Nat.cast_succ])).toLinearMap) :=
  bandCellEquiv_comp_singularHomologyδ_comp_bandCellEquiv_symm D' D hf _ _
    (fun x hx hm ↦ by rw [hself x hx, hm]) (fun x hx hm ↦ by rw [hself x hx, hm, Nat.cast_succ])
    hX h

end MorseOrientation

end TauCeti

end
