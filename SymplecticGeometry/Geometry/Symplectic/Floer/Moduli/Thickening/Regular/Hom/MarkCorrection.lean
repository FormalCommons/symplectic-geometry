/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Basic
public import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.Iso.MFDeriv
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.AuxiliaryMarks

/-!
# The identifications with the fibres under an isomorphism of thickened Floer trajectories

Let `e : x.Iso y` be an isomorphism of thickened Floer trajectories and `α` a datum. This file
shows that the identifications `x.φ α` and `y.φ α` with the fibres of the chart of `α` have
derivatives related by the derivative of the restriction `Iso.markingIso e α` of `e` to the
segment of `α`. With the extra marks under an isomorphism
(`Floer.ThickenedTrajectory.Iso.puncturedHomeomorph_extraMarkPoint` and the value lemmas next to
it, in `Thickening/ExtraMark.lean`), this is a first step towards the invariance of the regular
locus of the thickened spaces of Floer trajectories under isomorphisms ([Pardon2016], §10 and
Appendix C).

## Main results

* `Floer.ThickenedTrajectory.Iso.mfderiv_φ_eq_comp_markingIso`: the real derivative of `x.φ α` at
  a point `z` of the segment is that of `y.φ α` at `Iso.markingIso e α z`, composed with the real
  derivative of `Iso.markingIso e α` at `z`. The proof generalizes the base point `y.b α` and
  substitutes the equality `Iso.sigma_mk_b_trans_φ` of base points and identifications, then
  applies the chain rule `TauCeti.NodalGluing.AuxiliaryIso.mfderiv_trans`; it adapts the proof of
  `SymplecticGeometry.StableMap.ThickenedMap.mfderiv_φ_eq_comp_hom` to thickened trajectories,
  where the isomorphism keeps every label, so that no permutation enters.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10 and Appendix C.
-/

public section

open AlgebraicTopology CategoryTheory HomotopyGroup TauCeti TauCeti.NodalGluing
open scoped Manifold

namespace SymplecticGeometry.Floer

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E E} {M : Type} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {n : ℕ}

variable [I.Boundaryless] [CompactSpace M] [T2Space M] {hω : ω.IsSymplectic}
  {area : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {harea : ∀ y a, area (hurewiczIntHom M y 1 a) =
    sphereIntegralHom y (SmoothForm.isSmoothForm_of_leInfty ω 1)
      ((SmoothForm.isClosed_def ω).1 hω.isClosed) a}
  {chern : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {hc : ∀ y a, chern (hurewiczIntHom M y 1 a) = hω.isNondegenerate.firstChernHom y a}

namespace ThickenedTrajectory

namespace Iso

variable {σ : JHSimplex ω n} {p : DiscCappedOrbit ω (σ.vertexH 0)}
  {q : DiscCappedOrbit ω (σ.vertexH (Fin.last n))}
  {h} {𝔰 : Stratum (trajectoryTriple hω harea hc σ p q h)}
  {A : Finset (Stratum.atlasIndex (fun t ↦ ThickeningDatum ω t.n) 𝔰)}
  {x y : ThickenedTrajectory σ p q h 𝔰 A}

/-- **The derivative of `x.φ α` through an isomorphism of thickened trajectories.** For an
isomorphism `e : x.Iso y`, a datum `α` and a point `z` of the segment of `α`, the real derivative
of `x.φ α` at `z` is that of `y.φ α` at `Iso.markingIso e α z` composed with the real derivative
of `Iso.markingIso e α` at `z`, all three read as maps `ℂ →L[ℝ] ℂ`. -/
theorem mfderiv_φ_eq_comp_markingIso (e : x.Iso y) (α : A)
    (z : Σ _ : (x.domain.segment (x.start α) (x.stop α) (x.start_lt_stop α)).V, OnePoint ℂ) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (x.φ α) z =
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (y.φ α) (e.markingIso α z)).comp
        ((e.markingIso α).toIso.realMFDeriv z) := by
  -- Generalize the base point `y.b α`, so that the equality of base points can be substituted.
  have key : ∀ {b} (ψ : AuxiliaryIso 𝓘(ℂ) (⊤ : ℕ∞) (y.marking α)
      (α.val.2.chart.fibre b).marking),
      (⟨b, (e.markingIso α).trans ψ⟩ :
        Σ b, AuxiliaryIso 𝓘(ℂ) (⊤ : ℕ∞) (x.marking α) (α.val.2.chart.fibre b).marking) =
        ⟨x.b α, x.φ α⟩ →
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (x.φ α) z =
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ (e.markingIso α z)).comp
          ((e.markingIso α).toIso.realMFDeriv z) := by
    intro b ψ hψ
    obtain ⟨hb, hψ⟩ := Sigma.mk.inj_iff.1 hψ
    subst hb
    rw [← eq_of_heq hψ, AuxiliaryIso.mfderiv_trans, Iso.realMFDeriv_def]
    -- `rfl`: `Iso.realMFDeriv` types its codomain as the tangent space at the component point
    -- `(e z).2`, while `mfderiv` on the sigma type uses the tangent space at `e z`. Both are `ℂ`,
    -- so the two sides agree only once `TangentSpace` is unfolded.
    rfl
  exact key (y.φ α) (e.sigma_mk_b_trans_φ α)

end Iso

end ThickenedTrajectory

end SymplecticGeometry.Floer

end
