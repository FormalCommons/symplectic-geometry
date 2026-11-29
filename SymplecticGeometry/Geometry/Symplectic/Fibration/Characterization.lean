/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Fibration.FluxHomomorphism
public import SymplecticGeometry.Geometry.Symplectic.Fibration.Coupling
import SymplecticGeometry.Geometry.Symplectic.Fibration.HamiltonianCoupling

/-!
# The characterization of Hamiltonian fibrations over loops

Let `proj : M → B` carry a smooth atlas `A` with compact connected model fibre `F`, whose
coordinate changes preserve a symplectic form `σ` on `F`, and which has symplectic
trivializations along loops. For a closed two-form `τ` on `M` restricting to `σ` on the fibres,
`TauCeti.IsEhresmannConnection.holonomyFluxHom` is the flux homomorphism
`H₁(B; ℤ) → H¹_dR(F) ⧸ Γ_σ` of the connection of `τ`, where `Γ_σ = TauCeti.fluxGroup σ`.
This file relates Hamiltonian connections to closed forms whose flux homomorphism lifts to
`H¹_dR(F)`.

## Main results

* `TauCeti.IsEhresmannConnection.IsHamiltonian.exists_closed_holonomyFluxHom_eq_zero`: a
  Hamiltonian connection `D` over a compact total space has a coupling two-form `τ`; it is a
  closed form restricting to `σ` whose connection is `D`, and its flux homomorphism vanishes, so
  that it lifts to `H¹_dR(F)` by the zero map.

The proof combines two results of the library. A Hamiltonian connection has Hamiltonian holonomy
around loops that bound discs, so it has a coupling two-form
(`TauCeti.IsEhresmannConnection.exists_isClosed_iff_and_existsUnique_isCouplingTwoForm`); and
the connection of a closed form is Hamiltonian exactly when its flux homomorphism vanishes
(`TauCeti.IsEhresmannConnection.isHamiltonian_iff_holonomyFluxHom_eq_zero`).

## References

* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed.][McDuffSalamon2017],
  §6.5, Theorem 6.5.3.
-/

public section

open scoped Manifold ContDiff

namespace TauCeti.IsEhresmannConnection

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} [IM.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M] [T2Space M]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} [IB.Boundaryless]
  {B : Type} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B] [T2Space B]
  [PathConnectedSpace B]
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF] [FiniteDimensional ℝ EF]
  {HF : Type*} [TopologicalSpace HF] {IF : ModelWithCorners ℝ EF HF} [IF.Boundaryless]
  {F : Type} [TopologicalSpace F] [ChartedSpace HF F] [IsManifold IF ∞ F] [T2Space F]
  [CompactSpace F] [ConnectedSpace F]
  {proj : M → B} {A : MapFiber.Atlas F proj} {σ : closedForms IF F 2}
  {D : Π x : M, Submodule ℝ (TangentSpace IM x)} {hD : IsEhresmannConnection IM IB ∞ proj D}

/-- **A Hamiltonian connection comes from a closed form with zero flux homomorphism.** Let `A` be
a smooth atlas of `proj : M → B`, with `M` compact and `B` path-connected, whose coordinate
changes preserve a symplectic form `σ` on the compact connected model fibre `F`, and which has
symplectic trivializations along loops. If a smooth Ehresmann connection `hD` on `proj` is
Hamiltonian for `A` and `σ`, then it has a coupling two-form `τ`; this `τ` is closed, restricts
to `σ` on the fibres, has `D` as its horizontal distribution, and for every `b₀ : B` the flux
homomorphism `H₁(B; ℤ) → H¹_dR(F) ⧸ Γ_σ` of its connection, based at `b₀`, is zero. -/
theorem IsHamiltonian.exists_closed_holonomyFluxHom_eq_zero [CompactSpace M]
    (h : hD.IsHamiltonian A σ.val) (hA : A.IsContMDiff ∞ IB IF IM)
    (hG : A.HasStructureGroup (SmoothForm.diffeomorphStabilizer σ.val))
    (hσ : SmoothTwoForm.IsSymplectic σ.val)
    (hL : A.HasSymplecticTrivializationsAlongLoops IB IM σ.val) :
    ∃ τ : SmoothTwoForm IM M, hD.IsCouplingTwoForm A σ.val τ ∧
      ∃ (hτ : τ.IsClosed) (hr : A.RestrictsTo σ.val τ),
        SmoothTwoForm.horizontalDistribution IB proj τ = D ∧
        ∀ (b₀ : B) (hD' : IsEhresmannConnection IM IB ∞ proj
            (SmoothTwoForm.horizontalDistribution IB proj τ)),
          hD'.holonomyFluxHom hA hG hσ hL hτ hr b₀ = 0 := by
  obtain ⟨τ, hc⟩ := ((exists_isClosed_iff_and_existsUnique_isCouplingTwoForm hσ hA hG
    h.isSymplectic).2.1 h.hasHamiltonianDiscHolonomy).exists
  obtain rfl := hc.horizontalDistribution_eq
  exact ⟨τ, hc, hc.isClosed, hc.restrictsTo, rfl, fun b₀ _ ↦
    (isHamiltonian_iff_holonomyFluxHom_eq_zero hA hG hσ hL hc.isClosed hc.restrictsTo b₀).1 h⟩

end TauCeti.IsEhresmannConnection

end
