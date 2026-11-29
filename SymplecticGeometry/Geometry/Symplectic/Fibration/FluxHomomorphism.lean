/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Fibration.Hamiltonian
public import SymplecticGeometry.Geometry.Symplectic.Fibration.LoopTrivialization
public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.One.HomologyLift
public import TauCeti.Geometry.Symplectic.Flux.Endpoint
import SymplecticGeometry.Geometry.Symplectic.Fibration.BoundsSmoothDisc
import SymplecticGeometry.Geometry.Symplectic.Fibration.Curvature
import SymplecticGeometry.Geometry.Symplectic.Fibration.HamiltonianHolonomy
import SymplecticGeometry.Geometry.Symplectic.Flux.Kernel

/-!
# The flux of the holonomy of a symplectic connection

Let `proj : M → B` carry an atlas `A` with model fibre `F`, and let `σ` be a closed two-form on
`F`. For an Ehresmann connection `D` on `proj`, a trivialization `e₀` and a loop `γ`, the holonomy
of `γ` read in `e₀` is a map `F → F`. When it is the final map of a diffeotopy all of whose slices
preserve `σ`, that is, when it lies in Tau Ceti's isotopy stabilizer `G_σ`, Tau Ceti's endpoint
flux `TauCeti.endpointFlux σ` sends it to `H¹_dR(F) ⧸ Γ_σ`, where `Γ_σ = TauCeti.fluxGroup σ`.
This is `TauCeti.IsEhresmannConnection.holonomyFlux`. It is defined by cases on whether the
holonomy is an element of `G_σ`, and is `0` otherwise, so that it takes no proof as an argument.
For a symplectic connection whose atlas has symplectic trivializations along loops, the holonomy
of every smooth `1`-periodic loop lies in `G_σ`
(`TauCeti.IsEhresmannConnection.IsSymplectic.parallelTransportInDiffeomorph_mem_isotopyStabilizer`).

Read through a symplectic trivialization `Φ` along `γ` that starts at the chart `A.trivAt b₀`
(`TauCeti.MapFiber.Atlas.IsSymplecticTrivializationAlong.normalize` makes any one do so), the
transport along `γ` is a diffeotopy preserving `σ` that ends at the holonomy
(`TauCeti.MapFiber.Atlas.IsSymplecticTrivializationAlong.final_transportDiffeotopy`), so
`holonomyFlux` is the class of its flux.

The holonomy flux depends only on the loop on `[0, 1]` (`holonomyFlux_congr`), and not on its
parametrization (`holonomyFlux_reparam`, from
`TauCeti.IsEhresmannConnection.parallelTransportIn_comp`). Since `TauCeti.endpointFlux σ` is a
homomorphism, a curve whose holonomy is the composite of two holonomies in `G_σ` has the sum of
their holonomy fluxes. The holonomy around the loop concatenation
`SymplecticGeometry.loopConcat γ₁ γ₂` of two loops is such a composite
(`TauCeti.IsEhresmannConnection.parallelTransportIn_loopConcat`), so for a symplectic
connection with symplectic trivializations along loops its holonomy flux is the sum of those of
`γ₁` and `γ₂`.

On a closed fibre with `σ` symplectic, the kernel of the endpoint flux is the Hamiltonian group
(`TauCeti.ker_endpointFlux'`). So `holonomyFlux` vanishes exactly when the holonomy is
Hamiltonian, and a symplectic connection is Hamiltonian exactly when `holonomyFlux` vanishes on
all smooth `1`-periodic loops; over a connected base the loops at one point suffice
(`TauCeti.IsEhresmannConnection.IsHamiltonian.of_forall_loop_at`).

Now let `τ` be a closed two-form on `M` restricting to `σ` on the fibres, and `hD` its connection.
Its curvature is Hamiltonian (`hasHamiltonianCurvature_of_isClosed`), so its holonomy around a
loop that bounds a smooth disc is Hamiltonian
(`hasHamiltonianDiscHolonomy_of_hasHamiltonianCurvature`) and has zero flux.
A null-homotopic smooth loop bounds a smooth disc
(`SymplecticGeometry.boundsSmoothDisc_of_homotopic_refl`). If `γ₁` and `γ₂` are homotopic loops
at `b₀`, both loop concatenations of `γ₁` and of `γ₂` with `γ₂` run backwards are null-homotopic,
so by additivity `γ₁` and `γ₂` have the same holonomy flux. Every loop at `b₀` is homotopic to a
smooth `1`-periodic one (`Path.exists_homotopic_contMDiff_periodic`), so the holonomy flux is a
homomorphism on the fundamental group at `b₀`, and `TauCeti.HurewiczOne.homologyLift` makes it the
homomorphism `H₁(B; ℤ) → H¹_dR(F) ⧸ Γ_σ` of [McDuffSalamon2017], §6.5. It vanishes exactly when the
connection of `τ` is Hamiltonian.

## Main definitions

* `TauCeti.IsEhresmannConnection.holonomyFlux hD σ e₀ γ`: the endpoint flux of the holonomy of
  `γ` read in `e₀`, in `H¹_dR(F) ⧸ Γ_σ`.
* `TauCeti.IsEhresmannConnection.holonomyFluxLoopHom`: for a closed connection two-form, the
  holonomy flux as a homomorphism on the fundamental group at `b₀`.
* `TauCeti.IsEhresmannConnection.holonomyFluxHom`: its lift to `H₁(B; ℤ)`.

## Main results

* `TauCeti.IsEhresmannConnection.holonomyFlux_of_mem`: when the holonomy is an element `φ` of the
  isotopy stabilizer, `holonomyFlux` is the endpoint flux of `φ`.
* `TauCeti.IsEhresmannConnection.IsSymplectic.holonomyFlux_eq`: through a symplectic
  trivialization along `γ` that starts at the chart, it is the class of the flux of the transport
  diffeotopy.
* `TauCeti.IsEhresmannConnection.holonomyFlux_reparam`: a reparametrization `γ ∘ φ` with
  `φ 0 = 0` and `φ 1 = 1` has the holonomy flux of `γ`.
* `TauCeti.IsEhresmannConnection.holonomyFlux_eq_add_of_parallelTransportIn_eq_comp`: when two
  holonomies lie in the isotopy stabilizer, a curve whose holonomy is their composite has the sum
  of their holonomy fluxes.
* `TauCeti.IsEhresmannConnection.IsSymplectic.holonomyFlux_concat`: for a symplectic connection
  with symplectic trivializations along loops, the loop concatenation
  `SymplecticGeometry.loopConcat γ₁ γ₂` of two smooth `1`-periodic loops at one point has the sum
  of their holonomy fluxes.
* `TauCeti.IsEhresmannConnection.holonomyFlux_eq_zero_iff`: on a closed fibre with `σ`
  nondegenerate, it vanishes exactly when the holonomy is a Hamiltonian diffeomorphism;
  `IsSymplectic.holonomyFlux_eq_zero_iff_exists_mem_hamiltonianGroup` is the form for a smooth
  loop of a symplectic connection with symplectic trivializations along loops.

In the namespace `TauCeti.IsEhresmannConnection.IsSymplectic`:

* `isHamiltonian_iff_holonomyFlux_eq_zero`: a symplectic connection with symplectic
  trivializations along loops is Hamiltonian exactly when `holonomyFlux` vanishes on every smooth
  `1`-periodic loop, read in every chart at its base point.
* `isHamiltonian_iff_forall_loop_at_holonomyFlux_eq_zero`: over a connected base, the loops at
  one point `b₀`, read in `A.trivAt b₀`, suffice.

For a closed connection two-form, in the namespace `TauCeti.IsEhresmannConnection`:

* `holonomyFlux_eq_zero_of_boundsSmoothDisc`: a smooth loop that bounds a smooth disc has zero
  holonomy flux.
* `holonomyFlux_eq_of_homotopic`: smooth loops that are homotopic as loops at `b₀` have the same
  holonomy flux.
* `holonomyFluxLoopHom_apply`, `holonomyFluxHom_loopClass`: the value of the homomorphisms on
  the class of a smooth loop is its holonomy flux.
* `isHamiltonian_iff_holonomyFluxHom_eq_zero`: the connection is Hamiltonian exactly when
  `holonomyFluxHom` vanishes.

## References

* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed.][McDuffSalamon2017],
  §6.5 and §10.2.
-/

public noncomputable section

open Function
open scoped ContDiff Manifold

namespace TauCeti

namespace IsEhresmannConnection

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF]
  {HF : Type*} [TopologicalSpace HF] {IF : ModelWithCorners ℝ EF HF}

section Definition

variable {F : Type*} [TopologicalSpace F] [ChartedSpace HF F] [IsManifold IF ∞ F]
  {n : ℕ∞} {proj : M → B} {D : Π x : M, Submodule ℝ (TangentSpace IM x)}

open Classical in
/-- The *holonomy flux* of an Ehresmann connection `D` around a loop `γ`, read in a
trivialization `e₀`, for a closed two-form `σ` on the fibre: when the holonomy of `γ` read in
`e₀`, the map `hD.parallelTransportIn e₀ e₀ γ 0 1` of transport along `γ` from `0` to `1`, is an
element `φ` of the isotopy stabilizer of `σ`, it is the endpoint flux of `φ` in
`H¹_dR(F) ⧸ Γ_σ` (`holonomyFlux_of_mem`), and it is `0` otherwise. -/
def holonomyFlux (hD : IsEhresmannConnection IM IB n proj D) (σ : closedForms IF F 2)
    (e₀ : Bundle.Trivialization F proj) (γ : ℝ → B) : deRhamCohomology IF F 1 ⧸ fluxGroup σ :=
  extend (fun φ : SmoothForm.isotopyStabilizer σ.val ↦ ⇑(φ : F ≃ₘ⟮IF, IF⟯ F))
    (fun φ ↦ Multiplicative.toAdd (endpointFlux σ φ)) 0 (hD.parallelTransportIn e₀ e₀ γ 0 1)

theorem holonomyFlux_def (hD : IsEhresmannConnection IM IB n proj D) (σ : closedForms IF F 2)
    (e₀ : Bundle.Trivialization F proj) (γ : ℝ → B) :
    hD.holonomyFlux σ e₀ γ =
      extend (fun φ : SmoothForm.isotopyStabilizer σ.val ↦ ⇑(φ : F ≃ₘ⟮IF, IF⟯ F))
        (fun φ ↦ Multiplicative.toAdd (endpointFlux σ φ)) 0
        (hD.parallelTransportIn e₀ e₀ γ 0 1) :=
  (rfl)

/-- **The holonomy flux is the endpoint flux of the holonomy.** If the holonomy of `γ` read in
`e₀` is a diffeomorphism `φ` in the isotopy stabilizer of `σ`, the holonomy flux is the endpoint
flux of `φ`. For a smooth symplectic connection whose atlas has symplectic trivializations along
loops, `IsSymplectic.parallelTransportInDiffeomorph_mem_isotopyStabilizer` gives such a `φ` for
every smooth `1`-periodic loop. -/
theorem holonomyFlux_of_mem (hD : IsEhresmannConnection IM IB n proj D) {σ : closedForms IF F 2}
    {e₀ : Bundle.Trivialization F proj} {γ : ℝ → B} {φ : F ≃ₘ⟮IF, IF⟯ F}
    (hφ : φ ∈ SmoothForm.isotopyStabilizer σ.val)
    (h : ⇑φ = hD.parallelTransportIn e₀ e₀ γ 0 1) :
    hD.holonomyFlux σ e₀ γ = Multiplicative.toAdd (endpointFlux σ ⟨φ, hφ⟩) := by
  rw [holonomyFlux_def, ← h]
  exact (DFunLike.coe_injective.comp Subtype.val_injective).extend_apply
    (fun ψ : SmoothForm.isotopyStabilizer σ.val ↦ Multiplicative.toAdd (endpointFlux σ ψ)) 0 ⟨φ, hφ⟩

/-- The holonomy flux of `γ` depends only on `γ` on `[0, 1]`. -/
theorem holonomyFlux_congr (hD : IsEhresmannConnection IM IB n proj D) (σ : closedForms IF F 2)
    (e₀ : Bundle.Trivialization F proj) {γ₁ γ₂ : ℝ → B} (h : Set.EqOn γ₁ γ₂ (Set.Icc 0 1)) :
    hD.holonomyFlux σ e₀ γ₁ = hD.holonomyFlux σ e₀ γ₂ := by
  rw [holonomyFlux_def, holonomyFlux_def,
    hD.parallelTransportIn_congr (h.mono (Set.uIcc_of_le zero_le_one).subset)]

/-- **Composed holonomies add their fluxes.** Let `γ₁` and `γ₂` be curves whose holonomies read
in `e₀` are diffeomorphisms `φ₁` and `φ₂` in the isotopy stabilizer of `σ`. If the holonomy of a
curve `c` read in `e₀` is that of `γ₁` followed by that of `γ₂`, then the holonomy flux of `c` is
the sum of those of `γ₁` and of `γ₂`. -/
theorem holonomyFlux_eq_add_of_parallelTransportIn_eq_comp
    (hD : IsEhresmannConnection IM IB n proj D) {σ : closedForms IF F 2}
    {e₀ : Bundle.Trivialization F proj} {c γ₁ γ₂ : ℝ → B} {φ₁ φ₂ : F ≃ₘ⟮IF, IF⟯ F}
    (hφ₁ : φ₁ ∈ SmoothForm.isotopyStabilizer σ.val)
    (hφ₂ : φ₂ ∈ SmoothForm.isotopyStabilizer σ.val)
    (e₁ : ⇑φ₁ = hD.parallelTransportIn e₀ e₀ γ₁ 0 1)
    (e₂ : ⇑φ₂ = hD.parallelTransportIn e₀ e₀ γ₂ 0 1)
    (hc : hD.parallelTransportIn e₀ e₀ c 0 1 =
      hD.parallelTransportIn e₀ e₀ γ₂ 0 1 ∘ hD.parallelTransportIn e₀ e₀ γ₁ 0 1) :
    hD.holonomyFlux σ e₀ c = hD.holonomyFlux σ e₀ γ₁ + hD.holonomyFlux σ e₀ γ₂ := by
  have hmul : ⇑(φ₂ * φ₁) = hD.parallelTransportIn e₀ e₀ c 0 1 := by
    rw [Diffeomorph.coe_mul, e₁, e₂, hc]
  have hsub : (⟨φ₂ * φ₁, mul_mem hφ₂ hφ₁⟩ : SmoothForm.isotopyStabilizer σ.val) =
      ⟨φ₂, hφ₂⟩ * ⟨φ₁, hφ₁⟩ := Subtype.ext (Subgroup.coe_mul _ ⟨φ₂, hφ₂⟩ ⟨φ₁, hφ₁⟩).symm
  rw [hD.holonomyFlux_of_mem (mul_mem hφ₂ hφ₁) hmul, hD.holonomyFlux_of_mem hφ₁ e₁,
    hD.holonomyFlux_of_mem hφ₂ e₂, hsub, map_mul, toAdd_mul, add_comm]

end Definition

section Kernel

variable [IF.Boundaryless] [FiniteDimensional ℝ EF] {F : Type} [TopologicalSpace F]
  [ChartedSpace HF F] [IsManifold IF ∞ F] [T2Space F] [CompactSpace F]
  {n : ℕ∞} {proj : M → B} {D : Π x : M, Submodule ℝ (TangentSpace IM x)}

/-- **The holonomy flux vanishes exactly on Hamiltonian holonomy.** Let `σ` be a nondegenerate
closed two-form on a closed manifold `F`. If the holonomy of `γ` read in `e₀` is a diffeomorphism
`φ` in the isotopy stabilizer of `σ`, the holonomy flux vanishes exactly when `φ` is a
Hamiltonian diffeomorphism of `σ`. -/
theorem holonomyFlux_eq_zero_iff (hD : IsEhresmannConnection IM IB n proj D)
    {σ : closedForms IF F 2} (hσ : SmoothTwoForm.IsNondegenerate σ.val)
    {e₀ : Bundle.Trivialization F proj} {γ : ℝ → B} {φ : F ≃ₘ⟮IF, IF⟯ F}
    (hφ : φ ∈ SmoothForm.isotopyStabilizer σ.val)
    (h : ⇑φ = hD.parallelTransportIn e₀ e₀ γ 0 1) :
    hD.holonomyFlux σ e₀ γ = 0 ↔ φ ∈ SmoothForm.hamiltonianGroup σ.val := by
  rw [hD.holonomyFlux_of_mem hφ h, toAdd_eq_zero, ← MonoidHom.mem_ker, ker_endpointFlux' hσ,
    Subgroup.mem_subgroupOf]

end Kernel

variable [FiniteDimensional ℝ EM] [IM.Boundaryless] [T2Space M] [FiniteDimensional ℝ EB]
  [IsManifold IB ∞ B] [IB.Boundaryless] [T2Space B]

section Smooth

variable [CompleteSpace EF] {F : Type*} [TopologicalSpace F] [ChartedSpace HF F]
  [IsManifold IF ∞ F] [BoundarylessManifold IF F] {proj : M → B}
  {D : Π x : M, Submodule ℝ (TangentSpace IM x)}
  {A : MapFiber.Atlas F proj}

/-- **The holonomy flux through a symplectic trivialization.** Let `D` be a smooth symplectic
Ehresmann connection on a proper map with a smooth atlas `A`, `γ` a smooth `1`-periodic loop,
and `Φ` a symplectic trivialization along `γ` that starts at the chart `A.trivAt b₀`
(`MapFiber.Atlas.IsSymplecticTrivializationAlong.normalize` turns any symplectic trivialization
into one that does). Then the holonomy flux of `γ` read in `A.trivAt b₀` is the class of the flux
of the transport diffeotopy read in `Φ`. -/
theorem IsSymplectic.holonomyFlux_eq {hD : IsEhresmannConnection IM IB ∞ proj D}
    {σ : closedForms IF F 2}
    (h : hD.IsSymplectic A σ.val) (hfp : IsProperMap proj) (hA : A.IsContMDiff ∞ IB IF IM)
    {γ : ℝ → B} (hγ : ContMDiff 𝓘(ℝ, ℝ) IB ∞ γ) (hγp : Periodic γ 1) {Φ : ℝ × F → M}
    (hΦ : A.IsSymplecticTrivializationAlong IM σ.val γ Φ) {b₀ : B}
    (hb₀ : γ 0 ∈ (A.trivAt b₀).baseSet)
    (h₀ : ∀ v, Φ (0, v) = (A.trivAt b₀).toOpenPartialHomeomorph.symm (γ 0, v)) :
    hD.holonomyFlux σ (A.trivAt b₀) γ =
      ((hΦ.transportDiffeotopy hD hfp hA hγ).flux σ (SmoothForm.final_mem_diffeomorphStabilizer
        (hΦ.timeSlice_transportDiffeotopy_mem_diffeomorphStabilizer hD hfp hA hγ h)) :
        deRhamCohomology IF F 1 ⧸ fluxGroup σ) := by
  have hfin := hΦ.final_transportDiffeotopy hD hfp hA hγ hb₀ (hγp.eq ▸ hb₀) h₀
  have hT := hΦ.timeSlice_transportDiffeotopy_mem_diffeomorphStabilizer hD hfp hA hγ h
  have hmem : (hΦ.transportDiffeotopy hD hfp hA hγ).final ∈ SmoothForm.isotopyStabilizer σ.val :=
    SmoothForm.final_mem_isotopyStabilizer hT
  rw [hD.holonomyFlux_of_mem hmem (by rw [hfin, coe_parallelTransportInDiffeomorph]),
    endpointFlux_apply _ hT rfl, toAdd_ofAdd]

end Smooth

section Concat

variable {F : Type*} [TopologicalSpace F] [ChartedSpace HF F] [IsManifold IF ∞ F]
  {proj : M → B} {D : Π x : M, Submodule ℝ (TangentSpace IM x)}

/-- **Reparametrization does not change the holonomy flux.** Let `D` be a `C^n` Ehresmann
connection, `1 ≤ n`, on a proper `C^(n+1)` map, `γ` a `C^(n+1)` curve in the base and `φ : ℝ → ℝ`
a `C²` map with `φ 0 = 0` and `φ 1 = 1`. Then `γ ∘ φ` and `γ` have the same holonomy flux. -/
theorem holonomyFlux_reparam {n : ℕ∞} (hD : IsEhresmannConnection IM IB n proj D) (hn : 1 ≤ n)
    (hf : ContMDiff IM IB (n + 1) proj) (hfp : IsProperMap proj) {γ : ℝ → B}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) IB (n + 1) γ) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (h₀ : φ 0 = 0)
    (h₁ : φ 1 = 1) (σ : closedForms IF F 2) (e₀ : Bundle.Trivialization F proj) :
    hD.holonomyFlux σ e₀ (γ ∘ φ) = hD.holonomyFlux σ e₀ γ := by
  rw [holonomyFlux_def, holonomyFlux_def, hD.parallelTransportIn_comp hn hf hfp hγ hφ, h₀, h₁]

variable [CompleteSpace EF] [BoundarylessManifold IF F] {A : MapFiber.Atlas F proj}

/-- **The holonomy flux of the concatenation of two loops is the sum.** Let `D` be a smooth
symplectic Ehresmann connection on a proper map with a smooth atlas `A` that has symplectic
trivializations along loops, and `γ₁ γ₂` smooth `1`-periodic loops at the same point, which lies
in the base set of the chart `A.trivAt b`. Read in `A.trivAt b`, the holonomy flux of their loop
concatenation `SymplecticGeometry.loopConcat γ₁ γ₂`, a smooth `1`-periodic loop at that point
(`ContMDiff.loopConcat`, `SymplecticGeometry.loopConcat_periodic`,
`SymplecticGeometry.loopConcat_zero`), is the sum of those of `γ₁` and of `γ₂`. -/
theorem IsSymplectic.holonomyFlux_concat {hD : IsEhresmannConnection IM IB ∞ proj D}
    {σ : closedForms IF F 2} (h : hD.IsSymplectic A σ.val) (hfp : IsProperMap proj)
    (hA : A.IsContMDiff ∞ IB IF IM) (hL : A.HasSymplecticTrivializationsAlongLoops IB IM σ.val)
    {γ₁ γ₂ : ℝ → B} (hγ₁ : ContMDiff 𝓘(ℝ, ℝ) IB ∞ γ₁) (hγ₂ : ContMDiff 𝓘(ℝ, ℝ) IB ∞ γ₂)
    (hγ₁p : Periodic γ₁ 1) (hγ₂p : Periodic γ₂ 1) (h₀ : γ₁ 0 = γ₂ 0) {b : B}
    (hb : γ₁ 0 ∈ (A.trivAt b).baseSet) :
    hD.holonomyFlux σ (A.trivAt b) (SymplecticGeometry.loopConcat γ₁ γ₂) =
      hD.holonomyFlux σ (A.trivAt b) γ₁ + hD.holonomyFlux σ (A.trivAt b) γ₂ := by
  have hb₂ : γ₂ 0 ∈ (A.trivAt b).baseSet := h₀ ▸ hb
  have hf : ContMDiff IM IB ((⊤ : ℕ∞) + 1) proj := hA.contMDiff_proj.of_le (by simp)
  exact hD.holonomyFlux_eq_add_of_parallelTransportIn_eq_comp
    (h.parallelTransportInDiffeomorph_mem_isotopyStabilizer hfp hA hL hγ₁ hγ₁p hb)
    (h.parallelTransportInDiffeomorph_mem_isotopyStabilizer hfp hA hL hγ₂ hγ₂p hb₂)
    (coe_parallelTransportInDiffeomorph ..) (coe_parallelTransportInDiffeomorph ..)
    (hD.parallelTransportIn_loopConcat le_top hf hfp (hγ₁.of_le (by simp)) (hγ₂.of_le (by simp))
      (by rw [hγ₁p.eq, h₀]) (by rw [hγ₂p.eq, h₀]) _ hb hb₂)

end Concat

section Criterion

variable [IF.Boundaryless] [FiniteDimensional ℝ EF] {F : Type} [TopologicalSpace F]
  [ChartedSpace HF F] [IsManifold IF ∞ F] [T2Space F] [CompactSpace F]
  {proj : M → B} {D : Π x : M, Submodule ℝ (TangentSpace IM x)}
  {A : MapFiber.Atlas F proj} {hD : IsEhresmannConnection IM IB ∞ proj D}
  {σ : closedForms IF F 2}

/-- **Vanishing holonomy flux, for a smooth loop.** Let `D` be a smooth symplectic Ehresmann
connection on a proper map with a smooth atlas `A` that has symplectic trivializations along
loops, with a closed fibre `F` and `σ` nondegenerate. For a smooth `1`-periodic loop `γ` and a
chart `A.trivAt b` at `γ 0`, the holonomy flux of `γ` read in this chart vanishes exactly when
the holonomy of `γ` read in it is a Hamiltonian diffeomorphism. -/
theorem IsSymplectic.holonomyFlux_eq_zero_iff_exists_mem_hamiltonianGroup
    (h : hD.IsSymplectic A σ.val) (hfp : IsProperMap proj) (hA : A.IsContMDiff ∞ IB IF IM)
    (hL : A.HasSymplecticTrivializationsAlongLoops IB IM σ.val)
    (hσ : SmoothTwoForm.IsNondegenerate σ.val) {γ : ℝ → B} (hγ : ContMDiff 𝓘(ℝ, ℝ) IB ∞ γ)
    (hγp : Periodic γ 1) {b : B} (hb : γ 0 ∈ (A.trivAt b).baseSet) :
    hD.holonomyFlux σ (A.trivAt b) γ = 0 ↔ ∃ φ ∈ SmoothForm.hamiltonianGroup σ.val,
      ⇑φ = hD.parallelTransportIn (A.trivAt b) (A.trivAt b) γ 0 1 := by
  have key := hD.exists_mem_coe_eq_parallelTransportIn_iff (A.trivAt b) (A.trivAt b) γ 0 1 le_top
    (hA.contMDiff_proj.of_le (by simp)) hfp (hγ.of_le (by simp)) (hA.contMDiffOn_trivAt b)
    (hA.contMDiffOn_trivAt_symm b) (hA.contMDiffOn_trivAt b) (hA.contMDiffOn_trivAt_symm b) hb
    (hγp.eq ▸ hb) (SmoothForm.hamiltonianGroup σ.val : Set (F ≃ₘ⟮IF, IF⟯ F))
  simp only [SetLike.mem_coe] at key
  rw [key]
  exact hD.holonomyFlux_eq_zero_iff hσ
    (h.parallelTransportInDiffeomorph_mem_isotopyStabilizer hfp hA hL hγ hγp hb)
    (coe_parallelTransportInDiffeomorph ..)

/-- **The Hamiltonian criterion.** Let `D` be a smooth symplectic Ehresmann connection on a
proper map with a smooth atlas `A` that has symplectic trivializations along loops, with a closed
fibre `F` and `σ` nondegenerate. Then `D` is Hamiltonian exactly when, for every smooth
`1`-periodic loop `γ` and every chart `A.trivAt b` at `γ 0`, the holonomy flux of `γ` read in this
chart vanishes. -/
theorem IsSymplectic.isHamiltonian_iff_holonomyFlux_eq_zero (h : hD.IsSymplectic A σ.val)
    (hfp : IsProperMap proj) (hA : A.IsContMDiff ∞ IB IF IM)
    (hL : A.HasSymplecticTrivializationsAlongLoops IB IM σ.val)
    (hσ : SmoothTwoForm.IsNondegenerate σ.val) :
    hD.IsHamiltonian A σ.val ↔ ∀ γ : ℝ → B, ContMDiff 𝓘(ℝ, ℝ) IB ∞ γ → Periodic γ 1 →
      ∀ b : B, γ 0 ∈ (A.trivAt b).baseSet → hD.holonomyFlux σ (A.trivAt b) γ = 0 := by
  rw [isHamiltonian_def, and_iff_right h]
  exact forall_congr' fun γ ↦ forall_congr' fun hγ ↦ forall_congr' fun hγp ↦
    forall_congr' fun b ↦ forall_congr' fun hb ↦
      (h.holonomyFlux_eq_zero_iff_exists_mem_hamiltonianGroup hfp hA hL hσ hγ hγp hb).symm

/-- **The Hamiltonian criterion at one point.** Let `D` be a smooth symplectic Ehresmann
connection on a proper map with a smooth atlas `A` that has symplectic trivializations along
loops, over a connected base, with a closed fibre `F` and `σ` nondegenerate, and let `b₀ : B`.
Then `D` is Hamiltonian exactly when the holonomy flux, read in `A.trivAt b₀`, vanishes on every
smooth `1`-periodic loop `γ` with `γ 0 = b₀`. -/
theorem IsSymplectic.isHamiltonian_iff_forall_loop_at_holonomyFlux_eq_zero [PreconnectedSpace B]
    (h : hD.IsSymplectic A σ.val) (hfp : IsProperMap proj) (hA : A.IsContMDiff ∞ IB IF IM)
    (hL : A.HasSymplecticTrivializationsAlongLoops IB IM σ.val)
    (hσ : SmoothTwoForm.IsNondegenerate σ.val) (b₀ : B) :
    hD.IsHamiltonian A σ.val ↔ ∀ γ : ℝ → B, ContMDiff 𝓘(ℝ, ℝ) IB ∞ γ → Periodic γ 1 →
      γ 0 = b₀ → hD.holonomyFlux σ (A.trivAt b₀) γ = 0 := by
  refine ⟨fun hH γ hγ hγp hγ0 ↦ (h.isHamiltonian_iff_holonomyFlux_eq_zero hfp hA hL hσ).1 hH
    γ hγ hγp b₀ (hγ0 ▸ A.mem_baseSet_trivAt b₀), fun hz ↦
    IsHamiltonian.of_forall_loop_at hfp hA h b₀ fun γ hγ hγp hγ0 ↦ ?_⟩
  exact (h.holonomyFlux_eq_zero_iff_exists_mem_hamiltonianGroup hfp hA hL hσ hγ hγp
    (hγ0 ▸ A.mem_baseSet_trivAt b₀)).1 (hz γ hγ hγp hγ0)

end Criterion

section Homotopy

open SymplecticGeometry

variable [IF.Boundaryless] [FiniteDimensional ℝ EF] {F : Type} [TopologicalSpace F]
  [ChartedSpace HF F] [IsManifold IF ∞ F] [T2Space F] [CompactSpace F] [PreconnectedSpace F]
  {proj : M → B} {A : MapFiber.Atlas F proj} {σ : closedForms IF F 2} {τ : SmoothTwoForm IM M}
  {hD : IsEhresmannConnection IM IB ∞ proj (SmoothTwoForm.horizontalDistribution IB proj τ)}

/-- **Loops that bound discs have no holonomy flux, for a closed form.** Let `A` be a smooth atlas
with a closed preconnected fibre `F`, whose coordinate changes preserve a symplectic form `σ`, and
that has symplectic trivializations along loops, and let `τ` be a closed two-form on `M` that
restricts to `σ` on the fibres of `A`, with connection `hD`. A smooth `1`-periodic loop `γ` that
bounds a smooth disc has zero holonomy flux, read in any chart at `γ 0`. -/
theorem holonomyFlux_eq_zero_of_boundsSmoothDisc (hA : A.IsContMDiff ∞ IB IF IM)
    (hG : A.HasStructureGroup (SmoothForm.diffeomorphStabilizer σ.val))
    (hσ : SmoothTwoForm.IsSymplectic σ.val)
    (hL : A.HasSymplecticTrivializationsAlongLoops IB IM σ.val)
    (hτ : τ.IsClosed) (hr : A.RestrictsTo σ.val τ) {γ : ℝ → B}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) IB ∞ γ) (hγp : Periodic γ 1) (hΔ : BoundsSmoothDisc IB γ) {b : B}
    (hb : γ 0 ∈ (A.trivAt b).baseSet) : hD.holonomyFlux σ (A.trivAt b) γ = 0 := by
  have hfp : IsProperMap proj := A.isProperMap_proj
  have hS := hτ.isVerticallyClosed.isSymplectic hfp hA hD hr
  exact (hS.holonomyFlux_eq_zero_iff_exists_mem_hamiltonianGroup hfp hA hL hσ.isNondegenerate hγ
    hγp hb).2 ((hasHamiltonianDiscHolonomy_def ..).1
      (hasHamiltonianDiscHolonomy_of_hasHamiltonianCurvature hσ hfp hA hG hS
        (hD.hasHamiltonianCurvature_of_isClosed le_rfl hA hτ hr)) γ hΔ b hb)

/-- **The holonomy flux of a closed form is invariant under homotopy.** Under the hypotheses of
`holonomyFlux_eq_zero_of_boundsSmoothDisc`, let `γ₁` and `γ₂` be smooth `1`-periodic loops whose
restrictions `p₁` and `p₂` to `[0, 1]` are loops at `b₀` that are homotopic relative to their
endpoints. Then `γ₁` and `γ₂` have the same holonomy flux, read in any chart at `b₀`. -/
theorem holonomyFlux_eq_of_homotopic (hA : A.IsContMDiff ∞ IB IF IM)
    (hG : A.HasStructureGroup (SmoothForm.diffeomorphStabilizer σ.val))
    (hσ : SmoothTwoForm.IsSymplectic σ.val)
    (hL : A.HasSymplecticTrivializationsAlongLoops IB IM σ.val)
    (hτ : τ.IsClosed) (hr : A.RestrictsTo σ.val τ) {b₀ b : B} (hb : b₀ ∈ (A.trivAt b).baseSet)
    {γ₁ γ₂ : ℝ → B} (hγ₁ : ContMDiff 𝓘(ℝ, ℝ) IB ∞ γ₁) (hγ₂ : ContMDiff 𝓘(ℝ, ℝ) IB ∞ γ₂)
    (hγ₁p : Periodic γ₁ 1) (hγ₂p : Periodic γ₂ 1) {p₁ p₂ : Path b₀ b₀}
    (hp₁ : ∀ t : unitInterval, p₁ t = γ₁ t) (hp₂ : ∀ t : unitInterval, p₂ t = γ₂ t)
    (h : p₁.Homotopic p₂) :
    hD.holonomyFlux σ (A.trivAt b) γ₁ = hD.holonomyFlux σ (A.trivAt b) γ₂ := by
  have hfp : IsProperMap proj := A.isProperMap_proj
  have hS := hτ.isVerticallyClosed.isSymplectic hfp hA hD hr
  have hstart {γ : ℝ → B} {p : Path b₀ b₀} (hp : ∀ t : unitInterval, p t = γ t) : γ 0 = b₀ := by
    simpa using (hp 0).symm
  -- `γ₂` run backwards, whose restriction to `[0, 1]` is `p₂.symm`.
  set γ₃ : ℝ → B := fun t ↦ γ₂ (-t)
  have hγ₃ : ContMDiff 𝓘(ℝ, ℝ) IB ∞ γ₃ := hγ₂.comp contDiff_neg.contMDiff
  have hγ₃p : Periodic γ₃ 1 := fun t ↦ by
    simp only [γ₃, neg_add, ← sub_eq_add_neg, hγ₂p.sub_eq]
  have hp₃ (t : unitInterval) : p₂.symm t = γ₃ t := by
    rw [Path.symm_apply, Function.comp_apply, hp₂, unitInterval.coe_symm_eq]
    simp only [γ₃]
    rw [← hγ₂p (-(t : ℝ)), neg_add_eq_sub]
  have h₃ : γ₃ 0 = b₀ := hstart hp₃
  -- A loop homotopic to `p₂`, followed by `γ₃`, bounds a disc, so its flux vanishes.
  have key {γ : ℝ → B} {p : Path b₀ b₀} (hγ : ContMDiff 𝓘(ℝ, ℝ) IB ∞ γ) (hγp : Periodic γ 1)
      (hp : ∀ t : unitInterval, p t = γ t) (hh : p.Homotopic p₂) :
      hD.holonomyFlux σ (A.trivAt b) γ + hD.holonomyFlux σ (A.trivAt b) γ₃ = 0 := by
    have h₀ := hstart hp
    have hc := hγ.loopConcat hγ₃ (by rw [hγp.eq, h₀, h₃]) (by rw [hγ₃p.eq, h₀, h₃])
    have hq (t : unitInterval) : p.collaredTrans p₂.symm t = loopConcat γ γ₃ t :=
      (loopConcat_apply_eq_collaredTrans hp hp₃ t).symm
    have hh' : (p.collaredTrans p₂.symm).Homotopic (Path.refl b₀) :=
      (Path.Homotopic.symm ⟨Path.Homotopy.reparam _ _ Path.continuous_collaredTransReparam
        Path.collaredTransReparam_zero Path.collaredTransReparam_one⟩).trans
          ((hh.hcomp (Path.Homotopic.refl _)).trans
            (Path.Homotopic.symm ⟨Path.Homotopy.reflTransSymm p₂⟩))
    have hc₀ : loopConcat γ γ₃ 0 = b₀ := by rw [loopConcat_zero, h₀]
    rw [← hS.holonomyFlux_concat hfp hA hL hγ hγ₃ hγp hγ₃p (h₀.trans h₃.symm) (h₀ ▸ hb)]
    refine holonomyFlux_eq_zero_of_boundsSmoothDisc hA hG hσ hL hτ hr hc
      (loopConcat_periodic _ _) ?_ (hc₀ ▸ hb)
    clear_value γ₃
    subst hc₀
    exact boundsSmoothDisc_of_homotopic_refl hc (loopConcat_periodic _ _) _ hq hh'
  exact add_right_cancel ((key hγ₁ hγ₁p hp₁ h).trans
    (key hγ₂ hγ₂p hp₂ (Path.Homotopic.refl _)).symm)

end Homotopy

end IsEhresmannConnection

/-! ### The homomorphism on first homology -/

namespace IsEhresmannConnection

open SymplecticGeometry

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} [IM.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M] [T2Space M]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} [IB.Boundaryless]
  {B : Type} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B] [T2Space B]
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF] [FiniteDimensional ℝ EF]
  {HF : Type*} [TopologicalSpace HF] {IF : ModelWithCorners ℝ EF HF} [IF.Boundaryless]
  {F : Type} [TopologicalSpace F] [ChartedSpace HF F] [IsManifold IF ∞ F] [T2Space F]
  [CompactSpace F] [PreconnectedSpace F]
  {proj : M → B} {A : MapFiber.Atlas F proj} {σ : closedForms IF F 2} {τ : SmoothTwoForm IM M}
  {hD : IsEhresmannConnection IM IB ∞ proj (SmoothTwoForm.horizontalDistribution IB proj τ)}

/-- Every element of the fundamental group at `b₀` is the class of a loop that agrees on `[0, 1]`
with a smooth `1`-periodic curve. -/
private theorem exists_smooth_rep (b₀ : B) (g : FundamentalGroup B b₀) :
    ∃ γ : ℝ → B, ContMDiff 𝓘(ℝ, ℝ) IB ∞ γ ∧ Periodic γ 1 ∧ ∃ q : Path b₀ b₀,
      (∀ t : unitInterval, q t = γ t) ∧
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q) = g := by
  obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
  obtain ⟨γ, hγ, hγp, q, hq, hpq⟩ := p.exists_homotopic_contMDiff_periodic (J := IB) ⊤
  exact ⟨γ, hγ, hγp, q, hq, by rw [← Path.Homotopic.Quotient.eq.2 hpq, hp]⟩

/-- The holonomy flux of the smooth representative chosen by `exists_smooth_rep` for the class of a
loop `q` is that of any smooth `1`-periodic curve that agrees with `q` on `[0, 1]`. -/
private theorem holonomyFlux_choose_eq (hA : A.IsContMDiff ∞ IB IF IM)
    (hG : A.HasStructureGroup (SmoothForm.diffeomorphStabilizer σ.val))
    (hσ : SmoothTwoForm.IsSymplectic σ.val)
    (hL : A.HasSymplecticTrivializationsAlongLoops IB IM σ.val) (hτ : τ.IsClosed)
    (hr : A.RestrictsTo σ.val τ) {b₀ : B} {g : FundamentalGroup B b₀} {γ : ℝ → B}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) IB ∞ γ) (hγp : Periodic γ 1) {q : Path b₀ b₀}
    (hq : ∀ t : unitInterval, q t = γ t)
    (hg : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q) = g) :
    hD.holonomyFlux σ (A.trivAt b₀) (exists_smooth_rep (IB := IB) b₀ g).choose =
      hD.holonomyFlux σ (A.trivAt b₀) γ := by
  obtain ⟨hγ', hγp', q', hq', hg'⟩ := (exists_smooth_rep (IB := IB) b₀ g).choose_spec
  exact holonomyFlux_eq_of_homotopic hA hG hσ hL hτ hr (A.mem_baseSet_trivAt b₀) hγ' hγ hγp' hγp
    hq' hq (Path.Homotopic.Quotient.eq.1 (congrArg FundamentalGroup.toPath (hg'.trans hg.symm)))

variable (hD) in
/-- The homomorphism on the fundamental group at `b₀` given by the holonomy flux of a closed
connection two-form `τ` restricting to `σ`, read in the chart `A.trivAt b₀`: it sends the class of
a loop that agrees on `[0, 1]` with a smooth `1`-periodic curve `γ` to the holonomy flux of `γ`
(`holonomyFluxLoopHom_apply`). -/
def holonomyFluxLoopHom (hA : A.IsContMDiff ∞ IB IF IM)
    (hG : A.HasStructureGroup (SmoothForm.diffeomorphStabilizer σ.val))
    (hσ : SmoothTwoForm.IsSymplectic σ.val)
    (hL : A.HasSymplecticTrivializationsAlongLoops IB IM σ.val) (hτ : τ.IsClosed)
    (hr : A.RestrictsTo σ.val τ) (b₀ : B) :
    FundamentalGroup B b₀ →* Multiplicative (deRhamCohomology IF F 1 ⧸ fluxGroup σ) :=
  MonoidHom.mk' (fun g ↦ Multiplicative.ofAdd
    (hD.holonomyFlux σ (A.trivAt b₀) (exists_smooth_rep (IB := IB) b₀ g).choose)) fun g h ↦ by
    obtain ⟨γ₁, hγ₁, hγ₁p, q₁, hq₁, rfl⟩ := exists_smooth_rep (IB := IB) b₀ g
    obtain ⟨γ₂, hγ₂, hγ₂p, q₂, hq₂, rfl⟩ := exists_smooth_rep (IB := IB) b₀ h
    have hfp : IsProperMap proj := A.isProperMap_proj
    have hS := hτ.isVerticallyClosed.isSymplectic hfp hA hD hr
    have h₁ : γ₁ 0 = b₀ := by simpa using (hq₁ 0).symm
    have h₂ : γ₂ 0 = b₀ := by simpa using (hq₂ 0).symm
    have hc := hγ₂.loopConcat hγ₁ (by rw [hγ₂p.eq, h₁, h₂]) (by rw [hγ₁p.eq, h₁, h₂])
    -- The product is the class of `q₂.trans q₁`, a reparametrization of `q₂.collaredTrans q₁`.
    have hmul : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q₁) *
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q₂) =
          FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (q₂.collaredTrans q₁)) := by
      rw [Path.collaredTrans_def, ← Path.Homotopic.Quotient.eq.2 ⟨Path.Homotopy.reparam _ _
        Path.continuous_collaredTransReparam Path.collaredTransReparam_zero
        Path.collaredTransReparam_one⟩, Path.Homotopic.Quotient.mk_trans,
        FundamentalGroup.mul_def]
    rw [hmul, holonomyFlux_choose_eq hA hG hσ hL hτ hr hc (loopConcat_periodic _ _)
        (fun t ↦ (loopConcat_apply_eq_collaredTrans hq₂ hq₁ t).symm) rfl,
      holonomyFlux_choose_eq hA hG hσ hL hτ hr hγ₁ hγ₁p hq₁ rfl,
      holonomyFlux_choose_eq hA hG hσ hL hτ hr hγ₂ hγ₂p hq₂ rfl,
      hS.holonomyFlux_concat hfp hA hL hγ₂ hγ₁ hγ₂p hγ₁p (h₂.trans h₁.symm)
        (h₂ ▸ A.mem_baseSet_trivAt b₀), ofAdd_add, mul_comm]

/-- On the class of a loop `q` at `b₀` that agrees on `[0, 1]` with a smooth `1`-periodic curve
`γ`, the homomorphism `holonomyFluxLoopHom` is the holonomy flux of `γ`, read in `A.trivAt b₀`. -/
theorem holonomyFluxLoopHom_apply (hA : A.IsContMDiff ∞ IB IF IM)
    (hG : A.HasStructureGroup (SmoothForm.diffeomorphStabilizer σ.val))
    (hσ : SmoothTwoForm.IsSymplectic σ.val)
    (hL : A.HasSymplecticTrivializationsAlongLoops IB IM σ.val) (hτ : τ.IsClosed)
    (hr : A.RestrictsTo σ.val τ) {b₀ : B} {γ : ℝ → B} (hγ : ContMDiff 𝓘(ℝ, ℝ) IB ∞ γ)
    (hγp : Periodic γ 1) {q : Path b₀ b₀} (hq : ∀ t : unitInterval, q t = γ t) :
    hD.holonomyFluxLoopHom hA hG hσ hL hτ hr b₀
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q)) =
      Multiplicative.ofAdd (hD.holonomyFlux σ (A.trivAt b₀) γ) := by
  rw [holonomyFluxLoopHom, MonoidHom.mk'_apply,
    holonomyFlux_choose_eq hA hG hσ hL hτ hr hγ hγp hq rfl]

variable [PathConnectedSpace B]

variable (hD) in
/-- **The flux homomorphism of a closed connection two-form.** For a closed two-form `τ` on `M`
restricting to `σ` on the fibres of `A`, the homomorphism `H₁(B; ℤ) → H¹_dR(F) ⧸ Γ_σ` that
`HurewiczOne.homologyLift` makes of `holonomyFluxLoopHom`: on the class of a loop at `b₀` that
agrees on `[0, 1]` with a smooth `1`-periodic curve `γ`, it is the holonomy flux of `γ`, read in
`A.trivAt b₀` (`holonomyFluxHom_loopClass`). -/
def holonomyFluxHom (hA : A.IsContMDiff ∞ IB IF IM)
    (hG : A.HasStructureGroup (SmoothForm.diffeomorphStabilizer σ.val))
    (hσ : SmoothTwoForm.IsSymplectic σ.val)
    (hL : A.HasSymplecticTrivializationsAlongLoops IB IM σ.val) (hτ : τ.IsClosed)
    (hr : A.RestrictsTo σ.val τ) (b₀ : B) :
    ((singularChains ℤ).obj (TopCat.of B)).homology 1 →+ deRhamCohomology IF F 1 ⧸ fluxGroup σ :=
  HurewiczOne.homologyLift b₀ (hD.holonomyFluxLoopHom hA hG hσ hL hτ hr b₀)

theorem holonomyFluxHom_def (hA : A.IsContMDiff ∞ IB IF IM)
    (hG : A.HasStructureGroup (SmoothForm.diffeomorphStabilizer σ.val))
    (hσ : SmoothTwoForm.IsSymplectic σ.val)
    (hL : A.HasSymplecticTrivializationsAlongLoops IB IM σ.val) (hτ : τ.IsClosed)
    (hr : A.RestrictsTo σ.val τ) (b₀ : B) :
    hD.holonomyFluxHom hA hG hσ hL hτ hr b₀ =
      HurewiczOne.homologyLift b₀ (hD.holonomyFluxLoopHom hA hG hσ hL hτ hr b₀) :=
  (rfl)

/-- On the class in `H₁(B; ℤ)` of a loop `q` at `b₀` that agrees on `[0, 1]` with a smooth
`1`-periodic curve `γ`, the flux homomorphism is the holonomy flux of `γ`, read in
`A.trivAt b₀`. -/
theorem holonomyFluxHom_loopClass (hA : A.IsContMDiff ∞ IB IF IM)
    (hG : A.HasStructureGroup (SmoothForm.diffeomorphStabilizer σ.val))
    (hσ : SmoothTwoForm.IsSymplectic σ.val)
    (hL : A.HasSymplecticTrivializationsAlongLoops IB IM σ.val) (hτ : τ.IsClosed)
    (hr : A.RestrictsTo σ.val τ) {b₀ : B} {γ : ℝ → B} (hγ : ContMDiff 𝓘(ℝ, ℝ) IB ∞ γ)
    (hγp : Periodic γ 1) {q : Path b₀ b₀} (hq : ∀ t : unitInterval, q t = γ t) :
    hD.holonomyFluxHom hA hG hσ hL hτ hr b₀
        (HurewiczOne.H₁AddEquivHomology ℤ (TopCat.of B) (HurewiczOne.loopClass ℤ q)) =
      hD.holonomyFlux σ (A.trivAt b₀) γ := by
  rw [holonomyFluxHom_def, HurewiczOne.homologyLift_H₁AddEquivHomology_loopClass,
    holonomyFluxLoopHom_apply hA hG hσ hL hτ hr hγ hγp hq, toAdd_ofAdd]

/-- **The Hamiltonian criterion for a closed form.** Let `τ` be a closed two-form on `M` that
restricts to `σ` on the fibres of `A`, under the hypotheses of `holonomyFluxHom`, over a
path-connected base. The connection of `τ` is Hamiltonian exactly when its flux homomorphism
`H₁(B; ℤ) → H¹_dR(F) ⧸ Γ_σ` vanishes. -/
theorem isHamiltonian_iff_holonomyFluxHom_eq_zero (hA : A.IsContMDiff ∞ IB IF IM)
    (hG : A.HasStructureGroup (SmoothForm.diffeomorphStabilizer σ.val))
    (hσ : SmoothTwoForm.IsSymplectic σ.val)
    (hL : A.HasSymplecticTrivializationsAlongLoops IB IM σ.val) (hτ : τ.IsClosed)
    (hr : A.RestrictsTo σ.val τ) (b₀ : B) :
    hD.IsHamiltonian A σ.val ↔ hD.holonomyFluxHom hA hG hσ hL hτ hr b₀ = 0 := by
  have hfp : IsProperMap proj := A.isProperMap_proj
  have hS := hτ.isVerticallyClosed.isSymplectic hfp hA hD hr
  rw [hS.isHamiltonian_iff_forall_loop_at_holonomyFlux_eq_zero hfp hA hL hσ.isNondegenerate b₀]
  refine ⟨fun hz ↦ (HurewiczOne.homologyLift_unique b₀ _ 0 fun g ↦ ?_).symm,
    fun hz γ hγ hγp hγ0 ↦ ?_⟩
  · obtain ⟨γ, hγ, hγp, q, hq, rfl⟩ := exists_smooth_rep (IB := IB) b₀ g
    rw [holonomyFluxLoopHom_apply hA hG hσ hL hτ hr hγ hγp hq, toAdd_ofAdd,
      hz γ hγ hγp (by simpa using (hq 0).symm), AddMonoidHom.zero_apply]
  · -- The restriction of `γ` to `[0, 1]`, a loop at `b₀`.
    let q : Path b₀ b₀ :=
      { toFun := fun t ↦ γ t
        continuous_toFun := hγ.continuous.comp continuous_subtypeVal
        source' := by simpa using hγ0
        target' := by simpa [hγp.eq] using hγ0 }
    rw [← holonomyFluxHom_loopClass hA hG hσ hL hτ hr hγ hγp (q := q) fun _ ↦ rfl, hz,
      AddMonoidHom.zero_apply]

end IsEhresmannConnection


end TauCeti

end
