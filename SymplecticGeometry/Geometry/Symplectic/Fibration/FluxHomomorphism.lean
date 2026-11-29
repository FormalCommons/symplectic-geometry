/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Fibration.Hamiltonian
public import SymplecticGeometry.Geometry.Symplectic.Fibration.LoopTrivialization
public import TauCeti.Geometry.Symplectic.Flux.Endpoint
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

On a closed fibre with `σ` symplectic, the kernel of the endpoint flux is the Hamiltonian group
(`TauCeti.ker_endpointFlux'`). So `holonomyFlux` vanishes exactly when the holonomy is
Hamiltonian, and a symplectic connection is Hamiltonian exactly when `holonomyFlux` vanishes on
all smooth `1`-periodic loops; over a connected base the loops at one point suffice
(`TauCeti.IsEhresmannConnection.IsHamiltonian.of_forall_loop_at`).

## Main definitions

* `TauCeti.IsEhresmannConnection.holonomyFlux hD σ e₀ γ`: the endpoint flux of the holonomy of
  `γ` read in `e₀`, in `H¹_dR(F) ⧸ Γ_σ`.

## Main results

* `TauCeti.IsEhresmannConnection.holonomyFlux_of_mem`: when the holonomy is an element `φ` of the
  isotopy stabilizer, `holonomyFlux` is the endpoint flux of `φ`.
* `TauCeti.IsEhresmannConnection.holonomyFlux_eq`: through a symplectic trivialization along `γ`
  that starts at the chart, it is the class of the flux of the transport diffeotopy.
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
  if h : ∃ φ : SmoothForm.isotopyStabilizer σ.val,
      ⇑(φ : F ≃ₘ⟮IF, IF⟯ F) = hD.parallelTransportIn e₀ e₀ γ 0 1 then
    Multiplicative.toAdd (endpointFlux σ h.choose)
  else 0

open Classical in
theorem holonomyFlux_def (hD : IsEhresmannConnection IM IB n proj D) (σ : closedForms IF F 2)
    (e₀ : Bundle.Trivialization F proj) (γ : ℝ → B) :
    hD.holonomyFlux σ e₀ γ =
      if h : ∃ φ : SmoothForm.isotopyStabilizer σ.val,
          ⇑(φ : F ≃ₘ⟮IF, IF⟯ F) = hD.parallelTransportIn e₀ e₀ γ 0 1 then
        Multiplicative.toAdd (endpointFlux σ h.choose)
      else 0 :=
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
  have hex : ∃ ψ : SmoothForm.isotopyStabilizer σ.val,
      ⇑(ψ : F ≃ₘ⟮IF, IF⟯ F) = hD.parallelTransportIn e₀ e₀ γ 0 1 := ⟨⟨φ, hφ⟩, h⟩
  have hψ : hex.choose = ⟨φ, hφ⟩ :=
    Subtype.ext (DFunLike.coe_injective (hex.choose_spec.trans h.symm))
  rw [holonomyFlux_def, dite_eq_left_of_eq_true (eq_true hex), hψ]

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
  [IsManifold IB ∞ B] [IB.Boundaryless] [T2Space B] [CompleteSpace EF]

section Smooth

variable {F : Type*} [TopologicalSpace F] [ChartedSpace HF F] [IsManifold IF ∞ F]
  [BoundarylessManifold IF F] {proj : M → B} {D : Π x : M, Submodule ℝ (TangentSpace IM x)}
  {A : MapFiber.Atlas F proj}

/-- **The holonomy flux through a symplectic trivialization.** Let `D` be a smooth symplectic
Ehresmann connection on a proper map with a smooth atlas `A`, `γ` a smooth `1`-periodic loop,
and `Φ` a symplectic trivialization along `γ` that starts at the chart `A.trivAt b₀`
(`MapFiber.Atlas.IsSymplecticTrivializationAlong.normalize` turns any symplectic trivialization
into one that does). Then the holonomy flux of `γ` read in `A.trivAt b₀` is the class of the flux
of the transport diffeotopy read in `Φ`. -/
theorem holonomyFlux_eq {hD : IsEhresmannConnection IM IB ∞ proj D} {σ : closedForms IF F 2}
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

section Criterion

variable [IF.Boundaryless] [FiniteDimensional ℝ EF] {F : Type} [TopologicalSpace F]
  [ChartedSpace HF F] [IsManifold IF ∞ F] [BoundarylessManifold IF F] [T2Space F]
  [CompactSpace F] {proj : M → B} {D : Π x : M, Submodule ℝ (TangentSpace IM x)}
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

end IsEhresmannConnection

end TauCeti

end
