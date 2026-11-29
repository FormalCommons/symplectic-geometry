/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Fibration.Hamiltonian
public import SymplecticGeometry.Geometry.Symplectic.Fibration.LoopTrivialization
public import TauCeti.Geometry.Symplectic.Flux.Endpoint
import SymplecticGeometry.Analysis.SpecialFunctions.SmoothTransition.Basic
import SymplecticGeometry.Geometry.Manifold.ContMDiff.Periodize
import SymplecticGeometry.Geometry.Symplectic.Fibration.FiberClass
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
`TauCeti.IsEhresmannConnection.parallelTransportIn_comp`). Since the holonomy of a concatenation
is the composite of the holonomies (`TauCeti.IsEhresmannConnection.parallelTransportIn_curveConcat`)
and `TauCeti.endpointFlux σ` is a homomorphism, the holonomy flux of a concatenation is the sum
of those of its pieces.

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
* `TauCeti.IsEhresmannConnection.IsSymplectic.holonomyFlux_eq`: through a symplectic
  trivialization along `γ` that starts at the chart, it is the class of the flux of the transport
  diffeotopy.
* `TauCeti.IsEhresmannConnection.holonomyFlux_reparam`: a reparametrization `γ ∘ φ` with
  `φ 0 = 0` and `φ 1 = 1` has the holonomy flux of `γ`.
* `TauCeti.IsEhresmannConnection.holonomyFlux_curveConcat`: when both holonomies lie in the
  isotopy stabilizer, the holonomy flux of `TauCeti.curveConcat γ₁ γ₂` is the sum of those of
  `γ₁` and `γ₂`.
* `TauCeti.IsEhresmannConnection.IsSymplectic.holonomyFlux_concat`: for a symplectic connection
  with symplectic trivializations along loops, the smooth `1`-periodic concatenation of two smooth
  `1`-periodic loops at one point has the sum of their holonomy fluxes.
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

/-- **The holonomy flux of a concatenation is the sum.** Let `D` be a smooth Ehresmann connection
on a proper smooth map, and `γ₁ γ₂` smooth curves in the base, the first equal to `y` on `[1, ∞)`
and the second equal to `y` on `(-∞, 0]`, with `γ₁ 0` and `y` in the base set of `e₀`. If the
holonomies of `γ₁` and of `γ₂` read in `e₀` are diffeomorphisms in the isotopy stabilizer of `σ`,
the holonomy flux of their concatenation `TauCeti.curveConcat γ₁ γ₂` is the sum of theirs. -/
theorem holonomyFlux_curveConcat (hD : IsEhresmannConnection IM IB ∞ proj D)
    (hf : ContMDiff IM IB ∞ proj) (hfp : IsProperMap proj) {σ : closedForms IF F 2}
    {e₀ : Bundle.Trivialization F proj} {γ₁ γ₂ : ℝ → B} (hγ₁ : ContMDiff 𝓘(ℝ, ℝ) IB ∞ γ₁)
    (hγ₂ : ContMDiff 𝓘(ℝ, ℝ) IB ∞ γ₂) {y : B} (h₁ : ∀ t, 1 ≤ t → γ₁ t = y)
    (h₂ : ∀ t ≤ 0, γ₂ t = y) (hs : γ₁ 0 ∈ e₀.baseSet) (hy : y ∈ e₀.baseSet)
    {φ₁ φ₂ : F ≃ₘ⟮IF, IF⟯ F} (hφ₁ : φ₁ ∈ SmoothForm.isotopyStabilizer σ.val)
    (hφ₂ : φ₂ ∈ SmoothForm.isotopyStabilizer σ.val)
    (e₁ : ⇑φ₁ = hD.parallelTransportIn e₀ e₀ γ₁ 0 1)
    (e₂ : ⇑φ₂ = hD.parallelTransportIn e₀ e₀ γ₂ 0 1) :
    hD.holonomyFlux σ e₀ (curveConcat γ₁ γ₂) =
      hD.holonomyFlux σ e₀ γ₁ + hD.holonomyFlux σ e₀ γ₂ := by
  have hmul : ⇑(φ₂ * φ₁) = hD.parallelTransportIn e₀ e₀ (curveConcat γ₁ γ₂) 0 1 := by
    rw [Diffeomorph.coe_mul, e₁, e₂,
      hD.parallelTransportIn_curveConcat hf hfp hγ₁ hγ₂ h₁ h₂ e₀ hs hy]
  have hsub : (⟨φ₂ * φ₁, mul_mem hφ₂ hφ₁⟩ : SmoothForm.isotopyStabilizer σ.val) =
      ⟨φ₂, hφ₂⟩ * ⟨φ₁, hφ₁⟩ := Subtype.ext (Subgroup.coe_mul _ ⟨φ₂, hφ₂⟩ ⟨φ₁, hφ₁⟩).symm
  rw [hD.holonomyFlux_of_mem (mul_mem hφ₂ hφ₁) hmul, hD.holonomyFlux_of_mem hφ₁ e₁,
    hD.holonomyFlux_of_mem hφ₂ e₂, hsub, map_mul, toAdd_mul, add_comm]

variable [CompleteSpace EF] [BoundarylessManifold IF F] {A : MapFiber.Atlas F proj}

/-- **The holonomy flux of the concatenation of two loops is the sum.** Let `D` be a smooth
symplectic Ehresmann connection on a proper map with a smooth atlas `A` that has symplectic
trivializations along loops, and `γ₁ γ₂` smooth `1`-periodic loops at the same point, which lies
in the base set of the chart `A.trivAt b`. Flatten each at its ends by `Real.smoothTransition`,
concatenate them by `TauCeti.curveConcat`, and make the result a smooth `1`-periodic loop by the
collared smooth transition `TauCeti.collaredSmoothTransition` and `Int.fract`
(`TauCeti.contMDiff_comp_collaredSmoothTransition_fract`). Read in `A.trivAt b`, the holonomy flux
of this loop is the sum of those of `γ₁` and of `γ₂`. -/
theorem IsSymplectic.holonomyFlux_concat {hD : IsEhresmannConnection IM IB ∞ proj D}
    {σ : closedForms IF F 2} (h : hD.IsSymplectic A σ.val) (hfp : IsProperMap proj)
    (hA : A.IsContMDiff ∞ IB IF IM) (hL : A.HasSymplecticTrivializationsAlongLoops IB IM σ.val)
    {γ₁ γ₂ : ℝ → B} (hγ₁ : ContMDiff 𝓘(ℝ, ℝ) IB ∞ γ₁) (hγ₂ : ContMDiff 𝓘(ℝ, ℝ) IB ∞ γ₂)
    (hγ₁p : Periodic γ₁ 1) (hγ₂p : Periodic γ₂ 1) (h₀ : γ₁ 0 = γ₂ 0) {b : B}
    (hb : γ₁ 0 ∈ (A.trivAt b).baseSet) :
    hD.holonomyFlux σ (A.trivAt b) (fun t ↦ curveConcat (γ₁ ∘ Real.smoothTransition)
        (γ₂ ∘ Real.smoothTransition) (collaredSmoothTransition (Int.fract t))) =
      hD.holonomyFlux σ (A.trivAt b) γ₁ + hD.holonomyFlux σ (A.trivAt b) γ₂ := by
  have hf : ContMDiff IM IB ((⊤ : ℕ∞) + 1) proj := hA.contMDiff_proj.of_le (by simp)
  have hρ : ContDiff ℝ 2 Real.smoothTransition := Real.smoothTransition.contDiff
  have hc₁ : ContMDiff 𝓘(ℝ, ℝ) IB ∞ (γ₁ ∘ Real.smoothTransition) :=
    hγ₁.comp Real.smoothTransition.contDiff.contMDiff
  have hc₂ : ContMDiff 𝓘(ℝ, ℝ) IB ∞ (γ₂ ∘ Real.smoothTransition) :=
    hγ₂.comp Real.smoothTransition.contDiff.contMDiff
  have hy₁ : ∀ t, 1 ≤ t → (γ₁ ∘ Real.smoothTransition) t = γ₂ 0 := fun t ht ↦ by
    rw [comp_apply, Real.smoothTransition.one_of_one_le ht, hγ₁p.eq, h₀]
  have hy₂ : ∀ t ≤ 0, (γ₂ ∘ Real.smoothTransition) t = γ₂ 0 := fun t ht ↦ by
    rw [comp_apply, Real.smoothTransition.zero_of_nonpos ht]
  have hq : curveConcat (γ₁ ∘ Real.smoothTransition) (γ₂ ∘ Real.smoothTransition) 0 =
      curveConcat (γ₁ ∘ Real.smoothTransition) (γ₂ ∘ Real.smoothTransition) 1 := by
    rw [curveConcat_of_le (by norm_num), curveConcat_of_lt (by norm_num), mul_zero,
      show (3 * 1 - 2 : ℝ) = 1 by norm_num, comp_apply, comp_apply, Real.smoothTransition.zero,
      Real.smoothTransition.one, h₀, hγ₂p.eq]
  -- The holonomy of `γᵢ` and of its flattening agree.
  have hT (γ : ℝ → B) (hγ : ContMDiff 𝓘(ℝ, ℝ) IB ∞ γ) :
      hD.parallelTransportIn (A.trivAt b) (A.trivAt b) (γ ∘ Real.smoothTransition) 0 1 =
        hD.parallelTransportIn (A.trivAt b) (A.trivAt b) γ 0 1 := by
    rw [hD.parallelTransportIn_comp le_top hf hfp (hγ.of_le (by simp)) hρ,
      Real.smoothTransition.zero, Real.smoothTransition.one]
  have hb₂ : γ₂ 0 ∈ (A.trivAt b).baseSet := h₀ ▸ hb
  rw [hD.holonomyFlux_congr σ _ (eqOn_comp_collaredSmoothTransition_fract hq),
    hD.holonomyFlux_reparam le_top hf hfp ((hc₁.curveConcat hc₂ hy₁ hy₂).of_le (by simp))
      (contDiff_collaredSmoothTransition (by norm_cast)) collaredSmoothTransition_zero
      collaredSmoothTransition_one,
    hD.holonomyFlux_curveConcat hA.contMDiff_proj hfp hc₁ hc₂ hy₁ hy₂
      (by rwa [comp_apply, Real.smoothTransition.zero]) hb₂
      (h.parallelTransportInDiffeomorph_mem_isotopyStabilizer hfp hA hL hγ₁ hγ₁p hb)
      (h.parallelTransportInDiffeomorph_mem_isotopyStabilizer hfp hA hL hγ₂ hγ₂p hb₂)
      ((coe_parallelTransportInDiffeomorph ..).trans (hT γ₁ hγ₁).symm)
      ((coe_parallelTransportInDiffeomorph ..).trans (hT γ₂ hγ₂).symm),
    hD.holonomyFlux_reparam le_top hf hfp (hγ₁.of_le (by simp)) hρ Real.smoothTransition.zero
      Real.smoothTransition.one,
    hD.holonomyFlux_reparam le_top hf hfp (hγ₂.of_le (by simp)) hρ Real.smoothTransition.zero
      Real.smoothTransition.one]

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

end IsEhresmannConnection

end TauCeti

end
