/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Fibration.Holonomy

/-!
# Hamiltonian connections and Hamiltonian fibrations

Let `proj : M → B` be a map with an atlas `A` whose model fibre `F` carries a two-form `σ`. An
Ehresmann connection `D` on `proj` is *Hamiltonian* when it is symplectic and its holonomy around
every smooth `1`-periodic loop of `B`, read in any chart of `A` at the base point of the loop, is
a Hamiltonian diffeomorphism of `(F, σ)`. Unlike `HasHamiltonianDiscHolonomy`, the condition is
asked of every loop, not only of the loops that bound discs. The atlas is a *Hamiltonian
fibration* when it admits a smooth Hamiltonian connection.

## Main definitions

* `TauCeti.IsEhresmannConnection.IsHamiltonian hD A σ`: the connection is symplectic, and its
  holonomy around every smooth `1`-periodic loop, read in every chart at the base point, lies in
  `TauCeti.SmoothForm.hamiltonianGroup σ`.
* `TauCeti.MapFiber.Atlas.IsHamiltonianFibration A IM IB σ`: some smooth Ehresmann connection on
  `proj` is Hamiltonian for `A` and `σ`.

## Main results

* `TauCeti.IsEhresmannConnection.isHamiltonian_iff`: the definition, with the holonomy as the
  diffeomorphism `parallelTransportInDiffeomorph`.
* `TauCeti.IsEhresmannConnection.IsHamiltonian.parallelTransportInDiffeomorph_mem_hamiltonianGroup`:
  the holonomy of a Hamiltonian connection around a smooth `1`-periodic loop is in the
  Hamiltonian group.
* `TauCeti.IsEhresmannConnection.IsHamiltonian.hasHamiltonianDiscHolonomy`: a Hamiltonian
  connection has Hamiltonian holonomy around discs.
* `TauCeti.IsEhresmannConnection.IsHamiltonian.isHamiltonianFibration`: an atlas with a smooth
  Hamiltonian connection is a Hamiltonian fibration.

## References

* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed.][McDuffSalamon2017],
  §6.5.
-/

public section

open Function
open scoped ContDiff Manifold

namespace TauCeti

namespace IsEhresmannConnection

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M] [IM.Boundaryless]
  [T2Space M]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B] [IB.Boundaryless]
  [T2Space B]
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF]
  {HF : Type*} [TopologicalSpace HF] {IF : ModelWithCorners ℝ EF HF}
  {F : Type*} [TopologicalSpace F] [ChartedSpace HF F] [IsManifold IF ∞ F]
  {n : ℕ∞} {proj : M → B} {D : Π x : M, Submodule ℝ (TangentSpace IM x)}
  (hD : IsEhresmannConnection IM IB n proj D) (A : MapFiber.Atlas F proj)
  (σ : SmoothTwoForm IF F)

/-- An Ehresmann connection `D` on `proj` is *Hamiltonian*, for an atlas `A` of `proj` and a
two-form `σ` on its model fibre, when it is symplectic and, for every smooth `1`-periodic loop
`γ` of `B` and every chart `A.trivAt b` whose base set contains `γ 0`, the holonomy of `γ` read
in this chart, transport along `γ` from `0` to `1`, is a Hamiltonian diffeomorphism of `σ`. -/
def IsHamiltonian : Prop :=
  hD.IsSymplectic A σ ∧
    ∀ γ : ℝ → B, ContMDiff 𝓘(ℝ, ℝ) IB ∞ γ → Periodic γ 1 → ∀ b : B,
      γ 0 ∈ (A.trivAt b).baseSet → ∃ φ ∈ SmoothForm.hamiltonianGroup σ,
        ⇑φ = hD.parallelTransportIn (A.trivAt b) (A.trivAt b) γ 0 1

omit [FiniteDimensional ℝ EM] [IM.Boundaryless] [T2Space M]
  [FiniteDimensional ℝ EB] [IsManifold IB ∞ B] [IB.Boundaryless] [T2Space B] in
theorem isHamiltonian_def :
    hD.IsHamiltonian A σ ↔ hD.IsSymplectic A σ ∧
      ∀ γ : ℝ → B, ContMDiff 𝓘(ℝ, ℝ) IB ∞ γ → Periodic γ 1 → ∀ b : B,
        γ 0 ∈ (A.trivAt b).baseSet → ∃ φ ∈ SmoothForm.hamiltonianGroup σ,
          ⇑φ = hD.parallelTransportIn (A.trivAt b) (A.trivAt b) γ 0 1 :=
  Iff.rfl

variable {hD A σ}

namespace IsHamiltonian

omit [FiniteDimensional ℝ EM] [IM.Boundaryless] [T2Space M]
  [FiniteDimensional ℝ EB] [IsManifold IB ∞ B] [IB.Boundaryless] [T2Space B] in
/-- A Hamiltonian connection is symplectic. -/
theorem isSymplectic (h : hD.IsHamiltonian A σ) : hD.IsSymplectic A σ :=
  h.1

omit [FiniteDimensional ℝ EM] [IM.Boundaryless] [T2Space M]
  [FiniteDimensional ℝ EB] [IsManifold IB ∞ B] [IB.Boundaryless] [T2Space B] in
/-- The holonomy of a Hamiltonian connection around a smooth `1`-periodic loop `γ`, read in a
chart of the atlas at `γ 0`, is a Hamiltonian diffeomorphism. -/
theorem exists_mem_hamiltonianGroup (h : hD.IsHamiltonian A σ) {γ : ℝ → B}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) IB ∞ γ) (hγp : Periodic γ 1) {b : B}
    (hb : γ 0 ∈ (A.trivAt b).baseSet) : ∃ φ ∈ SmoothForm.hamiltonianGroup σ,
      ⇑φ = hD.parallelTransportIn (A.trivAt b) (A.trivAt b) γ 0 1 :=
  h.2 γ hγ hγp b hb

/-- **The holonomy of a Hamiltonian connection is Hamiltonian.** For a smooth Hamiltonian
connection on a proper map with a smooth atlas `A`, and a smooth `1`-periodic loop `γ`, the
diffeomorphism `parallelTransportInDiffeomorph` of transport along `γ` from `0` to `1`, read in a
chart of `A` at `γ 0`, lies in the Hamiltonian group of `σ`. -/
theorem parallelTransportInDiffeomorph_mem_hamiltonianGroup
    {hD : IsEhresmannConnection IM IB ∞ proj D} (h : hD.IsHamiltonian A σ)
    (hfp : IsProperMap proj) (hA : A.IsContMDiff ∞ IB IF IM) {γ : ℝ → B}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) IB ∞ γ) (hγp : Periodic γ 1) {b : B}
    (hb : γ 0 ∈ (A.trivAt b).baseSet) :
    hD.parallelTransportInDiffeomorph (A.trivAt b) (A.trivAt b) γ 0 1 le_top
        (hA.contMDiff_proj.of_le (by simp)) hfp (hγ.of_le (by simp)) (hA.contMDiffOn_trivAt b)
        (hA.contMDiffOn_trivAt_symm b) (hA.contMDiffOn_trivAt b) (hA.contMDiffOn_trivAt_symm b)
        hb (hγp.eq ▸ hb) ∈ SmoothForm.hamiltonianGroup σ := by
  rw [← SetLike.mem_coe, ← exists_mem_coe_eq_parallelTransportIn_iff]
  simpa only [SetLike.mem_coe] using h.exists_mem_hamiltonianGroup hγ hγp hb

omit [FiniteDimensional ℝ EM] [IM.Boundaryless] [T2Space M]
  [FiniteDimensional ℝ EB] [IsManifold IB ∞ B] [IB.Boundaryless] [T2Space B] in
/-- A Hamiltonian connection has Hamiltonian holonomy around discs, since a loop that bounds a
smooth disc is smooth and `1`-periodic. -/
theorem hasHamiltonianDiscHolonomy (h : hD.IsHamiltonian A σ) :
    hD.HasHamiltonianDiscHolonomy A σ :=
  (hasHamiltonianDiscHolonomy_def hD A σ).2 fun _ hγ _ hb ↦
    h.exists_mem_hamiltonianGroup hγ.contMDiff hγ.periodic hb

end IsHamiltonian

/-- **Hamiltonian connections, with the holonomy as a diffeomorphism.** A smooth Ehresmann
connection on a proper map with a smooth atlas `A` is Hamiltonian exactly when it is symplectic
and, for every smooth `1`-periodic loop `γ` and every chart `A.trivAt b` at `γ 0`, the
diffeomorphism `parallelTransportInDiffeomorph` of transport along `γ` from `0` to `1`, read in
this chart, lies in the Hamiltonian group of `σ`. -/
theorem isHamiltonian_iff {hD : IsEhresmannConnection IM IB ∞ proj D}
    (hfp : IsProperMap proj) (hA : A.IsContMDiff ∞ IB IF IM) :
    hD.IsHamiltonian A σ ↔ hD.IsSymplectic A σ ∧
      ∀ γ : ℝ → B, ∀ hγ : ContMDiff 𝓘(ℝ, ℝ) IB ∞ γ, ∀ hγp : Periodic γ 1, ∀ b : B,
        ∀ hb : γ 0 ∈ (A.trivAt b).baseSet,
          hD.parallelTransportInDiffeomorph (A.trivAt b) (A.trivAt b) γ 0 1 le_top
              (hA.contMDiff_proj.of_le (by simp)) hfp (hγ.of_le (by simp))
              (hA.contMDiffOn_trivAt b) (hA.contMDiffOn_trivAt_symm b) (hA.contMDiffOn_trivAt b)
              (hA.contMDiffOn_trivAt_symm b) hb (hγp.eq ▸ hb) ∈
            SmoothForm.hamiltonianGroup σ :=
  (isHamiltonian_def hD A σ).trans <| and_congr_right fun _ ↦ forall_congr' fun γ ↦
    forall_congr' fun hγ ↦ forall_congr' fun hγp ↦ forall_congr' fun b ↦ forall_congr' fun hb ↦ by
      simp only [← SetLike.mem_coe]
      exact exists_mem_coe_eq_parallelTransportIn_iff ..

end IsEhresmannConnection

namespace MapFiber.Atlas

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] (IM : ModelWithCorners ℝ EM HM)
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] (IB : ModelWithCorners ℝ EB HB)
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF]
  {HF : Type*} [TopologicalSpace HF] {IF : ModelWithCorners ℝ EF HF}
  {F : Type*} [TopologicalSpace F] [ChartedSpace HF F] [IsManifold IF ∞ F]
  {proj : M → B} (A : MapFiber.Atlas F proj) (σ : SmoothTwoForm IF F)

/-- An atlas `A` of `proj`, with a two-form `σ` on its model fibre, is a *Hamiltonian fibration*
when some smooth Ehresmann connection on `proj` is Hamiltonian for `A` and `σ`. -/
def IsHamiltonianFibration : Prop :=
  ∃ D : Π x : M, Submodule ℝ (TangentSpace IM x),
    ∃ hD : IsEhresmannConnection IM IB ∞ proj D, hD.IsHamiltonian A σ

theorem isHamiltonianFibration_def :
    A.IsHamiltonianFibration IM IB σ ↔ ∃ D : Π x : M, Submodule ℝ (TangentSpace IM x),
      ∃ hD : IsEhresmannConnection IM IB ∞ proj D, hD.IsHamiltonian A σ :=
  Iff.rfl

end MapFiber.Atlas

namespace IsEhresmannConnection.IsHamiltonian

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF]
  {HF : Type*} [TopologicalSpace HF] {IF : ModelWithCorners ℝ EF HF}
  {F : Type*} [TopologicalSpace F] [ChartedSpace HF F] [IsManifold IF ∞ F]
  {proj : M → B} {D : Π x : M, Submodule ℝ (TangentSpace IM x)}
  {hD : IsEhresmannConnection IM IB ∞ proj D} {A : MapFiber.Atlas F proj} {σ : SmoothTwoForm IF F}

/-- An atlas with a smooth Hamiltonian connection is a Hamiltonian fibration. -/
theorem isHamiltonianFibration (h : hD.IsHamiltonian A σ) : A.IsHamiltonianFibration IM IB σ :=
  ⟨D, hD, h⟩

end IsEhresmannConnection.IsHamiltonian

end TauCeti

end
