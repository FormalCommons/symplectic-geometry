/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Fibration.Holonomy
public import SymplecticGeometry.Geometry.Symplectic.Fibration.LoopTrivialization
import SymplecticGeometry.Geometry.Manifold.Submersion.RadialTrivialization
import SymplecticGeometry.Geometry.Manifold.Submersion.ParallelTransport.StructureGroup
import TauCeti.Geometry.Manifold.SmoothApprox.Basic
import TauCeti.Geometry.Manifold.Topology
import SymplecticGeometry.Geometry.Symplectic.Fibration.LoopTransgression
import SymplecticGeometry.Geometry.Symplectic.Flux.Family
import SymplecticGeometry.Geometry.Symplectic.Flux.Hamiltonian
import SymplecticGeometry.Geometry.Manifold.Instances.Icc
import SymplecticGeometry.Geometry.Manifold.DeRham.Basic
import TauCeti.Geometry.Manifold.PartitionOfUnity.Basic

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
* `TauCeti.IsEhresmannConnection.IsSymplectic.exists_loop_at_and_exists_mem_hamiltonianGroup_iff`:
  over a path-connected base, a smooth `1`-periodic loop `γ` has, for any `b₀`, a companion
  smooth loop `δ` at `b₀`, homotopic to `γ` conjugated by a path from `b₀` to `γ 0`, whose
  holonomy is Hamiltonian exactly when that of `γ` is, since transport along the path
  conjugates the two holonomies by a diffeomorphism preserving `σ`
  (`TauCeti.SmoothForm.exists_mem_hamiltonianGroup_coe_eq_iff_of_comp_eq`).
* `TauCeti.IsEhresmannConnection.IsHamiltonian.of_forall_loop_at`: over a connected base, a
  symplectic connection is Hamiltonian as soon as its holonomy around the smooth loops at one
  point, read in one chart there, is Hamiltonian: transport along a path to that point
  conjugates the holonomy of any other loop to the holonomy of a loop at it, by a diffeomorphism
  that preserves `σ`.
* `TauCeti.IsEhresmannConnection.IsHamiltonian.exists_reduction`: a smooth Hamiltonian connection
  over a preconnected base reduces the structure group of `A` to the Hamiltonian group. The
  charts of the new atlas are those of
  `TauCeti.IsEhresmannConnection.exists_trivialization_fiberInclusionMap_eq_parallelTransport`;
  a coordinate change between two of them is the holonomy, read in `A.trivAt b₀`, of a smooth
  loop at `b₀` built from their two curves
  (`TauCeti.IsEhresmannConnection.exists_periodic_parallelTransport_eq`), and a coordinate change
  with a chart of `A` is transport read in two charts of `A`, which preserves `σ`.
* `TauCeti.IsEhresmannConnection.IsHamiltonian.isHamiltonianFibration`: an atlas with a smooth
  Hamiltonian connection is a Hamiltonian fibration.
* `TauCeti.MapFiber.Atlas.HasStructureGroup.isHamiltonian_transportDiffeotopy_glueForm`: for an
  atlas whose coordinate changes are Hamiltonian, and the connection of the form glued from `σ`
  by a partition of unity, the transport diffeotopy along a loop inside one base set, read in
  that chart, is a Hamiltonian isotopy. Write `X_t` for its velocity and
  `g_i (s) = (A.trivAt b).coordChange (A.trivAt i) (γ s)`. For coordinate changes that only
  preserve `σ`, `ι(X_t) σ` is `-∑ᵢ ρ i (γ t) • g_i(t)^* ι(Y_i) σ` with `Y_i` the Eulerian field of
  `s ↦ g_i (s)` at `t`
  (`TauCeti.MapFiber.Atlas.HasStructureGroup.interiorₗ_smoothVelocity_transportDiffeotopy_glueForm`,
  from `IsSymplecticTrivializationAlong.interior_velocity_transportDiffeotopy_apply`). For
  Hamiltonian ones, `g_i` is a smooth family in the Hamiltonian group on the open set of times
  where it is defined (`TauCeti.MapFiber.Atlas.HasStructureGroup.exists_family_coordChange`), so
  each `ι(Y_i) σ` is exact
  (`TauCeti.SmoothTwoForm.exists_interiorₗ_eulerianField_mem_exactForms`, McDuff–Salamon,
  Proposition 10.2.12), and so is `ι(X_t) σ`.
* `HasStructureGroup.parallelTransportInDiffeomorph_glueForm_mem_hamiltonianGroup`:
  for the same atlas and connection, transport along a smooth curve between two times of an
  interval that the curve maps into one base set, read in that chart, is a Hamiltonian
  diffeomorphism. The segment between the two times, run forth and back along
  `u ↦ (1 - cos (2πu)) / 2`, is a loop inside the base set
  (`ContMDiff.contMDiff_periodic_range_subset_comp_add_mul`); transport along the segment is
  transport along that loop from `0` to `1 / 2`
  (`TauCeti.IsEhresmannConnection.parallelTransportIn_comp_add_mul_half`), a slice of its
  Hamiltonian transport diffeotopy
  (`IsSymplecticTrivializationAlong.timeSlice_transportDiffeotopy_of_eq_trivAt_symm`), and the
  slices of a Hamiltonian diffeotopy are Hamiltonian
  (`TauCeti.Diffeotopy.IsHamiltonian.timeSlice_mem_hamiltonianGroup`). This is the local
  hypothesis of
  `TauCeti.IsEhresmannConnection.parallelTransportInDiffeomorph_mem_of_forall_mapsTo`.
* `TauCeti.MapFiber.Atlas.HasStructureGroup.isHamiltonian_glueForm`: for the same atlas and
  connection, the connection is Hamiltonian, by the local-to-global criterion above.
* `TauCeti.IsEhresmannConnection.IsHamiltonian.of_coordChangeMem`: a connection that is
  Hamiltonian for an atlas `A'`, and symplectic for an atlas `A` whose charts differ from those
  of `A'` by diffeomorphisms preserving `σ`, is Hamiltonian for `A`: read in a chart of `A`, the
  holonomy is conjugate to its holonomy read in a chart of `A'` by such a coordinate change
  (`TauCeti.IsEhresmannConnection.exists_mem_hamiltonianGroup_parallelTransportIn_of_coordChange`).
* `TauCeti.MapFiber.Atlas.isHamiltonianFibration_of_hasStructureGroup_hamiltonianGroup`: over a
  σ-compact base, with compact fibre and symplectic `σ`, an atlas `A` that has a smooth reduction
  `A'` to the Hamiltonian group is a Hamiltonian fibration. The connection is that of the form
  glued from `σ` along the charts of `A'`. It is Hamiltonian for `A'`, and symplectic for `A`
  since the form is vertically closed and restricts to `σ` along the charts of `A` as well as
  those of `A'`; so it is Hamiltonian for `A` by the change of atlas above.

## References

* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed.][McDuffSalamon2017],
  §6.3 (Exercise 6.3.6), §6.5 and §10.2.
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
        (hA.contMDiff_proj.of_le (by simp)) hfp (hγ.of_le (by simp)) (hA.isContMDiff_trivAt b)
        (hA.isContMDiff_trivAt b) hb (hγp.eq ▸ hb) ∈ SmoothForm.hamiltonianGroup σ := by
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

namespace IsSymplectic

/-- **Moving a loop to a base point.** Let `D` be a smooth symplectic Ehresmann connection on a
proper map `proj` with a smooth atlas `A`, over a path-connected base, `b₀ : B`, `γ` a smooth
`1`-periodic loop and `A.trivAt b` a chart at `γ 0`. There are a path `p` from `b₀` to `γ 0` and
a smooth `1`-periodic loop `δ` at `b₀` such that the restriction of `δ` to `[0, 1]` is homotopic
to `p · γ · p⁻¹`, and the holonomy of `γ`, read in `A.trivAt b`, is a Hamiltonian
diffeomorphism of `σ` exactly when the holonomy of `δ`, read in `A.trivAt b₀`, is. -/
theorem exists_loop_at_and_exists_mem_hamiltonianGroup_iff [PathConnectedSpace B]
    {hD : IsEhresmannConnection IM IB ∞ proj D} (hS : hD.IsSymplectic A σ)
    (hfp : IsProperMap proj) (hA : A.IsContMDiff ∞ IB IF IM) (b₀ : B) {γ : ℝ → B}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) IB ∞ γ) (hγp : Periodic γ 1) {b : B}
    (hb : γ 0 ∈ (A.trivAt b).baseSet) :
    ∃ (p : Path b₀ (γ 0)) (δ : ℝ → B), ContMDiff 𝓘(ℝ, ℝ) IB ∞ δ ∧ Periodic δ 1 ∧ δ 0 = b₀ ∧
      (∀ {g : Path (γ 0) (γ 0)} {r : Path b₀ b₀}, (∀ t : unitInterval, g t = γ t) →
        (∀ t : unitInterval, r t = δ t) → r.Homotopic (p.trans (g.trans p.symm))) ∧
      ((∃ φ ∈ SmoothForm.hamiltonianGroup σ,
          ⇑φ = hD.parallelTransportIn (A.trivAt b) (A.trivAt b) γ 0 1) ↔
        ∃ φ ∈ SmoothForm.hamiltonianGroup σ,
          ⇑φ = hD.parallelTransportIn (A.trivAt b₀) (A.trivAt b₀) δ 0 1) := by
  -- A smooth path `p` from `b₀` to `γ 0`.
  obtain ⟨p, -, hp⟩ := (PathConnectedSpace.somePath b₀ (γ 0)).exists_homotopic_contMDiff_extend
    (J := IB) ⊤
  have hb₀ : p.extend 0 ∈ (A.trivAt b₀).baseSet := by
    rw [p.extend_zero]; exact A.mem_baseSet_trivAt b₀
  have hb₁ : p.extend 1 ∈ (A.trivAt b).baseSet := by rwa [p.extend_one]
  -- The loop `δ` at `b₀` whose holonomy is conjugate to that of `γ`.
  obtain ⟨δ, hδ, hδp, hδ0, hδT, hδH⟩ := hD.exists_periodic_parallelTransportIn_eq le_top
    (hA.contMDiff_proj.of_le (by simp)) hfp le_top hp hγ hγp.eq p.extend_one hb₀ hb
  -- Transport along `p`, read in `A.trivAt b₀` and `A.trivAt b`, preserves `σ` and conjugates
  -- the two holonomies.
  have hPS := hS.parallelTransportInDiffeomorph_mem_diffeomorphStabilizer hfp hA hp hb₀ hb₁
  refine ⟨p, δ, hδ, hδp, hδ0.trans p.extend_zero,
    fun hg hr ↦ hδH (fun t ↦ (p.extend_extends' t).symm) hg hr,
    (SmoothForm.exists_mem_hamiltonianGroup_coe_eq_iff_of_comp_eq hPS (funext fun v ↦ ?_)).symm⟩
  rw [comp_apply, comp_apply, coe_parallelTransportInDiffeomorph, hδT]

end IsSymplectic

namespace IsHamiltonian

/-- **Loops at one point suffice.** Let `D` be a smooth symplectic Ehresmann connection on a
proper map `proj` with a smooth atlas `A`, over a connected base `B`, and `b₀ : B`. If the
holonomy of every smooth `1`-periodic loop `γ` with `γ 0 = b₀`, read in the chart `A.trivAt b₀`,
is a Hamiltonian diffeomorphism of `σ`, then `D` is Hamiltonian. -/
theorem of_forall_loop_at [PreconnectedSpace B] {hD : IsEhresmannConnection IM IB ∞ proj D}
    (hfp : IsProperMap proj) (hA : A.IsContMDiff ∞ IB IF IM) (hS : hD.IsSymplectic A σ) (b₀ : B)
    (h : ∀ γ : ℝ → B, ContMDiff 𝓘(ℝ, ℝ) IB ∞ γ → Periodic γ 1 → γ 0 = b₀ →
      ∃ φ ∈ SmoothForm.hamiltonianGroup σ,
        ⇑φ = hD.parallelTransportIn (A.trivAt b₀) (A.trivAt b₀) γ 0 1) :
    hD.IsHamiltonian A σ := by
  refine ⟨hS, fun γ hγ hγp b hb ↦ ?_⟩
  have : Nonempty B := ⟨b₀⟩
  have : PathConnectedSpace B := IB.pathConnectedSpace B
  -- The holonomy of `γ` is conjugate to that of a loop `δ` at `b₀`.
  obtain ⟨-, δ, hδ, hδp, hδ0, -, hiff⟩ :=
    hS.exists_loop_at_and_exists_mem_hamiltonianGroup_iff hfp hA b₀ hγ hγp hb
  exact hiff.2 (h δ hδ hδp hδ0)

/-- **Change of atlas through the stabilizer.** Let `D` be a smooth Ehresmann connection on a
proper map `proj` with two atlases `A` and `A'`, `A'` smooth, whose charts differ by
diffeomorphisms that preserve `σ`. If `D` is symplectic for `A` and Hamiltonian for `A'`, then it
is Hamiltonian for `A`: read in a chart of `A`, the holonomy around a loop is conjugate to its
holonomy read in a chart of `A'`, by a coordinate change that preserves `σ`. -/
theorem of_coordChangeMem {hD : IsEhresmannConnection IM IB ∞ proj D} {A' : MapFiber.Atlas F proj}
    (hfp : IsProperMap proj) (hA' : A'.IsContMDiff ∞ IB IF IM) (hS : hD.IsSymplectic A σ)
    (h : hD.IsHamiltonian A' σ)
    (hAA' : A.CoordChangeMem A' (SmoothForm.diffeomorphStabilizer σ)) :
    hD.IsHamiltonian A σ := by
  refine ⟨hS, fun γ hγ hγp b hb ↦ ?_⟩
  -- The holonomy of `γ`, read in the chart of `A'` at `γ 0`, is Hamiltonian.
  have hc := A'.mem_baseSet_trivAt (γ 0)
  have hP := h.parallelTransportInDiffeomorph_mem_hamiltonianGroup hfp hA' hγ hγp hc
  -- Read in the chart of `A` at `b`, the holonomy is conjugate to it by a coordinate change that
  -- preserves `σ`.
  obtain ⟨ψ, hψ, hψe⟩ := MapFiber.Atlas.coordChangeMem_iff.1 hAA' b (γ 0) (γ 0) hb hc
  exact hD.exists_mem_hamiltonianGroup_parallelTransportIn_of_coordChange le_top
    (hA'.contMDiff_proj.of_le (by simp)) hfp (hγ.of_le (by simp)) hγp.eq hc hb hψ hψe hP
    (coe_parallelTransportInDiffeomorph ..)

end IsHamiltonian

namespace IsHamiltonian

/-- **A Hamiltonian connection reduces the structure group to the Hamiltonian group.** Let `D` be
a smooth Hamiltonian connection on a proper map `proj` with a smooth atlas `A`, over a
preconnected base. Then `proj` has a smooth atlas `A'` with structure group
`SmoothForm.hamiltonianGroup σ` whose charts are compatible with those of `A` through the
stabilizer `SmoothForm.diffeomorphStabilizer σ`. -/
theorem exists_reduction [PreconnectedSpace B] {hD : IsEhresmannConnection IM IB ∞ proj D}
    (h : hD.IsHamiltonian A σ) (hfp : IsProperMap proj) (hA : A.IsContMDiff ∞ IB IF IM) :
    ∃ A' : MapFiber.Atlas F proj, A'.IsContMDiff ∞ IB IF IM ∧
      A'.HasStructureGroup (SmoothForm.hamiltonianGroup σ) ∧
        A.CoordChangeMem A' (SmoothForm.diffeomorphStabilizer σ) := by
  rcases isEmpty_or_nonempty B with hB | ⟨⟨b₀⟩⟩
  · exact ⟨A, hA, MapFiber.Atlas.hasStructureGroup_iff.2 fun b ↦ isEmptyElim b,
      MapFiber.Atlas.coordChangeMem_iff.2 fun b ↦ isEmptyElim b⟩
  rcases isEmpty_or_nonempty F with hF | hF
  · exact ⟨A, hA, MapFiber.Atlas.hasStructureGroup_iff.2 fun _ _ _ _ _ ↦
        ⟨1, one_mem _, funext fun v ↦ isEmptyElim v⟩,
      MapFiber.Atlas.coordChangeMem_iff.2 fun _ _ _ _ _ ↦
        ⟨1, one_mem _, funext fun v ↦ isEmptyElim v⟩⟩
  have hf : ContMDiff IM IB ((⊤ : ℕ∞) + 1) proj :=
    hA.contMDiff_proj.of_le ENat.coe_top_add_one.le
  choose e he hb q hq hq0 hq1 hqe using fun b ↦
    exists_trivialization_fiberInclusionMap_eq_parallelTransport (hD := hD) hfp hA b₀ b
  have hb₀ := A.mem_baseSet_trivAt b₀
  -- Transport along `q b c` from its end back to its start and forwards again is the identity.
  have hback : ∀ b c (hc : c ∈ (e b).baseSet) (y : M), proj y = c →
      hD.parallelTransport (q b c hc) 0 1 (hD.parallelTransport (q b c hc) 1 0 y) = y :=
    fun b c hc y hy ↦
      (hD.invOn_parallelTransport le_top hf hfp ((hq b c hc).of_le (by simp)) 0 1).2
        (hy.trans (hq1 b c hc).symm)
  refine ⟨⟨e, hb⟩, MapFiber.Atlas.isContMDiff_iff_forall_isContMDiff_trivAt.2 he,
    MapFiber.Atlas.hasStructureGroup_iff.2 fun b b' c hc hc' ↦ ?_,
    MapFiber.Atlas.CoordChangeMem.symm <| MapFiber.Atlas.coordChangeMem_iff.2
      fun b b' c hc hc' ↦ ?_⟩
  · -- A coordinate change of the new atlas is the holonomy of a loop at `b₀`.
    dsimp only at hc hc' ⊢
    obtain ⟨δ, hδ, hδp, hδ0, hδT, -⟩ := hD.exists_periodic_parallelTransport_eq le_top hf hfp
      le_rfl (hq b c hc) (hq b' c hc') ((hq0 b c hc).trans (hq0 b' c hc').symm)
      ((hq1 b c hc).trans (hq1 b' c hc').symm)
    have hδ0' : δ 0 = b₀ := hδ0.trans (hq0 b c hc)
    have hδ1' : δ 1 = b₀ := by simpa using (hδp 0).trans hδ0'
    have hδb : δ 0 ∈ (A.trivAt b₀).baseSet := hδ0' ▸ hb₀
    have hδb' : δ 1 ∈ (A.trivAt b₀).baseSet := hδ1' ▸ hb₀
    obtain ⟨φ, hφ, hφe⟩ := h.exists_mem_hamiltonianGroup hδ hδp hδb
    refine ⟨φ, hφ, funext fun v ↦ ((e b').leftInverse_snd_fiberInclusionMap hc').injective ?_⟩
    have hx := (A.trivAt b₀).proj_fiberInclusionMap hb₀ v
    have h1 : (A.trivAt b₀).fiberInclusionMap hb₀
        (hD.parallelTransportIn (A.trivAt b₀) (A.trivAt b₀) δ 0 1 v) =
          hD.parallelTransport δ 0 1 ((A.trivAt b₀).fiberInclusionMap hb₀ v) := by
      conv_lhs => rw [(A.trivAt b₀).fiberInclusionMap_congr hb₀ hδb' hδ1'.symm,
        hD.fiberInclusionMap_parallelTransportIn le_top hf hfp (hδ.of_le (by simp)) hδb hδb']
      rw [(A.trivAt b₀).fiberInclusionMap_congr hδb hb₀ hδ0']
    rw [hφe, Bundle.Trivialization.fiberInclusionMap_coordChange (e b) (e b') hc hc', hqe, hqe,
      h1, hδT _ (hx.trans (hq0 b c hc).symm), hback]
    exact (hD.apply_parallelTransport le_top hf hfp ((hq b c hc).of_le (by simp))
      (hx.trans (hq0 b c hc).symm) 1).trans (hq1 b c hc)
  · -- A coordinate change from the new atlas to `A` is transport read in two charts of `A`.
    dsimp only at hc hc' ⊢
    have hs : q b c hc 0 ∈ (A.trivAt b₀).baseSet := (hq0 b c hc).symm ▸ hb₀
    have ht : q b c hc 1 ∈ (A.trivAt b').baseSet := (hq1 b c hc).symm ▸ hc'
    refine ⟨_, h.isSymplectic.parallelTransportInDiffeomorph_mem_diffeomorphStabilizer hfp hA
      (hq b c hc) hs ht, funext fun v ↦
        ((A.trivAt b').leftInverse_snd_fiberInclusionMap hc').injective ?_⟩
    rw [coe_parallelTransportInDiffeomorph,
      Bundle.Trivialization.fiberInclusionMap_coordChange (e b) (A.trivAt b') hc hc', hqe,
      (A.trivAt b').fiberInclusionMap_congr hc' ht (hq1 b c hc).symm,
      hD.fiberInclusionMap_parallelTransportIn le_top hf hfp ((hq b c hc).of_le (by simp)) hs ht,
      (A.trivAt b₀).fiberInclusionMap_congr hs hb₀ (hq0 b c hc)]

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
              (hA.isContMDiff_trivAt b) (hA.isContMDiff_trivAt b) hb (hγp.eq ▸ hb) ∈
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


/-! ### Chart trivializations of a Hamiltonian atlas -/

namespace MapFiber.Atlas.HasStructureGroup

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B] [IB.Boundaryless]
  [T2Space B]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M] [IM.Boundaryless]
  [T2Space M]
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF] [FiniteDimensional ℝ EF]
  {HF : Type*} [TopologicalSpace HF] {IF : ModelWithCorners ℝ EF HF} [IF.Boundaryless]
  {proj : M → B}

section Stabilizer

variable {F : Type*} [TopologicalSpace F] [ChartedSpace HF F] [IsManifold IF ∞ F]
  {A : MapFiber.Atlas F proj} {σ : SmoothTwoForm IF F}

open Set in
/-- **The velocity of transport in a chart, for the glued connection.** Let `A` be a smooth atlas
of a proper map `proj` whose coordinate changes preserve a two-form `σ`, and let `τ` be the
glued form of `σ` along a partition of unity `ρ` subordinate to the base sets of `A`, whose
horizontal spaces form a smooth Ehresmann connection. Let `Φ` be the chart trivialization
`(t, v) ↦ (A.trivAt b)⁻¹ (γ t, v)` along a smooth curve `γ`, and `ψ i` a family of
diffeomorphisms of `F` that is the coordinate change from `A.trivAt b` to `A.trivAt i` over `γ s`
at each time `s` with `γ s` in the base set of `A.trivAt i`. If the field `X i` is the
Eulerian field of `ψ i` at time `t` whenever `γ t` lies in that base set, then the contraction of
`σ` with the velocity of the transport diffeotopy at `t` is
`-∑ᵢ ρ i (γ t) • (ψ i t)^* ι(X i) σ`. -/
theorem interiorₗ_smoothVelocity_transportDiffeotopy_glueForm
    (hS : A.HasStructureGroup (SmoothForm.diffeomorphStabilizer σ))
    {ρ : SmoothPartitionOfUnity B IB B univ} (hρ : ρ.IsSubordinate fun i ↦ (A.trivAt i).baseSet)
    {τ : SmoothTwoForm IM M} (hτ : τ.val = glueForm A ρ fun _ ↦ σ.val)
    (hD : IsEhresmannConnection IM IB ∞ proj (SmoothTwoForm.horizontalDistribution IB proj τ))
    (hfp : IsProperMap proj) (hA : A.IsContMDiff ∞ IB IF IM) {γ : ℝ → B}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) IB ∞ γ) {b : B}
    (hΦ : A.IsSymplecticTrivializationAlong IM σ γ
      fun p ↦ (A.trivAt b).toOpenPartialHomeomorph.symm (γ p.1, p.2))
    {ψ : B → ℝ → F ≃ₘ⟮IF, IF⟯ F}
    (hψ : ∀ i s, γ s ∈ (A.trivAt i).baseSet →
      ⇑(ψ i s) = (A.trivAt b).coordChange (A.trivAt i) (γ s))
    (t : unitInterval) {X : B → Cₛ^∞⟮IF; EF, TangentSpace IF (M := F)⟯}
    (hX : ∀ i, γ t ∈ (A.trivAt i).baseSet →
      ⇑(X i) = eulerianField IF (fun s ↦ (ψ i s).toEquiv) t) :
    σ.interiorₗ ((hΦ.transportDiffeotopy hD hfp hA hγ).smoothVelocity t) =
      -∑ i ∈ ρ.finsupport (γ t), ρ i (γ t) •
        SmoothForm.mpullback (ψ i t) (ψ i t).contMDiff (σ.interiorₗ (X i)) := by
  have hR : A.RestrictsTo σ τ := restrictsTo_glueForm hA hS hρ hτ
  set Φ : ℝ × F → M := fun p ↦ (A.trivAt b).toOpenPartialHomeomorph.symm (γ p.1, p.2)
  -- The fibre coordinate `G i` of `Φ` in the chart `A.trivAt i` is `ψ i` where it is defined.
  set G : B → ℝ × F → F := fun i p ↦ (A.trivAt i (Φ p)).2
  have hψG (i : B) {s : ℝ} (hs : γ s ∈ (A.trivAt i).baseSet) (v : F) : ψ i s v = G i (s, v) := by
    rw [hψ i s hs, Bundle.Trivialization.coordChange]
  have hGd (i : B) {p : ℝ × F} (hp : γ p.1 ∈ (A.trivAt i).baseSet) :
      ContMDiffAt (𝓘(ℝ, ℝ).prod IF) IF ∞ (G i) p :=
    (hA.contMDiffAt_snd_trivAt (x := Φ p) ((hΦ.proj_apply p.1 p.2).symm ▸ hp)).comp p
      (hΦ.contMDiff p)
  have hev (i : B) {p : ℝ × F} (hp : γ p.1 ∈ (A.trivAt i).baseSet) :
      (fun q : ℝ × F ↦ ψ i q.1 q.2) =ᶠ[nhds p] G i :=
    Filter.eventually_of_mem (continuous_fst.continuousAt.preimage_mem_nhds
      (((A.trivAt i).open_baseSet.preimage hγ.continuous).mem_nhds hp)) fun q hq ↦ hψG i hq q.2
  refine Subtype.ext (funext fun v ↦ ContinuousAlternatingMap.ext fun w ↦ ?_)
  have hcyl : MDifferentiableAt (IF.prod (𝓡∂ 1)) IM
      (fun p : F × Icc (0 : ℝ) 1 ↦ Φ (p.2, p.1)) (v, t) :=
    hΦ.contMDiff_cylinder.mdifferentiableAt (by simp)
  have hp : proj (Φ ((t : ℝ), v)) = γ t := hΦ.proj_apply _ _
  have hΦd : MDifferentiableAt (𝓘(ℝ, ℝ).prod IF) IM Φ ((t : ℝ), v) :=
    hΦ.contMDiff.mdifferentiableAt (by simp)
  -- The integrand of `transgressionForm_apply` is that of the pull-back along the cylinder map,
  -- on which `mpullback_glueForm_apply` computes.
  have hpb := (hΦd.mpullback_comp_swap_subtypeVal_Icc_apply_vecCons τ.val w).trans
    (congrArg (fun u ↦ τ.val _ (Matrix.vecCons _ u)) (funext fun i ↦
      (congrArg _ (congrArg w (Subsingleton.elim i 0))).trans
        (Matrix.cons_val_fin_one _ ![] i).symm))
  rw [SmoothTwoForm.coe_interiorₗ, Diffeotopy.coe_smoothVelocity,
    hΦ.interior_velocity_transportDiffeotopy_apply hD hfp hA hγ hR, ← hpb, hτ,
    mpullback_glueForm_apply hA (by simp) hρ _ hcyl]
  simp only [hp, Submodule.coe_neg, Submodule.coe_sum, Submodule.coe_smul, Pi.neg_apply,
    Finset.sum_apply, Pi.smul_apply, ContinuousAlternatingMap.neg_apply,
    ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply]
  refine congrArg Neg.neg (Finset.sum_congr rfl fun i hi ↦ congrArg (ρ i (γ t) • ·) ?_)
  have hi' : γ t ∈ (A.trivAt i).baseSet := hρ.mem_of_mem_finsupport hi
  have hGt : MDifferentiableAt (𝓘(ℝ, ℝ).prod IF) IF (G i) ((t : ℝ), v) :=
    (hGd i hi').mdifferentiableAt (by simp)
  -- The Eulerian field of `ψ i` at `ψ i t v` is the time derivative of `G i` at `(t, v)`.
  have hEu : X i (ψ i t v) = mfderiv (𝓘(ℝ, ℝ).prod IF) IF (G i) ((t : ℝ), v) (1, 0) := by
    have hd : MDifferentiableAt (𝓘(ℝ, ℝ).prod IF) IF
        (fun z : ℝ × F ↦ (ψ i z.1).toEquiv z.2) ((t : ℝ), v) :=
      ((hGd i hi').congr_of_eventuallyEq (hev i hi')).mdifferentiableAt (by simp)
    rw [hX i hi']
    exact (eulerianField_apply_eq_mfderiv_apply_mk_zero (I := IF)
      (Φ := fun s ↦ (ψ i s).toEquiv) (g := id) hd (hasDerivAt_id (t : ℝ))).trans
      (congrArg (· ((1 : ℝ), (0 : EF)))
        (hGt.hasMFDerivAt.congr_of_eventuallyEq (hev i hi')).mfderiv)
  have hψt : ⇑(ψ i t) = fun u ↦ G i ((t : ℝ), u) := funext (hψG i hi')
  rw [SmoothForm.mpullback_apply, SmoothTwoForm.coe_interiorₗ, RoughForm.interior_apply,
    hGt.mpullback_comp_swap_subtypeVal_Icc_apply_vecCons, hEu, hψG i hi' v, hψt]

end Stabilizer

section Hamiltonian

variable {F : Type} [TopologicalSpace F] [ChartedSpace HF F] [IsManifold IF ∞ F] [T2Space F]
  [CompactSpace F] {A : MapFiber.Atlas F proj} {σ : SmoothTwoForm IF F}

open Set in
/-- **Transport in a chart of a Hamiltonian atlas is a Hamiltonian isotopy.** Let `A` be a smooth
atlas of a proper map `proj`, with compact model fibre `F`, whose coordinate changes are
Hamiltonian diffeomorphisms of a closed two-form `σ`. Let `τ` be the glued form of `σ` along a
partition of unity `ρ` of the base subordinate to the base sets of `A`, whose horizontal spaces
form a smooth Ehresmann connection. For a smooth `1`-periodic loop `γ` inside the base set of a
chart `A.trivAt b`, the transport diffeotopy read in the chart trivialization
`(t, v) ↦ (A.trivAt b)⁻¹ (γ t, v)` is a Hamiltonian diffeotopy of `σ`. -/
theorem isHamiltonian_transportDiffeotopy_glueForm
    (hH : A.HasStructureGroup (SmoothForm.hamiltonianGroup σ)) (hσ : σ.IsClosed)
    {ρ : SmoothPartitionOfUnity B IB B univ} (hρ : ρ.IsSubordinate fun i ↦ (A.trivAt i).baseSet)
    {τ : SmoothTwoForm IM M} (hτ : τ.val = glueForm A ρ fun _ ↦ σ.val)
    (hD : IsEhresmannConnection IM IB ∞ proj (SmoothTwoForm.horizontalDistribution IB proj τ))
    (hfp : IsProperMap proj) (hA : A.IsContMDiff ∞ IB IF IM) {γ : ℝ → B}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) IB ∞ γ) {b : B} (hγb : range γ ⊆ (A.trivAt b).baseSet)
    (hΦ : A.IsSymplecticTrivializationAlong IM σ γ
      fun p ↦ (A.trivAt b).toOpenPartialHomeomorph.symm (γ p.1, p.2)) :
    (hΦ.transportDiffeotopy hD hfp hA hγ).IsHamiltonian σ := by
  have hS : A.HasStructureGroup (SmoothForm.diffeomorphStabilizer σ) := hH.mono
    SmoothForm.hamiltonianGroup_le_diffeomorphStabilizer
  refine (Diffeotopy.isHamiltonian_iff_forall_interiorₗ_velocity_mem_exactForms
    (hΦ.timeSlice_transportDiffeotopy_mem_diffeomorphStabilizer hD hfp hA hγ
      ((SmoothTwoForm.isVerticallyClosed_glueForm hA hS hσ hρ hτ).isSymplectic hfp hA hD
        (restrictsTo_glueForm hA hS hρ hτ)))).2 fun t ↦ ?_
  -- The coordinate changes along `γ` form, for each chart, a family in the Hamiltonian group,
  -- smooth on the open set of times where it is defined; its Eulerian field at `t` contracts
  -- `σ` to an exact form.
  choose ψ hψ hψs using fun i ↦ hH.exists_family_coordChange hA hγ hγb i
  have hX (i : B) : ∃ X : Cₛ^∞⟮IF; EF, TangentSpace IF (M := F)⟯,
      γ t ∈ (A.trivAt i).baseSet →
        ⇑X = eulerianField IF (fun s ↦ (ψ i s).toEquiv) t ∧
          σ.interiorₗ X ∈ exactForms IF F 1 := by
    by_cases ht : γ t ∈ (A.trivAt i).baseSet
    · obtain ⟨X, hX, hXe⟩ := SmoothTwoForm.exists_interiorₗ_eulerianField_mem_exactForms
        (σ := ⟨σ, hσ.mem_closedForms⟩) ((A.trivAt i).open_baseSet.preimage hγ.continuous)
        (hψs i) (fun s hs ↦ (hψ i s hs).1) ht
      exact ⟨X, fun _ ↦ ⟨hX, hXe⟩⟩
    · exact ⟨0, fun h ↦ absurd h ht⟩
  choose X hX using hX
  rw [hS.interiorₗ_smoothVelocity_transportDiffeotopy_glueForm hρ hτ hD hfp hA hγ hΦ
    (fun i s hs ↦ (hψ i s hs).2) t fun i hi ↦ (hX i hi).1]
  refine neg_mem (Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _ ?_)
  have hex := (hX i (hρ.mem_of_mem_finsupport hi)).2
  have := closedForms.mpullback_mem_exactForms (ψ i t) (ψ i t).contMDiff 1
    ⟨_, exactForms_le_closedForms IF 1 hex⟩ hex
  rwa [closedForms.coe_mpullback] at this

open Set Real in
/-- **Transport inside one chart of a Hamiltonian atlas is Hamiltonian.** Let `A` be a smooth
atlas of a proper map `proj`, with compact model fibre `F`, whose coordinate changes are
Hamiltonian diffeomorphisms of a closed two-form `σ`, and let `τ` be the glued form of `σ` along
a partition of unity `ρ` of the base subordinate to the base sets of `A`, whose horizontal spaces
form a smooth Ehresmann connection. If a smooth curve `γ` maps `[a, c]` into the base set of a
chart `A.trivAt b`, transport along `γ` between two times of `[a, c]`, read in that chart at both
ends, is a Hamiltonian diffeomorphism of `σ`. -/
theorem parallelTransportInDiffeomorph_glueForm_mem_hamiltonianGroup
    (hH : A.HasStructureGroup (SmoothForm.hamiltonianGroup σ)) (hσ : σ.IsClosed)
    {ρ : SmoothPartitionOfUnity B IB B univ} (hρ : ρ.IsSubordinate fun i ↦ (A.trivAt i).baseSet)
    {τ : SmoothTwoForm IM M} (hτ : τ.val = glueForm A ρ fun _ ↦ σ.val)
    (hD : IsEhresmannConnection IM IB ∞ proj (SmoothTwoForm.horizontalDistribution IB proj τ))
    (hfp : IsProperMap proj) (hA : A.IsContMDiff ∞ IB IF IM) {γ : ℝ → B}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) IB ∞ γ) {b : B} {a c : ℝ}
    (hmaps : MapsTo γ (Icc a c) (A.trivAt b).baseSet) {s t : ℝ} (hs : s ∈ Icc a c)
    (ht : t ∈ Icc a c) :
    hD.parallelTransportInDiffeomorph (A.trivAt b) (A.trivAt b) γ s t le_top
      (hA.contMDiff_proj.of_le (by simp)) hfp (hγ.of_le (by simp)) (hA.isContMDiff_trivAt b)
      (hA.isContMDiff_trivAt b) (hmaps hs) (hmaps ht) ∈ SmoothForm.hamiltonianGroup σ := by
  have hS : A.HasStructureGroup (SmoothForm.diffeomorphStabilizer σ) := hH.mono
    SmoothForm.hamiltonianGroup_le_diffeomorphStabilizer
  -- The segment of `γ` from `s` to `t`, run forth and back, is a loop inside the base set.
  set h : ℝ → ℝ := fun u ↦ (1 - cos (2 * π * u)) / 2
  have hh : ContDiff ℝ ∞ h := by fun_prop
  have hhp : Periodic h 1 := fun u ↦ by simp only [h, mul_add, mul_one, cos_add_two_pi]
  have hh01 (u : ℝ) : h u ∈ Icc (0 : ℝ) 1 :=
    ⟨by simp only [h]; linarith [cos_le_one (2 * π * u)],
      by simp only [h]; linarith [neg_one_le_cos (2 * π * u)]⟩
  have h₁ : h (1 / 2) = 1 := by
    simp only [h]
    rw [show 2 * π * (1 / 2) = π by ring, cos_pi]
    norm_num
  obtain ⟨hδ, hδp, hδb⟩ := hγ.contMDiff_periodic_range_subset_comp_add_mul hh hhp hh01
    (a := s) (c := t) ((image_mono (uIcc_subset_Icc hs ht)).trans (mapsTo_iff_image_subset.1 hmaps))
  have hΦ := isSymplecticTrivializationAlong_trivAt A hS hA hδ hδp hδb
  -- Its transport diffeotopy is Hamiltonian, and its slice at `1 / 2` is transport along `γ`
  -- from `s` to `t`.
  have hmem := (hH.isHamiltonian_transportDiffeotopy_glueForm hσ hρ hτ hD hfp hA hδ hδb
    hΦ).timeSlice_mem_hamiltonianGroup ⟨1 / 2, by norm_num, by norm_num⟩
  rw [hΦ.timeSlice_transportDiffeotopy_of_eq_trivAt_symm hD hfp hA hδ (fun _ ↦ rfl) _
    (hδb (mem_range_self _)) (hδb (mem_range_self _))] at hmem
  convert hmem using 1
  refine DFunLike.coe_injective ?_
  simp only [IsEhresmannConnection.coe_parallelTransportInDiffeomorph]
  exact (hD.parallelTransportIn_comp_add_mul_half le_top (hA.contMDiff_proj.of_le (by simp)) hfp
    (hγ.of_le (by simp)) (hh.of_le (by simp)) (by simp [h]) h₁ s t _ _).symm

open Set in
/-- **The glued connection of a Hamiltonian atlas is Hamiltonian.** Let `A` be a smooth atlas of
a proper map `proj`, with compact model fibre `F`, whose coordinate changes are Hamiltonian
diffeomorphisms of a closed two-form `σ`, and let `τ` be the glued form of `σ` along a partition
of unity `ρ` of the base subordinate to the base sets of `A`, whose horizontal spaces form a
smooth Ehresmann connection `D`. Then `D` is Hamiltonian for `A` and `σ`. -/
theorem isHamiltonian_glueForm
    (hH : A.HasStructureGroup (SmoothForm.hamiltonianGroup σ)) (hσ : σ.IsClosed)
    {ρ : SmoothPartitionOfUnity B IB B univ} (hρ : ρ.IsSubordinate fun i ↦ (A.trivAt i).baseSet)
    {τ : SmoothTwoForm IM M} (hτ : τ.val = glueForm A ρ fun _ ↦ σ.val)
    (hD : IsEhresmannConnection IM IB ∞ proj (SmoothTwoForm.horizontalDistribution IB proj τ))
    (hfp : IsProperMap proj) (hA : A.IsContMDiff ∞ IB IF IM) : hD.IsHamiltonian A σ := by
  have hS : A.HasStructureGroup (SmoothForm.diffeomorphStabilizer σ) := hH.mono
    SmoothForm.hamiltonianGroup_le_diffeomorphStabilizer
  refine (IsEhresmannConnection.isHamiltonian_iff hfp hA).2
    ⟨(SmoothTwoForm.isVerticallyClosed_glueForm hA hS hσ hρ hτ).isSymplectic hfp hA hD
      (restrictsTo_glueForm hA hS hρ hτ), fun γ hγ hγp b hb ↦ ?_⟩
  -- Transport inside one chart is Hamiltonian, so the holonomy is.
  exact hD.parallelTransportInDiffeomorph_mem_of_forall_mapsTo hA le_top
    (hA.contMDiff_proj.of_le (by simp)) hfp (hγ.of_le (by simp)) hH
    (fun _ _ _ hmaps _ _ hs ht ↦
      hH.parallelTransportInDiffeomorph_glueForm_mem_hamiltonianGroup hσ hρ hτ hD hfp hA hγ hmaps
        hs ht) hb (hγp.eq ▸ hb)

end Hamiltonian

end MapFiber.Atlas.HasStructureGroup

/-! ### An atlas with structure group `Ham` is a Hamiltonian fibration -/

namespace MapFiber.Atlas

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B] [IB.Boundaryless]
  [T2Space B]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M] [IM.Boundaryless]
  [T2Space M]
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF] [FiniteDimensional ℝ EF]
  {HF : Type*} [TopologicalSpace HF] {IF : ModelWithCorners ℝ EF HF} [IF.Boundaryless]
  {F : Type} [TopologicalSpace F] [ChartedSpace HF F] [IsManifold IF ∞ F] [T2Space F]
  [CompactSpace F] {proj : M → B} {A : MapFiber.Atlas F proj} {σ : SmoothTwoForm IF F}

/-- **A reduction of the structure group to `Ham` gives a Hamiltonian fibration.** Let `A` be a
smooth atlas of a proper map `proj` over a σ-compact base, with compact model fibre `F` and a
symplectic form `σ` on it. If `proj` has a smooth atlas `A'` whose coordinate changes are
Hamiltonian diffeomorphisms of `σ`, and whose charts differ from those of `A` by diffeomorphisms
that preserve `σ`, then `A` is a Hamiltonian fibration. The Hamiltonian connection is that of the
form glued from `σ` along the charts of `A'` by a partition of unity of the base. -/
theorem isHamiltonianFibration_of_hasStructureGroup_hamiltonianGroup [SigmaCompactSpace B]
    (hfp : IsProperMap proj) (hA : A.IsContMDiff ∞ IB IF IM) (hσ : σ.IsSymplectic)
    {A' : MapFiber.Atlas F proj} (hA' : A'.IsContMDiff ∞ IB IF IM)
    (hH : A'.HasStructureGroup (SmoothForm.hamiltonianGroup σ))
    (hAA' : A.CoordChangeMem A' (SmoothForm.diffeomorphStabilizer σ)) :
    A.IsHamiltonianFibration IM IB σ := by
  have hS : A'.HasStructureGroup (SmoothForm.diffeomorphStabilizer σ) := hH.mono
    SmoothForm.hamiltonianGroup_le_diffeomorphStabilizer
  -- The form `τ` glued from `σ` along the charts of `A'`, and its connection.
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate IB isClosed_univ
    (fun i ↦ (A'.trivAt i).baseSet) (fun i ↦ (A'.trivAt i).open_baseSet)
    A'.iUnion_baseSet_trivAt.ge
  let τ : SmoothTwoForm IM M :=
    ⟨glueForm A' ρ fun _ ↦ σ.val, (isSmoothForm_glueForm hA' hρ fun _ ↦ σ).mem_smoothBundleForms⟩
  have hτ : τ.val = glueForm A' ρ fun _ ↦ σ.val := rfl
  have hR' : A'.RestrictsTo σ τ := restrictsTo_glueForm hA' hS hρ hτ
  have hD := hR'.isEhresmannConnection hA' hσ.isNondegenerate
  -- The connection is Hamiltonian for `A'`. Since `τ` restricts to `σ` along the charts of `A`
  -- too, it is symplectic for `A`, hence Hamiltonian for `A`.
  exact ((hH.isHamiltonian_glueForm hσ.isClosed hρ hτ hD hfp hA').of_coordChangeMem hfp hA'
    ((SmoothTwoForm.isVerticallyClosed_glueForm hA' hS hσ.isClosed hρ hτ).isSymplectic hfp hA hD
      (hR'.of_coordChangeMem hA' hAA'.symm)) hAA').isHamiltonianFibration

end MapFiber.Atlas

end TauCeti

end
