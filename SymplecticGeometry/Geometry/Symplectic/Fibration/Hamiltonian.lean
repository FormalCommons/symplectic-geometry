/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Fibration.Holonomy
import SymplecticGeometry.Geometry.Manifold.Submersion.RadialTrivialization
import TauCeti.Geometry.Manifold.SmoothApprox.Basic
import TauCeti.Geometry.Manifold.Topology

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
  -- A smooth path `p` from `b₀` to `γ 0`.
  have : Nonempty B := ⟨b₀⟩
  have : PathConnectedSpace B := IB.pathConnectedSpace B
  obtain ⟨p, -, hp⟩ := (PathConnectedSpace.somePath b₀ (γ 0)).exists_homotopic_contMDiff_extend
    (J := IB) ⊤
  have hb₀ : p.extend 0 ∈ (A.trivAt b₀).baseSet := by
    rw [p.extend_zero]; exact A.mem_baseSet_trivAt b₀
  have hb₁ : p.extend 1 ∈ (A.trivAt b).baseSet := by rwa [p.extend_one]
  -- The loop `δ` at `b₀` whose holonomy is conjugate to that of `γ`.
  obtain ⟨δ, hδ, hδp, hδ0, hδT⟩ := hD.exists_periodic_parallelTransportIn_eq le_top
    (hA.contMDiff_proj.of_le (by simp)) hfp le_top hp hγ hγp.eq p.extend_one hb₀ hb
  obtain ⟨φ, hφ, hφe⟩ := h δ hδ hδp (hδ0.trans p.extend_zero)
  -- Transport along `p`, read in `A.trivAt b₀` and `A.trivAt b`, preserves `σ`.
  set P := hD.parallelTransportInDiffeomorph (A.trivAt b₀) (A.trivAt b) p.extend 0 1 le_top
    (hA.contMDiff_proj.of_le (by simp)) hfp (hp.of_le (by simp)) (hA.contMDiffOn_trivAt b₀)
    (hA.contMDiffOn_trivAt_symm b₀) (hA.contMDiffOn_trivAt b) (hA.contMDiffOn_trivAt_symm b)
    hb₀ hb₁ with hP_def
  have hPS : P ∈ SmoothForm.diffeomorphStabilizer σ :=
    hS.parallelTransportInDiffeomorph_mem_diffeomorphStabilizer hfp hA hp hb₀ hb₁
  refine ⟨P * φ * P⁻¹, SmoothForm.mul_mul_inv_mem_hamiltonianGroup hPS hφ, funext fun u ↦ ?_⟩
  have hP : ∀ w, P w = hD.parallelTransportIn (A.trivAt b₀) (A.trivAt b) p.extend 0 1 w :=
    fun w ↦ by rw [hP_def, coe_parallelTransportInDiffeomorph]
  rw [Diffeomorph.coe_mul, Diffeomorph.coe_mul, comp_apply, comp_apply, hφe, hP, hδT, ← hP,
    Diffeomorph.coe_inv, P.apply_symm_apply]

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
  choose e he he' hb q hq hq0 hq1 hqe using fun b ↦
    exists_trivialization_fiberInclusionMap_eq_parallelTransport (hD := hD) hfp hA b₀ b
  have hb₀ := A.mem_baseSet_trivAt b₀
  -- Transport along `q b c` from its end back to its start and forwards again is the identity.
  have hback : ∀ b c (hc : c ∈ (e b).baseSet) (y : M), proj y = c →
      hD.parallelTransport (q b c hc) 0 1 (hD.parallelTransport (q b c hc) 1 0 y) = y :=
    fun b c hc y hy ↦
      (hD.invOn_parallelTransport le_top hf hfp ((hq b c hc).of_le (by simp)) 0 1).2
        (hy.trans (hq1 b c hc).symm)
  refine ⟨⟨e, hb⟩, ⟨he, he'⟩, MapFiber.Atlas.hasStructureGroup_iff.2 fun b b' c hc hc' ↦ ?_,
    MapFiber.Atlas.CoordChangeMem.symm <| MapFiber.Atlas.coordChangeMem_iff.2
      fun b b' c hc hc' ↦ ?_⟩
  · -- A coordinate change of the new atlas is the holonomy of a loop at `b₀`.
    dsimp only at hc hc' ⊢
    obtain ⟨δ, hδ, hδp, hδ0, hδT⟩ := hD.exists_periodic_parallelTransport_eq le_top hf hfp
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
