/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Fibration.Holonomy
import SymplecticGeometry.Geometry.Manifold.FiberBundle.ChangeModelFiber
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
* `TauCeti.IsEhresmannConnection.exists_trivialization_fiberInclusionMap_eq_parallelTransport`:
  over a preconnected base, every point has a smooth trivialization whose fibre inclusions are
  transport from the fibre over a fixed point `b₀`, read in the chart `A.trivAt b₀`, along
  smooth curves from `b₀`. It is the radial trivialization of
  `TauCeti.IsEhresmannConnection.exists_trivialization_parallelTransport`, changed in the fibre by
  transport along a path from `b₀`, as the charts are built in the proof of
  `TauCeti.SmoothTwoForm.exists_hasStructureGroup_restrictsTo_of_isVerticallyClosed`.
* `TauCeti.IsEhresmannConnection.IsHamiltonian.exists_reduction`: a smooth Hamiltonian connection
  over a preconnected base reduces the structure group of `A` to the Hamiltonian group. The
  charts of the new atlas are the trivializations above; a coordinate change between two of them
  is the holonomy, read in `A.trivAt b₀`, of a smooth loop at `b₀` built from their two curves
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

omit [IsManifold IF ∞ F] in
/-- **Trivializations by transport from one fibre.** Let `D` be a smooth Ehresmann connection on a
proper map `proj` with a smooth atlas `A` and nonempty model fibre `F`, over a preconnected base,
and `b₀ b : B`. There is a smooth trivialization `e` of `proj` with `b ∈ e.baseSet` such that over
each point `c` of its base set, the fibre inclusion of `e` is transport along a smooth curve `q`
from `q 0 = b₀` to `q 1 = c` after the fibre inclusion of `A.trivAt b₀` over `b₀`. -/
theorem exists_trivialization_fiberInclusionMap_eq_parallelTransport [PreconnectedSpace B]
    [Nonempty F] {hD : IsEhresmannConnection IM IB ∞ proj D} (hfp : IsProperMap proj)
    (hA : A.IsContMDiff ∞ IB IF IM) (b₀ b : B) :
    ∃ e : Bundle.Trivialization F proj, ContMDiffOn IM (IB.prod IF) ∞ e e.source ∧
      ContMDiffOn (IB.prod IF) IM ∞ e.toOpenPartialHomeomorph.symm e.target ∧ b ∈ e.baseSet ∧
      ∀ c (hc : c ∈ e.baseSet), ∃ q : ℝ → B, ContMDiff 𝓘(ℝ, ℝ) IB ∞ q ∧ q 0 = b₀ ∧ q 1 = c ∧
        ∀ v, e.fiberInclusionMap hc v = hD.parallelTransport q 0 1
          ((A.trivAt b₀).fiberInclusionMap (A.mem_baseSet_trivAt b₀) v) := by
  have hf : ContMDiff IM IB ((⊤ : ℕ∞) + 1) proj :=
    hA.contMDiff_proj.of_le ENat.coe_top_add_one.le
  have : Nonempty B := ⟨b₀⟩
  have : PathConnectedSpace B := IB.pathConnectedSpace B
  -- A smooth path `p` from `b₀` to `b`, and transport along it read in the charts at its ends.
  obtain ⟨p, -, hp⟩ := (PathConnectedSpace.somePath b₀ b).exists_homotopic_contMDiff_extend
    (J := IB) ⊤
  have hb₀ : p.extend 0 ∈ (A.trivAt b₀).baseSet := by
    rw [p.extend_zero]; exact A.mem_baseSet_trivAt b₀
  have hb₁ : p.extend 1 ∈ (A.trivAt b).baseSet := by
    rw [p.extend_one]; exact A.mem_baseSet_trivAt b
  set ψ := hD.parallelTransportInDiffeomorph (A.trivAt b₀) (A.trivAt b) p.extend 0 1 le_top
    (hA.contMDiff_proj.of_le (by simp)) hfp (hp.of_le (by simp)) (hA.contMDiffOn_trivAt b₀)
    (hA.contMDiffOn_trivAt_symm b₀) (hA.contMDiffOn_trivAt b) (hA.contMDiffOn_trivAt_symm b)
    hb₀ hb₁ with hψ_def
  -- The radial trivialization at `b`, read in `F` through `ψ`.
  obtain ⟨e, he, he', hb, hray⟩ := hD.exists_trivialization_parallelTransport le_top hf hfp
    (A.trivAt b) (hA.contMDiffOn_trivAt b) (hA.contMDiffOn_trivAt_symm b) (A.mem_baseSet_trivAt b)
  refine ⟨e.transFiberHomeomorph ψ.symm.toHomeomorph,
    e.contMDiffOn_transFiberHomeomorph_toHomeomorph he _,
    e.contMDiffOn_transFiberHomeomorph_toHomeomorph_symm he' _, hb, fun c hc ↦ ?_⟩
  obtain ⟨γ, hγ, hγeq, hsymm⟩ := hray c hc
  have hγ0 : γ 0 = b := by
    rw [hγeq (Set.left_mem_Icc.2 zero_le_one)]
    simp only [zero_smul, add_zero, extChartAt_to_inv]
  -- The curve `q`: along `p`, then along the ray `γ`, flattened at its start.
  set γ' := γ ∘ Real.smoothTransition with hγ'_def
  have hγ' : ContMDiff 𝓘(ℝ, ℝ) IB ∞ γ' := hγ.comp Real.smoothTransition.contDiff.contMDiff
  have hy₁ : ∀ t, 1 ≤ t → p.extend t = b := fun t ht ↦ p.extend_of_one_le ht
  have hy₂ : ∀ t ≤ 0, γ' t = b := fun t ht ↦ by
    rw [hγ'_def, comp_apply, Real.smoothTransition.zero_of_nonpos ht, hγ0]
  have hq := hp.curveConcat hγ' hy₁ hy₂
  have hq0 : curveConcat p.extend γ' 0 = b₀ := by
    rw [curveConcat_of_le (by norm_num), mul_zero, p.extend_zero]
  have hx : ∀ v, proj ((A.trivAt b₀).fiberInclusionMap (A.mem_baseSet_trivAt b₀) v) =
      p.extend 0 := fun v ↦ by
    rw [(A.trivAt b₀).proj_fiberInclusionMap, p.extend_zero]
  have key : ∀ v, (e.transFiberHomeomorph ψ.symm.toHomeomorph).fiberInclusionMap hc v =
      hD.parallelTransport (curveConcat p.extend γ') 0 1
        ((A.trivAt b₀).fiberInclusionMap (A.mem_baseSet_trivAt b₀) v) := fun v ↦ by
    rw [hD.parallelTransport_curveConcat le_top hf hfp (hp.of_le (by simp)) (hγ'.of_le (by simp))
        hy₁ hy₂ (hx v), hγ'_def,
      hD.parallelTransport_comp_smoothTransition le_top hf hfp (hγ.of_le (by simp)),
      e.coe_fiberInclusionMap_transFiberHomeomorph _ hc, comp_apply,
      Diffeomorph.coe_toHomeomorph_symm, Diffeomorph.symm_symm, e.fiberInclusionMap_apply hc,
      hsymm]
    congr 1
    have h := hD.fiberInclusionMap_parallelTransportIn le_top hf hfp (hp.of_le (by simp)) hb₀ hb₁ v
    rw [(A.trivAt b).fiberInclusionMap_apply, (A.trivAt b₀).fiberInclusionMap_apply,
      p.extend_one, p.extend_zero] at h
    rw [hψ_def, coe_parallelTransportInDiffeomorph, h, (A.trivAt b₀).fiberInclusionMap_apply]
  refine ⟨curveConcat p.extend γ', hq, hq0, ?_, key⟩
  -- `q` ends at `c`, since transport along it carries the fibre over `b₀` to that over `c`.
  obtain ⟨v₀⟩ := ‹Nonempty F›
  have h1 := hD.apply_parallelTransport le_top hf hfp (hq.of_le (by simp))
    ((hx v₀).trans (p.extend_zero.trans hq0.symm)) 1
  rwa [← key v₀, Bundle.Trivialization.proj_fiberInclusionMap (proj := proj), eq_comm] at h1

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
  -- The fibre inclusion of a trivialization depends only on the point of the base.
  have hfim : ∀ (e : Bundle.Trivialization F proj) {b b' : B} (hb : b ∈ e.baseSet)
      (hb' : b' ∈ e.baseSet), b = b' → e.fiberInclusionMap hb = e.fiberInclusionMap hb' := by
    rintro e b _ hb hb' rfl
    rfl
  choose e he he' hb q hq hq0 hq1 hqe using fun b ↦
    exists_trivialization_fiberInclusionMap_eq_parallelTransport (hD := hD) hfp hA b₀ b
  have hb₀ := A.mem_baseSet_trivAt b₀
  -- Transport along `q b c` from its end back to its start and forwards again is the identity.
  have hback : ∀ b c (hc : c ∈ (e b).baseSet) (y : M), proj y = c →
      hD.parallelTransport (q b c hc) 0 1 (hD.parallelTransport (q b c hc) 1 0 y) = y :=
    fun b c hc y hy ↦ by
      rw [hD.parallelTransport_parallelTransport le_top hf hfp ((hq b c hc).of_le (by simp))
        (hy.trans (hq1 b c hc).symm), parallelTransport_self]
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
      conv_lhs => rw [hfim _ hb₀ hδb' hδ1'.symm,
        hD.fiberInclusionMap_parallelTransportIn le_top hf hfp (hδ.of_le (by simp)) hδb hδb']
      rw [hfim _ hδb hb₀ hδ0']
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
      hfim _ hc' ht (hq1 b c hc).symm,
      hD.fiberInclusionMap_parallelTransportIn le_top hf hfp ((hq b c hc).of_le (by simp)) hs ht,
      hfim _ hs hb₀ (hq0 b c hc)]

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
