/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap

/-!
# Moment maps of weakly Hamiltonian actions

Let `a : Z ↦ Z_M` be an infinitesimal action of a real Lie algebra `𝔤` on a manifold `M` with a
two-form `σ`, for instance the fundamental vector fields `TauCeti.InfinitesimalAction.fundamental`
of a smooth action of a Lie group. The action is *weakly Hamiltonian* when every `Z_M` is the
Hamiltonian vector field of some smooth function. A moment map asks for more: a choice of these
functions depending linearly on `Z`. This file shows that the two notions agree, and describes the
freedom in the choice.

* `TauCeti.SmoothTwoForm.exists_isMomentMap_iff`: a moment map of `a` exists exactly when every
  `Z_M` has a smooth Hamiltonian. The smooth Hamiltonians of the vector fields `Z_M` form a
  subspace of `𝔤 × (M → ℝ)` that projects onto `𝔤`, and a linear section of that projection, which
  exists over a field, is a moment map. Choosing the section on a basis of `𝔤` is the classical
  argument. No dimension hypothesis on `𝔤` is needed, nor that `σ` be closed or nondegenerate.
* `TauCeti.SmoothTwoForm.IsMomentMap.isClopen_setOfPred_eq`: two moment maps of `a` agree on a
  clopen set, since by Tau Ceti's
  `TauCeti.SmoothTwoForm.IsMomentMap.isMomentMap_iff_exists_locallyConstant_eq_add` they differ by
  a locally constant map `M → 𝔤*`.

Both results are stated in Tau Ceti's convention `ι_{Z_M} σ = d⟨μ, Z⟩`. They hold unchanged in the
opposite convention `ι_{Z_M} σ = -d⟨μ, Z⟩`, since passing from one convention to the other replaces
`μ` by `-μ` and keeps the class of moment maps and of locally constant shifts.

## References

* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], §5.2
-/

public section

open scoped ContDiff Manifold

namespace TauCeti.SmoothTwoForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
  {σ : SmoothTwoForm I M} {a : InfinitesimalAction 𝔤 I M} {μ μ' : M → Module.Dual ℝ 𝔤}

/-- The pairs `(Z, f)` such that `f` is a smooth Hamiltonian of the vector field `Z_M`, a
subspace of `𝔤 × (M → ℝ)`. -/
private def hamiltonianPairs (σ : SmoothTwoForm I M) (a : InfinitesimalAction 𝔤 I M) :
    Submodule ℝ (𝔤 × (M → ℝ)) where
  carrier := {p | ContMDiff I 𝓘(ℝ) ∞ p.2 ∧ σ.IsHamiltonianVectorField p.2 (a p.1)}
  add_mem' {p q} hp hq := by
    refine ⟨hp.1.add hq.1, ?_⟩
    rw [Prod.snd_add, Prod.fst_add, map_add]
    exact hp.2.add hq.2 (hp.1.mdifferentiable (by simp)) (hq.1.mdifferentiable (by simp))
  zero_mem' := by
    refine ⟨contMDiff_const, ?_⟩
    rw [Prod.snd_zero, Prod.fst_zero, map_zero]
    exact isHamiltonianVectorField_const 0
  smul_mem' c p hp := by
    refine ⟨(contMDiff_const : ContMDiff I 𝓘(ℝ) ∞ fun _ : M ↦ c).smul hp.1, ?_⟩
    rw [Prod.smul_snd, Prod.smul_fst, map_smul]
    exact hp.2.const_smul c

/-- **Moment maps of weakly Hamiltonian actions.** An infinitesimal action `a : Z ↦ Z_M` of a real
Lie algebra on a manifold with a two-form `σ` has a moment map exactly when every vector field
`Z_M` is the Hamiltonian vector field of a smooth function: the Hamiltonians can then be chosen
to depend linearly on `Z`. -/
theorem exists_isMomentMap_iff :
    (∃ μ : M → Module.Dual ℝ 𝔤, σ.IsMomentMap a μ) ↔
      ∀ Z, ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ f ∧ σ.IsHamiltonianVectorField f (a Z) := by
  refine ⟨fun ⟨μ, h⟩ Z ↦ ⟨fun x ↦ μ x Z, h.contMDiff Z, h.isHamiltonianVectorField Z⟩,
    fun h ↦ ?_⟩
  let π := (LinearMap.fst ℝ 𝔤 (M → ℝ)).comp (hamiltonianPairs σ a).subtype
  have hπ : LinearMap.range π = ⊤ := LinearMap.range_eq_top.2 fun Z ↦
    have ⟨f, hf⟩ := h Z
    ⟨⟨(Z, f), hf⟩, rfl⟩
  obtain ⟨s, hs⟩ := π.exists_rightInverse_of_surjective hπ
  have hsZ (Z : 𝔤) : (s Z : 𝔤 × (M → ℝ)).1 = Z := LinearMap.congr_fun hs Z
  refine ⟨fun x ↦ (LinearMap.proj x ∘ₗ LinearMap.snd ℝ 𝔤 (M → ℝ) ∘ₗ
    (hamiltonianPairs σ a).subtype) ∘ₗ s, fun Z ↦ (s Z).property.1, fun Z ↦ ?_⟩
  have := (s Z).property.2
  rwa [hsZ] at this

namespace IsMomentMap

/-- Two moment maps of the same infinitesimal action agree on a clopen set. -/
theorem isClopen_setOfPred_eq (h : σ.IsMomentMap a μ) (h' : σ.IsMomentMap a μ') :
    IsClopen {x | μ x = μ' x} := by
  obtain ⟨ν, rfl⟩ := h.isMomentMap_iff_exists_locallyConstant_eq_add.1 h'
  convert ν.isLocallyConstant.isClopen_fiber 0 using 1
  ext x
  simp [eq_comm]

end IsMomentMap

end TauCeti.SmoothTwoForm

end
