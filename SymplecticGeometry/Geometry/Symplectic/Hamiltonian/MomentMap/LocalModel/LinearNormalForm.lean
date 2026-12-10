/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Symplectic.Coadjoint
public import SymplecticGeometry.Geometry.Symplectic.Hamiltonian.MomentMap.LocalModel.Action
import SymplecticGeometry.Algebra.Lie.Coadjoint

/-!
# The representation of `K` on the linear normal form model

Let `D : SymplecticGeometry.LocalModelData K V A` be the data of the Marle–Guillemin–Sternberg
local model `G ×_K (𝔪* × V)`, with its splitting `𝔤 = 𝔥 ⊕ 𝔪 ⊕ 𝔮`. This file gives the
representation of `K` on the linear normal form model `(𝔪 × 𝔪*) × (𝔮 × V)` of Tau Ceti's
`MomentMap/LinearNormalForm.lean`: the adjoint action on `𝔪` and `𝔮`, its dual on `𝔪*`, and
`rep` on `V`. Tau Ceti's equivariant linear normal form intertwines it with the tangent
representation at a point
(`SymplecticGeometry.LocalModelData.exists_linearEquiv_linearModel_ofPoint`).

## Main definitions

* `SymplecticGeometry.LocalModelData.linearModelRepresentation`: the representation of `K` on the
  model.

## References

* [V. Guillemin and S. Sternberg][GuilleminSternberg1990]
* C.-M. Marle, *Modèle d'action hamiltonienne d'un groupe de Lie sur une variété symplectique*,
  Rend. Sem. Mat. Univ. Politec. Torino 43 (1985).
-/

public section

open TauCeti TauCeti.Lie TauCeti.Manifold
open scoped Manifold ContDiff

noncomputable section

namespace SymplecticGeometry

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

namespace LocalModelData

variable {K : Subgroup G} [IsClosed (K : Set G)] [CompactSpace K] [FiniteDimensional ℝ F]
  [ChartedSpace F K] [LieGroup 𝓘(ℝ, F) ∞ K] [ContMDiffSMul 𝓘(ℝ, F) I ∞ K G]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  (D : LocalModelData (I := I) K (F := F) V A)

/-- The representation of `K` on the linear normal form model `(𝔪 × 𝔪*) × (𝔮 × V)`: the adjoint
action on `𝔪` and `𝔮`, its dual on `𝔪*` and `rep` on `V`, as in Tau Ceti's equivariant linear normal
form `exists_equivariant_isSymplectomorphism_cotangent_prod_kirillov_prod_reduction`. -/
def linearModelRepresentation :
    Representation ℝ K ((D.𝔪 × Module.Dual ℝ D.𝔪) × (D.𝔮 × V)) :=
  (D.adjoint𝔪.prod D.adjoint𝔪.dual).prod
    (D.adjoint𝔮.prod D.repV)

theorem linearModelRepresentation_def :
    D.linearModelRepresentation =
      (D.adjoint𝔪.prod D.adjoint𝔪.dual).prod
        (D.adjoint𝔮.prod D.repV) :=
  (rfl)

@[simp]
theorem linearModelRepresentation_apply (k : K) (m : D.𝔪) (f : Module.Dual ℝ D.𝔪) (q : D.𝔮)
    (b : V) :
    D.linearModelRepresentation k ((m, f), (q, b)) =
      ((D.adjoint𝔪 k m, D.adjoint𝔪.dual k f), (D.adjoint𝔮 k q, D.repV k b)) :=
  (rfl)

end LocalModelData

end SymplecticGeometry

end
