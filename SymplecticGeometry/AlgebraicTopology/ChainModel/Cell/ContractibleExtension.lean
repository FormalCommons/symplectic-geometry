/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Homotopy.Contractible
public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.Collar
public import TauCeti.Topology.Homotopy.Extension.Basic
import SymplecticGeometry.Topology.Homotopy.Extension.Collar
import SymplecticGeometry.Topology.Homotopy.Extension.Nullhomotopic

/-!
# Extending maps into a contractible space over a collared cell

The boundary `∂X` of a cell `X` is closed, so compact
(`SymplecticGeometry.PLCell.isClosed_boundary`). A collar `c` of `∂X`
(`SymplecticGeometry.PLCell.BoundaryCollar`) is a topological collar on `∂X × [0, 1)`, so `∂X`
has the homotopy extension property in `X`
(`SymplecticGeometry.PLCell.BoundaryCollar.hasHomotopyExtensionProperty_boundary`, by
`TauCeti.IsCollar.hasHomotopyExtensionProperty_range`). Hence every continuous map from `∂X` to a
contractible space `F` extends over `X`
(`SymplecticGeometry.PLCell.BoundaryCollar.exists_extension_of_contractibleSpace`, by
`TauCeti.HasHomotopyExtensionProperty.exists_extension_of_contractibleSpace`).

The equivariant form is for maps on `X × S¹`, with `S¹ = AddCircle 1` as in the total cells of
circle cells (`SymplecticGeometry.CircleCell.total`, whose points are such pairs), into a
contractible space `F` with a continuous action of `Circle`. A map `f` on `∂X × S¹` that is
equivariant, `f (x, a + b) = b • f (x, a)` with `b` acting through `AddCircle.toCircle`, is
determined by its restriction to `∂X × {0}`. Extending that restriction over `X` to `h` and
setting `g (x, a) = a • h x` extends `f` equivariantly over `X × S¹`
(`SymplecticGeometry.PLCell.BoundaryCollar.exists_equivariant_extension`).

## Main results

* `SymplecticGeometry.PLCell.isClosed_boundary`: the boundary of a cell is closed, and it is a
  compact space.
* `SymplecticGeometry.PLCell.BoundaryCollar.hasHomotopyExtensionProperty_boundary`: the boundary
  of a cell with a collar has the homotopy extension property.
* `SymplecticGeometry.PLCell.BoundaryCollar.exists_extension_of_contractibleSpace`,
  `SymplecticGeometry.PLCell.BoundaryCollar.exists_continuousMap_eqOn_of_contractibleSpace`: maps
  from the boundary of a collared cell into a contractible space extend over the cell.
* `SymplecticGeometry.PLCell.BoundaryCollar.exists_equivariant_extension`: equivariant maps from
  `∂X × S¹` into a contractible space with a continuous action of `Circle` extend equivariantly
  over `X × S¹`.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Chapter 0, the section "The
  Homotopy Extension Property".
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7
-/

public section

open Set TauCeti

namespace SymplecticGeometry

namespace PLCell

universe u

variable (X : PLCell.{u})

/-- The boundary of a cell is closed, as the union of finitely many closed strata. -/
theorem isClosed_boundary : IsClosed X.boundary := by
  rw [boundary_def]
  exact X.isStratification.isClosed_preimage_Iio ⊤

/-- The boundary of a cell is compact, as a closed subset of a compact space. -/
instance compactSpace_boundary : CompactSpace X.boundary :=
  isCompact_iff_compactSpace.mp X.isClosed_boundary.isCompact

namespace BoundaryCollar

variable {X}
variable {F : Type*} [TopologicalSpace F]

/-- The boundary of a cell with a collar has the homotopy extension property in the cell. -/
theorem hasHomotopyExtensionProperty_boundary (c : X.BoundaryCollar) :
    HasHomotopyExtensionProperty X.boundary := by
  simpa using c.isCollar.hasHomotopyExtensionProperty_range

/-- Every continuous map from the boundary of a cell with a collar to a contractible space is the
restriction of a continuous map from the cell. -/
theorem exists_extension_of_contractibleSpace (c : X.BoundaryCollar) [ContractibleSpace F]
    (g : C(X.boundary, F)) : ∃ G : C(X, F), ∀ x : X.boundary, G x = g x :=
  c.hasHomotopyExtensionProperty_boundary.exists_extension_of_contractibleSpace
    X.isClosed_boundary g

/-- A map from a cell with a collar to a contractible space that is continuous on the boundary
agrees on the boundary with a continuous map from the cell. -/
theorem exists_continuousMap_eqOn_of_contractibleSpace (c : X.BoundaryCollar)
    [ContractibleSpace F] {f : X → F} (hf : ContinuousOn f X.boundary) :
    ∃ G : C(X, F), EqOn G f X.boundary :=
  c.hasHomotopyExtensionProperty_boundary.exists_continuousMap_eqOn_of_contractibleSpace
    X.isClosed_boundary hf

/-- Let `X` be a cell with a collar and `F` a contractible space with a continuous action of
`Circle`. A map `f : X × S¹ → F`, with `S¹ = AddCircle 1`, that is continuous on `∂X × S¹` and
equivariant there, `f (x, a + b) = b • f (x, a)` with `b` acting through `AddCircle.toCircle`,
agrees on `∂X × S¹` with a continuous map `g : X × S¹ → F` that is equivariant everywhere. -/
theorem exists_equivariant_extension (c : X.BoundaryCollar) [ContractibleSpace F]
    [MulAction Circle F] [ContinuousSMul Circle F] {f : X × AddCircle (1 : ℝ) → F}
    (hf : ContinuousOn f {p | p.1 ∈ X.boundary})
    (hfe : ∀ x ∈ X.boundary, ∀ a b : AddCircle (1 : ℝ),
      f (x, a + b) = AddCircle.toCircle b • f (x, a)) :
    ∃ g : C(X × AddCircle (1 : ℝ), F),
      (∀ (x : X) (a b : AddCircle (1 : ℝ)), g (x, a + b) = AddCircle.toCircle b • g (x, a)) ∧
        EqOn g f {p | p.1 ∈ X.boundary} := by
  obtain ⟨h, hh⟩ := c.exists_continuousMap_eqOn_of_contractibleSpace (f := fun x => f (x, 0))
    (hf.comp (Continuous.prodMk_left 0).continuousOn fun _ hx => hx)
  refine ⟨⟨fun p => AddCircle.toCircle p.2 • h p.1, by fun_prop⟩, fun x a b => ?_, ?_⟩
  · simp only [ContinuousMap.coe_mk, AddCircle.toCircle_add, mul_comm (AddCircle.toCircle a),
      mul_smul]
  · rintro ⟨x, a⟩ (hx : x ∈ X.boundary)
    simp only [ContinuousMap.coe_mk, hh hx]
    rw [← hfe x hx 0 a, zero_add]

end BoundaryCollar

end PLCell

end SymplecticGeometry

end
