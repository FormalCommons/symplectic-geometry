/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.GenusZeroChart.Fibre
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.NodeChart.Family

/-!
# Node charts at the nodes of the fibres of the genus-zero family

Over a point `b₀ : GenusZeroBase r`, the fibre of the universal curve `genusZeroNodalCurveFamily r`
is the glued curve of the stable tree `genusZeroTree b₀` (`genusZeroFibreHomeomorph b₀`). This file
gives node charts at its nodes, in the form that the gluing condition of a curve chart
(`CurveChart.IsGluingChart`) asks for. That the images of the nodes of the flags are the nodes of
the fibre, each once, holds for every curve chart (`CurveChart.bijOn_fibreHomeomorph_nodeOfFlag`).

At the node of a flag `f`, the universal curve over `Moduli (Fin 2 ⊕ Fin r)` has a node chart
made of the node coordinates of `f`, whose gluing parameter is `ε⁻²` times the value in `ℂ` of the
cross ratio of the base point at the quadruple `coordQuad (.node _ f)`
(`TreeCurve.exists_isNodeChart_fiberHomeomorph_nodeOfFlag`). Moving the family to the model
`CurveChartModel 0 2 r` keeps it a node chart (`NodalCurveFamily.isNodeChart_remodel`), with the
gluing parameter read on `GenusZeroBase r`.

## Main result

* `SymplecticGeometry.exists_isNodeChart_genusZeroFibreHomeomorph_nodeOfFlag`: a node chart of
  `genusZeroNodalCurveFamily r` at the node of each flag `f`, whose gluing parameter is a positive
  constant times the cross ratio at `coordQuad (.node _ f)`.

## References

* [J. W. Robbin, D. A. Salamon, *A construction of the Deligne–Mumford orbifold*,
  J. Eur. Math. Soc. 8 (2006)][RobbinSalamon2006], §4.
-/

public section

noncomputable section

open scoped Manifold

namespace SymplecticGeometry

open TauCeti TauCeti.NodalGluing StableCurve OnePoint
open scoped Moduli

variable {r : ℕ} [hr : Fact (3 ≤ Fintype.card (Fin 2 ⊕ Fin r))]

/-- **Node charts at the nodes of the fibre.** For `b₀ : GenusZeroBase r` and a flag `f` of the
tree `genusZeroTree b₀`, there are `ε > 0`, open sets `U` and `V` and a node chart `φ` of
`genusZeroNodalCurveFamily r` at the image of the node of `f` under `genusZeroFibreHomeomorph b₀`,
over `V`, whose gluing parameter at `b` is `ε⁻²` times the value in `ℂ` of the cross ratio, at the
quadruple of labels `coordQuad (.node _ f)` of the tree, of the point of `Moduli (Fin 2 ⊕ Fin r)`
that `b` stands for. -/
theorem exists_isNodeChart_genusZeroFibreHomeomorph_nodeOfFlag (b₀ : GenusZeroBase r)
    (f : (genusZeroTree b₀).Flag) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ (U : Set (Moduli (Option (Fin 2 ⊕ Fin r)))) (V : Set (GenusZeroBase r))
      (φ : Moduli (Option (Fin 2 ⊕ Fin r)) → GenusZeroBase r × ℂ × ℂ),
      IsNodeChart 𝓘(ℝ, CurveChartModel 0 2 r) (genusZeroNodalCurveFamily r).proj
        (genusZeroNodalCurveFamily r).incl (genusZeroNodalCurveFamily r).verticalStructure
        (genusZeroFibreHomeomorph b₀ (nodeOfFlag (genusZeroTree b₀).data f)) U V
        (fun b ↦ ((ε : ℂ) ^ 2)⁻¹ *
          affineChart (((remodelHomeomorph (genusZeroBaseModelDiffeomorph r)
              (Moduli (Fin 2 ⊕ Fin r))).symm b : (Fin 4 ↪ Fin 2 ⊕ Fin r) → OnePoint ℂ)
            (((genusZeroTree b₀).chartLabels (isStable_genusZeroTree b₀)).coordQuad
              (.node _ f)))) φ := by
  obtain ⟨ε, hε, U, V, hφ, -⟩ :=
    TreeCurve.exists_isNodeChart_fiberHomeomorph_nodeOfFlag (isStable_genusZeroTree b₀) f
  have h := (nodalCurveFamily (Fin 2 ⊕ Fin r)).isNodeChart_remodel
    (genusZeroBaseModelDiffeomorph r) (genusZeroSmoothLocusModelDiffeomorph r)
    (isNodeChart_nodalCurveFamily_iff.2 hφ)
  rw [← genusZeroNodalCurveFamily_def, ← coe_genusZeroFibreHomeomorph] at h
  exact ⟨ε, hε, U, _, _, h⟩

end SymplecticGeometry

end
