/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.GenusZeroChart.Fibre
public import SymplecticGeometry.Geometry.Symplectic.StableMap.GenusZeroChart.Relabel
import SymplecticGeometry.Algebra.Group.End
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.AuxiliaryMarks

/-!
# The arrows between the tree fibres over `GenusZeroBase r`

Over a point `b` of `GenusZeroBase r` lies the curve of the stable tree `genusZeroTree b`
(`GenusZeroChart/Fibre.lean`), and `Equiv.Perm (Fin r)` acts on `GenusZeroBase r` and on the
universal curve by relabelling the auxiliary marks (`GenusZeroChart/Relabel.lean`). A chart of
stable curves (`SymplecticGeometry.CurveChart`) asks, for each `γ` and `b`, for an arrow
`fibreIso γ b` from the curve over `b` to the curve over `γ • b`, with three properties: the
action of `γ` on the total space is that arrow on the fibres, two fibres have an arrow between
them exactly when their points lie in one orbit, and the stabilizer of `b` maps bijectively onto
the automorphisms of the curve over `b`. This file gives these for the genus-zero family.

Everything comes from what is known of the arrows between the curves of stable trees
(`StableMap/TreeCurve.lean`): an arrow with permutation `γ` from the curve of `C` to that of
`C'` exists exactly when `C` with its auxiliary labels relabelled by `γ` has the point of `C'`
in `Moduli (Fin 2 ⊕ Fin r)` (`TreeCurve.exists_perm_eq_iff_toModuli_eq`), that relabelled point
is `γ` acting on the point of `C` (`TreeCurve.toModuli_reindex_sumCongr`), and the arrow is
determined by its permutation (`TreeCurve.hom_ext_of_perm_eq`). So `genusZeroFibreIso γ b` is
the arrow with permutation `γ`, and every arrow `e` from the curve over `b` to the curve over
`b'` has `e.perm • b = b'` (`perm_smul_eq_of_genusZeroTree_hom`).

## Main definitions

* `SymplecticGeometry.genusZeroFibreIso γ b`: the arrow with permutation `γ` from the curve of
  `genusZeroTree b` to the curve of `genusZeroTree (γ • b)`.

## Main results

* `SymplecticGeometry.perm_genusZeroFibreIso`: its permutation is `γ`.
* `SymplecticGeometry.smul_genusZeroFibreHomeomorph`: the relabelling by `γ` of the universal
  curve sends the fibre over `b` to the fibre over `γ • b` through `genusZeroFibreIso γ b`.
* `SymplecticGeometry.nonempty_genusZeroTree_hom_iff`: there is an arrow from the curve over `b`
  to the curve over `b'` exactly when `b'` is in the orbit of `b`.
* `SymplecticGeometry.bijective_genusZeroFibreIso`: the arrows `genusZeroFibreIso γ b` for `γ`
  in the stabilizer of `b` are the automorphisms of the curve over `b`, each once.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix D.
* [J. W. Robbin, D. A. Salamon, *A construction of the Deligne–Mumford orbifold*,
  J. Eur. Math. Soc. 8 (2006)][RobbinSalamon2006], §4.
-/

public section

noncomputable section

open scoped Manifold ContDiff

namespace SymplecticGeometry

open CategoryTheory TauCeti TauCeti.NodalGluing StableCurve

variable {r : ℕ}

/-- **An arrow between tree fibres moves the base point by its permutation.** If `e` is an arrow
from the curve of `genusZeroTree b` to the curve of `genusZeroTree b'`, then its permutation of
the auxiliary marks sends `b` to `b'`. -/
theorem perm_smul_eq_of_genusZeroTree_hom {b b' : GenusZeroBase r}
    (e : (genusZeroTree b).toAuxiliaryMarkedCurve ⟶ (genusZeroTree b').toAuxiliaryMarkedCurve) :
    e.perm • b = b' := by
  have h := (TreeCurve.exists_perm_eq_iff_toModuli_eq (isStable_genusZeroTree b)
    (isStable_genusZeroTree b')).1 ⟨e, rfl⟩
  rw [TreeCurve.toModuli_reindex_sumCongr (isStable_genusZeroTree b), toModuli_genusZeroTree,
    toModuli_genusZeroTree, ← genusZeroBaseHomeomorph_symm_smul] at h
  exact (genusZeroBaseHomeomorph r).symm.injective h

/-- There is an arrow with permutation `γ` from the curve of `genusZeroTree b` to the curve of
`genusZeroTree (γ • b)`. -/
theorem exists_genusZeroTree_hom_perm_eq (γ : Equiv.Perm (Fin r)) (b : GenusZeroBase r) :
    ∃ e : (genusZeroTree b).toAuxiliaryMarkedCurve ⟶
        (genusZeroTree (γ • b)).toAuxiliaryMarkedCurve, e.perm = γ := by
  rw [TreeCurve.exists_perm_eq_iff_toModuli_eq (isStable_genusZeroTree b)
    (isStable_genusZeroTree _), TreeCurve.toModuli_reindex_sumCongr (isStable_genusZeroTree b),
    toModuli_genusZeroTree, toModuli_genusZeroTree, genusZeroBaseHomeomorph_symm_smul]

/-- **The arrow of a relabelling between tree fibres.** For a permutation `γ` of the auxiliary
labels and `b : GenusZeroBase r`, the arrow from the curve of `genusZeroTree b` to the curve of
`genusZeroTree (γ • b)` whose permutation of the auxiliary marks is `γ`. It is the only one
(`TreeCurve.hom_ext_of_perm_eq`). -/
def genusZeroFibreIso (γ : Equiv.Perm (Fin r)) (b : GenusZeroBase r) :
    (genusZeroTree b).toAuxiliaryMarkedCurve ⟶ (genusZeroTree (γ • b)).toAuxiliaryMarkedCurve :=
  (exists_genusZeroTree_hom_perm_eq γ b).choose

/-- The arrow `genusZeroFibreIso γ b` permutes the auxiliary marks by `γ`. -/
@[simp]
theorem perm_genusZeroFibreIso (γ : Equiv.Perm (Fin r)) (b : GenusZeroBase r) :
    (genusZeroFibreIso γ b).perm = γ :=
  (exists_genusZeroTree_hom_perm_eq γ b).choose_spec

/-- **Arrows between tree fibres lie over orbits.** There is an arrow from the curve of
`genusZeroTree b` to the curve of `genusZeroTree b'` exactly when some permutation of the
auxiliary labels sends `b` to `b'`. -/
theorem nonempty_genusZeroTree_hom_iff (b b' : GenusZeroBase r) :
    Nonempty ((genusZeroTree b).toAuxiliaryMarkedCurve ⟶
        (genusZeroTree b').toAuxiliaryMarkedCurve) ↔
      ∃ γ : Equiv.Perm (Fin r), γ • b = b' := by
  refine ⟨fun ⟨e⟩ ↦ ⟨e.perm, perm_smul_eq_of_genusZeroTree_hom e⟩, ?_⟩
  rintro ⟨γ, rfl⟩
  exact ⟨genusZeroFibreIso γ b⟩

/-- **The stabilizer of `b` is the automorphism group of the tree fibre over `b`.** The map that
sends `γ` in the stabilizer of `b` to `genusZeroFibreIso γ b`, followed by the transport along
`γ • b = b` and read as an automorphism of the curve of `genusZeroTree b`, is bijective. -/
theorem bijective_genusZeroFibreIso (b : GenusZeroBase r) :
    Function.Bijective fun γ : MulAction.stabilizer (Equiv.Perm (Fin r)) b ↦
      (genusZeroFibreIso γ b ≫ eqToHom (congrArg (fun b ↦ (genusZeroTree b).toAuxiliaryMarkedCurve)
          (MulAction.mem_stabilizer_iff.mp γ.property)) :
        AuxiliaryAut 𝓘(ℂ) ∞ (genusZeroTree b).toAuxiliaryMarkedCurve.marking) := by
  refine ⟨fun γ δ h ↦ Subtype.ext ?_, fun e ↦ ?_⟩
  · simpa [AuxiliaryMarkedCurve.comp_def] using congrArg AuxiliaryIso.perm h
  · refine ⟨⟨e.perm, perm_smul_eq_of_genusZeroTree_hom (e : _ ⟶ _)⟩, ?_⟩
    exact TreeCurve.hom_ext_of_perm_eq (isStable_genusZeroTree b)
      (by simp [AuxiliaryMarkedCurve.comp_def])

variable [Fact (3 ≤ Fintype.card (Fin 2 ⊕ Fin r))]

/-- **The relabelling acts on the tree fibres by the arrows `genusZeroFibreIso`.** Relabelling by
`γ` the image in `Moduli (Option (Fin 2 ⊕ Fin r))` of a point `z` of the glued curve of
`genusZeroTree b` gives the image of the point that `genusZeroFibreIso γ b` sends `z` to, in the
fibre over `γ • b`. -/
theorem smul_genusZeroFibreHomeomorph (γ : Equiv.Perm (Fin r)) (b : GenusZeroBase r)
    (z : GluedCurve (genusZeroTree b).toAuxiliaryMarkedCurve.data) :
    γ • (genusZeroFibreHomeomorph b z : Moduli (Option (Fin 2 ⊕ Fin r))) =
      genusZeroFibreHomeomorph (γ • b) ((genusZeroFibreIso γ b).toIso.gluedCurveHomeomorph z) := by
  rw [coe_genusZeroFibreHomeomorph, coe_genusZeroFibreHomeomorph,
    TreeCurve.coe_fiberHomeomorph_gluedCurveHomeomorph_toIso _ (isStable_genusZeroTree b),
    perm_genusZeroFibreIso, TreeCurve.coe_fiberHomeomorph_reindex_sumCongr]

end SymplecticGeometry

end
