/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.CylinderClass.Close
public import SymplecticGeometry.AlgebraicTopology.Singular.CylinderClass.Trans

/-!
# Comparing two chains of classes of cylinders whose loops are close

Let `a 0, …, a (L + 1)` and `g 0, …, g (L + 1)` be two chains of loops, with classes of cylinders
`C r` from `a r` to `a (r + 1)` and `B r` from `g r` to `g (r + 1)`, and suppose that each pair
`(a j θ, g j θ)` lies in the domain `W` of an equiconnecting map `l` (Tau Ceti's
`TauCeti.IsEquiconnecting`). If the two chains have the same end loops, then the difference of
their concatenations, in the second homology of the space, is the sum over `r` of the differences
between `C r` and `B r` conjugated by the classes
`SymplecticGeometry.CylinderClass.ofEquiconnecting` along the connecting paths at the loops
`j = r` and `j = r + 1`: the connecting classes at the inner loops cancel
(`SymplecticGeometry.CylinderClass.chain_trans_trans_symm`), those at the two ends are trivial
(`SymplecticGeometry.CylinderClass.ofEquiconnecting_self`), and the differences add up along the
chain (`SymplecticGeometry.CylinderClass.coe_chain_vsub_chain`).

## Main results

* `SymplecticGeometry.CylinderClass.coe_chain_vsub_cast_chain`: the difference of the
  concatenations along two close chains with the same end loops.
-/

public section

namespace SymplecticGeometry

namespace CylinderClass

variable {X : Type} [TopologicalSpace X]

/-- **The difference of the concatenations along two close chains.** Let `a` and `g` be chains of
`L + 2` loops with the same first and last loops, `C r` classes of cylinders from `a r` to
`a (r + 1)` and `B r` classes from `g r` to `g (r + 1)`, and suppose that the pairs
`(a j θ, g j θ)` lie in the domain `W` of an equiconnecting map `l`. Then the concatenation of the
classes `C r`, minus that of the classes `B r` read between the same end loops, is, in the second
homology of `X`, the sum over `r` of the differences between `C r` and `B r` conjugated by the
classes along the connecting paths from `a r` to `g r` and from `a (r + 1)` to `g (r + 1)`. -/
theorem coe_chain_vsub_cast_chain {W : Set (X × X)} {l : X × X → unitInterval → X}
    (h : TauCeti.IsEquiconnecting W l) {L : ℕ} (a g : Fin (L + 2) → C(AddCircle (1 : ℝ), X))
    (C : ∀ r : Fin (L + 1), CylinderClass (a r.castSucc) (a r.succ))
    (B : ∀ r : Fin (L + 1), CylinderClass (g r.castSucc) (g r.succ))
    (hW : ∀ j θ, (a j θ, g j θ) ∈ W) (h₀ : g 0 = a 0) (h₁ : g (Fin.last (L + 1)) = a (Fin.last _)) :
    (↑(chain a C -ᵥ (chain g B).cast h₀ h₁ : torusClasses (ZerothHomotopy.mk (a 0))) :
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
        (ModuleCat.of ℤ ℤ)).obj (TopCat.of X)) =
      ∑ r, ↑(C r -ᵥ (ofEquiconnecting h _ _ (hW r.castSucc)).trans
          ((B r).trans (ofEquiconnecting h _ _ (hW r.succ)).symm) :
        torusClasses (ZerothHomotopy.mk (a r.castSucc))) := by
  have hg₀ : ∀ θ, (g 0 θ, g 0 θ) ∈ W := fun θ ↦ by simpa only [← h₀] using hW 0 θ
  have hg₁ : ∀ θ, (g (Fin.last _) θ, g (Fin.last _) θ) ∈ W := fun θ ↦ by
    simpa only [← h₁] using hW (Fin.last _) θ
  have hends : (chain g B).cast h₀ h₁ = (ofEquiconnecting h _ _ (hW 0)).trans
      ((chain g B).trans (ofEquiconnecting h _ _ (hW (Fin.last _))).symm) := by
    rw [← cast_ofEquiconnecting_trans_trans_symm h h₀ h₁ _ hg₀ (hW 0) hg₁ (hW _),
      ofEquiconnecting_self, ofEquiconnecting_self, refl_trans, symm_refl, trans_refl]
  rw [hends, ← chain_trans_trans_symm g a B fun j ↦ ofEquiconnecting h _ _ (hW j),
    coe_chain_vsub_chain]

end CylinderClass

end SymplecticGeometry

end
