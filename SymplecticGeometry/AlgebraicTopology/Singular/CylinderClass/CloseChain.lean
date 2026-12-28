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

Let `a 0, …, a k` and `g 0, …, g k` be two chains of loops, with classes of cylinders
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

The same holds when each `B r` is a class `Q r` between loops equal to `g r` and `g (r + 1)`,
read between those loops, and only the end loops of each `Q r` are assumed close to `a r` and
`a (r + 1)`: the connecting classes then go to the end loops of `Q r`.

## Main results

* `SymplecticGeometry.CylinderClass.coe_chain_vsub_cast_chain`: the difference of the
  concatenations along two close chains with the same end loops.
* `SymplecticGeometry.CylinderClass.coe_chain_vsub_cast_chain_cast`: the same, for a chain of
  classes read between equal loops, with the closeness assumed only at their end loops.
-/

public section

namespace SymplecticGeometry

namespace CylinderClass

variable {X : Type} [TopologicalSpace X]

/-- **The difference of the concatenations along two close chains.** Let `a` and `g` be chains of
`k + 1` loops with the same first and last loops, `C r` classes of cylinders from `a r` to
`a (r + 1)` and `B r` classes from `g r` to `g (r + 1)`, and suppose that the pairs
`(a j θ, g j θ)` lie in the domain `W` of an equiconnecting map `l`. Then the concatenation of the
classes `C r`, minus that of the classes `B r` read between the same end loops, is, in the second
homology of `X`, the sum over `r` of the differences between `C r` and `B r` conjugated by the
classes along the connecting paths from `a r` to `g r` and from `a (r + 1)` to `g (r + 1)`. -/
theorem coe_chain_vsub_cast_chain {W : Set (X × X)} {l : X × X → unitInterval → X}
    (h : TauCeti.IsEquiconnecting W l) {k : ℕ} (a g : Fin (k + 1) → C(AddCircle (1 : ℝ), X))
    (C : ∀ r : Fin k, CylinderClass (a r.castSucc) (a r.succ))
    (B : ∀ r : Fin k, CylinderClass (g r.castSucc) (g r.succ))
    (hW : ∀ j θ, (a j θ, g j θ) ∈ W) (h₀ : g 0 = a 0) (h₁ : g (Fin.last k) = a (Fin.last k)) :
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

/-- **The difference of the concatenations along a close chain of classes read between equal
loops.** Let `a` and `g` be chains of `k + 1` loops with the same first and last loops, `C r`
classes of cylinders from `a r` to `a (r + 1)`, and `Q r` classes from `p r` to `q r`, where
`p r = g r` and `q r = g (r + 1)`. Suppose that the pairs `(a r θ, p r θ)` and
`(a (r + 1) θ, q r θ)` lie in the domain `W` of an equiconnecting map `l`. Then the concatenation
of the classes `C r`, minus that of the classes `Q r` read between the loops `g r` and `g (r + 1)`
and then between the end loops of `a`, is, in the second homology of `X`, the sum over `r` of the
differences between `C r` and `Q r` conjugated by the classes along the connecting paths from
`a r` to `p r` and from `a (r + 1)` to `q r`. -/
theorem coe_chain_vsub_cast_chain_cast {W : Set (X × X)} {l : X × X → unitInterval → X}
    (h : TauCeti.IsEquiconnecting W l) {k : ℕ} (a g : Fin (k + 1) → C(AddCircle (1 : ℝ), X))
    (C : ∀ r : Fin k, CylinderClass (a r.castSucc) (a r.succ))
    {p q : Fin k → C(AddCircle (1 : ℝ), X)} (Q : ∀ r, CylinderClass (p r) (q r))
    (hp : ∀ r, p r = g r.castSucc) (hq : ∀ r, q r = g r.succ)
    (hap : ∀ r θ, (a r.castSucc θ, p r θ) ∈ W) (haq : ∀ r θ, (a r.succ θ, q r θ) ∈ W)
    (h₀ : g 0 = a 0) (h₁ : g (Fin.last k) = a (Fin.last k)) :
    (↑(chain a C -ᵥ (chain g fun r ↦ (Q r).cast (hp r) (hq r)).cast h₀ h₁ :
        torusClasses (ZerothHomotopy.mk (a 0))) :
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
        (ModuleCat.of ℤ ℤ)).obj (TopCat.of X)) =
      ∑ r, ↑(C r -ᵥ (ofEquiconnecting h _ _ (hap r)).trans
          ((Q r).trans (ofEquiconnecting h _ _ (haq r)).symm) :
        torusClasses (ZerothHomotopy.mk (a r.castSucc))) := by
  have hW : ∀ j θ, (a j θ, g j θ) ∈ W := by
    intro j θ
    induction j using Fin.lastCases with
    | last => exact h₁ ▸ h.diagonal_subset (Set.mem_diagonal _)
    | cast r => exact hp r ▸ hap r θ
  rw [coe_chain_vsub_cast_chain h a g _ _ hW]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [ofEquiconnecting_trans_cast_trans_symm h (hp r) (hq r) _ (hap r) _ (haq r)]

end CylinderClass

end SymplecticGeometry

end
