/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.StdSimplex
public import SymplecticGeometry.Topology.FiberBundle.Principal.OrbitFiber
public import SymplecticGeometry.Topology.PL.Triangulation.Circle
import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.Simplex.CircleGluing
import SymplecticGeometry.Analysis.SpecialFunctions.Complex.Circle
import SymplecticGeometry.Topology.FiberBundle.Principal.Lift
import SymplecticGeometry.Topology.FiberBundle.SerreFibration

/-!
# Lifting a map from a simplex, given lifts on its proper faces up to PL shifts

Let `E` carry a jointly continuous action of `Circle` whose orbit projection `E → E ⧸ Circle` is
a principal `Circle`-bundle (`SymplecticGeometry.HasPrincipalOrbitBundle`), as the space of a
circle MF-set does, and let `f` be a continuous map from the standard `n`-simplex to `E ⧸ Circle`.
Suppose that on the face at each proper stratum `V` a continuous lift `g V` of `f` is given, and
that for `W ≤ V` the lift `g V` restricted to the face at `W` is `k • g W` for a
piecewise-linear `k` to the circle `AddCircle 1`, acting through `AddCircle.toCircle`. Then `f`
has a continuous lift `G` on the whole simplex whose restriction to the face at each proper
stratum `V` is a piecewise-linear shift of `g V`
(`SymplecticGeometry.CircleMFSet.exists_lift_simplex_smul_of_faces`). This is the inductive step
in the construction of the standard simplicial circle MF-set, in the proof of
[Pardon2016, Lemma 8.7.10]: the lift chosen at a singular simplex has piecewise-linear face
shifts to the lifts already chosen at its faces.

The proof reduces to circle-valued maps.

* `f` has a continuous lift `s` on the simplex, since the orbit projection is a Serre fibration
  and the simplex is contractible (`TauCeti.MapFiber.Atlas.exists_lift_stdSimplex`).
* Each `g V` is `θ V • s` for a continuous `θ V` to the circle, read through
  `AddCircle.homeomorphCircle` (`SymplecticGeometry.OrbitFiber.existsUnique_continuousMap_smul_eq`,
  the division map of the principal bundle). Since the action is free, the shifts between the
  `g V` are the differences of the `θ V`, which are therefore piecewise linear.
* Some continuous `Θ` on the simplex has `Θ - θ V` piecewise linear on the face at every proper
  stratum `V` (`SymplecticGeometry.PLCell.exists_continuousMap_addCircle_isPLMap_sub_simplex`),
  and `G = Θ • s` is the lift sought, with shift `Θ - θ V` to `g V`.

## Main results

* `SymplecticGeometry.CircleMFSet.exists_lift_simplex_smul_of_faces`: a lift on the simplex with
  piecewise-linear shifts to given lifts on the proper faces.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7, proof of
  Lemma 8.7.10
-/

public section

namespace SymplecticGeometry.CircleMFSet

open MulAction PLCell

universe u v

variable {E : Type v} [TopologicalSpace E] [MulAction Circle E] [ContinuousSMul Circle E]

/-- **Lifting over a simplex with PL shifts on its faces.** Let the orbit projection of `E` be a
principal `Circle`-bundle and `f` a continuous map from the standard `n`-simplex to `E ⧸ Circle`.
For each proper stratum `V`, let `g V` be a continuous lift of `f` on the face at `V`, such that
for `W ≤ V`, `g V` on the face at `W` is `k • g W` for some piecewise-linear `k` to the
triangulated circle, acting through `AddCircle.toCircle`. Then some continuous lift `G` of `f` on
the simplex is, on the face at each proper stratum `V`, `k • g V` for some piecewise-linear
`k`. -/
theorem exists_lift_simplex_smul_of_faces (hE : HasPrincipalOrbitBundle Circle E) {n : ℕ}
    (f : C(simplex.{u} n, orbitRel.Quotient Circle E))
    (g : ∀ V : (simplex.{u} n).Idx, V ≠ ⊤ → (simplex.{u} n).face V → E)
    (hg : ∀ V hV, Continuous (g V hV))
    (hgf : ∀ V hV x, (Quotient.mk _ (g V hV x) : orbitRel.Quotient Circle E) = f x.val)
    (hshift : ∀ V W (hWV : W ≤ V) (hV : V ≠ ⊤),
      ∃ k : (simplex.{u} n).face W → AddCircle (1 : ℝ),
        ((simplex.{u} n).face W).triangulation.IsPLMap OrderedTriangulation.addCircle k ∧
          ∀ x, (k x).toCircle • g W (ne_top_of_le_ne_top hV hWV) x =
            g V hV ⟨x.val, x.property.trans hWV⟩) :
    ∃ G : C(simplex.{u} n, E), (∀ x, (Quotient.mk _ (G x) : orbitRel.Quotient Circle E) = f x) ∧
      ∀ V (hV : V ≠ ⊤), ∃ k : (simplex.{u} n).face V → AddCircle (1 : ℝ),
        ((simplex.{u} n).face V).triangulation.IsPLMap OrderedTriangulation.addCircle k ∧
          ∀ x, (k x).toCircle • g V hV x = G x.val := by
  classical
  obtain ⟨A, hA⟩ := hasPrincipalOrbitBundle_def.1 hE
  have := hE.isCancelSMul
  -- A lift `s` of `f` on the whole simplex.
  obtain ⟨s, hs⟩ := A.exists_lift_stdSimplex Quotient.mk_surjective f
  -- Each `g V` is `θ V • s`.
  have hθ (V : (simplex.{u} n).Idx) (hV : V ≠ ⊤) :
      ∃ θ : C((simplex.{u} n).face V, AddCircle (1 : ℝ)),
        ∀ x, (θ x).toCircle • s x.val = g V hV x :=
    have hgs : ∀ x : (simplex.{u} n).face V,
        (Quotient.mk _ (s x.val) : orbitRel.Quotient Circle E) = Quotient.mk _ (g V hV x) :=
      fun x ↦ (congrFun hs x.val).trans (hgf V hV x).symm
    let ⟨θ, hθ, _⟩ := OrbitFiber.existsUnique_continuousMap_smul_eq A hA
      (s.continuous.comp continuous_subtypeVal) (hg V hV) hgs
    ⟨⟨fun x ↦ (AddCircle.homeomorphCircle one_ne_zero).symm (θ x),
      (Homeomorph.continuous _).comp θ.continuous⟩, fun x ↦ by
      rw [ContinuousMap.coe_mk, ← AddCircle.homeomorphCircle_apply one_ne_zero,
        Homeomorph.apply_symm_apply]
      exact hθ x⟩
  choose θ hθ using hθ
  let θ' (V : (simplex.{u} n).Idx) : (simplex.{u} n).face V → AddCircle (1 : ℝ) :=
    if hV : V = ⊤ then 0 else θ V hV
  have hθ' (V : (simplex.{u} n).Idx) (hV : V ≠ ⊤) (x) : (θ' V x).toCircle • s x.val = g V hV x := by
    simp only [θ', hV, ↓reduceDIte, hθ]
  -- The differences of the `θ' V` are the shifts, hence piecewise linear.
  have hPL : ∀ V W (hWV : W ≤ V), V ≠ ⊤ →
      ((simplex.{u} n).face W).triangulation.IsPLMap OrderedTriangulation.addCircle
        fun x => θ' V ⟨x.val, x.property.trans hWV⟩ - θ' W x := by
    intro V W hWV hV
    obtain ⟨k, hk, hkg⟩ := hshift V W hWV hV
    convert hk using 1
    funext x
    refine sub_eq_of_eq_add ((AddCircle.toCircle_smul_left_inj one_ne_zero (x := s x.val)).1 ?_)
    rw [AddCircle.toCircle_add, mul_smul, hθ' W (ne_top_of_le_ne_top hV hWV), hkg]
    exact hθ' V hV _
  obtain ⟨Θ, hΘ⟩ := exists_continuousMap_addCircle_isPLMap_sub_simplex θ'
    (fun V hV ↦ by simpa only [θ', hV, ↓reduceDIte] using (θ V hV).continuous) hPL
  refine ⟨⟨fun x ↦ (Θ x).toCircle • s x,
    ((AddCircle.continuous_toCircle.comp Θ.continuous).smul s.continuous)⟩, fun x ↦ ?_,
    fun V hV ↦ ⟨_, hΘ V hV, fun x ↦ ?_⟩⟩
  · exact (Quotient.sound (orbitRel_apply.2 (mem_orbit _ _))).trans (congrFun hs x)
  · simp only [ContinuousMap.coe_mk, ← hθ' V hV, ← mul_smul, ← AddCircle.toCircle_add,
      sub_add_cancel]

end SymplecticGeometry.CircleMFSet

end
