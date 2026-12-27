/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Homotopy.HomotopyGroup
public import SymplecticGeometry.AlgebraicTopology.Singular.ModuleChains.Basic
public import TauCeti.AlgebraicTopology.Singular.Cubical.Triangulation.Chains
import SymplecticGeometry.AlgebraicTopology.Singular.ModuleChains.Basic
import TauCeti.AlgebraicTopology.Singular.Cubical.Prism

/-!
# The class of two singular cubes that agree on the boundary

Two singular cubes `c c' : SingularCube Y (n + 1)` that agree on the boundary
`Cube.boundary (Fin (n + 1))` of the cube have the same faces
(`TauCeti.SingularCube.face_eq_face_of_eqOn_boundary`), so the difference of their ordered
triangulations `TauCeti.SingularCube.orderedChain`, with coefficients in any object, is killed
by the boundary map
(`TauCeti.SingularCube.orderedChain_sub_orderedChain_comp_d_of_eqOn_boundary`), by Tau Ceti's
`TauCeti.SingularCube.orderedChain_boundary`. With coefficients in a ring, the difference of the
two chains is then a cycle
(`TauCeti.SingularCube.d_orderedChain_sub_orderedChain_of_eqOn_boundary`). For two squares
(`n = 1`) this is the cycle of the sphere glued from the two discs along their common boundary.

* `TauCeti.SingularCube.pairCycle k c c' h`: that cycle with coefficients in a ring `k`, as an
  element of the kernel of the boundary map. It vanishes for two equal cubes, adds up along a
  middle cube, changes sign when the two cubes are exchanged
  (`TauCeti.SingularCube.pairCycle_swap`), and the chain map of `g : C(Y, Z)` sends it to the
  cycle of `(g ∘ c, g ∘ c')` (`TauCeti.SingularCube.singularChains_map_pairCycle`);
* `SymplecticGeometry.cubePairHomologyClass k c c' h`: its class in `H_{n+1}(Y; k)`, in the group
  of `AlgebraicTopology.singularHomologyFunctor`, given by the class
  map `SymplecticGeometry.singularKerHomologyClass` on which
  `ContinuousMap.Homotopy.cylinderHomologyClass` is built too
  (`SymplecticGeometry.cubePairHomologyClass_def`). It vanishes for two equal cubes, adds up along
  a middle cube (`SymplecticGeometry.cubePairHomologyClass_add_cubePairHomologyClass`), changes
  sign when the two cubes are exchanged (`SymplecticGeometry.cubePairHomologyClass_swap`), and two
  pairs have the same class exactly when their cycles differ by a boundary
  (`SymplecticGeometry.cubePairHomologyClass_eq_cubePairHomologyClass_iff`). A map
  `g : C(Y, Z)` sends the class of `(c, c')` to that of `(g ∘ c, g ∘ c')`
  (`SymplecticGeometry.singularHomologyMap_cubePairHomologyClass`).

**Homotopy invariance.** Let `K K' : SingularCube Y (n + 2)` be two families of cubes in their
first coordinate whose members `face 0 t K` and `face 0 t K'` agree on the boundary for every
`t`; the boundary values may move with `t`. Then the faces of `K` and `K'` in the other
coordinates agree, so in the boundary of `orderedChain K' - orderedChain K` only the faces at
`t = 0` and `t = 1` remain
(`TauCeti.SingularCube.orderedChain_sub_orderedChain_comp_d_of_eqOn_face_zero`, for any
coefficient object): the pairs of cubes at the two ends have the same class
(`SymplecticGeometry.cubePairHomologyClass_face_zero_zero_eq_face_zero_one`). The same holds for
two homotopies `F : c₀ ≃ c₁`, `F' : c₀' ≃ c₁'` whose members agree on the boundary at each time
(`SymplecticGeometry.cubePairHomologyClass_eq_of_homotopy`), read as the cubes
`TauCeti.SingularCube.prism F (ContinuousMap.id _)`.

The argument is that of `ContinuousMap.Homotopy.d_cylinderChain` and
`ContinuousMap.Homotopy.exists_d_eq_cylinderChain_of_face`
(`SymplecticGeometry/AlgebraicTopology/Singular/CylinderClass/Basic.lean`), which read Tau Ceti's
`TauCeti.SingularCube.orderedChain_boundary` in the same way.
-/

public section

noncomputable section

open CategoryTheory Limits TauCeti Set
open scoped unitInterval

universe w

namespace TauCeti.SingularCube

variable {X : Type*} [TopologicalSpace X] {n : ℕ}

/-- **Cubes that agree on the boundary have the same faces**: if `c` and `c'` agree on
`Cube.boundary (Fin (n + 1))`, then their faces at `0` and at `1` in each coordinate agree. -/
theorem face_eq_face_of_eqOn_boundary {c c' : SingularCube X (n + 1)}
    (h : EqOn c c' (Cube.boundary (Fin (n + 1)))) (i : Fin (n + 1)) {t : I}
    (ht : t = 0 ∨ t = 1) : face i t c = face i t c' :=
  ContinuousMap.ext fun x ↦ by
    rw [face_apply, face_apply]
    exact h ⟨i, by simpa using ht⟩

/-- If the members `face 0 t K` and `face 0 t K'` of two families of cubes agree on the boundary
for every `t`, then the faces of `K` and `K'` at `0` and at `1` in each of the other coordinates
agree. -/
theorem face_succ_eq_face_succ_of_eqOn_boundary {K K' : SingularCube X (n + 2)}
    (h : ∀ t, EqOn (face 0 t K) (face 0 t K') (Cube.boundary (Fin (n + 1))))
    (i : Fin (n + 1)) {e : I} (he : e = 0 ∨ e = 1) : face i.succ e K = face i.succ e K' :=
  ContinuousMap.ext fun x ↦ by
    have hx := h (x 0) (x := Fin.insertNth i e (Fin.tail x)) ⟨i, by simpa using he⟩
    rw [face_apply, face_apply, Fin.insertNth_zero'] at hx
    rw [face_apply, face_apply, ← Fin.cons_self_tail x, Fin.insertNth_succ_cons]
    exact hx


section Chains

variable {C : Type*} [Category C] [Preadditive C] {Y : TopCat.{w}} [HasCoproducts.{w} C]

/-- **Two cubes that agree on the boundary give a cycle**: if `c` and `c'` agree on
`Cube.boundary (Fin (n + 1))`, the boundary map kills the difference of their ordered
triangulations with coefficients in any object `M`. -/
theorem orderedChain_sub_orderedChain_comp_d_of_eqOn_boundary {c c' : SingularCube Y (n + 1)}
    (h : EqOn c c' (Cube.boundary (Fin (n + 1)))) (M : C) :
    (orderedChain c M - orderedChain c' M) ≫ ((TopCat.toSSet.obj Y).chainComplex M).d (n + 1) n =
      0 := by
  rw [Preadditive.sub_comp, orderedChain_boundary, orderedChain_boundary, sub_eq_zero]
  simp only [face_eq_face_of_eqOn_boundary h _ (Or.inl rfl),
    face_eq_face_of_eqOn_boundary h _ (Or.inr rfl)]

/-- If `c` and `c'` agree on `Cube.boundary (Fin (n + 1))`, the difference of their ordered
triangulations with coefficients in a ring `k` is a singular cycle. -/
theorem d_orderedChain_sub_orderedChain_of_eqOn_boundary {k : Type w} [Ring k]
    {c c' : SingularCube Y (n + 1)} (h : EqOn c c' (Cube.boundary (Fin (n + 1)))) :
    ((singularChains k).obj Y).d (n + 1) n ((orderedChain c (ModuleCat.of k k)).hom 1 -
      (orderedChain c' (ModuleCat.of k k)).hom 1) = 0 := by
  have h' := ConcreteCategory.congr_hom
    (orderedChain_sub_orderedChain_comp_d_of_eqOn_boundary h (ModuleCat.of k k)) (1 : k)
  simp only [ModuleCat.hom_comp, ModuleCat.hom_sub, LinearMap.comp_apply, LinearMap.sub_apply,
    ModuleCat.hom_zero, LinearMap.zero_apply] at h'
  -- `singularChains k` is the chain complex of `TopCat.toSSet` with coefficients `k`, by
  -- definition.
  exact h'

/-- **The boundary of the difference of two families of cubes that agree on the boundary at each
time**: if the members `face 0 t K` and `face 0 t K'` agree on the boundary for every `t`, then,
with coefficients in any object `M`, the boundary of `orderedChain K' M - orderedChain K M` is
`(orderedChain (face 0 0 K) M - orderedChain (face 0 0 K') M) -
(orderedChain (face 0 1 K) M - orderedChain (face 0 1 K') M)`. -/
theorem orderedChain_sub_orderedChain_comp_d_of_eqOn_face_zero {K K' : SingularCube Y (n + 2)}
    (h : ∀ t, EqOn (face 0 t K) (face 0 t K') (Cube.boundary (Fin (n + 1)))) (M : C) :
    (orderedChain K' M - orderedChain K M) ≫
        ((TopCat.toSSet.obj Y).chainComplex M).d (n + 2) (n + 1) =
      (orderedChain (face 0 0 K) M - orderedChain (face 0 0 K') M) -
        (orderedChain (face 0 1 K) M - orderedChain (face 0 1 K') M) := by
  rw [Preadditive.sub_comp, orderedChain_boundary, orderedChain_boundary, Fin.sum_univ_succ,
    Fin.sum_univ_succ (n := n + 1)]
  simp only [face_succ_eq_face_succ_of_eqOn_boundary h _ (Or.inl rfl),
    face_succ_eq_face_succ_of_eqOn_boundary h _ (Or.inr rfl), Fin.val_zero, pow_zero, one_smul]
  abel

end Chains

section Cycle

variable (k : Type w) [Ring k] {Y : TopCat.{w}}

/-- The cycle `orderedChain c - orderedChain c'` of two singular cubes that agree on the
boundary, with coefficients in a ring `k`, as an element of the kernel of the boundary map. -/
def pairCycle (c c' : SingularCube Y (n + 1)) (h : EqOn c c' (Cube.boundary (Fin (n + 1)))) :
    LinearMap.ker (((singularChains k).obj Y).d (n + 1) n).hom :=
  ⟨(orderedChain c (ModuleCat.of k k)).hom 1 - (orderedChain c' (ModuleCat.of k k)).hom 1,
    d_orderedChain_sub_orderedChain_of_eqOn_boundary h⟩

@[simp]
theorem coe_pairCycle (c c' : SingularCube Y (n + 1))
    (h : EqOn c c' (Cube.boundary (Fin (n + 1)))) :
    (pairCycle k c c' h : ((singularChains k).obj Y).X (n + 1)) =
      (orderedChain c (ModuleCat.of k k)).hom 1 - (orderedChain c' (ModuleCat.of k k)).hom 1 :=
  (rfl)

/-- The cycle of a cube and itself is zero. -/
@[simp]
theorem pairCycle_self (c : SingularCube Y (n + 1)) :
    pairCycle k c c (Set.eqOn_refl c _) = 0 :=
  Subtype.ext (sub_self _)

/-- The cycles of two pairs of cubes add up along the middle cube. -/
theorem pairCycle_add_pairCycle {c c' c'' : SingularCube Y (n + 1)}
    (h : EqOn c c' (Cube.boundary (Fin (n + 1))))
    (h' : EqOn c' c'' (Cube.boundary (Fin (n + 1)))) :
    pairCycle k c c' h + pairCycle k c' c'' h' = pairCycle k c c'' (h.trans h') :=
  Subtype.ext (by simp only [Submodule.coe_add, coe_pairCycle]; abel)

/-- Exchanging two cubes negates their cycle. -/
theorem pairCycle_swap {c c' : SingularCube Y (n + 1)}
    (h : EqOn c c' (Cube.boundary (Fin (n + 1)))) :
    pairCycle k c' c h.symm = -pairCycle k c c' h :=
  Subtype.ext (neg_sub _ _).symm

/-- **The cycle of two cubes is natural**: the chain map of a continuous map `g : C(Y, Z)` sends
the cycle of the pair `(c, c')` to the cycle of the pair `(g ∘ c, g ∘ c')`. -/
theorem singularChains_map_pairCycle {Z : TopCat.{w}} (g : C(Y, Z))
    {c c' : SingularCube Y (n + 1)} (h : EqOn c c' (Cube.boundary (Fin (n + 1)))) :
    ((singularChains k).map (TopCat.ofHom g)).f (n + 1) (pairCycle k c c' h) =
      pairCycle k (g.comp c) (g.comp c') (h.comp_left (g := g)) := by
  have hc := congrArg (fun φ ↦ φ.hom (1 : k))
    (orderedChain_naturality c (ModuleCat.of k k) (TopCat.ofHom g))
  have hc' := congrArg (fun φ ↦ φ.hom (1 : k))
    (orderedChain_naturality c' (ModuleCat.of k k) (TopCat.ofHom g))
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hc hc'
  rw [coe_pairCycle, coe_pairCycle]
  -- `singularChains k` is the chain complex of `TopCat.toSSet` with coefficients `k`, by
  -- definition.
  exact (map_sub _ _ _).trans (congrArg₂ (· - ·) hc hc')

end Cycle

end TauCeti.SingularCube

namespace SymplecticGeometry

variable (k : Type w) [Ring k] {Y : TopCat.{w}} {n : ℕ}

/-- The class in `H_{n+1}(Y; k)` of the cycle `orderedChain c - orderedChain c'` of two singular
cubes that agree on the boundary, in the group of `singularHomologyFunctor`. -/
def cubePairHomologyClass (c c' : SingularCube Y (n + 1))
    (h : EqOn c c' (Cube.boundary (Fin (n + 1)))) :
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} k) (n + 1)).obj
      (ModuleCat.of k k)).obj Y :=
  singularKerHomologyClass k Y n (SingularCube.pairCycle k c c' h)

/-- The class of two cubes is the class `SymplecticGeometry.singularKerHomologyClass` of their
cycle `TauCeti.SingularCube.pairCycle`. -/
theorem cubePairHomologyClass_def (c c' : SingularCube Y (n + 1))
    (h : EqOn c c' (Cube.boundary (Fin (n + 1)))) :
    cubePairHomologyClass k c c' h =
      singularKerHomologyClass k Y n (SingularCube.pairCycle k c c' h) :=
  (rfl)

@[simp]
theorem cubePairHomologyClass_self (c : SingularCube Y (n + 1)) :
    cubePairHomologyClass k c c (Set.eqOn_refl c _) = 0 := by
  rw [cubePairHomologyClass_def, SingularCube.pairCycle_self, map_zero]

/-- The classes of two pairs of cubes add up along the middle cube. -/
theorem cubePairHomologyClass_add_cubePairHomologyClass {c c' c'' : SingularCube Y (n + 1)}
    (h : EqOn c c' (Cube.boundary (Fin (n + 1))))
    (h' : EqOn c' c'' (Cube.boundary (Fin (n + 1)))) :
    cubePairHomologyClass k c c' h + cubePairHomologyClass k c' c'' h' =
      cubePairHomologyClass k c c'' (h.trans h') := by
  rw [cubePairHomologyClass_def, cubePairHomologyClass_def, cubePairHomologyClass_def, ← map_add,
    SingularCube.pairCycle_add_pairCycle]

/-- Exchanging two cubes negates their class. -/
theorem cubePairHomologyClass_swap {c c' : SingularCube Y (n + 1)}
    (h : EqOn c c' (Cube.boundary (Fin (n + 1)))) :
    cubePairHomologyClass k c' c h.symm = -cubePairHomologyClass k c c' h := by
  rw [cubePairHomologyClass_def, cubePairHomologyClass_def, SingularCube.pairCycle_swap, map_neg]

/-- **The class of two cubes is natural**: a continuous map `g : C(Y, Z)` sends the class of the
pair `(c, c')` to the class of the pair `(g ∘ c, g ∘ c')`. -/
theorem singularHomologyMap_cubePairHomologyClass {Z : TopCat.{w}} (g : C(Y, Z))
    {c c' : SingularCube Y (n + 1)} (h : EqOn c c' (Cube.boundary (Fin (n + 1)))) :
    (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} k) (n + 1)).obj
        (ModuleCat.of k k)).map (TopCat.ofHom g)).hom (cubePairHomologyClass k c c' h) =
      cubePairHomologyClass k (g.comp c) (g.comp c') (h.comp_left (g := g)) := by
  rw [cubePairHomologyClass_def, cubePairHomologyClass_def,
    singularHomologyFunctor_map_singularKerHomologyClass]
  exact congrArg _ (Subtype.ext (SingularCube.singularChains_map_pairCycle k g h))

/-- **Two pairs of cubes have the same class exactly when their cycles differ by a boundary**:
the class of `(c₀, c₀')` is that of `(c₁, c₁')` if and only if the difference of their cycles
`TauCeti.SingularCube.pairCycle` is the boundary of a singular `(n + 2)`-chain. -/
theorem cubePairHomologyClass_eq_cubePairHomologyClass_iff
    {c₀ c₀' c₁ c₁' : SingularCube Y (n + 1)} (h₀ : EqOn c₀ c₀' (Cube.boundary (Fin (n + 1))))
    (h₁ : EqOn c₁ c₁' (Cube.boundary (Fin (n + 1)))) :
    cubePairHomologyClass k c₀ c₀' h₀ = cubePairHomologyClass k c₁ c₁' h₁ ↔
      ∃ b : ((singularChains k).obj Y).X (n + 2),
        ((singularChains k).obj Y).d (n + 2) (n + 1) b =
          SingularCube.pairCycle k c₀ c₀' h₀ - SingularCube.pairCycle k c₁ c₁' h₁ := by
  rw [cubePairHomologyClass_def, cubePairHomologyClass_def,
    singularKerHomologyClass_eq_singularKerHomologyClass_iff]

/-- **The class of two cubes that agree on the boundary is invariant under homotopy**: if
`K K' : SingularCube Y (n + 2)` are families of cubes in their first coordinate whose members
`face 0 t K` and `face 0 t K'` agree on the boundary for every `t`, the boundary values moving
with `t`, then the pair of cubes at `t = 0` has the class of the pair at `t = 1`: the difference
of their chains is the boundary of `orderedChain K' - orderedChain K`. -/
theorem cubePairHomologyClass_face_zero_zero_eq_face_zero_one {K K' : SingularCube Y (n + 2)}
    (h : ∀ t, EqOn (SingularCube.face 0 t K) (SingularCube.face 0 t K')
      (Cube.boundary (Fin (n + 1)))) :
    cubePairHomologyClass k (SingularCube.face 0 0 K) (SingularCube.face 0 0 K') (h 0) =
      cubePairHomologyClass k (SingularCube.face 0 1 K) (SingularCube.face 0 1 K') (h 1) := by
  refine (cubePairHomologyClass_eq_cubePairHomologyClass_iff k _ _).2
    ⟨(SingularCube.orderedChain K' (ModuleCat.of k k)).hom 1 -
      (SingularCube.orderedChain K (ModuleCat.of k k)).hom 1, ?_⟩
  have h' := ConcreteCategory.congr_hom
    (SingularCube.orderedChain_sub_orderedChain_comp_d_of_eqOn_face_zero h (ModuleCat.of k k))
    (1 : k)
  simp only [ModuleCat.hom_comp, ModuleCat.hom_sub, LinearMap.comp_apply,
    LinearMap.sub_apply] at h'
  rw [SingularCube.coe_pairCycle, SingularCube.coe_pairCycle]
  -- `singularChains k` is the chain complex of `TopCat.toSSet` with coefficients `k`, by
  -- definition.
  exact h'

/-- **Homotopy invariance for two homotopies of cubes**: if `F` is a homotopy from `c₀` to `c₁`
and `F'` one from `c₀'` to `c₁'`, and the cubes `F (t, ·)` and `F' (t, ·)` agree on the boundary
for every `t`, then the class of `(c₀, c₀')` is that of `(c₁, c₁')`. -/
theorem cubePairHomologyClass_eq_of_homotopy {c₀ c₁ c₀' c₁' : SingularCube Y (n + 1)}
    (F : ContinuousMap.Homotopy c₀ c₁) (F' : ContinuousMap.Homotopy c₀' c₁')
    (h : ∀ t, EqOn (F.curry t) (F'.curry t) (Cube.boundary (Fin (n + 1)))) :
    cubePairHomologyClass k c₀ c₀' (fun y hy ↦ by simpa using h 0 hy) =
      cubePairHomologyClass k c₁ c₁' (fun y hy ↦ by simpa using h 1 hy) := by
  have hK (t : I) : EqOn (SingularCube.face 0 t (SingularCube.prism F (ContinuousMap.id _)))
      (SingularCube.face 0 t (SingularCube.prism F' (ContinuousMap.id _)))
      (Cube.boundary (Fin (n + 1))) := fun y hy ↦ by
    simpa [Fin.insertNth_zero'] using h t hy
  have := cubePairHomologyClass_face_zero_zero_eq_face_zero_one k hK
  simp only [SingularCube.face_zero_prism, SingularCube.face_one_prism,
    ContinuousMap.comp_id] at this
  exact this

end SymplecticGeometry

end
