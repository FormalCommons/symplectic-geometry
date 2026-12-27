/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Homotopy.HomotopyGroup
public import TauCeti.Algebra.Homology.ModuleCat.Basic
public import TauCeti.AlgebraicTopology.Singular.Cubical.Triangulation.Chains
import SymplecticGeometry.AlgebraicTopology.Singular.ModuleChains.Basic
import TauCeti.AlgebraicTopology.Singular.Cubical.Prism

/-!
# The class of two singular cubes that agree on the boundary

Two singular cubes `c c' : SingularCube X (n + 1)` that agree on the boundary
`Cube.boundary (Fin (n + 1))` of the cube have the same faces
(`TauCeti.SingularCube.face_eq_face_of_eqOn_boundary`), so the difference of their ordered
triangulations `TauCeti.SingularCube.orderedChain`, with coefficients in any object, is killed
by the boundary map
(`TauCeti.SingularCube.orderedChain_sub_orderedChain_comp_d_of_eqOn_boundary`), by Tau Ceti's
`TauCeti.SingularCube.orderedChain_boundary`. With coefficients in a ring, the difference of the
two chains is then a cycle
(`TauCeti.SingularCube.d_orderedChain_sub_orderedChain_of_eqOn_boundary`). For two squares
(`n = 1`) this is the cycle of the sphere glued from the two discs along their common boundary.

* `SymplecticGeometry.cubePairCycle c c' h`: that cycle with integral coefficients, as an
  element of the kernel of the boundary map;
* `SymplecticGeometry.cubePairHomologyClass c c' h`: its class in `H_{n+1}(X; ℤ)`, in the group of
  `AlgebraicTopology.singularHomologyFunctor`, moved there from the group
  `((singularChains ℤ).obj (TopCat.of X)).homology (n + 1)` of Tau Ceti's kernel classes as
  `ContinuousMap.Homotopy.cylinderHomologyClass` is
  (`SymplecticGeometry.cubePairHomologyClass_def`). It vanishes for two equal cubes, adds up along
  a middle cube (`SymplecticGeometry.cubePairHomologyClass_add_cubePairHomologyClass`), changes
  sign when the two cubes are exchanged (`SymplecticGeometry.cubePairHomologyClass_swap`), and two
  pairs have the same class exactly when the differences of their chains differ by a boundary
  (`SymplecticGeometry.cubePairHomologyClass_eq_cubePairHomologyClass_iff`). A map
  `g : C(X, Y)` sends the class of `(c, c')` to that of `(g ∘ c, g ∘ c')`
  (`SymplecticGeometry.singularHomologyMap_cubePairHomologyClass`).

**Homotopy invariance.** Let `K K' : SingularCube X (n + 2)` be two families of cubes in their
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
`TauCeti.SingularCube.orderedChain_boundary` in the same way, and the class is defined as
`ContinuousMap.Homotopy.cylinderHomologyClass` is there.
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

end TauCeti.SingularCube

namespace SymplecticGeometry

variable {X : Type} [TopologicalSpace X] {n : ℕ}

/-- The cycle `orderedChain c - orderedChain c'` of two singular cubes that agree on the
boundary, with integral coefficients, as an element of the kernel of the boundary map. -/
def cubePairCycle (c c' : SingularCube X (n + 1)) (h : EqOn c c' (Cube.boundary (Fin (n + 1)))) :
    LinearMap.ker (((singularChains ℤ).obj (TopCat.of X)).d (n + 1) n).hom :=
  ⟨(SingularCube.orderedChain (X := TopCat.of X) c (ModuleCat.of ℤ ℤ)).hom 1 -
      (SingularCube.orderedChain (X := TopCat.of X) c' (ModuleCat.of ℤ ℤ)).hom 1,
    SingularCube.d_orderedChain_sub_orderedChain_of_eqOn_boundary (Y := TopCat.of X) h⟩

@[simp]
theorem coe_cubePairCycle (c c' : SingularCube X (n + 1))
    (h : EqOn c c' (Cube.boundary (Fin (n + 1)))) :
    (cubePairCycle c c' h : ((singularChains ℤ).obj (TopCat.of X)).X (n + 1)) =
      (SingularCube.orderedChain (X := TopCat.of X) c (ModuleCat.of ℤ ℤ)).hom 1 -
        (SingularCube.orderedChain (X := TopCat.of X) c' (ModuleCat.of ℤ ℤ)).hom 1 :=
  (rfl)

/-- The cycle of a cube and itself is zero. -/
@[simp]
theorem cubePairCycle_self (c : SingularCube X (n + 1)) :
    cubePairCycle c c (Set.eqOn_refl c _) = 0 :=
  Subtype.ext (sub_self _)

/-- The cycles of two pairs of cubes add up along the middle cube. -/
theorem cubePairCycle_add_cubePairCycle {c c' c'' : SingularCube X (n + 1)}
    (h : EqOn c c' (Cube.boundary (Fin (n + 1))))
    (h' : EqOn c' c'' (Cube.boundary (Fin (n + 1)))) :
    cubePairCycle c c' h + cubePairCycle c' c'' h' = cubePairCycle c c'' (h.trans h') :=
  Subtype.ext (by simp only [Submodule.coe_add, coe_cubePairCycle]; abel)

/-- The class in `H_{n+1}(X; ℤ)` of the cycle `orderedChain c - orderedChain c'` of two singular
cubes that agree on the boundary, in the group of `singularHomologyFunctor`. -/
def cubePairHomologyClass (c c' : SingularCube X (n + 1))
    (h : EqOn c c' (Cube.boundary (Fin (n + 1)))) :
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) (n + 1)).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of X) :=
  (eqToHom (singularHomologyFunctor_obj_obj ℤ (TopCat.of X) (n + 1)).symm).hom
    (((singularChains ℤ).obj (TopCat.of X)).moduleCatKerHomologyClass (by simp)
      (cubePairCycle c c' h))

/-- The class of two cubes is the kernel class of their cycle in
`((singularChains ℤ).obj (TopCat.of X)).homology (n + 1)`, moved into the group of
`singularHomologyFunctor` by the morphism `eqToHom` of the equation between the two groups. -/
theorem cubePairHomologyClass_def (c c' : SingularCube X (n + 1))
    (h : EqOn c c' (Cube.boundary (Fin (n + 1)))) :
    cubePairHomologyClass c c' h =
      (eqToHom (singularHomologyFunctor_obj_obj ℤ (TopCat.of X) (n + 1)).symm).hom
        (((singularChains ℤ).obj (TopCat.of X)).moduleCatKerHomologyClass (by simp)
          (cubePairCycle c c' h)) :=
  (rfl)

@[simp]
theorem cubePairHomologyClass_self (c : SingularCube X (n + 1)) :
    cubePairHomologyClass c c (Set.eqOn_refl c _) = 0 := by
  rw [cubePairHomologyClass_def, cubePairCycle_self, map_zero, map_zero]

/-- The classes of two pairs of cubes add up along the middle cube. -/
theorem cubePairHomologyClass_add_cubePairHomologyClass {c c' c'' : SingularCube X (n + 1)}
    (h : EqOn c c' (Cube.boundary (Fin (n + 1))))
    (h' : EqOn c' c'' (Cube.boundary (Fin (n + 1)))) :
    cubePairHomologyClass c c' h + cubePairHomologyClass c' c'' h' =
      cubePairHomologyClass c c'' (h.trans h') := by
  rw [cubePairHomologyClass_def, cubePairHomologyClass_def, cubePairHomologyClass_def, ← map_add,
    ← map_add, cubePairCycle_add_cubePairCycle]

/-- Exchanging two cubes negates their class. -/
theorem cubePairHomologyClass_swap {c c' : SingularCube X (n + 1)}
    (h : EqOn c c' (Cube.boundary (Fin (n + 1)))) :
    cubePairHomologyClass c' c h.symm = -cubePairHomologyClass c c' h := by
  rw [eq_neg_iff_add_eq_zero, cubePairHomologyClass_add_cubePairHomologyClass]
  exact cubePairHomologyClass_self c'

/-- **The class of two cubes is natural**: a continuous map `g : C(X, Y)` sends the class of the
pair `(c, c')` to the class of the pair `(g ∘ c, g ∘ c')`. -/
theorem singularHomologyMap_cubePairHomologyClass {Y : Type} [TopologicalSpace Y] (g : C(X, Y))
    {c c' : SingularCube X (n + 1)} (h : EqOn c c' (Cube.boundary (Fin (n + 1)))) :
    (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) (n + 1)).obj
        (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom g)).hom (cubePairHomologyClass c c' h) =
      cubePairHomologyClass (g.comp c) (g.comp c') (h.comp_left (g := g)) := by
  rw [cubePairHomologyClass_def, cubePairHomologyClass_def,
    eqToHom_singularHomologyFunctor_obj_obj_symm_apply,
    ContinuousMap.singularHomologyFunctor_map_hom_apply,
    HomologicalComplex.homologyMap_moduleCatKerHomologyClass]
  congr 2
  refine Subtype.ext ?_
  have hc := congrArg (fun φ ↦ φ.hom (1 : ℤ)) (SingularCube.orderedChain_naturality
    (X := TopCat.of X) c (ModuleCat.of ℤ ℤ) (TopCat.ofHom g))
  have hc' := congrArg (fun φ ↦ φ.hom (1 : ℤ)) (SingularCube.orderedChain_naturality
    (X := TopCat.of X) c' (ModuleCat.of ℤ ℤ) (TopCat.ofHom g))
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hc hc'
  simp only [coe_cubePairCycle]
  -- `singularChains ℤ` is the chain complex of `TopCat.toSSet` with coefficients `ℤ`, by
  -- definition.
  exact (map_sub _ _ _).trans (congrArg₂ (· - ·) hc hc')

/-- **Two pairs of cubes have the same class exactly when their chains differ by a boundary**:
the class of `(c₀, c₀')` is that of `(c₁, c₁')` if and only if
`(orderedChain c₀ - orderedChain c₀') - (orderedChain c₁ - orderedChain c₁')` is the boundary of
a singular `(n + 2)`-chain. -/
theorem cubePairHomologyClass_eq_cubePairHomologyClass_iff
    {c₀ c₀' c₁ c₁' : SingularCube X (n + 1)} (h₀ : EqOn c₀ c₀' (Cube.boundary (Fin (n + 1))))
    (h₁ : EqOn c₁ c₁' (Cube.boundary (Fin (n + 1)))) :
    cubePairHomologyClass c₀ c₀' h₀ = cubePairHomologyClass c₁ c₁' h₁ ↔
      ∃ b : ((singularChains ℤ).obj (TopCat.of X)).X (n + 2),
        ((singularChains ℤ).obj (TopCat.of X)).d (n + 2) (n + 1) b =
          ((SingularCube.orderedChain (X := TopCat.of X) c₀ (ModuleCat.of ℤ ℤ)).hom 1 -
            (SingularCube.orderedChain (X := TopCat.of X) c₀' (ModuleCat.of ℤ ℤ)).hom 1) -
          ((SingularCube.orderedChain (X := TopCat.of X) c₁ (ModuleCat.of ℤ ℤ)).hom 1 -
            (SingularCube.orderedChain (X := TopCat.of X) c₁' (ModuleCat.of ℤ ℤ)).hom 1) := by
  rw [← sub_eq_zero, cubePairHomologyClass_def, cubePairHomologyClass_def, ← map_sub, ← map_sub,
    map_eq_zero_iff _ ((ModuleCat.mono_iff_injective _).1 inferInstance),
    HomologicalComplex.moduleCatKerHomologyClass_apply,
    HomologicalComplex.moduleCat_homologyπ_eq_zero_iff_exists_d_eq _ (m := n + 2)
      (ChainComplex.prev ℕ (n + 1)),
    HomologicalComplex.iCycles_moduleCatCyclesMk]
  exact Iff.rfl

/-- **The class of two cubes that agree on the boundary is invariant under homotopy**: if
`K K' : SingularCube X (n + 2)` are families of cubes in their first coordinate whose members
`face 0 t K` and `face 0 t K'` agree on the boundary for every `t`, the boundary values moving
with `t`, then the pair of cubes at `t = 0` has the class of the pair at `t = 1`: the difference
of their chains is the boundary of `orderedChain K' - orderedChain K`. -/
theorem cubePairHomologyClass_face_zero_zero_eq_face_zero_one {K K' : SingularCube X (n + 2)}
    (h : ∀ t, EqOn (SingularCube.face 0 t K) (SingularCube.face 0 t K')
      (Cube.boundary (Fin (n + 1)))) :
    cubePairHomologyClass (SingularCube.face 0 0 K) (SingularCube.face 0 0 K') (h 0) =
      cubePairHomologyClass (SingularCube.face 0 1 K) (SingularCube.face 0 1 K') (h 1) := by
  refine (cubePairHomologyClass_eq_cubePairHomologyClass_iff _ _).2
    ⟨(SingularCube.orderedChain (X := TopCat.of X) K' (ModuleCat.of ℤ ℤ)).hom 1 -
      (SingularCube.orderedChain (X := TopCat.of X) K (ModuleCat.of ℤ ℤ)).hom 1, ?_⟩
  have h' := ConcreteCategory.congr_hom
    (SingularCube.orderedChain_sub_orderedChain_comp_d_of_eqOn_face_zero (Y := TopCat.of X) h
      (ModuleCat.of ℤ ℤ))
    (1 : ℤ)
  simp only [ModuleCat.hom_comp, ModuleCat.hom_sub, LinearMap.comp_apply,
    LinearMap.sub_apply] at h'
  -- `singularChains ℤ` is the chain complex of `TopCat.toSSet` with coefficients `ℤ`, by
  -- definition.
  exact h'

/-- **Homotopy invariance for two homotopies of cubes**: if `F` is a homotopy from `c₀` to `c₁`
and `F'` one from `c₀'` to `c₁'`, and the cubes `F (t, ·)` and `F' (t, ·)` agree on the boundary
for every `t`, then the class of `(c₀, c₀')` is that of `(c₁, c₁')`. -/
theorem cubePairHomologyClass_eq_of_homotopy {c₀ c₁ c₀' c₁' : SingularCube X (n + 1)}
    (F : ContinuousMap.Homotopy c₀ c₁) (F' : ContinuousMap.Homotopy c₀' c₁')
    (h : ∀ t, EqOn (F.curry t) (F'.curry t) (Cube.boundary (Fin (n + 1)))) :
    cubePairHomologyClass c₀ c₀' (fun y hy ↦ by simpa using h 0 hy) =
      cubePairHomologyClass c₁ c₁' (fun y hy ↦ by simpa using h 1 hy) := by
  have hK (t : I) : EqOn (SingularCube.face 0 t (SingularCube.prism F (ContinuousMap.id _)))
      (SingularCube.face 0 t (SingularCube.prism F' (ContinuousMap.id _)))
      (Cube.boundary (Fin (n + 1))) := fun y hy ↦ by
    simpa [Fin.insertNth_zero'] using h t hy
  have := cubePairHomologyClass_face_zero_zero_eq_face_zero_one hK
  simp only [SingularCube.face_zero_prism, SingularCube.face_one_prism,
    ContinuousMap.comp_id] at this
  exact this

end SymplecticGeometry

end
