/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Family.Pushforward
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Triangulation.ChainMap
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Triangulation.Cylinder.Generator
import SymplecticGeometry.AlgebraicTopology.ChainModel.Cylinder.CodimOne
import TauCeti.Algebra.Homology.Homotopy

/-!
# The cylinder homotopy of a family over the cylinder MF-set

Let `τ` be a triangulation of an MF-set `Y`, `a : τ.SimplexAssignment S`, `φ : F.HomAlong a G` a
map of families along `a`, and `d : Family.CylinderData φ H` cylinder data of `φ` in a family `H`
over the cylinder MF-set `triangulationCylinder a`, with morphisms `d.ψ₀` and `d.ψ₁` over the
inclusions of the two ends.

The **cylinder map** `SymplecticGeometry.MFSet.Family.CylinderData.intChainsCylinder` `P` of `d`
sends the summand of a generator `g` of degree `n` of `F` to that of its cylinder generator
`d.cylinderGenerator g`, through the transport of orientations along `τ.cellIso g.idx` followed
by `PLCell.orientationCylinderInterval ⊤`, `w ↦ w × [0, 1]`. The strata of codimension one of the
cylinder on a cell are `⊤ × {0}`, the `σ × {1}` and the `s × Δ¹`
(`PLCell.finsum_codimOne_cylinder`), and the faces of the cylinder generator there are computed in
`SymplecticGeometry.MFSet.Family.CylinderData.intChainsLof_face_cylinderGenerator_atZero_top`,
`SymplecticGeometry.MFSet.Family.CylinderData.finsum_intChainsLof_face_cylinderGenerator_atOne`
and `SymplecticGeometry.MFSet.Family.CylinderData.intChainsLof_face_cylinderGenerator_interval`.
Together they give `∂ ∘ P = (-1) ^ n • (ι₁ ∘ T - ι₀) + P ∘ ∂` in degree `n`, without the last term
for `n = 0`, where `T` is the map of chains along `φ` and `ι₀`, `ι₁` are the maps of chains of
`d.ψ₀` and `d.ψ₁`. So for an ordered triangulation the maps `(-1) ^ n • P` form a chain homotopy
from `T` followed by `ι₁` to `ι₀`, in Mathlib's convention, over `ℤ`
(`SymplecticGeometry.MFSet.Family.CylinderData.intChainComplexCylinderHomotopy`), and by base
change over any commutative ring
(`SymplecticGeometry.MFSet.Family.CylinderData.chainsCylinderHomotopy`). The null-homotopy over `ℤ`
is built by Tau Ceti's `Homotopy.mkChainComplex`, and the one over `R` by `ModuleCat.baseChange`.

For morphisms of families `α` from `F` to `F'` over `Y` and `γ` from `H` to `H'` over the
cylinder MF-set that carry the maps of `d` to those of cylinder data `d'` of a map along `a` from
`F'`, the cylinder maps and the cylinder homotopies of `d` and `d'` commute with the maps of
chains induced by `α` and `γ`
(`SymplecticGeometry.MFSet.Family.CylinderData.chainsMap_f_comp_chainsCylinderHomotopy_hom`).

The case of the families of continuous maps from the cells to a space `X`, the cylinder data
`SymplecticGeometry.MFSet.cellMapFamilyCylinderData X (τ.simplicialAssignment hτ)` for the
assignment by dimension, is the homotopy from the chain map to simplicial chains
`SymplecticGeometry.MFSet.Triangulation.chainsToSimplicial`, which is the map of chains along
`cellMapFamilyHomAlong`, followed by the pushforward along the end `1`, to the pushforward along
the end `0`. The morphisms of families induced by a continuous map carry those data on `X` to
those on another space (`SymplecticGeometry.MFSet.cellMapFamilyMap_app_cylinderLift`), so this
homotopy is natural in the space. The definitions and proofs here follow those that the library
first gave for that case, with the face lemmas of the cylinder generator of a family in place of
those of the cell-map case.

## Main definitions

* `SymplecticGeometry.MFSet.Family.CylinderData.intChainsCylinder`: the cylinder map of chains
  over `ℤ` of cylinder data.
* `SymplecticGeometry.MFSet.Family.CylinderData.intChainComplexCylinderHomotopy`,
  `SymplecticGeometry.MFSet.Family.CylinderData.chainsCylinderHomotopy`: the homotopy from the map
  of chains along `φ` followed by the pushforward along `d.ψ₁` to the pushforward along `d.ψ₀`,
  over `ℤ` and over a commutative ring.

## Main results

* `SymplecticGeometry.MFSet.Family.CylinderData.intDifferential_comp_intChainsCylinder`,
  `SymplecticGeometry.MFSet.Family.CylinderData.intDifferential_comp_intChainsCylinder_zero`: the
  boundary of the cylinder map.
* `SymplecticGeometry.MFSet.Family.CylinderData.intChainComplexCylinderHomotopy_hom_intChainsLof`,
  `SymplecticGeometry.MFSet.Family.CylinderData.chainsCylinderHomotopy_hom_chainsLof_tmul`: the
  homotopy on the summand of a generator, over `ℤ` and over a commutative ring.
* `SymplecticGeometry.MFSet.Family.CylinderData.intChainsCylinder_comp_intChainsMap`,
  `SymplecticGeometry.MFSet.Family.CylinderData.chainsMap_f_comp_chainsCylinderHomotopy_hom`: the
  cylinder map and the cylinder homotopy are natural in morphisms of families compatible with the
  cylinder data.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7, proof of
  Lemma 8.7.7 (numbered as in arXiv:1309.2370v6)
-/

public section

noncomputable section

open CategoryTheory
open scoped TensorProduct

namespace SymplecticGeometry

universe u v v' v'' w

namespace MFSet

open PLCell.CylinderIdx
open TriangulationCylinderIdx (cyl)

variable {Y S : MFSet.{u}} {τ : Y.Triangulation} {a : τ.SimplexAssignment S}

namespace Family.CylinderData

/-! ### The cylinder map and its boundary -/

section Int

variable {F : Family.{u, v} Y} {G : Family.{u, v'} S} {φ : F.HomAlong a G}
  {H : Family.{u, v''} (triangulationCylinder a)} (d : CylinderData φ H)

open scoped Classical in
/-- The **cylinder map** of chains over `ℤ` of cylinder data `d` of `φ` in `H`, from degree `n` of
`F` to degree `n + 1` of `H`: it sends the summand of a generator `g` to that of its cylinder
generator, through the transport of orientations along `τ.cellIso g.idx` followed by
`PLCell.orientationCylinderInterval ⊤`, `w ↦ w × [0, 1]`. -/
def intChainsCylinder (n : ℕ) : F.intChains n →ₗ[ℤ] H.intChains (n + 1) :=
  DirectSum.toModule ℤ (F.Generator n) _ fun g =>
    H.intChainsLof (d.cylinderGenerator g) ∘ₗ
      ((τ.cell g.idx).orientationCylinderInterval ⊤).toLinearMap ∘ₗ
      ((τ.cellIso g.idx).orientationEquiv (PLCell.Iso.idxIso _).map_top).toLinearMap

open scoped Classical in
/-- The cylinder map is the map out of the direct sum that sends the summand of each generator `g`
to that of its cylinder generator, through the transport of orientations along `τ.cellIso g.idx`
followed by `PLCell.orientationCylinderInterval ⊤`. -/
theorem intChainsCylinder_def (n : ℕ) :
    d.intChainsCylinder n =
      DirectSum.toModule ℤ (F.Generator n) _ fun g =>
        H.intChainsLof (d.cylinderGenerator g) ∘ₗ
          ((τ.cell g.idx).orientationCylinderInterval ⊤).toLinearMap ∘ₗ
          ((τ.cellIso g.idx).orientationEquiv (PLCell.Iso.idxIso _).map_top).toLinearMap :=
  (rfl)

/-- The cylinder map on the summand of a generator `g`: the summand of its cylinder generator, on
the orientation `w × [0, 1]`, for `w` the transport of `z` along `τ.cellIso g.idx`. -/
@[simp]
theorem intChainsCylinder_intChainsLof {n : ℕ} (g : F.Generator n)
    (z : (Y.cell g.idx).orientation ⊤) :
    d.intChainsCylinder n (F.intChainsLof g z) =
      H.intChainsLof (d.cylinderGenerator g)
        ((τ.cell g.idx).orientationCylinderInterval ⊤
          ((τ.cellIso g.idx).orientationEquiv (PLCell.Iso.idxIso _).map_top z)) := by
  classical
  rw [intChainsCylinder_def, intChainsLof_def, DirectSum.toModule_lof]
  -- The summand of the cylinder generator is the orientation module of `interval ⊤` only up to
  -- unfolding the cylinder MF-set, so `LinearMap.comp_apply` is applied as a term.
  exact LinearMap.comp_apply ..

/-- The boundary of the cylinder generator of a generator `g` of degree `n`, on the orientation
`w × [0, 1]` for `w` the transport of `z` along `τ.cellIso g.idx`: `(-1) ^ n` times the
difference of the image under the map of chains of `d.ψ₁` of the image of `g` on `z` under the
map of chains along `φ` and the image of `g` on `z` under the map of chains of `d.ψ₀`, plus the
sum, over the strata `s` of codimension one of the cell of `g`, of the faces of the cylinder
generator at `s × Δ¹` on the coefficients of those faces. -/
theorem intDifferential_intChainsLof_cylinderGenerator {n : ℕ} (g : F.Generator n)
    (z : (Y.cell g.idx).orientation ⊤) :
    H.intDifferential n
        (H.intChainsLof (d.cylinderGenerator g)
          ((τ.cell g.idx).orientationCylinderInterval ⊤
            ((τ.cellIso g.idx).orientationEquiv (PLCell.Iso.idxIso _).map_top z))) =
      (-1 : ℤ) ^ n • (intChainsPushforward d.ψ₁ n (intChainsAlong φ n (F.intChainsLof g z)) -
        intChainsPushforward d.ψ₀ n (F.intChainsLof g z)) +
      ∑ᶠ s : {s : (Y.cell g.idx).Idx // (Y.cell g.idx).dim ⊤ = (Y.cell g.idx).dim s + 1},
        H.intChainsLof
          ((d.cylinderGenerator g).face (interval s.val)
            (PLCell.cylinder_dim_interval_eq_add_one (X := τ.cell g.idx) s.property))
          ((triangulationCylinder a).faceCoeff (d.cylinderGenerator g).idx (interval s.val)
            (PLCell.cylinder_dim_interval_eq_add_one (X := τ.cell g.idx) s.property)
            ((τ.cell g.idx).orientationCylinderInterval ⊤
              ((τ.cellIso g.idx).orientationEquiv (PLCell.Iso.idxIso _).map_top z))) := by
  refine (intDifferential_intChainsLof _ _).trans
    ((PLCell.finsum_codimOne_cylinder (τ.cell g.idx) _).trans ?_)
  refine congrArg₂ (· + ·) ?_ rfl
  refine (congrArg₂ (· + ·) (d.intChainsLof_face_cylinderGenerator_atZero_top g _ z)
    (d.finsum_intChainsLof_face_cylinderGenerator_atOne g z)).trans ?_
  rw [intChainsPushforward_intChainsLof d.ψ₀, pow_succ, mul_neg_one, neg_smul, smul_sub]
  abel

/-- **The boundary of the cylinder map in degree `0`.** The differential of `H` after the
cylinder map, from the chains of degree `0` of `F`, is the difference of the map of chains along
`φ` followed by the map of chains of `d.ψ₁` and the map of chains of `d.ψ₀`:
`∂ ∘ P = ι₁ ∘ T - ι₀`. -/
theorem intDifferential_comp_intChainsCylinder_zero :
    H.intDifferential 0 ∘ₗ d.intChainsCylinder 0 =
      intChainsPushforward d.ψ₁ 0 ∘ₗ intChainsAlong φ 0 - intChainsPushforward d.ψ₀ 0 := by
  refine intChains_hom_ext fun g => LinearMap.ext fun z => ?_
  simp only [LinearMap.comp_apply, LinearMap.sub_apply]
  rw [intChainsCylinder_intChainsLof, intDifferential_intChainsLof_cylinderGenerator, pow_zero,
    one_smul, g.finsum_codimOne_eq_zero, add_zero]

/-- The boundary of the cylinder map in degree `0`, on a chain `x`:
`∂ (P x) = ι₁ (T x) - ι₀ x`. -/
theorem intDifferential_intChainsCylinder_zero (x : F.intChains 0) :
    H.intDifferential 0 (d.intChainsCylinder 0 x) =
      intChainsPushforward d.ψ₁ 0 (intChainsAlong φ 0 x) - intChainsPushforward d.ψ₀ 0 x :=
  LinearMap.congr_fun d.intDifferential_comp_intChainsCylinder_zero x

/-- **The boundary of the cylinder map.** The differential of `H` after the cylinder map, from the
chains of degree `n + 1` of `F`, is `(-1) ^ (n + 1)` times the difference of the map of chains
along `φ` followed by the map of chains of `d.ψ₁` and the map of chains of `d.ψ₀`, plus the
cylinder map after the differential of `F`: `∂ ∘ P = (-1) ^ (n + 1) • (ι₁ ∘ T - ι₀) + P ∘ ∂`. -/
theorem intDifferential_comp_intChainsCylinder (n : ℕ) :
    H.intDifferential (n + 1) ∘ₗ d.intChainsCylinder (n + 1) =
      (-1 : ℤ) ^ (n + 1) •
          (intChainsPushforward d.ψ₁ (n + 1) ∘ₗ intChainsAlong φ (n + 1) -
            intChainsPushforward d.ψ₀ (n + 1)) +
        d.intChainsCylinder n ∘ₗ F.intDifferential n := by
  refine intChains_hom_ext fun g => LinearMap.ext fun z => ?_
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.sub_apply]
  rw [intChainsCylinder_intChainsLof, intDifferential_intChainsLof_cylinderGenerator,
    intDifferential_intChainsLof, map_finsum _ (Set.toFinite _)]
  refine congrArg _ (finsum_congr fun s => ?_)
  exact (d.intChainsLof_face_cylinderGenerator_interval g s.val s.property z).trans
    (d.intChainsCylinder_intChainsLof _ _).symm

/-- The boundary of the cylinder map, on a chain `x` of degree `n + 1`:
`∂ (P x) = (-1) ^ (n + 1) (ι₁ (T x) - ι₀ x) + P (∂ x)`. -/
theorem intDifferential_intChainsCylinder {n : ℕ} (x : F.intChains (n + 1)) :
    H.intDifferential (n + 1) (d.intChainsCylinder (n + 1) x) =
      (-1 : ℤ) ^ (n + 1) •
          (intChainsPushforward d.ψ₁ (n + 1) (intChainsAlong φ (n + 1) x) -
            intChainsPushforward d.ψ₀ (n + 1) x) +
        d.intChainsCylinder n (F.intDifferential n x) :=
  LinearMap.congr_fun (d.intDifferential_comp_intChainsCylinder n) x

/-- **Naturality of the cylinder map.** For cylinder data `d` of `φ` in `H` and `d'` of `φ'` in
`H'`, and morphisms of families `α` from `F` to `F'` over `Y` and `γ` from `H` to `H'` over the
cylinder MF-set that carry the maps of `d` to those of `d'`, the cylinder maps commute with the
maps of chains over `ℤ` induced by `α` and `γ`: `P' ∘ α = γ ∘ P`. -/
theorem intChainsCylinder_comp_intChainsMap {F' : Family.{u, v} Y} {G' : Family.{u, v'} S}
    {φ' : F'.HomAlong a G'} {H' : Family.{u, v''} (triangulationCylinder a)}
    (d' : CylinderData φ' H') (α : F.Hom F') (γ : H.Hom H')
    (h : ∀ (i : Y.ι) (x : F.obj i), γ.app (cyl i) (d.app i x) = d'.app i (α.app i x)) (n : ℕ) :
    d'.intChainsCylinder n ∘ₗ intChainsMap α n =
      intChainsMap γ (n + 1) ∘ₗ d.intChainsCylinder n :=
  intChains_hom_ext fun g => LinearMap.ext fun z => by
    simp only [LinearMap.comp_apply, intChainsMap_intChainsLof, intChainsCylinder_intChainsLof]
    -- The summand of the cylinder generator is the orientation module of the cylinder on the
    -- triangulated cell only up to unfolding the cylinder MF-set, so `simp` does not rewrite the
    -- map of chains of `γ` on it, and `intChainsMap_intChainsLof` is applied as a term.
    exact (H'.intChainsLof_congr (d.cylinderGenerator_map d' α γ h g) HEq.rfl).trans
      (intChainsMap_intChainsLof γ (d.cylinderGenerator g) _).symm

end Int

/-! ### The cylinder homotopy -/

section Homotopy

variable {F : Family.{u, v} Y} {G : Family.{u, v} S} {φ : F.HomAlong a G}
  {H : Family.{u, v} (triangulationCylinder a)} (d : CylinderData φ H) (hτ : τ.IsOrdered)

/-- **The cylinder homotopy over `ℤ`** of cylinder data `d` of `φ` in `H`, for an ordered
triangulation `τ`: the chain homotopy, on the chains over `ℤ` of `F`, from the map of complexes
along `φ` followed by the pushforward along `d.ψ₁` to the pushforward along `d.ψ₀`. From degree
`n` to degree `n + 1` it is `(-1) ^ n` times the cylinder map
`SymplecticGeometry.MFSet.Family.CylinderData.intChainsCylinder`. -/
def intChainComplexCylinderHomotopy :
    Homotopy (intChainComplexAlong hτ φ ≫ intChainComplexPushforward d.ψ₁)
      (intChainComplexPushforward d.ψ₀) :=
  Homotopy.equivSubZero.symm <|
    Homotopy.mkChainComplex _
      (fun n => ModuleCat.ofHom ((-1 : ℤ) ^ n • d.intChainsCylinder n))
      (by
        rw [intChainComplex_d, HomologicalComplex.sub_f_apply, HomologicalComplex.comp_f,
          intChainComplexAlong_f, intChainComplexPushforward_f, intChainComplexPushforward_f]
        refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
        simp only [ModuleCat.hom_sub, ModuleCat.hom_comp, ModuleCat.hom_ofHom,
          LinearMap.sub_apply, LinearMap.comp_apply, pow_zero, one_smul,
          intDifferential_intChainsCylinder_zero])
      (fun n => by
        rw [intChainComplex_d, intChainComplex_d, HomologicalComplex.sub_f_apply,
          HomologicalComplex.comp_f, intChainComplexAlong_f, intChainComplexPushforward_f,
          intChainComplexPushforward_f]
        refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
        simp only [ModuleCat.hom_sub, ModuleCat.hom_add, ModuleCat.hom_comp, ModuleCat.hom_ofHom,
          LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply,
          LinearMap.map_smul, intDifferential_intChainsCylinder]
        rw [smul_add, smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul,
          pow_succ, mul_neg_one]
        module)

/-- The cylinder homotopy over `ℤ` from degree `n` to degree `n + 1` is `(-1) ^ n` times the
cylinder map. -/
theorem intChainComplexCylinderHomotopy_hom (n : ℕ) :
    (d.intChainComplexCylinderHomotopy hτ).hom n (n + 1) =
      ModuleCat.ofHom ((-1 : ℤ) ^ n • d.intChainsCylinder n) := by
  simp only [intChainComplexCylinderHomotopy, Homotopy.equivSubZero, Equiv.coe_fn_symm_mk,
    Homotopy.mkChainComplex_hom_succ]

/-- The cylinder homotopy over `ℤ` on the summand of a generator `g` of degree `n`: `(-1) ^ n`
times the summand of the cylinder generator of `g`, on the orientation `w × [0, 1]`, for `w` the
transport of `z` along `τ.cellIso g.idx`. -/
@[simp]
theorem intChainComplexCylinderHomotopy_hom_intChainsLof {n : ℕ} (g : F.Generator n)
    (z : (Y.cell g.idx).orientation ⊤) :
    ((d.intChainComplexCylinderHomotopy hτ).hom n (n + 1)).hom (F.intChainsLof g z) =
      (-1 : ℤ) ^ n • H.intChainsLof (d.cylinderGenerator g)
        ((τ.cell g.idx).orientationCylinderInterval ⊤
          ((τ.cellIso g.idx).orientationEquiv (PLCell.Iso.idxIso _).map_top z)) := by
  rw [intChainComplexCylinderHomotopy_hom, ModuleCat.hom_ofHom, LinearMap.smul_apply,
    intChainsCylinder_intChainsLof]

variable (R : Type w) [CommRing R]

/-- **The cylinder homotopy over `R`** of cylinder data `d` of `φ` in `H`, for an ordered
triangulation `τ` and a commutative ring `R`: the chain homotopy, on the chains over `R` of `F`,
from the chain map along `φ` followed by the pushforward along `d.ψ₁` to the pushforward along
`d.ψ₀`, the base change of
`SymplecticGeometry.MFSet.Family.CylinderData.intChainComplexCylinderHomotopy`, its image under
`ModuleCat.baseChange`. -/
def chainsCylinderHomotopy :
    Homotopy (chainsAlong R hτ φ ≫ chainsPushforward R d.ψ₁) (chainsPushforward R d.ψ₀) where
  hom i j :=
    ((ModuleCat.baseChange ℤ R).mapHomotopy (d.intChainComplexCylinderHomotopy hτ)).hom i j
  zero i j hij :=
    ((ModuleCat.baseChange ℤ R).mapHomotopy (d.intChainComplexCylinderHomotopy hτ)).zero i j hij
  comm i := by
    -- The maps of chains over `R` are the images of those over `ℤ` under the base change, so
    -- the composite is matched with `Functor.map_comp`.
    rw [chainsAlong_eq_map, chainsPushforward_eq_map, chainsPushforward_eq_map]
    exact (congrArg (fun φ => HomologicalComplex.Hom.f φ i) (Functor.map_comp _ _ _)).symm.trans
      (((ModuleCat.baseChange ℤ R).mapHomotopy (d.intChainComplexCylinderHomotopy hτ)).comm i)

/-- The cylinder homotopy over `R` is, in each pair of degrees, the base change of the cylinder
homotopy over `ℤ`. -/
@[simp]
theorem chainsCylinderHomotopy_hom (i j : ℕ) :
    (d.chainsCylinderHomotopy hτ R).hom i j =
      ModuleCat.ofHom (((d.intChainComplexCylinderHomotopy hτ).hom i j).hom.baseChange R) :=
  (rfl)

variable {R} in
/-- The cylinder homotopy over `R` from degree `n` to degree `n + 1` on an element `x` is the
base change of `(-1) ^ n` times the cylinder map at `x`. -/
theorem chainsCylinderHomotopy_hom_apply (n : ℕ) (x : R ⊗[ℤ] F.intChains n) :
    ((d.chainsCylinderHomotopy hτ R).hom n (n + 1)).hom x =
      ((-1 : ℤ) ^ n • d.intChainsCylinder n).baseChange R x := by
  rw [chainsCylinderHomotopy_hom, intChainComplexCylinderHomotopy_hom, ModuleCat.hom_ofHom,
    ModuleCat.hom_ofHom]

variable {R} in
/-- **The cylinder homotopy over `R` on the summand of a generator.** It sends `r ⊗ z` in the
summand of a generator `g` of degree `n` to `(-1) ^ n` times `r` tensor the summand of the
cylinder generator of `g` on the orientation `w × [0, 1]`, for `w` the transport of `z` along
`τ.cellIso g.idx`. -/
theorem chainsCylinderHomotopy_hom_chainsLof_tmul {n : ℕ} (g : F.Generator n) (r : R)
    (z : (Y.cell g.idx).orientation ⊤) :
    ((d.chainsCylinderHomotopy hτ R).hom n (n + 1)).hom (chainsLof R g (r ⊗ₜ z)) =
      (-1 : ℤ) ^ n • (r ⊗ₜ H.intChainsLof (d.cylinderGenerator g)
        ((τ.cell g.idx).orientationCylinderInterval ⊤
          ((τ.cellIso g.idx).orientationEquiv (PLCell.Iso.idxIso _).map_top z))) := by
  rw [chainsCylinderHomotopy_hom_apply, chainsLof_tmul, LinearMap.baseChange_tmul,
    LinearMap.smul_apply, intChainsCylinder_intChainsLof, TensorProduct.tmul_smul]

/-- **Naturality of the cylinder homotopy.** For cylinder data `d` of `φ` in `H` and `d'` of `φ'`
in `H'`, and morphisms of families `α : F ⟶ F'` over `Y` and `γ : H ⟶ H'` over the cylinder
MF-set that carry the maps of `d` to those of `d'`, the components of the cylinder homotopies over
`R` of `d` and `d'` commute with the maps of chains induced by `α` and `γ`. -/
@[reassoc]
theorem chainsMap_f_comp_chainsCylinderHomotopy_hom {F' : Family.{u, v} Y} {G' : Family.{u, v} S}
    {φ' : F'.HomAlong a G'} {H' : Family.{u, v} (triangulationCylinder a)}
    (d' : CylinderData φ' H') (α : F ⟶ F') (γ : H ⟶ H')
    (h : ∀ (i : Y.ι) (x : F.obj i), γ.app (cyl i) (d.app i x) = d'.app i (α.app i x))
    (i j : ℕ) :
    (chainsMap R α).f i ≫ (d'.chainsCylinderHomotopy hτ R).hom i j =
      (d.chainsCylinderHomotopy hτ R).hom i j ≫ (chainsMap R γ).f j := by
  by_cases hij : i + 1 = j
  · subst hij
    rw [chainsMap_f, chainsMap_f, chainsCylinderHomotopy_hom, chainsCylinderHomotopy_hom,
      intChainComplexCylinderHomotopy_hom, intChainComplexCylinderHomotopy_hom]
    ext1
    simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, ← LinearMap.baseChange_comp,
      LinearMap.smul_comp, LinearMap.comp_smul, d.intChainsCylinder_comp_intChainsMap d' α γ h]
  · rw [(d'.chainsCylinderHomotopy hτ R).zero i j hij,
      (d.chainsCylinderHomotopy hτ R).zero i j hij, Limits.comp_zero, Limits.zero_comp]

end Homotopy

end Family.CylinderData

end MFSet

end SymplecticGeometry

end
