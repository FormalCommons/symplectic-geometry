/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Pushforward
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Triangulation.Basic
public import TauCeti.AlgebraicTopology.Singular.Subdivision.AffineChain
import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.Simplex.FundamentalChain
import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.Subdivision.FundamentalSingularChain

/-!
# The chain map of a subdivided triangulation on the simplicial MF-set

Let `f : MFSet.simplicial ⟶ Y` be a morphism of MF-sets and `τ` a triangulation of `Y` that carries,
on the cell of each `f.map n`, the barycentric subdivision of the standard `n`-simplex: the inverse
of `PLCell.subdivisionIso (PLCell.simplex n)`, followed by `f.iso n` and the isomorphism of `τ`, is
realized by an equivalence of vertices. `SymplecticGeometry.MFSet.IsSaturated.exists_triangulation`
gives such a triangulation for a saturated MF-set. This file shows that, through the isomorphism
`SymplecticGeometry.MFSet.simplicialChainsIso` of the chains of `MFSet.simplicial` with the
singular chains, the composite of the pushforward along `f` and the chain map
`SymplecticGeometry.MFSet.Triangulation.chainsToSimplicial` of the subdivision of `τ` is Tau Ceti's
barycentric subdivision of singular chains `TauCeti.singularSubdivisionChainMap` applied twice
(`SymplecticGeometry.MFSet.Triangulation.chainsPushforward_comp_chainsToSimplicial_subdivision`).
This is the identity `T ∘ f_* = 1` of the proof of [Pardon2016, Lemma 8.7.7], up to the two
subdivisions that the library's ordered triangulations need; Tau Ceti's
`TauCeti.singularSubdivisionHomotopy` makes the composite homotopic to the identity.

The summand of the generator of a singular simplex `σ` goes, under the pushforward, to the generator
on the cell of `f.map n`, and then to the fundamental chain of the subdivided cell of `τ` there.
The subdivision of the isomorphism of cells above (`SymplecticGeometry.PLCell.Iso.subdivision`) is
realized by an equivalence of vertices that is strictly monotone on simplices, so it carries the
fundamental chain of `(PLCell.simplex n).subdivision.subdivision` to that cell
(`SymplecticGeometry.MFSet.fundamentalSimplicialChain_comp_iso`). That fundamental chain is the
twice subdivided identity simplex
(`SymplecticGeometry.PLCell.fundamentalSingularChain_subdivision_subdivision_simplex`), which Tau
Ceti writes as the affine chain `TauCeti.AffineChain.subdivision` applied twice to the standard
simplex and pushed forward along a singular simplex (`TauCeti.AffineChain.singularChain`). Such a
chain is given by integer coefficients, so it is read in the same way over `ULift ℤ`, where
fundamental chains live, and over any commutative ring `R`
(`SymplecticGeometry.MFSet.tmul_singularToSimplicialIntChains_singularChain`).

The MF-set, the space and the ring are in one universe, as for `simplicialChainsIso`.

## Main results

* `SymplecticGeometry.MFSet.Triangulation.intChainsToSimplicial_subdivision_intChainsPushforward`:
  over `ℤ`, the image of the generator of a singular simplex `σ` is the twice subdivided standard
  simplex pushed forward along `σ`.
* `SymplecticGeometry.MFSet.Triangulation.chainsPushforward_comp_chainsToSimplicial_subdivision`:
  the composite of the pushforward along `f` and `chainsToSimplicial` of the subdivision of `τ` is
  the square of the singular barycentric subdivision.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), §8.7][Pardon2016]
  (numbered as in arXiv:1309.2370v6)
* [A. Hatcher, *Algebraic Topology*][Hatcher2002], §2.1, the barycentric subdivision in the proof
  of Proposition 2.21.
-/

public section

noncomputable section

open CategoryTheory Simplicial TauCeti TauCeti.AffineChain
open scoped TensorProduct

namespace SymplecticGeometry

namespace MFSet

universe u

/-- **Affine singular chains over `ULift ℤ` and over `R`.** An affine chain `c` with integer
coefficients, pushed forward along a singular simplex `σ`, gives a singular chain with coefficients
in `ULift ℤ` and one with coefficients in a commutative ring `R`. Reading the first as a chain over
`ℤ` of the standard simplicial MF-set and tensoring with `r` gives the reading of the second, at
`r`, as a chain over `R`. -/
theorem tmul_singularToSimplicialIntChains_singularChain {X : TopCat.{u}} (R : Type u)
    [CommRing R] {m k : ℕ} (σ : C(Convexity.StdSimplex ℝ (Fin (m + 1)), X))
    (c : (Fin (k + 1) → Convexity.StdSimplex ℝ (Fin (m + 1))) →₀ ℤ) (r : R) :
    r ⊗ₜ[ℤ] singularToSimplicialIntChains X k
        ((singularChain (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) σ k c).hom 1) =
      (singularToSimplicialChains X R k).hom ((singularChain (ModuleCat.of R R) σ k c).hom r) := by
  -- `singularChain` lands in `(TopCat.toSSet.obj X).chainComplex`, while the maps to the chains
  -- of `simplicial` start from `(singularChains _).obj X`. The two agree only by unfolding
  -- (`TauCeti.singularChains_obj`), so `map_zero` and `map_add` need `erw` here.
  induction c using Finsupp.induction_linear with
  | zero =>
    simp only [map_zero, ModuleCat.hom_zero, LinearMap.zero_apply]
    erw [map_zero, map_zero]
    exact TensorProduct.tmul_zero _ _
  | add c d hc hd =>
    simp only [map_add, ModuleCat.hom_add, LinearMap.add_apply]
    erw [map_add, map_add]
    rw [TensorProduct.tmul_add, hc, hd]
  | single v a =>
    rw [singularChain_single, singularChain_single, ModuleCat.hom_zsmul, ModuleCat.hom_zsmul,
      LinearMap.smul_apply, LinearMap.smul_apply, ← map_zsmul, ← map_zsmul]
    refine (tmul_singularToSimplicialIntChains_simplexChain R _ _ r).trans ?_
    exact congrArg (fun s => (singularToSimplicialChains X R k).hom (simplexChain _ s))
      (by simp [zsmul_eq_mul])

namespace Triangulation

variable {Y : MFSet.{u}} (τ : Y.Triangulation) (f : simplicial.{u} ⟶ Y)

/-- **The chain map of the subdivision on the image of a generator of the simplicial MF-set.** Let
the equivalence of vertices `e` realize the inverse of `PLCell.subdivisionIso (PLCell.simplex n)`,
followed by `f.iso n` and the isomorphism of `τ` at `f.map n`. Over `ℤ`, the image under the
pushforward along `f` and `intChainsToSimplicial` of the subdivision of `τ` of the summand of the
generator of a singular simplex `σ`, at the standard orientation, is the affine chain of the twice
subdivided standard simplex pushed forward along `σ`, with coefficients in `ULift ℤ`, read as a
chain over `ℤ` of the standard simplicial MF-set. -/
theorem intChainsToSimplicial_subdivision_intChainsPushforward {n : ℕ}
    (e : (PLCell.simplex.{u} n).subdivision.triangulation.ι ≃
      (τ.cell (f.map ⟨n⟩)).triangulation.ι)
    (he : (PLCell.simplex.{u} n).subdivision.triangulation.Realizes
      (τ.cell (f.map ⟨n⟩)).triangulation e
      (inv (PLCell.simplex.{u} n).subdivisionIso ≫ f.iso ⟨n⟩ ≫ τ.cellIso (f.map ⟨n⟩)))
    {X : TopCat.{u}} (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    τ.subdivision.intChainsToSimplicial n (intChainsPushforward f n
        (simplicial.intChainsLof (simplicialGenerator σ) (PLCell.stdSimplexOrientation ⊤))) =
      singularToSimplicialIntChains X n
        ((singularChain (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) (X.toSSetObjEquiv _ σ) n
          (AffineChain.subdivision _ n (AffineChain.subdivision _ n (simplex n)))).hom 1) := by
  set E := inv (PLCell.simplex.{u} n).subdivisionIso ≫ f.iso ⟨n⟩ ≫ τ.cellIso (f.map ⟨n⟩)
  set ρ := τ.subdivision.generatorMap ((simplicialGenerator σ).pushforward f)
  have hs : (PLCell.simplex.{u} n).subdivision.subdivision.dim ⊤ = n :=
    (PLCell.subdivision_dim _ ⊤).trans ((PLCell.subdivision_dim _ ⊤).trans PLCell.simplex_dim_top)
  set z := (PLCell.simplex.{u} n).subdivision.subdivisionIso.orientationEquiv
    (PLCell.subdivisionIso_idxIso_apply _ ⊤)
    ((PLCell.simplex.{u} n).subdivisionIso.orientationEquiv (PLCell.subdivisionIso_idxIso_apply _ ⊤)
      (PLCell.stdSimplexOrientation ⊤))
  have hiso := fundamentalSimplicialChain_comp_iso (PLCell.Iso.subdivision E)
    (φ := (PLCell.Iso.subdivisionVertexEquiv E e he).toEmbedding)
    (PLCell.Iso.realizes_subdivision E e he)
    (fun σ' hσ' => PLCell.Iso.strictMonoOn_subdivisionVertexEquiv E e he
      (PLCell.subcomplex_le _ ⊤ hσ'))
    (PLCell.Iso.idxIso _).map_top ρ hs
    ((PLCell.PLTriangulation.toPLCell_dim _ ⊤).trans
      (((simplicialGenerator σ).pushforward f).dim_top)) z
  rw [intChainsPushforward_intChainsLof, intChainsToSimplicial_intChainsLof]
  -- The orientation of the cell of `τ.subdivision` is the transport of `z` along the subdivision
  -- of `E`.
  have hcomp : f.iso ⟨n⟩ ≫ τ.subdivision.cellIso (f.map ⟨n⟩) =
      ((PLCell.simplex.{u} n).subdivisionIso ≫
        (PLCell.simplex.{u} n).subdivision.subdivisionIso) ≫ PLCell.Iso.subdivision E := by
    rw [Category.assoc, PLCell.Iso.subdivisionIso_comp_subdivision, subdivision_cellIso]
    simp only [E, Category.assoc, IsIso.hom_inv_id_assoc]
    rfl
  have hz : (τ.subdivision.cellIso (f.map ⟨n⟩)).orientationEquiv (PLCell.Iso.idxIso _).map_top
      ((f.iso ⟨n⟩).orientationEquiv (PLCell.Iso.idxIso _).map_top
        (PLCell.stdSimplexOrientation ⊤)) =
      (PLCell.Iso.subdivision E).orientationEquiv (PLCell.Iso.idxIso _).map_top z := by
    simp only [z, PLCell.Iso.orientationEquiv_comp_apply]
    rw [PLCell.Iso.orientationEquiv_comp_apply (f.iso ⟨n⟩) (τ.subdivision.cellIso _)]
    exact LinearEquiv.congr_fun (PLCell.Iso.orientationEquiv_congr hcomp _ _) _
  refine (congrArg (fundamentalSimplicialChain _ _ ⊤ _) hz).trans (hiso.symm.trans ?_)
  -- On points, the map of the generator after the subdivision of `E` is `σ` read on the
  -- subdivided standard simplex.
  set ρ' : C(simplexModel.{u} n, X) := (X.toSSetObjEquiv _ σ).comp Homeomorph.ulift.toContinuousMap
  set φ : C((PLCell.simplex.{u} n).subdivision.subdivision, simplexModel.{u} n) :=
    (PLCell.subdivisionSimplexHomeomorphToTop.{u} n).toContinuousMap.comp
      (PLCell.Iso.toPLHomeomorph
        (inv (PLCell.simplex.{u} n).subdivision.subdivisionIso)).toHomeomorph.toContinuousMap
  have hρ : ρ.comp ⟨_, map_continuous (ConcreteCategory.hom (PLCell.Iso.subdivision E))⟩ =
      ρ'.comp φ := by
    refine ContinuousMap.ext fun x => ?_
    simp only [ρ, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
    rw [generatorMap_apply, Generator.pushforward_map_apply, simplicialGenerator_map_apply]
    -- The right side is, by the definition of composites of continuous maps, `σ` at the point
    -- of the topological simplex of `x`.
    change _ = X.toSSetObjEquiv _ σ (Homeomorph.ulift (PLCell.subdivisionSimplexHomeomorphToTop n
      ((PLCell.Iso.toPLHomeomorph (inv (PLCell.simplex.{u} n).subdivision.subdivisionIso)) x)))
    rw [PLCell.subdivisionSimplexHomeomorphToTop_apply, PLCell.Iso.coe_toPLHomeomorph]
    refine congrArg (fun y => X.toSSetObjEquiv _ σ (PLCell.simplexHomeomorphToTop n y).down) ?_
    rw [PLCell.Iso.subdivision_apply_of_subdivision, PLCell.inv_subdivisionIso_apply]
    simp only [E, ConcreteCategory.comp_apply, PLCell.PLTriangulation.isoToPLCell_apply]
    -- The index of the generator of `σ` is `n` by definition.
    exact (IsIso.hom_inv_id_apply (f.iso ⟨n⟩) _).trans
      (PLCell.inv_subdivisionIso_apply (PLCell.simplex n) x)
  rw [hρ, fundamentalSimplicialChain_apply, intChainsMap_comp_singularToSimplicialIntChains φ ρ' hs]
  -- The twice subdivided identity simplex is the affine chain of the twice subdivided standard
  -- simplex, pushed forward along the identity simplex; pushed forward along `ρ'`, along `σ`.
  have hc : (singularChain (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ))
      ((simplexModel.{u} n).toSSetObjEquiv _ (idSimplex n)) n
        (AffineChain.subdivision _ n (AffineChain.subdivision _ n (simplex n)))).hom 1 =
      (singularSubdivisionX (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) (simplexModel.{u} n) n).hom
        ((singularSubdivisionX (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ))
            (simplexModel.{u} n) n).hom
          (((TopCat.toSSet.obj (simplexModel.{u} n)).ιChainComplex
            (R := ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) (idSimplex n)).hom 1)) := by
    rw [singularChain_subdivision, singularChain_subdivision_simplex]
    -- A composite of morphisms of modules applied to an element.
    rfl
  have hid : (ConcreteCategory.hom (TopCat.ofHom ρ' : simplexModel.{u} n ⟶ X)).comp
      ((simplexModel.{u} n).toSSetObjEquiv _ (idSimplex n)) = X.toSSetObjEquiv _ σ := by
    rw [TauCeti.toSSetObjEquiv_idSimplex]
    -- `Homeomorph.ulift` and its inverse are `ULift.down` and `ULift.up`.
    exact ContinuousMap.ext fun x => rfl
  have hm := singularChain_comp_map (R := ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ))
    ((simplexModel.{u} n).toSSetObjEquiv _ (idSimplex n)) (TopCat.ofHom ρ' : simplexModel.{u} n ⟶ X)
    (AffineChain.subdivision _ n (AffineChain.subdivision _ n (simplex n)))
  refine (congrArg (fun c => simplicial.intChainsMap ρ' n
    (singularToSimplicialIntChains (TopCat.of (simplexModel.{u} n)) n c))
    ((PLCell.fundamentalSingularChain_subdivision_subdivision_simplex.{u} n).trans
      hc.symm)).trans ?_
  refine (singularToSimplicialIntChains_map (TopCat.ofHom ρ' : simplexModel.{u} n ⟶ X)
    _).symm.trans ?_
  exact congrArg (singularToSimplicialIntChains X n) (congrArg (fun φ => ModuleCat.Hom.hom φ 1)
    (hm.trans (congrArg (fun s => singularChain (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) s n
      (AffineChain.subdivision _ n (AffineChain.subdivision _ n (simplex n)))) hid)))

/-- **On the simplicial MF-set, the chain map of a subdivided triangulation is the square of the
singular barycentric subdivision.** Let `f : MFSet.simplicial ⟶ Y`, and let `τ` be a triangulation
of `Y` such that for each `n` the inverse of `PLCell.subdivisionIso (PLCell.simplex n)`, followed by
`f.iso n` and the isomorphism of `τ` at `f.map n`, is realized by an equivalence of vertices, as
`SymplecticGeometry.MFSet.IsSaturated.exists_triangulation` gives. Then the pushforward along `f`
followed by `chainsToSimplicial` of the subdivision of `τ` is, through the isomorphism
`simplicialChainsIso` of the chains of `MFSet.simplicial` with the singular chains, Tau Ceti's
barycentric subdivision `TauCeti.singularSubdivisionChainMap` applied twice.

In [Pardon2016, Lemma 8.7.7] this composite is the identity; here the triangulations are ordered
by a subdivision and carry a subdivided standard simplex on the image of `f`, so the identity
becomes two barycentric subdivisions. The MF-set, the space and the ring are in one universe, as
`simplicialChainsIso` requires. -/
theorem chainsPushforward_comp_chainsToSimplicial_subdivision
    (hf : ∀ n : ℕ, ∃ e : (PLCell.simplex.{u} n).subdivision.triangulation.ι ≃
        (τ.cell (f.map ⟨n⟩)).triangulation.ι,
      (PLCell.simplex.{u} n).subdivision.triangulation.Realizes
        (τ.cell (f.map ⟨n⟩)).triangulation e
        (inv (PLCell.simplex.{u} n).subdivisionIso ≫ f.iso ⟨n⟩ ≫ τ.cellIso (f.map ⟨n⟩)))
    (X : TopCat.{u}) (R : Type u) [CommRing R] :
    chainsPushforward X R f ≫ τ.subdivision.chainsToSimplicial X R τ.isOrdered_subdivision =
      (simplicialChainsIso X R).hom ≫ singularSubdivisionChainMap (ModuleCat.of R R) X ≫
        singularSubdivisionChainMap (ModuleCat.of R R) X ≫ (simplicialChainsIso X R).inv := by
  rw [← Iso.inv_comp_eq]
  ext k : 1
  refine ModuleCat.hom_ext (singularChains_linearMap_ext fun σ => ?_)
  obtain ⟨e, he⟩ := hf k
  have hR : (singularSubdivisionChainMap (ModuleCat.of R R) X ≫
      singularSubdivisionChainMap (ModuleCat.of R R) X ≫ (simplicialChainsIso X R).inv).f k =
      singularSubdivisionX (ModuleCat.of R R) X k ≫ singularSubdivisionX (ModuleCat.of R R) X k ≫
        singularToSimplicialChains X R k := by
    -- `singularSubdivisionChainMap` is a map of `(TopCat.toSSet.obj X).chainComplex`, and the
    -- inverse of `simplicialChainsIso` starts from `(singularChains R).obj X`; the two complexes
    -- agree only by unfolding (`TauCeti.singularChains_obj`), so `comp_f` needs `erw`.
    erw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, simplicialChainsIso_inv_f]
    simp only [singularSubdivisionChainMap_f]
  -- The composite in the goal has the objects `(singularChains R).obj X` where `hR` has
  -- `(TopCat.toSSet.obj X).chainComplex`, equal only by unfolding (`TauCeti.singularChains_obj`).
  erw [hR]
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
    simplicialChainsIso_inv_f]
  rw [singularToSimplicialChains_simplexChain, chainsLof_tmul, chainsPushforward_f_apply,
    LinearMap.baseChange_tmul, chainsToSimplicial_f, ModuleCat.hom_ofHom, LinearMap.baseChange_tmul,
    intChainsToSimplicial_subdivision_intChainsPushforward τ f e he,
    tmul_singularToSimplicialIntChains_singularChain, singularChain_subdivision,
    singularChain_subdivision_simplex]
  -- Both sides are the singular simplex `σ`, subdivided twice and read in `simplicial`, as
  -- composites of morphisms of modules applied to an element.
  rfl

end Triangulation

end MFSet

end SymplecticGeometry

end
