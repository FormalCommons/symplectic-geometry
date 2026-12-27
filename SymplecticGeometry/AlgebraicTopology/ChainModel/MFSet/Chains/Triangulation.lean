/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.FundamentalChain
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Map
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Simplicial
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Triangulation
import SymplecticGeometry.AlgebraicTopology.ChainModel.IsoOrientation.Face
import SymplecticGeometry.AlgebraicTopology.ChainModel.IsoOrientation.FundamentalChain
import SymplecticGeometry.AlgebraicTopology.ChainModel.Orientation.Face.FundamentalChain

/-!
# The chain map from the chains of a triangulated MF-set to simplicial chains

Let `τ` be a triangulation of an MF-set `Y` (`SymplecticGeometry.MFSet.Triangulation`) that is
ordered (`SymplecticGeometry.MFSet.Triangulation.IsOrdered`). This file builds the chain map
`SymplecticGeometry.MFSet.Triangulation.chainsToSimplicial` from the chains of `Y` on a space `X`
to the chains of the standard simplicial MF-set `SymplecticGeometry.MFSet.simplicial` on `X`, the
map `T` of Pardon's proof of [Pardon2016, Lemma 8.7.7]. A generator `(i, σ)` of `Y` goes to the
pushforward along `σ` of the fundamental singular chain of the top stratum of the triangulated
cell `τ.cell i`, with the orientation carried along the isomorphism `τ.cellIso i`, and each
singular simplex of that chain is read as the generator of `simplicial` that it defines
(`SymplecticGeometry.MFSet.simplicialGenerator`). Unlike Pardon's map, it asks the triangulation to
be ordered, so that the face identifications keep the order of the vertices in which the
simplices of fundamental chains are read; a subdivision makes any triangulation ordered
(`SymplecticGeometry.MFSet.Triangulation.isOrdered_subdivision`).

The fundamental singular chain of a cell has coefficients in `ULift ℤ`, and the chains of an
MF-set are built over `ℤ` and then base changed. So the map is first built over `ℤ`. A singular
chain of a space `K` with coefficients in `ULift ℤ` is read as a chain over `ℤ` of `simplicial`
on `K` by `SymplecticGeometry.MFSet.singularToSimplicialIntChains`, which is
`SymplecticGeometry.MFSet.singularToSimplicialChains` with coefficients in `ULift ℤ`, followed by
the multiplication `ULift ℤ ⊗[ℤ] M → M`; it commutes with the differentials and is natural in the
space. For a cell `P`, a continuous map `ρ : P → X` and a stratum `t`, the **fundamental
simplicial chain** `SymplecticGeometry.MFSet.fundamentalSimplicialChain P ρ t` is the image of the
fundamental singular chain of `t` under this map, pushed forward along `ρ`. Its boundary is the
sum of the fundamental simplicial chains of the strata of codimension one, with the incidence
maps (`PLCell.d_fundamentalSingularChain`); it is carried along an isomorphism of cells realized
by a map of vertices that is increasing on simplices
(`PLCell.Iso.singularChains_map_fundamentalSingularChain`), and along the inclusion of a face
(`PLCell.singularChains_map_val_fundamentalSingularChain`).

The map `SymplecticGeometry.MFSet.Triangulation.intChainsToSimplicial` sends the summand of a
generator to such a chain, of the top stratum of `τ.cell i`. It commutes with the differentials
when `τ` is ordered
(`SymplecticGeometry.MFSet.Triangulation.intDifferential_comp_intChainsToSimplicial`): the
boundary of the fundamental chain of `τ.cell i` is a sum over its strata `s` of codimension one,
and the face of the generator at `s` is sent to the fundamental chain of the top stratum of
`τ.cell (Y.faceIdx i s)`. The face identification `τ.faceIso i s` carries the fundamental chain
of the face of `τ.cell i` at `s` to the latter, since it is realized by the equivalence of
vertices `τ.vertexEquiv i s`, which is increasing on simplices as `τ` is ordered; the inclusion
of the face carries it to the fundamental chain of `s`; and the orientations agree, the face
coefficient of `Y` being the incidence map read through the face identification. The chain map
over a commutative ring `R` is the base change of the map over `ℤ`, as for
`SymplecticGeometry.MFSet.chainsPushforward`.

## Main definitions

* `SymplecticGeometry.MFSet.singularToSimplicialIntChains`: singular chains with coefficients in
  `ULift ℤ`, read as chains over `ℤ` of the standard simplicial MF-set.
* `SymplecticGeometry.MFSet.fundamentalSimplicialChain`: the fundamental chain of a stratum of a
  cell, pushed forward along a map to `X`, as a chain of the standard simplicial MF-set.
* `SymplecticGeometry.MFSet.Triangulation.intChainsToSimplicial`,
  `SymplecticGeometry.MFSet.Triangulation.intChainComplexToSimplicial`: the map over `ℤ`, in each
  degree and as a map of complexes.
* `SymplecticGeometry.MFSet.Triangulation.chainsToSimplicial`: the chain map with coefficients in
  a commutative ring.

## Main results

* `SymplecticGeometry.MFSet.fundamentalSimplicialChain_comp_iso`,
  `SymplecticGeometry.MFSet.fundamentalSimplicialChain_comp_val`,
  `SymplecticGeometry.MFSet.intDifferential_fundamentalSimplicialChain`: fundamental simplicial
  chains are carried by isomorphisms of cells and by inclusions of faces, and their boundary is
  given by the incidence maps.
* `SymplecticGeometry.MFSet.Triangulation.intDifferential_comp_intChainsToSimplicial`: the map
  over `ℤ` commutes with the differentials for an ordered triangulation.
* `SymplecticGeometry.MFSet.Triangulation.chainsToSimplicial_f_chainsLof_tmul`: the chain map on
  the summand of a generator.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7, proof of
  Lemma 8.7.7 (numbered as in arXiv:1309.2370v6)
* [A. Hatcher, *Algebraic Topology*][Hatcher2002], §2.1, the map from simplicial to singular
  chains
-/

public section

noncomputable section

open CategoryTheory TauCeti Simplicial
open scoped TensorProduct

namespace SymplecticGeometry

universe u v w

namespace MFSet

section FundamentalChain

/-- `LinearMap.liftBaseChange` of the identity, from `ULift ℤ ⊗[ℤ] M` to `M`, commutes with the
base change of a linear map. -/
private theorem liftBaseChange_id_baseChange {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (f : M →ₗ[ℤ] N) (x : ULift.{u} ℤ ⊗[ℤ] M) :
    LinearMap.liftBaseChange (ULift.{u} ℤ) LinearMap.id (f.baseChange (ULift.{u} ℤ) x) =
      f (LinearMap.liftBaseChange (ULift.{u} ℤ) LinearMap.id x) := by
  induction x using TensorProduct.inductionOn with
  | tmul r m => simp [ULift.smul_def]
  | add x y hx hy => simp only [map_add, hx, hy]

variable (K : TopCat.{u})

/-- The singular chains of a space `K` with coefficients in `ULift ℤ`, read as chains over `ℤ` of
the standard simplicial MF-set: a singular `n`-simplex goes to the standard generator of the
summand of its generator `SymplecticGeometry.MFSet.simplicialGenerator`. -/
def singularToSimplicialIntChains (n : ℕ) :
    ((singularChains (ULift.{u} ℤ)).obj K).X n →+ simplicial.{u}.intChains K n :=
  (LinearMap.liftBaseChange (ULift.{u} ℤ) LinearMap.id).toAddMonoidHom.comp
    (singularToSimplicialChains K (ULift.{u} ℤ) n).hom.toAddMonoidHom

variable {K}

/-- The image of a singular simplex `σ` with coefficient `a` is `a` times the standard generator in
the summand of the generator of `σ`. -/
theorem singularToSimplicialIntChains_simplexChain {n : ℕ} (σ : (TopCat.toSSet.obj K) _⦋n⦌)
    (a : ULift.{u} ℤ) :
    singularToSimplicialIntChains K n (simplexChain σ a) =
      a.down • simplicial.intChainsLof (simplicialGenerator σ)
        (PLCell.stdSimplexOrientation ⊤) := by
  simp only [singularToSimplicialIntChains, AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe]
  rw [singularToSimplicialChains_simplexChain, chainsLof_tmul, LinearMap.liftBaseChange_tmul,
    LinearMap.id_apply, ULift.smul_def]

variable (K) in
/-- The map `singularToSimplicialIntChains` commutes with the differentials, as
`SymplecticGeometry.MFSet.singularToSimplicialChains` does. -/
theorem singularToSimplicialIntChains_d (n : ℕ)
    (c : ((singularChains (ULift.{u} ℤ)).obj K).X (n + 1)) :
    singularToSimplicialIntChains K n (((singularChains (ULift.{u} ℤ)).obj K).d (n + 1) n c) =
      simplicial.intDifferential K n (singularToSimplicialIntChains K (n + 1) c) := by
  have h := congrArg (fun f => f.hom c)
    (singularToSimplicialChains_comp_d (X := K) (ULift.{u} ℤ) n)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
  rw [singularToSimplicialIntChains, singularToSimplicialIntChains, AddMonoidHom.comp_apply,
    AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, LinearMap.toAddMonoidHom_coe,
    LinearMap.toAddMonoidHom_coe, LinearMap.toAddMonoidHom_coe, ← h, chains_d_apply,
    liftBaseChange_id_baseChange]

/-- The map `singularToSimplicialIntChains` is natural in the space. -/
theorem singularToSimplicialIntChains_map {L : TopCat.{u}} (f : K ⟶ L) {n : ℕ}
    (c : ((singularChains (ULift.{u} ℤ)).obj K).X n) :
    singularToSimplicialIntChains L n (((singularChains (ULift.{u} ℤ)).map f).f n c) =
      simplicial.intChainsMap f.hom n (singularToSimplicialIntChains K n c) := by
  have := singularChains_addMonoidHom_ext (ULift.ringEquiv.{0, u} (R := ℤ))
    (f := (singularToSimplicialIntChains L n).comp
      (((singularChains (ULift.{u} ℤ)).map f).f n).hom.toAddMonoidHom)
    (g := (simplicial.intChainsMap f.hom n).toAddMonoidHom.comp
      (singularToSimplicialIntChains K n)) fun σ => by
    simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe]
    rw [singularChains_map_f_simplexChain, singularToSimplicialIntChains_simplexChain,
      singularToSimplicialIntChains_simplexChain, map_zsmul, intChainsMap_intChainsLof]
    -- This is `simplicialGenerator_postcomp`, which holds by `rfl`; `rw` cannot use it, since the
    -- orientation module of the summand depends on the generator.
    rfl
  exact DFunLike.congr_fun this c


variable {X : Type v} [TopologicalSpace X]

/-- The **fundamental simplicial chain** of a stratum `t` of a cell `P` along a continuous map
`ρ : P → X`: the fundamental singular chain of `z : P.orientation t`
(`SymplecticGeometry.PLCell.fundamentalSingularChain`), moved to the equal degree `n`, read as a
chain over `ℤ` of the standard simplicial MF-set on `P` by
`SymplecticGeometry.MFSet.singularToSimplicialIntChains`, and pushed forward along `ρ`. -/
def fundamentalSimplicialChain (P : PLCell.{u}) (ρ : C(P, X)) (t : P.Idx) {n : ℕ}
    (h : P.dim t = n) : P.orientation t →ₗ[ℤ] simplicial.{u}.intChains X n :=
  simplicial.intChainsMap ρ n ∘ₗ
    ((singularToSimplicialIntChains (TopCat.of P) n).comp
      (((singularChains (ULift.{u} ℤ)).obj (TopCat.of P)).XIsoOfEq h).hom.hom.toAddMonoidHom
      ).toIntLinearMap ∘ₗ P.fundamentalSingularChain t

theorem fundamentalSimplicialChain_apply (P : PLCell.{u}) (ρ : C(P, X)) (t : P.Idx) {n : ℕ}
    (h : P.dim t = n) (z : P.orientation t) :
    fundamentalSimplicialChain P ρ t h z =
      simplicial.intChainsMap ρ n (singularToSimplicialIntChains (TopCat.of P) n
        ((((singularChains (ULift.{u} ℤ)).obj (TopCat.of P)).XIsoOfEq h).hom.hom
          (P.fundamentalSingularChain t z))) :=
  (rfl)

/-- Fundamental simplicial chains along a composite `ρ ∘ f` are those along `ρ` of the image under
the map of singular chains of `f`. -/
theorem intChainsMap_comp_singularToSimplicialIntChains {P Q : PLCell.{u}} (f : C(P, Q))
    (ρ : C(Q, X))
    {m n : ℕ} (hmn : m = n) (c : ((singularChains (ULift.{u} ℤ)).obj (TopCat.of P)).X m) :
    simplicial.intChainsMap (ρ.comp f) n (singularToSimplicialIntChains (TopCat.of P) n
        ((((singularChains (ULift.{u} ℤ)).obj (TopCat.of P)).XIsoOfEq hmn).hom.hom c)) =
      simplicial.intChainsMap ρ n (singularToSimplicialIntChains (TopCat.of Q) n
        ((((singularChains (ULift.{u} ℤ)).obj (TopCat.of Q)).XIsoOfEq hmn).hom.hom
          ((((singularChains (ULift.{u} ℤ)).map (TopCat.ofHom f)).f m).hom c))) := by
  subst hmn
  simp only [HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, ModuleCat.hom_id, LinearMap.id_apply]
  rw [singularToSimplicialIntChains_map, intChainsMap_comp, LinearMap.comp_apply, TopCat.hom_ofHom]

/-- **Isomorphisms of cells carry fundamental simplicial chains.** Let a map of vertices `φ`
realize the isomorphism of cells `e : P ⟶ Q`, strictly increasing on each face of the subcomplex of
`s`, and let `e.idxIso s = t`. The fundamental simplicial chain of `z` along `ρ ∘ e` is that of
the transport `e.orientationEquiv h z` along `ρ`. -/
theorem fundamentalSimplicialChain_comp_iso {P Q : PLCell.{u}} (e : P ⟶ Q)
    {φ : P.triangulation.ι ↪ Q.triangulation.ι} (hφ : P.triangulation.Realizes Q.triangulation φ e)
    {s : P.Idx} {t : Q.Idx}
    (hmono : ∀ σ ∈ P.subcomplex s, StrictMonoOn φ (↑σ : Set P.triangulation.ι))
    (h : e.idxIso s = t) (ρ : C(Q, X)) {n : ℕ} (hs : P.dim s = n) (ht : Q.dim t = n)
    (z : P.orientation s) :
    fundamentalSimplicialChain P (ρ.comp ⟨ConcreteCategory.hom e, map_continuous _⟩) s hs z =
      fundamentalSimplicialChain Q ρ t ht (e.orientationEquiv h z) := by
  rw [fundamentalSimplicialChain_apply, intChainsMap_comp_singularToSimplicialIntChains,
    PLCell.Iso.singularChains_map_fundamentalSingularChain e hφ hmono h z,
    fundamentalSimplicialChain_apply, ← ModuleCat.comp_apply,
    HomologicalComplex.XIsoOfEq_hom_comp_XIsoOfEq_hom]

/-- **The inclusion of a face carries fundamental simplicial chains.** For a stratum `t` of the
face of a cell `P` at `s`, the fundamental simplicial chain of `z` along `ρ` restricted to the face
is that of `P.faceOrientationEquiv s t z` along `ρ`. -/
theorem fundamentalSimplicialChain_comp_val {P : PLCell.{u}} (s : P.Idx) (t : (P.face s).Idx)
    (ρ : C(P, X)) {n : ℕ} (h : (P.face s).dim t = n) (h' : P.dim t.val = n)
    (z : (P.face s).orientation t) :
    fundamentalSimplicialChain (P.face s) (ρ.comp ⟨Subtype.val, continuous_subtypeVal⟩) t h z =
      fundamentalSimplicialChain P ρ t.val h' (P.faceOrientationEquiv s t z) := by
  rw [fundamentalSimplicialChain_apply, intChainsMap_comp_singularToSimplicialIntChains,
    PLCell.singularChains_map_val_fundamentalSingularChain s t z,
    fundamentalSimplicialChain_apply, ← ModuleCat.comp_apply,
    HomologicalComplex.XIsoOfEq_hom_comp_XIsoOfEq_hom]

/-- **The boundary of a fundamental simplicial chain.** For a stratum `s` of dimension `n + 1`, the
differential of the fundamental simplicial chain of `z` is the sum, over the strata `t < s` of
dimension `n`, of the fundamental simplicial chains of the incidences of `z`. -/
theorem intDifferential_fundamentalSimplicialChain (P : PLCell.{u}) (ρ : C(P, X)) {s : P.Idx}
    {n : ℕ} (hn : P.dim s = n + 1) (z : P.orientation s) :
    simplicial.intDifferential X n (fundamentalSimplicialChain P ρ s hn z) =
      ∑ᶠ t : {t // t < s ∧ P.dim t = n},
        fundamentalSimplicialChain P ρ t.val t.prop.2
          (P.incidence t.prop.1 (hn.trans (by rw [t.prop.2])) z) := by
  rw [fundamentalSimplicialChain_apply, ← LinearMap.comp_apply,
    intDifferential_comp_intChainsMap, LinearMap.comp_apply]
  refine (congrArg (simplicial.intChainsMap ρ n) (singularToSimplicialIntChains_d (TopCat.of P) n
    _).symm).trans ?_
  rw [← ModuleCat.comp_apply, HomologicalComplex.XIsoOfEq_hom_comp_d,
    PLCell.d_fundamentalSingularChain hn, map_finsum _ (Set.toFinite _),
    map_finsum _ (Set.toFinite _)]
  exact finsum_congr fun t => (fundamentalSimplicialChain_apply P ρ t.val t.prop.2 _).symm

end FundamentalChain

/-- For an isomorphism of cells `e : P ⟶ Q` and an isomorphism `F` of their faces at `s` and at
`s' = e.idxIso s` that maps points as `e` does, transporting an orientation of the face along `F`
and reading it in `Q` is reading it in `P` and transporting it along `e`. -/
private theorem faceOrientationEquiv_orientationEquiv_of_val {P Q : PLCell.{u}} (e : P ⟶ Q)
    {s : P.Idx} {s' : Q.Idx} (hs : e.idxIso s = s') (F : P.face s ⟶ Q.face s')
    (hF : ∀ x, (F x).val = e x.val) (w : (P.face s).orientation ⊤) :
    Q.faceOrientationEquiv s' ⊤ (F.orientationEquiv (PLCell.Iso.idxIso F).map_top w) =
      e.orientationEquiv hs (P.faceOrientationEquiv s ⊤ w) := by
  subst hs
  obtain rfl : F = PLCell.Iso.face e s := ConcreteCategory.hom_ext _ _ fun x =>
    Subtype.ext ((hF x).trans (PLCell.Iso.face_apply_coe e s x).symm)
  exact PLCell.Iso.faceOrientationEquiv_orientationEquiv_face e s _ rfl w

namespace Triangulation

variable {Y : MFSet.{u}} (τ : Y.Triangulation) {X : Type v} [TopologicalSpace X]

/-- The map of a generator of the chains of `Y`, read on the triangulated cell of its index. -/
def generatorMap {n : ℕ} (g : Y.Generator X n) : C(τ.cell g.idx, X) :=
  g.map.comp ⟨_, map_continuous (ConcreteCategory.hom (inv (τ.cellIso g.idx)))⟩

/-- The map of a generator, read on the triangulated cell, takes the values of the map of the
generator. -/
theorem generatorMap_apply {n : ℕ} (g : Y.Generator X n) (x : τ.cell g.idx) :
    τ.generatorMap g x = g.map x := by
  rw [generatorMap, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
  exact congrArg g.map (PLCell.PLTriangulation.inv_isoToPLCell_apply (τ.plTriangulation g.idx) x)

open scoped Classical in
/-- The map from the chains over `ℤ` of degree `n` of a triangulated MF-set to those of the
standard simplicial MF-set: the summand of a generator `g` goes to the fundamental simplicial chain
of the top stratum of the triangulated cell `τ.cell g.idx` along the map of `g`, with the
orientation transported along `τ.cellIso g.idx`. -/
def intChainsToSimplicial (n : ℕ) : Y.intChains X n →ₗ[ℤ] simplicial.{u}.intChains X n :=
  DirectSum.toModule ℤ (Y.Generator X n) _ fun g =>
    fundamentalSimplicialChain (τ.cell g.idx) (τ.generatorMap g) ⊤
        ((PLCell.PLTriangulation.toPLCell_dim _ ⊤).trans g.dim_top) ∘ₗ
      (PLCell.Iso.orientationEquiv (τ.cellIso g.idx) (PLCell.Iso.idxIso _).map_top).toLinearMap

/-- The map `intChainsToSimplicial` on the summand of a generator. -/
@[simp]
theorem intChainsToSimplicial_intChainsLof {n : ℕ} (g : Y.Generator X n)
    (z : (Y.cell g.idx).orientation ⊤) :
    τ.intChainsToSimplicial n (Y.intChainsLof g z) =
      fundamentalSimplicialChain (τ.cell g.idx) (τ.generatorMap g) ⊤
        ((PLCell.PLTriangulation.toPLCell_dim _ ⊤).trans g.dim_top)
        (PLCell.Iso.orientationEquiv (τ.cellIso g.idx) (PLCell.Iso.idxIso _).map_top z) := by
  classical
  rw [intChainsToSimplicial, intChainsLof_def, DirectSum.toModule_lof, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap]

/-- The inverse of `τ.cellIso i` keeps the strata. -/
private theorem idxIso_inv_cellIso (i : Y.ι) (s : (Y.cell i).Idx) :
    PLCell.Iso.idxIso (inv (τ.cellIso i)) s = s := by
  rw [PLCell.inv_idxIso, PLCell.PLTriangulation.isoToPLCell_idxIso, OrderIso.symm_refl]
  exact OrderIso.refl_apply (α := (Y.cell i).Idx) s

/-- The orientation that the fundamental chain of the face of `τ.cell i` at a stratum `s` of
codimension one carries, transported along the face identification `τ.faceIso i s`, is the
transport along `τ.cellIso` of the face coefficient of `Y` at `s`. -/
private theorem orientationEquiv_faceIso_incidence (i : Y.ι) (s : (Y.cell i).Idx)
    (hs : (Y.cell i).dim ⊤ = (Y.cell i).dim s + 1) (hsl : s < ⊤)
    (hs' : (τ.cell i).dim ⊤ = (τ.cell i).dim s + 1) (z : (Y.cell i).orientation ⊤) :
    (τ.faceIso i s).orientationEquiv (PLCell.Iso.idxIso _).map_top
        (((τ.cell i).faceOrientationEquiv s ⊤).symm ((τ.cell i).incidence hsl hs'
          ((τ.cellIso i).orientationEquiv (PLCell.Iso.idxIso _).map_top z))) =
      (τ.cellIso (Y.faceIdx i s)).orientationEquiv (PLCell.Iso.idxIso _).map_top
        (Y.faceCoeff i s hs z) := by
  rw [faceCoeff_apply i s hs hsl,
    PLCell.Iso.orientationEquiv_congr (τ.faceIso_def i s) _ (PLCell.Iso.idxIso _).map_top,
    PLCell.Iso.orientationEquiv_comp _ _ (PLCell.Iso.idxIso _).map_top
      (PLCell.Iso.idxIso _).map_top,
    PLCell.Iso.orientationEquiv_comp _ _ (PLCell.Iso.idxIso _).map_top
      (PLCell.Iso.idxIso _).map_top,
    LinearEquiv.trans_apply, LinearEquiv.trans_apply]
  refine congrArg _ (congrArg _ ?_)
  refine (LinearEquiv.eq_symm_apply _).mpr ((faceOrientationEquiv_orientationEquiv_of_val
    (inv (τ.cellIso i)) (τ.idxIso_inv_cellIso i s) _ (fun x => by
      rw [PLCell.PLTriangulation.toPLCellFaceIso_apply_coe]
      exact (PLCell.PLTriangulation.inv_isoToPLCell_apply (τ.plTriangulation i) x.val).symm)
    _).trans ?_)
  refine (congrArg _ (LinearEquiv.apply_symm_apply _ _)).trans ?_
  rw [PLCell.Iso.orientationEquiv_incidence _ (τ.idxIso_inv_cellIso i s)
      (PLCell.Iso.idxIso _).map_top hsl hs' hsl hs,
    PLCell.Iso.orientationEquiv_comp_apply,
    PLCell.Iso.orientationEquiv_congr (IsIso.hom_inv_id (τ.cellIso i)) _
      (PLCell.Iso.idxIso _).map_top,
    PLCell.Iso.orientationEquiv_id, LinearEquiv.refl_apply]


/-- The map of the face of a generator at `s`, read on the triangulated cell of its index, after
the face identification `τ.faceIso`, is the map of the generator on the face at `s`. -/
private theorem generatorMap_face_comp_faceIso {n : ℕ} (g : Y.Generator X (n + 1))
    (s : (Y.cell g.idx).Idx) (hs : (Y.cell g.idx).dim ⊤ = (Y.cell g.idx).dim s + 1) :
    (τ.generatorMap (g.face s hs)).comp
        ⟨_, map_continuous (ConcreteCategory.hom (τ.faceIso g.idx s))⟩ =
      (τ.generatorMap g).comp ⟨Subtype.val, continuous_subtypeVal⟩ := by
  refine ContinuousMap.ext fun x => ?_
  -- Both sides are applications of continuous maps built with `ContinuousMap.mk`, whose cells
  -- `τ.cell (g.face s hs).idx` and `τ.cell (Y.faceIdx g.idx s)` agree only by unfolding.
  change τ.generatorMap (g.face s hs) (τ.faceIso g.idx s x) = τ.generatorMap g x.val
  refine (τ.generatorMap_apply _ _).trans ((Generator.face_map_apply g s hs _).trans ?_)
  refine (congrArg g.map ?_).trans (τ.generatorMap_apply g x.val).symm
  refine (congrArg (fun y => (inv (Y.faceIso g.idx s) y).val) (τ.faceIso_apply_coe g.idx s x)).trans
    ?_
  exact congrArg Subtype.val (IsIso.hom_inv_id_apply (Y.faceIso g.idx s) _)

/-- The image of the face of a generator `g` at a stratum `s` of codimension one, with its face
coefficient, is the fundamental simplicial chain of `s` along the map of `g`, with the incidence of
the orientation of the top stratum. -/
private theorem intChainsToSimplicial_face (hτ : τ.IsOrdered) {n : ℕ} (g : Y.Generator X (n + 1))
    (s : (Y.cell g.idx).Idx) (hs : (Y.cell g.idx).dim ⊤ = (Y.cell g.idx).dim s + 1)
    (hsl : s < ⊤) (hs' : (τ.cell g.idx).dim ⊤ = (τ.cell g.idx).dim s + 1)
    (hn : (τ.cell g.idx).dim s = n) (z : (Y.cell g.idx).orientation ⊤) :
    τ.intChainsToSimplicial n (Y.intChainsLof (g.face s hs) (Y.faceCoeff g.idx s hs z)) =
      fundamentalSimplicialChain (τ.cell g.idx) (τ.generatorMap g) s hn
        ((τ.cell g.idx).incidence hsl hs'
          ((τ.cellIso g.idx).orientationEquiv (PLCell.Iso.idxIso _).map_top z)) := by
  refine (τ.intChainsToSimplicial_intChainsLof (g.face s hs) _).trans ?_
  refine (congrArg (fundamentalSimplicialChain _ _ _ _)
    (τ.orientationEquiv_faceIso_incidence g.idx s hs hsl hs' z).symm).trans ?_
  refine (fundamentalSimplicialChain_comp_iso (τ.faceIso g.idx s)
    (φ := (τ.vertexEquiv g.idx s).toEmbedding) (τ.realizes_faceIso g.idx s)
    (fun σ hσ => τ.isOrdered_def.mp hτ g.idx s (PLCell.subcomplex_le _ ⊤ hσ))
    (PLCell.Iso.idxIso _).map_top
    (τ.generatorMap (g.face s hs)) hn _ _).symm.trans ?_
  refine (congrArg (fun ρ => fundamentalSimplicialChain _ ρ ⊤ hn _)
    (τ.generatorMap_face_comp_faceIso g s hs)).trans ?_
  refine (fundamentalSimplicialChain_comp_val (P := τ.cell g.idx) s ⊤ (τ.generatorMap g) hn hn
    (((τ.cell g.idx).faceOrientationEquiv s ⊤).symm ((τ.cell g.idx).incidence hsl hs'
      ((τ.cellIso g.idx).orientationEquiv (PLCell.Iso.idxIso _).map_top z)))).trans ?_
  exact congrArg _ (LinearEquiv.apply_symm_apply _ _)

/-- **`intChainsToSimplicial` commutes with the differentials**, for an ordered triangulation. -/
theorem intDifferential_comp_intChainsToSimplicial (hτ : τ.IsOrdered) (n : ℕ) :
    simplicial.intDifferential X n ∘ₗ τ.intChainsToSimplicial (n + 1) =
      τ.intChainsToSimplicial n ∘ₗ Y.intDifferential X n := by
  refine intChains_hom_ext fun g => LinearMap.ext fun z => ?_
  have hdim : (Y.cell g.idx).dim ⊤ = n + 1 := g.dim_top
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    intChainsToSimplicial_intChainsLof, intDifferential_fundamentalSimplicialChain,
    intDifferential_intChainsLof, map_finsum _ (Set.toFinite _)]
  let e : {s : (Y.cell g.idx).Idx // (Y.cell g.idx).dim ⊤ = (Y.cell g.idx).dim s + 1} ≃
      {t : (τ.cell g.idx).Idx // t < ⊤ ∧ (τ.cell g.idx).dim t = n} :=
    { toFun := fun s => ⟨s.val,
        lt_top_iff_ne_top.mpr (by rintro h; have := s.prop; rw [h] at this; omega),
        by rw [PLCell.PLTriangulation.toPLCell_dim]; have := s.prop; omega⟩
      invFun := fun t => ⟨t.val, by
        have := t.prop.2; rw [PLCell.PLTriangulation.toPLCell_dim] at this; omega⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine (finsum_comp_equiv e).symm.trans (finsum_congr fun s => ?_)
  exact (τ.intChainsToSimplicial_face hτ g s.val s.prop _ _ _ z).symm

variable (X) in
/-- The map of complexes of chains over `ℤ` from a triangulated MF-set, with an ordered
triangulation, to the standard simplicial MF-set: in degree `n`, `intChainsToSimplicial`. -/
def intChainComplexToSimplicial (hτ : τ.IsOrdered) :
    Y.intChainComplex X ⟶ simplicial.{u}.intChainComplex X :=
  ChainComplex.ofHom (fun n => ModuleCat.ofHom (τ.intChainsToSimplicial n)) fun n => by
    rw [intChainComplex_d, intChainComplex_d]
    exact (ModuleCat.ofHom_comp _ _).symm.trans <|
      (congrArg ModuleCat.ofHom (τ.intDifferential_comp_intChainsToSimplicial hτ n)).trans
        (ModuleCat.ofHom_comp _ _)

/-- The map of complexes `intChainComplexToSimplicial` is, in degree `n`,
`intChainsToSimplicial`. -/
@[simp]
theorem intChainComplexToSimplicial_f (hτ : τ.IsOrdered) (n : ℕ) :
    (τ.intChainComplexToSimplicial X hτ).f n = ModuleCat.ofHom (τ.intChainsToSimplicial n) :=
  (rfl)

variable (R : Type w) [CommRing R]

variable (X) in
/-- **The chain map from the chains of a triangulated MF-set to the chains of the standard
simplicial MF-set**, for an ordered triangulation `τ` of `Y`, with coefficients in `R`: the
summand of a generator `(i, σ)` goes to the pushforward along `σ` of the fundamental singular
chain of the top stratum of the triangulated cell `τ.cell i`, with the orientation transported
along `τ.cellIso i`, each of whose singular simplices is read as a generator of the standard
simplicial MF-set (`SymplecticGeometry.MFSet.Triangulation.chainsToSimplicial_f_chainsLof_tmul`).
It is the base change to `R` of `intChainComplexToSimplicial`. -/
def chainsToSimplicial (hτ : τ.IsOrdered) : Y.chains X R ⟶ simplicial.{u}.chains X R :=
  ((ModuleCat.baseChange ℤ R).mapHomologicalComplex _).map (τ.intChainComplexToSimplicial X hτ)

variable (X) in
/-- `SymplecticGeometry.MFSet.Triangulation.chainsToSimplicial` unfolded. -/
theorem chainsToSimplicial_def (hτ : τ.IsOrdered) :
    τ.chainsToSimplicial X R hτ =
      ((ModuleCat.baseChange ℤ R).mapHomologicalComplex _).map
        (τ.intChainComplexToSimplicial X hτ) :=
  (rfl)

variable (X) in
/-- The chain map `chainsToSimplicial`, in degree `n`, is the base change of
`intChainsToSimplicial`. -/
@[simp]
theorem chainsToSimplicial_f (hτ : τ.IsOrdered) (n : ℕ) :
    (τ.chainsToSimplicial X R hτ).f n =
      ModuleCat.ofHom ((τ.intChainsToSimplicial (X := X) n).baseChange R) :=
  (rfl)

/-- **`chainsToSimplicial` on the summand of a generator**: it sends `r ⊗ z` in the summand of a
generator `g` to `r` tensor the fundamental simplicial chain of the top stratum of
`τ.cell g.idx` along the map of `g`, of the transport of `z` along `τ.cellIso g.idx`. -/
theorem chainsToSimplicial_f_chainsLof_tmul (hτ : τ.IsOrdered) {n : ℕ} (g : Y.Generator X n)
    (r : R) (z : (Y.cell g.idx).orientation ⊤) :
    ((τ.chainsToSimplicial X R hτ).f n).hom (chainsLof R g (r ⊗ₜ z)) =
      r ⊗ₜ fundamentalSimplicialChain (τ.cell g.idx) (τ.generatorMap g) ⊤
        ((PLCell.PLTriangulation.toPLCell_dim _ ⊤).trans g.dim_top)
        (PLCell.Iso.orientationEquiv (τ.cellIso g.idx) (PLCell.Iso.idxIso _).map_top z) := by
  rw [chainsToSimplicial_f, ModuleCat.hom_ofHom, chainsLof_tmul, LinearMap.baseChange_tmul,
    intChainsToSimplicial_intChainsLof]
end Triangulation

end MFSet

end SymplecticGeometry

end
