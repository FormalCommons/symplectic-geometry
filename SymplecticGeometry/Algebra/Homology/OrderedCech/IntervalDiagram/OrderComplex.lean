/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Homology.Additive
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.MapEquiv
public import TauCeti.Algebra.Homology.OrderedCech.IntervalDiagram
public import TauCeti.AlgebraicTopology.SimplicialComplex.ChainComplex
public import TauCeti.AlgebraicTopology.SimplicialComplex.OrderComplex
import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Basic
import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.ChainComplex

/-!
# The flag complex of a constant interval diagram

Let `S` be a partially ordered set, `R` a commutative ring and `G` an `R`-module. The flag complex
`TauCeti.IntervalDiagram.flagComplex` of the constant interval diagram with value `G` has, in
degree `p`, one copy of `G` for each flag `s₀ < ⋯ < sₚ` of `S`, and its differential is the
alternating sum of the deletions of a vertex, with identity arrows. These are the simplicial
chains of the nerve of `S` with coefficients in `G`. This file makes that precise.

The nerve of `S` is Tau Ceti's order complex `TauCeti.AbstractSimplicialComplex.orderComplex S`.
Ordered simplicial chains need a linear order on the vertices, and flags are finite sets of
`LinearExtension S`, so the order complex is relabelled along `TauCeti.linearExtensionEquiv` with
`AbstractSimplicialComplex.mapEquiv`; this is `TauCeti.IntervalDiagram.flagOrderComplex S`. Its
faces are exactly the flags (`TauCeti.IntervalDiagram.mem_flagOrderComplex_iff`). Both complexes
list the vertices of a flag in the order of `LinearExtension S`, which on a flag is that of `S`
(`TauCeti.IntervalDiagram.IsFlag.le_iff`), so the deletion of the `k`-th vertex has the sign
`(-1) ^ k` in both (`TauCeti.IntervalDiagram.flagComplex_d_constFlagComplexXHom`).

Tau Ceti's ordered simplicial chain complex `TauCeti.orderedSimplicialChainComplex` has
coefficients in the ring `R`; the chains with coefficients in `G` are its image under the functor
`- ⊗[R] G`, applied in each degree (`CategoryTheory.Functor.mapHomologicalComplex`). Mathlib's
tensor product of modules is a monoidal structure on `ModuleCat.{u} R` only for `R : Type u`, so
`S`, `R` and `G` live in one universe.

## Main definitions

* `TauCeti.IntervalDiagram.flagOrderComplex`: the order complex of `S` on the vertices
  `LinearExtension S`.
* `TauCeti.IntervalDiagram.constFlagComplexIso`: the isomorphism of chain complexes between the
  flag complex of the constant interval diagram with value `G` and the ordered simplicial chains
  of `flagOrderComplex S` tensored with `G`.

## Main results

* `TauCeti.IntervalDiagram.mem_flagOrderComplex_iff`: the faces of `flagOrderComplex S` are the
  flags.
* `TauCeti.IntervalDiagram.flagComplexι_constFlagComplexIso_hom_f`: the isomorphism sends the
  summand `G` of a flag `s` to the chains `c ⊗ₜ g` on the cell `c` with vertex set `s`.
* `TauCeti.IntervalDiagram.constFlagComplexIso_inv_f_tmul`: its inverse sends `r • c ⊗ₜ g` to
  `r • g` in the summand of the vertex set of `c`.
* `TauCeti.IntervalDiagram.constFlagComplexIso_hom_naturality`: the isomorphism is natural in `G`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix A.7.
* [A. Hatcher, *Algebraic Topology*][Hatcher2002], Section 2.1.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite Finset TensorProduct

universe u

namespace TauCeti

namespace IntervalDiagram

variable (S : Type u) [PartialOrder S]

/-- The order complex of a partially ordered set `S`, with its vertices relabelled as the
elements of the linear extension `LinearExtension S`: a finite set of `LinearExtension S` is a face
exactly when it is nonempty and its elements are pairwise comparable in `S`, that is, when it is a
flag (`TauCeti.IntervalDiagram.mem_flagOrderComplex_iff`). -/
def flagOrderComplex : _root_.AbstractSimplicialComplex (LinearExtension S) :=
  (AbstractSimplicialComplex.orderComplex S).mapEquiv linearExtensionEquiv

lemma flagOrderComplex_def :
    flagOrderComplex S =
      (AbstractSimplicialComplex.orderComplex S).mapEquiv linearExtensionEquiv := (rfl)

variable {S}

/-- The faces of the relabelled order complex of `S` are the flags of `S`. -/
@[simp]
lemma mem_flagOrderComplex_iff {s : Finset (LinearExtension S)} :
    s ∈ flagOrderComplex S ↔ IsFlag s := by
  classical
  rw [flagOrderComplex_def, _root_.AbstractSimplicialComplex.mem_mapEquiv_iff_image_symm_mem,
    AbstractSimplicialComplex.mem_orderComplex_iff', coe_linearExtensionEquiv_symm]
  simp only [image_nonempty, mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  exact ⟨fun h ↦ ⟨h.1, h.2⟩, fun h ↦ ⟨h.nonempty, h.total⟩⟩

/-- The cell of `flagOrderComplex S` with vertex set a flag `s` with `p + 1` vertices. -/
def flagCell {p : ℕ} {s : Finset (LinearExtension S)} (hs : IsFlag s) (hp : #s = p + 1) :
    _root_.AbstractSimplicialComplex.RealizationCell (flagOrderComplex S) p :=
  ⟨⟨s, mem_flagOrderComplex_iff.2 hs⟩, hp⟩

@[simp]
lemma flagCell_val_val {p : ℕ} {s : Finset (LinearExtension S)} (hs : IsFlag s)
    (hp : #s = p + 1) : (flagCell hs hp).val.val = s := (rfl)

/-- The vertex set of a cell of `flagOrderComplex S` is a flag. -/
lemma isFlag_cell {p : ℕ}
    (c : _root_.AbstractSimplicialComplex.RealizationCell (flagOrderComplex S) p) :
    IsFlag c.val.val :=
  mem_flagOrderComplex_iff.1 c.val.property

/-- Every cell of `flagOrderComplex S` is the cell of its vertex set. -/
@[simp]
lemma flagCell_val_val_eq {p : ℕ}
    (c : _root_.AbstractSimplicialComplex.RealizationCell (flagOrderComplex S) p) :
    flagCell (isFlag_cell c) c.property = c := (rfl)

variable {R : Type u} [CommRing R] {G : ModuleCat.{u} R}

/-- The summand `G` of a flag `s` with `p + 1` vertices goes to the chains `c ⊗ₜ g` on the cell
`c` with vertex set `s`: the degree `p` component of `constFlagComplexIso`, before the
identification of the modules of ordered chains with the terms of Tau Ceti's complex. -/
def constFlagComplexXHom (p : ℕ) :
    (flagComplex ((Functor.const (NonemptyInterval S)ᵒᵖ).obj G)).X p ⟶
      ModuleCat.of R (TauCeti.OrderedSimplicialChain (flagOrderComplex S) R p ⊗[R] G) :=
  flagComplexDesc _ fun _ hs hp ↦
    ModuleCat.ofHom (TensorProduct.mk R _ G (Finsupp.single (flagCell hs hp) (1 : R)))

@[reassoc (attr := simp)]
lemma flagComplexι_constFlagComplexXHom {p : ℕ} {s : Finset (LinearExtension S)}
    (hs : IsFlag s) (hp : #s = p + 1) :
    flagComplexι ((Functor.const (NonemptyInterval S)ᵒᵖ).obj G) hs hp ≫
        constFlagComplexXHom p =
      ModuleCat.ofHom (TensorProduct.mk R _ G (Finsupp.single (flagCell hs hp) (1 : R))) :=
  flagComplexι_flagComplexDesc _ _ hs hp

/-- The inverse of `constFlagComplexXHom`: `r • c ⊗ₜ g` goes to `r • g` in the summand of the
vertex set of the cell `c`. -/
def constFlagComplexXInv (p : ℕ) :
    ModuleCat.of R (TauCeti.OrderedSimplicialChain (flagOrderComplex S) R p ⊗[R] G) ⟶
      (flagComplex ((Functor.const (NonemptyInterval S)ᵒᵖ).obj G)).X p :=
  ModuleCat.ofHom <| TensorProduct.lift <| Finsupp.lsum R fun c ↦
    LinearMap.toSpanSingleton R _
      (flagComplexι ((Functor.const (NonemptyInterval S)ᵒᵖ).obj G) (isFlag_cell c)
        c.property).hom

lemma constFlagComplexXInv_def (p : ℕ) :
    constFlagComplexXInv (S := S) (G := G) p =
      ModuleCat.ofHom (TensorProduct.lift <| Finsupp.lsum R fun c ↦
        LinearMap.toSpanSingleton R _
          (flagComplexι ((Functor.const (NonemptyInterval S)ᵒᵖ).obj G) (isFlag_cell c)
            c.property).hom) := (rfl)

/-- The inverse of `constFlagComplexXHom` sends `r • c ⊗ₜ g`, for the cell `c` of a flag `s`, to
`r • g` in the summand of `s`. Every cell is the cell of its vertex set
(`TauCeti.IntervalDiagram.flagCell_val_val_eq`). -/
-- The types of the coercion are given as `simp` reduces them before it tries post-lemmas: at
-- the types with `ModuleCat.of` objects that elaboration gives, the lemma would never fire.
@[simp]
lemma constFlagComplexXInv_tmul {p : ℕ} {s : Finset (LinearExtension S)} (hs : IsFlag s)
    (hp : #s = p + 1) (r : R) (g : G) :
    DFunLike.coe (F := TauCeti.OrderedSimplicialChain (flagOrderComplex S) R p ⊗[R] G →ₗ[R]
        (flagComplex ((Functor.const (NonemptyInterval S)ᵒᵖ).obj G)).X p)
        (constFlagComplexXInv p).hom (Finsupp.single (flagCell hs hp) r ⊗ₜ g) =
      (flagComplexι ((Functor.const (NonemptyInterval S)ᵒᵖ).obj G) hs hp).hom (r • g) := by
  rw [constFlagComplexXInv_def, ModuleCat.hom_ofHom, TensorProduct.lift.tmul, Finsupp.lsum_single,
    LinearMap.toSpanSingleton_apply, LinearMap.smul_apply, map_smul]
  -- the cell of `s` has vertex set `s` by definition
  rfl

/-- The degree `p` term of the flag complex of the constant interval diagram with value `G` is
the module of ordered `p`-chains of `flagOrderComplex S` tensored with `G`. -/
def constFlagComplexXIso (p : ℕ) :
    (flagComplex ((Functor.const (NonemptyInterval S)ᵒᵖ).obj G)).X p ≅
      ModuleCat.of R (TauCeti.OrderedSimplicialChain (flagOrderComplex S) R p ⊗[R] G) where
  hom := constFlagComplexXHom p
  inv := constFlagComplexXInv p
  hom_inv_id := by
    refine flagComplex_hom_ext _ fun s hs hp ↦ ?_
    rw [flagComplexι_constFlagComplexXHom_assoc, Category.comp_id]
    ext g
    rw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom]
    exact (constFlagComplexXInv_tmul (G := G) hs hp 1 g).trans (by rw [one_smul])
  inv_hom_id := by
    refine ModuleCat.hom_ext (TensorProduct.ext' fun x g ↦ ?_)
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp_all [TensorProduct.add_tmul]
    | single c r =>
      rw [← flagCell_val_val_eq c, ModuleCat.hom_comp, LinearMap.comp_apply,
        constFlagComplexXInv_tmul, ← LinearMap.comp_apply, ← ModuleCat.hom_comp,
        flagComplexι_constFlagComplexXHom]
      simp [TensorProduct.smul_tmul']

@[simp]
lemma constFlagComplexXIso_hom (p : ℕ) :
    (constFlagComplexXIso (S := S) (G := G) p).hom = constFlagComplexXHom p := (rfl)

@[simp]
lemma constFlagComplexXIso_inv (p : ℕ) :
    (constFlagComplexXIso (S := S) (G := G) p).inv = constFlagComplexXInv p := (rfl)

/-- The face of the cell of a flag `s` that deletes the vertex at the position of `v` in
increasing order is the cell of `s` with `v` removed. -/
lemma face_flagCell {p : ℕ} {s : Finset (LinearExtension S)} (hs : IsFlag s)
    (hp : #s = p + 1 + 1) (v : s) :
    (flagCell hs hp).face ((s.orderIsoOfFin hp).symm v) =
      flagCell (hs.erase (by omega) v)
        (by rw [card_erase_of_mem v.property, hp, Nat.add_sub_cancel]) :=
  _root_.AbstractSimplicialComplex.RealizationCell.ext
    ((flagCell hs hp).face_val_orderIsoOfFin_symm v)

/-- Under `constFlagComplexXHom`, the differential of the flag complex of the constant interval
diagram with value `G` is the ordered simplicial boundary tensored with `G`. -/
@[reassoc]
lemma flagComplex_d_constFlagComplexXHom (p : ℕ) :
    (flagComplex ((Functor.const (NonemptyInterval S)ᵒᵖ).obj G)).d (p + 1) p ≫
        constFlagComplexXHom p =
      constFlagComplexXHom (G := G) (p + 1) ≫
        ModuleCat.ofHom ((OrderedSimplicialChain.boundary R p).rTensor G) := by
  refine flagComplex_hom_ext _ fun s hs hp ↦ ?_
  rw [flagComplexι_d_assoc, flagComplexι_constFlagComplexXHom_assoc, Preadditive.sum_comp]
  refine ModuleCat.hom_ext (LinearMap.ext fun (g : G) ↦ ?_)
  simp only [Preadditive.zsmul_comp, Category.assoc, flagComplexι_constFlagComplexXHom]
  dsimp only [Functor.const_obj_obj, Functor.const_obj_map]
  simp only [Category.id_comp, ModuleCat.hom_sum, ModuleCat.hom_zsmul, LinearMap.sum_apply,
    LinearMap.smul_apply, ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply,
    TensorProduct.mk_apply, LinearMap.rTensor_tmul,
    OrderedSimplicialChain.boundary_single_eq_sum_vertices, TensorProduct.sum_tmul,
    TensorProduct.smul_tmul']
  refine Fintype.sum_congr _ _ fun v ↦ ?_
  rw [← Int.cast_smul_eq_zsmul R]
  push_cast
  -- the faces agree by `face_flagCell`; `rw` cannot use it, since the goal states the vertex `v`
  -- of `s` as one of `(flagCell hs hp).val.val`, which is `s` only by `flagCell_val_val`
  exact congr((_ • Finsupp.single $((face_flagCell hs hp v).symm) 1) ⊗ₜ[R] g)

variable (S R G)

/-- The terms of Tau Ceti's ordered simplicial chain complex of `flagOrderComplex S`, tensored
with `G`, are the modules of ordered chains tensored with `G`. -/
def tensorOrderedChainXIso (p : ℕ) :
    ModuleCat.of R (TauCeti.OrderedSimplicialChain (flagOrderComplex S) R p ⊗[R] G) ≅
      (((tensorRight G).mapHomologicalComplex _).obj
        (orderedSimplicialChainComplex (flagOrderComplex S) R)).X p :=
  (tensorRight G).mapIso (eqToIso (orderedSimplicialChainComplex_X R p).symm)

lemma tensorOrderedChainXIso_hom (p : ℕ) :
    (tensorOrderedChainXIso S R G p).hom =
      (tensorRight G).map (eqToHom (orderedSimplicialChainComplex_X R p).symm) := (rfl)

lemma tensorOrderedChainXIso_inv (p : ℕ) :
    (tensorOrderedChainXIso S R G p).inv =
      (tensorRight G).map (eqToHom (orderedSimplicialChainComplex_X R p)) := (rfl)

/-- Under `tensorOrderedChainXIso`, the differential of Tau Ceti's ordered simplicial chain complex
tensored with `G` is the ordered simplicial boundary tensored with `G`. -/
lemma tensorOrderedChainXIso_hom_d (p : ℕ) :
    (tensorOrderedChainXIso S R G (p + 1)).hom ≫
        (((tensorRight G).mapHomologicalComplex _).obj
          (orderedSimplicialChainComplex (flagOrderComplex S) R)).d (p + 1) p =
      ModuleCat.ofHom ((OrderedSimplicialChain.boundary R p).rTensor G) ≫
        (tensorOrderedChainXIso S R G p).hom := by
  simp only [tensorOrderedChainXIso_hom, Functor.mapHomologicalComplex_obj_d,
    orderedSimplicialChainComplex_d, ← Functor.map_comp,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [Functor.map_comp, ← (ModuleCat.hom_ext (by simp [ModuleCat.hom_whiskerRight]) :
    ModuleCat.ofHom ((OrderedSimplicialChain.boundary R p).rTensor G) =
      (tensorRight G).map (ModuleCat.ofHom (OrderedSimplicialChain.boundary R p)))]

/-- The flag complex of the constant interval diagram with value `G` on a partially ordered set
`S` is isomorphic to the ordered simplicial chain complex of the order complex of `S`, with
coefficients in `G`: Tau Ceti's complex `orderedSimplicialChainComplex (flagOrderComplex S) R`
tensored with `G` in each degree. In degree `p`, the summand `G` of a flag `s` with `p + 1`
vertices goes to the chains `c ⊗ₜ g` on the cell `c` with vertex set `s`
(`TauCeti.IntervalDiagram.flagComplexι_constFlagComplexIso_hom_f`), and the isomorphism is natural
in `G` (`TauCeti.IntervalDiagram.constFlagComplexIso_hom_naturality`). -/
def constFlagComplexIso :
    flagComplex ((Functor.const (NonemptyInterval S)ᵒᵖ).obj G) ≅
      ((tensorRight G).mapHomologicalComplex _).obj
        (orderedSimplicialChainComplex (flagOrderComplex S) R) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun p ↦ constFlagComplexXIso p ≪≫ tensorOrderedChainXIso S R G p) <| by
    rintro _ p rfl
    rw [Iso.trans_hom, Iso.trans_hom, Category.assoc, tensorOrderedChainXIso_hom_d]
    exact (flagComplex_d_constFlagComplexXHom_assoc p _).symm

lemma constFlagComplexIso_hom_f (p : ℕ) :
    (constFlagComplexIso S R G).hom.f p =
      constFlagComplexXHom p ≫ (tensorOrderedChainXIso S R G p).hom := (rfl)

lemma constFlagComplexIso_inv_f (p : ℕ) :
    (constFlagComplexIso S R G).inv.f p =
      (tensorOrderedChainXIso S R G p).inv ≫ constFlagComplexXInv p := (rfl)

/-- In degree `p`, `constFlagComplexIso` sends the summand `G` of a flag `s` with `p + 1` vertices
to the chains `c ⊗ₜ g` on the cell `c` with vertex set `s`. -/
@[reassoc (attr := simp)]
lemma flagComplexι_constFlagComplexIso_hom_f {p : ℕ} {s : Finset (LinearExtension S)}
    (hs : IsFlag s) (hp : #s = p + 1) :
    flagComplexι ((Functor.const (NonemptyInterval S)ᵒᵖ).obj G) hs hp ≫
        (constFlagComplexIso S R G).hom.f p =
      ModuleCat.ofHom (TensorProduct.mk R _ G (Finsupp.single (flagCell hs hp) (1 : R))) ≫
        (tensorOrderedChainXIso S R G p).hom := by
  rw [constFlagComplexIso_hom_f, flagComplexι_constFlagComplexXHom_assoc]

/-- In degree `p`, the inverse of `constFlagComplexIso` sends `r • c ⊗ₜ g`, for the cell `c` of a
flag `s` with `p + 1` vertices, to `r • g` in the summand of `s`. -/
lemma constFlagComplexIso_inv_f_tmul {p : ℕ} {s : Finset (LinearExtension S)} (hs : IsFlag s)
    (hp : #s = p + 1) (r : R) (g : G) :
    ((constFlagComplexIso S R G).inv.f p).hom
        ((tensorOrderedChainXIso S R G p).hom.hom (Finsupp.single (flagCell hs hp) r ⊗ₜ g)) =
      (flagComplexι ((Functor.const (NonemptyInterval S)ᵒᵖ).obj G) hs hp).hom (r • g) := by
  rw [constFlagComplexIso_inv_f, ← LinearMap.comp_apply, ← ModuleCat.hom_comp,
    Iso.hom_inv_id_assoc]
  exact constFlagComplexXInv_tmul hs hp r g

/-- The isomorphism `constFlagComplexIso` is natural in the module of coefficients `G`. -/
@[reassoc]
lemma constFlagComplexIso_hom_naturality {G G' : ModuleCat.{u} R} (f : G ⟶ G') :
    flagComplexMap ((Functor.const (NonemptyInterval S)ᵒᵖ).map f) ≫
        (constFlagComplexIso S R G').hom =
      (constFlagComplexIso S R G).hom ≫
        (NatTrans.mapHomologicalComplex ((tensoringRight _).map f) _).app
          (orderedSimplicialChainComplex (flagOrderComplex S) R) := by
  ext p : 1
  refine flagComplex_hom_ext _ fun s hs hp ↦ ?_
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, flagComplexι_flagComplexMap_f_assoc,
    flagComplexι_constFlagComplexIso_hom_f, flagComplexι_constFlagComplexIso_hom_f_assoc,
    NatTrans.mapHomologicalComplex_app_f, Functor.const_map_app]
  simp only [tensorOrderedChainXIso_hom, Functor.flip_obj_map,
    Functor.flip_map_app, curriedTensor_obj_map, curriedTensor_map_app]
  rw [← whisker_exchange, ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ _) (ModuleCat.hom_ext (LinearMap.ext fun (g : G) ↦ ?_))
  simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply,
    ModuleCat.hom_whiskerLeft]
  exact (LinearMap.lTensor_tmul _ _ _ _).symm

end IntervalDiagram

end TauCeti
