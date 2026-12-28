/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Triangulation.SimplexBoundary
import SymplecticGeometry.AlgebraicTopology.ChainModel.IsoOrientation.FundamentalChain
import SymplecticGeometry.AlgebraicTopology.ChainModel.Orientation.Face.FundamentalChain
import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.InducedChainMap
import TauCeti.LinearAlgebra.LinearEquiv.Basic

/-!
# The summands of one generator along the face identification of a cell

Let `τ` be an ordered triangulation of an MF-set `Y`, `a : τ.SimplexAssignment S` an assignment of
its simplices to an MF-set `S`, and `φ : F.HomAlong a G` a map of families along `a`. For a
generator `(i, x)` of `F`, the summands of the generators `(a.idx i c, φ.app i c x)` of `G` form a
linear map on the simplicial chains of the triangulation of `τ.cell i`
(`SymplecticGeometry.MFSet.Family.HomAlong.simplicialToIntChains`).

This file shows that this map is compatible with the faces of the cells
(`SymplecticGeometry.MFSet.Family.HomAlong.simplicialToIntChains_fundamentalChain`): on the
fundamental chain of an orientation `w` of a stratum `s` of `τ.cell i`, the map at `(i, x)` agrees
with the map at the face `(Y.faceIdx i s, F.res i s x)` on the fundamental chain of the top stratum
of `τ.cell (Y.faceIdx i s)`, at `w` read in the face at `s` and carried along `τ.faceIso i s`.

Both chains are images of the fundamental chain of `w` in the face of `τ.cell i` at `s`, under the
chain maps of the inclusion of vertices (`SymplecticGeometry.PLCell.map_fundamentalChain_face`)
and of `τ.vertexEquiv i s` (`SymplecticGeometry.PLCell.Iso.map_fundamentalChain`), which is
increasing on the simplices of the face as `τ` is ordered. On each simplex of the face the two
summands agree
(`SymplecticGeometry.MFSet.Family.HomAlong.intChainsLof_mk_app_faceOrderIso`). The proof follows
the same two steps as `SymplecticGeometry.MFSet.fundamentalSimplicialChain_comp_iso` and
`SymplecticGeometry.MFSet.fundamentalSimplicialChain_comp_val`, which carry fundamental simplicial
chains along isomorphisms of cells and inclusions of faces, on simplicial chains in place of
singular ones.

## Main results

* `SymplecticGeometry.MFSet.Family.HomAlong.simplicialToIntChains_fundamentalChain`: for `τ`
  ordered, the summands of a generator on the fundamental chain of a stratum of its cell are those
  of its face at that stratum on the fundamental chain of the top stratum of the cell of the face.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7, proof of
  Lemma 8.7.7 (numbered as in arXiv:1309.2370v6)
-/

public section

noncomputable section

open TauCeti.SetLike

namespace SymplecticGeometry

universe u v v'

namespace MFSet

open PLCell PLCell.CylinderIdx AbstractSimplicialComplex
open TauCeti (OrderedSimplicialChain)

variable {Y S : MFSet.{u}} {τ : Y.Triangulation}

namespace Family.HomAlong

variable {a : τ.SimplexAssignment S} {F : Family.{u, v} Y} {G : Family.{u, v'} S}

/-- The summands of the generator `(i, x)` on a chain of the face of `τ.cell i` at `s`, pushed to
`τ.cell i` along a simplicial map `f` of the inclusion of vertices, are those of the generator
`(Y.faceIdx i s, F.res i s x)` on the chain pushed to `τ.cell (Y.faceIdx i s)` along a simplicial
map `g` of `τ.vertexEquiv i s`, for `τ` ordered. -/
private theorem simplicialToIntChains_comp_map_faceVertexEmb (hτ : τ.IsOrdered)
    (φ : F.HomAlong a G) (i : Y.ι) (s : (τ.cell i).Idx) (x : F.obj i) (n : ℕ)
    (f : PreAbstractSimplicialComplex.SimplicialMap
      ((τ.cell i).face s).triangulation.K.toPreAbstractSimplicialComplex
      (τ.cell i).triangulation.K.toPreAbstractSimplicialComplex)
    (hf : ⇑f = (τ.cell i).faceVertexEmb s)
    (g : PreAbstractSimplicialComplex.SimplicialMap
      ((τ.cell i).face s).triangulation.K.toPreAbstractSimplicialComplex
      (τ.cell (Y.faceIdx i s)).triangulation.K.toPreAbstractSimplicialComplex)
    (hg : ⇑g = τ.vertexEquiv i s) :
    φ.simplicialToIntChains i x n ∘ₗ OrderedSimplicialChain.map ℤ f n =
      φ.simplicialToIntChains (Y.faceIdx i s) (F.res i s x) n ∘ₗ
        OrderedSimplicialChain.map ℤ g n := by
  refine Finsupp.lhom_ext fun c r => ?_
  have h1 : StrictMonoOn f (c.val.val : Set _) :=
    hf ▸ strictMono_faceVertexEmb.strictMonoOn _
  have h2 : StrictMonoOn g (c.val.val : Set _) := hg ▸ τ.isOrdered_def.mp hτ i s c.val.prop
  rw [LinearMap.comp_apply, LinearMap.comp_apply,
    OrderedSimplicialChain.map_single_of_strictMonoOn _ c h1,
    OrderedSimplicialChain.map_single_of_strictMonoOn _ c h2, simplicialToIntChains_single,
    simplicialToIntChains_single]
  congr 1
  -- The image `ρ` of `c` in `τ.cell i` lies in the subcomplex of `s`, `c` is the simplex of the
  -- face that `ρ` comes from, and the image of `c` in `τ.cell (Y.faceIdx i s)` is the image of
  -- `ρ` under `τ.faceIso i s`.
  set ρ := (c.map f h1.injOn).val with hρ
  have hρv : ρ.val = c.val.val.map ((τ.cell i).faceVertexEmb s) := by
    rw [hρ, RealizationCell.map_face,
      TauCeti.PreAbstractSimplicialComplex.SimplicialMap.coe_faceOrderHom_apply, hf,
      Finset.map_eq_image]
  have hc : (atOne ρ : (τ.cell i).CylinderIdx) ≤ interval s :=
    atOne_le_interval_iff.mpr (hρv ▸ (mem_face_triangulation_K_iff _).mp c.val.prop)
  have hpre : facePreimage ρ.val (atOne_le_interval_iff.mp hc) = c.val := by
    -- `ρ.val` also occurs in the type of the membership proof, so that proof is
    -- generalized before `ρ.val` is rewritten to the image of `c`.
    generalize atOne_le_interval_iff.mp hc = h
    revert h
    rw [hρv]
    exact facePreimage_map_coe _
  have hmono : StrictMonoOn (τ.vertexEquiv i s)
      ((facePreimage ρ.val (atOne_le_interval_iff.mp hc)).val : Set _) := by
    rw [hpre]
    exact τ.isOrdered_def.mp hτ i s c.val.prop
  have himg : Iso.faceOrderIso (τ.faceIso i s) (τ.vertexEquiv i s) (τ.realizes_faceIso i s)
      (facePreimage ρ.val (atOne_le_interval_iff.mp hc)) = (c.map g h2.injOn).val :=
    Subtype.ext (by
      rw [hpre, Iso.faceOrderIso_apply_val, RealizationCell.map_face,
        TauCeti.PreAbstractSimplicialComplex.SimplicialMap.coe_faceOrderHom_apply, hg,
        Finset.map_eq_image, Equiv.coe_toEmbedding])
  have hn := a.dim_top_cell_idx_of_card_eq _ (himg ▸ (c.map g h2.injOn).prop)
  -- The summands of a generator at two equal simplices agree.
  have heq : ∀ (σ σ' : Face (τ.cell (Y.faceIdx i s)).triangulation.K) (_ : σ = σ')
      (hσ : (S.cell (a.idx _ σ)).dim ⊤ = n) (hσ' : (S.cell (a.idx _ σ')).dim ⊤ = n),
      G.intChainsLof (Generator.mk _ hσ (φ.app _ σ (F.res i s x)))
          ((a.iso _ σ).orientationEquiv (OrderIso.map_top _) (stdSimplexOrientation ⊤)) =
        G.intChainsLof (Generator.mk _ hσ' (φ.app _ σ' (F.res i s x)))
          ((a.iso _ σ').orientationEquiv (OrderIso.map_top _) (stdSimplexOrientation ⊤)) := by
    rintro σ _ rfl _ _
    rfl
  rw [← intChainsLof_mk_app_faceOrderIso φ i s hc hmono hn
      (a.dim_top_cell_idx_of_card_eq _ (c.map f h1.injOn).prop) x,
    heq _ _ himg hn (a.dim_top_cell_idx_of_card_eq _ (c.map g h2.injOn).prop)]

/-- **The summands of one generator along a face identification.** Let `τ` be ordered, and `s` a
stratum of `τ.cell i` of dimension `n`. The summands of the generator `(i, x)` along `φ` on the
fundamental chain of `w` in the orientation module of `s` are the summands of the face
`(Y.faceIdx i s, F.res i s x)` of that generator on the fundamental chain of the top stratum of
`τ.cell (Y.faceIdx i s)`, at the orientation `w` read in the face of `τ.cell i` at `s` and carried
along `τ.faceIso i s`. -/
theorem simplicialToIntChains_fundamentalChain (hτ : τ.IsOrdered) (φ : F.HomAlong a G)
    (i : Y.ι) (s : (τ.cell i).Idx) (x : F.obj i) {n : ℕ} (hn : (τ.cell i).dim s = n)
    (w : (τ.cell i).orientation s) :
    φ.simplicialToIntChains i x n
        (LinearEquiv.cast (R := ℤ) (M := OrderedSimplicialChain (τ.cell i).triangulation.K ℤ) hn
          ((τ.cell i).fundamentalChain s w)) =
      φ.simplicialToIntChains (Y.faceIdx i s) (F.res i s x) n
        (LinearEquiv.cast (R := ℤ)
          (M := OrderedSimplicialChain (τ.cell (Y.faceIdx i s)).triangulation.K ℤ)
          (by rw [← (Iso.idxIso (τ.faceIso i s)).map_top, Iso.dim_idxIso]; exact hn)
          ((τ.cell (Y.faceIdx i s)).fundamentalChain ⊤
            ((τ.faceIso i s).orientationEquiv (Iso.idxIso _).map_top
              (((τ.cell i).faceOrientationEquiv s ⊤).symm w)))) := by
  obtain ⟨f, hf⟩ : ∃ f : PreAbstractSimplicialComplex.SimplicialMap
      ((τ.cell i).face s).triangulation.K.toPreAbstractSimplicialComplex
      (τ.cell i).triangulation.K.toPreAbstractSimplicialComplex,
      ⇑f = (τ.cell i).faceVertexEmb s :=
    ⟨_, (realizes_faceVertexEmb (X := τ.cell i) (s := s)).coe_simplicialMap⟩
  obtain ⟨g, hg⟩ : ∃ g : PreAbstractSimplicialComplex.SimplicialMap
      ((τ.cell i).face s).triangulation.K.toPreAbstractSimplicialComplex
      (τ.cell (Y.faceIdx i s)).triangulation.K.toPreAbstractSimplicialComplex,
      ⇑g = τ.vertexEquiv i s :=
    ⟨_, (τ.realizes_faceIso i s).coe_simplicialMap⟩
  -- Both fundamental chains are images of the fundamental chain of `w` read in the face at `s`.
  obtain ⟨w, rfl⟩ : ∃ w', (τ.cell i).faceOrientationEquiv s ⊤ w' = w :=
    ⟨_, LinearEquiv.apply_symm_apply _ w⟩
  rw [LinearEquiv.symm_apply_apply]
  -- The degree of the face is that of `s` by definition (`PLCell.face_dim`).
  have hfn : ((τ.cell i).face s).dim ⊤ = n := (face_dim _).trans hn
  have hA : LinearEquiv.cast (R := ℤ) (M := OrderedSimplicialChain _ ℤ) hn
      ((τ.cell i).fundamentalChain s ((τ.cell i).faceOrientationEquiv s ⊤ w)) =
      OrderedSimplicialChain.map ℤ f n (LinearEquiv.cast (R := ℤ)
        (M := OrderedSimplicialChain _ ℤ) hfn (((τ.cell i).face s).fundamentalChain ⊤ w)) := by
    rw [OrderedSimplicialChain.map_cast, map_fundamentalChain_face s f hf]
    -- The two casts start from `(τ.cell i).dim s` and `((τ.cell i).face s).dim ⊤`, equal by
    -- definition, so they agree only up to unfolding `PLCell.face_dim`.
    rfl
  have hB : LinearEquiv.cast (R := ℤ) (M := OrderedSimplicialChain _ ℤ)
      (by rw [← (Iso.idxIso (τ.faceIso i s)).map_top, Iso.dim_idxIso]; exact hn)
      ((τ.cell (Y.faceIdx i s)).fundamentalChain ⊤
        ((τ.faceIso i s).orientationEquiv (Iso.idxIso _).map_top w)) =
      OrderedSimplicialChain.map ℤ g n (LinearEquiv.cast (R := ℤ)
        (M := OrderedSimplicialChain _ ℤ) hfn (((τ.cell i).face s).fundamentalChain ⊤ w)) := by
    rw [OrderedSimplicialChain.map_cast,
      Iso.map_fundamentalChain (τ.faceIso i s) (φ := (τ.vertexEquiv i s).toEmbedding)
        (τ.realizes_faceIso i s) g hg
        (fun σ hσ => τ.isOrdered_def.mp hτ i s (subcomplex_le _ ⊤ hσ)) (Iso.idxIso _).map_top w,
      LinearEquiv.cast_cast]
  rw [hA, hB]
  exact LinearMap.congr_fun
    (simplicialToIntChains_comp_map_faceVertexEmb hτ φ i s x n f hf g hg) _

end Family.HomAlong

end MFSet

end SymplecticGeometry

end
