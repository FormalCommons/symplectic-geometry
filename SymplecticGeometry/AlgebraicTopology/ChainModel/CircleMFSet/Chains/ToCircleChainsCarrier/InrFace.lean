/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Chains.ToCircleChainsCarrier.Inr
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Singular
import SymplecticGeometry.AlgebraicTopology.Singular.ModuleChains.SSetChainComplex
import SymplecticGeometry.CategoryTheory.ConcreteCategory.EqToHom

/-!
# The base-chain carrier chain of a generator on its faces

This file proves that the chains `SymplecticGeometry.CircleMFSet.lineBundleModelThomCap`,
$x \mapsto p_*((\iota_0)_* x ⌢ K_\sigma^* \tau)$, are natural along maps of base cells that the
model maps $K_\sigma$ see, and deduces the relation between the chains
`SymplecticGeometry.CircleMFSet.fibreFillingInrChain` of a generator of the equivariant chains of
`simplicial hE` and of its faces.

Let `σ` and `σ'` be equivariant maps over indices `i` and `j` of the base of a circle MF-set `Y`,
`φ : cell(j) → cell(i)` a continuous map, and `ρ : cell(j) × ℂ → cell(i) × ℂ` a continuous map
over `φ`, which keeps the zero section, and with $K_\sigma \circ \rho = K_{\sigma'}$. Then
$$\varphi_* \, p_*((\iota_0)_* x ⌢ K_{\sigma'}^* \tau) =
  p_*((\iota_0)_* \varphi_* x ⌢ K_\sigma^* \tau)$$
(`SymplecticGeometry.CircleMFSet.singularChains_map_lineBundleModelThomCap_apply`): since `ρ`
keeps the zero section and lies over `φ`, $\rho \circ \iota_0 = \iota_0 \circ \varphi$, and the
cap product is natural along `ρ` over `φ` (`TopPair.absolutePushforwardCapChainMap_naturality`).

For a generator `g = (f, σ)` of degree `n + 1` of the equivariant chains of `simplicial hE` and a
vertex `i`, the face of `g` opposite to `i` has the index `f ∘ dⁱ`, with
`dⁱ = PLCell.simplexFacetIncl i`, and its model map is $K_\sigma$ after $d^i \times r_i$, for the
face rotation $r_i$ (`SymplecticGeometry.CircleMFSet.lineBundleModelMap_comp_faceRotation`),
which keeps the zero section (`SymplecticGeometry.CircleMFSet.faceRotation_snd_eq_zero_iff`). So
$$(d^i)_* \, c^{\mathrm{inr}}_{g \circ d^i} = p_*((\iota_0)_* (d^i)_* D_{f \circ d^i} ⌢
  K_g^* \tau)$$
(`SymplecticGeometry.CircleMFSet.singularChains_map_simplexFacetIncl_fibreFillingInrChain`). This is
the step of the proof of [Pardon2016, Lemma 8.7.10] that compares the component on the chains of
the base of the carrier chain of a generator with those of its faces.

## Main results

* `SymplecticGeometry.CircleMFSet.singularChains_map_lineBundleModelThomCap_apply`: naturality of
  `lineBundleModelThomCap` along maps of base cells.
* `SymplecticGeometry.CircleMFSet.singularChains_map_simplexFacetIncl_fibreFillingInrChain`: the
  chain `fibreFillingInrChain` of the face of a generator opposite to a vertex, pushed forward
  along the inclusion of that face.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7, proof of
  Lemma 8.7.10
-/

public section

noncomputable section

open Bundle CategoryTheory HomologicalComplex ComplexShape TauCeti

namespace SymplecticGeometry

namespace CircleMFSet

open circleBorel

attribute [local instance] CirclePair.mulAction

section Model

variable {Y : CircleMFSet.{0}} (P : CirclePair.{0}) (R : Type) [CommRing R]
  (e : (Y.equivariantFamily (ULift.{0} circleUniversalSpace)).Section)

/-- The model map of an equivariant map cast along an equality of indices `h : j = j'` is the model
map of the equivariant map, after the identification of the cells along `h`. -/
theorem lineBundleModelMap_cast {j j' : Y.base.ι} (h : j = j')
    (σ : (Y.equivariantFamily (CirclePair.forget.obj P).fst).obj j) (x : Y.base.cell j' × ℂ) :
    lineBundleModelMap P e
        (_root_.cast (congrArg (Y.equivariantFamily (CirclePair.forget.obj P).fst).obj h) σ) x =
      lineBundleModelMap P e σ (eqToHom (congrArg Y.base.cell h.symm) x.1, x.2) := by
  subst h
  rw [cast_eq, eqToHom_apply_self]

variable {i j : Y.base.ι} (σ : (Y.equivariantFamily (CirclePair.forget.obj P).fst).obj i)
  (σ' : (Y.equivariantFamily (CirclePair.forget.obj P).fst).obj j)

/-- **Naturality of `lineBundleModelThomCap` along maps of base cells.** Let `φ` be a continuous
map from the base cell of `j` to that of `i`, and `ρ` a continuous map from
$\mathrm{cell}(j) \times \mathbb C$ to $\mathrm{cell}(i) \times \mathbb C$ over `φ` that keeps the
zero section, with $K_\sigma \circ \rho = K_{\sigma'}$. Then for a singular chain `x` of degree
`m + 2` of $\mathrm{cell}(j)$,
$\varphi_* \, p_*((\iota_0)_* x ⌢ K_{\sigma'}^* \tau) =
p_*((\iota_0)_* \varphi_* x ⌢ K_\sigma^* \tau)$. -/
theorem singularChains_map_lineBundleModelThomCap_apply
    (ρ : C(Y.base.cell j × ℂ, Y.base.cell i × ℂ)) (φ : C(Y.base.cell j, Y.base.cell i))
    (hK : (lineBundleModelMap P e σ).comp ρ = lineBundleModelMap P e σ')
    (hfst : ∀ x, (ρ x).1 = φ x.1) (hzero : ∀ q, (ρ (q, 0)).2 = 0) (m : ℕ)
    (x : ((singularChains R).obj (TopCat.of (Y.base.cell j))).X (m + 2)) :
    (((singularChains R).map (TopCat.ofHom φ)).f m).hom
        ((lineBundleModelThomCap P R e σ' m).hom x) =
      (lineBundleModelThomCap P R e σ m).hom
        ((((singularChains R).map (TopCat.ofHom φ)).f (m + 2)).hom x) := by
  -- `ρ`, `φ` and the model maps as maps of pairs with empty subspaces.
  let ρp : TopPair.ofSubset (∅ : Set (TopCat.of (Y.base.cell j × ℂ))) ⟶
      TopPair.ofSubset (∅ : Set (TopCat.of (Y.base.cell i × ℂ))) :=
    TopPair.ofSubsetMap (TopCat.ofHom ρ) (Set.mapsTo_empty _ _)
  let φp : TopPair.ofSubset (∅ : Set (TopCat.of (Y.base.cell j))) ⟶
      TopPair.ofSubset (∅ : Set (TopCat.of (Y.base.cell i))) :=
    TopPair.ofSubsetMap (TopCat.ofHom φ) (Set.mapsTo_empty _ _)
  have hsq : ρp ≫ cellFstPairMap Y i = cellFstPairMap Y j ≫ φp := by
    refine TopPair.hom_ext_of_fst _ ?_
    rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, cellFstPairMap_fst, cellFstPairMap_fst,
      TopPair.ofSubsetMap_fst, TopPair.ofSubsetMap_fst]
    exact TopCat.hom_ext (ContinuousMap.ext hfst)
  have hKp : ρp ≫ lineBundleModelPairMap P e σ = lineBundleModelPairMap P e σ' := by
    refine TopPair.hom_ext_of_fst _ ?_
    rw [TopPair.Hom.fst_comp, lineBundleModelPairMap_fst, lineBundleModelPairMap_fst,
      TopPair.ofSubsetMap_fst, ← hK]
    -- `TopCat.ofHom_comp` up to the topology of the Borel line bundle, which `rw` does not see
    -- through.
    rfl
  -- The cap product is natural along `ρ` over `φ`.
  have hnat := congr_hom (TopPair.absolutePushforwardCapChainMap_naturality (cellFstPairMap Y i)
    (ModuleCat.of R R) _ ρp (cellFstPairMap Y j) φp hsq
    ((SSet.chainComplexMap (TopCat.toSSet.map (TopPair.Hom.fst (lineBundleModelPairMap P e σ)))
      (ModuleCat.of R R)).f _ ≫ thomCochain R P)
    (d_comp_f_comp_eq_zero _ (d_comp_thomCochain R P))) (m + 2)
  rw [comp_f, comp_f] at hnat
  have hcap : TopPair.absolutePushforwardCapChainMap (cellFstPairMap Y j) (ModuleCat.of R R) _
      ((SSet.chainComplexMap (TopCat.toSSet.map (TopPair.Hom.fst ρp)) (ModuleCat.of R R)).f _ ≫
        (SSet.chainComplexMap (TopCat.toSSet.map (TopPair.Hom.fst (lineBundleModelPairMap P e σ)))
          (ModuleCat.of R R)).f _ ≫ thomCochain R P)
      (d_comp_f_comp_eq_zero _ (d_comp_f_comp_eq_zero _ (d_comp_thomCochain R P))) =
      TopPair.absolutePushforwardCapChainMap (cellFstPairMap Y j) (ModuleCat.of R R) _
      ((SSet.chainComplexMap (TopCat.toSSet.map (TopPair.Hom.fst (lineBundleModelPairMap P e σ')))
          (ModuleCat.of R R)).f _ ≫ thomCochain R P)
      (d_comp_f_comp_eq_zero _ (d_comp_thomCochain R P)) := by
    congr 1
    rw [← Category.assoc, ← comp_f, ← Functor.map_comp, ← Functor.map_comp, ← TopPair.Hom.fst_comp,
      hKp]
  rw [hcap] at hnat
  -- `ι₀ ∘ φ = ρ ∘ ι₀`.
  have hι : (singularChains R).map (TopCat.ofHom φ) ≫
      (singularChains R).map (TopCat.ofHom ((ContinuousMap.id (Y.base.cell i)).prodMk
        (ContinuousMap.const _ (0 : ℂ)))) =
      (singularChains R).map (TopCat.ofHom ((ContinuousMap.id (Y.base.cell j)).prodMk
        (ContinuousMap.const _ (0 : ℂ)))) ≫ (singularChains R).map (TopPair.Hom.fst ρp) := by
    rw [← Functor.map_comp, ← Functor.map_comp, TopPair.ofSubsetMap_fst]
    congr 1
    refine TopCat.hom_ext (ContinuousMap.ext fun q ↦ Prod.ext ?_ ?_)
    · exact (hfst (q, 0)).symm
    · exact (hzero q).symm
  have hι' := congr_hom hι (m + 2)
  rw [comp_f, comp_f] at hι'
  -- The inverses of the quotient maps onto the relative chains are natural along `φ`.
  have hinv (k : Y.base.ι)
      (y : ((TopPair.ofSubset (∅ : Set (TopCat.of (Y.base.cell k)))).singularChainComplex
        (ModuleCat.of R R)).X m) :
      (((TopPair.ofSubset (∅ : Set (TopCat.of (Y.base.cell k)))).singularChainComplexπ
        (ModuleCat.of R R)).f m).hom (((inv ((TopPair.ofSubset (∅ : Set (TopCat.of
          (Y.base.cell k)))).singularChainComplexπ (ModuleCat.of R R))).f m).hom y) = y := by
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← comp_f, IsIso.inv_hom_id, id_f,
      ModuleCat.id_apply]
  have hinv' (k : Y.base.ι) (y : ((singularChains R).obj (TopCat.of (Y.base.cell k))).X m) :
      ((inv ((TopPair.ofSubset (∅ : Set (TopCat.of (Y.base.cell k)))).singularChainComplexπ
        (ModuleCat.of R R))).f m).hom ((((TopPair.ofSubset (∅ : Set (TopCat.of
          (Y.base.cell k)))).singularChainComplexπ (ModuleCat.of R R)).f m).hom y) = y := by
    erw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← comp_f, IsIso.hom_inv_id, id_f,
      ModuleCat.id_apply]
  have hinvφ (y : ((TopPair.ofSubset (∅ : Set (TopCat.of (Y.base.cell j)))).singularChainComplex
      (ModuleCat.of R R)).X m) :
      ((inv ((TopPair.ofSubset (∅ : Set (TopCat.of (Y.base.cell i)))).singularChainComplexπ
        (ModuleCat.of R R))).f m).hom (((TopPair.singularChainComplexMap φp
          (ModuleCat.of R R)).f m).hom y) =
      (((singularChains R).map (TopCat.ofHom φ)).f m).hom
        (((inv ((TopPair.ofSubset (∅ : Set (TopCat.of (Y.base.cell j)))).singularChainComplexπ
          (ModuleCat.of R R))).f m).hom y) := by
    have h := TopPair.singularChainComplexπ_f_singularChains_map_f_apply φp
      (((inv ((TopPair.ofSubset (∅ : Set (TopCat.of (Y.base.cell j)))).singularChainComplexπ
          (ModuleCat.of R R))).f m).hom y)
    rw [hinv j] at h
    rw [← h]
    erw [hinv' i, TopPair.ofSubsetMap_fst]
  have happ (k : Y.base.ι) (σ₀ : (Y.equivariantFamily (CirclePair.forget.obj P).fst).obj k)
      (z : ((singularChains R).obj (TopCat.of (Y.base.cell k))).X (m + 2)) :
      (lineBundleModelThomCap P R e σ₀ m).hom z =
        ((inv ((TopPair.ofSubset (∅ : Set (TopCat.of (Y.base.cell k)))).singularChainComplexπ
          (ModuleCat.of R R))).f m).hom
          ((((TopPair.ofSubset (∅ : Set (TopCat.of (Y.base.cell k)))).singularChainComplex
            (ModuleCat.of R R)).extendXIso _ (i := m) (by simp)).hom.hom
          (((TopPair.absolutePushforwardCapChainMap (cellFstPairMap Y k) (ModuleCat.of R R) _
            ((SSet.chainComplexMap (TopCat.toSSet.map
              (TopPair.Hom.fst (lineBundleModelPairMap P e σ₀))) (ModuleCat.of R R)).f _ ≫
                thomCochain R P)
            (d_comp_f_comp_eq_zero _ (d_comp_thomCochain R P))).f (m + 2)).hom
          ((((TopPair.ofSubset (∅ : Set (TopCat.of (Y.base.cell k × ℂ)))).singularChainComplexπ
            (ModuleCat.of R R)).f (m + 2)).hom
          ((((singularChains R).map (TopCat.ofHom ((ContinuousMap.id (Y.base.cell k)).prodMk
            (ContinuousMap.const _ (0 : ℂ))))).f (m + 2)).hom z)))) := by
    -- Applying a composite of linear maps is applying its factors in turn (`ModuleCat.hom_comp`);
    -- `simp` cannot rewrite this, since the intermediate modules agree only up to unfolding
    -- `singularChains`.
    rw [lineBundleModelThomCap_def]
    rfl
  rw [happ i σ, happ j σ']
  erw [elementwise_of% hι', TopPair.singularChainComplexπ_f_singularChains_map_f_apply ρp,
    elementwise_of% hnat, extendMap_f _ _ (i := m) (by simp)]
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, Iso.inv_hom_id_apply]
  erw [hinvφ]

end Model

section Generator

open MulAction

variable {E : Type} [TopologicalSpace E] [MulAction Circle E] [ContinuousSMul Circle E]
  {hE : HasPrincipalOrbitBundle Circle E} (P : CirclePair.{0}) (R : Type) [CommRing R]
  (e : ((simplicial hE).equivariantFamily (ULift.{0} circleUniversalSpace)).Section)
  (τ : (simplicial hE).toMFSet.Triangulation) (hτ : τ.IsOrdered)
  (w : PLCell.circle.orientation ⊤)

/-- **The chain $c^{\mathrm{inr}}$ of a generator on its faces** [Pardon2016, §8.7, proof of
Lemma 8.7.10]. Let `g = (f, σ)` be a generator of degree `n + 1` of the equivariant chains of
`simplicial hE`, and `i` a vertex of the standard `(n + 1)`-simplex. The face of `g` opposite to
`i` has the index `f ∘ dⁱ`, where `dⁱ = PLCell.simplexFacetIncl i`; let `σ'` be its equivariant
map, cast to that index along `MFSet.singular_faceIdx_simplexFacet`. The pushforward along `dⁱ`
of the chain `fibreFillingInrChain` of `(f ∘ dⁱ, σ')` is `lineBundleModelThomCap` for `σ` of the
pushforward along `dⁱ` of the filling chain of `f ∘ dⁱ`:
$(d^i)_* \, p_*((\iota_0)_* D_{f \circ d^i} ⌢ K_{g \circ d^i}^* \tau) =
p_*((\iota_0)_* (d^i)_* D_{f \circ d^i} ⌢ K_g^* \tau)$. -/
theorem singularChains_map_simplexFacetIncl_fibreFillingInrChain {n : ℕ}
    (f : C(PLCell.simplex.{0} (n + 1), orbitRel.Quotient Circle E))
    (σ : ((simplicial hE).equivariantFamily (CirclePair.forget.obj P).fst).obj ⟨⟨n + 1⟩, f⟩)
    (i : Fin (n + 2)) (hs) :
    (((singularChains R).map (TopCat.ofHom (PLCell.simplexFacetIncl.{0} i))).f n).hom
        (fibreFillingInrChain P R e τ hτ w (f.comp (PLCell.simplexFacetIncl i))
          (_root_.cast (congrArg
              ((simplicial hE).equivariantFamily (CirclePair.forget.obj P).fst).obj
              (MFSet.singular_faceIdx_simplexFacet f i))
            ((⟨⟨⟨n + 1⟩, f⟩, PLCell.simplex_dim_top, σ⟩ :
              ((simplicial hE).equivariantFamily (CirclePair.forget.obj P).fst).Generator
                (n + 1)).face (PLCell.simplexFacet i) hs).val)) =
      (lineBundleModelThomCap P R e σ n).hom
        ((((singularChains R).map (TopCat.ofHom (PLCell.simplexFacetIncl.{0} i))).f (n + 2)).hom
          (fibreFillingChain τ hτ R w (f.comp (PLCell.simplexFacetIncl i)))) := by
  rw [fibreFillingInrChain_def]
  refine singularChains_map_lineBundleModelThomCap_apply P R e σ _
    ((faceRotation (simplicial hE) ⟨⟨n + 1⟩, f⟩ (PLCell.simplexFacet i)).comp
      (ContinuousMap.prodMap (ContinuousMap.ofClass (ConcreteCategory.hom
        (eqToHom (congrArg (simplicial hE).base.cell
          (MFSet.singular_faceIdx_simplexFacet f i).symm)))) (ContinuousMap.id ℂ)))
    (PLCell.simplexFacetIncl i) ?_ (fun x ↦ ?_) (fun q ↦ ?_) n _
  · refine ContinuousMap.ext fun x ↦ ?_
    rw [MFSet.Family.Generator.face_val,
      lineBundleModelMap_cast P e (MFSet.singular_faceIdx_simplexFacet f i),
      ← lineBundleModelMap_comp_faceRotation]
    rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply, ContinuousMap.comp_apply]
    -- The point `Prod.map (eqToHom _) id x` is `(eqToHom _ x.1, x.2)` by definition.
    rfl
  · -- The face identifications of `simplicial hE` are `PLCell.simplexFaceIso` by definition, so
    -- the first coordinate is `simplexFacetIncl i` by definition.
    rw [ContinuousMap.comp_apply, faceRotation_apply, PLCell.simplexFacetIncl_apply]
    rfl
  · exact (faceRotation_snd_eq_zero_iff _ _ _ _).mpr rfl

end Generator

end CircleMFSet

end SymplecticGeometry

end
