/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.NodalGluing.SerreGraph
public import TauCeti.AlgebraicTopology.Singular.SurfaceGenus
public import TauCeti.Combinatorics.Graph.Serre.Between
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.SerreGraph
import SymplecticGeometry.AlgebraicTopology.Singular.SurfaceGenus
import SymplecticGeometry.Combinatorics.Graph.Serre.Between
import TauCeti.Geometry.Manifold.ContMDiff.Sigma

/-!
# Isomorphisms of nodal curves on the components and on the Serre graph

Complements to Tau Ceti's isomorphisms `TauCeti.NodalGluing.Iso` of nodal curves presented by
flag-pair data, when the normalization components are connected.

An isomorphism `e` carries the component `i` onto the component `e.vertexEquiv i`, and its
restriction is a diffeomorphism `e.componentDiffeomorph i : X i ≃ₘ^n⟮I, I⟯ X' (e.vertexEquiv i)`;
over `ℂ` with `n = ∞` it is a biholomorphism. Hence a component and its image have the same
genus `TauCeti.surfaceGenus`, a homotopy invariant. The construction follows Tau Ceti's
`Diffeomorph.sigmaFiber`, which restricts a diffeomorphism of disjoint unions that fixes every
index, with the index moved by `e.vertexEquiv`.

An isomorphism also gives an isomorphism of Serre graphs, `e.toSerreGraphIso`, by the component
map on the vertices and the branch map on the darts. This extends Tau Ceti's
`TauCeti.NodalGluing.Aut.toSerreGraphAut` from automorphisms to isomorphisms between two curves:
it takes identities, inverses and composites to the same, and on an automorphism it is
`toSerreGraphAut` (`TauCeti.NodalGluing.Aut.toSerreGraphAut_apply`).

Conversely, an isomorphism `φ` of the Serre graphs of two curves, not necessarily induced by an
isomorphism of the curves, has a node map `edgeEquivOfSerreGraphIso φ`: the node of a dart goes to
the node of its image, which does not depend on the dart, since `φ` commutes with the reversal.
This follows Tau Ceti's construction of `TauCeti.NodalGluing.Iso.edgeEquiv` from the branch map.

## Main definitions

* `TauCeti.NodalGluing.Iso.componentDiffeomorph`: the restriction of an isomorphism to a component.
* `TauCeti.NodalGluing.Iso.toSerreGraphIso`: the isomorphism of Serre graphs that an isomorphism of
  nodal curves induces.
* `TauCeti.NodalGluing.edgeEquivOfSerreGraphIso`: the bijection of nodes that an isomorphism of
  Serre graphs of flag-pair data induces.

## Main results

* `TauCeti.NodalGluing.Iso.surfaceGenus_vertexEquiv`: an isomorphism keeps the genus of each
  component.
* `TauCeti.NodalGluing.Iso.comp_apply_fstPoint_eq_comp_apply_sndPoint`: a map that agrees at the
  two points of each node of the target agrees, after precomposition with an isomorphism, at the
  two points of each node of the source.
* `TauCeti.NodalGluing.fst_equivE`: an isomorphism of Serre graphs lies over its node map, and
  `TauCeti.NodalGluing.Iso.edgeEquivOfSerreGraphIso_toSerreGraphIso`: for the isomorphism induced
  by an isomorphism of nodal curves, the node map is Tau Ceti's `TauCeti.NodalGluing.Iso.edgeEquiv`.
* `TauCeti.NodalGluing.Iso.isBetween_vertexEquiv_iff` and
  `TauCeti.NodalGluing.Iso.dist_vertexEquiv`: the component map preserves betweenness and
  distances in the Serre graphs.

## References

* Joel W. Robbin and Dietmar A. Salamon, *A construction of the Deligne–Mumford orbifold*,
  J. Eur. Math. Soc. 8 (2006), 611–699, §3, for isomorphisms of nodal curves.
-/

public noncomputable section

open scoped Manifold ContDiff

namespace TauCeti.NodalGluing

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} {n : ℕ∞ω}
  {ι Flag : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)] [∀ i, ChartedSpace H (X i)]
  [∀ i, ConnectedSpace (X i)]
  {ι' Flag' : Type*} {X' : ι' → Type*} [∀ i, TopologicalSpace (X' i)]
  [∀ i, ChartedSpace H (X' i)] [∀ i, ConnectedSpace (X' i)]
  {ι'' Flag'' : Type*} {X'' : ι'' → Type*} [∀ i, TopologicalSpace (X'' i)]
  [∀ i, ChartedSpace H (X'' i)] [∀ i, ConnectedSpace (X'' i)]
  {d : FlagPairData ι Flag X} {d' : FlagPairData ι' Flag' X'} {d'' : FlagPairData ι'' Flag'' X''}

namespace Iso

/-! ### The restriction to a component -/

/-- **The restriction of an isomorphism to a component.** An isomorphism `e` carries the component
`i` onto the component `e.vertexEquiv i`, and acts there by a diffeomorphism. -/
def componentDiffeomorph (e : Iso I n d d') (i : ι) : X i ≃ₘ^n⟮I, I⟯ X' (e.vertexEquiv i) where
  toEquiv := (Equiv.sigmaSubtype i).symm.trans
    ((e.toDiffeomorph.toEquiv.subtypeEquiv (p := fun x ↦ x.1 = i)
      (q := fun y ↦ y.1 = e.vertexEquiv i) fun x ↦ by
        simp only [Diffeomorph.coe_toEquiv, coe_toDiffeomorph, fst_apply,
          e.vertexEquiv.apply_eq_iff_eq]).trans (Equiv.sigmaSubtype (e.vertexEquiv i)))
  contMDiff_toFun := by
    apply TauCeti.contMDiff_sigmaMk_iff.mp
    convert e.toDiffeomorph.contMDiff.comp (TauCeti.contMDiff_sigmaMk i) using 1
    funext x
    exact (Equiv.sigmaSubtype (e.vertexEquiv i)).symm_apply_apply ⟨e ⟨i, x⟩, e.fst_apply _⟩ |>
      congrArg Subtype.val
  contMDiff_invFun := by
    apply TauCeti.contMDiff_sigmaMk_iff.mp
    convert e.toDiffeomorph.symm.contMDiff.comp
      (TauCeti.contMDiff_sigmaMk (e.vertexEquiv i)) using 1
    funext x
    exact (Equiv.sigmaSubtype i).symm_apply_apply
      ⟨e.toDiffeomorph.symm ⟨e.vertexEquiv i, x⟩, _⟩ |> congrArg Subtype.val

/-- The restriction of an isomorphism to the component `i`, followed by the inclusion of the
component `e.vertexEquiv i`, is the isomorphism on the component `i`. -/
@[simp]
theorem mk_componentDiffeomorph_apply (e : Iso I n d d') (i : ι) (x : X i) :
    (⟨e.vertexEquiv i, e.componentDiffeomorph i x⟩ : Σ j, X' j) = e ⟨i, x⟩ :=
  congrArg Subtype.val
    ((Equiv.sigmaSubtype (e.vertexEquiv i)).symm_apply_apply ⟨e ⟨i, x⟩, e.fst_apply _⟩)

/-- When every component of the source is the space `Y` and every component of the target the
space `Y'`, the point `e ⟨i, x⟩` of `Y'` is `e.componentDiffeomorph i x`. -/
theorem snd_apply_mk {Y Y' : Type*} [TopologicalSpace Y] [ChartedSpace H Y] [ConnectedSpace Y]
    [TopologicalSpace Y'] [ChartedSpace H Y'] [ConnectedSpace Y']
    {d : FlagPairData ι Flag fun _ ↦ Y} {d' : FlagPairData ι' Flag' fun _ ↦ Y'}
    (e : Iso I n d d') (i : ι) (x : Y) : (e ⟨i, x⟩).2 = e.componentDiffeomorph i x :=
  congrArg Sigma.snd (e.mk_componentDiffeomorph_apply i x).symm

/-- The inverse of the restriction of an isomorphism to the component `i`, followed by the
inclusion of the component `i`, is the inverse isomorphism on the component `e.vertexEquiv i`. -/
@[simp]
theorem mk_componentDiffeomorph_symm_apply (e : Iso I n d d') (i : ι)
    (y : X' (e.vertexEquiv i)) :
    (⟨i, (e.componentDiffeomorph i).symm y⟩ : Σ j, X j) = e.symm ⟨e.vertexEquiv i, y⟩ :=
  (e.symm_apply_eq.2 (by rw [← mk_componentDiffeomorph_apply, Diffeomorph.apply_symm_apply])).symm

/-- **An isomorphism keeps the genus of each component.** The component `e.vertexEquiv i` has the
same genus `TauCeti.surfaceGenus` as the component `i`. -/
theorem surfaceGenus_vertexEquiv {X : ι → Type} [∀ i, TopologicalSpace (X i)]
    [∀ i, ChartedSpace H (X i)] [∀ i, ConnectedSpace (X i)] {X' : ι' → Type}
    [∀ i, TopologicalSpace (X' i)] [∀ i, ChartedSpace H (X' i)] [∀ i, ConnectedSpace (X' i)]
    {d : FlagPairData ι Flag X} {d' : FlagPairData ι' Flag' X'} (e : Iso I n d d') (i : ι) :
    surfaceGenus (X' (e.vertexEquiv i)) = surfaceGenus (X i) :=
  (e.componentDiffeomorph i).toHomeomorph.toHomotopyEquiv.surfaceGenus_eq.symm

/-! ### The isomorphism of Serre graphs -/

/-- **An isomorphism of nodal curves induces an isomorphism of Serre graphs**, by the component
map on the vertices and the branch map on the darts. -/
def toSerreGraphIso (e : Iso I n d d') : (serreGraph d).Iso (serreGraph d') where
  equivV := e.vertexEquiv
  equivE := e.branchEquiv
  map_src := e.fst_flagPoint_branchEquiv
  map_rev := e.branchEquiv_swap

/-- The isomorphism of Serre graphs acts on the vertices by the component map. -/
@[simp]
theorem toSerreGraphIso_equivV (e : Iso I n d d') : e.toSerreGraphIso.equivV = e.vertexEquiv :=
  (rfl)

/-- The isomorphism of Serre graphs acts on the darts by the branch map. -/
@[simp]
theorem toSerreGraphIso_equivE (e : Iso I n d d') : e.toSerreGraphIso.equivE = e.branchEquiv :=
  (rfl)

/-- The identity of a curve induces the identity of its Serre graph. -/
@[simp]
theorem toSerreGraphIso_refl : (Iso.refl I n d).toSerreGraphIso = SerreGraph.Iso.refl _ :=
  SerreGraph.Iso.ext (fun i ↦ congrArg (· i) (vertexEquiv_refl (I := I) (n := n) (d := d)))
    fun p ↦ congrArg (· p) (branchEquiv_refl (I := I) (n := n) (d := d))

/-- The inverse of an isomorphism induces the inverse isomorphism of Serre graphs. -/
@[simp]
theorem toSerreGraphIso_symm (e : Iso I n d d') :
    e.symm.toSerreGraphIso = e.toSerreGraphIso.symm :=
  SerreGraph.Iso.ext (fun i ↦ congrArg (· i) e.vertexEquiv_symm)
    fun p ↦ congrArg (· p) e.branchEquiv_symm

/-- A composite of isomorphisms induces the composite of the isomorphisms of Serre graphs. -/
@[simp]
theorem toSerreGraphIso_trans (e : Iso I n d d') (e' : Iso I n d' d'') :
    (e.trans e').toSerreGraphIso = e.toSerreGraphIso.trans e'.toSerreGraphIso :=
  SerreGraph.Iso.ext (fun i ↦ congrArg (· i) (vertexEquiv_trans e e'))
    fun p ↦ congrArg (· p) (branchEquiv_trans e e')

/-- **An isomorphism preserves crossings in the Serre graphs.** The image of a branch `p` is crossed
from the image of `a` to the image of `b` exactly when `p` is crossed from `a` to `b`. -/
theorem crosses_branchEquiv_iff (e : Iso I n d d') {a b : ι} {p : Flag × Bool} :
    (serreGraph d').Crosses (e.vertexEquiv a) (e.vertexEquiv b) (e.branchEquiv p) ↔
      (serreGraph d).Crosses a b p :=
  e.toSerreGraphIso.crosses_equivV_iff

/-- **An isomorphism preserves betweenness in the Serre graphs.** -/
@[simp]
theorem isBetween_vertexEquiv_iff (e : Iso I n d d') {a x b : ι} :
    (serreGraph d').IsBetween (e.vertexEquiv a) (e.vertexEquiv x) (e.vertexEquiv b) ↔
      (serreGraph d).IsBetween a x b :=
  e.toSerreGraphIso.isBetween_equivV_iff

/-- **An isomorphism preserves distances in the Serre graphs.** -/
@[simp]
theorem dist_vertexEquiv (e : Iso I n d d') (a b : ι) :
    (serreGraph d').dist (e.vertexEquiv a) (e.vertexEquiv b) = (serreGraph d).dist a b :=
  e.toSerreGraphIso.dist_equivV a b

/-! ### Maps that agree at the nodes -/

omit [∀ i, ConnectedSpace (X i)] [∀ i, ConnectedSpace (X' i)] in
/-- If a map `g` out of the normalization of `d'` takes equal values at the two points of each
flag pair of `d'`, then `g ∘ e` takes equal values at the two points of each flag pair of `d`:
`e` carries the two points of a flag pair of `d` to the two points of a flag pair of `d'`, in one
order or the other. -/
theorem comp_apply_fstPoint_eq_comp_apply_sndPoint (e : Iso I n d d') {Y : Type*}
    {g : (Σ i, X' i) → Y} (hg : ∀ f, g (fstPoint d' f) = g (sndPoint d' f)) (f : Flag) :
    (g ∘ e) (fstPoint d f) = (g ∘ e) (sndPoint d f) := by
  have h : flagRel d' (e (fstPoint d f)) (e (sndPoint d f)) :=
    (e.flagRel_apply_iff _ _).2 ((flagRel_def d _ _).2 ⟨f, .inl ⟨rfl, rfl⟩⟩)
  obtain ⟨f', ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩ := (flagRel_def d' _ _).1 h
  · rw [Function.comp_apply, Function.comp_apply, h₁, h₂, hg]
  · rw [Function.comp_apply, Function.comp_apply, h₁, h₂, hg]

end Iso

/-! ### The node map of an isomorphism of Serre graphs -/

section NodeMap

omit [∀ i, TopologicalSpace (X i)] [∀ i, ConnectedSpace (X i)] [∀ i, TopologicalSpace (X' i)]
  [∀ i, ConnectedSpace (X' i)] [∀ i, TopologicalSpace (X'' i)] [∀ i, ConnectedSpace (X'' i)]

/-- An isomorphism of Serre graphs sends two darts over the same node to darts over the same
node: the two darts are equal or reverses of each other, and `φ` commutes with the reversal. -/
theorem fst_equivE_eq_of_fst_eq (φ : (serreGraph d).Iso (serreGraph d'))
    {p q : (serreGraph d).E} (h : p.1 = q.1) : (φ.equivE p).1 = (φ.equivE q).1 := by
  rcases serreGraph_eq_or_eq_rev_of_fst_eq h with rfl | rfl
  · rfl
  · rw [φ.map_rev, serreGraph_rev_fst]

/-- **The node map of an isomorphism of Serre graphs.** An isomorphism `φ` of the Serre graphs of
two nodal curves sends the node `f` to the node of the image of either of its darts; the inverse
is the same construction for `φ.symm`. -/
def edgeEquivOfSerreGraphIso (φ : (serreGraph d).Iso (serreGraph d')) : Flag ≃ Flag' where
  toFun f := (φ.equivE (f, false)).1
  invFun g := (φ.symm.equivE (g, false)).1
  left_inv f := by
    dsimp only
    rw [fst_equivE_eq_of_fst_eq φ.symm (p := ((φ.equivE (f, false)).1, false))
        (q := φ.equivE (f, false)) rfl,
      SerreGraph.Iso.symm_equivE, Equiv.symm_apply_apply]
  right_inv g := by
    dsimp only
    rw [fst_equivE_eq_of_fst_eq φ (p := ((φ.symm.equivE (g, false)).1, false))
        (q := φ.symm.equivE (g, false)) rfl,
      SerreGraph.Iso.symm_equivE, Equiv.apply_symm_apply]

/-- The node map sends a node `f` to the node of the image of the dart `(f, false)`. -/
theorem coe_edgeEquivOfSerreGraphIso (φ : (serreGraph d).Iso (serreGraph d')) :
    ⇑(edgeEquivOfSerreGraphIso φ) = fun f ↦ (φ.equivE (f, false)).1 :=
  (rfl)

/-- An isomorphism of Serre graphs lies over its node map: the image of a dart `p` lies over the
image of the node of `p`. -/
@[simp]
theorem fst_equivE (φ : (serreGraph d).Iso (serreGraph d')) (p : (serreGraph d).E) :
    (φ.equivE p).1 = edgeEquivOfSerreGraphIso φ p.1 := by
  rw [coe_edgeEquivOfSerreGraphIso]
  exact fst_equivE_eq_of_fst_eq φ rfl

/-- The node map sends a node to the node of the image of either of its darts. -/
theorem edgeEquivOfSerreGraphIso_apply (φ : (serreGraph d).Iso (serreGraph d')) (f : Flag)
    (b : Bool) : edgeEquivOfSerreGraphIso φ f = (φ.equivE (f, b)).1 :=
  (fst_equivE φ (f, b)).symm

/-- The identity of a Serre graph fixes every node. -/
@[simp]
theorem edgeEquivOfSerreGraphIso_refl :
    edgeEquivOfSerreGraphIso (SerreGraph.Iso.refl (serreGraph d)) = Equiv.refl Flag :=
  Equiv.ext fun f ↦ by
    rw [edgeEquivOfSerreGraphIso_apply _ f false, SerreGraph.Iso.refl_equivE, Equiv.refl_apply,
      Equiv.refl_apply]

/-- The node map of a composite is the composite of the node maps. -/
@[simp]
theorem edgeEquivOfSerreGraphIso_trans (φ : (serreGraph d).Iso (serreGraph d'))
    (ψ : (serreGraph d').Iso (serreGraph d'')) :
    edgeEquivOfSerreGraphIso (φ.trans ψ) =
      (edgeEquivOfSerreGraphIso φ).trans (edgeEquivOfSerreGraphIso ψ) :=
  Equiv.ext fun f ↦ by
    rw [edgeEquivOfSerreGraphIso_apply _ f false, SerreGraph.Iso.trans_equivE, Equiv.trans_apply,
      fst_equivE, fst_equivE, Equiv.trans_apply]

/-- The node map of the inverse is the inverse of the node map. -/
@[simp]
theorem edgeEquivOfSerreGraphIso_symm (φ : (serreGraph d).Iso (serreGraph d')) :
    edgeEquivOfSerreGraphIso φ.symm = (edgeEquivOfSerreGraphIso φ).symm :=
  Equiv.ext fun g ↦ (Equiv.eq_symm_apply _).mpr <| by
    rw [← Equiv.trans_apply, ← edgeEquivOfSerreGraphIso_trans, SerreGraph.Iso.symm_trans_self,
      edgeEquivOfSerreGraphIso_refl, Equiv.refl_apply]

end NodeMap

/-- The node map of the isomorphism of Serre graphs induced by an isomorphism of nodal curves is
the node map `Iso.edgeEquiv` of the isomorphism. -/
@[simp]
theorem Iso.edgeEquivOfSerreGraphIso_toSerreGraphIso (e : Iso I n d d') :
    edgeEquivOfSerreGraphIso e.toSerreGraphIso = e.edgeEquiv :=
  Equiv.ext fun f ↦ by
    rw [edgeEquivOfSerreGraphIso_apply _ f false, Iso.toSerreGraphIso_equivE, Iso.fst_branchEquiv]

/-- The action of an automorphism of a curve on its Serre graph is the isomorphism of Serre graphs
that the automorphism induces. -/
theorem Aut.toSerreGraphAut_apply (e : Aut I n d) :
    Aut.toSerreGraphAut I n d e = e.toSerreGraphIso :=
  SerreGraph.Iso.ext (fun i ↦ congrArg (· i) (Aut.toSerreGraphAut_equivV e))
    fun p ↦ congrArg (· p) (Aut.toSerreGraphAut_equivE e)

end TauCeti.NodalGluing

end
