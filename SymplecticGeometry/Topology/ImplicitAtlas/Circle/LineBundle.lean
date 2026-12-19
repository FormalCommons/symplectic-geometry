/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.Circle.Chains
public import SymplecticGeometry.Topology.VectorBundle.Associated.Circle.Power
public import TauCeti.Topology.FiberBundle.Associated.BaseMap
import TauCeti.Topology.VectorBundle.SphereBundle.LocallyTrivial
import SymplecticGeometry.Topology.FiberBundle.Associated.Torsor
import TauCeti.Topology.FiberBundle.Associated.Map
import TauCeti.Topology.VectorBundle.Associated.BaseMap
import TauCeti.Topology.VectorBundle.Associated.Metric

/-!
# The line bundle of the Borel construction

For a circle pair `P` with ambient space $Y$, the quotient map $\pi : E(Y) \to B(Y)$ of the Borel
construction is a principal `Circle`-bundle (`SymplecticGeometry.circleBorel.isPrincipal`). This
file makes that structure available by instances, on the family of fibres
`SymplecticGeometry.circleBorel.fiber P` of $\pi$ (Tau Ceti's `TauCeti.MapFiber`): the fibre bundle
structure of the atlas `SymplecticGeometry.circleBorel.atlas` and the principal bundle structure.
The right action of `Circle` on the fibres, which is its action on $E(Y)$, is the instance on the
fibres of an orbit projection, `SymplecticGeometry.OrbitFiber`, described on points by
`SymplecticGeometry.OrbitFiber.coe_op_smul`.

It then defines the complex line bundle $L_Y = E(Y) \times_{S^1} \mathbb{C}$ over $B(Y)$,
`SymplecticGeometry.circleBorel.lineBundle P`, as the bundle of weight one
`SymplecticGeometry.PowerBundle` of this principal bundle: Tau Ceti's associated bundle
`TauCeti.AssociatedBundle` with model fibre Tau Ceti's character line `𝕃 1`
(`TauCeti.CharacterLine` of the identity character of `Circle`). Its point `[x, z]`, for `x` in
the fibre of $\pi$ over `b` and `z : 𝕃 1`, satisfies `[x · g, z] = g • [x, z]`
(`SymplecticGeometry.PowerBundle.mk_op_smul`). Its Thom isomorphism and
Euler class are what relate the homology of the equivariant chains `circleChains` to that of
$B(Y)$.

Its unit circle bundle is $E(Y)$ itself: `SymplecticGeometry.circleBorel.sphereBundleHomeomorph P`
sends a point `x` of $E(Y)$ to the class `[x, 1]` over its orbit, a homeomorphism onto the unit
sphere bundle `TauCeti.sphereBundle` of `lineBundle P` that lies over the quotient map
(`SymplecticGeometry.circleBorel.proj_sphereBundleHomeomorph`); its inverse sends `[x, z]`, for a
unit vector `z` of `𝕃 1`, to `g • x`, where `g : Circle` is `z` read as a complex number
(`SymplecticGeometry.circleBorel.sphereBundleHomeomorph_symm_mk`). It is the composite of three
maps: Tau Ceti's `TauCeti.MapFiber.totalSpaceHomeomorph`, from $E(Y)$ to the total space of the
fibres of $\pi$; the homeomorphism `TauCeti.AssociatedBundle.principalHomeomorph` of the
principal bundle with its associated bundle whose fibre is the unit circle of `𝕃 1`, on which
`Circle` acts simply transitively (`TauCeti.CharacterLine.isHomeomorph_smul_sphere`); and the
embedding induced by the inclusion of that circle in `𝕃 1`
(`TauCeti.AssociatedBundle.isEmbedding_totalSpaceMap`), whose image is the unit sphere bundle.
The last two steps follow Tau Ceti's `TauCeti.AssociatedBundle.sphereBundleHomeomorph` and
`TauCeti.AssociatedBundle.range_totalSpaceMap_subtypeMulActionHom`, which ask the base and the model
fibre to lie in one universe and so do not apply to $B(Y)$ in an arbitrary universe.

The construction is natural in equivariant maps of circle pairs `f : P ⟶ Q`. The map
`SymplecticGeometry.circleBorel.totalSpaceMap f` sends fibres of $\pi$ to fibres
(`SymplecticGeometry.circleBorel.fiberMap f`), compatibly with the action of `Circle`, so it is a
map of principal bundles over `SymplecticGeometry.circleBorel.baseSpaceMap f`. Tau Ceti's
`TauCeti.AssociatedBundle.totalSpaceBaseMap` turns it into the map of line bundles
`SymplecticGeometry.circleBorel.lineBundleMap f`, `[x, z] ↦ [f(x), z]`, continuous and complex
linear on fibres (`SymplecticGeometry.circleBorel.lineBundleMapEquiv`, from Tau Ceti's
`TauCeti.AssociatedBundle.baseMapContinuousLinearEquiv`). It respects identities and composites
(`SymplecticGeometry.circleBorel.lineBundleMap_id`,
`SymplecticGeometry.circleBorel.lineBundleMap_comp`),
agrees with `totalSpaceMap f` on the circle bundles
(`SymplecticGeometry.circleBorel.sphereBundleHomeomorph_totalSpaceMap`), and is an embedding when
`baseSpaceMap f` is one (`SymplecticGeometry.circleBorel.isEmbedding_lineBundleMap`, by Tau Ceti's
`TauCeti.AssociatedBundle.isEmbedding_totalSpaceBaseMap`), as for the inclusion of an invariant
subspace.

The examples at the end check that the structures of Tau Ceti's associated bundles apply to it:
real and complex vector bundle, Hermitian fibres with continuous norm, complex rank one, and the
local triviality of its unit sphere bundle `TauCeti.sphereBundle`.

## Main definitions

* `SymplecticGeometry.circleBorel.fiber`: the fibres of the Borel quotient $E(Y) \to B(Y)$, with
  their principal `Circle`-bundle structure as instances.
* `SymplecticGeometry.circleBorel.lineBundle`: the complex line bundle
  $E(Y) \times_{S^1} \mathbb{C}$ over $B(Y)$.
* `SymplecticGeometry.circleBorel.sphereBundleHomeomorph`: the homeomorphism from $E(Y)$ onto the
  unit circle bundle of `lineBundle P`, `x ↦ [x, 1]`.
* `SymplecticGeometry.circleBorel.lineBundleMap`: the map of line bundles `[x, z] ↦ [f(x), z]`
  induced by an equivariant map of circle pairs `f`, and
  `SymplecticGeometry.circleBorel.lineBundleMapEquiv`, its complex linear isomorphisms of fibres.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), §8.1][Pardon2016]
* D. Husemoller, *Fibre Bundles*, 3rd ed., Graduate Texts in Mathematics 20, Springer, 1994,
  Chapter 4 (associated bundles).
-/

public section

noncomputable section

universe u

open Bundle TauCeti

namespace SymplecticGeometry

namespace circleBorel

attribute [local instance] CirclePair.mulAction

variable (P : CirclePair.{u})

/-- The fibres of the quotient map $\pi : E(Y) \to B(Y)$ of the Borel construction of a circle
pair `P`. They carry, as instances, the fibre bundle structure of `circleBorel.atlas P`, the right
action of `Circle` by its action on $E(Y)$, and the structure of a principal `Circle`-bundle
(`circleBorel.isPrincipal`). -/
abbrev fiber : baseSpace P → Type u :=
  OrbitFiber Circle (totalSpace P)

instance : FiberBundle Circle (fiber P) :=
  (atlas P).fiberBundle

instance : PrincipalBundle Circle (fiber P) :=
  isPrincipal P

/-- The **line bundle of the Borel construction** of a circle pair `P` with ambient space $Y$:
the complex line bundle $E(Y) \times_{S^1} \mathbb{C}$ over $B(Y)$, the bundle of weight one of
the principal `Circle`-bundle $E(Y) \to B(Y)$. -/
abbrev lineBundle : baseSpace P → Type _ :=
  PowerBundle (fiber P) 1

variable {P} in
/-- Two classes `[p₁, v]` and `[p₂, v]` of the total space of `lineBundle P`, of points `p₁` and
`p₂` of the fibres of $E(Y) \to B(Y)$ over `b₁` and `b₂` that are the same point of $E(Y)$, are
equal. -/
theorem totalSpaceMk_mk_eq_of_coe_eq {b₁ b₂ : baseSpace P} {p₁ : fiber P b₁} {p₂ : fiber P b₂}
    (h : (p₁ : totalSpace P) = p₂) (v : 𝕃 1) :
    (⟨b₁, AssociatedBundle.mk Circle p₁ v⟩ : TotalSpace (𝕃 1) (lineBundle P)) =
      ⟨b₂, AssociatedBundle.mk Circle p₂ v⟩ := by
  obtain ⟨x, rfl⟩ := p₁
  obtain ⟨y, rfl⟩ := p₂
  obtain rfl : x = y := h
  rfl

/-! ### $E(Y)$ as the unit circle bundle of `lineBundle P` -/

section SphereBundle

-- The action of `Circle` on the unit sphere of `𝕃 1` is the one by isometries of `𝕃 1`, for which
-- the inclusion of the sphere is equivariant (`TauCeti.Sphere.subtypeMulActionHom`), and not its
-- weight one action as a sphere of a complex normed space, `Circle.instMulActionSphere`. The
-- instance is needed for `TauCeti.Sphere.subtypeMulActionHom` to apply.
attribute [local instance high] Sphere.instMulActionOfIsIsometricSMul

/-- The unit vector `1` of `𝕃 1`, whose orbit map identifies `Circle` with the unit circle of
`𝕃 1`. -/
private def sphereOne : Metric.sphere (0 : 𝕃 1) 1 :=
  ⟨(CharacterLine.toComplex _).symm 1, by
    rw [mem_sphere_zero_iff_norm, CharacterLine.norm_toComplex_symm, norm_one]⟩

private theorem coe_sphereOne : (sphereOne : 𝕃 1) = (CharacterLine.toComplex _).symm 1 :=
  (rfl)

/-- The map `x ↦ [x, 1]` from $E(Y)$ to the total space of `lineBundle P`, through the bundle
associated with the unit circle of `𝕃 1`. -/
private def toLineBundle : totalSpace P → TotalSpace (𝕃 1) (lineBundle P) :=
  AssociatedBundle.totalSpaceMap (Sphere.subtypeMulActionHom Circle (𝕃 1) 1) ∘
    AssociatedBundle.principalHomeomorph (CharacterLine.isHomeomorph_smul_sphere sphereOne) ∘
      (MapFiber.totalSpaceHomeomorph Circle _).symm

private theorem toLineBundle_apply (x : totalSpace P) :
    toLineBundle P x = ⟨Quotient.mk _ x, AssociatedBundle.mk Circle
      (⟨x, rfl⟩ : fiber P (Quotient.mk _ x)) ((CharacterLine.toComplex _).symm 1)⟩ := by
  simp only [toLineBundle, Function.comp_apply, MapFiber.totalSpaceHomeomorph_symm_apply,
    AssociatedBundle.principalHomeomorph_apply, AssociatedBundle.totalSpaceMap_mk,
    Sphere.coe_subtypeMulActionHom, coe_sphereOne]

private theorem isEmbedding_toLineBundle : Topology.IsEmbedding (toLineBundle P) :=
  (AssociatedBundle.isEmbedding_totalSpaceMap _ Sphere.isEmbedding_subtypeMulActionHom).comp
    ((Homeomorph.isEmbedding _).comp (Homeomorph.isEmbedding _))

private theorem range_toLineBundle :
    Set.range (toLineBundle P) = sphereBundle (𝕃 1) (lineBundle P) := by
  rw [toLineBundle, Set.range_comp, Set.range_comp, Homeomorph.range_coe, Set.image_univ,
    Homeomorph.range_coe, Set.image_univ]
  ext ⟨b, w⟩
  obtain ⟨p, v, rfl⟩ := AssociatedBundle.exists_mk w
  rw [AssociatedBundle.mk_mem_range_totalSpaceMap_iff, Sphere.coe_subtypeMulActionHom,
    Subtype.range_coe, mem_sphereBundle, AssociatedBundle.norm_mk, mem_sphere_zero_iff_norm]

/-- **$E(Y)$ is the unit circle bundle of the Borel line bundle.** For a circle pair `P` with
ambient space $Y$, the map sending a point `x` of $E(Y)$ to the class `[x, 1]` over its orbit
(`SymplecticGeometry.circleBorel.coe_sphereBundleHomeomorph_apply`) is a homeomorphism from
$E(Y)$ onto the unit sphere bundle of `lineBundle P`, lying over the quotient map
$E(Y) \to B(Y)$ (`SymplecticGeometry.circleBorel.proj_sphereBundleHomeomorph`). -/
def sphereBundleHomeomorph : totalSpace P ≃ₜ sphereBundle (𝕃 1) (lineBundle P) :=
  (isEmbedding_toLineBundle P).toHomeomorph.trans (Homeomorph.setCongr (range_toLineBundle P))

variable {P}

/-! The `simp` lemmas below mark with `no_index` the subterms whose types are carriers of
`totalSpace P` or `baseSpace P`. Before rewriting, `simp` reduces such a carrier, an abbreviation
of `TopCat.of _`, to the type it is built from, while the index of a simp lemma keeps it as a
projection, which does not match. Without `no_index`, these lemmas would not fire. The inverse's
lemmas write out the coercion to a function for this. -/

/-- The homeomorphism `sphereBundleHomeomorph` sends `x` to the class `[x, 1]` over the orbit of
`x`. -/
@[simp]
theorem coe_sphereBundleHomeomorph_apply (x : totalSpace P) :
    (no_index (sphereBundleHomeomorph P x) : TotalSpace (𝕃 1) (lineBundle P)) =
      ⟨quotientMap P x, AssociatedBundle.mk Circle
        (⟨x, (quotientMap_apply P x).symm⟩ : fiber P (quotientMap P x))
        ((CharacterLine.toComplex _).symm 1)⟩ :=
  (toLineBundle_apply P x).trans
    (totalSpaceMk_mk_eq_of_coe_eq (p₁ := ⟨x, rfl⟩) (p₂ := ⟨x, (quotientMap_apply P x).symm⟩) rfl _)

/-- The homeomorphism `sphereBundleHomeomorph` lies over the quotient map $E(Y) \to B(Y)$. -/
theorem proj_sphereBundleHomeomorph (x : totalSpace P) :
    (sphereBundleHomeomorph P x : TotalSpace (𝕃 1) (lineBundle P)).proj = quotientMap P x := by
  rw [coe_sphereBundleHomeomorph_apply]

/-- The inverse of `sphereBundleHomeomorph` sends the class `[p, z]` of a point `p` of $E(Y)$ and
of a unit vector `z` of `𝕃 1` to `g • p`, where `g : Circle` is `z` read as a complex number. -/
@[simp]
theorem sphereBundleHomeomorph_symm_mk {b : baseSpace P} (p : fiber P b) (z : 𝕃 1)
    (hz : (⟨b, AssociatedBundle.mk Circle p z⟩ : TotalSpace (𝕃 1) (lineBundle P)) ∈
      sphereBundle (𝕃 1) (lineBundle P)) :
    DFunLike.coe (F := no_index (sphereBundle (𝕃 1) (lineBundle P) ≃ₜ totalSpace P))
      (α := no_index (sphereBundle (𝕃 1) (lineBundle P) : Type _))
      (Homeomorph.symm (X := no_index _) (Y := no_index _) (sphereBundleHomeomorph P))
      (no_index ⟨_, hz⟩) =
      HSMul.hSMul (α := Circle) ⟨CharacterLine.toComplex _ z, mem_sphere_zero_iff_norm.2 (by
        rw [CharacterLine.norm_toComplex]; rwa [mem_sphereBundle, AssociatedBundle.norm_mk] at hz)⟩
        (p : totalSpace P) := by
  rw [Homeomorph.symm_apply_eq]
  obtain ⟨x, rfl⟩ := p
  set g : Circle := ⟨CharacterLine.toComplex _ z, _⟩
  have hgz : z = (CharacterLine.toComplex _).symm g :=
    ((CharacterLine.toComplex _).symm_apply_apply z).symm
  -- The point `g • x` of the fibre over its orbit is `x · g` in the fibre over the orbit of `x`.
  have hx : (⟨quotientMap P (g • x), ⟨g • x, (quotientMap_apply P _).symm⟩⟩ :
      TotalSpace Circle (fiber P)) = ⟨Quotient.mk _ x, MulOpposite.op g • ⟨x, rfl⟩⟩ :=
    (MapFiber.totalSpaceHomeomorph Circle _).injective (by
      rw [MapFiber.totalSpaceHomeomorph_apply, MapFiber.totalSpaceHomeomorph_apply,
        OrbitFiber.coe_op_smul])
  refine Subtype.ext ((coe_sphereBundleHomeomorph_apply _).trans ?_).symm
  refine (congrArg (fun y : TotalSpace Circle (fiber P) ↦ (⟨y.proj, AssociatedBundle.mk Circle y.snd
    ((CharacterLine.toComplex _).symm 1)⟩ : TotalSpace (𝕃 1) (lineBundle P))) hx).trans ?_
  dsimp only
  rw [AssociatedBundle.mk_smul, hgz]
  congr 2
  refine (CharacterLine.toComplex _).injective ?_
  rw [CharacterLine.toComplex_smul_id_zpow, ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearEquiv.apply_symm_apply, mul_one]
  exact zpow_one _

/-- The inverse of `sphereBundleHomeomorph` lies over the quotient map $E(Y) \to B(Y)$. -/
@[simp]
theorem quotientMap_sphereBundleHomeomorph_symm (y : sphereBundle (𝕃 1) (lineBundle P)) :
    DFunLike.coe (F := no_index C(totalSpace P, baseSpace P))
      (α := no_index (totalSpace P : Type _))
      (CategoryTheory.ConcreteCategory.hom (quotientMap P))
      (no_index ((sphereBundleHomeomorph P).symm y)) =
      (y : TotalSpace (𝕃 1) (lineBundle P)).proj := by
  conv_rhs => rw [← (sphereBundleHomeomorph P).apply_symm_apply y, proj_sphereBundleHomeomorph]

end SphereBundle

/-! ### Naturality in equivariant maps of circle pairs -/

section Naturality

open CategoryTheory

variable {P} {Q R : CirclePair.{u}}

/-- The map of the fibres of the Borel quotients induced by an equivariant map of circle pairs
`f : P ⟶ Q`, where `Q` has ambient space $Z$: `circleBorel.totalSpaceMap f` sends the fibre of
$E(Y) \to B(Y)$ over `b` to the fibre of $E(Z) \to B(Z)$ over `baseSpaceMap f b`. -/
def fiberMap (f : P ⟶ Q) (b : baseSpace P) (x : fiber P b) : fiber Q (baseSpaceMap f b) :=
  ⟨totalSpaceMap f x, by
    obtain ⟨x, rfl⟩ := x
    exact ((quotientMap_apply Q _).symm.trans (baseSpaceMap_quotientMap_apply f x).symm).trans
      (congrArg _ (quotientMap_apply P x))⟩

/-- The map of fibres is `circleBorel.totalSpaceMap f` on points of $E(Y)$. -/
@[simp]
theorem coe_fiberMap (f : P ⟶ Q) (b : baseSpace P) (x : fiber P b) :
    (fiberMap f b x : totalSpace Q) = totalSpaceMap f x :=
  (rfl)

/-- The map of fibres induced by an equivariant map commutes with the right action of `Circle`. -/
theorem fiberMap_op_smul (f : P ⟶ Q) (b : baseSpace P) (x : fiber P b) (g : Circle) :
    fiberMap f b (MulOpposite.op g • x) = MulOpposite.op g • fiberMap f b x :=
  Subtype.ext (by
    rw [coe_fiberMap, OrbitFiber.coe_op_smul, OrbitFiber.coe_op_smul, coe_fiberMap,
      totalSpaceMap_smul])

/-- The map of fibres induced by an equivariant map is continuous on total spaces. -/
theorem continuous_fiberMap (f : P ⟶ Q) :
    Continuous fun x : TotalSpace Circle (fiber P) ↦
      TotalSpace.mk' Circle (baseSpaceMap f x.proj) (fiberMap f x.proj x.snd) :=
  continuous_induced_rng.2 ((totalSpaceMap f).hom.continuous.comp continuous_induced_dom)

/-- **The map of Borel line bundles** induced by an equivariant map of circle pairs `f : P ⟶ Q`:
the map `[x, z] ↦ [f(x), z]` from the total space of `lineBundle P` to that of `lineBundle Q`,
where `f(x)` is `circleBorel.totalSpaceMap f x`. It lies over `baseSpaceMap f`
(`circleBorel.proj_lineBundleMap`) and is complex linear on fibres
(`circleBorel.lineBundleMap_eq_lineBundleMapEquiv`). -/
def lineBundleMap (f : P ⟶ Q) :
    TotalSpace (𝕃 1) (lineBundle P) → TotalSpace (𝕃 1) (lineBundle Q) :=
  AssociatedBundle.totalSpaceBaseMap (baseSpaceMap f).hom (fiberMap f) (fiberMap_op_smul f)

/-- The map of Borel line bundles is Tau Ceti's map of associated bundles induced by the map of
principal bundles `circleBorel.fiberMap f`. -/
theorem lineBundleMap_def (f : P ⟶ Q) :
    lineBundleMap f =
      AssociatedBundle.totalSpaceBaseMap (baseSpaceMap f).hom (fiberMap f) (fiberMap_op_smul f) :=
  (rfl)

/-- The map of Borel line bundles sends `[x, z]` over `b` to `[f(x), z]` over
`baseSpaceMap f b`. -/
@[simp]
theorem lineBundleMap_mk (f : P ⟶ Q) {b : baseSpace P} (x : fiber P b) (z : 𝕃 1) :
    lineBundleMap f ⟨b, AssociatedBundle.mk Circle x z⟩ =
      ⟨baseSpaceMap f b, AssociatedBundle.mk Circle (fiberMap f b x) z⟩ := by
  rw [lineBundleMap_def, AssociatedBundle.totalSpaceBaseMap_mk]

/-- The map of Borel line bundles lies over `baseSpaceMap f`. -/
@[simp]
theorem proj_lineBundleMap (f : P ⟶ Q) (v : TotalSpace (𝕃 1) (lineBundle P)) :
    (lineBundleMap f v).proj = baseSpaceMap f v.proj := by
  rw [lineBundleMap_def, AssociatedBundle.totalSpaceBaseMap_proj]

/-- The map of Borel line bundles on the fibre over `b`: the complex linear isomorphism
`[x, z] ↦ [f(x), z]` from the fibre of `lineBundle P` over `b` to the fibre of `lineBundle Q`
over `baseSpaceMap f b`. -/
def lineBundleMapEquiv (f : P ⟶ Q) (b : baseSpace P) :
    lineBundle P b ≃L[ℂ] lineBundle Q (baseSpaceMap f b) :=
  AssociatedBundle.baseMapContinuousLinearEquiv ℂ (baseSpaceMap f).hom (fiberMap f)
    (fiberMap_op_smul f) b

/-- The linear isomorphism of fibres sends `[x, z]` to `[f(x), z]`. -/
@[simp]
theorem lineBundleMapEquiv_mk (f : P ⟶ Q) {b : baseSpace P} (x : fiber P b) (z : 𝕃 1) :
    lineBundleMapEquiv f b (AssociatedBundle.mk Circle x z) =
      AssociatedBundle.mk Circle (fiberMap f b x) z :=
  AssociatedBundle.baseMapContinuousLinearEquiv_mk _ _ _ x z

/-- The map of Borel line bundles is the linear isomorphism `lineBundleMapEquiv f b` on the
fibre over each point `b`. -/
theorem lineBundleMap_eq_lineBundleMapEquiv (f : P ⟶ Q) (v : TotalSpace (𝕃 1) (lineBundle P)) :
    lineBundleMap f v = ⟨baseSpaceMap f v.proj, lineBundleMapEquiv f v.proj v.snd⟩ := by
  obtain ⟨b, w⟩ := v
  obtain ⟨x, z, rfl⟩ := AssociatedBundle.exists_mk w
  rw [lineBundleMap_mk, lineBundleMapEquiv_mk]

/-- The map of Borel line bundles is continuous. -/
theorem continuous_lineBundleMap (f : P ⟶ Q) : Continuous (lineBundleMap f) := by
  rw [lineBundleMap_def]
  exact AssociatedBundle.continuous_totalSpaceBaseMap _ (continuous_fiberMap f)

/-- The identity of a circle pair induces the identity of its Borel line bundle. -/
@[simp]
theorem lineBundleMap_id : lineBundleMap (𝟙 P) = id := by
  funext ⟨b, w⟩
  obtain ⟨x, z, rfl⟩ := AssociatedBundle.exists_mk w
  rw [lineBundleMap_mk, id_eq]
  exact totalSpaceMk_mk_eq_of_coe_eq (by rw [coe_fiberMap, totalSpaceMap_id, TopCat.id_app]) z

/-- **Functoriality.** The map of Borel line bundles induced by a composite of equivariant maps is
the composite of the induced maps. -/
theorem lineBundleMap_comp (f : P ⟶ Q) (f' : Q ⟶ R) :
    lineBundleMap (f ≫ f') = lineBundleMap f' ∘ lineBundleMap f := by
  funext ⟨b, w⟩
  obtain ⟨x, z, rfl⟩ := AssociatedBundle.exists_mk w
  rw [Function.comp_apply, lineBundleMap_mk, lineBundleMap_mk, lineBundleMap_mk]
  exact totalSpaceMk_mk_eq_of_coe_eq
    (by rw [coe_fiberMap, coe_fiberMap, coe_fiberMap, totalSpaceMap_comp, TopCat.comp_app]) z

/-- **Compatibility with the circle bundles.** Under the homeomorphisms
`circleBorel.sphereBundleHomeomorph` of $E(Y)$ and $E(Z)$ with the unit circle bundles, the map of
Borel line bundles induced by `f` restricts to `circleBorel.totalSpaceMap f`. -/
theorem sphereBundleHomeomorph_totalSpaceMap (f : P ⟶ Q) (x : totalSpace P) :
    (sphereBundleHomeomorph Q (totalSpaceMap f x) : TotalSpace (𝕃 1) (lineBundle Q)) =
      lineBundleMap f (sphereBundleHomeomorph P x) := by
  rw [coe_sphereBundleHomeomorph_apply, coe_sphereBundleHomeomorph_apply, lineBundleMap_mk]
  exact totalSpaceMk_mk_eq_of_coe_eq (by rw [coe_fiberMap]) _

/-- **The map along an embedding.** If `baseSpaceMap f` is an embedding, as for the inclusion of
an invariant subspace, the map of Borel line bundles is an embedding: the Borel line bundle of `P`
is the restriction of that of `Q`. -/
theorem isEmbedding_lineBundleMap (f : P ⟶ Q) (hf : Topology.IsEmbedding (baseSpaceMap f)) :
    Topology.IsEmbedding (lineBundleMap f) := by
  rw [lineBundleMap_def]
  exact AssociatedBundle.isEmbedding_totalSpaceBaseMap _ hf (continuous_fiberMap f)

end Naturality

/-! The structures of Tau Ceti's associated bundles apply to `lineBundle P`. -/

example : FiberBundle (𝕃 1) (lineBundle P) := inferInstance

example : VectorBundle ℝ (𝕃 1) (lineBundle P) := inferInstance

example : VectorBundle ℂ (𝕃 1) (lineBundle P) := inferInstance

example (b : baseSpace P) : InnerProductSpace ℂ (lineBundle P b) := inferInstance

example : ContinuousFiberNorm (𝕃 1) (lineBundle P) := inferInstance

example (b : baseSpace P) : Module.finrank ℂ (lineBundle P b) = 1 :=
  PowerBundle.finrank_eq_one _ 1 b

example (b : baseSpace P) :
    ∃ e : Trivialization (Metric.sphere (0 : 𝕃 1) 1) (sphereBundleProj (𝕃 1) (lineBundle P)),
      b ∈ e.baseSet :=
  exists_trivialization_sphereBundleProj (𝕃 1) (lineBundle P) ContinuousFiberNorm.continuous_norm b

end circleBorel

end SymplecticGeometry

end
