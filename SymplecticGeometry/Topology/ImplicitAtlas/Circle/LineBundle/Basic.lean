/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.Circle.Chains.Basic
public import TauCeti.Topology.FiberBundle.Associated.BaseMap
public import TauCeti.Topology.VectorBundle.SphereBundle.Basic
import TauCeti.Topology.VectorBundle.SphereBundle.LocallyTrivial
import SymplecticGeometry.Topology.Circle.SmulSphere
public import SymplecticGeometry.Analysis.InnerProductSpace.ULift
import SymplecticGeometry.Topology.FiberBundle.Associated.MapFiber
import SymplecticGeometry.Topology.FiberBundle.Associated.Torsor
import TauCeti.Topology.VectorBundle.SphereBundle.Associated
public import TauCeti.Topology.VectorBundle.Associated.BaseMap
public import TauCeti.Topology.VectorBundle.Associated.Metric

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
`SymplecticGeometry.circleBorel.lineBundle P`, as Tau Ceti's associated bundle
`TauCeti.AssociatedBundle` of this principal bundle for the action of `Circle` on `ℂ` by
multiplication. Its point `[x, z]`, for `x` in the fibre of $\pi$ over `b`, satisfies
`[x · g, z] = [x, g z]` (`TauCeti.AssociatedBundle.mk_smul`). The model fibre is `ULift ℂ`, the
complex line lifted to the universe of $B(Y)$, with Mathlib's norm, action and scalars on a lift
and the inner product of `SymplecticGeometry/Analysis/InnerProductSpace/ULift.lean`: the base and
the fibres then lie in one universe, as Tau Ceti's Thom pair `TauCeti.thomPair` asks, for a
circle pair in any universe. Its Thom isomorphism and Euler class are what relate the homology of
the equivariant chains `circleChains` to that of $B(Y)$.

The class `[x, z]` of a point `x` of $E(Y)$ and of `z : ULift ℂ` depends continuously on the pair:
`SymplecticGeometry.circleBorel.lineBundleMk P` is this map, continuous by Tau Ceti's
`TauCeti.AssociatedBundle.continuous_totalSpaceMk_mk`, since the total space of the fibres of
$\pi$ carries the topology of $E(Y)$ (`TauCeti.MapFiber.totalSpaceHomeomorph`). The class is the
zero vector exactly when `z = 0` (`SymplecticGeometry.circleBorel.lineBundleMk_zero`,
`SymplecticGeometry.circleBorel.lineBundleMk_snd_eq_zero_iff`).

Its unit circle bundle is $E(Y)$ itself: `SymplecticGeometry.circleBorel.sphereBundleHomeomorph P`
sends a point `x` of $E(Y)$ to the class `[x, 1]` over its orbit, a homeomorphism onto the unit
sphere bundle `TauCeti.sphereBundle` of `lineBundle P` that lies over the quotient map
(`SymplecticGeometry.circleBorel.proj_sphereBundleHomeomorph`); its inverse sends `[x, z]`, for a
unit vector `z` of `ULift ℂ`, to `g • x`, where `g : Circle` is `z` as a complex number
(`SymplecticGeometry.circleBorel.sphereBundleHomeomorph_symm_mk`). It is the composite of three
maps: Tau Ceti's `TauCeti.MapFiber.totalSpaceHomeomorph`, from $E(Y)$ to the total space of the
fibres of $\pi$; the homeomorphism `TauCeti.AssociatedBundle.principalHomeomorph` of the
principal bundle with its associated bundle whose fibre is the unit circle of `ULift ℂ`, on which
`Circle` acts simply transitively (`Circle.isHomeomorph_smul_sphere_ulift`); and Tau Ceti's
`TauCeti.AssociatedBundle.sphereBundleHomeomorph`, from that bundle onto the unit sphere bundle
of `lineBundle P`.

The construction is natural in equivariant maps of circle pairs `f : P ⟶ Q`. The map
`SymplecticGeometry.circleBorel.totalSpaceMap f` is equivariant, so it sends fibres of $\pi$ to
fibres compatibly with the action of `Circle` (`SymplecticGeometry.OrbitFiber.map` of
`SymplecticGeometry.circleBorel.totalSpaceMulActionHom f`): it is a map of principal bundles over
`SymplecticGeometry.circleBorel.baseSpaceMap f`. Tau Ceti's
`TauCeti.AssociatedBundle.totalSpaceBaseMap` turns it into the map of line bundles
`SymplecticGeometry.circleBorel.lineBundleMap f`, `[x, z] ↦ [f(x), z]`, continuous and complex
linear on fibres (`SymplecticGeometry.circleBorel.lineBundleMapEquiv`, from Tau Ceti's
`TauCeti.AssociatedBundle.baseMapContinuousLinearEquiv`). It respects identities and composites
(`SymplecticGeometry.circleBorel.lineBundleMap_id`,
`SymplecticGeometry.circleBorel.lineBundleMap_comp`),
agrees with `totalSpaceMap f` on the circle bundles
(`SymplecticGeometry.circleBorel.lineBundleMap_sphereBundleHomeomorph`), and is an embedding when
`baseSpaceMap f` is one (`SymplecticGeometry.circleBorel.isEmbedding_lineBundleMap`, by Tau Ceti's
`TauCeti.AssociatedBundle.isEmbedding_totalSpaceBaseMap`), as for the inclusion of an invariant
subspace.

The examples at the end check that the structures of Tau Ceti's associated bundles apply to it:
real and complex vector bundle, Hermitian fibres with continuous norm, complex rank one, and the
local triviality of its unit sphere bundle `TauCeti.sphereBundle`, and its Thom pair.

## Main definitions

* `SymplecticGeometry.circleBorel.fiber`: the fibres of the Borel quotient $E(Y) \to B(Y)$, with
  their principal `Circle`-bundle structure as instances.
* `SymplecticGeometry.circleBorel.lineBundle`: the complex line bundle
  $E(Y) \times_{S^1} \mathbb{C}$ over $B(Y)$.
* `SymplecticGeometry.circleBorel.lineBundleMk`: the continuous map `(x, z) ↦ [x, z]` from
  $E(Y) \times \mathbb{C}$ to its total space.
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
(`circleBorel.isPrincipal`). They are indexed by the orbit space as a type, the carrier of
`baseSpace P`, so that Tau Ceti's instances for the fibres of a map apply to them. -/
abbrev fiber : MulAction.orbitRel.Quotient Circle (totalSpace P) → Type u :=
  OrbitFiber Circle (totalSpace P)

instance : FiberBundle Circle (fiber P) :=
  (atlas P).fiberBundle

instance : PrincipalBundle Circle (fiber P) :=
  isPrincipal P

/-- The **line bundle of the Borel construction** of a circle pair `P` with ambient space $Y$:
the complex line bundle $E(Y) \times_{S^1} \mathbb{C}$ over $B(Y)$, the bundle associated with the
principal `Circle`-bundle $E(Y) \to B(Y)$ and the action of `Circle` on `ℂ` by multiplication
(`Circle.instMulAction`). The model fibre is `ℂ` lifted to the universe `u` of $B(Y)$, so that the
fibres lie in that universe too, as Tau Ceti's Thom pair `TauCeti.thomPair` asks. -/
abbrev lineBundle : MulAction.orbitRel.Quotient Circle (totalSpace P) → Type u :=
  AssociatedBundle Circle (fiber P) (ULift.{u} ℂ)

/-! ### Classes of points of $E(Y)$ and of `ℂ` -/

/-- **The class map of the Borel line bundle**: the continuous map $E(Y) \times \mathbb{C} \to L_Y$
sending a point `x` of the Borel total space of `P` and a vector `z` of the model fibre `ULift ℂ`
to the class `[x, z]` in the fibre of `lineBundle P` over the orbit of `x`. -/
def lineBundleMk : C(totalSpace P × ULift.{u} ℂ, TotalSpace (ULift.{u} ℂ) (lineBundle P)) where
  toFun x := ⟨Quotient.mk _ x.1,
    AssociatedBundle.mk Circle (⟨x.1, rfl⟩ : fiber P (Quotient.mk _ x.1)) x.2⟩
  continuous_toFun :=
    -- `(x, z) ↦ (⟨[x], x⟩, z)`, through the inverse of `MapFiber.totalSpaceHomeomorph`, followed
    -- by the class map of the associated bundle.
    ((AssociatedBundle.continuous_totalSpaceMk_mk Circle (fiber P) (ULift.{u} ℂ)).comp
      (((MapFiber.totalSpaceHomeomorph Circle _).symm.continuous.comp continuous_fst).prodMk
        continuous_snd)).congr fun x ↦ by
      rw [Function.comp_apply, Function.comp_apply, MapFiber.totalSpaceHomeomorph_symm_apply]

variable {P} in
/-- The class map sends `(x, z)` to the class `[x, z]` over the orbit of `x`. -/
theorem lineBundleMk_apply (x : totalSpace P × ULift.{u} ℂ) :
    lineBundleMk P x = ⟨Quotient.mk _ x.1,
      AssociatedBundle.mk Circle (⟨x.1, rfl⟩ : fiber P (Quotient.mk _ x.1)) x.2⟩ :=
  (rfl)

variable {P} in
/-- The class `[x, z]` lies over the orbit of `x`. -/
@[simp]
theorem proj_lineBundleMk (x : totalSpace P × ULift.{u} ℂ) :
    (lineBundleMk P x).proj = Quotient.mk _ x.1 :=
  (rfl)

variable {P} in
/-- The class `[x, 0]` is the zero vector over the orbit of `x`. -/
theorem lineBundleMk_zero (x : totalSpace P) :
    lineBundleMk P (x, 0) = zeroSection (ULift.{u} ℂ) (lineBundle P) (Quotient.mk _ x) := by
  rw [lineBundleMk_apply]
  exact congrArg (TotalSpace.mk _) (AssociatedBundle.mk_zero _)

variable {P} in
/-- The class `[x, z]` is the zero vector of its fibre exactly when `z = 0`. -/
@[simp]
theorem lineBundleMk_snd_eq_zero_iff (x : totalSpace P × ULift.{u} ℂ) :
    (lineBundleMk P x).snd = 0 ↔ x.2 = 0 := by
  rw [lineBundleMk_apply]
  exact AssociatedBundle.mk_eq_zero_iff _ _

/-! ### $E(Y)$ as the unit circle bundle of `lineBundle P` -/

section SphereBundle

-- The action of `Circle` on the unit sphere of `ULift ℂ` is the one by isometries, for which the
-- inclusion of the sphere is equivariant (`TauCeti.Sphere.subtypeMulActionHom`), as in Tau Ceti's
-- `TauCeti.AssociatedBundle.sphereBundleHomeomorph` and in `Circle.isHomeomorph_smul_sphere_ulift`.
attribute [local instance high] Sphere.instMulActionOfIsIsometricSMul
attribute [-instance] Sphere.instSMulOfIsIsometricSMul

/-- The unit vector `1` of `ULift ℂ`, whose orbit map identifies `Circle` with the unit circle of
`ULift ℂ`. -/
private def sphereOne : Metric.sphere (0 : ULift.{u} ℂ) 1 :=
  ⟨1, by simp⟩

private theorem coe_sphereOne : (sphereOne.{u} : ULift.{u} ℂ) = 1 :=
  (rfl)

/-- **$E(Y)$ is the unit circle bundle of the Borel line bundle.** For a circle pair `P` with
ambient space $Y$, the map sending a point `x` of $E(Y)$ to the class `[x, 1]` over its orbit
(`SymplecticGeometry.circleBorel.coe_sphereBundleHomeomorph_apply`) is a homeomorphism from
$E(Y)$ onto the unit sphere bundle of `lineBundle P`, lying over the quotient map
$E(Y) \to B(Y)$ (`SymplecticGeometry.circleBorel.proj_sphereBundleHomeomorph`). -/
def sphereBundleHomeomorph : totalSpace P ≃ₜ sphereBundle (ULift.{u} ℂ) (lineBundle P) :=
  (MapFiber.totalSpaceHomeomorph Circle _).symm.trans
    ((AssociatedBundle.principalHomeomorph (Circle.isHomeomorph_smul_sphere_ulift sphereOne)).trans
      (AssociatedBundle.sphereBundleHomeomorph Circle (fiber P) (ULift.{u} ℂ)))

variable {P}

/-- The homeomorphism `sphereBundleHomeomorph` sends `x` to the class `[x, 1]` over the orbit of
`x`. -/
@[simp]
theorem coe_sphereBundleHomeomorph_apply (x : totalSpace P) :
    (sphereBundleHomeomorph P x : TotalSpace (ULift.{u} ℂ) (lineBundle P)) =
      ⟨quotientMap P x, AssociatedBundle.mk Circle
        (⟨x, (quotientMap_apply P x).symm⟩ : fiber P (quotientMap P x)) 1⟩ := by
  rw [sphereBundleHomeomorph, Homeomorph.trans_apply, Homeomorph.trans_apply,
    MapFiber.totalSpaceHomeomorph_symm_apply, AssociatedBundle.principalHomeomorph_apply,
    AssociatedBundle.coe_sphereBundleHomeomorph_mk, coe_sphereOne]
  exact AssociatedBundle.totalSpaceMk_mk_eq_of_coe_eq
    (B := MulAction.orbitRel.Quotient Circle (totalSpace P)) (p₁ := ⟨x, rfl⟩)
    (p₂ := ⟨x, (quotientMap_apply P x).symm⟩) rfl _

/-- The homeomorphism `sphereBundleHomeomorph` lies over the quotient map $E(Y) \to B(Y)$. -/
theorem proj_sphereBundleHomeomorph (x : totalSpace P) :
    (sphereBundleHomeomorph P x : TotalSpace (ULift.{u} ℂ) (lineBundle P)).proj =
      quotientMap P x := by
  rw [coe_sphereBundleHomeomorph_apply]

/-- The inverse of `sphereBundleHomeomorph` sends the class `[p, z]` of a point `p` of $E(Y)$ and
of a unit vector `z` of `ULift ℂ` to `g • p`, where `g : Circle` is `z` as a complex number of
norm one. -/
@[simp]
theorem sphereBundleHomeomorph_symm_mk {b : MulAction.orbitRel.Quotient Circle (totalSpace P)}
    (p : fiber P b) (z : ULift.{u} ℂ)
    (hz : (⟨b, AssociatedBundle.mk Circle p z⟩ : TotalSpace (ULift.{u} ℂ) (lineBundle P)) ∈
      sphereBundle (ULift.{u} ℂ) (lineBundle P)) :
    (sphereBundleHomeomorph P).symm ⟨_, hz⟩ =
      HSMul.hSMul (α := Circle) ⟨z.down, mem_sphere_zero_iff_norm.2 (by
        rw [← ULift.norm_def]; rwa [mem_sphereBundle, AssociatedBundle.norm_mk] at hz)⟩
        (p : totalSpace P) := by
  set g : Circle := ⟨z.down, _⟩
  -- The unit vector `z` is `g • 1`.
  have hg : (⟨z, mem_sphere_zero_iff_norm.2 (by
      rwa [mem_sphereBundle, AssociatedBundle.norm_mk] at hz)⟩ :
      Metric.sphere (0 : ULift.{u} ℂ) 1) = g • sphereOne := by
    refine Subtype.ext (ULift.ext ?_)
    rw [Sphere.coe_smul_of_isIsometricSMul, coe_sphereOne, Circle.smul_def, ULift.smul_down,
      smul_eq_mul, ULift.one_down, mul_one]
  rw [sphereBundleHomeomorph, Homeomorph.symm_trans_apply, Homeomorph.symm_trans_apply,
    AssociatedBundle.sphereBundleHomeomorph_symm_mk, hg,
    AssociatedBundle.principalHomeomorph_symm_mk_smul, Homeomorph.symm_symm,
    MapFiber.totalSpaceHomeomorph_apply, OrbitFiber.coe_op_smul]
  -- `g` is the circle element of the statement: `set` does not abstract it there, since the
  -- proof that `z.down` has norm one is elaborated apart in each.
  rfl

-- Not `@[simp]`: the left side is a point of `baseSpace P`, while `.proj` is typed as a point of
-- `MulAction.orbitRel.Quotient Circle (totalSpace P)`, so after a rewrite with this lemma `simp`
-- leaves an equation of two `.proj` that it does not close, as for `totalSpaceMap_apply`.
/-- The inverse of `sphereBundleHomeomorph` lies over the quotient map $E(Y) \to B(Y)$. -/
theorem quotientMap_sphereBundleHomeomorph_symm (y : sphereBundle (ULift.{u} ℂ) (lineBundle P)) :
    quotientMap P ((sphereBundleHomeomorph P).symm y) =
      (y : TotalSpace (ULift.{u} ℂ) (lineBundle P)).proj := by
  conv_rhs => rw [← (sphereBundleHomeomorph P).apply_symm_apply y, proj_sphereBundleHomeomorph]

end SphereBundle

/-! ### Naturality in equivariant maps of circle pairs -/

section Naturality

open CategoryTheory

variable {P} {Q R : CirclePair.{u}}

/-- **The map of Borel line bundles** induced by an equivariant map of circle pairs `f : P ⟶ Q`:
the map `[x, z] ↦ [f(x), z]` from the total space of `lineBundle P` to that of `lineBundle Q`,
where `f(x)` is `circleBorel.totalSpaceMap f x`. It lies over `orbitSpaceMap f`
(`circleBorel.proj_lineBundleMap`) and is complex linear on fibres
(`circleBorel.lineBundleMap_eq_lineBundleMapEquiv`). -/
def lineBundleMap (f : P ⟶ Q) :
    TotalSpace (ULift.{u} ℂ) (lineBundle P) → TotalSpace (ULift.{u} ℂ) (lineBundle Q) :=
  AssociatedBundle.totalSpaceBaseMap (orbitSpaceMap f)
    (OrbitFiber.map (totalSpaceMulActionHom f) (orbitSpaceMap_mk f))
    (OrbitFiber.map_op_smul _ (orbitSpaceMap_mk f))

/-- The map of Borel line bundles is Tau Ceti's map of associated bundles induced by the map of
principal bundles `OrbitFiber.map (totalSpaceMulActionHom f)` over `baseSpaceMap f`. -/
theorem lineBundleMap_def (f : P ⟶ Q) :
    lineBundleMap f =
      AssociatedBundle.totalSpaceBaseMap (orbitSpaceMap f)
        (OrbitFiber.map (totalSpaceMulActionHom f) (orbitSpaceMap_mk f))
        (OrbitFiber.map_op_smul _ (orbitSpaceMap_mk f)) :=
  (rfl)

/-- The map of Borel line bundles sends `[x, z]` over `b` to `[f(x), z]` over
`orbitSpaceMap f b`, the point `baseSpaceMap f b`. -/
@[simp]
theorem lineBundleMap_mk (f : P ⟶ Q) {b : MulAction.orbitRel.Quotient Circle (totalSpace P)}
    (x : fiber P b) (z : ULift.{u} ℂ) :
    lineBundleMap f ⟨b, AssociatedBundle.mk Circle x z⟩ =
      ⟨orbitSpaceMap f b,
        AssociatedBundle.mk Circle
          (OrbitFiber.map (totalSpaceMulActionHom f) (orbitSpaceMap_mk f) b x) z⟩ := by
  rw [lineBundleMap_def, AssociatedBundle.totalSpaceBaseMap_mk]

/-- The map of Borel line bundles lies over `orbitSpaceMap f`, the continuous map of orbit spaces
that `baseSpaceMap f` bundles. -/
@[simp]
theorem proj_lineBundleMap (f : P ⟶ Q) (v : TotalSpace (ULift.{u} ℂ) (lineBundle P)) :
    (lineBundleMap f v).proj = orbitSpaceMap f v.proj := by
  rw [lineBundleMap_def, AssociatedBundle.totalSpaceBaseMap_proj]

/-- The map of Borel line bundles on the fibre over `b`: the complex linear isomorphism
`[x, z] ↦ [f(x), z]` from the fibre of `lineBundle P` over `b` to the fibre of `lineBundle Q`
over `orbitSpaceMap f b`, the point `baseSpaceMap f b`. -/
def lineBundleMapEquiv (f : P ⟶ Q) (b : MulAction.orbitRel.Quotient Circle (totalSpace P)) :
    lineBundle P b ≃L[ℂ] lineBundle Q (orbitSpaceMap f b) :=
  AssociatedBundle.baseMapContinuousLinearEquiv ℂ (orbitSpaceMap f)
    (OrbitFiber.map (totalSpaceMulActionHom f) (orbitSpaceMap_mk f))
    (OrbitFiber.map_op_smul _ (orbitSpaceMap_mk f)) b

/-- The linear isomorphism of fibres is Tau Ceti's isomorphism of fibres of associated bundles
induced by the map of principal bundles `OrbitFiber.map (totalSpaceMulActionHom f)` over
`baseSpaceMap f`. -/
theorem lineBundleMapEquiv_def (f : P ⟶ Q) (b : MulAction.orbitRel.Quotient Circle (totalSpace P)) :
    lineBundleMapEquiv f b =
      AssociatedBundle.baseMapContinuousLinearEquiv ℂ (orbitSpaceMap f)
        (OrbitFiber.map (totalSpaceMulActionHom f) (orbitSpaceMap_mk f))
        (OrbitFiber.map_op_smul _ (orbitSpaceMap_mk f)) b :=
  (rfl)

/-- The linear isomorphism of fibres sends `[x, z]` to `[f(x), z]`. -/
@[simp]
theorem lineBundleMapEquiv_mk (f : P ⟶ Q) {b : MulAction.orbitRel.Quotient Circle (totalSpace P)}
    (x : fiber P b) (z : ULift.{u} ℂ) :
    lineBundleMapEquiv f b (AssociatedBundle.mk Circle x z) =
      AssociatedBundle.mk Circle
        (OrbitFiber.map (totalSpaceMulActionHom f) (orbitSpaceMap_mk f) b x) z :=
  AssociatedBundle.baseMapContinuousLinearEquiv_mk _ _ _ x z

/-- The inverse of the linear isomorphism of fibres sends `[f(x), z]` to `[x, z]`. -/
@[simp]
theorem lineBundleMapEquiv_symm_mk (f : P ⟶ Q)
    {b : MulAction.orbitRel.Quotient Circle (totalSpace P)}
    (x : fiber P b) (z : ULift.{u} ℂ) :
    (lineBundleMapEquiv f b).symm
        (AssociatedBundle.mk Circle
          (OrbitFiber.map (totalSpaceMulActionHom f) (orbitSpaceMap_mk f) b x) z) =
      AssociatedBundle.mk Circle x z :=
  AssociatedBundle.baseMapContinuousLinearEquiv_symm_mk _ _ _ x z

/-- The map of Borel line bundles is the linear isomorphism `lineBundleMapEquiv f b` on the
fibre over each point `b`. -/
theorem lineBundleMap_eq_lineBundleMapEquiv (f : P ⟶ Q)
    (v : TotalSpace (ULift.{u} ℂ) (lineBundle P)) :
    lineBundleMap f v = ⟨orbitSpaceMap f v.proj, lineBundleMapEquiv f v.proj v.snd⟩ := by
  obtain ⟨b, w⟩ := v
  obtain ⟨x, z, rfl⟩ := AssociatedBundle.exists_mk w
  rw [lineBundleMap_mk, lineBundleMapEquiv_mk]

/-- The map of Borel line bundles is continuous. -/
theorem continuous_lineBundleMap (f : P ⟶ Q) : Continuous (lineBundleMap f) := by
  rw [lineBundleMap_def]
  exact AssociatedBundle.continuous_totalSpaceBaseMap _
    (OrbitFiber.continuous_map _ _ (continuous_totalSpaceMulActionHom f))

/-- The map of total spaces given by the fibrewise real isomorphisms underlying
`lineBundleMapEquiv f`, over `orbitSpaceMap f`, is continuous: it is `lineBundleMap f`. -/
theorem continuous_lineBundleMapEquiv (f : P ⟶ Q) :
    Continuous fun v : TotalSpace (ULift.{u} ℂ) (lineBundle P) ↦
      TotalSpace.mk' (ULift.{u} ℂ) (E := lineBundle Q) (orbitSpaceMap f v.proj)
        ((lineBundleMapEquiv f v.proj).restrictScalars ℝ v.snd) :=
  (continuous_lineBundleMap f).congr fun v ↦ lineBundleMap_eq_lineBundleMapEquiv f v

/-- The identity of a circle pair induces the identity of its Borel line bundle. -/
@[simp]
theorem lineBundleMap_id : lineBundleMap (𝟙 P) = id := by
  funext ⟨b, w⟩
  obtain ⟨x, z, rfl⟩ := AssociatedBundle.exists_mk w
  rw [lineBundleMap_mk, id_eq]
  exact AssociatedBundle.totalSpaceMk_mk_eq_of_coe_eq
    (by rw [OrbitFiber.coe_map, totalSpaceMulActionHom_id, MulActionHom.id_apply]) z

/-- **Functoriality.** The map of Borel line bundles induced by a composite of equivariant maps is
the composite of the induced maps. -/
theorem lineBundleMap_comp (f : P ⟶ Q) (f' : Q ⟶ R) :
    lineBundleMap (f ≫ f') = lineBundleMap f' ∘ lineBundleMap f := by
  funext ⟨b, w⟩
  obtain ⟨x, z, rfl⟩ := AssociatedBundle.exists_mk w
  rw [Function.comp_apply, lineBundleMap_mk, lineBundleMap_mk, lineBundleMap_mk]
  exact AssociatedBundle.totalSpaceMk_mk_eq_of_coe_eq (by
    rw [OrbitFiber.coe_map, OrbitFiber.coe_map, OrbitFiber.coe_map, totalSpaceMulActionHom_comp,
      MulActionHom.comp_apply]) z

/-- **Compatibility with the circle bundles.** Under the homeomorphisms
`circleBorel.sphereBundleHomeomorph` of $E(Y)$ and $E(Z)$ with the unit circle bundles, the map of
Borel line bundles induced by `f` restricts to `circleBorel.totalSpaceMap f`. -/
theorem lineBundleMap_sphereBundleHomeomorph (f : P ⟶ Q) (x : totalSpace P) :
    lineBundleMap f (sphereBundleHomeomorph P x) =
      (sphereBundleHomeomorph Q (totalSpaceMap f x) : TotalSpace (ULift.{u} ℂ) (lineBundle Q)) := by
  rw [coe_sphereBundleHomeomorph_apply, coe_sphereBundleHomeomorph_apply]
  refine (lineBundleMap_mk f (b := quotientMap P x) _ _).trans ?_
  exact AssociatedBundle.totalSpaceMk_mk_eq_of_coe_eq
    ((OrbitFiber.coe_map _ _ _ _).trans (congrFun (coe_totalSpaceMulActionHom f) x)) _

/-- **The map along an embedding.** If `baseSpaceMap f` is an embedding, as for the inclusion of
an invariant subspace, the map of Borel line bundles is an embedding: the Borel line bundle of `P`
is the restriction of that of `Q`. -/
theorem isEmbedding_lineBundleMap (f : P ⟶ Q) (hf : Topology.IsEmbedding (baseSpaceMap f)) :
    Topology.IsEmbedding (lineBundleMap f) := by
  rw [← coe_orbitSpaceMap] at hf
  rw [lineBundleMap_def]
  exact AssociatedBundle.isEmbedding_totalSpaceBaseMap _ hf
    (OrbitFiber.continuous_map _ _ (continuous_totalSpaceMulActionHom f))

end Naturality

/-! The structures of Tau Ceti's associated bundles apply to `lineBundle P`. -/

example : FiberBundle (ULift.{u} ℂ) (lineBundle P) := inferInstance

example : VectorBundle ℝ (ULift.{u} ℂ) (lineBundle P) := inferInstance

example : VectorBundle ℂ (ULift.{u} ℂ) (lineBundle P) := inferInstance

example (b : MulAction.orbitRel.Quotient Circle (totalSpace P)) :
    InnerProductSpace ℂ (lineBundle P b) := inferInstance

example : ContinuousFiberNorm (ULift.{u} ℂ) (lineBundle P) := inferInstance

example (b : MulAction.orbitRel.Quotient Circle (totalSpace P)) :
    Module.finrank ℂ (lineBundle P b) = 1 := by
  rw [AssociatedBundle.finrank_eq ℂ Circle _ (fiber P) b, finrank_ulift, Module.finrank_self]

example (b : MulAction.orbitRel.Quotient Circle (totalSpace P)) :
    ∃ e : Trivialization (Metric.sphere (0 : ULift.{u} ℂ) 1)
      (sphereBundleProj (ULift.{u} ℂ) (lineBundle P)), b ∈ e.baseSet :=
  exists_trivialization_sphereBundleProj (ULift.{u} ℂ) (lineBundle P)
    ContinuousFiberNorm.continuous_norm b

/-! The base and the fibres of `lineBundle P` lie in the universe of `P`, so that Tau Ceti's Thom
pair of the bundle, the pair of its total space and the complement of its zero section, is defined
for every circle pair. -/

example : TopPair.{u} := thomPair (ULift.{u} ℂ) (lineBundle P)

end circleBorel

end SymplecticGeometry

end
