/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.Circle.Chains
public import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.Power.Basic
import TauCeti.Topology.VectorBundle.SphereBundle.LocallyTrivial
import SymplecticGeometry.Topology.FiberBundle.Associated.Torsor
import TauCeti.Topology.FiberBundle.Associated.Map
import TauCeti.Topology.VectorBundle.Associated.Metric

/-!
# The line bundle of the Borel construction

For a circle pair `P` with ambient space $Y$, the quotient map $\pi : E(Y) \to B(Y)$ of the Borel
construction is a principal `Circle`-bundle (`SymplecticGeometry.circleBorel.isPrincipal`). This
file makes that structure available by instances, on the family of fibres
`SymplecticGeometry.circleBorel.fiber P` of $\pi$ (Tau Ceti's `TauCeti.MapFiber`): the fibre bundle
structure of the atlas `SymplecticGeometry.circleBorel.atlas`, the right action of `Circle` on the
fibres, which is its action on $E(Y)$ (`SymplecticGeometry.circleBorel.coe_op_smul`), and the
principal bundle structure.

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
(`SymplecticGeometry.circleBorel.proj_sphereBundleHomeomorph`); its inverse sends `[x, g]`, for
`g : Circle`, to `g • x`. It is the composite of three maps: Tau Ceti's
`TauCeti.MapFiber.totalSpaceHomeomorph`, from $E(Y)$ to the total space of the fibres of $\pi$; the
homeomorphism `TauCeti.AssociatedBundle.principalHomeomorph` of the principal bundle with its
associated bundle whose fibre is the unit circle of `𝕃 1`, on which `Circle` acts simply
transitively (`TauCeti.CharacterLine.isHomeomorph_smul_sphere`); and the embedding induced by
the inclusion of that circle in `𝕃 1` (`TauCeti.AssociatedBundle.isEmbedding_totalSpaceMap`), whose
image is the unit sphere bundle. The last two steps follow Tau Ceti's
`TauCeti.AssociatedBundle.sphereBundleHomeomorph` and
`TauCeti.AssociatedBundle.range_totalSpaceMap_subtypeMulActionHom`, which ask the base and the model
fibre to lie in one universe and so do not apply to $B(Y)$ in an arbitrary universe.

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

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), §8.1][Pardon2016]
* D. Husemoller, *Fibre Bundles*, 3rd ed., Graduate Texts in Mathematics 20, Springer, 1994,
  Chapter 4 (associated bundles).
-/

public section

noncomputable section

universe u

open Bundle MulOpposite TauCeti

namespace SymplecticGeometry

namespace circleBorel

attribute [local instance] CirclePair.mulAction

variable (P : CirclePair.{u})

/-- The fibres of the quotient map $\pi : E(Y) \to B(Y)$ of the Borel construction of a circle
pair `P`. They carry, as instances, the fibre bundle structure of `circleBorel.atlas P`, the right
action of `Circle` by its action on $E(Y)$, and the structure of a principal `Circle`-bundle
(`circleBorel.isPrincipal`). -/
abbrev fiber : baseSpace P → Type u :=
  MapFiber (Quotient.mk (MulAction.orbitRel Circle (totalSpace P)))

instance : FiberBundle Circle (fiber P) :=
  (atlas P).fiberBundle

instance (b : baseSpace P) : MulAction Circleᵐᵒᵖ (fiber P b) :=
  letI := MulAction.toMulOpposite Circle (totalSpace P)
  MapFiber.mulAction (MulAction.quotientMk_toMulOpposite_smul (G := Circle) (X := totalSpace P)) b

variable {P} in
/-- `Circle` acts on the right on the fibres of $\pi$ as it acts on $E(Y)$. -/
theorem coe_op_smul {b : baseSpace P} (g : Circle) (x : fiber P b) :
    ((op g • x : fiber P b) : totalSpace P) = g • (x : totalSpace P) := by
  simp

instance : PrincipalBundle Circle (fiber P) :=
  isPrincipal P

/-- The **line bundle of the Borel construction** of a circle pair `P` with ambient space $Y$:
the complex line bundle $E(Y) \times_{S^1} \mathbb{C}$ over $B(Y)$, the bundle of weight one of
the principal `Circle`-bundle $E(Y) \to B(Y)$. -/
abbrev lineBundle : baseSpace P → Type _ :=
  PowerBundle (fiber P) 1

/-! ### $E(Y)$ as the unit circle bundle of `lineBundle P` -/

section SphereBundle

-- The action of `Circle` on the unit sphere of `𝕃 1` is the one by isometries of `𝕃 1`, for which
-- the inclusion of the sphere is equivariant (`TauCeti.Sphere.subtypeMulActionHom`), and not its
-- weight one action as a sphere of a complex normed space, `Circle.instMulActionSphere`.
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

/-- The homeomorphism `sphereBundleHomeomorph` sends `x` to the class `[x, 1]` over the orbit of
`x`. -/
theorem coe_sphereBundleHomeomorph_apply (x : totalSpace P) :
    (sphereBundleHomeomorph P x : TotalSpace (𝕃 1) (lineBundle P)) =
      ⟨quotientMap P x, AssociatedBundle.mk Circle
        (⟨x, (quotientMap_apply P x).symm⟩ : fiber P (quotientMap P x))
        ((CharacterLine.toComplex _).symm 1)⟩ := by
  have key : ∀ (b : baseSpace P) (h : Quotient.mk _ x = b),
      (⟨Quotient.mk _ x, AssociatedBundle.mk Circle (⟨x, rfl⟩ : fiber P (Quotient.mk _ x))
        ((CharacterLine.toComplex _).symm 1)⟩ : TotalSpace (𝕃 1) (lineBundle P)) =
      ⟨b, AssociatedBundle.mk Circle (⟨x, h⟩ : fiber P b)
        ((CharacterLine.toComplex _).symm 1)⟩ := by
    rintro _ rfl
    rfl
  exact (toLineBundle_apply P x).trans (key _ _)

/-- The homeomorphism `sphereBundleHomeomorph` lies over the quotient map $E(Y) \to B(Y)$. -/
@[simp]
theorem proj_sphereBundleHomeomorph (x : totalSpace P) :
    (sphereBundleHomeomorph P x : TotalSpace (𝕃 1) (lineBundle P)).proj = quotientMap P x := by
  rw [coe_sphereBundleHomeomorph_apply]

/-- The inverse of `sphereBundleHomeomorph` sends the class `[p, g]` of a point `p` of $E(Y)$
and of a unit vector `g : Circle` of `𝕃 1` to `g • p`. -/
theorem sphereBundleHomeomorph_symm_mk {b : baseSpace P} (p : fiber P b) (g : Circle)
    (hg : (⟨b, AssociatedBundle.mk Circle p ((CharacterLine.toComplex _).symm g)⟩ :
      TotalSpace (𝕃 1) (lineBundle P)) ∈ sphereBundle (𝕃 1) (lineBundle P)) :
    (sphereBundleHomeomorph P).symm ⟨_, hg⟩ = g • (p : totalSpace P) := by
  rw [Homeomorph.symm_apply_eq]
  obtain ⟨x, rfl⟩ := p
  -- The point `g • x` of the fibre over its orbit is `x · g` in the fibre over the orbit of `x`.
  have hz : (⟨quotientMap P (g • x), ⟨g • x, (quotientMap_apply P _).symm⟩⟩ :
      TotalSpace Circle (fiber P)) = ⟨Quotient.mk _ x, op g • ⟨x, rfl⟩⟩ :=
    (MapFiber.totalSpaceHomeomorph Circle _).injective (by
      rw [MapFiber.totalSpaceHomeomorph_apply, MapFiber.totalSpaceHomeomorph_apply, coe_op_smul])
  refine Subtype.ext ((coe_sphereBundleHomeomorph_apply _).trans ?_).symm
  refine (congrArg (fun z : TotalSpace Circle (fiber P) ↦ (⟨z.proj, AssociatedBundle.mk Circle z.snd
    ((CharacterLine.toComplex _).symm 1)⟩ : TotalSpace (𝕃 1) (lineBundle P))) hz).trans ?_
  dsimp only
  rw [AssociatedBundle.mk_smul]
  congr 2
  refine (CharacterLine.toComplex _).injective ?_
  rw [CharacterLine.toComplex_smul_id_zpow, ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearEquiv.apply_symm_apply, mul_one]
  exact zpow_one _

end SphereBundle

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
