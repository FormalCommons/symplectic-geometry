/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.Circle.Chains
public import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.Power.Basic
import TauCeti.Topology.VectorBundle.SphereBundle.LocallyTrivial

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

The examples at the end check that the structures of Tau Ceti's associated bundles apply to it:
real and complex vector bundle, Hermitian fibres with continuous norm, complex rank one, and the
local triviality of its unit sphere bundle `TauCeti.sphereBundle`.

## Main definitions

* `SymplecticGeometry.circleBorel.fiber`: the fibres of the Borel quotient $E(Y) \to B(Y)$, with
  their principal `Circle`-bundle structure as instances.
* `SymplecticGeometry.circleBorel.lineBundle`: the complex line bundle
  $E(Y) \times_{S^1} \mathbb{C}$ over $B(Y)$.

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

open CirclePair

attribute [local instance] CirclePair.mulAction CirclePair.continuousSMul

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
    ((op g • x : fiber P b) : totalSpace P) = g • (x : totalSpace P) :=
  letI := MulAction.toMulOpposite Circle (totalSpace P)
  (MapFiber.coe_smul _ (op g) x).trans (MulAction.toMulOpposite_op_smul g (x : totalSpace P))

instance : PrincipalBundle Circle (fiber P) :=
  isPrincipal P

/-- The **line bundle of the Borel construction** of a circle pair `P` with ambient space $Y$:
the complex line bundle $E(Y) \times_{S^1} \mathbb{C}$ over $B(Y)$, the bundle of weight one of
the principal `Circle`-bundle $E(Y) \to B(Y)$. -/
abbrev lineBundle : baseSpace P → Type _ :=
  PowerBundle (fiber P) 1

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
