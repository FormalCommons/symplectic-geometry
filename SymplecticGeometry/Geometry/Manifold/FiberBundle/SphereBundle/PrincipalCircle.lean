/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.FiberBundle.SphereBundle.Classification
import SymplecticGeometry.Geometry.Manifold.FiberBundle.SphereBundle.EqualChernNumber
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.Power.Sphere
import TauCeti.Geometry.Manifold.FiberBundle.Associated.Principal

/-!
# Associated bundles of an arbitrary smooth principal circle bundle

`SymplecticGeometry.diffeomorphicOver_associatedBundle_of_chernNumber_eq` of
`SphereBundle/EqualChernNumber.lean` compares, for every manifold `X` with a smooth circle action,
the associated bundles with fibre `X` of the unitary frame bundles of two line bundles over a
closed connected oriented surface `S` with the same first Chern number. This file extends the
comparison to an arbitrary smooth principal `Circle`-bundle `Q`, through the complex line bundle
`PowerBundle Q 1 = Q ×_{S¹} ℂ` of weight one.

The unit frame map `SymplecticGeometry.PowerBundle.unitFrame 1` of `Power/Sphere.lean` sends a
point `q` to the frame `z ↦ [q, z]`; it is smooth and `Circle`-equivariant, so Tau Ceti's
`TauCeti.AssociatedBundle.diffeomorphOfEquivariant` turns it into a diffeomorphism over the base
from `Q ×_{S¹} X` to the associated bundle of the unitary frames of `PowerBundle Q 1`
(`SymplecticGeometry.PowerBundle.diffeomorphicOver_associatedBundle_unitFrame`). The fibres of
`PowerBundle Q 1` carry Tau Ceti's own Hermitian products, not those of a
`ContMDiffHermitianMetric`, and the comparison of `EqualChernNumber.lean` takes such fibre
instances as given.

Together: `Q ×_{S¹} X` is diffeomorphic over `S` to the associated bundle of the unitary frames of
every Hermitian line bundle whose first Chern number is that of `PowerBundle Q 1`
(`SymplecticGeometry.diffeomorphicOver_associatedBundle_of_chernNumber_powerBundle_eq`), such as
the clutching line bundle of `SymplecticGeometry.ruledSurfaceDisc S` with that number
(`SymplecticGeometry.diffeomorphicOver_associatedBundle_clutchingLineBundle`). With
`X = OnePoint ℂ`, this brings every smooth principal circle bundle to the setting of
`SymplecticGeometry.exists_diffeomorph_prod_iff_even_chernNumber`, which then gives the parity
criterion for every smooth principal circle bundle `P` over `S`: `P ×_{S¹} OnePoint ℂ` is trivial
over `S` exactly when the first Chern number of `PowerBundle P 1`, the Euler number of `P`, is
even (`SymplecticGeometry.exists_diffeomorph_prod_iff_even_chernNumber_powerBundle`).

## Main results

* `SymplecticGeometry.PowerBundle.diffeomorphicOver_associatedBundle_unitFrame`:
  `Q ×_{S¹} X` is diffeomorphic over the base to the associated bundle of the unitary frames of
  `PowerBundle Q 1`.
* `SymplecticGeometry.diffeomorphicOver_associatedBundle_of_chernNumber_powerBundle_eq`,
  `SymplecticGeometry.diffeomorphicOver_associatedBundle_clutchingLineBundle`: the comparison for
  an arbitrary smooth principal circle bundle over `S`.
* `SymplecticGeometry.exists_diffeomorph_prod_iff_even_chernNumber_powerBundle`: for a smooth
  principal circle bundle `P` over `S`, `P ×_{S¹} OnePoint ℂ` is diffeomorphic over `S` to the
  product exactly when the Euler number of `P` is even.

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], §2.7 and
  Lemma 6.2.3.
-/

public section

noncomputable section

open Bundle Module MulOpposite TauCeti TauCeti.OrthonormalFrameBundle
open scoped Manifold ContDiff

/-- The line `TauCeti.CharacterLine (ContinuousMonoidHom.id Circle ^ k)` of the character
`z ↦ zᵏ` of the circle. -/
local notation:max "𝕃" k:max => CharacterLine (ContinuousMonoidHom.id Circle ^ (k : ℤ))

namespace SymplecticGeometry

attribute [local instance] finrank_real_complex_fact' Bundle.contMDiffFiberBundle_circleFiber

variable {EX HX X : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX]
  {IX : ModelWithCorners ℝ EX HX} [TopologicalSpace X] [ChartedSpace HX X] [MulAction Circle X]
  [ContinuousSMul Circle X] [ContMDiffSMul (𝓡 1) IX ∞ Circle X]

/-! ### The unit frame map -/

namespace PowerBundle

variable {B : Type*} [TopologicalSpace B] {Q : B → Type*}
  [TopologicalSpace (TotalSpace Circle Q)] [∀ b, TopologicalSpace (Q b)] [FiberBundle Circle Q]
  [∀ b, MulAction Circleᵐᵒᵖ (Q b)] [PrincipalBundle Circle Q]
  {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} [ChartedSpace HB B] [IsManifold IB ∞ B]
  [ContMDiffFiberBundle ∞ Circle Q IB (𝓡 1)]

/-- **A principal circle bundle and the unitary frames of its line bundle of weight one have
diffeomorphic associated bundles.** For a smooth principal `Circle`-bundle `Q` and a manifold `X`
with a smooth action of the circle, `Q ×_{S¹} X` is diffeomorphic over the base to the associated
bundle with fibre `X` of the bundle of unitary frames of `PowerBundle Q 1`, by `[q, x] ↦
[unitFrame 1 q, x]`. -/
theorem diffeomorphicOver_associatedBundle_unitFrame :
    ManifoldTotalSpace.DiffeomorphicOver (IB.prod IX) (IB.prod IX) ∞
      X (AssociatedBundle Circle Q X)
      X (AssociatedBundle Circle (Fiber ℂ (𝕃 1) (PowerBundle Q 1) ℂ) X) := by
  refine ManifoldTotalSpace.diffeomorphicOver_iff.2
    ⟨AssociatedBundle.diffeomorphOfEquivariant (IF := IX) (MonoidHom.id Circle)
      (fun _ ↦ unitFrameAt 1) (fun _ p g ↦ by rw [unitFrameAt_op_smul, zpow_one g]; rfl)
      ((contMDiff_unitFrame 1).congr fun q ↦ ?_) (fun _ _ ↦ rfl),
      ManifoldTotalSpace.isOverBase_iff.2 fun y ↦ ?_⟩
  · obtain ⟨p, rfl⟩ := (ManifoldTotalSpace.homeomorph Circle Q).surjective q
    rw [unitFrame_homeomorph, Homeomorph.symm_apply_apply]
  · obtain ⟨z, rfl⟩ := (ManifoldTotalSpace.homeomorph _ _).surjective y
    rw [AssociatedBundle.diffeomorphOfEquivariant_apply, ManifoldTotalSpace.proj_homeomorph_apply,
      ManifoldTotalSpace.proj_homeomorph_apply]

end PowerBundle

/-! ### Principal circle bundles over a surface -/

section Surface

open SymplecticGeometry.Bundle
open scoped VectorBundle.ComplexToReal ContMDiffHermitianMetric

variable {S : ClosedConnectedOrientedSurface}
  {F' : Type} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedSpace ℂ F']
  [IsScalarTower ℝ ℂ F'] [Fact (finrank ℂ F' = 1)]
  {V' : S → Type} [∀ x, AddCommGroup (V' x)] [∀ x, Module ℝ (V' x)] [∀ x, Module ℂ (V' x)]
  [∀ x, IsScalarTower ℝ ℂ (V' x)] [∀ x, TopologicalSpace (V' x)]
  [∀ x, IsTopologicalAddGroup (V' x)] [∀ x, ContinuousSMul ℝ (V' x)]
  [TopologicalSpace (TotalSpace F' V')] [FiberBundle F' V'] [VectorBundle ℂ F' V']
  [ContMDiffVectorBundle ∞ F' V' (𝓡 2)] [ContMDiffHermitianMetric (𝓡 2) ∞ F' V']

variable {P : S → Type} [TopologicalSpace (TotalSpace Circle P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle Circle P] [∀ x, MulAction Circleᵐᵒᵖ (P x)] [PrincipalBundle Circle P]
  [ContMDiffFiberBundle ∞ Circle P (𝓡 2) (𝓡 1)]

/-- **Every smooth principal circle bundle has the associated bundles of a Hermitian line bundle
with the same Chern number.** Let `P` be a smooth principal `Circle`-bundle over `S`, and `V'` a
complex line bundle with a smooth Hermitian metric whose first Chern number is that of
`PowerBundle P 1 = P ×_{S¹} ℂ`. Then for every manifold `X` with a smooth action of the circle,
`P ×_{S¹} X` is diffeomorphic over `S` to the associated bundle with fibre `X` of the unitary frame
bundle of `V'`. -/
theorem diffeomorphicOver_associatedBundle_of_chernNumber_powerBundle_eq
    (h : chernNumber (S.o.toHomologicalOrientation (finrank_euclideanSpace_fin (n := 2)))
        (finrank_euclideanSpace_fin (n := 2)) (𝕃 1) (PowerBundle P 1) =
      chernNumber (S.o.toHomologicalOrientation (finrank_euclideanSpace_fin (n := 2)))
        (finrank_euclideanSpace_fin (n := 2)) F' V') :
    ManifoldTotalSpace.DiffeomorphicOver ((𝓡 2).prod IX) ((𝓡 2).prod IX) ∞
      X (AssociatedBundle Circle P X)
      X (AssociatedBundle Circle (Fiber ℂ F' V' ℂ) X) :=
  PowerBundle.diffeomorphicOver_associatedBundle_unitFrame.trans
    (diffeomorphicOver_associatedBundle_of_chernNumber_eq h)

variable (S) in
/-- **Every smooth principal circle bundle has the associated bundles of a clutching line
bundle.** For a smooth principal `Circle`-bundle `P` over `S` and every manifold `X` with a smooth
action of the circle, `P ×_{S¹} X` is diffeomorphic over `S` to the associated bundle with fibre
`X` of the unitary frame bundle of the clutching line bundle of `ruledSurfaceDisc S` whose exponent
is the first Chern number `c` of `PowerBundle P 1`; that line bundle has first Chern number `c`
(`chernNumber_clutchingLineBundle_unique`). -/
theorem diffeomorphicOver_associatedBundle_clutchingLineBundle :
    ManifoldTotalSpace.DiffeomorphicOver ((𝓡 2).prod IX) ((𝓡 2).prod IX) ∞
      X (AssociatedBundle Circle P X)
      X (AssociatedBundle Circle (Fiber ℂ ℂ
        (clutchingLineBundle (fun _ : Unit ↦ ruledSurfaceDisc S)
          (fun _ ↦ chernNumber (S.o.toHomologicalOrientation (finrank_euclideanSpace_fin (n := 2)))
            (finrank_euclideanSpace_fin (n := 2)) (𝕃 1) (PowerBundle P 1))
          Subsingleton.pairwise).Fiber ℂ) X) :=
  diffeomorphicOver_associatedBundle_of_chernNumber_powerBundle_eq
    (chernNumber_clutchingLineBundle_unique _ _ _).symm

/-- **The sphere bundle of a principal circle bundle is trivial exactly when its Euler number is
even.** For a smooth principal `Circle`-bundle `P` over `S`, the associated sphere bundle
`P ×_{S¹} OnePoint ℂ` is diffeomorphic over `S` to the product `S × OnePoint ℂ` if and only if the
first Chern number of the line bundle `PowerBundle P 1 = P ×_{S¹} ℂ`, which is the Euler number of
`P`, is even. This extends `exists_diffeomorph_prod_iff_even_chernNumber`, the case of the unitary
frame bundle of a Hermitian line bundle. -/
theorem exists_diffeomorph_prod_iff_even_chernNumber_powerBundle :
    (∃ Φ : ManifoldTotalSpace (OnePoint ℂ) (AssociatedBundle Circle P (OnePoint ℂ))
        ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℂ), (𝓡 2).prod 𝓘(ℝ, ℂ)⟯ (S × OnePoint ℂ),
      ∀ y, (Φ y).1 = ManifoldTotalSpace.proj _ _ y) ↔
    Even (chernNumber (S.o.toHomologicalOrientation (finrank_euclideanSpace_fin (n := 2)))
      (finrank_euclideanSpace_fin (n := 2)) (𝕃 1) (PowerBundle P 1)) := by
  obtain ⟨Ψ, hΨ⟩ := ManifoldTotalSpace.diffeomorphicOver_iff.1
    (diffeomorphicOver_associatedBundle_clutchingLineBundle (IX := 𝓘(ℝ, ℂ)) S (P := P)
      (X := OnePoint ℂ))
  have key := exists_diffeomorph_prod_iff_even_chernNumber (F := ℂ)
    (V := (clutchingLineBundle (fun _ : Unit ↦ ruledSurfaceDisc S)
      (fun _ ↦ chernNumber (S.o.toHomologicalOrientation (finrank_euclideanSpace_fin (n := 2)))
        (finrank_euclideanSpace_fin (n := 2)) (𝕃 1) (PowerBundle P 1))
      Subsingleton.pairwise).Fiber)
  rw [chernNumber_clutchingLineBundle_unique] at key
  rw [← key]
  constructor
  · rintro ⟨Φ, hΦ⟩
    refine ⟨Ψ.symm.trans Φ, fun y ↦ ?_⟩
    rw [Diffeomorph.coe_trans, Function.comp_apply, hΦ,
      ← ManifoldTotalSpace.isOverBase_iff.1 hΨ (Ψ.symm y), Diffeomorph.apply_symm_apply]
  · rintro ⟨Φ, hΦ⟩
    refine ⟨Ψ.trans Φ, fun y ↦ ?_⟩
    rw [Diffeomorph.coe_trans, Function.comp_apply, hΦ, ManifoldTotalSpace.isOverBase_iff.1 hΨ]

end Surface

end SymplecticGeometry
