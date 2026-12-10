/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.FiberBundle.SphereBundle.Classification
public import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.Power.Sphere
import TauCeti.Geometry.Manifold.FiberBundle.Associated.Principal
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Analysis.InnerProductSpace.Complex
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Hermitian.Basic

/-!
# Associated bundles of an arbitrary smooth principal circle bundle

`SymplecticGeometry.diffeomorphicOver_associatedBundle_of_chernNumber_eq` of
`SphereBundle/Classification.lean` compares the associated bundles `P ×_{S¹} X` of the unitary
frame bundles `P` of two Hermitian line bundles, given by the class
`SymplecticGeometry.Bundle.ContMDiffHermitianMetric`, over a closed connected oriented surface
`S`. This file extends the comparison to an arbitrary smooth principal `Circle`-bundle `Q`, through
the complex line bundle `PowerBundle Q 1 = Q ×_{S¹} ℂ` of weight one.

* The unit frame map `SymplecticGeometry.PowerBundle.unitFrame 1` of `Power/Sphere.lean` sends a
  point `q` to the frame `z ↦ [q, z]`; it is smooth and `Circle`-equivariant, so Tau Ceti's
  `TauCeti.AssociatedBundle.diffeomorphOfEquivariant` turns it into a diffeomorphism over the base
  from `Q ×_{S¹} X` to the associated bundle of the unitary frames of `PowerBundle Q 1`
  (`SymplecticGeometry.PowerBundle.diffeomorphicOver_associatedBundle_unitFrame`), for every
  manifold `X` with a smooth action of the circle.
* The fibres of `PowerBundle Q 1` carry Tau Ceti's own Hermitian products, not those of a
  `ContMDiffHermitianMetric`. So the comparison is restated for a complex line bundle `V` whose
  fibres already carry Hermitian products and real inner products for the same norm, the real ones
  smooth (`IsContMDiffRiemannianBundle`), against a Hermitian line bundle `V'`
  (`diffeomorphicOver_associatedBundle_of_chernNumber_eq_of_isContMDiffRiemannianBundle`).
  The real inner products of `V` form a smooth metric, Tau Ceti's
  `Bundle.ContMDiffRiemannianMetric.ofInnerProductSpace`, invariant under `i`, so the symplectic
  bundle `SymplecticSurfaceBundle.hermitian` of that metric is defined. When the Chern numbers
  agree, the isomorphism property of the first Chern number
  (`SymplecticSurfaceBundle.symplecticChernNumber_nonempty_iso_iff`) gives a smooth family of real
  isomorphisms `Ψ` preserving the forms `⟪i v, w⟫_ℝ`, and its map of unitary frames
  `SymplecticGeometry.Bundle.symplecticFrameMap`, which takes the fibre instances as given, gives
  the diffeomorphism
  (`SymplecticGeometry.Bundle.diffeomorphicOver_associatedBundle_of_real_inner_I_smul`). The
  proof follows that of `SymplecticGeometry.diffeomorphicOver_associatedBundle_of_chernNumber_eq`.

Together: `Q ×_{S¹} X` is diffeomorphic over `S` to the associated bundle of the unitary frames of
every Hermitian line bundle whose first Chern number is that of `PowerBundle Q 1`
(`SymplecticGeometry.diffeomorphicOver_associatedBundle_of_chernNumber_powerBundle_eq`), such as
the clutching line bundle of `SymplecticGeometry.ruledSurfaceDisc S` with that number
(`SymplecticGeometry.diffeomorphicOver_associatedBundle_clutchingLineBundle`). With
`X = OnePoint ℂ`, this brings every smooth principal circle bundle to the setting of
`SymplecticGeometry.exists_diffeomorph_prod_iff_even_chernNumber`.

## Main results

* `SymplecticGeometry.PowerBundle.diffeomorphicOver_associatedBundle_unitFrame`:
  `Q ×_{S¹} X` is diffeomorphic over the base to the associated bundle of the unitary frames of
  `PowerBundle Q 1`.
* `SymplecticGeometry.Bundle.diffeomorphicOver_associatedBundle_of_real_inner_I_smul`: a smooth
  family of real linear maps preserving the forms `⟪i v, w⟫_ℝ` gives a diffeomorphism over the
  base of the associated bundles of the unitary frames.
* `diffeomorphicOver_associatedBundle_of_chernNumber_eq_of_isContMDiffRiemannianBundle`:
  line bundles with given Hermitian products and Hermitian line bundles with the same Chern number
  have diffeomorphic associated bundles of unitary frames.
* `SymplecticGeometry.diffeomorphicOver_associatedBundle_of_chernNumber_powerBundle_eq`,
  `SymplecticGeometry.diffeomorphicOver_associatedBundle_clutchingLineBundle`: the comparison for
  an arbitrary smooth principal circle bundle over `S`.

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

/-! ### Symplectic maps of line bundles with given Hermitian products -/

namespace Bundle

open scoped VectorBundle.ComplexToReal

variable {EB HB B F F' : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {I : ModelWithCorners ℝ EB HB} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold I ∞ B]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedSpace ℂ F'] [IsScalarTower ℝ ℂ F']
  {V V' : B → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℂ (V x)]
  [∀ x, InnerProductSpace ℝ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)]
  [∀ x, NormedAddCommGroup (V' x)] [∀ x, InnerProductSpace ℂ (V' x)]
  [∀ x, InnerProductSpace ℝ (V' x)] [∀ x, IsScalarTower ℝ ℂ (V' x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℂ F V]
  [TopologicalSpace (TotalSpace F' V')] [FiberBundle F' V'] [VectorBundle ℂ F' V']
  [ContMDiffVectorBundle ∞ F V I] [IsContMDiffRiemannianBundle I ∞ F V]
  [ContMDiffVectorBundle ∞ F' V' I] [IsContMDiffRiemannianBundle I ∞ F' V']
  [ContinuousFiberNorm F V] [Fact (finrank ℂ F = 1)]
  [ContinuousFiberNorm F' V'] [Fact (finrank ℂ F' = 1)]

/-- **Symplectic maps of line bundles give diffeomorphic associated bundles.** Let `V` and `V'` be
smooth complex line bundles whose fibres carry Hermitian products and real inner products for the
same norm, the real ones smooth. A smooth family `Ψ` of real linear maps `V x → V' x` preserving
the forms `⟪i v, w⟫_ℝ` gives, for every manifold `X` with a smooth action of the circle, a
diffeomorphism over the base between the associated bundles with fibre `X` of the unitary frame
bundles of `V` and of `V'`, through the map of unitary frames `symplecticFrameMap F' Ψ`. -/
theorem diffeomorphicOver_associatedBundle_of_real_inner_I_smul {Ψ : ∀ x, V x →ₗ[ℝ] V' x}
    (hΨ : ∀ x v w, inner ℝ (Complex.I • Ψ x v) (Ψ x w) = inner ℝ (Complex.I • v) w)
    (hs : ContMDiff (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F')) ∞
      (fun p : TotalSpace F V ↦ TotalSpace.mk' F' p.proj (Ψ p.proj p.snd))) :
    ManifoldTotalSpace.DiffeomorphicOver (I.prod IX) (I.prod IX) ∞
      X (AssociatedBundle Circle (Fiber ℂ F V ℂ) X)
      X (AssociatedBundle Circle (Fiber ℂ F' V' ℂ) X) := by
  refine ManifoldTotalSpace.diffeomorphicOver_iff.2
    ⟨AssociatedBundle.diffeomorphOfEquivariant (IF := IX) (MonoidHom.id Circle)
      (symplecticFrameMap F' Ψ) (fun b p g ↦ symplecticFrameMap_op_circle_smul hΨ b g p)
      (by
        rw [← ManifoldTotalSpace.fiberwiseMap_eq]
        exact contMDiff_symplecticFrameMap hΨ hs)
      (fun _ _ ↦ rfl), ManifoldTotalSpace.isOverBase_iff.2 fun y ↦ ?_⟩
  obtain ⟨z, rfl⟩ := (ManifoldTotalSpace.homeomorph _ _).surjective y
  rw [AssociatedBundle.diffeomorphOfEquivariant_apply, ManifoldTotalSpace.proj_homeomorph_apply,
    ManifoldTotalSpace.proj_homeomorph_apply]

end Bundle

/-! ### Line bundles over a surface with equal Chern numbers -/

section Surface

open SymplecticGeometry.Bundle
open scoped VectorBundle.ComplexToReal

variable {S : ClosedConnectedOrientedSurface}
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [IsScalarTower ℝ ℂ F] [Fact (finrank ℂ F = 1)]
  {V : S → Type} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℂ (V x)]
  [∀ x, InnerProductSpace ℝ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℂ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 2)] [IsContMDiffRiemannianBundle (𝓡 2) ∞ F V]
  [ContinuousFiberNorm F V]
  {F' : Type} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedSpace ℂ F']
  [IsScalarTower ℝ ℂ F'] [Fact (finrank ℂ F' = 1)]
  {V' : S → Type} [∀ x, AddCommGroup (V' x)] [∀ x, Module ℝ (V' x)] [∀ x, Module ℂ (V' x)]
  [∀ x, IsScalarTower ℝ ℂ (V' x)] [∀ x, TopologicalSpace (V' x)]
  [∀ x, IsTopologicalAddGroup (V' x)] [∀ x, ContinuousSMul ℝ (V' x)]
  [TopologicalSpace (TotalSpace F' V')] [FiberBundle F' V'] [VectorBundle ℂ F' V']
  [ContMDiffVectorBundle ∞ F' V' (𝓡 2)] [ContMDiffHermitianMetric (𝓡 2) ∞ F' V']

omit [ContinuousFiberNorm F V] in
/-- A line bundle `V` with given Hermitian products and a Hermitian line bundle `V'` with the same
first Chern number have a smooth family of real isomorphisms that carries the forms
`⟪i v, w⟫_ℝ` of `V` to those of the metric of `V'`. -/
private theorem exists_real_inner_I_smul_of_chernNumber_eq
    (h : chernNumber (S.o.toHomologicalOrientation (finrank_euclideanSpace_fin (n := 2)))
        (finrank_euclideanSpace_fin (n := 2)) F V =
      chernNumber (S.o.toHomologicalOrientation (finrank_euclideanSpace_fin (n := 2)))
        (finrank_euclideanSpace_fin (n := 2)) F' V') :
    ∃ Ψ : ∀ x, V x →ₗ[ℝ] V' x,
      (∀ x v w, (ContMDiffHermitianMetric.metric (I := 𝓡 2) (F := F') (V := V')).inner x
        (Complex.I • Ψ x v) (Ψ x w) = inner ℝ (Complex.I • v) w) ∧
      ContMDiff ((𝓡 2).prod 𝓘(ℝ, F)) ((𝓡 2).prod 𝓘(ℝ, F')) ∞
        (fun p : TotalSpace F V ↦ TotalSpace.mk' F' p.proj (Ψ p.proj p.snd)) := by
  have : FiniteDimensional ℂ F := Module.finite_of_finrank_eq_succ (Fact.out (p := _ = 1))
  have : FiniteDimensional ℝ F := Module.Finite.trans ℂ F
  have : FiniteDimensional ℂ F' := Module.finite_of_finrank_eq_succ (Fact.out (p := _ = 1))
  have : FiniteDimensional ℝ F' := Module.Finite.trans ℂ F'
  -- The real inner products of `V`, as a smooth metric invariant under `i`.
  let g := ContMDiffRiemannianMetric.ofInnerProductSpace (𝓡 2) ∞ F V
  have hI : ∀ x (v w : V x), g.inner x (Complex.I • v) (Complex.I • w) = g.inner x v w :=
    fun x v w ↦ by
      rw [ContMDiffRiemannianMetric.ofInnerProductSpace_inner,
        ContMDiffRiemannianMetric.ofInnerProductSpace_inner,
        real_inner_smul_smul_of_norm_eq_one Complex.norm_I]
  -- Its scoped instances are not opened here, so they do not compete with those of `V`.
  let hV : ContMDiffHermitianMetric (𝓡 2) ∞ F V := ⟨g, hI⟩
  obtain ⟨Φ⟩ := (SymplecticSurfaceBundle.symplecticChernNumber_nonempty_iso_iff
    (E := SymplecticSurfaceBundle.hermitian S F V)
    (E' := SymplecticSurfaceBundle.hermitian S F' V')).2
    ⟨by rw [SymplecticSurfaceBundle.hermitian_n, SymplecticSurfaceBundle.hermitian_n,
        Fact.out (p := finrank ℂ F = 1), Fact.out (p := finrank ℂ F' = 1)],
      (SymplecticSurfaceBundle.symplecticChernNumber_hermitian F V).trans
        (h.trans (SymplecticSurfaceBundle.symplecticChernNumber_hermitian F' V').symm)⟩
  refine ⟨fun x ↦ (Φ.toFun x : V x →ₗ[ℝ] V' x), fun x v w ↦ ?_, Φ.contMDiff⟩
  have h := Φ.form_apply_toFun x v w
  rw [SymplecticSurfaceBundle.hermitian_form_apply, SymplecticSurfaceBundle.hermitian_form_apply,
    ContMDiffHermitianMetric.real_inner_eq, ContMDiffHermitianMetric.real_inner_eq] at h
  exact h.trans (ContMDiffRiemannianMetric.ofInnerProductSpace_inner x _ _)

open scoped ContMDiffHermitianMetric

/-- **Line bundles with equal Chern numbers have diffeomorphic associated bundles**, for a line
bundle with given Hermitian products. Let `V` be a smooth complex line bundle over `S` whose fibres
carry Hermitian products and real inner products for the same norm, the real ones smooth, and `V'`
a complex line bundle with a smooth Hermitian metric, with the same first Chern number. Then for
every manifold `X` with a smooth action of the circle, the associated bundles with fibre `X` of
the unitary frame bundles of `V` and of `V'` are diffeomorphic over `S`. -/
theorem diffeomorphicOver_associatedBundle_of_chernNumber_eq_of_isContMDiffRiemannianBundle
    (h : chernNumber (S.o.toHomologicalOrientation (finrank_euclideanSpace_fin (n := 2)))
        (finrank_euclideanSpace_fin (n := 2)) F V =
      chernNumber (S.o.toHomologicalOrientation (finrank_euclideanSpace_fin (n := 2)))
        (finrank_euclideanSpace_fin (n := 2)) F' V') :
    ManifoldTotalSpace.DiffeomorphicOver ((𝓡 2).prod IX) ((𝓡 2).prod IX) ∞
      X (AssociatedBundle Circle (Fiber ℂ F V ℂ) X)
      X (AssociatedBundle Circle (Fiber ℂ F' V' ℂ) X) := by
  have : FiniteDimensional ℂ F' := Module.finite_of_finrank_eq_succ (Fact.out (p := _ = 1))
  have : FiniteDimensional ℝ F' := Module.Finite.trans ℂ F'
  obtain ⟨Ψ, hΨ, hs⟩ := exists_real_inner_I_smul_of_chernNumber_eq h
  refine diffeomorphicOver_associatedBundle_of_real_inner_I_smul (fun x v w ↦ ?_) hs
  rw [ContMDiffHermitianMetric.real_inner_eq]
  exact hΨ x v w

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
    (diffeomorphicOver_associatedBundle_of_chernNumber_eq_of_isContMDiffRiemannianBundle h)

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

end Surface

end SymplecticGeometry
