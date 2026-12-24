/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Topology.VectorBundle.Associated.EulerClass
public import SymplecticGeometry.Topology.FiberBundle.Pullback
public import SymplecticGeometry.Topology.VectorBundle.Associated.Circle.Power
import SymplecticGeometry.Topology.VectorBundle.Orientation.Complex.LineBundle

/-!
# Euler classes of the line bundles of weight `k` of a principal circle bundle

For a principal `Circle`-bundle `P → B` and an integer `k`, the complex line bundle
`SymplecticGeometry.PowerBundle P k` of weight `k`, defined in
`SymplecticGeometry/Topology/VectorBundle/Associated/Circle/Power.lean`, is Tau Ceti's associated
bundle of the line of the character `z ↦ zᵏ` of `Circle`. Its Euler class
(`TauCeti.complexEulerClass`) is therefore Tau Ceti's
`TauCeti.PrincipalBundle.characterFirstChernClass` of that character
(`TauCeti.PrincipalBundle.complexEulerClass_associatedBundle_characterLine`), and since the first
Chern class of a character is additive in the character
(`TauCeti.PrincipalBundle.characterFirstChernClass_zpow`), the Euler class of weight `k` is `k`
times that of weight one, over every base. Only the topology of `P` is used.

Write `e = e(PowerBundle P 1)`, a class of degree two with values in `ULift ℤ`, and `e ⌣ e` for
its cup square (the cup product of `TauCeti.complexEulerClass_prod`). By that Whitney formula and
the first result, the cup product being bilinear, the Euler class of the rank-two complex bundle
`PowerBundle P k ×ᵇ PowerBundle P k` is `k ^ 2 • (e ⌣ e)`, again over every base.

For the unitary frames of a Hermitian line bundle `V`, the bundle of weight one is identified with
`V`, and its Euler class with that of `V`, in
`SymplecticGeometry/Geometry/Manifold/VectorBundle/Associated/Circle/Power.lean`.

## Main results

* `SymplecticGeometry.PowerBundle.complexEulerClass_eq_zsmul`:
  `e(PowerBundle P k) = k • e(PowerBundle P 1)`.
* `SymplecticGeometry.PowerBundle.complexEulerClass_prod_self`:
  `e(PowerBundle P k ×ᵇ PowerBundle P k) = k ^ 2 • (e(PowerBundle P 1) ⌣ e(PowerBundle P 1))`.
* `SymplecticGeometry.PowerBundle.exists_orthonormalBasis_orientation_eq_complex`: each fibre
  has an orthonormal real basis `(v, i v)` that is positive for the orientation of a complex line,
  the orientation for which the Euler class is defined.

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], §7.4
  (the powers of the prequantum line bundle).
* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton University Press, 1974, §9 and §14 (the Whitney formula).
-/

public section

open Bundle CategoryTheory Module TauCeti

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

namespace SymplecticGeometry

namespace PowerBundle

variable {B : Type} [TopologicalSpace B]
  (P : B → Type) [TopologicalSpace (TotalSpace Circle P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle Circle P] [∀ b, MulAction Circleᵐᵒᵖ (P b)] [PrincipalBundle Circle P]

/-- The Euler class of `PowerBundle P k` is `k` times that of `PowerBundle P 1`. -/
theorem complexEulerClass_eq_zsmul (k : ℤ) :
    complexEulerClass (r := 0) (𝕃 k) (PowerBundle P k) (CharacterLine.finrank_eq_one _) =
      k • complexEulerClass (r := 0) (𝕃 1) (PowerBundle P 1)
        (CharacterLine.finrank_eq_one _) := by
  rw [PrincipalBundle.complexEulerClass_associatedBundle_characterLine,
    PrincipalBundle.complexEulerClass_associatedBundle_characterLine,
    PrincipalBundle.characterFirstChernClass_zpow, zpow_one]

/-- The Euler class of the fibrewise product `PowerBundle P k ×ᵇ PowerBundle P k`, a complex
bundle of rank two, is `k ^ 2` times the cup square of the Euler class of `PowerBundle P 1`. -/
theorem complexEulerClass_prod_self (k : ℤ) :
    complexEulerClass (r := 1) (𝕃 k × 𝕃 k)
        (PowerBundle P k ×ᵇ PowerBundle P k)
        (by rw [finrank_prod, CharacterLine.finrank_eq_one]) =
      k ^ 2 • (TopCat.of B).singularCup ℤ
        (ModuleCat.uliftTensorSelfIso ℤ).inv (ModuleCat.uliftTensorSelfIso ℤ).hom 2 2 4 rfl
        (complexEulerClass (r := 0) (𝕃 1) (PowerBundle P 1)
          (CharacterLine.finrank_eq_one _))
        (complexEulerClass (r := 0) (𝕃 1) (PowerBundle P 1)
          (CharacterLine.finrank_eq_one _)) := by
  rw [complexEulerClass_prod (CharacterLine.finrank_eq_one _) (CharacterLine.finrank_eq_one _),
    complexEulerClass_eq_zsmul, map_zsmul, map_zsmul, ← LinearMap.evalAddMonoidHom_apply,
    map_zsmul, LinearMap.evalAddMonoidHom_apply, smul_smul, ← sq]

variable {P} in
/-- **Positive unitary frames of the bundle of weight `k`.** Every fibre of `PowerBundle P k` has
an orthonormal real basis of the form `(v, i v)` whose orientation is the canonical orientation of
a complex line (`TauCeti.VectorBundleOrientation.complex`), indexed by `Fin 2`. -/
theorem exists_orthonormalBasis_orientation_eq_complex (k : ℤ) (x : B) :
    ∃ b : OrthonormalBasis (Fin 2) ℝ (PowerBundle P k x),
      b.toBasis.orientation = VectorBundleOrientation.reindex
        (finCongr (by rw [CharacterLine.finrank_eq_one]))
        (VectorBundleOrientation.complex (𝕃 k) (PowerBundle P k)) x ∧
      b 1 = Complex.I • b 0 := by
  -- The basis `(1, i)` of `ℂ`, carried to the fibre by the frame `[p, 1]` of a point `p`.
  let e := (frameEquiv (k := k) ((FiberBundle.homeomorphAt Circle P x).symm 1)).symm
  let f : ℂ ≃ₗᵢ[ℝ] PowerBundle P k x :=
    { e.toLinearEquiv.restrictScalars ℝ with norm_map' := e.norm_map }
  have hf (z : ℂ) : f z = e z := (rfl)
  refine ⟨Complex.orthonormalBasisOneI.map f, ?_, ?_⟩
  · rw [OrthonormalBasis.toBasis_map, Basis.orientation_map, Complex.toBasis_orthonormalBasisOneI,
      ← Complex.orientation, ← VectorBundleOrientation.map_lineCoord_symm
        (CharacterLine.finrank_eq_one _) (show e 1 ≠ 0 by simp)]
    congr 2
    ext z
    simp [hf, VectorBundle.lineCoord_symm_apply, ← _root_.map_smul]
  · rw [OrthonormalBasis.map_apply, OrthonormalBasis.map_apply, hf, hf, ← _root_.map_smul]
    simp

end PowerBundle

end SymplecticGeometry

end
