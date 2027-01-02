/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Vertical vector fields on a product

A family of vector fields `X p` on `N`, indexed by the points `p` of a manifold `P`, gives the
vector field `q ↦ (0, X q.1 q.2)` on `P × N`, which has no component along `P`.
`ContMDiffAt.tangentBundle_zero_prodMk` says that this vector field is `C^m` at a point where the
family is jointly `C^m` in the parameter and the point.

The proof is that of Tau Ceti's `TauCeti.contMDiffAt_verticalField`, which states it over `ℝ`
for its `TauCeti.verticalField`; here it is over any nontrivially normed field `𝕜`, for the
explicit field. The vector field is the zero section of `TP` paired with the family, read through
Mathlib's `equivTangentBundleProd`, whose inverse is smooth by
`contMDiff_equivTangentBundleProd_symm`.
-/

public section

open scoped Manifold ContDiff

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {EP HP P : Type*} [NormedAddCommGroup EP] [NormedSpace 𝕜 EP] [TopologicalSpace HP]
  {IP : ModelWithCorners 𝕜 EP HP} [TopologicalSpace P] [ChartedSpace HP P]
  {E H N : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
  {J : ModelWithCorners 𝕜 E H} [TopologicalSpace N] [ChartedSpace H N]

/-- **The vertical field of a smooth family is smooth.** If the family `X p` of vector fields
on `N`, indexed by `p : P`, is jointly `C^m` at `z`, then the vector field `q ↦ (0, X q.1 q.2)`
on `P × N` is `C^m` at `z`. -/
theorem ContMDiffAt.tangentBundle_zero_prodMk [IsManifold IP 1 P] [IsManifold J 1 N] {m : ℕ∞ω}
    {X : P → Π y : N, TangentSpace J y} {z : P × N}
    (h : ContMDiffAt (IP.prod J) J.tangent m
      (fun q : P × N ↦ (⟨q.2, X q.1 q.2⟩ : TangentBundle J N)) z) :
    ContMDiffAt (IP.prod J) (IP.prod J).tangent m
      (fun q : P × N ↦ (⟨q, ((0 : EP), X q.1 q.2)⟩ : TangentBundle (IP.prod J) (P × N))) z := by
  -- The field is `equivTangentBundleProd.symm` of the pair of the zero section of `TP` and the
  -- family; the two sides agree by definition, as `equivTangentBundleProd` only repackages.
  have e : (fun q : P × N ↦
        (⟨q, ((0 : EP), X q.1 q.2)⟩ : TangentBundle (IP.prod J) (P × N))) =
      (equivTangentBundleProd IP P J N).symm ∘
        fun q ↦ (Bundle.zeroSection EP (TangentSpace IP) q.1, ⟨q.2, X q.1 q.2⟩) :=
    funext fun _ ↦ rfl
  rw [e]
  exact contMDiff_equivTangentBundleProd_symm.contMDiffAt.comp _
    ((((Bundle.contMDiff_zeroSection 𝕜 (TangentSpace IP (M := P))).comp
      contMDiff_fst).contMDiffAt).prodMk h)
