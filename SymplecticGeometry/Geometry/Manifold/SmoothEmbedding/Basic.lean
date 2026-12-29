/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
import TauCeti.Geometry.Manifold.Immersion.Basic
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.MFDeriv.Prod

/-!
# Slices of a product as smooth embeddings

If the preferred chart of `N` at `c` sends `c` to `0`, the slice `x ↦ (c, x)` of `N × M` is a
`C^n` smooth embedding. This is the companion of Tau Ceti's
`TauCeti.isSmoothEmbedding_prodMkLeft_of_extChartAt_eq_zero`, for the slice `x ↦ (x, c)`, and it
combines Tau Ceti's immersion `TauCeti.isImmersion_prodMkRight_of_extChartAt_eq_zero` with
Mathlib's topological embedding `isEmbedding_prodMkRight`.

The file also bundles the slice `x ↦ (x, c)` of `M × N`, under the same hypothesis on `c`, as a
`TauCeti.SmoothEmbedding`, with lemmas for its values and for its differential `w ↦ (w, 0)`, so
that the slices of products used in the library share one construction. Tau Ceti's
`TauCeti.SmoothEmbedding.cylinderBot` and `TauCeti.SmoothEmbedding.cylinderTop` bundle the two
ends of a cylinder in the same way.

## Main definitions

* `TauCeti.SmoothEmbedding.prodMkLeftOfExtChartAt`: the slice `x ↦ (x, c)` of `M × N`, as a
  bundled smooth embedding, when the chart at `c` sends `c` to `0`. Unlike Tau Ceti's
  `TauCeti.SmoothEmbedding.prodMkLeft`, it allows any order `n` and models with boundary.

## Main results

* `TauCeti.isSmoothEmbedding_prodMkRight_of_extChartAt_eq_zero`: the slice `x ↦ (c, x)` of a
  product is a smooth embedding when the chart at `c` sends `c` to `0`.
* `TauCeti.SmoothEmbedding.mfderiv_prodMkLeftOfExtChartAt_apply`: the differential of
  `TauCeti.SmoothEmbedding.prodMkLeftOfExtChartAt` sends `w` to `(w, 0)`.
-/

public section

open scoped Manifold

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] {G : Type*} [TopologicalSpace G]
  {J : ModelWithCorners 𝕜 E' G} {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  {n : WithTop ℕ∞}

/-- **Slices of a product.** If the preferred chart of `N` at `c` sends `c` to `0`, then the slice
`x ↦ (c, x)` of the product `N × M` is a `C^n` smooth embedding. -/
theorem isSmoothEmbedding_prodMkRight_of_extChartAt_eq_zero [IsManifold I n M] [IsManifold J n N]
    {c : N} (hc : extChartAt J c c = 0) :
    Manifold.IsSmoothEmbedding I (J.prod I) n (Prod.mk c : M → N × M) :=
  ⟨isImmersion_prodMkRight_of_extChartAt_eq_zero hc, isEmbedding_prodMkRight c⟩

namespace SmoothEmbedding

variable [IsManifold I n M] [IsManifold J n N]

variable (I M n) in
/-- **Slices of a product.** If the preferred chart of `N` at `c` sends `c` to `0`, this is the
slice `x ↦ (x, c)` of the product `M × N`, as a bundled `C^n` smooth embedding. -/
def prodMkLeftOfExtChartAt (c : N) (hc : extChartAt J c c = 0) :
    SmoothEmbedding I (I.prod J) n M (M × N) :=
  .ofIsSmoothEmbedding (fun x ↦ (x, c)) (isSmoothEmbedding_prodMkLeft_of_extChartAt_eq_zero hc)

@[simp]
theorem prodMkLeftOfExtChartAt_apply (c : N) (hc : extChartAt J c c = 0) (x : M) :
    prodMkLeftOfExtChartAt I M n c hc x = (x, c) :=
  ofIsSmoothEmbedding_apply _ _ x

theorem coe_prodMkLeftOfExtChartAt (c : N) (hc : extChartAt J c c = 0) :
    ⇑(prodMkLeftOfExtChartAt I M n c hc) = fun x ↦ (x, c) :=
  coe_ofIsSmoothEmbedding _ _

/-- The differential of the slice `x ↦ (x, c)` at `x` sends a tangent vector `w` of `M` to the
tangent vector `(w, 0)` of `M × N` at `(x, c)`. -/
theorem mfderiv_prodMkLeftOfExtChartAt_apply (c : N) (hc : extChartAt J c c = 0) (x : M)
    (w : TangentSpace I x) :
    mfderiv I (I.prod J) (prodMkLeftOfExtChartAt I M n c hc) x w = (w, 0) := by
  rw [coe_prodMkLeftOfExtChartAt]
  exact TauCeti.mfderiv_prod_left_apply _ _ w

end SmoothEmbedding

end TauCeti

end
