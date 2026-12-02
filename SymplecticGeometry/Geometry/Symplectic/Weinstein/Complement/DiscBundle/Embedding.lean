/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Complement.DiscBundle.Radial
public import SymplecticGeometry.Geometry.Symplectic.Liouville.Skeleton
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Injective

/-!
# The disc bundle embedding

This file is for Giroux's Corollary 8. It builds the map `Θ` from the disc bundle of area `1/k`
to `M`: on the punctured disc bundle it goes to the complement of the zero set of `s` through the
truncated completion of the region `W` outside a thin tube, and near the zero section it is the
tube `Ψ`.

Let `(W, σ_W, Y)` be a strong filling with `Y` Liouville on all of `W` and `W` compact, let `ψ`
be the flow of the Liouville field of its completion, which is complete, and let `e` be a
diffeomorphism from the frames `S` of the power bundle onto `∂W`, with `ι (e φ)` the point
`Ψ (discBundlePolar (φ, ε))`. For `T = -log (1 - π k ε²)`, the map `flowOutMap` sends `(φ, u)` to
the image under `completionMap` of the point `ψ_u (0, e φ)` of the completion. It is defined on all
of `S × ℝ`, but only the times `u < T` matter.

For `u < T` the point `ψ_u (0, e φ)` lies below the height `T`
(`IsStrongFilling.completionHeight_flowOf_completionField_completionEnd_zero_lt`): up to time `0`
it stays in `W`, and afterwards it is the point `(u, e φ)` of the end. So it is a point
`flowOutInteriorPoint` of the charted interior of the truncation `{completionHeight ≤ T}`, and
`flowOutMap` is `truncationInteriorDiffeomorph` at that point, read in `M`
(`flowOutMap_eq_truncationInteriorDiffeomorph`). From this:

* `flowOutMap` is a smooth local diffeomorphism at each `(φ, u)` with `u < T`: it is the swap of
  the factors, then `e`, then the flow-out `(u, x) ↦ ψ_u (0, x)`, a local diffeomorphism by Tau
  Ceti's `TauCeti.IsLiouvilleDomain.isLocalDiffeomorph_flowOf_comp`
  (`IsStrongFilling.isLocalDiffeomorph_flowOf_completionField_completionEnd_zero`), then
  `completionMap`, a local diffeomorphism at the points of that interior
  (`isLocalDiffeomorphAt_completionMap_of_mem_interior`);
* it is injective on the pairs with `u < T`: the map on the interior of the truncation is
  injective (`injective_truncationInteriorMap`), and so is the flow-out, by Tau Ceti's
  `TauCeti.IsLiouvilleDomain.injective_flowOf_comp`
  (`IsStrongFilling.injective_flowOf_completionField_completionEnd_zero`);
* for `u ≥ 0` it is `Ψ (discBundlePolar (φ, ρ u))`, `ρ = radialRadius k ε`, since the flow moves
  the points of the end along the end (`IsStrongFilling.flowOf_completionField_completionEnd`) and
  `completionMap` is that formula there (`completionMap_completionEnd`). Through the radial time,
  for `0 < r ≤ ε` it sends `(φ, radialTime k ε r)` to `Ψ (discBundlePolar (φ, r))`.

The last part glues the flow-out map to the tube. The map `discBundleEmbedding`, the map `Θ` of
the construction, is `Ψ` at the points `v` of the disc bundle of area `1/k` with `‖v‖ < ε`, and
elsewhere `flowOutMap` at the radial coordinates `(φ, u)` of `v`, those of
`discBundleRadialPartialDiffeomorph`. Where `0 < ‖v‖ < ε` both are `Ψ v`, by
`flowOutMap_radialTime`. So near each point it is either `Ψ` or `flowOutMap` after the inverse of
the radial coordinates, and it is a local diffeomorphism. It is injective: it sends the zero
section into the zero set of `s`, the other points through `flowOutMap` into its complement
(`flowOutMap_mem_nonzeroOpens`), and it is injective on each part since `Ψ` and `flowOutMap` are.
An injective local diffeomorphism is a diffeomorphism onto its range, which is open, by Tau Ceti's
`IsLocalDiffeomorph.diffeomorphOfInjective`. In the radial coordinates `(φ, u)` with `u < T`,
`Θ` is `flowOutMap` (`discBundleEmbedding_discBundleRadialPartialDiffeomorph`).

## Main definitions

* `SymplecticGeometry.PowerBundle.flowOutMap`: the map `(φ, u) ↦ completionMap (ψ_u (0, e φ))`.
* `SymplecticGeometry.PowerBundle.flowOutInteriorPoint`: for `u < T`, the point `ψ_u (0, e φ)` as
  a point of the charted interior of the truncation `{completionHeight ≤ T}`.
* `SymplecticGeometry.PowerBundle.discBundleEmbedding`: the glued map `Θ` from the disc bundle of
  area `1/k` to `M`.
* `SymplecticGeometry.PowerBundle.discBundleEmbeddingDiffeomorph`: `Θ` as a diffeomorphism onto
  its range, an open subset of `M`.

## Main results

* `SymplecticGeometry.PowerBundle.flowOutMap_eq_truncationInteriorDiffeomorph`: below `T`, it is
  `truncationInteriorDiffeomorph` at `flowOutInteriorPoint`.
* `SymplecticGeometry.PowerBundle.isLocalDiffeomorphAt_flowOutMap`,
  `SymplecticGeometry.PowerBundle.contMDiffOn_flowOutMap` and
  `SymplecticGeometry.PowerBundle.injOn_flowOutMap`: below `T` it is a smooth local
  diffeomorphism, and injective.
* `SymplecticGeometry.PowerBundle.flowOutMap_of_nonneg` and
  `SymplecticGeometry.PowerBundle.flowOutMap_radialTime`: for `u ≥ 0` it is `Ψ` at the radius
  `radialRadius k ε u`, and so `Ψ (discBundlePolar (φ, r))` at the radial time of `r`.
* `SymplecticGeometry.PowerBundle.flowOutMap_mem_nonzeroOpens`: below `T` it lands off the zero
  set of `s`.
* `SymplecticGeometry.PowerBundle.isLocalDiffeomorph_discBundleEmbedding`,
  `SymplecticGeometry.PowerBundle.injective_discBundleEmbedding`: `Θ` is a smooth local
  diffeomorphism, and injective.
* `SymplecticGeometry.PowerBundle.discBundleEmbedding_discBundleZeroSection`: on the zero section
  `Θ` is `Ψ`.
* `SymplecticGeometry.PowerBundle.discBundleEmbedding_discBundleRadialPartialDiffeomorph`: in the
  radial coordinates `(φ, u)` with `u < T`, `Θ` is `flowOutMap`.
* `SymplecticGeometry.PowerBundle.discBundleEmbedding_discBundlePolar`: at the polar coordinates
  `(φ, r)` with `0 < r` and `π k r² < 1`, `Θ` is `flowOutMap` at `(φ, radialTime k ε r)`.
* `SymplecticGeometry.PowerBundle.mem_range_discBundleEmbedding_iff`: off the zero set of `s`, the
  range of `Θ` is the image of `flowOutMap` on the pairs `(φ, u)` with `u < T`.

## References

* [E. Giroux, *Remarks on Donaldson's symplectic submanifolds*][Giroux2017], Section A,
  Corollary 8.
-/

public section

noncomputable section

open Bundle Set TauCeti TauCeti.OrthonormalFrameBundle Real
open scoped Manifold ContDiff Topology

namespace SymplecticGeometry

attribute [local instance] finrank_real_complex_fact'

namespace PowerBundle

variable {EB HB B : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  [FiniteDimensional ℝ EB] [IB.Boundaryless] {k : ℤ}

attribute [local instance] SymplecticGeometry.Bundle.contMDiffFiberBundle_circleFiber

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {P : M → Type*} [TopologicalSpace (TotalSpace Circle P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle Circle P] [∀ x, MulAction Circleᵐᵒᵖ (P x)] [PrincipalBundle Circle P]
  [ContMDiffFiberBundle ∞ Circle P I (𝓡 1)]
  {s : Π x, PowerBundle P k x}
  (f : C^∞⟮IB, B; I, M⟯)
  {Ψ : PartialDiffeomorph (IB.prod 𝓘(ℝ, PowerModel k)) I
      (discBundleOpens ((f : B → M) *ᵖ P) k) M ∞}

variable {n : ℕ} {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (n + 1)) W]
  [IsManifold (𝓡∂ (n + 1)) ∞ W] [T2Space W] [CompactSpace W]
  {σW : SmoothTwoForm (𝓡∂ (n + 1)) W} {Y : (x : W) → TangentSpace (𝓡∂ (n + 1)) x}
  (hW : IsStrongFilling σW univ Y) (ι : C(W, M))
  (e :
    ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle ((f : B → M) *ᵖ P) k) ℂ)
      ≃ₘ⟮IB.prod (𝓡 1), 𝓡 n⟯ (𝓡∂ (n + 1)).boundary W)
  {ε : ℝ} (hk : 0 < k) (hε : 0 < ε) (hkε : π * k * ε ^ 2 < 1)
  (hsrc :
    ∀ φ, ∀ r ∈ Icc 0 ε, discBundlePolar ((f : B → M) *ᵖ P) k (φ, r) ∈ Ψ.source)
  (he : ∀ φ, ι (e φ) = Ψ (discBundlePolar ((f : B → M) *ᵖ P) k (φ, ε)))

/-- **The flow-out map of the punctured disc bundle.** For a strong filling `(W, σ_W, Y)`, a
continuous map `ι : W → M`, and a diffeomorphism `e` from the frames `S` of the power bundle onto
`∂W` with `ι (e φ) = Ψ (discBundlePolar (φ, ε))`, the map `S × ℝ → M` that sends `(φ, u)` to the
image under `completionMap` of the point `ψ_u (0, e φ)` of the completion of `W`, where `ψ` is the
flow of the Liouville field `completionField`. -/
def flowOutMap
    (p : ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle ((f : B → M) *ᵖ P) k) ℂ)
      × ℝ) : M :=
  completionMap f hW ι e.toHomeomorph hk hε.le hkε hsrc he
    (flowOf hW.completionField p.2 (hW.completionEnd (0, e p.1)))

omit [FiniteDimensional ℝ EB] [IB.Boundaryless] [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem flowOutMap_def
    (p : ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle ((f : B → M) *ᵖ P) k) ℂ)
      × ℝ) :
    flowOutMap f hW ι e hk hε hkε hsrc he p =
      completionMap f hW ι e.toHomeomorph hk hε.le hkε hsrc he
        (flowOf hW.completionField p.2 (hW.completionEnd (0, e p.1))) :=
  (rfl)

omit [FiniteDimensional ℝ EB] [IB.Boundaryless] [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- **The flow-out map on the end.** For `u ≥ 0`, the map `flowOutMap` sends `(φ, u)` to
`Ψ (discBundlePolar (φ, ρ u))`, with `ρ = radialRadius k ε`. -/
theorem flowOutMap_of_nonneg
    (φ : ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle ((f : B → M) *ᵖ P) k) ℂ))
    {u : ℝ} (hu : 0 ≤ u) :
    flowOutMap f hW ι e hk hε hkε hsrc he (φ, u) =
      Ψ (discBundlePolar ((f : B → M) *ᵖ P) k (φ, radialRadius k ε u)) := by
  have hw := hW.collarWidth_pos
  rw [flowOutMap_def, hW.flowOf_completionField_completionEnd (neg_lt_zero.2 hw) (by linarith),
    zero_add, completionMap_completionEnd f hW ι e.toHomeomorph hk hε.le hkε hsrc he hu]
  simp

omit [FiniteDimensional ℝ EB] [IB.Boundaryless] [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- **The flow-out map in the radius.** For a radius `0 < r ≤ ε`, the map `flowOutMap` sends
`(φ, radialTime k ε r)` to `Ψ (discBundlePolar (φ, r))`. -/
theorem flowOutMap_radialTime
    (φ : ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle ((f : B → M) *ᵖ P) k) ℂ))
    {r : ℝ} (hr : 0 < r) (hrε : r ≤ ε) :
    flowOutMap f hW ι e hk hε hkε hsrc he (φ, radialTime k ε r) =
      Ψ (discBundlePolar ((f : B → M) *ᵖ P) k (φ, r)) := by
  have hk' : (0 : ℝ) < k := Int.cast_pos.2 hk
  have hr' : π * k * r ^ 2 < 1 := pi_mul_mul_sq_lt_one_of_le hk'.le hkε hr.le hrε
  rw [flowOutMap_of_nonneg f hW ι e hk hε hkε hsrc he φ (radialTime_nonneg hk' hkε hr.le hrε),
    radialRadius_radialTime hk' hkε hr.le hr']

omit [FiniteDimensional ℝ EB] [IB.Boundaryless] [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- **The flow-out point in the truncation.** Let `T = -log (1 - π k ε²)`. For `u < T`, the point
`ψ_u (0, e φ)` of the completion, `ψ` the flow of `completionField`, as a point of the charted
interior of the truncation `{completionHeight ≤ T}`, with the atlas `truncationChartedSpace`. -/
def flowOutInteriorPoint
    (φ : ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle ((f : B → M) *ᵖ P) k) ℂ))
    {u : ℝ} (hu : u < -log (1 - π * k * ε ^ 2)) :
    letI := hW.truncationChartedSpace (neg_log_one_sub_pi_mul_sq_pos (Int.cast_pos.2 hk) hε hkε).le
    (𝓡∂ (n + 1)).interior {z | hW.completionHeight z ≤ -log (1 - π * k * ε ^ 2)} :=
  have hT := neg_log_one_sub_pi_mul_sq_pos (Int.cast_pos.2 hk) hε hkε
  have hlt := hW.completionHeight_flowOf_completionField_completionEnd_zero_lt hT hu (e φ)
  ⟨⟨_, hlt.le⟩, (IsStrongFilling.mem_interior_setOf_completionHeight_le_iff hT.le _).2 hlt⟩

omit [FiniteDimensional ℝ EB] [IB.Boundaryless] [IsManifold IB ∞ B] [FiniteDimensional ℝ E]
  [IsManifold I ∞ M] [ContMDiffFiberBundle ∞ Circle P I (𝓡 1)] in
/-- The point `flowOutInteriorPoint φ u`, read in the completion, is `ψ_u (0, e φ)`. -/
@[simp]
theorem coe_flowOutInteriorPoint
    (φ : ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle ((f : B → M) *ᵖ P) k) ℂ))
    {u : ℝ} (hu : u < -log (1 - π * k * ε ^ 2)) :
    ((flowOutInteriorPoint f hW e hk hε hkε φ hu :
        {z | hW.completionHeight z ≤ -log (1 - π * k * ε ^ 2)}) : hW.Completion) =
      flowOf hW.completionField u (hW.completionEnd (0, e φ)) :=
  (rfl)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- **Below `T`, the flow-out map goes through the interior of the truncation.** Let
`T = -log (1 - π k ε²)`. For `u < T`, the map `flowOutMap` sends `(φ, u)` to the image under
`truncationInteriorDiffeomorph` of the point `flowOutInteriorPoint φ u`, which is `ψ_u (0, e φ)`
in the charted interior of the truncation `{completionHeight ≤ T}`. -/
theorem flowOutMap_eq_truncationInteriorDiffeomorph
    (hs : ContMDiff I (I.prod 𝓘(ℝ, PowerModel k)) ∞
      fun x ↦ TotalSpace.mk' (PowerModel k) x (s x))
    (h0 : ∀ b, s (Ψ (discBundleZeroSection IB ((f : B → M) *ᵖ P) k b)) = 0)
    (hι : ∀ p, ι p ∈ nonzeroOpens hs)
    (hpq : ∀ φ, ∀ r ∈ Ioc 0 ε, (φ, r) ∈ polarQuotientOpens Ψ hs h0)
    (hιW : ∀ p ∈ (𝓡∂ (n + 1)).interior W, IsLocalDiffeomorphAt (𝓡∂ (n + 1)) I ∞ ι p)
    {r₁ : ℝ} (hεr : ε < r₁)
    (hcollar : ∀ φ, ∀ t ∈ Ioc (-hW.collarWidth) 0, radialRadius k ε t < r₁ →
        ι (hW.collarFlow (t, e φ)) =
          Ψ (discBundlePolar ((f : B → M) *ᵖ P) k (φ, radialRadius k ε t)))
    (hιinj : Function.Injective ι)
    (hband :
      ∀ p φ, ∀ r ∈ Ioo 0 ε, ι p ≠ Ψ (discBundlePolar ((f : B → M) *ᵖ P) k (φ, r)))
    (hcover : ∀ y : nonzeroOpens hs, (y : M) ∈ range ι ∨
        ∃ φ, ∃ r ∈ Ioo 0 ε, Ψ (discBundlePolar ((f : B → M) *ᵖ P) k (φ, r)) = y)
    (φ : ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle ((f : B → M) *ᵖ P) k) ℂ))
    {u : ℝ} (hu : u < -log (1 - π * k * ε ^ 2)) :
    flowOutMap f hW ι e hk hε hkε hsrc he (φ, u) =
      truncationInteriorDiffeomorph f hW ι hk hkε hsrc e he hs h0 hι hpq hε hιW hεr hcollar
        hιinj hband hcover (flowOutInteriorPoint f hW e hk hε hkε φ hu) := by
  have h := congrFun (val_comp_truncationInteriorDiffeomorph f hW ι hk hkε hsrc e he hs h0 hι hpq
    hε hιW hεr hcollar hιinj hband hcover) (flowOutInteriorPoint f hW e hk hε hkε φ hu)
  rw [Function.comp_apply, coe_flowOutInteriorPoint] at h
  rw [h, flowOutMap_def]

omit [FiniteDimensional ℝ EB] [IB.Boundaryless] [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- **The flow-out map is a local diffeomorphism below `T`.** Let `ι` be a smooth local
diffeomorphism at each interior point of `W`, and suppose that for each frame `φ`, the map `ι`
sends the point `Φ (t, e φ)` of the collar of `W` to `Ψ (discBundlePolar (φ, ρ t))`, with
`ρ = radialRadius k ε`, at each time `t ∈ (-collarWidth, 0]` with `ρ t < r₁`, where `ε < r₁`.
Then `flowOutMap`, from `S × ℝ` to `M`, is a smooth local diffeomorphism at each `(φ, u)` with
`u < -log (1 - π k ε²)`. -/
theorem isLocalDiffeomorphAt_flowOutMap
    (hιW : ∀ p ∈ (𝓡∂ (n + 1)).interior W, IsLocalDiffeomorphAt (𝓡∂ (n + 1)) I ∞ ι p)
    {r₁ : ℝ} (hεr : ε < r₁)
    (hcollar : ∀ φ, ∀ t ∈ Ioc (-hW.collarWidth) 0, radialRadius k ε t < r₁ →
        ι (hW.collarFlow (t, e φ)) =
          Ψ (discBundlePolar ((f : B → M) *ᵖ P) k (φ, radialRadius k ε t)))
    (φ : ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle ((f : B → M) *ᵖ P) k) ℂ))
    {u : ℝ} (hu : u < -log (1 - π * k * ε ^ 2)) :
    IsLocalDiffeomorphAt ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) I ∞
      (flowOutMap f hW ι e hk hε hkε hsrc he) (φ, u) := by
  have hT := neg_log_one_sub_pi_mul_sq_pos (Int.cast_pos.2 hk) hε hkε
  let _ := hW.truncationChartedSpace hT.le
  have hq := isLocalDiffeomorphAt_completionMap_of_mem_interior f hW ι hk hε.le hkε hsrc e he hT.le
    le_rfl hιW hεr hcollar (flowOutInteriorPoint f hW e hk hε hkε φ hu)
  rw [coe_flowOutInteriorPoint] at hq
  have hswap := (Diffeomorph.prodComm (IB.prod (𝓡 1)) 𝓘(ℝ)
    (ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle ((f : B → M) *ᵖ P) k) ℂ))
    ℝ ∞).isLocalDiffeomorph (φ, u)
  have he' := ((Diffeomorph.refl 𝓘(ℝ) ℝ ∞).isLocalDiffeomorph u).prodMap (e.isLocalDiffeomorph φ)
  have hG := hW.isLocalDiffeomorph_flowOf_completionField_completionEnd_zero (u, e φ)
  exact hswap.comp (hg := he'.comp (hg := hG.comp (hg := hq)))

omit [FiniteDimensional ℝ EB] [IB.Boundaryless] [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- **The flow-out map is smooth below `T`.** In the setting of
`isLocalDiffeomorphAt_flowOutMap`, the map `flowOutMap` is smooth on the pairs `(φ, u)` with
`u < -log (1 - π k ε²)`. -/
theorem contMDiffOn_flowOutMap
    (hιW : ∀ p ∈ (𝓡∂ (n + 1)).interior W, IsLocalDiffeomorphAt (𝓡∂ (n + 1)) I ∞ ι p)
    {r₁ : ℝ} (hεr : ε < r₁)
    (hcollar : ∀ φ, ∀ t ∈ Ioc (-hW.collarWidth) 0, radialRadius k ε t < r₁ →
        ι (hW.collarFlow (t, e φ)) =
          Ψ (discBundlePolar ((f : B → M) *ᵖ P) k (φ, radialRadius k ε t))) :
    ContMDiffOn ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) I ∞ (flowOutMap f hW ι e hk hε hkε hsrc he)
      {p | p.2 < -log (1 - π * k * ε ^ 2)} := fun p hp ↦
  (isLocalDiffeomorphAt_flowOutMap f hW ι e hk hε hkε hsrc he hιW hεr hcollar p.1
    hp).contMDiffAt.contMDiffWithinAt

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- **The flow-out map is injective below `T`.** Suppose that `ι` is injective, takes its values
in `nonzeroOpens hs`, and sends no point of `W` to a point `Ψ (discBundlePolar (φ, r))` with
`0 < r < ε`, and that the points `(φ, r)` with `0 < r ≤ ε` lie in `polarQuotientOpens`. Then
`flowOutMap` is injective on the pairs `(φ, u)` with `u < -log (1 - π k ε²)`. -/
theorem injOn_flowOutMap
    (hs : ContMDiff I (I.prod 𝓘(ℝ, PowerModel k)) ∞
      fun x ↦ TotalSpace.mk' (PowerModel k) x (s x))
    (h0 : ∀ b, s (Ψ (discBundleZeroSection IB ((f : B → M) *ᵖ P) k b)) = 0)
    (hι : ∀ p, ι p ∈ nonzeroOpens hs)
    (hpq : ∀ φ, ∀ r ∈ Ioc 0 ε, (φ, r) ∈ polarQuotientOpens Ψ hs h0)
    (hιinj : Function.Injective ι)
    (hband :
      ∀ p φ, ∀ r ∈ Ioo 0 ε, ι p ≠ Ψ (discBundlePolar ((f : B → M) *ᵖ P) k (φ, r))) :
    InjOn (flowOutMap f hW ι e hk hε hkε hsrc he) {p | p.2 < -log (1 - π * k * ε ^ 2)} := by
  have hT := neg_log_one_sub_pi_mul_sq_pos (Int.cast_pos.2 hk) hε hkε
  let _ := hW.truncationChartedSpace hT.le
  have hinj := injective_truncationInteriorMap f hW ι e.toHomeomorph hk hε.le hkε hsrc he hs h0
    hι hpq hT.le le_rfl hιinj hband
  have hv := val_comp_truncationInteriorMap f hW ι e.toHomeomorph hk hε.le hkε hsrc he hs h0 hι
    hpq hT.le le_rfl
  intro p hp q hq hpq'
  have hz : flowOutInteriorPoint f hW e hk hε hkε p.1 hp =
      flowOutInteriorPoint f hW e hk hε hkε q.1 hq := by
    refine hinj (Subtype.ext ?_)
    have hp' := congrFun hv (flowOutInteriorPoint f hW e hk hε hkε p.1 hp)
    have hq' := congrFun hv (flowOutInteriorPoint f hW e hk hε hkε q.1 hq)
    rw [Function.comp_apply, coe_flowOutInteriorPoint] at hp' hq'
    rw [flowOutMap_def, flowOutMap_def] at hpq'
    rw [hp', hq', hpq']
  have hzz : flowOf hW.completionField p.2 (hW.completionEnd (0, e p.1)) =
      flowOf hW.completionField q.2 (hW.completionEnd (0, e q.1)) := by
    rw [← coe_flowOutInteriorPoint f hW e hk hε hkε p.1 hp,
      ← coe_flowOutInteriorPoint f hW e hk hε hkε q.1 hq, hz]
  have hG := hW.injective_flowOf_completionField_completionEnd_zero
    (a₁ := (p.2, e p.1)) (a₂ := (q.2, e q.1)) hzz
  simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at hG
  exact Prod.ext hG.2 hG.1

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- **The flow-out map lands off the zero set below `T`.** In the setting of
`truncationMap_mem_nonzeroOpens`, for `u < -log (1 - π k ε²)` the point `flowOutMap (φ, u)` lies
in `nonzeroOpens hs`, the complement of the zero set of `s`. -/
theorem flowOutMap_mem_nonzeroOpens
    (hs : ContMDiff I (I.prod 𝓘(ℝ, PowerModel k)) ∞
      fun x ↦ TotalSpace.mk' (PowerModel k) x (s x))
    (h0 : ∀ b, s (Ψ (discBundleZeroSection IB ((f : B → M) *ᵖ P) k b)) = 0)
    (hι : ∀ p, ι p ∈ nonzeroOpens hs)
    (hpq : ∀ φ, ∀ r ∈ Ioc 0 ε, (φ, r) ∈ polarQuotientOpens Ψ hs h0)
    (φ : ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle ((f : B → M) *ᵖ P) k) ℂ))
    {u : ℝ} (hu : u < -log (1 - π * k * ε ^ 2)) :
    flowOutMap f hW ι e hk hε hkε hsrc he (φ, u) ∈ nonzeroOpens hs := by
  have hT := neg_log_one_sub_pi_mul_sq_pos (Int.cast_pos.2 hk) hε hkε
  let _ := hW.truncationChartedSpace hT.le
  have h := truncationMap_mem_nonzeroOpens f hW ι e.toHomeomorph hk hε.le hkε hsrc he hs h0 hι hpq
    hT.le le_rfl _ (flowOutInteriorPoint f hW e hk hε hkε φ hu).property
  rw [truncationMap_apply f hW ι e.toHomeomorph hk hε.le hkε hsrc he, coe_flowOutInteriorPoint] at h
  rwa [flowOutMap_def]

/-! ### The glued map on the disc bundle -/

omit [FiniteDimensional ℝ EB] [IB.Boundaryless] [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- **The flow-out map through the radial time.** For a point `y` of the disc bundle whose vector
`v` has norm `0 < ‖v‖ ≤ ε`, the flow-out map at the radial coordinates of `y`
(`discBundleRadialPartialDiffeomorph`) is `Ψ y`. -/
theorem flowOutMap_discBundleRadialPartialDiffeomorph_symm
    (y : discBundleOpens ((f : B → M) *ᵖ P) k)
    (hy₀ : 0 < ‖((ManifoldTotalSpace.homeomorph (PowerModel k)
      (PowerBundle ((f : B → M) *ᵖ P) k)).symm y).snd‖)
    (hyε : ‖((ManifoldTotalSpace.homeomorph (PowerModel k)
      (PowerBundle ((f : B → M) *ᵖ P) k)).symm y).snd‖ ≤ ε) :
    flowOutMap f hW ι e hk hε hkε hsrc he
        ((discBundleRadialPartialDiffeomorph IB ((f : B → M) *ᵖ P) hk hkε).toPartialEquiv.symm y) =
      Ψ y := by
  set Pl := discBundlePolarPartialDiffeomorph IB ((f : B → M) *ᵖ P) k
  have hyt : y ∈ Pl.target := (mem_discBundlePolarPartialDiffeomorph_target_iff IB _ k).2 hy₀
  have h2 : (Pl.toPartialEquiv.symm y).2 = ‖((ManifoldTotalSpace.homeomorph (PowerModel k)
      (PowerBundle ((f : B → M) *ᵖ P) k)).symm y).snd‖ := by
    rw [discBundlePolarPartialDiffeomorph_symm_apply]
  have hPl : discBundlePolar ((f : B → M) *ᵖ P) k (Pl.toPartialEquiv.symm y) = y := by
    rw [← coe_discBundlePolarPartialDiffeomorph IB ((f : B → M) *ᵖ P) k]
    exact Pl.right_inv hyt
  rw [discBundleRadialPartialDiffeomorph_symm_apply, h2,
    flowOutMap_radialTime f hW ι e hk hε hkε hsrc he _ hy₀ hyε, ← h2, Prod.mk.eta, hPl]

omit [FiniteDimensional ℝ EB] [IB.Boundaryless] [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- **The disc bundle embedding.** The map from the disc bundle of area `1/k` to `M` that is the
tube `Ψ` at the points whose vector `v` has norm `‖v‖ < ε`, and elsewhere the flow-out map
`flowOutMap` at the radial coordinates `(φ, u)` of the point, those of
`discBundleRadialPartialDiffeomorph`, with `v = ρ(u) φ 1` for `ρ = radialRadius k ε`. The two
descriptions agree where `0 < ‖v‖ < ε` (`flowOutMap_discBundleRadialPartialDiffeomorph_symm`). -/
def discBundleEmbedding (y : discBundleOpens ((f : B → M) *ᵖ P) k) : M :=
  if ‖((ManifoldTotalSpace.homeomorph (PowerModel k)
      (PowerBundle ((f : B → M) *ᵖ P) k)).symm y).snd‖ < ε then Ψ y
  else flowOutMap f hW ι e hk hε hkε hsrc he
    ((discBundleRadialPartialDiffeomorph IB ((f : B → M) *ᵖ P) hk hkε).toPartialEquiv.symm y)

omit [FiniteDimensional ℝ EB] [IB.Boundaryless] [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem discBundleEmbedding_def (y : discBundleOpens ((f : B → M) *ᵖ P) k) :
    discBundleEmbedding f hW ι e hk hε hkε hsrc he y =
      if ‖((ManifoldTotalSpace.homeomorph (PowerModel k)
          (PowerBundle ((f : B → M) *ᵖ P) k)).symm y).snd‖ < ε then Ψ y
      else flowOutMap f hW ι e hk hε hkε hsrc he
        ((discBundleRadialPartialDiffeomorph IB ((f : B → M) *ᵖ P) hk hkε).toPartialEquiv.symm
          y) :=
  (rfl)

omit [FiniteDimensional ℝ EB] [IB.Boundaryless] [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- At a point whose vector has norm `< ε`, the disc bundle embedding is `Ψ`. -/
theorem discBundleEmbedding_of_norm_lt {y : discBundleOpens ((f : B → M) *ᵖ P) k}
    (hy : ‖((ManifoldTotalSpace.homeomorph (PowerModel k)
      (PowerBundle ((f : B → M) *ᵖ P) k)).symm y).snd‖ < ε) :
    discBundleEmbedding f hW ι e hk hε hkε hsrc he y = Ψ y := by
  rw [discBundleEmbedding_def, ite_eq_left hy]

omit [FiniteDimensional ℝ EB] [IB.Boundaryless] [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- At a point whose vector is nonzero, the disc bundle embedding is the flow-out map at the
radial coordinates of the point. -/
theorem discBundleEmbedding_of_norm_pos {y : discBundleOpens ((f : B → M) *ᵖ P) k}
    (hy : 0 < ‖((ManifoldTotalSpace.homeomorph (PowerModel k)
      (PowerBundle ((f : B → M) *ᵖ P) k)).symm y).snd‖) :
    discBundleEmbedding f hW ι e hk hε hkε hsrc he y =
      flowOutMap f hW ι e hk hε hkε hsrc he
        ((discBundleRadialPartialDiffeomorph IB ((f : B → M) *ᵖ P) hk hkε).toPartialEquiv.symm
          y) := by
  rw [discBundleEmbedding_def]
  split_ifs with h
  · exact (flowOutMap_discBundleRadialPartialDiffeomorph_symm f hW ι e hk hε hkε hsrc he y hy
      h.le).symm
  · rfl

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The disc bundle embedding sends each point of the zero section to its image under `Ψ`. -/
@[simp]
theorem discBundleEmbedding_discBundleZeroSection (b : B) :
    discBundleEmbedding f hW ι e hk hε hkε hsrc he
        (discBundleZeroSection IB ((f : B → M) *ᵖ P) k b) =
      Ψ (discBundleZeroSection IB ((f : B → M) *ᵖ P) k b) := by
  refine discBundleEmbedding_of_norm_lt f hW ι e hk hε hkε hsrc he ?_
  rw [val_discBundleZeroSection_apply, ManifoldTotalSpace.zeroSection_def]
  rw [Homeomorph.symm_apply_apply, _root_.Bundle.zeroSection_snd, norm_zero]
  exact hε

omit [FiniteDimensional ℝ EB] [IB.Boundaryless] [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- In the radial coordinates `(φ, u)` with `u < -log (1 - π k ε²)`, those of
`discBundleRadialPartialDiffeomorph`, the disc bundle embedding is the flow-out map. -/
theorem discBundleEmbedding_discBundleRadialPartialDiffeomorph
    (φ : ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle ((f : B → M) *ᵖ P) k) ℂ))
    {u : ℝ} (hu : u < -log (1 - π * k * ε ^ 2)) :
    discBundleEmbedding f hW ι e hk hε hkε hsrc he
        (discBundleRadialPartialDiffeomorph IB ((f : B → M) *ᵖ P) hk hkε (φ, u)) =
      flowOutMap f hW ι e hk hε hkε hsrc he (φ, u) := by
  set D := discBundleRadialPartialDiffeomorph IB ((f : B → M) *ᵖ P) hk hkε
  have hs : (φ, u) ∈ D.source := by
    rw [discBundleRadialPartialDiffeomorph_source, mem_ofPred_eq]
    exact hu
  rw [discBundleEmbedding_of_norm_pos f hW ι e hk hε hkε hsrc he
    ((mem_discBundleRadialPartialDiffeomorph_target_iff IB _ hk hkε).1 (D.map_source hs)),
    D.left_inv hs]

omit [FiniteDimensional ℝ EB] [IB.Boundaryless] [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- **The disc bundle embedding in polar coordinates.** At a pair `(φ, r)` with `0 < r` and
`π k r² < 1`, the disc bundle embedding sends `discBundlePolar (φ, r)` to the flow-out map at
`(φ, radialTime k ε r)`. -/
theorem discBundleEmbedding_discBundlePolar
    (φ : ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle ((f : B → M) *ᵖ P) k) ℂ))
    {r : ℝ} (hr : 0 < r) (hkr : π * k * r ^ 2 < 1) :
    discBundleEmbedding f hW ι e hk hε hkε hsrc he (discBundlePolar ((f : B → M) *ᵖ P) k (φ, r)) =
      flowOutMap f hW ι e hk hε hkε hsrc he (φ, radialTime k ε r) := by
  have hk' : (0 : ℝ) < k := Int.cast_pos.2 hk
  have h := discBundleEmbedding_discBundleRadialPartialDiffeomorph f hW ι e hk hε hkε hsrc he φ
    (radialTime_lt_neg_log hk' hkε hr hkr)
  simpa only [coe_discBundleRadialPartialDiffeomorph, radialRadius_radialTime hk' hkε hr.le hkr]
    using h

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- **The disc bundle embedding lands off the zero set away from the zero section.** In the
setting of `flowOutMap_mem_nonzeroOpens`, at a pair `(φ, r)` with `0 < r` and `π k r² < 1`, the
point `discBundleEmbedding (discBundlePolar (φ, r))` lies in `nonzeroOpens hs`. -/
theorem discBundleEmbedding_discBundlePolar_mem_nonzeroOpens
    (hs : ContMDiff I (I.prod 𝓘(ℝ, PowerModel k)) ∞
      fun x ↦ TotalSpace.mk' (PowerModel k) x (s x))
    (h0 : ∀ b, s (Ψ (discBundleZeroSection IB ((f : B → M) *ᵖ P) k b)) = 0)
    (hι : ∀ p, ι p ∈ nonzeroOpens hs)
    (hpq : ∀ φ, ∀ r ∈ Ioc 0 ε, (φ, r) ∈ polarQuotientOpens Ψ hs h0)
    (φ : ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle ((f : B → M) *ᵖ P) k) ℂ))
    {r : ℝ} (hr : 0 < r) (hkr : π * k * r ^ 2 < 1) :
    discBundleEmbedding f hW ι e hk hε hkε hsrc he (discBundlePolar ((f : B → M) *ᵖ P) k (φ, r)) ∈
      nonzeroOpens hs := by
  rw [discBundleEmbedding_discBundlePolar f hW ι e hk hε hkε hsrc he φ hr hkr]
  exact flowOutMap_mem_nonzeroOpens f hW ι e hk hε hkε hsrc he hs h0 hι hpq φ
    (radialTime_lt_neg_log (Int.cast_pos.2 hk) hkε hr hkr)

omit [FiniteDimensional ℝ EB] [IB.Boundaryless] [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- **The disc bundle embedding is a local diffeomorphism.** In the setting of
`isLocalDiffeomorphAt_flowOutMap`, the map `discBundleEmbedding` is a smooth local
diffeomorphism from the disc bundle of area `1/k` to `M`. -/
theorem isLocalDiffeomorph_discBundleEmbedding
    (hιW : ∀ p ∈ (𝓡∂ (n + 1)).interior W, IsLocalDiffeomorphAt (𝓡∂ (n + 1)) I ∞ ι p)
    {r₁ : ℝ} (hεr : ε < r₁)
    (hcollar : ∀ φ, ∀ t ∈ Ioc (-hW.collarWidth) 0, radialRadius k ε t < r₁ →
        ι (hW.collarFlow (t, e φ)) =
          Ψ (discBundlePolar ((f : B → M) *ᵖ P) k (φ, radialRadius k ε t))) :
    IsLocalDiffeomorph (IB.prod 𝓘(ℝ, PowerModel k)) I ∞
      (discBundleEmbedding f hW ι e hk hε hkε hsrc he) := by
  intro y
  have hν := continuous_norm_snd_discBundleOpens ((f : B → M) *ᵖ P) k
  by_cases hy : ‖((ManifoldTotalSpace.homeomorph (PowerModel k)
      (PowerBundle ((f : B → M) *ᵖ P) k)).symm y).snd‖ < ε
  · refine (Ψ.isLocalDiffeomorphAt _ _ _
      (mem_of_forall_discBundlePolar_mem hsrc hy.le)).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt hν continuous_const).mem_nhds hy] with z hz
    exact discBundleEmbedding_of_norm_lt f hW ι e hk hε hkε hsrc he hz
  · have hy₀ : 0 < ‖((ManifoldTotalSpace.homeomorph (PowerModel k)
        (PowerBundle ((f : B → M) *ᵖ P) k)).symm y).snd‖ := hε.trans_le (not_lt.1 hy)
    set D := discBundleRadialPartialDiffeomorph IB ((f : B → M) *ᵖ P) hk hkε
    have hyt : y ∈ D.target := (mem_discBundleRadialPartialDiffeomorph_target_iff IB _ hk hkε).2 hy₀
    have hu := discBundleRadialPartialDiffeomorph_symm_apply_snd_lt IB _ hk hkε hy₀
    have hF := isLocalDiffeomorphAt_flowOutMap f hW ι e hk hε hkε hsrc he hιW hεr hcollar
      (D.toPartialEquiv.symm y).1 hu
    have hDs := D.symm.isLocalDiffeomorphAt _ _ _ hyt
    refine (hDs.comp (hg := hF)).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const hν).mem_nhds hy₀] with z hz
    exact discBundleEmbedding_of_norm_pos f hW ι e hk hε hkε hsrc he hz

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- **The disc bundle embedding is injective.** In the setting of `injOn_flowOutMap`, with `Ψ`
sending the zero section into the zero set of `s`, the map `discBundleEmbedding` is injective. -/
theorem injective_discBundleEmbedding
    (hs : ContMDiff I (I.prod 𝓘(ℝ, PowerModel k)) ∞
      fun x ↦ TotalSpace.mk' (PowerModel k) x (s x))
    (h0 : ∀ b, s (Ψ (discBundleZeroSection IB ((f : B → M) *ᵖ P) k b)) = 0)
    (hι : ∀ p, ι p ∈ nonzeroOpens hs)
    (hpq : ∀ φ, ∀ r ∈ Ioc 0 ε, (φ, r) ∈ polarQuotientOpens Ψ hs h0)
    (hιinj : Function.Injective ι)
    (hband :
      ∀ p φ, ∀ r ∈ Ioo 0 ε, ι p ≠ Ψ (discBundlePolar ((f : B → M) *ᵖ P) k (φ, r))) :
    Function.Injective (discBundleEmbedding f hW ι e hk hε hkε hsrc he) := by
  set D := discBundleRadialPartialDiffeomorph IB ((f : B → M) *ᵖ P) hk hkε
  set ν : discBundleOpens ((f : B → M) *ᵖ P) k → ℝ := fun y ↦
    ‖((ManifoldTotalSpace.homeomorph (PowerModel k) (PowerBundle ((f : B → M) *ᵖ P) k)).symm
      y).snd‖ with hν
  -- On the zero section the map is `Ψ`, which lands in the zero set of `s`.
  have hzero (y) (hy : ν y = 0) :
      discBundleEmbedding f hW ι e hk hε hkε hsrc he y = Ψ y ∧ s (Ψ y) = 0 := by
    refine ⟨discBundleEmbedding_of_norm_lt f hW ι e hk hε hkε hsrc he
      (show ν y < ε by rw [hy]; exact hε), ?_⟩
    obtain ⟨φ, hφ⟩ := exists_discBundlePolar_norm_eq y
    rw [← hφ]
    simp only [hν] at hy
    rw [hy]
    exact apply_discBundlePolar_zero h0 φ
  -- Off it, the map is the flow-out map below `T`, which lands off that zero set.
  have hpos (y) (hy : 0 < ν y) :
      (D.toPartialEquiv.symm y).2 < -log (1 - π * k * ε ^ 2) ∧ y ∈ D.target ∧
        discBundleEmbedding f hW ι e hk hε hkε hsrc he y ∈ nonzeroOpens hs := by
    have hu := discBundleRadialPartialDiffeomorph_symm_apply_snd_lt IB _ hk hkε hy
    refine ⟨hu, (mem_discBundleRadialPartialDiffeomorph_target_iff IB _ hk hkε).2 hy, ?_⟩
    rw [discBundleEmbedding_of_norm_pos f hW ι e hk hε hkε hsrc he hy]
    exact flowOutMap_mem_nonzeroOpens f hW ι e hk hε hkε hsrc he hs h0 hι hpq _ hu
  have hinj := injOn_flowOutMap f hW ι e hk hε hkε hsrc he hs h0 hι hpq hιinj hband
  intro y₁ y₂ h
  rcases (show 0 ≤ ν y₁ from norm_nonneg _).eq_or_lt with h₁ | h₁ <;>
    rcases (show 0 ≤ ν y₂ from norm_nonneg _).eq_or_lt with h₂ | h₂
  · rw [(hzero y₁ h₁.symm).1, (hzero y₂ h₂.symm).1] at h
    exact Ψ.injOn (mem_of_forall_discBundlePolar_mem hsrc (show ν y₁ ≤ ε by rw [← h₁]; exact hε.le))
      (mem_of_forall_discBundlePolar_mem hsrc (show ν y₂ ≤ ε by rw [← h₂]; exact hε.le)) h
  · have h' := (hpos y₂ h₂).2.2
    rw [← h, (hzero y₁ h₁.symm).1, mem_nonzeroOpens] at h'
    exact absurd (hzero y₁ h₁.symm).2 h'
  · have h' := (hpos y₁ h₁).2.2
    rw [h, (hzero y₂ h₂.symm).1, mem_nonzeroOpens] at h'
    exact absurd (hzero y₂ h₂.symm).2 h'
  · rw [discBundleEmbedding_of_norm_pos f hW ι e hk hε hkε hsrc he h₁,
      discBundleEmbedding_of_norm_pos f hW ι e hk hε hkε hsrc he h₂] at h
    rw [← D.right_inv (hpos y₁ h₁).2.1, ← D.right_inv (hpos y₂ h₂).2.1,
      hinj (hpos y₁ h₁).1 (hpos y₂ h₂).1 h]


omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- **The range of the disc bundle embedding off the zero set.** If `Ψ` sends the zero section
into the zero set of `s`, a point `y` off that zero set lies in the range of
`discBundleEmbedding` exactly when it is `flowOutMap (φ, u)` for some frame `φ` and some time
`u < -log (1 - π k ε²)`. -/
theorem mem_range_discBundleEmbedding_iff
    (h0 : ∀ b, s (Ψ (discBundleZeroSection IB ((f : B → M) *ᵖ P) k b)) = 0)
    {y : M} (hy : s y ≠ 0) :
    y ∈ range (discBundleEmbedding f hW ι e hk hε hkε hsrc he) ↔
      ∃ φ u, u < -log (1 - π * k * ε ^ 2) ∧ flowOutMap f hW ι e hk hε hkε hsrc he (φ, u) = y := by
  constructor
  · rintro ⟨v, rfl⟩
    rcases (norm_nonneg ((ManifoldTotalSpace.homeomorph (PowerModel k)
      (PowerBundle ((f : B → M) *ᵖ P) k)).symm v).snd).eq_or_lt with hv | hv
    · -- On the zero section the map is `Ψ`, which lands in the zero set of `s`.
      obtain ⟨φ, hφ⟩ := exists_discBundlePolar_norm_eq v
      rw [discBundleEmbedding_of_norm_lt f hW ι e hk hε hkε hsrc he (hv ▸ hε), ← hφ, ← hv] at hy
      exact absurd (apply_discBundlePolar_zero h0 φ) hy
    · refine ⟨((discBundleRadialPartialDiffeomorph IB ((f : B → M) *ᵖ P) hk
          hkε).toPartialEquiv.symm v).1, _,
        discBundleRadialPartialDiffeomorph_symm_apply_snd_lt IB _ hk hkε hv, ?_⟩
      rw [discBundleEmbedding_of_norm_pos f hW ι e hk hε hkε hsrc he hv]
  · rintro ⟨φ, u, hu, rfl⟩
    exact ⟨_, discBundleEmbedding_discBundleRadialPartialDiffeomorph f hW ι e hk hε hkε hsrc he
      φ hu⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- **The disc bundle embedding is a diffeomorphism onto its range.** Under the hypotheses of
`isLocalDiffeomorph_discBundleEmbedding` and `injective_discBundleEmbedding`, the map
`discBundleEmbedding` is a diffeomorphism from the disc bundle of area `1/k` onto its range `V`,
an open subset of `M` (`IsLocalDiffeomorph.image`) that contains the image under `Ψ` of the zero
section (`discBundleEmbedding_discBundleZeroSection`). -/
def discBundleEmbeddingDiffeomorph
    (hs : ContMDiff I (I.prod 𝓘(ℝ, PowerModel k)) ∞
      fun x ↦ TotalSpace.mk' (PowerModel k) x (s x))
    (h0 : ∀ b, s (Ψ (discBundleZeroSection IB ((f : B → M) *ᵖ P) k b)) = 0)
    (hι : ∀ p, ι p ∈ nonzeroOpens hs)
    (hpq : ∀ φ, ∀ r ∈ Ioc 0 ε, (φ, r) ∈ polarQuotientOpens Ψ hs h0)
    (hιW : ∀ p ∈ (𝓡∂ (n + 1)).interior W, IsLocalDiffeomorphAt (𝓡∂ (n + 1)) I ∞ ι p)
    {r₁ : ℝ} (hεr : ε < r₁)
    (hcollar : ∀ φ, ∀ t ∈ Ioc (-hW.collarWidth) 0, radialRadius k ε t < r₁ →
        ι (hW.collarFlow (t, e φ)) =
          Ψ (discBundlePolar ((f : B → M) *ᵖ P) k (φ, radialRadius k ε t)))
    (hιinj : Function.Injective ι)
    (hband :
      ∀ p φ, ∀ r ∈ Ioo 0 ε, ι p ≠ Ψ (discBundlePolar ((f : B → M) *ᵖ P) k (φ, r))) :
    discBundleOpens ((f : B → M) *ᵖ P) k ≃ₘ⟮IB.prod 𝓘(ℝ, PowerModel k), I⟯
      (isLocalDiffeomorph_discBundleEmbedding f hW ι e hk hε hkε hsrc he hιW hεr hcollar).image :=
  IsLocalDiffeomorph.diffeomorphOfInjective
    (isLocalDiffeomorph_discBundleEmbedding f hW ι e hk hε hkε hsrc he hιW hεr hcollar)
    (injective_discBundleEmbedding f hW ι e hk hε hkε hsrc he hs h0 hι hpq hιinj hband)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- Read in `M`, the diffeomorphism `discBundleEmbeddingDiffeomorph` is `discBundleEmbedding`. -/
@[simp]
theorem coe_discBundleEmbeddingDiffeomorph_apply
    (hs : ContMDiff I (I.prod 𝓘(ℝ, PowerModel k)) ∞
      fun x ↦ TotalSpace.mk' (PowerModel k) x (s x))
    (h0 : ∀ b, s (Ψ (discBundleZeroSection IB ((f : B → M) *ᵖ P) k b)) = 0)
    (hι : ∀ p, ι p ∈ nonzeroOpens hs)
    (hpq : ∀ φ, ∀ r ∈ Ioc 0 ε, (φ, r) ∈ polarQuotientOpens Ψ hs h0)
    (hιW : ∀ p ∈ (𝓡∂ (n + 1)).interior W, IsLocalDiffeomorphAt (𝓡∂ (n + 1)) I ∞ ι p)
    {r₁ : ℝ} (hεr : ε < r₁)
    (hcollar : ∀ φ, ∀ t ∈ Ioc (-hW.collarWidth) 0, radialRadius k ε t < r₁ →
        ι (hW.collarFlow (t, e φ)) =
          Ψ (discBundlePolar ((f : B → M) *ᵖ P) k (φ, radialRadius k ε t)))
    (hιinj : Function.Injective ι)
    (hband :
      ∀ p φ, ∀ r ∈ Ioo 0 ε, ι p ≠ Ψ (discBundlePolar ((f : B → M) *ᵖ P) k (φ, r)))
    (y : discBundleOpens ((f : B → M) *ᵖ P) k) :
    (discBundleEmbeddingDiffeomorph f hW ι e hk hε hkε hsrc he hs h0 hι hpq hιW hεr hcollar hιinj
        hband y : M) =
      discBundleEmbedding f hW ι e hk hε hkε hsrc he y :=
  IsLocalDiffeomorph.coe_diffeomorphOfInjective_apply _ _ y

end PowerBundle

end SymplecticGeometry

end
