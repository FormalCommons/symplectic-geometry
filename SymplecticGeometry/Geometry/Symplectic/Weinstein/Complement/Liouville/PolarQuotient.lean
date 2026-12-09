/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Fibration.DiscBundle.Basic
public import SymplecticGeometry.Geometry.Manifold.VectorBundle.Section.Hadamard
public import SymplecticGeometry.Geometry.Manifold.FiberBundle.Associated.Pullback.Basic
public import SymplecticGeometry.Geometry.Manifold.FiberBundle.Principal.RealChernClass
public import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.ZeroSet
import SymplecticGeometry.Geometry.Symplectic.Weinstein.Complement.Liouville.PolarNormal

/-!
# A section along the tube in polar coordinates, divided by the radius

Let `Q → B` be a principal `Circle`-bundle, `k` an integer, and `Φ` a map from the disc bundle
`PowerBundle.discBundleOpens Q k` to a manifold `M`, such as the tube of
`SymplecticGeometry.PowerBundle.exists_partialDiffeomorph_discBundle_zeroSet`
(`Geometry/Symplectic/Weinstein/Complement/Liouville/Tube.lean`), and `s` a section of a vector
bundle `V → M` that vanishes on the image of the zero section under `Φ`. Along
`g = Φ ∘ discBundlePolar Q k`, for the polar map `SymplecticGeometry.PowerBundle.discBundlePolar`
of `Geometry/Symplectic/Fibration/DiscBundle/Basic.lean` (`(φ, r) ↦ r • φ 1` where
`π k r² < 1`), the section `p ↦ s (g p)` vanishes at `r = 0`, so its Hadamard quotient
`ŝ = SymplecticGeometry.hadamardQuotient _ _ g (fun p ↦ s (g p))`
(`Geometry/Manifold/VectorBundle/Section/Hadamard.lean`) satisfies `s (g p) = r • ŝ p`, and `ŝ`
is smooth where `Φ` is, by `SymplecticGeometry.smul_hadamardQuotient` and
`SymplecticGeometry.contMDiffOn_hadamardQuotient`. For a partial diffeomorphism whose source
contains the set `{‖v‖ < r₀}` of the disc bundle, as the tube's does, this is the open set of the
`(φ, r)` with `π k r² < 1` and `|r| < r₀`. This is the step of Giroux's Section A that writes the
section, pulled back to the tube in polar coordinates, as the radius times a smooth section.

At `r = 0` the Hadamard quotient is the linearization of `s` applied to the image under the
differential of `Φ` of the radial derivative of the polar map, by the chain rule
`TauCeti.sectionLinearization_comp`. When `s` is transverse and `Φ` extends the inclusion `ι` of
its zero set `Z` along the zero section, this depends only on the normal class of the radial
derivative, which `SymplecticGeometry.PowerBundle.normalClass_mfderiv_discBundlePolar_zero`
computes. For `Φ` with the normal derivative of the tube of
`SymplecticGeometry.PowerBundle.exists_partialDiffeomorph_discBundle_zeroSet`, with its function
`c`, the value at `(φ, 0)` is then `φ 1` scaled by `√(c z)` and carried to the fibre of
`PowerBundle P k` at `ι z`.

Over a compact base the frame circle bundle is compact, so a Hadamard quotient that is nonzero
at every `(φ, 0)` is nonzero for `|r| < r₁` and some `r₁ > 0`, by
`VectorBundle.eventually_forall_ne_zero` (`Topology/VectorBundle/ZeroSet.lean`).
Along a tube with that normal derivative, over a compact `M`, the value at `(φ, 0)` is therefore
nonzero, which gives such an `r₁`.

## Main results

* `SymplecticGeometry.PowerBundle.apply_discBundlePolar_zero`: a section that vanishes on the
  image of the zero section under `Φ` vanishes along `Φ ∘ discBundlePolar Q k` at `r = 0`.
* `SymplecticGeometry.PowerBundle.apply_of_discBundle_norm_eq_zero`: it vanishes at the image
  under `Φ` of every point of the disc bundle whose vector has norm `0`.
* `SymplecticGeometry.PowerBundle.smul_hadamardQuotient_discBundlePolar`: it is then `r` times its
  Hadamard quotient.
* `SymplecticGeometry.PowerBundle.contMDiffOn_hadamardQuotient_discBundlePolar`,
  `SymplecticGeometry.PowerBundle.contMDiffOn_hadamardQuotient_discBundlePolar_of_subset_source`:
  the Hadamard quotient is smooth where `Φ` is, and for a partial diffeomorphism whose source
  contains `{‖v‖ < r₀}` on the set of the `(φ, r)` with `π k r² < 1` and `|r| < r₀`.
* `SymplecticGeometry.PowerBundle.exists_forall_abs_lt_hadamardQuotient_discBundlePolar_ne_zero`:
  over a compact base, if it is nonzero at every `(φ, 0)`, then it is nonzero for `|r| < r₁`,
  for some `0 < r₁ ≤ r₀`.
* `SymplecticGeometry.PowerBundle.hadamardQuotient_discBundlePolar_zero_eq_sectionLinearization`:
  its value at `r = 0` through the differentials of `Φ` and of the polar map.
* `PowerBundle.totalSpaceMk_hadamardQuotient_discBundlePolar_zero_of_normalClass`:
  along a tube around a smooth embedding `ι`, given an isomorphism `L` of its normal spaces with
  the fibres that sends normal classes to the linearization of `s`, with the normal derivative of
  the tube, the value at `(φ, 0)` is the pull-back identification applied to `√(c z) • φ 1`;
  `SymplecticGeometry.PowerBundle.totalSpaceMk_hadamardQuotient_discBundlePolar_zero` is the case
  of the zero set of a transverse section, and
  `PowerBundle.totalSpaceMk_hadamardQuotient_discBundlePolar_zero_of_norm_dbar_lt` states this
  with the hypotheses of
  `SymplecticGeometry.PowerBundle.exists_partialDiffeomorph_discBundle_zeroSet` and the clause of
  its conclusion along the zero section, so that it applies to the tube that theorem gives
  without any conversion.
* `PowerBundle.exists_forall_abs_lt_hadamardQuotient_discBundlePolar_ne_zero_of_transverse`:
  for a transverse `s` over a compact `M` and a tube around its zeros with that normal
  derivative, the Hadamard quotient is nonzero for `|r| < r₁`, for some `0 < r₁ ≤ r₀`.

## References

* [E. Giroux, *Remarks on Donaldson's symplectic submanifolds*][Giroux2017], Section A.
-/

public section

noncomputable section

open Bundle Set TauCeti TauCeti.OrthonormalFrameBundle Real Module
open scoped Manifold ContDiff Topology

attribute [local instance] finrank_real_complex_fact'

namespace SymplecticGeometry

namespace PowerBundle

variable {EB HB B : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  {Q : B → Type*} [TopologicalSpace (TotalSpace Circle Q)] [∀ b, TopologicalSpace (Q b)]
  [FiberBundle Circle Q] [∀ b, MulAction Circleᵐᵒᵖ (Q b)] [PrincipalBundle Circle Q]
  [ContMDiffFiberBundle ∞ Circle Q IB (𝓡 1)] [FiniteDimensional ℝ EB] [IB.Boundaryless] {k : ℤ}

attribute [local instance] SymplecticGeometry.Bundle.contMDiffFiberBundle_circleFiber

/-! ### A section along the tube divided by the radius -/

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  {Φ : discBundleOpens Q k → M} {s : Π x, V x}

omit [TopologicalSpace M] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V]
  [VectorBundle ℝ F V] in
/-- If `s` vanishes on the image under `Φ` of the zero section of the disc bundle, then the
section `p ↦ s (Φ (discBundlePolar Q k p))` vanishes at `r = 0`. -/
theorem apply_discBundlePolar_zero (h0 : ∀ b, s (Φ (discBundleZeroSection IB Q k b)) = 0)
    (φ : ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ)) :
    s (Φ (discBundlePolar Q k (φ, 0))) = 0 := by
  rw [discBundlePolar_zero IB]
  exact h0 _

omit [TopologicalSpace M] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V]
  [VectorBundle ℝ F V] in
/-- If `s` vanishes on the image under `Φ` of the zero section of the disc bundle, then it
vanishes at the image under `Φ` of every point of the disc bundle whose vector has norm `0`. -/
theorem apply_of_discBundle_norm_eq_zero (h0 : ∀ b, s (Φ (discBundleZeroSection IB Q k b)) = 0)
    {v : discBundleOpens Q k}
    (hv : ‖((ManifoldTotalSpace.homeomorph (PowerModel k) (PowerBundle Q k)).symm v).snd‖ = 0) :
    s (Φ v) = 0 := by
  rw [eq_discBundleZeroSection_of_norm_eq_zero IB hv]
  exact h0 _

/-- **The section along the tube is the radius times its Hadamard quotient.** If `s` vanishes on
the image under `Φ` of the zero section of the disc bundle, then along
`g = Φ ∘ discBundlePolar Q k` the section `p ↦ s (g p)` is `r` times its Hadamard quotient at
every `p = (φ, r)`. -/
theorem smul_hadamardQuotient_discBundlePolar
    (h0 : ∀ b, s (Φ (discBundleZeroSection IB Q k b)) = 0)
    (p : ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ) × ℝ) :
    p.2 • hadamardQuotient (IB.prod (𝓡 1)) F (fun p ↦ Φ (discBundlePolar Q k p))
        (fun p ↦ s (Φ (discBundlePolar Q k p))) p = s (Φ (discBundlePolar Q k p)) := by
  refine smul_hadamardQuotient fun hp ↦ ?_
  obtain ⟨φ, r⟩ := p
  dsimp only at hp
  subst hp
  exact apply_discBundlePolar_zero h0 φ

variable [ContMDiffVectorBundle ∞ F V I] [CompleteSpace F] {n : ℕ∞}

omit [FiniteDimensional ℝ EB] [IB.Boundaryless] [ContMDiffVectorBundle ∞ F V I] [CompleteSpace F] in
/-- **The Hadamard quotient along the tube at `r = 0`, through the chain rule.** If `Φ` is
differentiable at the point `discBundlePolar Q k (φ, 0)` of the zero section and the section `s`
is differentiable at its image, then the Hadamard quotient of `p ↦ s (Φ (discBundlePolar Q k p))`
at `(φ, 0)` is the linearization of `s` at that image applied to the image under the differential
of `Φ` of the radial derivative of the polar map at `(φ, 0)`. -/
theorem hadamardQuotient_discBundlePolar_zero_eq_sectionLinearization
    (φ : ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ))
    (hΦ : MDifferentiableAt (IB.prod 𝓘(ℝ, PowerModel k)) I Φ (discBundlePolar Q k (φ, 0)))
    (hs : MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (fun x ↦ TotalSpace.mk' F x (s x))
      (Φ (discBundlePolar Q k (φ, 0)))) :
    hadamardQuotient (IB.prod (𝓡 1)) F (fun p ↦ Φ (discBundlePolar Q k p))
        (fun p ↦ s (Φ (discBundlePolar Q k p))) (φ, 0) =
      sectionLinearization (F := F) I _root_.id s (Φ (discBundlePolar Q k (φ, 0)))
        (mfderiv (IB.prod 𝓘(ℝ, PowerModel k)) I Φ (discBundlePolar Q k (φ, 0))
          (mfderiv ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) (IB.prod 𝓘(ℝ, PowerModel k))
            (discBundlePolar Q k) (φ, 0) (0, 1))) := by
  have hpolar : MDifferentiableAt ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) (IB.prod 𝓘(ℝ, PowerModel k))
      (discBundlePolar Q k) (φ, 0) :=
    mdifferentiableAt_discBundlePolar IB (by simp)
  rw [hadamardQuotient_zero]
  have h := sectionLinearization_comp (F := F) (b := _root_.id) (s := s)
    (IN := (IB.prod (𝓡 1)).prod 𝓘(ℝ)) (hΦ.comp (φ, (0 : ℝ)) hpolar)
    ((mdifferentiableAt_totalSpace _ _).1 hs).2
  refine (DFunLike.congr_fun h _).trans ?_
  exact congrArg _ (mfderiv_comp_apply _ hΦ hpolar _)

/-- **The Hadamard quotient of the section along the tube is smooth.** Let `Φ` be `C^(n+1)` on an
open set `U` of the disc bundle, and `s` a `C^(n+1)` section of `V` that vanishes on the image
under `Φ` of the zero section. Then the Hadamard quotient of `p ↦ s (Φ (discBundlePolar Q k p))`
is `C^n`, as a map into the total space of `V`, on the open set of the `p = (φ, r)` with
`π k r² < 1` that the polar map sends into `U`. -/
theorem contMDiffOn_hadamardQuotient_discBundlePolar {U : Set (discBundleOpens Q k)}
    (hU : IsOpen U) (hΦ : ContMDiffOn (IB.prod 𝓘(ℝ, PowerModel k)) I (n + 1) Φ U)
    (hs : ContMDiff I (I.prod 𝓘(ℝ, F)) (n + 1) fun x ↦ TotalSpace.mk' F x (s x))
    (h0 : ∀ b, s (Φ (discBundleZeroSection IB Q k b)) = 0) :
    ContMDiffOn ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) (I.prod 𝓘(ℝ, F)) n
      (fun p ↦ TotalSpace.mk' F (Φ (discBundlePolar Q k p))
        (hadamardQuotient (IB.prod (𝓡 1)) F (fun p ↦ Φ (discBundlePolar Q k p))
          (fun p ↦ s (Φ (discBundlePolar Q k p))) p))
      ({p | π * k * p.2 ^ 2 < 1} ∩ discBundlePolar Q k ⁻¹' U) := by
  have hn1 : ((n : ℕ∞ω) + 1) ≤ ∞ := by exact_mod_cast (le_top : n + 1 ≤ ⊤)
  have hP := (contMDiffOn_discBundlePolar IB Q k).of_le hn1
  refine contMDiffOn_hadamardQuotient (isOpen_inter_preimage_discBundlePolar IB hU) ?_
    fun φ _ ↦ apply_discBundlePolar_zero h0 φ
  exact hs.comp_contMDiffOn ((hΦ.comp (hP.mono inter_subset_left)) fun p hp ↦ hp.2)

/-- **The Hadamard quotient along a tube whose source contains `{‖v‖ < r₀}`.** Let `Ψ` be a
partial diffeomorphism from the disc bundle to `M` whose source contains the set of the points
`v` with `‖v‖ < r₀`, as for the tube of `exists_partialDiffeomorph_discBundle_zeroSet`, and
`s` a `C^(n+1)` section of `V` that vanishes on the image under `Ψ` of the zero section. Then
the Hadamard quotient of `p ↦ s (Ψ (discBundlePolar Q k p))` is `C^n`, as a map into the total space
of `V`, on the open set of the `(φ, r)` with `π k r² < 1` and `|r| < r₀`. -/
theorem contMDiffOn_hadamardQuotient_discBundlePolar_of_subset_source
    {Ψ : PartialDiffeomorph (IB.prod 𝓘(ℝ, PowerModel k)) I (discBundleOpens Q k) M ∞} {r₀ : ℝ}
    (hΨ : {x : discBundleOpens Q k |
      ‖((ManifoldTotalSpace.homeomorph (PowerModel k) (PowerBundle Q k)).symm x).snd‖ < r₀} ⊆
        Ψ.source)
    (hs : ContMDiff I (I.prod 𝓘(ℝ, F)) (n + 1) fun x ↦ TotalSpace.mk' F x (s x))
    (h0 : ∀ b, s (Ψ (discBundleZeroSection IB Q k b)) = 0) :
    ContMDiffOn ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) (I.prod 𝓘(ℝ, F)) n
      (fun p ↦ TotalSpace.mk' F (Ψ (discBundlePolar Q k p))
        (hadamardQuotient (IB.prod (𝓡 1)) F (fun p ↦ Ψ (discBundlePolar Q k p))
          (fun p ↦ s (Ψ (discBundlePolar Q k p))) p))
      {p | π * k * p.2 ^ 2 < 1 ∧ |p.2| < r₀} := by
  have h := contMDiffOn_hadamardQuotient_discBundlePolar Ψ.open_source
    (Ψ.contMDiffOn.of_le (by exact_mod_cast le_top)) hs h0
  refine h.mono fun p ⟨hp, hr⟩ ↦ ⟨hp, hΨ ?_⟩
  rw [mem_ofPred_eq, norm_snd_discBundlePolar, ite_eq_left hp]
  exact hr

/-- **The Hadamard quotient along the tube is nonzero near `r = 0`.** Let `Ψ` be a partial
diffeomorphism from the disc bundle over a compact base to `M` whose source contains the set of
the points `v` with `‖v‖ < r₀`, for some `r₀ > 0`, and `s` a `C¹` section of `V` that vanishes
on the image under `Ψ` of the zero section. If the Hadamard quotient `ŝ` of
`p ↦ s (Ψ (discBundlePolar Q k p))` is nonzero at every `(φ, 0)`, then there is `0 < r₁ ≤ r₀`
with `ŝ (φ, r) ≠ 0` for every `φ` and every `r` with `|r| < r₁`. -/
theorem exists_forall_abs_lt_hadamardQuotient_discBundlePolar_ne_zero [CompactSpace B]
    {Ψ : PartialDiffeomorph (IB.prod 𝓘(ℝ, PowerModel k)) I (discBundleOpens Q k) M ∞} {r₀ : ℝ}
    (hr₀ : 0 < r₀)
    (hΨ : {x : discBundleOpens Q k |
      ‖((ManifoldTotalSpace.homeomorph (PowerModel k) (PowerBundle Q k)).symm x).snd‖ < r₀} ⊆
        Ψ.source)
    (hs : ContMDiff I (I.prod 𝓘(ℝ, F)) 1 fun x ↦ TotalSpace.mk' F x (s x))
    (h0 : ∀ b, s (Ψ (discBundleZeroSection IB Q k b)) = 0)
    (hne : ∀ φ, hadamardQuotient (IB.prod (𝓡 1)) F (fun p ↦ Ψ (discBundlePolar Q k p))
      (fun p ↦ s (Ψ (discBundlePolar Q k p))) (φ, 0) ≠ 0) :
    ∃ r₁, 0 < r₁ ∧ r₁ ≤ r₀ ∧ ∀ φ r, |r| < r₁ →
      hadamardQuotient (IB.prod (𝓡 1)) F (fun p ↦ Ψ (discBundlePolar Q k p))
        (fun p ↦ s (Ψ (discBundlePolar Q k p))) (φ, r) ≠ 0 := by
  have hc := contMDiffOn_hadamardQuotient_discBundlePolar_of_subset_source (n := 0) hΨ
    (hs.of_le (by norm_num)) h0
  have hopen : IsOpen {p : ManifoldTotalSpace Circle
      (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ) × ℝ | π * k * p.2 ^ 2 < 1 ∧ |p.2| < r₀} :=
    (isOpen_lt (continuous_const.mul (continuous_snd.pow 2)) continuous_const).inter
      (isOpen_lt continuous_snd.abs continuous_const)
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 <|
    VectorBundle.eventually_forall_ne_zero ℝ isCompact_univ (y := (0 : ℝ))
      (fun φ _ ↦ hc.continuousOn.continuousAt (hopen.mem_nhds (by simpa using hr₀)))
      fun φ _ ↦ hne φ
  refine ⟨min ε r₀, lt_min hε hr₀, min_le_right _ _, fun φ r hr ↦ h ?_ φ trivial⟩
  rw [Real.dist_0_eq_abs]
  exact hr.trans_le (min_le_left _ _)

end PowerBundle

namespace PowerBundle

/-! ### The value at `r = 0` along a tube around a zero set -/

section ZeroSet

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  {P : M → Type*} [TopologicalSpace (TotalSpace Circle P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle Circle P] [∀ x, MulAction Circleᵐᵒᵖ (P x)] [PrincipalBundle Circle P]
  [ContMDiffFiberBundle ∞ Circle P I (𝓡 1)] {k : ℤ}
  {s : Π x, PowerBundle P k x}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']

omit [I.Boundaryless] in
/-- **The Hadamard quotient along a tube around an embedded manifold at `r = 0`.** Let
`ι : Z → M` be a smooth embedding, `z` a point of `Z`, `s` a section of `PowerBundle P k`
differentiable at `ι z`, and `L` a continuous linear equivalence from the normal space of `ι` at
`z` onto the fibre of `PowerBundle P k` at `ι z` that sends the normal class of each tangent
vector `v` at `ι z` to the linearization of `s` at `ι z` applied to `v`. Let `Φ` be a map from
the disc bundle of `PowerBundle (ι *ᵖ P) k` to `M` that agrees with `ι` on the zero section near
`z` and is differentiable at `0_z`, and let `c z > 0`. Suppose that for every `ℓ` in the fibre of
`PowerBundle P k` at `ι z`, the differential of `Φ` at `0_z` sends the symplectic
representative, for a form `τ` on the disc bundle, of the normal vector of the zero section
given by `(√(c z))⁻¹ • ℓ` read in `PowerBundle (ι *ᵖ P) k`, to the symplectic representative,
for a form `σ` on `M`, of `L⁻¹ ℓ`. Then for a unitary frame `φ` of the fibre of
`PowerBundle (ι *ᵖ P) k` over `z`, the Hadamard quotient of `p ↦ s (Φ (discBundlePolar _ k p))`
at `(φ, 0)`, as a point of the total space of `PowerBundle P k`, is the image of `√(c z) • φ 1`
in the fibre at `ι z` under `AssociatedBundle.pullbackContinuousLinearEquiv`. -/
theorem totalSpaceMk_hadamardQuotient_discBundlePolar_zero_of_normalClass
    {Z : Type*} [TopologicalSpace Z] [ChartedSpace E' Z] [IsManifold 𝓘(ℝ, E') ∞ Z]
    {ι : SmoothEmbedding 𝓘(ℝ, E') I ∞ Z M} {z : Z}
    (hs : MDifferentiableAt I (I.prod 𝓘(ℝ, PowerModel k))
      (fun x ↦ TotalSpace.mk' (PowerModel k) x (s x)) (ι z))
    (L : ι.isImmersion.NormalSpace z ENat.coe_top_ne_zero ≃L[ℝ] PowerBundle P k (ι z))
    (hL : ∀ v : TangentSpace I (ι z),
      L (ι.isImmersion.normalClass z ENat.coe_top_ne_zero v) =
        sectionLinearization (F := PowerModel k) I _root_.id s (ι z) v) :
    haveI : IsManifold (𝓘(ℝ, E').prod 𝓘(ℝ, PowerModel k)) 1
        (discBundleOpens ((ι.toContMDiffMap : _ → M) *ᵖ P) k) :=
      .of_le (n := ∞) (by simp)
    ∀ {σ : SmoothTwoForm I M} {hσ : σ.IsNondegenerate}
      (hι : hσ.HasSymplecticTangentImages 𝓘(ℝ, E') ι)
      {τ : SmoothTwoForm (𝓘(ℝ, E').prod 𝓘(ℝ, PowerModel k))
        (discBundleOpens ((ι.toContMDiffMap : _ → M) *ᵖ P) k)} {hτ : τ.IsNondegenerate}
      (hj : hτ.HasSymplecticTangentImages 𝓘(ℝ, E')
        (discBundleZeroSection 𝓘(ℝ, E') ((ι.toContMDiffMap : _ → M) *ᵖ P) k))
      {c : Z → ℝ} {Φ : discBundleOpens ((ι.toContMDiffMap : _ → M) *ᵖ P) k → M}
      (_ : 0 < c z)
      (_ : Φ ∘ discBundleZeroSection 𝓘(ℝ, E') ((ι.toContMDiffMap : _ → M) *ᵖ P) k =ᶠ[𝓝 z] ι)
      (_ : MDifferentiableAt (𝓘(ℝ, E').prod 𝓘(ℝ, PowerModel k)) I Φ
        (discBundleZeroSection 𝓘(ℝ, E') ((ι.toContMDiffMap : _ → M) *ᵖ P) k z))
      (_ : ∀ ℓ : PowerBundle P k (ι z),
        mfderiv (𝓘(ℝ, E').prod 𝓘(ℝ, PowerModel k)) I Φ
            (discBundleZeroSection 𝓘(ℝ, E') ((ι.toContMDiffMap : _ → M) *ᵖ P) k z)
            ((discBundleZeroSection 𝓘(ℝ, E') ((ι.toContMDiffMap : _ → M) *ᵖ P) k)
              |>.symplecticNormalRepresentative hj z ENat.coe_top_ne_zero
              ((discBundleZeroSectionNormalEquiv 𝓘(ℝ, E') ((ι.toContMDiffMap : _ → M) *ᵖ P) k
                  z).symm
                ((√(c z))⁻¹ • (AssociatedBundle.pullbackContinuousLinearEquiv (G := Circle)
                  (P := P) (F := PowerModel k) ℂ ι.toContMDiffMap z).symm ℓ))) =
          ι.symplecticNormalRepresentative hι z ENat.coe_top_ne_zero (L.symm ℓ))
      (φ : Fiber ℂ (PowerModel k) (PowerBundle ((ι.toContMDiffMap : _ → M) *ᵖ P) k) ℂ z),
      TotalSpace.mk' (PowerModel k)
          (Φ (discBundlePolar _ k (ManifoldTotalSpace.homeomorph _ _ ⟨z, φ⟩, 0)))
          (hadamardQuotient (𝓘(ℝ, E').prod (𝓡 1)) (PowerModel k)
            (fun p ↦ Φ (discBundlePolar _ k p)) (fun p ↦ s (Φ (discBundlePolar _ k p)))
            (ManifoldTotalSpace.homeomorph _ _ ⟨z, φ⟩, 0)) =
        TotalSpace.mk' (PowerModel k) (ι z)
          (AssociatedBundle.pullbackContinuousLinearEquiv (G := Circle) (P := P)
            (F := PowerModel k) ℂ ι.toContMDiffMap z (√(c z) • φ.frame 1)) := by
  intro σ hσ hι τ hτ hj c Φ hc hΦ hΦd hΦ' φ
  set j := discBundleZeroSection 𝓘(ℝ, E') ((ι.toContMDiffMap : _ → M) *ᵖ P) k
  set x₀ := ManifoldTotalSpace.homeomorph Circle
    (Fiber ℂ (PowerModel k) (PowerBundle ((ι.toContMDiffMap : _ → M) *ᵖ P) k) ℂ) ⟨z, φ⟩
  set pb := AssociatedBundle.pullbackContinuousLinearEquiv (G := Circle) (P := P)
    (F := PowerModel k) ℂ ι.toContMDiffMap z
  have hp : discBundlePolar _ k (x₀, 0) = j z := by
    rw [discBundlePolar_zero 𝓘(ℝ, E')]
    simp [x₀, j]
  have hx : Φ (discBundlePolar _ k (x₀, 0)) = ι z := hp ▸ hΦ.eq_of_nhds
  rw [hadamardQuotient_discBundlePolar_zero_eq_sectionLinearization x₀ (hp ▸ hΦd) (hx ▸ hs)]
  -- Move the base point from `Φ (discBundlePolar _ k (x₀, 0))` to `ι z`.
  rw [apply_eq_of_tangentSpaceCast (I := I) (fun y v ↦ TotalSpace.mk' (PowerModel k) y
    (sectionLinearization (F := PowerModel k) I _root_.id s y v)) hx rfl]
  refine congrArg (TotalSpace.mk' (PowerModel k) (ι z)) ?_
  -- The linearization of `s` along `Φ` only sees the normal class at the zero section.
  have key : ∀ q, q = j z → ∀ w : TangentSpace (𝓘(ℝ, E').prod 𝓘(ℝ, PowerModel k)) q,
      j.isImmersion.normalClass z ENat.coe_top_ne_zero w =
        (discBundleZeroSectionNormalEquiv 𝓘(ℝ, E') _ k z).symm (φ.frame 1) →
      sectionLinearization (F := PowerModel k) I _root_.id s (ι z)
          (tangentSpaceCast I (Φ q) (ι z) (mfderiv (𝓘(ℝ, E').prod 𝓘(ℝ, PowerModel k)) I Φ q w)) =
        pb (√(c z) • φ.frame 1) := by
    rintro _ rfl w hw
    have hφ : (√(c z))⁻¹ • pb.symm (pb (√(c z) • φ.frame 1)) = φ.frame 1 := by
      rw [ContinuousLinearEquiv.symm_apply_apply, inv_smul_smul₀ (Real.sqrt_pos.2 hc).ne']
    have hw' : j.isImmersion.normalClass z ENat.coe_top_ne_zero w =
        j.isImmersion.normalClass z ENat.coe_top_ne_zero
          (j.symplecticNormalRepresentative hj z ENat.coe_top_ne_zero
            ((discBundleZeroSectionNormalEquiv 𝓘(ℝ, E') _ k z).symm
              ((√(c z))⁻¹ • pb.symm (pb (√(c z) • φ.frame 1))))) := by
      rw [hw, SmoothEmbedding.normalClass_symplecticNormalRepresentative, hφ]
    have h := congrArg (fun v ↦ L (j.normalMap ι (u := _root_.id) ENat.coe_top_ne_zero
      ENat.coe_top_ne_zero hΦ v)) hw'
    simp only [SmoothEmbedding.normalMap_normalClass, id_eq] at h
    rw [← hL, h, tangentSpaceCast_apply]
    refine (congrArg (fun v ↦ L (ι.isImmersion.normalClass z ENat.coe_top_ne_zero v))
      (hΦ' _)).trans ?_
    rw [SmoothEmbedding.normalClass_symplecticNormalRepresentative]
    exact ContinuousLinearEquiv.apply_symm_apply _ _
  exact key _ hp _ (normalClass_mfderiv_discBundlePolar_zero z φ)

/-- **The Hadamard quotient along a tube around a zero set at `r = 0`.** Let `s` be a smooth
transverse section of `PowerBundle P k`, with zero set `Z`, inclusion `ι`, and `L` the
isomorphism `normalSpaceEquivOfTransverseSection` of the normal spaces of `Z` with the fibres of
`PowerBundle P k`. Let `Φ` be a map from the disc bundle of `PowerBundle (ι *ᵖ P) k` to `M` that
agrees with `ι` on the zero section near `z` and is differentiable at `0_z`, and let `c z > 0`.
Suppose that for every `ℓ` in the fibre of `PowerBundle P k` at `ι z`, the differential of `Φ`
at `0_z` sends the symplectic representative, for a form `τ` on the disc bundle, of the normal
vector of the zero section given by `(√(c z))⁻¹ • ℓ` read in `PowerBundle (ι *ᵖ P) k`, to the
symplectic representative, for a form `σ` on `M`, of `L⁻¹ ℓ`, as the tube of
`exists_partialDiffeomorph_discBundle_zeroSet` does. Then for a unitary frame `φ` of the fibre of
`PowerBundle (ι *ᵖ P) k` over `z`, the Hadamard quotient of `p ↦ s (Φ (discBundlePolar _ k p))`
at `(φ, 0)`, as a point of the total space of `PowerBundle P k`, is the image of `√(c z) • φ 1`
in the fibre at `ι z` under `AssociatedBundle.pullbackContinuousLinearEquiv`. -/
theorem totalSpaceMk_hadamardQuotient_discBundlePolar_zero
    (hs : ContMDiff I (I.prod 𝓘(ℝ, PowerModel k)) ∞ fun x ↦ TotalSpace.mk' (PowerModel k) x (s x))
    (hT : ∀ x, s x = 0 →
      Function.Surjective (sectionLinearization (F := PowerModel k) I _root_.id s x))
    (hE : finrank ℝ E' + finrank ℝ (PowerModel k) = finrank ℝ E) :
    letI := transverseZeroSetChartedSpace (by simp) hs hT hE
    haveI := isManifold_transverseZeroSet (m := ∞) (by simp) hs hT hE
    let ι := SmoothEmbedding.ofTransverseSection (by simp) hs hT hE
    let L := normalSpaceEquivOfTransverseSection (by simp) hs hT hE
    haveI : IsManifold (𝓘(ℝ, E').prod 𝓘(ℝ, PowerModel k)) 1
        (discBundleOpens ((ι.toContMDiffMap : _ → M) *ᵖ P) k) :=
      .of_le (n := ∞) (by simp)
    ∀ {σ : SmoothTwoForm I M} {hσ : σ.IsNondegenerate}
      (hι : hσ.HasSymplecticTangentImages 𝓘(ℝ, E') ι)
      {τ : SmoothTwoForm (𝓘(ℝ, E').prod 𝓘(ℝ, PowerModel k))
        (discBundleOpens ((ι.toContMDiffMap : _ → M) *ᵖ P) k)} {hτ : τ.IsNondegenerate}
      (hj : hτ.HasSymplecticTangentImages 𝓘(ℝ, E')
        (discBundleZeroSection 𝓘(ℝ, E') ((ι.toContMDiffMap : _ → M) *ᵖ P) k))
      {c : ↥{x : M | s x = 0} → ℝ} {Φ : discBundleOpens ((ι.toContMDiffMap : _ → M) *ᵖ P) k → M}
      {z : ↥{x : M | s x = 0}} (_ : 0 < c z)
      (_ : Φ ∘ discBundleZeroSection 𝓘(ℝ, E') ((ι.toContMDiffMap : _ → M) *ᵖ P) k =ᶠ[𝓝 z] ι)
      (_ : MDifferentiableAt (𝓘(ℝ, E').prod 𝓘(ℝ, PowerModel k)) I Φ
        (discBundleZeroSection 𝓘(ℝ, E') ((ι.toContMDiffMap : _ → M) *ᵖ P) k z))
      (_ : ∀ ℓ : PowerBundle P k (ι z),
        mfderiv (𝓘(ℝ, E').prod 𝓘(ℝ, PowerModel k)) I Φ
            (discBundleZeroSection 𝓘(ℝ, E') ((ι.toContMDiffMap : _ → M) *ᵖ P) k z)
            ((discBundleZeroSection 𝓘(ℝ, E') ((ι.toContMDiffMap : _ → M) *ᵖ P) k)
              |>.symplecticNormalRepresentative hj z ENat.coe_top_ne_zero
              ((discBundleZeroSectionNormalEquiv 𝓘(ℝ, E') ((ι.toContMDiffMap : _ → M) *ᵖ P) k
                  z).symm
                ((√(c z))⁻¹ • (AssociatedBundle.pullbackContinuousLinearEquiv (G := Circle)
                  (P := P) (F := PowerModel k) ℂ ι.toContMDiffMap z).symm ℓ))) =
          ι.symplecticNormalRepresentative hι z ENat.coe_top_ne_zero ((L z).symm ℓ))
      (φ : Fiber ℂ (PowerModel k) (PowerBundle ((ι.toContMDiffMap : _ → M) *ᵖ P) k) ℂ z),
      TotalSpace.mk' (PowerModel k)
          (Φ (discBundlePolar _ k (ManifoldTotalSpace.homeomorph _ _ ⟨z, φ⟩, 0)))
          (hadamardQuotient (𝓘(ℝ, E').prod (𝓡 1)) (PowerModel k)
            (fun p ↦ Φ (discBundlePolar _ k p)) (fun p ↦ s (Φ (discBundlePolar _ k p)))
            (ManifoldTotalSpace.homeomorph _ _ ⟨z, φ⟩, 0)) =
        TotalSpace.mk' (PowerModel k) (ι z)
          (AssociatedBundle.pullbackContinuousLinearEquiv (G := Circle) (P := P)
            (F := PowerModel k) ℂ ι.toContMDiffMap z (√(c z) • φ.frame 1)) := by
  intro ι L σ hσ hι τ hτ hj c Φ z hc hΦ hΦd hΦ' φ
  let := transverseZeroSetChartedSpace (by simp) hs hT hE
  have := isManifold_transverseZeroSet (m := ∞) (by simp) hs hT hE
  exact totalSpaceMk_hadamardQuotient_discBundlePolar_zero_of_normalClass
    ((hs _).mdifferentiableAt (by simp)) (L z)
    (normalSpaceEquivOfTransverseSection_normalClass (by simp) hs hT hE z) hι hj hc hΦ hΦd
    (by exact hΦ') φ

/-- **The Hadamard quotient along a tube around a zero set is nonzero near `r = 0`.** Let `s` be a
smooth transverse section of `PowerBundle P k` over a compact manifold, with zero set `Z`,
inclusion `ι`, and `L` the isomorphism `normalSpaceEquivOfTransverseSection`. Let `c` be a
positive function on `Z` and `Ψ` a partial diffeomorphism from the disc bundle of
`PowerBundle (ι *ᵖ P) k` to `M` whose source contains the points `v` with `‖v‖ < r₀`, for some
`r₀ > 0`, that agrees with `ι` on the zero section, and whose differential at each `0_z` has the
normal derivative of `totalSpaceMk_hadamardQuotient_discBundlePolar_zero`, as the tube of
`exists_partialDiffeomorph_discBundle_zeroSet` does. Then there is `0 < r₁ ≤ r₀` such that the
Hadamard quotient of `p ↦ s (Ψ (discBundlePolar _ k p))` is nonzero at `(φ, r)` for every
unitary frame `φ` and every `r` with `|r| < r₁`. -/
theorem exists_forall_abs_lt_hadamardQuotient_discBundlePolar_ne_zero_of_transverse
    [CompactSpace M]
    (hs : ContMDiff I (I.prod 𝓘(ℝ, PowerModel k)) ∞ fun x ↦ TotalSpace.mk' (PowerModel k) x (s x))
    (hT : ∀ x, s x = 0 →
      Function.Surjective (sectionLinearization (F := PowerModel k) I _root_.id s x))
    (hE : finrank ℝ E' + finrank ℝ (PowerModel k) = finrank ℝ E) :
    letI := transverseZeroSetChartedSpace (by simp) hs hT hE
    haveI := isManifold_transverseZeroSet (m := ∞) (by simp) hs hT hE
    let ι := SmoothEmbedding.ofTransverseSection (by simp) hs hT hE
    let L := normalSpaceEquivOfTransverseSection (by simp) hs hT hE
    haveI : IsManifold (𝓘(ℝ, E').prod 𝓘(ℝ, PowerModel k)) 1
        (discBundleOpens ((ι.toContMDiffMap : _ → M) *ᵖ P) k) :=
      .of_le (n := ∞) (by simp)
    ∀ {σ : SmoothTwoForm I M} {hσ : σ.IsNondegenerate}
      (hι : hσ.HasSymplecticTangentImages 𝓘(ℝ, E') ι)
      {τ : SmoothTwoForm (𝓘(ℝ, E').prod 𝓘(ℝ, PowerModel k))
        (discBundleOpens ((ι.toContMDiffMap : _ → M) *ᵖ P) k)} {hτ : τ.IsNondegenerate}
      (hj : hτ.HasSymplecticTangentImages 𝓘(ℝ, E')
        (discBundleZeroSection 𝓘(ℝ, E') ((ι.toContMDiffMap : _ → M) *ᵖ P) k))
      {c : ↥{x : M | s x = 0} → ℝ} (_ : ∀ z, 0 < c z)
      {Ψ : PartialDiffeomorph (𝓘(ℝ, E').prod 𝓘(ℝ, PowerModel k)) I
        (discBundleOpens ((ι.toContMDiffMap : _ → M) *ᵖ P) k) M ∞} {r₀ : ℝ} (_ : 0 < r₀)
      (_ : {x : discBundleOpens ((ι.toContMDiffMap : _ → M) *ᵖ P) k |
        ‖((ManifoldTotalSpace.homeomorph (PowerModel k)
          (PowerBundle ((ι.toContMDiffMap : _ → M) *ᵖ P) k)).symm x).snd‖ < r₀} ⊆ Ψ.source)
      (_ : ∀ z, Ψ (discBundleZeroSection 𝓘(ℝ, E') ((ι.toContMDiffMap : _ → M) *ᵖ P) k z) = ι z)
      (_ : ∀ z, ∀ ℓ : PowerBundle P k (ι z),
        mfderiv (𝓘(ℝ, E').prod 𝓘(ℝ, PowerModel k)) I Ψ
            (discBundleZeroSection 𝓘(ℝ, E') ((ι.toContMDiffMap : _ → M) *ᵖ P) k z)
            ((discBundleZeroSection 𝓘(ℝ, E') ((ι.toContMDiffMap : _ → M) *ᵖ P) k)
              |>.symplecticNormalRepresentative hj z ENat.coe_top_ne_zero
              ((discBundleZeroSectionNormalEquiv 𝓘(ℝ, E') ((ι.toContMDiffMap : _ → M) *ᵖ P) k
                  z).symm
                ((√(c z))⁻¹ • (AssociatedBundle.pullbackContinuousLinearEquiv (G := Circle)
                  (P := P) (F := PowerModel k) ℂ ι.toContMDiffMap z).symm ℓ))) =
          ι.symplecticNormalRepresentative hι z ENat.coe_top_ne_zero ((L z).symm ℓ)),
      ∃ r₁ : ℝ, 0 < r₁ ∧ r₁ ≤ r₀ ∧ ∀ (φ : ManifoldTotalSpace Circle
          (Fiber ℂ (PowerModel k) (PowerBundle ((ι.toContMDiffMap : _ → M) *ᵖ P) k) ℂ)) (r : ℝ),
        |r| < r₁ → hadamardQuotient (𝓘(ℝ, E').prod (𝓡 1)) (PowerModel k)
          (fun p ↦ Ψ (discBundlePolar _ k p)) (fun p ↦ s (Ψ (discBundlePolar _ k p))) (φ, r) ≠
            0 := by
  intro ι L σ hσ hι τ hτ hj c hc Ψ r₀ hr₀ hΨ hΨι hΨ'
  let := transverseZeroSetChartedSpace (by simp) hs hT hE
  have := isManifold_transverseZeroSet (m := ∞) (by simp) hs hT hE
  have : CompactSpace ↥{x : M | s x = 0} :=
    VectorBundle.compactSpace_setOfPred_eq_zero ℝ (b := _root_.id) hs.continuous
  refine exists_forall_abs_lt_hadamardQuotient_discBundlePolar_ne_zero hr₀ hΨ
    (hs.of_le (by simp))
    (fun z ↦ (hΨι z).symm ▸ SmoothEmbedding.ofTransverseSection_apply_eq_zero _ hs hT hE z)
    fun φ hφ ↦ ?_
  obtain ⟨⟨z, φ⟩, rfl⟩ := (ManifoldTotalSpace.homeomorph _ _).surjective φ
  have hz : discBundleZeroSection 𝓘(ℝ, E') ((ι.toContMDiffMap : _ → M) *ᵖ P) k z ∈ Ψ.source := by
    refine hΨ ?_
    have h := congrFun (homeomorph_symm_comp_discBundleZeroSection (IB := 𝓘(ℝ, E'))
      (Q := (ι.toContMDiffMap : _ → M) *ᵖ P) (k := k)) z
    simp only [Function.comp_apply, Bundle.coe_zeroSectionEmbedding] at h
    rw [mem_ofPred_eq, h]
    -- `simp` does not see this fibre's `0` as the `0` of `norm_zero`, but unification does.
    exact norm_zero.trans_lt hr₀
  -- Passing `hΨ' z` through `by exact` avoids a slow unification (see #11454).
  have key := totalSpaceMk_hadamardQuotient_discBundlePolar_zero hs hT hE hι hj (hc z)
    (.of_forall hΨι) (Ψ.mdifferentiableAt (by simp) hz) (by exact hΨ' z) φ
  rw [hφ] at key
  generalize Ψ (discBundlePolar _ k (ManifoldTotalSpace.homeomorph _ _ ⟨z, φ⟩, 0)) = x at key
  obtain ⟨rfl, hv⟩ := TotalSpace.mk.inj key
  have hφ1 : √(c z) • φ.frame 1 ≠ 0 :=
    smul_ne_zero (Real.sqrt_pos.2 (hc z)).ne' (φ.frame.map_ne_zero_iff.2 one_ne_zero)
  apply hφ1
  apply (AssociatedBundle.pullbackContinuousLinearEquiv (G := Circle) (P := P)
    (F := PowerModel k) ℂ ι.toContMDiffMap z).injective
  rw [map_zero]
  exact (eq_of_heq hv).symm
variable {σ : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}
  {β : SmoothForm (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P) ℝ 1}

/-- **The Hadamard quotient along the tube of a zero set at `r = 0`, for the tube's data.** This
is `totalSpaceMk_hadamardQuotient_discBundlePolar_zero_of_normalClass` for the embedding
`TauCeti.SmoothEmbedding.ofNormDbarLt` of the zero set and the equivalence
`SymplecticGeometry.normalSpaceEquivOfNormDbarLt`, which sends normal classes to the linearization
of `s` by `SymplecticGeometry.normalSpaceEquivOfNormDbarLt_normalClass`. It is stated with the
hypotheses of `exists_partialDiffeomorph_discBundle_zeroSet`, and with the part of its conclusion
about a function `c` and a partial diffeomorphism `Φ` along the zero section as hypotheses: `c`
is positive, and at every point `z` of the zero set `Z`, `0_z` lies in the source of `Φ`,
`Φ (0_z) = ι z`, and the differential of `Φ` at `0_z` sends the symplectic representative of the
normal vector given by `(√(c z))⁻¹ • ℓ` to that of `L⁻¹ ℓ`. Then for a unitary frame `φ` of the
fibre of `PowerBundle (ι *ᵖ P) k` over `z`, the Hadamard quotient of
`p ↦ s (Φ (discBundlePolar _ k p))` at `(φ, 0)`, as a point of the total space of
`PowerBundle P k`, is the image of `√(c z) • φ 1` in the fibre at `ι z` under
`AssociatedBundle.pullbackContinuousLinearEquiv`. -/
theorem totalSpaceMk_hadamardQuotient_discBundlePolar_zero_of_norm_dbar_lt (hk : k ≠ 0)
    (hβ : IsCircleConnectionForm β) (hσ : σ.IsSymplectic) (hc : σ.Compatible J)
    (hcurv : hβ.curvature = -(2 * Real.pi) • σ)
    (D : CovariantDerivative I (PowerModel k) (PowerBundle P k))
    (hs : ContMDiff I (I.prod 𝓘(ℝ, PowerModel k)) ∞ fun x ↦ TotalSpace.mk' (PowerModel k) x (s x))
    (hdom : ∀ x, s x = 0 →
      letI := hc.riemannianBundle
      ‖complexAntilinearPartContinuousLinearMap (J.toEndomorphism x)
          (Complex.smulIEquiv (PowerBundle P k x) : PowerBundle P k x →L[ℝ] PowerBundle P k x)
          (D s x)‖ <
        ‖complexLinearPartContinuousLinearMap (J.toEndomorphism x)
          (Complex.smulIEquiv (PowerBundle P k x) : PowerBundle P k x →L[ℝ] PowerBundle P k x)
          (D s x)‖)
    (hE : finrank ℝ E' + finrank ℝ (PowerModel k) = finrank ℝ E) :
    letI := zeroSetChartedSpaceOfNormDbarLt hc (PowerBundle.finrank_eq_one P k) D hs hdom hE
    haveI := isManifold_zeroSetOfNormDbarLt hc (PowerBundle.finrank_eq_one P k) D hs hdom hE
    let ι := SmoothEmbedding.ofNormDbarLt hc (PowerBundle.finrank_eq_one P k) D hs hdom hE
    let hι := (isSymplecticSubmanifoldEmbedding_zeroSet_of_norm_dbar_lt hc
      (PowerBundle.finrank_eq_one P k) D hs hdom hE).hasSymplecticTangentImages
    let L := normalSpaceEquivOfNormDbarLt hc (PowerBundle.finrank_eq_one P k) D hs hdom hE
    haveI : IsManifold (𝓘(ℝ, E').prod 𝓘(ℝ, PowerModel k)) ∞
        (ManifoldTotalSpace (PowerModel k) (PowerBundle ((ι.toContMDiffMap : _ → M) *ᵖ P) k)) :=
      inferInstance
    haveI : IsManifold (𝓘(ℝ, E').prod 𝓘(ℝ, PowerModel k)) 1
        (discBundleOpens ((ι.toContMDiffMap : _ → M) *ᵖ P) k) :=
      .of_le (n := ∞) (by simp)
    ∀ {c : ↥{x : M | s x = 0} → ℝ}, (∀ z, 0 < c z) →
    ∀ {Φ : PartialDiffeomorph (𝓘(ℝ, E').prod 𝓘(ℝ, PowerModel k)) I
        (discBundleOpens ((ι.toContMDiffMap : _ → M) *ᵖ P) k) M ∞},
      (∀ z, discBundleZeroSection 𝓘(ℝ, E') ((ι.toContMDiffMap : _ → M) *ᵖ P) k z ∈ Φ.source ∧
          Φ (discBundleZeroSection 𝓘(ℝ, E') ((ι.toContMDiffMap : _ → M) *ᵖ P) k z) = ι z ∧
          ∀ ℓ : PowerBundle P k (ι z),
            mfderiv (𝓘(ℝ, E').prod 𝓘(ℝ, PowerModel k)) I Φ
              (discBundleZeroSection 𝓘(ℝ, E') ((ι.toContMDiffMap : _ → M) *ᵖ P) k z)
              (SmoothEmbedding.symplecticNormalRepresentative
                (discBundleZeroSection 𝓘(ℝ, E') ((ι.toContMDiffMap : _ → M) *ᵖ P) k)
                (hasSymplecticTangentImages_discBundleZeroSection hk
                  (hβ.mpullback_pullbackLift ι.toContMDiffMap)
                  (hι.isSymplectic_mpullback hσ ι.contMDiff
                    (ι.isImmersion.mfderiv_injective (by simp)))
                  (hβ.smul_curvature_mpullback_pullbackLift ι.toContMDiffMap hcurv k)) z
                ENat.coe_top_ne_zero
                ((discBundleZeroSectionNormalEquiv 𝓘(ℝ, E') ((ι.toContMDiffMap : _ → M) *ᵖ P) k
                    z).symm
                  ((√(c z))⁻¹ • (AssociatedBundle.pullbackContinuousLinearEquiv (G := Circle)
                    (P := P) (F := PowerModel k) ℂ ι.toContMDiffMap z).symm ℓ))) =
              ι.symplecticNormalRepresentative hι z ENat.coe_top_ne_zero ((L z).symm ℓ)) →
    ∀ (z : ↥{x : M | s x = 0})
      (φ : Fiber ℂ (PowerModel k) (PowerBundle ((ι.toContMDiffMap : _ → M) *ᵖ P) k) ℂ z),
      TotalSpace.mk' (PowerModel k)
          (Φ (discBundlePolar ((ι.toContMDiffMap : _ → M) *ᵖ P) k
            (ManifoldTotalSpace.homeomorph _ _ ⟨z, φ⟩, 0)))
          (hadamardQuotient (𝓘(ℝ, E').prod (𝓡 1)) (PowerModel k)
            (fun p ↦ Φ (discBundlePolar ((ι.toContMDiffMap : _ → M) *ᵖ P) k p))
            (fun p ↦ s (Φ (discBundlePolar ((ι.toContMDiffMap : _ → M) *ᵖ P) k p)))
            (ManifoldTotalSpace.homeomorph _ _ ⟨z, φ⟩, 0)) =
        TotalSpace.mk' (PowerModel k) (ι z)
          (AssociatedBundle.pullbackContinuousLinearEquiv (G := Circle) (P := P)
            (F := PowerModel k) ℂ ι.toContMDiffMap z (√(c z) • φ.frame 1)) := by
  intro ι hι L c hc0 Φ hΦ z φ
  let := zeroSetChartedSpaceOfNormDbarLt hc (PowerBundle.finrank_eq_one P k) D hs hdom hE
  have := isManifold_zeroSetOfNormDbarLt hc (PowerBundle.finrank_eq_one P k) D hs hdom hE
  have hΦι : Φ ∘ discBundleZeroSection 𝓘(ℝ, E') ((ι.toContMDiffMap : _ → M) *ᵖ P) k = ι :=
    funext fun z ↦ (hΦ z).2.1
  -- Passing the last hypothesis through `by exact` postpones its unification until the other
  -- arguments are elaborated; given directly, it exhausts the heartbeats.
  exact totalSpaceMk_hadamardQuotient_discBundlePolar_zero_of_normalClass
    ((hs _).mdifferentiableAt (by simp)) (L z)
    (normalSpaceEquivOfNormDbarLt_normalClass hc _ D hs hdom hE z) hι _ (hc0 z)
    (Filter.EventuallyEq.of_eq hΦι) (Φ.mdifferentiableAt (by simp) (hΦ z).1)
    (by exact (hΦ z).2.2) φ

end ZeroSet

end PowerBundle

end SymplecticGeometry

end
