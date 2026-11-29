/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Fibration.DiscBundle
public import SymplecticGeometry.Geometry.Manifold.VectorBundle.Section.Hadamard
import SymplecticGeometry.Topology.VectorBundle.Basic
import TauCeti.Geometry.Manifold.ContMDiff.Subtype

/-!
# A section along the tube in polar coordinates, divided by the radius

Let `Q → B` be a principal `Circle`-bundle, `k` an integer, and `S` the bundle of unitary frames
`ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ)` of `PowerBundle Q k`.
The polar coordinates `Bundle.sphereScale (φ, r) = r • φ 1` of
`Geometry/Manifold/VectorBundle/Hermitian/Polar.lean` land in the disc bundle
`PowerBundle.discBundleOpens Q k` exactly when `π k r² < 1`. This file defines the **polar map**
`SymplecticGeometry.PowerBundle.discBundlePolar Q k : S × ℝ → discBundleOpens Q k`, equal to
`(φ, r) ↦ r • φ 1` there, and to the point `0` of the fibre of `φ` elsewhere, so that it is a
total map. It is smooth on the open set `{π k r² < 1}`, and sends `(φ, 0)` to the zero section.

Let then `Φ` be a map from the disc bundle to a manifold `M`, such as the tube of
`SymplecticGeometry.PowerBundle.exists_partialDiffeomorph_discBundle_zeroSet`
(`Geometry/Symplectic/Weinstein/Complement/Liouville/Tube.lean`), and `s` a section of a vector
bundle `V → M` that vanishes on the image of the zero section under `Φ`. Along
`g = Φ ∘ discBundlePolar Q k`, the section `p ↦ s (g p)` vanishes at `r = 0`, so its Hadamard
quotient `ŝ = SymplecticGeometry.hadamardQuotient _ _ g (fun p ↦ s (g p))`
(`Geometry/Manifold/VectorBundle/Section/Hadamard.lean`) satisfies `s (g p) = r • ŝ p`, and `ŝ`
is smooth where `Φ` is, by `SymplecticGeometry.smul_hadamardQuotient` and
`SymplecticGeometry.contMDiffOn_hadamardQuotient`. For a partial diffeomorphism whose source is
the set `{‖v‖ < r₀}` of the disc bundle, as the tube's is, this is the open set of the `(φ, r)`
with `π k r² < 1` and `|r| < r₀`. This is the step of Giroux's Section A that writes the section,
pulled back to the tube in polar coordinates, as the radius times a smooth section.

## Main definitions

* `SymplecticGeometry.PowerBundle.discBundlePolar`: the polar map `(φ, r) ↦ r • φ 1` into the
  disc bundle.

## Main results

* `SymplecticGeometry.PowerBundle.contMDiffOn_discBundlePolar`: it is smooth on `{π k r² < 1}`.
* `SymplecticGeometry.PowerBundle.discBundlePolar_zero`: it sends `(φ, 0)` to the zero section.
* `SymplecticGeometry.PowerBundle.apply_discBundlePolar_zero`: a section that vanishes on the
  image of the zero section under `Φ` vanishes along `Φ ∘ discBundlePolar Q k` at `r = 0`.
* `SymplecticGeometry.PowerBundle.smul_hadamardQuotient_discBundlePolar`: it is then `r` times its
  Hadamard quotient.
* `SymplecticGeometry.PowerBundle.contMDiffOn_hadamardQuotient_discBundlePolar`,
  `SymplecticGeometry.PowerBundle.contMDiffOn_hadamardQuotient_discBundlePolar_of_source_eq`: the
  Hadamard quotient is smooth where `Φ` is, and for a partial diffeomorphism with source
  `{‖v‖ < r₀}` on the set of the `(φ, r)` with `π k r² < 1` and `|r| < r₀`.

## References

* [E. Giroux, *Remarks on Donaldson's symplectic submanifolds*][Giroux2017], Section A.
-/

public section

noncomputable section

open Bundle Set TauCeti TauCeti.OrthonormalFrameBundle Real
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

namespace SymplecticGeometry

namespace PowerBundle

variable {EB HB B : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  {Q : B → Type*} [TopologicalSpace (TotalSpace Circle Q)] [∀ b, TopologicalSpace (Q b)]
  [FiberBundle Circle Q] [∀ b, MulAction Circleᵐᵒᵖ (Q b)] [PrincipalBundle Circle Q]
  [ContMDiffFiberBundle ∞ Circle Q IB (𝓡 1)] [FiniteDimensional ℝ EB] [IB.Boundaryless] {k : ℤ}

attribute [local instance] SymplecticGeometry.Bundle.contMDiffFiberBundle_circleFiber

/-- The point `r • φ 1` of the total space of `PowerBundle Q k` lies in the disc bundle of area
`1/k` exactly when `π k r² < 1`. -/
theorem homeomorph_sphereScale_mem_discBundleOpens
    (p : ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ) × ℝ) :
    ManifoldTotalSpace.homeomorph _ _ (Bundle.sphereScale p) ∈ discBundleOpens Q k ↔
      π * k * p.2 ^ 2 < 1 := by
  rw [homeomorph_mem_discBundleOpens, Bundle.norm_sphereScale, sq_abs]

variable (Q k) in
/-- The **polar map** into the disc bundle of area `1/k`: a unitary frame `φ` of a fibre of
`PowerBundle Q k` and `r : ℝ` go to the point `r • φ 1` of the disc bundle where `π k r² < 1`,
and to the point `0` of the fibre of `φ` elsewhere. -/
def discBundlePolar
    (p : ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ) × ℝ) :
    discBundleOpens Q k :=
  if h : π * k * p.2 ^ 2 < 1 then
    ⟨ManifoldTotalSpace.homeomorph _ _ (Bundle.sphereScale p),
      (homeomorph_sphereScale_mem_discBundleOpens p).2 h⟩
  else
    ⟨ManifoldTotalSpace.homeomorph _ _ (Bundle.sphereScale (p.1, 0)),
      (homeomorph_sphereScale_mem_discBundleOpens _).2 (by simp)⟩

theorem discBundlePolar_def
    (p : ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ) × ℝ) :
    discBundlePolar Q k p =
      if h : π * k * p.2 ^ 2 < 1 then
        ⟨ManifoldTotalSpace.homeomorph _ _ (Bundle.sphereScale p),
          (homeomorph_sphereScale_mem_discBundleOpens p).2 h⟩
      else
        ⟨ManifoldTotalSpace.homeomorph _ _ (Bundle.sphereScale (p.1, 0)),
          (homeomorph_sphereScale_mem_discBundleOpens _).2 (by simp)⟩ :=
  (rfl)

/-- Where `π k r² < 1`, the polar map is `(φ, r) ↦ r • φ 1`. -/
theorem val_discBundlePolar
    {p : ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ) × ℝ}
    (hp : π * k * p.2 ^ 2 < 1) :
    (discBundlePolar Q k p : ManifoldTotalSpace (PowerModel k) (PowerBundle Q k)) =
      ManifoldTotalSpace.homeomorph _ _ (Bundle.sphereScale p) := by
  simp only [discBundlePolar_def, hp, ↓reduceDIte]

variable (IB) in
/-- The polar map sends `(φ, 0)` to the point of the zero section over the base point of `φ`. -/
theorem discBundlePolar_zero
    (φ : ManifoldTotalSpace Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ)) :
    discBundlePolar Q k (φ, 0) =
      discBundleZeroSection IB Q k ((ManifoldTotalSpace.homeomorph _ _).symm φ).proj := by
  refine Subtype.ext ?_
  rw [val_discBundlePolar (by simp), val_discBundleZeroSection_apply,
    ManifoldTotalSpace.zeroSection_def, Bundle.zeroSection_def, Bundle.sphereScale_def, zero_smul]

omit [FiniteDimensional ℝ EB] [IB.Boundaryless] in
variable (IB Q k) in
/-- **The polar map is smooth** on the open set `{π k r² < 1}`. -/
theorem contMDiffOn_discBundlePolar :
    ContMDiffOn ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) (IB.prod 𝓘(ℝ, PowerModel k)) ∞
      (discBundlePolar Q k) {p | π * k * p.2 ^ 2 < 1} := by
  refine (TauCeti.ContMDiffOn.subtypeVal_comp_iff _ _ _).1 ?_
  refine (((ManifoldTotalSpace.contMDiff_homeomorph ∞ _ _ IB).comp
    (Bundle.contMDiff_sphereScale IB ∞)).contMDiffOn).congr fun p hp ↦ ?_
  exact val_discBundlePolar hp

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
  refine contMDiffOn_hadamardQuotient
    (hP.continuousOn.isOpen_inter_preimage (isOpen_lt (by fun_prop) continuous_const) hU) ?_
    fun φ _ ↦ apply_discBundlePolar_zero h0 φ
  exact hs.comp_contMDiffOn ((hΦ.comp (hP.mono inter_subset_left)) fun p hp ↦ hp.2)

/-- **The Hadamard quotient along a tube with source `{‖v‖ < r₀}`.** Let `Φ` be a partial
diffeomorphism from the disc bundle to `M` whose source is the set of the points `v` with
`‖v‖ < r₀`, as for the tube of `exists_partialDiffeomorph_discBundle_zeroSet`, and `s` a
`C^(n+1)` section of `V` that vanishes on the image under `Φ` of the zero section. Then the
Hadamard quotient of `p ↦ s (Φ (discBundlePolar Q k p))` is `C^n`, as a map into the total space
of `V`, on the open set of the `(φ, r)` with `π k r² < 1` and `|r| < r₀`. -/
theorem contMDiffOn_hadamardQuotient_discBundlePolar_of_source_eq
    {Ψ : PartialDiffeomorph (IB.prod 𝓘(ℝ, PowerModel k)) I (discBundleOpens Q k) M ∞} {r₀ : ℝ}
    (hΨ : Ψ.source = {x : discBundleOpens Q k |
      ‖((ManifoldTotalSpace.homeomorph (PowerModel k) (PowerBundle Q k)).symm x).snd‖ < r₀})
    (hs : ContMDiff I (I.prod 𝓘(ℝ, F)) (n + 1) fun x ↦ TotalSpace.mk' F x (s x))
    (h0 : ∀ b, s (Ψ (discBundleZeroSection IB Q k b)) = 0) :
    ContMDiffOn ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) (I.prod 𝓘(ℝ, F)) n
      (fun p ↦ TotalSpace.mk' F (Ψ (discBundlePolar Q k p))
        (hadamardQuotient (IB.prod (𝓡 1)) F (fun p ↦ Ψ (discBundlePolar Q k p))
          (fun p ↦ s (Ψ (discBundlePolar Q k p))) p))
      {p | π * k * p.2 ^ 2 < 1 ∧ |p.2| < r₀} := by
  have h := contMDiffOn_hadamardQuotient_discBundlePolar Ψ.open_source
    (Ψ.contMDiffOn.of_le (by exact_mod_cast le_top)) hs h0
  refine h.mono fun p ⟨hp, hr⟩ ↦ ⟨hp, ?_⟩
  rw [mem_preimage, hΨ, mem_ofPred_eq, val_discBundlePolar hp, Homeomorph.symm_apply_apply,
    Bundle.norm_sphereScale]
  exact hr

end PowerBundle

end SymplecticGeometry

end
