/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.Blowup.AlmostComplex
public import SymplecticGeometry.Geometry.Manifold.Complex.Blowup.Section
public import SymplecticGeometry.Geometry.Symplectic.Blowup.Normalized.Basic
public import SymplecticGeometry.Topology.Sets.Opens.Basic
public import TauCeti.Geometry.Manifold.RegularValue
import SymplecticGeometry.Geometry.Manifold.Complex.Integrable
import SymplecticGeometry.Geometry.Manifold.RegularValue.CriticalSet
import TauCeti.Geometry.Manifold.Projectivization.Map

/-!
# The pencil map on the blowup at one base point

Let `M` be a manifold charted on `ℂ²`, `B` a finite set of points of `M`, and
`π : B.complOpens → ℙ ℂ (Fin 2 → ℂ)` a map on the complement of `B`, such as a Lefschetz pencil
with base locus `B`. Let `c` be a blowup chart at `p₀`, and `g : GL (Fin 2) ℂ`, such that `π` is
`x ↦ g • [c x]` on the source of `c` off `p₀`. This is the form of a pencil near a base point
`p₀` normalized by `ψ₀`, with `c` the blowup chart of the normalization.

On the blowup `Blowup c` of `M` at `p₀`, the map `π` composed with the blowdown extends across
the exceptional divisor: on the part of the blowup that comes from the model, where `Blowup.lift c`
reads the point in `BlowupModel 1`, it is `g • pr`, for the projection `pr` of the model to
`ℙ ℂ (Fin 2 → ℂ)`, since `pr` is `mk ∘ blowdown` off the divisor (`BlowupModel.mk_blowdown`).
The base locus of the extension is the preimage of `B \ {p₀}` under the blowdown.

## Main definitions

* `SymplecticGeometry.Blowup.blowdownPreimage c B`: the preimage of `B.erase p₀` under the
  blowdown, a finite set of points of the blowup off the exceptional divisor.
* `SymplecticGeometry.Blowup.pencilMap c π g`: the map `Blowup c → ℙ ℂ (Fin 2 → ℂ)` that is
  `π ∘ blowdown` at the points off the exceptional divisor whose blowdown is not in `B`, and
  `g • pr ∘ lift c` elsewhere. Its restriction to the complement of `blowdownPreimage c B` is the
  pencil map of the blowup.

## Main results

* `SymplecticGeometry.Blowup.ofPunctured_mem_blowdownPreimage_iff`: the lift `ofPunctured c x`
  of a point lies in `blowdownPreimage c B` exactly when the point is in `B` and is not `p₀`.
* `SymplecticGeometry.Blowup.bijOn_blowdown_blowdownPreimage`,
  `SymplecticGeometry.Blowup.card_blowdownPreimage_add_one`: the blowdown maps
  `blowdownPreimage c B` bijectively onto `B.erase p₀`, so it has one point less than `B` when
  `p₀ ∈ B`.
* `SymplecticGeometry.Blowup.pencilMap_of_notMem`,
  `SymplecticGeometry.Blowup.pencilMap_of_mem_range_inr`: the two descriptions of the map, and
  `SymplecticGeometry.Blowup.pencilMap_eventuallyEq_smul_pr_comp_lift`: the second near each point,
  and `SymplecticGeometry.Blowup.pencilMap_eventuallyEq_comp_blowdown`: the first near each point
  off the divisor and off the preimage of `B`, and
  `SymplecticGeometry.Blowup.pencilMap_eventuallyEq_comp_of_eventuallyEq`: off the divisor, `π ∘ f`
  near each point, for any lift `f` of the blowdown to `B.complOpens`.
* `SymplecticGeometry.Blowup.contMDiff_pencilMap_restrict`: the map is smooth on the complement
  of `blowdownPreimage c B`, when `π` is smooth.
* `SymplecticGeometry.Blowup.isPseudoholomorphicAt_pencilMap`,
  `SymplecticGeometry.Blowup.isRegularPoint_pencilMap`: on the part of the blowup that comes from
  the model, the exceptional divisor included, the map is pseudoholomorphic from the almost complex
  blowup `Blowup.almostComplexStructure` of `J` to the complex structure of `ℙ ℂ (Fin 2 → ℂ)`,
  and every point there is a regular point.
* `SymplecticGeometry.Blowup.isRegularPoint_pencilMap_iff`: off the exceptional divisor and the
  preimage of `B`, a point is a regular point of the map exactly when its blowdown is one of `π`.
* `SymplecticGeometry.IsNormalizedAt.pencil_eq_smul_mk_blowupChart`: for a normalization `ψ₀`
  along which `π` is `g • [w]`, the pencil is `g • [c x]` in the blowup chart `c` of `ψ₀`, which
  is the hypothesis of the results above.

## References

* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed.][McDuffSalamon2017],
  §7.1 and the sketch of proof after Theorem 7.4.12.
* [S. K. Donaldson, *Lefschetz pencils on symplectic manifolds*][Donaldson1999].
-/

public section

noncomputable section

open Set Function Topology Metric Projectivization
open scoped Manifold ContDiff LinearAlgebra.Projectivization TauCeti.ComplexManifold

namespace SymplecticGeometry

open TauCeti TauCeti.SmoothAlmostComplexStructure GluedAlong

namespace Blowup

variable {M : Type} [TopologicalSpace M] [ChartedSpace (Fin 2 → ℂ) M] {p₀ : M}
  (c : BlowupChart (n := 1) M p₀)

/-! ### The base locus on the blowup -/

open Classical in
/-- The preimage under the blowdown of `B \ {p₀}`: the points of the blowup off the exceptional
divisor whose blowdown is in `B`. It is finite, since the blowdown is injective off the
divisor. -/
def blowdownPreimage (B : Finset M) : Finset (Blowup c) :=
  (B.erase p₀).preimage (blowdown c) ((injOn_blowdown c).mono fun _ hx ↦ by
    rw [mem_compl_iff, ← blowdown_eq_center_iff]
    exact (Finset.mem_erase.1 hx).1)

variable {c}

/-- A point is in `blowdownPreimage c B` exactly when its blowdown is a point of `B` other than the
centre. -/
@[simp]
theorem mem_blowdownPreimage {B : Finset M} {x : Blowup c} :
    x ∈ blowdownPreimage c B ↔ blowdown c x ∈ B ∧ blowdown c x ≠ p₀ := by
  classical
  exact Finset.mem_preimage.trans (Finset.mem_erase.trans and_comm)

/-- The lift `ofPunctured c x` of `x` lies on the base locus `blowdownPreimage c B` of the blowup
exactly when `x ∈ B` and `x` is not the centre. -/
theorem ofPunctured_mem_blowdownPreimage_iff {B : Finset M} {x : M} :
    ofPunctured c x ∈ blowdownPreimage c B ↔ x ∈ B ∧ x ≠ p₀ := by
  simp [mem_blowdownPreimage]

/-- The points of `blowdownPreimage c B` are off the exceptional divisor. -/
theorem notMem_exceptionalDivisor_of_mem_blowdownPreimage {B : Finset M} {x : Blowup c}
    (hx : x ∈ blowdownPreimage c B) : x ∉ exceptionalDivisor c := by
  rw [← blowdown_eq_center_iff]
  exact (mem_blowdownPreimage.1 hx).2

/-- The set `blowdownPreimage c B` does not meet the exceptional divisor. -/
theorem disjoint_blowdownPreimage_exceptionalDivisor (B : Finset M) :
    Disjoint (blowdownPreimage c B : Set (Blowup c)) (exceptionalDivisor c) :=
  Set.disjoint_left.2 fun _ hx ↦ notMem_exceptionalDivisor_of_mem_blowdownPreimage hx

/-- The blowdown maps `blowdownPreimage c B` bijectively onto `B \ {p₀}`. -/
theorem bijOn_blowdown_blowdownPreimage [DecidableEq M] (B : Finset M) :
    BijOn (blowdown c) (blowdownPreimage c B) (B.erase p₀ : Set M) := by
  refine ⟨fun x hx ↦ ?_, (injOn_blowdown c).mono fun x hx ↦
    notMem_exceptionalDivisor_of_mem_blowdownPreimage hx, fun y hy ↦ ?_⟩
  · obtain ⟨h₁, h₂⟩ := mem_blowdownPreimage.1 hx
    exact Finset.mem_erase.2 ⟨h₂, h₁⟩
  · obtain ⟨h₁, h₂⟩ := Finset.mem_erase.1 hy
    exact ⟨ofPunctured c y, ofPunctured_mem_blowdownPreimage_iff.2 ⟨h₂, h₁⟩,
      blowdown_ofPunctured c y⟩

/-- The set `blowdownPreimage c B` has as many points as `B \ {p₀}`. -/
theorem card_blowdownPreimage [DecidableEq M] (B : Finset M) :
    (blowdownPreimage c B).card = (B.erase p₀).card := by
  have h := bijOn_blowdown_blowdownPreimage (c := c) B
  exact Finset.card_nbij _ (fun _ ha ↦ h.mapsTo ha) h.injOn (by simpa using h.surjOn)

/-- When the centre is a point of `B`, the preimage of `B \ {p₀}` has one point less than `B`. -/
theorem card_blowdownPreimage_add_one {B : Finset M} (h : p₀ ∈ B) :
    (blowdownPreimage c B).card + 1 = B.card := by
  classical
  rw [card_blowdownPreimage, Finset.card_erase_add_one h]

/-! ### The pencil map -/

variable [T1Space M] {B : Finset M}

variable (c) in
open Classical in
/-- The pencil map on the blowup: `π ∘ blowdown` at the points `x` off the exceptional divisor
whose blowdown is not in `B`, and `g • pr (lift c x)` at the other points. Only its values off
`blowdownPreimage c B` matter; there it is described by `pencilMap_of_notMem` and
`pencilMap_of_mem_range_inr`. -/
def pencilMap (π : B.complOpens → ℙ ℂ (Fin 2 → ℂ)) (g : GL (Fin 2) ℂ) (x : Blowup c) :
    ℙ ℂ (Fin 2 → ℂ) :=
  if h : x ∉ exceptionalDivisor c ∧ blowdown c x ∉ B then
    π ⟨blowdown c x, Finset.mem_complOpens.2 h.2⟩
  else g • (lift c x).pr

variable (c) in
open Classical in
/-- The pencil map of the blowup is `π ∘ blowdown` where the point is off the exceptional divisor
and its blowdown is not in `B`, and `g • pr ∘ lift c` elsewhere. -/
theorem pencilMap_def (π : B.complOpens → ℙ ℂ (Fin 2 → ℂ)) (g : GL (Fin 2) ℂ) (x : Blowup c) :
    pencilMap c π g x =
      if h : x ∉ exceptionalDivisor c ∧ blowdown c x ∉ B then
        π ⟨blowdown c x, Finset.mem_complOpens.2 h.2⟩
      else g • (lift c x).pr :=
  (rfl)

variable {π : B.complOpens → ℙ ℂ (Fin 2 → ℂ)} {g : GL (Fin 2) ℂ}

/-- Off the exceptional divisor, the pencil map of the blowup is `π ∘ blowdown`. -/
theorem pencilMap_of_notMem {x : Blowup c} (hx : x ∉ exceptionalDivisor c)
    (hB : blowdown c x ∈ B.complOpens) :
    pencilMap c π g x = π ⟨blowdown c x, hB⟩ := by
  simp [pencilMap_def, hx, Finset.mem_complOpens.1 hB]

/-- Off the exceptional divisor, the blowdown of a point is in the complement of `B` exactly when
the point is not in `blowdownPreimage c B`. -/
theorem blowdown_mem_complOpens_iff {x : Blowup c} (hD : x ∉ exceptionalDivisor c) :
    blowdown c x ∈ B.complOpens ↔ x ∉ blowdownPreimage c B := by
  rw [Finset.mem_complOpens, mem_blowdownPreimage, Ne, blowdown_eq_center_iff]
  tauto

/-- The points off the exceptional divisor whose blowdown is not in `B` form an open set. -/
theorem isOpen_compl_exceptionalDivisor_inter_preimage :
    IsOpen ((exceptionalDivisor c)ᶜ ∩ blowdown c ⁻¹' (B.complOpens : Set M)) :=
  (isClosed_exceptionalDivisor c).isOpen_compl.inter
    (B.complOpens.isOpen.preimage (blowdown c).continuous)

/-- Near a point off the exceptional divisor whose blowdown is not in `B`, the pencil map of the
blowup is `π ∘ f`, for every map `f` to `B.complOpens` that agrees with the blowdown near the
point. -/
theorem pencilMap_eventuallyEq_comp {x : Blowup c} (hD : x ∉ exceptionalDivisor c)
    (hB : blowdown c x ∈ B.complOpens) {f : Blowup c → B.complOpens}
    (hf : Subtype.val ∘ f =ᶠ[𝓝 x] blowdown c) :
    pencilMap c π g =ᶠ[𝓝 x] π ∘ f := by
  filter_upwards [isOpen_compl_exceptionalDivisor_inter_preimage.mem_nhds ⟨hD, hB⟩, hf]
    with y hy hfy
  rw [pencilMap_of_notMem hy.1 hy.2, comp_apply]
  exact congrArg π (Subtype.ext hfy.symm)

/-- On the exceptional divisor, the pencil map of the blowup is `g • pr ∘ lift c`. -/
theorem pencilMap_of_mem_exceptionalDivisor {x : Blowup c} (hx : x ∈ exceptionalDivisor c) :
    pencilMap c π g x = g • (lift c x).pr := by
  simp [pencilMap_def, hx]

/-- The pencil map of the blowup sends the point of the exceptional divisor over the line `ℓ` to
`g • ℓ`. -/
@[simp]
theorem pencilMap_ofDirection (ℓ : ℙ ℂ (Fin 2 → ℂ)) :
    pencilMap c π g (ofDirection c ℓ) = g • ℓ := by
  rw [pencilMap_of_mem_exceptionalDivisor (ofDirection_mem_exceptionalDivisor c ℓ),
    lift_ofDirection, BlowupModel.pr_zeroSection]

/-- **The pencil map near the exceptional divisor.** If `π` is `x ↦ g • [c x]` on the source of
`c` off `p₀`, then the pencil map of the blowup is `g • pr ∘ lift c` on the part of the blowup
that comes from the model, the exceptional divisor included. -/
theorem pencilMap_of_mem_range_inr
    (hπ : ∀ x : B.complOpens, (x : M) ∈ c.source → ∀ hx : c x ≠ 0, π x = g • mk ℂ (c x) hx)
    {x : Blowup c} (hx : x ∈ range (inr (gluingHomeomorph c))) :
    pencilMap c π g x = g • (lift c x).pr := by
  by_cases h : x ∉ exceptionalDivisor c ∧ blowdown c x ∉ B
  · obtain ⟨y, rfl⟩ := hx
    have hy : (y : BlowupModel 1).blowdown ≠ 0 := by
      simpa only [inr_mem_exceptionalDivisor_iff] using h.1
    have hcy : c (blowdown c (inr (gluingHomeomorph c) y)) = (y : BlowupModel 1).blowdown := by
      rw [blowdown_inr, c.right_inv ((mem_modelOpens c).1 y.property)]
    rw [pencilMap_def, dite_eq_left h, hπ _ (blowdown_mem_source c ⟨y, rfl⟩) (hcy ▸ hy), lift_inr,
      ← BlowupModel.mk_blowdown hy]
    congr 1
    exact mk_eq_mk_iff' ℂ _ _ _ _ |>.2 ⟨1, by rw [one_smul]; exact hcy.symm⟩
  · rw [pencilMap_def, dite_eq_right h]

/-- On the part of the blowup that comes from the model, the pencil map of the blowup is
`g • pr ∘ lift c` near each point. -/
theorem pencilMap_eventuallyEq_smul_pr_comp_lift
    (hπ : ∀ x : B.complOpens, (x : M) ∈ c.source → ∀ hx : c x ≠ 0, π x = g • mk ℂ (c x) hx)
    {x : Blowup c} (hx : x ∈ range (inr (gluingHomeomorph c))) :
    pencilMap c π g =ᶠ[𝓝 x] (fun p : BlowupModel 1 ↦ g • p.pr) ∘ lift c := by
  filter_upwards [(isOpen_range_inr _).mem_nhds hx] with y hy
  exact pencilMap_of_mem_range_inr hπ hy

/-- Off the exceptional divisor and off the preimage of `B`, the pencil map of the blowup agrees
near each point with `G ∘ blowdown`, for any map `G` on `M` that extends `π`. -/
theorem pencilMap_eventuallyEq_comp_blowdown {G : M → ℙ ℂ (Fin 2 → ℂ)}
    (hG : ∀ y : B.complOpens, G y = π y) {x : Blowup c} (hx : x ∉ exceptionalDivisor c)
    (hB : blowdown c x ∉ B) :
    pencilMap c π g =ᶠ[𝓝 x] G ∘ blowdown c := by
  have hopen : IsOpen ((exceptionalDivisor c)ᶜ ∩ blowdown c ⁻¹' (B : Set M)ᶜ) :=
    (isClosed_exceptionalDivisor c).isOpen_compl.inter
      (B.finite_toSet.isClosed.isOpen_compl.preimage (blowdown c).continuous)
  filter_upwards [hopen.mem_nhds ⟨hx, hB⟩] with y hy
  have hy2 : blowdown c y ∈ B.complOpens := Finset.mem_complOpens.2 hy.2
  rw [pencilMap_of_notMem hy.1 hy2, comp_apply]
  exact (hG ⟨_, hy2⟩).symm

/-- Off the exceptional divisor, the pencil map of the blowup agrees near `x` with `π ∘ f`, for
any map `f` to `B.complOpens` that agrees near `x` with the blowdown. -/
theorem pencilMap_eventuallyEq_comp_of_eventuallyEq {f : Blowup c → B.complOpens}
    {x : Blowup c} (hx : x ∉ exceptionalDivisor c) (hf : Subtype.val ∘ f =ᶠ[𝓝 x] blowdown c) :
    pencilMap c π g =ᶠ[𝓝 x] π ∘ f := by
  filter_upwards [(isClosed_exceptionalDivisor c).isOpen_compl.mem_nhds hx, hf] with y hy hfy
  rw [comp_apply] at hfy
  rw [pencilMap_of_notMem hy (hfy ▸ (f y).property), comp_apply]
  exact congrArg π (Subtype.ext hfy.symm)

/-! ### Smoothness, holomorphy and regularity -/

variable [IsManifold 𝓘(ℝ, Fin 2 → ℂ) ∞ M]
  [Fact (c.toOpenPartialHomeomorph ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin 2 → ℂ) ∞ M)]

/-- **Smoothness of the pencil map of the blowup.** If `π` is smooth and is `x ↦ g • [c x]` on the
source of `c` off `p₀`, then the pencil map of the blowup is smooth at every point off
`blowdownPreimage c B`. -/
theorem contMDiffAt_pencilMap
    (hπs : ContMDiff 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, Fin 1 → ℂ) ∞ π)
    (hπ : ∀ x : B.complOpens, (x : M) ∈ c.source → ∀ hx : c x ≠ 0, π x = g • mk ℂ (c x) hx)
    {x : Blowup c} (hx : x ∉ blowdownPreimage c B) :
    ContMDiffAt 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, Fin 1 → ℂ) ∞ (pencilMap c π g) x := by
  by_cases hr : x ∈ range (inr (gluingHomeomorph c))
  · -- The action of `g` composed with `pr` is holomorphic, so smooth for the real structures.
    have hpr : ContMDiff 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, Fin 1 → ℂ) ∞ (fun p : BlowupModel 1 ↦ g • p.pr) :=
      ((contMDiff_const_smul (I := 𝓘(ℂ, Fin 1 → ℂ)) (n := ∞) g).comp
        (BlowupModel.contMDiff_pr ∞)).restrictScalars' ℝ
    exact (hpr.contMDiffAt.comp x
      (isLocalDiffeomorphAt_lift c hr).contMDiffAt).congr_of_eventuallyEq
        (pencilMap_eventuallyEq_smul_pr_comp_lift hπ hr)
  -- Off the range of `inr`, the point is off the divisor, and its blowdown is not in `B`.
  have hD : x ∉ exceptionalDivisor c := fun h ↦ hr (by
    obtain ⟨y, -, rfl⟩ := (mem_exceptionalDivisor_iff c).1 h
    exact mem_range_self y)
  have hB : blowdown c x ∉ B := fun h ↦ hx (mem_blowdownPreimage.2
    ⟨h, by rwa [Ne, blowdown_eq_center_iff]⟩)
  -- An extension of `π` to `M`, smooth at the blowdown of `x`.
  have hπ' := (hπs ⟨blowdown c x, Finset.mem_complOpens.2 hB⟩).extend_subtypeVal
    (fun _ ↦ g • (lift c x).pr)
  exact (hπ'.comp x (contMDiff_blowdown_real c).contMDiffAt).congr_of_eventuallyEq
    (pencilMap_eventuallyEq_comp_blowdown (Subtype.val_injective.extend_apply π _) hD hB)

/-- **The pencil map of the blowup is smooth** on the complement of its base locus
`blowdownPreimage c B`, if `π` is smooth and is `x ↦ g • [c x]` on the source of `c` off `p₀`. -/
theorem contMDiff_pencilMap_restrict [T2Space M]
    (hπs : ContMDiff 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, Fin 1 → ℂ) ∞ π)
    (hπ : ∀ x : B.complOpens, (x : M) ∈ c.source → ∀ hx : c x ≠ 0, π x = g • mk ℂ (c x) hx) :
    ContMDiff 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, Fin 1 → ℂ) ∞
      (fun x : (blowdownPreimage c B).complOpens ↦ pencilMap c π g x) := fun x ↦
  contMDiffAt_subtype_iff.2 (contMDiffAt_pencilMap hπs hπ (Finset.mem_complOpens.1 x.property))

/-- **Holomorphy near the exceptional divisor.** If `π` is `x ↦ g • [c x]` on the source of `c`
off `p₀`, the pencil map of the blowup is pseudoholomorphic, from the almost complex blowup of
`J` to the complex structure of `ℙ ℂ (Fin 2 → ℂ)`, at each point of the part of the blowup that
comes from the model, the exceptional divisor included. -/
theorem isPseudoholomorphicAt_pencilMap (J : SmoothAlmostComplexStructure 𝓘(ℝ, Fin 2 → ℂ) M)
    (hJ : IsPseudoholomorphicOn J (ofComplexManifold (Fin 2 → ℂ) (Fin 2 → ℂ)) c c.source)
    (hπ : ∀ x : B.complOpens, (x : M) ∈ c.source → ∀ hx : c x ≠ 0, π x = g • mk ℂ (c x) hx)
    {x : Blowup c} (hx : x ∈ range (inr (gluingHomeomorph c))) :
    IsPseudoholomorphicAt (almostComplexStructure c J hJ)
      (ofComplexManifold (Fin 1 → ℂ) (ℙ ℂ (Fin 2 → ℂ))) (pencilMap c π g) x := by
  have hg := isPseudoholomorphic_iff.1
    (isPseudoholomorphic_const_smul (E := Fin 1 → ℂ)
      (M := ℙ ℂ (Fin 2 → ℂ)) g) ((lift c x).pr)
  have hpr := isPseudoholomorphic_iff.1 BlowupModel.isPseudoholomorphic_ofComplexManifold_pr
    (lift c x)
  exact ((hg.comp hpr).comp (isPseudoholomorphicAt_lift c J hJ hx)).congr_of_eventuallyEq
    (pencilMap_eventuallyEq_smul_pr_comp_lift hπ hx)

/-- **No critical point near the exceptional divisor.** If `π` is `x ↦ g • [c x]` on the source of
`c` off `p₀`, every point of the part of the blowup that comes from the model, the exceptional
divisor included, is a regular point of the pencil map of the blowup. -/
theorem isRegularPoint_pencilMap
    (hπ : ∀ x : B.complOpens, (x : M) ∈ c.source → ∀ hx : c x ≠ 0, π x = g • mk ℂ (c x) hx)
    {x : Blowup c} (hx : x ∈ range (inr (gluingHomeomorph c))) :
    IsRegularPoint 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, Fin 1 → ℂ) (pencilMap c π g) x := by
  -- The action of `g` is a biholomorphism of `ℙ ℂ (Fin 2 → ℂ)`, so it keeps regular points.
  have h := ((Diffeomorph.constSmul 𝓘(ℂ, Fin 1 → ℂ) ∞ g).comp_isRegularPoint_iff_restrictScalars'
    (𝕜 := ℝ) (by simp)).2 ((BlowupModel.isRegularPoint_pr_real _).comp
      ((isLocalDiffeomorphAt_lift c hx).isRegularPoint (by simp)))
  rw [Diffeomorph.coe_constSmul] at h
  exact h.congr_of_eventuallyEq (pencilMap_eventuallyEq_smul_pr_comp_lift hπ hx)

/-- Off the exceptional divisor and off the preimage of `B`, a point is a regular point of the
pencil map of the blowup exactly when its blowdown is a regular point of `π`. -/
theorem isRegularPoint_pencilMap_iff {x : Blowup c} (hx : x ∉ exceptionalDivisor c)
    (hB : blowdown c x ∈ B.complOpens) :
    IsRegularPoint 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, Fin 1 → ℂ) (pencilMap c π g) x ↔
      IsRegularPoint 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, Fin 1 → ℂ) π ⟨blowdown c x, hB⟩ := by
  obtain ⟨f, hfd, hf⟩ :=
    (isLocalDiffeomorphAt_blowdown_real c hx).exists_subtypeVal_comp_eventuallyEq hB
  have hfx : f x = ⟨blowdown c x, hB⟩ := Subtype.ext hf.eq_of_nhds
  have hh := pencilMap_eventuallyEq_comp_of_eventuallyEq (π := π) (g := g) hx hf
  rw [← hfx, ← hfd.isRegularPoint_comp_iff (by simp)]
  exact ⟨fun h ↦ h.congr_of_eventuallyEq hh.symm, fun h ↦ h.congr_of_eventuallyEq hh⟩

end Blowup

/-! ### The hypothesis for a normalization -/

namespace IsNormalizedAt

variable {M : Type} [TopologicalSpace M] [ChartedSpace (Fin 2 → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin 2 → ℂ) ∞ M] [T1Space M]
  {σ : SmoothTwoForm 𝓘(ℝ, Fin 2 → ℂ) M} {J : SmoothAlmostComplexStructure 𝓘(ℝ, Fin 2 → ℂ) M}
  {b : M} {δ : ℝ} {ψ₀ : StdSpace (Fin 2) → M} {B : Finset M}
  {π : B.complOpens → ℙ ℂ (Fin 2 → ℂ)} {g : GL (Fin 2) ℂ}

/-- If, on the punctured ball of a normalization `ψ₀`, the map `π` is `g • [w]` at `ψ₀ z`, with
`w` the point `z` read in `Fin 2 → ℂ`, then `π` is `x ↦ g • [c x]` on the source of the blowup
chart `c` of `ψ₀`, off the centre. -/
theorem pencil_eq_smul_mk_blowupChart (hN : IsNormalizedAt σ J b δ ψ₀)
    (hB : ∀ z ∈ ball (0 : StdSpace (Fin 2)) δ, z ≠ 0 → ψ₀ z ∉ B)
    (hπ : ∀ z (hz : z ∈ ball (0 : StdSpace (Fin 2)) δ) (h0 : z ≠ 0),
      π ⟨ψ₀ z, Finset.mem_complOpens.2 (hB z hz h0)⟩ =
        g • mk ℂ ((complexToRealEuclidean (Fin 2)).symm z)
          ((LinearEquiv.map_ne_zero_iff _).2 h0))
    (x : B.complOpens) (hx : (x : M) ∈ hN.blowupChart.source) (hx0 : hN.blowupChart x ≠ 0) :
    π x = g • mk ℂ (hN.blowupChart x) hx0 := by
  obtain ⟨x, hxB⟩ := x
  rw [blowupChart_source] at hx
  obtain ⟨z, hz, rfl⟩ := hx
  have hcz := hN.blowupChart_apply_of_mem_ball hz
  have h0 : z ≠ 0 := by
    rintro rfl
    exact hx0 (by simpa using hcz)
  simp only [hcz]
  exact hπ z hz h0

end IsNormalizedAt

end SymplecticGeometry

end
