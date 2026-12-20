/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import TauCeti.Geometry.Manifold.ContMDiff.MFDeriv
import TauCeti.Topology.FiberBundle.Prod
import SymplecticGeometry.Topology.VectorBundle.Section

/-!
# Smoothness of derivatives of smooth maps

## The derivative in the first factor of a jointly smooth function

For a function `g : E → P → F`, with `E` and `F` normed spaces and `P` a manifold, that is
jointly `C^m` near a point of `E × P`, the derivative in the first variable,
`(x, p) ↦ fderiv 𝕜 (g · p) x`, is jointly `C^n` when `n + 1 ≤ m`.

## Pushing a vector field forward along a section

Let `q : N → M` be `C^n` and let `σ : M → N` be a section of `q` near a point, `q (σ z) = z`.
A vector field `X` on `N` then gives the vector field `z ↦ dq_{σ z} (X (σ z))` on `M`. It is
`C^m`, `m + 1 ≤ n`, wherever `z ↦ (σ z, X (σ z))` is `C^m` as a map into the tangent bundle of
`N`: it is that map followed by the tangent map of `q`, once the base point `q (σ z)` of the
image vector is replaced by `z`. More generally, the base point may be any map `f` with
`q ∘ σ = f`.

## The derivative of a `C¹` map together with a field along it

Let `f : P → N` be `C¹` at a point `x₀` and let `w` be a field of tangent vectors of `N` along
`f`, continuous at `x₀` as a map into the tangent bundle. Then the linear maps
`(v, t) ↦ df_x v + t • w x`, from `T_x P × 𝕜` to `T_{f x} N`, form a map of total spaces that is
continuous over `x₀`, and so over any open set on which these hypotheses hold.

## The differential of a family in a fixed tangent chart

For a family `f : P → N → M` that is jointly `C¹` and a continuous `g : P → N`, the differential
`x ↦ mfderiv I I' (f x) (g x)` read in the tangent coordinates at fixed base points is continuous,
for any source base point whose chart contains `g x₀`, not only `g x₀` itself.

## Main results

* `ContMDiffAt.fderiv_left`: the counterpart, for the first factor, of Tau Ceti's
  `ContMDiffAt.fderiv_right`, which differentiates in the second factor of `P × E`.
* `ContMDiffWithinAt.contMDiffWithinAt_mk_mfderiv`, `ContMDiffAt.contMDiffAt_mk_mfderiv`: if `q`
  is `C^n` at `σ p`, `p ↦ (σ p, v p)` is `C^m` at `p`, within a set or not, and `q ∘ σ = f` near
  `p`, then `p ↦ (f p, dq_{σ p} (v p))` is `C^m` at `p`, within the same set.
* `ContMDiffAt.contMDiffAt_mfderiv_section`, `ContMDiffOn.contMDiffOn_mfderiv_section`,
  `ContMDiff.contMDiff_mfderiv_section`: the vector field `z ↦ dq_{σ z} (X (σ z))` is `C^m`.
* `ContMDiffAt.continuousAt_totalSpaceMk_mfderiv_coprod_toSpanSingleton`,
  `ContMDiffOn.continuousOn_totalSpaceMk_mfderiv_coprod_toSpanSingleton`: the map
  `(x, (v, t)) ↦ (f x, df_x v + t • w x)` from the product of the tangent bundle of `P` with the
  trivial line bundle to the tangent bundle of `N` is continuous over a point `x₀`, if `f` is
  `C¹` at `x₀` and `x ↦ (f x, w x)` is continuous at `x₀`, and over an open set `W` on which
  both hold.
* `ContMDiffWithinAt.continuousWithinAt_inCoordinates_mfderiv`: the differential of a jointly
  `C¹` family, read in the tangent coordinates at a base point `p` of the source and at
  `f x₀ (g x₀)`, is continuous within a set at `x₀` when the chart at `p` contains `g x₀`.

The proof of `ContMDiffAt.fderiv_left` swaps the two factors and applies
`ContMDiffAt.fderiv_right`, as the proof of Tau Ceti's `ContMDiffAt.deriv_uncurry` does for a
scalar parameter. The push-forward lemmas apply Tau Ceti's
`ContMDiffWithinAt.mfderiv_apply_sectionAlong` and then change the base point of the image.
The continuity of `(v, t) ↦ df_x v + t • w x` adds Mathlib's tangent map of `f`, read on the
first component of the product bundle, to `t • w x`, read on the second, by Tau Ceti's
`ContinuousAt.add_totalSpace`. The continuity of the differential in a fixed tangent chart applies
Mathlib's `ContMDiffWithinAt.mfderivWithin`, which reads it in the tangent coordinates at `g x₀`,
and composes with the tangent coordinate change from `p` to `g x₀`, continuous by Mathlib's
`continuousOn_tangentCoordChange`.
-/

public section

open Bundle Filter
open scoped ContDiff Manifold Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners 𝕜 G H}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H P] [IsManifold J 1 P]
  {g : E → P → F} {m n : ℕ∞ω} {z : E × P}

/-- The derivative in the first, vector-space, variable of a function on `E × P` that is jointly
`C^m` at a point is jointly `C^n` there when `n + 1 ≤ m`. No finite-dimensionality or
completeness is required. -/
theorem ContMDiffAt.fderiv_left
    (hg : ContMDiffAt (𝓘(𝕜, E).prod J) 𝓘(𝕜, F) m (Function.uncurry g) z)
    (hnm : n + 1 ≤ m) :
    ContMDiffAt (𝓘(𝕜, E).prod J) 𝓘(𝕜, E →L[𝕜] F) n
      (fun q : E × P ↦ fderiv 𝕜 (fun x ↦ g x q.2) q.1) z := by
  have hswap : ContMDiffAt (J.prod 𝓘(𝕜, E)) 𝓘(𝕜, F) m
      (Function.uncurry fun (p : P) (x : E) ↦ g x p) (z.2, z.1) :=
    hg.comp (z.2, z.1) (contMDiffAt_snd.prodMk contMDiffAt_fst)
  exact (hswap.fderiv_right hnm).comp z (contMDiffAt_snd.prodMk contMDiffAt_fst)

section Pushforward

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {I : ModelWithCorners 𝕜 E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I 1 N]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
  {H'' : Type*} [TopologicalSpace H''] {I' : ModelWithCorners 𝕜 F' H''}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H'' M] [IsManifold I' 1 M]
  {q : N → M}

omit [IsManifold J 1 P] in
/-- Let `q : N → M` be `C^n` at `σ p`, with `m + 1 ≤ n`, and let `p ↦ (σ p, v p)` be a map into
the tangent bundle of `N` that is `C^m` within `s` at `p`. If `q (σ p') = f p'` for `p'` near `p`
in `insert p s`, then `p ↦ (f p, dq_{σ p} (v p))` is a map into the tangent bundle of `M` that is
`C^m` within `s` at `p`. -/
theorem ContMDiffWithinAt.contMDiffWithinAt_mk_mfderiv {f : P → M} {σ : P → N}
    {v : Π p : P, TangentSpace I (σ p)} {s : Set P} {p : P}
    (hv : ContMDiffWithinAt J I.tangent m (fun p ↦ (⟨σ p, v p⟩ : TangentBundle I N)) s p)
    (hq : ContMDiffAt I I' n q (σ p)) (hmn : m + 1 ≤ n)
    (hqσ : ∀ᶠ p' in 𝓝[insert p s] p, q (σ p') = f p') :
    ContMDiffWithinAt J I'.tangent m
      (fun p ↦ (⟨f p, mfderiv I I' q (σ p) (v p)⟩ : TangentBundle I' M)) s p :=
  (hv.mfderiv_apply_sectionAlong hq hmn).congr_of_eventuallyEq
    ((hqσ.filter_mono (nhdsWithin_mono _ (Set.subset_insert _ _))).mono fun _ h ↦
      TotalSpace.mk_cast h _)
    (TotalSpace.mk_cast (hqσ.self_of_nhdsWithin (Set.mem_insert _ _)) _)

omit [IsManifold J 1 P] in
/-- Let `q : N → M` be `C^n` at `σ p`, with `m + 1 ≤ n`, and let `p ↦ (σ p, v p)` be a map into
the tangent bundle of `N` that is `C^m` at `p`. If `q (σ p') = f p'` for `p'` near `p`, then
`p ↦ (f p, dq_{σ p} (v p))` is a map into the tangent bundle of `M` that is `C^m` at `p`. -/
theorem ContMDiffAt.contMDiffAt_mk_mfderiv {f : P → M} {σ : P → N}
    {v : Π p : P, TangentSpace I (σ p)} {p : P} (hq : ContMDiffAt I I' n q (σ p))
    (hmn : m + 1 ≤ n)
    (hv : ContMDiffAt J I.tangent m (fun p ↦ (⟨σ p, v p⟩ : TangentBundle I N)) p)
    (hqσ : ∀ᶠ p' in 𝓝 p, q (σ p') = f p') :
    ContMDiffAt J I'.tangent m
      (fun p ↦ (⟨f p, mfderiv I I' q (σ p) (v p)⟩ : TangentBundle I' M)) p :=
  (hv.contMDiffWithinAt.contMDiffWithinAt_mk_mfderiv hq hmn
    (hqσ.filter_mono nhdsWithin_le_nhds)).contMDiffAt univ_mem

/-- Let `q : N → M` be `C^n` at `σ y`, with `m + 1 ≤ n`, let `σ` be a section of `q` near `y`, and
let `X` be a vector field on `N` such that `z ↦ (σ z, X (σ z))` is `C^m` at `y`. Then the vector
field `z ↦ dq_{σ z} (X (σ z))` on `M` is `C^m` at `y`. -/
theorem ContMDiffAt.contMDiffAt_mfderiv_section {σ : M → N} {X : Π x : N, TangentSpace I x}
    {y : M} (hq : ContMDiffAt I I' n q (σ y)) (hmn : m + 1 ≤ n)
    (hX : ContMDiffAt I' I.tangent m (fun z ↦ (⟨σ z, X (σ z)⟩ : TangentBundle I N)) y)
    (hqσ : ∀ᶠ z in 𝓝 y, q (σ z) = z) :
    ContMDiffAt I' I'.tangent m
      (fun z ↦ (⟨z, mfderiv I I' q (σ z) (X (σ z))⟩ : TangentBundle I' M)) y :=
  hq.contMDiffAt_mk_mfderiv hmn hX hqσ

/-- Let `σ` be a section over `s` of a map `q : N → M` that is `C^n` at each point `σ z` with
`z ∈ s`, where `m + 1 ≤ n`, and let `X` be a vector field on `N` such that `z ↦ (σ z, X (σ z))`
is `C^m` on `s`. Then the vector field `z ↦ dq_{σ z} (X (σ z))` on `M` is `C^m` on `s`. -/
theorem ContMDiffOn.contMDiffOn_mfderiv_section {σ : M → N} {X : Π x : N, TangentSpace I x}
    {s : Set M}
    (hX : ContMDiffOn I' I.tangent m (fun z ↦ (⟨σ z, X (σ z)⟩ : TangentBundle I N)) s)
    (hq : ∀ z ∈ s, ContMDiffAt I I' n q (σ z)) (hmn : m + 1 ≤ n)
    (hqσ : ∀ z ∈ s, q (σ z) = z) :
    ContMDiffOn I' I'.tangent m
      (fun z ↦ (⟨z, mfderiv I I' q (σ z) (X (σ z))⟩ : TangentBundle I' M)) s := fun y hy ↦
  (hX y hy).contMDiffWithinAt_mk_mfderiv (hq y hy) hmn <|
    eventually_nhdsWithin_of_forall fun z hz ↦ hqσ z (Set.insert_eq_of_mem hy ▸ hz)

/-- Let `q : N → M` be `C^n`, with `m + 1 ≤ n`, let `σ` be a section of `q`, and let `X` be a
vector field on `N` such that `z ↦ (σ z, X (σ z))` is `C^m`. Then the vector field
`z ↦ dq_{σ z} (X (σ z))` on `M` is `C^m`. -/
theorem ContMDiff.contMDiff_mfderiv_section {σ : M → N} {X : Π x : N, TangentSpace I x}
    (hq : ContMDiff I I' n q) (hmn : m + 1 ≤ n)
    (hX : ContMDiff I' I.tangent m (fun z ↦ (⟨σ z, X (σ z)⟩ : TangentBundle I N)))
    (hqσ : ∀ z, q (σ z) = z) :
    ContMDiff I' I'.tangent m
      (fun z ↦ (⟨z, mfderiv I I' q (σ z) (X (σ z))⟩ : TangentBundle I' M)) := fun y ↦
  hq.contMDiffAt.contMDiffAt_mfderiv_section hmn (hX y) (.of_forall hqσ)

end Pushforward

section Coprod

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {I : ModelWithCorners 𝕜 E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I 1 N]

/-- Let `f : P → N` be `C¹` at `v₀.proj`, and let `w` be a field of tangent vectors of `N` along
`f` such that `x ↦ (f x, w x)` is continuous at `v₀.proj`. Then the map
`(x, (v, t)) ↦ (f x, df_x v + t • w x)`, from the total space of the product of the tangent
bundle of `P` with the trivial bundle `P × 𝕜` to the tangent bundle of `N`, is continuous at
`v₀`. -/
theorem ContMDiffAt.continuousAt_totalSpaceMk_mfderiv_coprod_toSpanSingleton {f : P → N}
    {w : ∀ x, TangentSpace I (f x)}
    {v₀ : TotalSpace (G × 𝕜) ((fun x ↦ TangentSpace J x) ×ᵇ Trivial P 𝕜)}
    (hf : ContMDiffAt J I 1 f v₀.proj)
    (hw : ContinuousAt (fun x ↦ TotalSpace.mk' E' (f x) (w x)) v₀.proj) :
    ContinuousAt (fun v : TotalSpace (G × 𝕜) ((fun x ↦ TangentSpace J x) ×ᵇ Trivial P 𝕜) ↦
        TotalSpace.mk' E' (f v.proj)
          ((mfderiv J I f v.proj).coprod (ContinuousLinearMap.toSpanSingleton 𝕜 (w v.proj))
            v.snd)) v₀ := by
  simp only [ContinuousLinearMap.coprod_apply, ContinuousLinearMap.toSpanSingleton_apply]
  refine ContinuousAt.add_totalSpace 𝕜 ?_ ?_
  · -- the tangent map of `f`, which sends `⟨x, u⟩` to `⟨f x, df_x u⟩`, on the first component
    exact (hf.continuousAt_tangentMap (x₀ := ⟨v₀.proj, v₀.snd.1⟩) le_rfl).comp_of_eq
      (FiberBundle.Prod.continuous_totalSpaceFst (F₂ := 𝕜) (E₂ := Trivial P 𝕜)).continuousAt rfl
  · -- the second component, read in `P × 𝕜`, times the field `w`
    have ht := (Trivial.homeomorphProd P 𝕜).continuous.snd.comp
      (FiberBundle.Prod.continuous_totalSpaceSnd (F₁ := G) (E₁ := fun x : P ↦ TangentSpace J x))
    exact ht.continuousAt.smul_totalSpace (hw.comp (FiberBundle.continuous_proj _ _).continuousAt)

/-- Let `f : P → N` be `C¹` on an open set `W`, and let `w` be a field of tangent vectors of `N`
along `f` such that `x ↦ (f x, w x)` is continuous on `W`. Then the map
`(x, (v, t)) ↦ (f x, df_x v + t • w x)`, from the total space of the product of the tangent
bundle of `P` with the trivial bundle `P × 𝕜` to the tangent bundle of `N`, is continuous over
`W`. -/
theorem ContMDiffOn.continuousOn_totalSpaceMk_mfderiv_coprod_toSpanSingleton {f : P → N}
    {w : ∀ x, TangentSpace I (f x)} {W : Set P} (hW : IsOpen W) (hf : ContMDiffOn J I 1 f W)
    (hw : ContinuousOn (fun x ↦ TotalSpace.mk' E' (f x) (w x)) W) :
    ContinuousOn (fun v : TotalSpace (G × 𝕜) ((fun x ↦ TangentSpace J x) ×ᵇ Trivial P 𝕜) ↦
        TotalSpace.mk' E' (f v.proj)
          ((mfderiv J I f v.proj).coprod (ContinuousLinearMap.toSpanSingleton 𝕜 (w v.proj))
            v.snd))
      (TotalSpace.proj ⁻¹' W) := fun _ hv ↦
  (((hf _ hv).contMDiffAt (hW.mem_nhds hv)).continuousAt_totalSpaceMk_mfderiv_coprod_toSpanSingleton
    (hw.continuousAt (hW.mem_nhds hv))).continuousWithinAt

end Coprod

section FixedChart

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {I : ModelWithCorners 𝕜 E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I 1 N]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
  {H'' : Type*} [TopologicalSpace H''] {I' : ModelWithCorners 𝕜 F' H''}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H'' M] [IsManifold I' 1 M]

/-- Let `f : P → N → M` be a family of maps that is jointly `C¹` within `t ×ˢ univ` at
`(x₀, g x₀)`, and let `g : P → N` be continuous within `t` at `x₀ ∈ t`, in the form
`ContMDiffWithinAt J I 0`. Then the differential `x ↦ mfderiv I I' (f x) (g x)`, read in the
tangent coordinates at a base point `p` whose chart contains `g x₀` and at `f x₀ (g x₀)`, is
continuous within `t` at `x₀`.

This is Mathlib's `ContMDiffWithinAt.mfderivWithin`, which reads the differential in the tangent
coordinates at `g x₀` itself, with the source base point moved to `p` by a tangent coordinate
change. -/
theorem ContMDiffWithinAt.continuousWithinAt_inCoordinates_mfderiv {x₀ : P} {f : P → N → M}
    {g : P → N} {t : Set P}
    (hf : ContMDiffWithinAt (J.prod I) I' 1 (Function.uncurry f) (t ×ˢ Set.univ) (x₀, g x₀))
    (hg : ContMDiffWithinAt J I 0 g t x₀) (hx₀ : x₀ ∈ t) {p : N}
    (hp : g x₀ ∈ (chartAt H' p).source) :
    ContinuousWithinAt (fun x ↦ ContinuousLinearMap.inCoordinates E' (TangentSpace I) F'
      (TangentSpace I') p (g x) (f x₀ (g x₀)) (f x (g x)) (mfderiv I I' (f x) (g x))) t x₀ := by
  set q := f x₀ (g x₀)
  have hA₀ := (hf.mfderivWithin hg hx₀ (Set.mapsTo_univ _ _) (by norm_num)
    uniqueMDiffOn_univ).continuousWithinAt
  simp only [mfderivWithin_univ] at hA₀
  have hgc := hg.continuousWithinAt
  have hFc : ContinuousWithinAt (fun x ↦ f x (g x)) t x₀ :=
    hf.continuousWithinAt.comp (f := fun x ↦ (x, g x)) (continuousWithinAt_id.prodMk hgc)
      fun x hx ↦ ⟨hx, Set.mem_univ _⟩
  -- the tangent coordinate change from `p` to `g x₀`, at `g x`
  have hC : ContinuousWithinAt (fun x ↦ tangentCoordChange I p (g x₀) (g x)) t x₀ :=
    ((continuousOn_tangentCoordChange (I := I) p (g x₀)).continuousAt
      (((isOpen_extChartAt_source p).inter (isOpen_extChartAt_source (g x₀))).mem_nhds
        ⟨by rwa [extChartAt_source], mem_extChartAt_source _⟩)).comp_continuousWithinAt
      (f := g) hgc
  have hV : t ∩ g ⁻¹' ((chartAt H' (g x₀)).source ∩ (chartAt H' p).source) ∩
      (fun x ↦ f x (g x)) ⁻¹' (chartAt H'' q).source ∈ 𝓝[t] x₀ :=
    inter_mem (inter_mem self_mem_nhdsWithin (hgc.preimage_mem_nhdsWithin
        (((chartAt H' (g x₀)).open_source.inter (chartAt H' p).open_source).mem_nhds
          ⟨mem_chart_source H' (g x₀), hp⟩)))
      (hFc.preimage_mem_nhdsWithin ((chartAt H'' q).open_source.mem_nhds (mem_chart_source H'' q)))
  have heq : ∀ x ∈ t ∩ g ⁻¹' ((chartAt H' (g x₀)).source ∩ (chartAt H' p).source) ∩
      (fun x ↦ f x (g x)) ⁻¹' (chartAt H'' q).source,
      ContinuousLinearMap.inCoordinates E' (TangentSpace I) F' (TangentSpace I') p (g x) q
        (f x (g x)) (mfderiv I I' (f x) (g x)) =
      inTangentCoordinates I I' g (fun x ↦ f x (g x)) (fun x ↦ mfderiv I I' (f x) (g x)) x₀ x ∘L
        tangentCoordChange I p (g x₀) (g x) := by
    rintro x ⟨⟨-, hgx, hgp⟩, hfx⟩
    have e₁ : ContinuousLinearMap.inCoordinates E' (TangentSpace I) F' (TangentSpace I') p (g x) q
        (f x (g x)) (mfderiv I I' (f x) (g x)) =
        (tangentBundleCore I' M).coordChange (achart H'' (f x (g x))) (achart H'' q) (f x (g x))
          ∘L (mfderiv I I' (f x) (g x)) ∘L
            (tangentBundleCore I N).coordChange (achart H' p) (achart H' (g x)) (g x) :=
      (tangentBundleCore I N).inCoordinates_eq (tangentBundleCore I' M) _ hgp hfx
    have e₂ : inTangentCoordinates I I' g (fun x ↦ f x (g x))
        (fun x ↦ mfderiv I I' (f x) (g x)) x₀ x =
        (tangentBundleCore I' M).coordChange (achart H'' (f x (g x))) (achart H'' q) (f x (g x))
          ∘L (mfderiv I I' (f x) (g x)) ∘L
            (tangentBundleCore I N).coordChange (achart H' (g x₀)) (achart H' (g x)) (g x) :=
      (tangentBundleCore I N).inCoordinates_eq (tangentBundleCore I' M) _ hgx hfx
    rw [e₁, e₂, ContinuousLinearMap.comp_assoc]
    congr 1
    ext v
    refine congrArg (mfderiv I I' (f x) (g x))
      (tangentCoordChange_comp (I := I) (M := N) ⟨⟨?_, ?_⟩, ?_⟩).symm
    · rwa [extChartAt_source]
    · rwa [extChartAt_source]
    · exact mem_extChartAt_source _
  exact (hA₀.clm_comp hC).congr_of_eventuallyEq (mem_of_superset hV heq)
    (heq _ ⟨⟨hx₀, mem_chart_source H' (g x₀), hp⟩, mem_chart_source H'' q⟩)

end FixedChart

end
