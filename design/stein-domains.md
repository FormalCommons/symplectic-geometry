# Stein domains

The detailed design of part 77 of `DESIGN.md`, *Stein domains*. It fixes
the files of the part, its definitions and their API, the Lean names and
statements of its main results, what it takes from Tau Ceti, Mathlib and
the other parts, and the building issues in the order they can be done.

The part states one milestone, `WRB03` *Stein domain*, released with the
statement `GDV1F@1`. That statement is a group of definitions: complex
manifolds with boundary or corners and their holomorphic functions, Stein
domains, the Weinstein domain $\mathcal W(V,\phi)$, and the two
deformation relations. Its source is Giroux–Pardon [GirouxPardon2017],
Definitions 1.3 and 1.8 and §6.1. They were read in the authors' e-print,
arXiv:1411.6176v3, in its TeX source on arXiv, and compared with the
released statement; *Comparison with the plan and the source*, below, says
what was found.

Paths of Tau Ceti files are relative to `.lake/packages/TauCeti/TauCeti/`,
and every Tau Ceti and Mathlib name below was checked, when it was written,
at the pinned Tau Ceti commit `cfcbe3fbcc2f`. Paths of new files are under
`SymplecticGeometry/`. A new name without a namespace is in
`SymplecticGeometry`. Throughout, `M` is a boundaryless complex manifold
modelled on a finite-dimensional complex space `E`
(`[ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]`), read as a real manifold
through `𝓘(ℝ, E)`, as the library's Stein functions are
(`SymplecticGeometry.IsSteinFunction`, `Geometry/Manifold/Complex/Plurisubharmonic.lean`).

## Decisions

- **Domains are subsets, not types.** As the conventions of `DESIGN.md`
  say, a complex manifold with boundary or corners is a closed set
  `V : Set M` of a boundaryless complex manifold, and the germ of `M` along
  `V` is the only datum that matters. So the predicates of the part are
  predicates on `V`, and nothing is bundled. A statement that needs `V` as a
  Lean manifold with boundary uses the sublevel `{x | ρ x ≤ 0}` of a global
  defining function `ρ`, with Tau Ceti's atlas
  `TauCeti.scalarRegularSublevelChartedSpace`
  (`Geometry/Manifold/RegularValue/Scalar/Sublevel/Basic.lean`), or any
  compact manifold `W` over `EuclideanHalfSpace (n + 1)` with a smooth
  embedding onto `V` (Mathlib's `Manifold.IsSmoothEmbedding`). Tau Ceti's
  `Manifold.IsSmoothEmbedding.scalarRegularSublevelDiffeomorph`
  (`RegularValue/Scalar/Sublevel/SmoothEmbedding.lean`) makes the two
  agree: an embedding onto a regular sublevel is a diffeomorphism onto it.
  So the smooth structure of `V` does not depend on the function chosen.
- **Corners are general.** The plan's manifolds with corners are not limited
  in the number of faces that meet at a point. A domain with corners is cut
  out near each of its frontier points by finitely many functions whose
  differentials there are linearly independent. Where a manifold structure
  is needed, it comes from a finite family of global functions, through Tau
  Ceti's `TauCeti.isManifold_transverseCut` and
  `TauCeti.contMDiff_subtypeVal_transverseCut`
  (`Geometry/Manifold/Corners/TransverseCut.lean`), which model the domain
  on `EuclideanQuadrant`. The domains of *Stein Lefschetz fibrations*,
  $\{\phi\le0\}\cap f^{-1}(\bar D)$, are of that kind, with the two
  functions `-φ` and `1 - ‖f‖²`. Tau Ceti cuts with `0 ≤ g i`, the part
  with `g i ≤ 0`; the passage is `g ↦ -g`.
- **Functions on a domain are functions on a neighbourhood.** A function on
  `V` is a function on `M`, and it is smooth or holomorphic on `V` when it is
  so on an open set containing `V`. Its values off `V` play no role in the
  statements. The extension theorem that makes this agree with smoothness
  on the embedded manifold with boundary is Tau Ceti's
  `TauCeti.exists_contMDiff_extension_of_forall_mem_atlas_halfSpaceChart`
  (`Geometry/Manifold/Boundary/RegularDomain.lean`, by Seeley's theorem),
  whose hypothesis on the atlas is
  `TauCeti.forall_mem_atlas_scalarRegularSublevel` for a regular sublevel.
  The part proves no extension theorem of its own. For sections of bundles,
  such as a form or a complex structure along `V`,
  `IsClosed.exists_contMDiffSection_extension` of the same file extends
  them in the same way, where a later part needs it.
- **Integrable structures on a manifold with boundary.** The deformation
  relation of Stein domains puts integrable almost complex structures
  $J_t$ on a compact manifold `W` with boundary. The library's
  `TauCeti.SmoothAlmostComplexStructure.IsIntegrable`
  (`Geometry/Manifold/Complex/Integrable.lean`) asks for charts onto open
  subsets of `E`, which a boundary point does not have. The part reads
  *integrable* on `W` as the vanishing of Tau Ceti's Nijenhuis tensor,
  `(J t).nijenhuis = 0` (`Geometry/Symplectic/Manifold/Nijenhuis.lean`).
  On a boundaryless manifold this follows from `IsIntegrable`
  (`TauCeti.SmoothAlmostComplexStructure.IsIntegrable.nijenhuis_eq_zero`),
  and it is what a complex structure restricted to a domain satisfies. It
  is a priori weaker than integrability by charts, which the plan's
  definition `DDVFM` and the library use: holomorphic charts come from it
  only through the Newlander–Nirenberg theorem in the interior and, at the
  boundary, its version up to a strictly pseudoconvex boundary (Catlin;
  Hanges–Jacobowitz). Neither the library nor Tau Ceti has these, so the
  relation of this part may be larger than the plan's. The plan's wording
  admits both readings, since a chart with values in $\mathbb C^n$ is not
  defined at a boundary point; `ERRATA.md` records the difference.
- **Strict plurisubharmonicity for a structure `J` is tameness.** Part 65
  chose not to define it for a general `J`, and this part adds no
  predicate for it. For a smooth `φ : C^∞⟮I, W; 𝓘(ℝ), ℝ⟯` and
  `J : SmoothAlmostComplexStructure I W`, for any model `I` (boundary
  included), the condition is that the form $\omega_\phi$ of the
  conventions of `DESIGN.md` tames `J`, with Tau Ceti's
  `TauCeti.SmoothTwoForm.Tames` (`Geometry/Symplectic/Manifold/TwoForm.lean`):

  ```lean
  (mextDerivₗ I 1 (J.covectorComplexStructure
    (mextDerivₗ I 0 (SmoothForm.ofFunction φ)))).Tames J
  ```

  This is the form that the library's
  `SymplecticGeometry.isManifoldStrictlyPlurisubharmonicAt_iff_forall_pos`
  (`Geometry/Manifold/Complex/Plurisubharmonic.lean`) and
  `SymplecticGeometry.IsSteinStructureOn` (`Weinstein/OfStein.lean`)
  already use. On a complex manifold with `J = ofComplexManifold E M` the
  condition is `∀ x, IsManifoldStrictlyPlurisubharmonicAt E φ x`, by
  `isManifoldStrictlyPlurisubharmonicAt_iff_forall_pos` and
  `SymplecticGeometry.leviMetric_apply_self_pos`.
- **The Weinstein deformation relation lives on a manifold with boundary.**
  `SymplecticGeometry.IsWeinsteinHomotopy` (`Weinstein/Homotopy.lean`) is a
  family on a boundaryless manifold, with a regular barrier at infinity, and
  a deformation of Weinstein domains is a family on a compact manifold with
  boundary, each member a `SymplecticGeometry.IsWeinsteinDomain`. So the
  relation is a structure of its own, with the smoothness fields of
  `IsWeinsteinHomotopy` in the same form (`IsSmoothFamily (𝓡∂ 1)` for the
  forms, joint smoothness on `unitInterval × W` for the fields and the
  functions). It is built on `IsWeinsteinHomotopy` through its constructor:
  a Weinstein homotopy whose functions keep a regular value `c` gives, by
  `SymplecticGeometry.exists_diffeotopy_comp_eq_add_of_isRegularValue`
  (`Geometry/Manifold/Morse/SublevelIsotopy.lean`) and
  `SymplecticGeometry.IsWeinsteinStructure.isWeinsteinDomain_scalarRegularSublevel`
  (`Weinstein/Basic.lean`), a deformation between its sublevels
  $\{f_0\le c\}$ and $\{f_1\le c\}$. No second notion of family of Weinstein
  structures is defined.
- **Complex dimension zero.** If `finrank ℂ E = 0`, `M` is discrete, every
  closed set is a domain with empty frontier, the plurisubharmonicity
  condition is empty, and a Stein domain is a finite set, with `φ = -1`.
  `IsWeinsteinDomain` and `EuclideanHalfSpace (n + 1)` start in real
  dimension one, so the statements that need `W` take
  `finrank ℝ E = n + 1` as a hypothesis, and the two relations treat
  dimension zero by a clause of their own: two finite sets are deformation
  equivalent Stein domains exactly when they have the same cardinality,
  which is what the plan's definition gives there (a compact manifold of
  dimension zero is a finite set, and every diffeomorphism of it
  preserves its trivial complex structure).

## Comparison with the plan and the source

The released statement `GDV1F@1` and Giroux–Pardon's Definition 1.3 agree
up to two points that the plan itself notes in `BFHM6`: the plan asks
`φ ≤ 0` on `V`, which in positive dimension follows from the maximum
principle, and it fixes a definition of deformation that the paper leaves
informal. The form of the plan is $\omega_\phi=-d(d\phi\circ J)$, twice the
paper's $i\partial\bar\partial\phi$, as the conventions of `DESIGN.md`
already record. The design follows the plan in each of these, so they need
no entry in `ERRATA.md`.

Definition 1.8 asks a Weinstein domain's function to be Morse, with
$\partial W$ a regular level. `SymplecticGeometry.IsWeinsteinDomain`
already allows birth–death points in the interior and takes the top level
as a parameter. $\mathcal W(V,\phi)$ below asks only that $\phi$ be
generalized Morse on the interior of `V`, as `IsWeinsteinDomain` does, so
that it also covers the ends of the deformations of §6.1, which may have
birth–death points; Definition 1.8's Morse case is a special case, by
`TauCeti.IsMorse.isGeneralizedMorse`.

In §6.1 the paper says that every deformation of Stein domains whose
functions are generalized Morse gives a deformation of their Weinstein
domains, and that every deformation can be perturbed into such a one. The
design proves both for deformations given by families of regular sublevels
in one complex manifold, which are the ones the later parts use, and not
for the plan's general deformations with structures $J_t$ on `W`.
`ERRATA.md` records this as a difference (*Giroux–Pardon's passage from
Stein to Weinstein deformations only for families of sublevels*).

The structures $J_t$ on `W` are asked to have vanishing Nijenhuis tensor,
not holomorphic charts up to the boundary, as *Decisions* explains; this
reading of the plan's definition is recorded in `ERRATA.md` as a
difference (*Integrable structures on a manifold with boundary read as a
vanishing Nijenhuis tensor*).

## Files

### `Geometry/Manifold/Domain/Basic.lean`

Domains with boundary and with corners. The statements are for a
boundaryless real manifold `M` modelled on a finite-dimensional real space
(any `I` with `I.Boundaryless`), since nothing here is complex; a complex
manifold enters through `𝓘(ℝ, E)`.

```lean
/-- `V` is a domain with boundary: closed, and near each frontier point the
sublevel `{g ≤ 0}` of a smooth function with nonzero differential there. -/
structure IsDomainWithBoundary (I) (V : Set M) : Prop where
  isClosed : IsClosed V
  exists_nhds : ∀ x ∈ frontier V, ∃ U ∈ 𝓝 x, ∃ g : M → ℝ,
    ContMDiffOn I 𝓘(ℝ) ∞ g U ∧ IsRegularPoint I 𝓘(ℝ) g x ∧ g x = 0 ∧
      U ∩ V = U ∩ g ⁻¹' Iic 0

/-- `V` is a domain with corners: closed, and near each frontier point cut
out by finitely many smooth functions vanishing there with linearly
independent differentials. -/
structure IsDomainWithCorners (I) (V : Set M) : Prop where
  isClosed : IsClosed V
  exists_nhds : ∀ x ∈ frontier V, ∃ U ∈ 𝓝 x, ∃ (k : ℕ) (g : Fin k → M → ℝ),
    (∀ i, ContMDiffOn I 𝓘(ℝ) ∞ (g i) U ∧ g i x = 0) ∧
      LinearIndependent ℝ (fun i ↦ mvfderiv I (g i) x) ∧
      U ∩ V = U ∩ {y | ∀ i, g i y ≤ 0}
```

API and results:

- `isDomainWithBoundary_iff`, `isDomainWithCorners_iff`;
  `IsDomainWithBoundary.isDomainWithCorners` (`k = 1`).
- `IsDomainWithBoundary.exists_isOpen_inter_frontier_eq` and
  `exists_isOpen_inter_interior_eq`: near a frontier
  point, the frontier is the level `{g = 0}` and the interior is
  `{g < 0}`; `IsDomainWithBoundary.closure_interior` and
  `IsDomainWithCorners.closure_interior`: the interior is dense in `V`, as
  the conventions ask. The local step is the one of Tau Ceti's
  `TauCeti.IsRegularValue.interior_setOfPred_le` and
  `frontier_setOfPred_le` (`RegularValue/Scalar/Sublevel/Topology.lean`):
  a regular point of the level is not a local maximum
  (`TauCeti.IsRegularPoint.not_isLocalMax`), taken in a neighbourhood.
- `isDomainWithBoundary_preimage_Iic`: the sublevel `{ρ ≤ 0}` of a smooth
  `ρ : M → ℝ` with regular value `0` is a domain with boundary.
- `isDomainWithCorners_transverseCut`: for a finite family `g : ι → M → ℝ`
  of smooth functions whose active differentials are independent along
  `{∀ i, g i ≤ 0}`, that set is a domain with corners; its manifold
  structure is Tau Ceti's `transverseCutChartedSpace` for `-g`, with
  `isManifold_transverseCut` and `contMDiff_subtypeVal_transverseCut`.
- `IsDomainWithBoundary.exists_isRegularValue_preimage_Iic_eq`
  (`[T2Space M] [SigmaCompactSpace M]`): a domain with boundary is the
  sublevel `{ρ ≤ 0}` of a smooth `ρ` with regular value `0`. Its proof
  glues the local functions by a smooth partition of unity subordinate to
  the cover of `frontier V` (Mathlib's `SmoothPartitionOfUnity`), with the
  constants `-1` on the interior and `1` off `V`; on the frontier each local
  differential is a positive multiple of one outward covector, so the sum
  has nonzero differential there. Tau Ceti's
  `TauCeti.exists_contMDiffMap_regular_definingFunction`
  (`RegularValue/Scalar/DefiningFunction.lean`) globalizes a single local
  function and is the step used when `V` already has a defining function
  on a neighbourhood, as a Stein domain has.
- `IsDomainWithBoundary.of_finrank_eq_zero`: in dimension zero every
  closed set is a domain with boundary, with empty frontier.

With `finrank ℝ E = n + 1`, the manifold with boundary of a domain is the
regular sublevel of such a `ρ`. The part adds no bundled structure for it;
statements write the sublevel with Tau Ceti's atlas, and
`Manifold.IsSmoothEmbedding.scalarRegularSublevelDiffeomorph` identifies it
with any compact manifold embedded onto `V`. The function `-ρ` restricted to
the sublevel is a boundary defining function in Tau Ceti's sense,
`TauCeti.isBoundaryDefiningFunctionOn_scalarRegularSublevel`
(`Boundary/DefiningFunction/Sublevel.lean`).

### `Geometry/Manifold/ContMDiff/Near.lean`

Smooth and holomorphic functions on a domain.

```lean
/-- `f` is `C^n` near `V`: on some open set containing `V`. -/
def ContMDiffNear (I I') (n : ℕ∞ω) (f : M → M') (V : Set M) : Prop :=
  ∃ U, IsOpen U ∧ V ⊆ U ∧ ContMDiffOn I I' n f U
```

A holomorphic function on `V` is `ContMDiffNear 𝓘(ℂ, E) 𝓘(ℂ) ω f V`, or the
same with `MDifferentiableOn` in place of `ContMDiffOn`, as Mathlib's
complex manifolds use; the file states the one with `MDifferentiableOn` as
`MDifferentiableNear` with the same API, since it is what Giroux–Pardon's
holomorphic functions are and what *Holomorphic quantitative
transversality* needs. API: `contMDiffNear_iff` (`_def` form),
`ContMDiffNear.mono` (a smaller set), `of_le` (a lower order),
`contMDiffOn` (on `V` itself), `ContMDiff.contMDiffNear`, `congr` (two
functions equal near `V`), `add`, `mul`, `smul`, `ContMDiff.comp_contMDiffNear` (a smooth map of
the target after it), and `ContMDiffNear.exists_contMDiff_eventuallyEq` (`[T2Space M]
[SigmaCompactSpace M]`, `V` closed): a function smooth near `V` agrees near
`V` with a smooth function on `M`, by Tau Ceti's
`IsClosed.exists_contMDiffMap_eqOn`.

Main result, the agreement with the plan's smooth functions, in
`Geometry/Manifold/RegularValue/SublevelContMDiffNear.lean`:

- `Manifold.IsSmoothEmbedding.exists_contMDiffNear_comp_eq_iff`: let
  `finrank ℝ E = n + 1`, `ρ` smooth with regular value `0`, `W` a manifold
  over `EuclideanHalfSpace (n + 1)` and `e : W → M` a smooth embedding with
  `range e = {ρ ≤ 0}`. A function `g : W → F` to a real Banach space is
  smooth exactly when `g = f ∘ e` for some `f` smooth near `{ρ ≤ 0}`. One
  direction is `ContMDiffOn.comp_contMDiff`; the other transports `g` to the sublevel
  by `scalarRegularSublevelDiffeomorph` and applies
  `TauCeti.exists_contMDiff_extension_scalarRegularSublevel`.

### `Geometry/Manifold/Complex/SteinDomain/Basic.lean`

Stein domains.

```lean
/-- `φ` exhibits `V` as a Stein domain. -/
structure IsSteinDomainFunction (V : Set M) (φ : M → ℝ) : Prop where
  isCompact : IsCompact V
  isDomainWithBoundary : IsDomainWithBoundary 𝓘(ℝ, E) V
  contMDiffNear : ContMDiffNear 𝓘(ℝ, E) 𝓘(ℝ) ∞ φ V
  isStrictlyPlurisubharmonic : ∀ x ∈ V, IsManifoldStrictlyPlurisubharmonicAt E φ x
  le_zero : ∀ x ∈ V, φ x ≤ 0
  frontier_eq : frontier V = V ∩ φ ⁻¹' {0}
  isRegularPoint : ∀ x ∈ frontier V, IsRegularPoint 𝓘(ℝ, E) 𝓘(ℝ) φ x

/-- `V` is a Stein domain. -/
def IsSteinDomain (V : Set M) : Prop := ∃ φ, IsSteinDomainFunction E V φ
```

The frontier of `V` in `M` is its manifold boundary by
`IsDomainWithBoundary.exists_isOpen_inter_frontier_eq`; strict
plurisubharmonicity at a point of `V` is that of the extension, which is
open, so it holds near `V`. The
definition is the milestone; its docstring ends with the line
"Milestone: *Stein domain* (`WRB03`, `GDV1F@1`)", and says that the
definition of deformation and $\mathcal W(V,\phi)$ are in the two files
below.

API and results:

- `isSteinDomainFunction_iff`, `IsSteinDomain.isCompact`,
  `IsSteinDomainFunction.congr` (two functions equal near `V`),
  `IsSteinDomainFunction.comp` (with `h : ℝ → ℝ` smooth, `h 0 = 0`,
  `h' > 0`, `h'' ≥ 0` near the values on `V`, by
  `TauCeti.IsManifoldStrictlyPlurisubharmonicAt.scalar_comp`).
- `IsSteinDomainFunction.exists_isOpen`: an open `U ⊇ V` on which `φ` is
  smooth and strictly plurisubharmonic, with `U ∩ {φ ≤ 0} = V` and every
  point of `U ∩ {φ = 0}` regular. The Weinstein domain below lives on `U`.
- `IsSteinFunction.isSteinDomainFunction_preimage_Iic`: for a Stein function
  `φ` on `M` with regular value `0`, `{φ ≤ 0}` is a Stein domain with the
  function `φ`; compact by `IsProperMap.isCompact_preimage_Iic` and a domain
  by `isDomainWithBoundary_preimage_Iic`.
- `IsSteinDomainFunction.exists_isSteinFunction`: conversely, there are an
  open `U ⊇ V`, with its structure of complex manifold as an open subset,
  and a Stein function `ψ` on `U` with regular value `0`, `{ψ ≤ 0} = V` and
  `ψ = φ` near `V`. Take `U` inside the set of `exists_isOpen`, equal to
  `{φ < ε}` near `V` for a small `ε > 0`, and `ψ = h ∘ φ` with `h` convex,
  increasing, equal to the identity on `(-∞, ε/2]` and tending to `∞` at
  `ε`. So the function is not changed near `V`.
- `isSteinDomain_iff_finite` (`finrank ℂ E = 0`): in complex dimension zero
  a set is a Stein domain exactly when it is finite.
- `IsSteinDomainFunction.exists_definingFunction`: a smooth
  `ρ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ), ℝ⟯` with regular value `0`, `{ρ ≤ 0} = V` and
  `ρ = φ` near `V`, from `TauCeti.exists_contMDiffMap_regular_definingFunction`
  on the set of `exists_isOpen`. With `finrank ℝ E = n + 1` it gives the
  compact manifold with boundary of the conventions of `DESIGN.md`, the
  regular sublevel of `ρ` with its smooth embedding `Subtype.val`.

**Relation to the library's other domains.** The part's files do not
replace three earlier ones, which solve other problems.
`Geometry/Manifold/Complex/SublevelDomain.lean` builds, around a compact
set, a relatively compact open set with a strictly plurisubharmonic
defining function of class `C^n` for the $L^2$ method; its closure is a
domain in the sense here only when its level is regular, which it does not
claim, and the part does not use it. `Weinstein/Stein/Level.lean` moves a
domain transverse to the Liouville field of a Stein function onto a
sublevel of that function, and `Weinstein/Stein/Domain.lean` puts a compact
Weinstein domain into a Stein manifold as such a sublevel
(`SymplecticGeometry.IsWeinsteinDomain.exists_isManifoldStrictlyPlurisubharmonicAt_mpullback_eq`).
The result of the latter, a function strictly plurisubharmonic on a
compact regular sublevel, is a Stein domain function in the sense here;
*Weinstein Lefschetz fibrations* turns it into one with
`IsSteinDomainFunction` in `Weinstein/Stein/DomainDeformation.lean`, as
`DESIGN.md` says.

### `Geometry/Manifold/Complex/SteinDomain/Deformation.lean`

Deformation equivalence of Stein domains.

- The API of the tameness condition of *Decisions*, stated on
  `TauCeti.SmoothTwoForm.Tames`:
  - its value for `J = ofComplexManifold E M`, an iff with
    `∀ x, IsManifoldStrictlyPlurisubharmonicAt E φ x`;
  - the pull-back along a diffeomorphism `h`: the form of `φ ∘ h` tames
    `J.pullback h` (`TauCeti.SmoothAlmostComplexStructure.pullback`,
    `Geometry/Symplectic/Manifold/AlmostComplex/Pullback.lean`), from Tau
    Ceti's `TauCeti.SmoothTwoForm.Tames.pullback` and the library's
    `TauCeti.SmoothAlmostComplexStructure.mpullback_potentialForm`
    (`Geometry/Manifold/DifferentialForm/Dolbeault/Potential.lean`);
  - convexity: at a fixed `J`, a convex combination of two functions whose
    forms tame `J` has a form that tames `J`, since the form is linear in
    the function (`TauCeti.SmoothAlmostComplexStructure.potentialForm`
    is `ℝ`-linear), and tameness is kept by positive multiples
    (`TauCeti.SmoothTwoForm.Tames.smul`) and by sums.
- The family, on a compact manifold `W` over `EuclideanHalfSpace (n + 1)`:

  ```lean
  structure IsSteinDeformation
      (J : unitInterval → SmoothAlmostComplexStructure (𝓡∂ (n + 1)) W)
      (φ : unitInterval → C^∞⟮𝓡∂ (n + 1), W; 𝓘(ℝ), ℝ⟯) : Prop where
    contMDiff_structure : ContMDiff ((𝓡∂ 1).prod (𝓡∂ (n + 1)).tangent)
      (𝓡∂ (n + 1)).tangent ∞ fun p : unitInterval × TangentBundle (𝓡∂ (n + 1)) W ↦
        (⟨p.2.1, J p.1 p.2.1 p.2.2⟩ : TangentBundle (𝓡∂ (n + 1)) W)
    contMDiff_function : ContMDiff ((𝓡∂ 1).prod (𝓡∂ (n + 1))) 𝓘(ℝ) ∞
      fun p : unitInterval × W ↦ φ p.1 p.2
    nijenhuis_eq_zero : ∀ t, (J t).nijenhuis = 0
    tames : ∀ t, (mextDerivₗ (𝓡∂ (n + 1)) 1 ((J t).covectorComplexStructure
      (mextDerivₗ (𝓡∂ (n + 1)) 0 (SmoothForm.ofFunction (φ t))))).Tames (J t)
    le_zero : ∀ t x, φ t x ≤ 0
    preimage_zero : ∀ t, φ t ⁻¹' {0} = (𝓡∂ (n + 1)).boundary W
    isRegularPoint : ∀ t, ∀ x ∈ (𝓡∂ (n + 1)).boundary W,
      IsRegularPoint (𝓡∂ (n + 1)) 𝓘(ℝ) (φ t) x
  ```

  with `isSteinDeformation_iff`, `IsSteinDeformation.symm` (by
  `unitInterval.symm`), `IsSteinDeformation.comp` (a smooth
  reparametrization of `[0, 1]`) and `IsSteinDeformation.pullback` (along a
  diffeomorphism of `W`).
- The relation, for `V₀ : Set M₀` and `V₁ : Set M₁` in complex manifolds
  modelled on `E₀` and `E₁` (all in one universe):

  ```lean
  def SteinDeformationEquivalent (V₀ : Set M₀) (V₁ : Set M₁) : Prop :=
    IsSteinDomain E₀ V₀ ∧ IsSteinDomain E₁ V₁ ∧
      ((finrank ℂ E₀ = 0 ∧ finrank ℂ E₁ = 0 ∧ Nat.card V₀ = Nat.card V₁) ∨
       ∃ (n : ℕ) (_ : finrank ℝ E₀ = n + 1) (_ : finrank ℝ E₁ = n + 1)
         (W : Type u) (_ : TopologicalSpace W)
         (_ : ChartedSpace (EuclideanHalfSpace (n + 1)) W)
         (_ : IsManifold (𝓡∂ (n + 1)) ∞ W) (_ : CompactSpace W) (_ : T2Space W)
         (J : …) (φ : …), IsSteinDeformation J φ ∧
         (∃ e₀ : W → M₀, IsSmoothEmbedding (𝓡∂ (n + 1)) 𝓘(ℝ, E₀) ∞ e₀ ∧
           range e₀ = V₀ ∧ ∀ x v, mfderiv _ _ e₀ x (J 0 x v) =
             ofComplexManifold E₀ M₀ (e₀ x) (mfderiv _ _ e₀ x v)) ∧
         (the same for `e₁`, `J 1`, `V₁`))
  ```

  The docstring gives the plan's reading: the embeddings `e i` are the
  diffeomorphisms from `W` onto `V i` of the statement, and they carry
  `J i` to the complex structure of `M i`.
- `SteinDeformationEquivalent.refl` (`IsSteinDomain V → …`): the constant
  family on the regular sublevel of `exists_definingFunction`, with
  `ofComplexManifold` restricted to it, of Nijenhuis tensor zero by
  `isIntegrable_ofComplexManifold` and
  `TauCeti.SmoothAlmostComplexStructure.IsIntegrable.nijenhuis_eq_zero`.
- `SteinDeformationEquivalent.symm`: by `IsSteinDeformation.symm`.
- `SteinDeformationEquivalent.trans`: two embeddings onto `V₁` differ by a
  diffeomorphism of their sources, from
  `scalarRegularSublevelDiffeomorph` for the defining function of `V₁`, and
  this diffeomorphism carries the one end structure to the other, since both
  map to the complex structure of `M₁`. Pull the second family back along
  it, join the two functions at the seam by the segment
  $(1-s)\phi_1+s\phi'_0$ at the fixed structure (still strictly
  plurisubharmonic, nonpositive and regular along the boundary, where both
  have positive outward derivative), and concatenate the three families
  after reparametrizing each by `Real.smoothTransition` so that it is
  constant near its ends. The concatenation of families over `[0, 1]`
  is `SymplecticGeometry.collaredConcat` of *Smooth families*.
- `steinDeformationEquivalent_iff_card_eq` (`finrank ℂ E₀ = 0`).
- The criterion that the later parts use,
  `steinDeformationEquivalent_of_isRegularValue`: let `F : ℝ → M → ℝ` be
  jointly smooth, with `F 0` proper and `F t = F 0` off a compact set for
  `t ∈ [0, 1]`, let `0` be a regular value of `F t`, and let `F t` be
  strictly plurisubharmonic on a neighbourhood of `{F t ≤ 0}`, for
  `t ∈ [0, 1]`. Then `{F 0 ≤ 0}` and `{F 1 ≤ 0}` are deformation equivalent
  Stein domains. The diffeotopy `η` of
  `SymplecticGeometry.exists_diffeotopy_comp_eq_add_of_isRegularValue`
  (with `d = 0`) carries `{F 0 ≤ 0}` onto `{F t ≤ 0}`. On the regular
  sublevel `W` of `F 0`, $J_t$ is the pull-back by `η t` of the complex
  structure of `M` and $\phi_t = F_t\circ\eta_t$. The Nijenhuis tensor of
  $J_t$ vanishes by `TauCeti.SmoothAlmostComplexStructure.nijenhuis_pullback_eq_zero_iff`,
  and the pull-back lemma for tameness above gives the rest. A family of
  Stein functions with regular value `0` is the case of most use; the
  docstring says so.

### `Geometry/Manifold/Morse/BirthDeath/Family.lean`

A family of functions with Morse ends made generalized Morse on a compact
subset of `ℝ × M`, with its ends fixed. Let `M` be boundaryless, finite-dimensional
and Hausdorff, and `F` a smooth family `ℝ × M → ℝ` (a
`C^∞⟮𝓘(ℝ).prod I, ℝ × M; 𝓘(ℝ), ℝ⟯`). For `K ⊆ ℝ × M` write
`K_t = {x | (t, x) ∈ K}` for its slice at `t`.

- `exists_isGeneralizedMorse_family`: let `K ⊆ ℝ × M` be compact,
  `U ⊆ M` open and containing the projection of `K` to `M`, and `ε > 0`.
  Suppose that for each `t ∉ (ε, 1 - ε)` the function `F t`
  is Morse (Tau Ceti's `IsMorseOn`) on an open set containing
  `K_t`. Then every weak
  Whitney neighbourhood of `F` contains a family `G = F - χ(t) P(x)`, with
  `P` smooth with compact support in `U` and `χ` vanishing on a
  neighbourhood of `(-∞, ε/2] ∪ [1 - ε/2, ∞)`, so that `G t = F t` for
  `t ∉ (ε/2, 1 - ε/2)`, such that for every `t` the function
  `G t` is generalized Morse on every open subset of `K_t` (as
  `SymplecticGeometry.IsGeneralizedMorse` of its restriction to it), so
  on the interior of `K_t`. This is Tau Ceti's
  `ContMDiffMap.exists_hasManifoldBirthDeathCriticalPointsOn_sub_mul`
  (`Geometry/Manifold/Morse/Cerf/Generic.lean`), which takes any compact
  subset of `ℝ × M`, with `χ` equal to `1` on `[ε, 1 - ε]`: the points of
  `K` where `χ` is not locally `1` have `t ∉ (ε, 1 - ε)`,
  where Tau Ceti asks `HasManifoldBirthDeathCriticalPointsOn`. Where `F`
  does not depend on `t`, at a critical point the derivative of
  `(t, x) ↦ d(F t)_x` is onto only if the Hessian of `F t` is
  invertible: this is why the ends must be Morse, not merely generalized
  Morse. At a nondegenerate critical point the condition holds, the cubic
  condition being empty. It is read through the library's
  `SymplecticGeometry.nonempty_birthDeathChart_of_isManifoldBirthDeathPoint`
  (`Morse/BirthDeath/OfCubic.lean`), which turns Tau Ceti's birth–death
  points into the charts of `IsGeneralizedMorse`. Tau Ceti needs
  differentiability class `n ≥ 4`; the families here are smooth.
- `isOpen_setOf_forall_mem_isManifoldStrictlyPlurisubharmonicAt`, in its
  own file `Geometry/Manifold/Complex/Pseudoconvex/Family.lean`: on a
  complex manifold, for `K ⊆ ℝ × M` compact, the families `F` with `F t`
  strictly plurisubharmonic at `x` for every `(t, x) ∈ K` form a weak
  Whitney open set. In a chart the condition is that the 2-jet in `x`
  lies in an open set, by
  `TauCeti.exists_isOpen_chartIteratedFDeriv_mem_iff_isManifoldStronglyPseudoconvexAt`
  (`Geometry/Manifold/Complex/Pseudoconvex/Strong.lean`) with `q = 0`,
  and `K` is covered by finitely many compact pieces over charts. Tau
  Ceti's `TauCeti.isOpen_setOf_forall_isManifoldStrictlyPlurisubharmonicAt`
  is the case of one function, strictly plurisubharmonic everywhere, in
  the strong Whitney topology; the proof adapts it, and the module
  docstring says so.

The perturbation moves the levels `{G t = 0}`: no closed set fixed in `t`
can hold every level and no critical point of any slice, since a level of
one slice may pass through a critical point of another. It is kept
harmless instead by being small, on a compact set that follows the slices.
Let `F` be as in `steinDeformationEquivalent_of_isRegularValue`, with
`F 0` and `F 1` Morse on neighbourhoods of `{F 0 ≤ 0}` and
`{F 1 ≤ 0}`. Reparametrize `t` by `Real.smoothTransition`, so that `F` is
constant in `t` near `0` and near `1`; this changes neither the set of
slices nor the ends. Then choose `δ > 0` so small that, on
`K = {(t, x) | t ∈ [0, 1], F t x ≤ δ}`:

- `F 0` and `F 1` are Morse on neighbourhoods of `K_0` and `K_1`, and `F t` is strictly plurisubharmonic at `x` for each
  `(t, x) ∈ K`;
- no critical point of any `F t` lies in `{(t, x) ∈ K | |F t x| ≤ δ}`.

Both hold for small `δ` because the sets with `F t x ≤ δ` shrink to the
compact set with `F t x ≤ 0` (the locus of strict plurisubharmonicity is
open in `ℝ × M`, and `0` is a regular value of each slice). `K` is
compact, since `F 0` is proper and `F t = F 0` off a compact set. Let `U`
be a relatively compact open set containing the projection of `K`, and
take `G` from `exists_isGeneralizedMorse_family` on `K`, inside
`isOpen_setOf_forall_mem_isManifoldStrictlyPlurisubharmonicAt` for `K`,
with `|G - F| < δ / 2` and `d_x G` close enough to `d_x F` on
`[0, 1] × closure U`. Since `G t = F t` off `U`, the sublevel
`{G t ≤ 0}` lies in the open set `{F t < δ / 2}`, which lies in `K_t`;
so `G t` is strictly plurisubharmonic and generalized Morse on a
neighbourhood of `{G t ≤ 0}`, and `0` stays a regular value of `G t`, as
`d_x F` is bounded away from `0` on the compact set where `|F t x| ≤ δ/2`.
The use of this in `Weinstein/OfSteinDomain.lean` checks these facts in
its proof.

### `Geometry/Symplectic/Weinstein/Deformation.lean`

Deformation equivalence of Weinstein domains, on top of
`SymplecticGeometry.IsWeinsteinDomain` (`Weinstein/Basic.lean`), for
manifolds over `EuclideanHalfSpace (n + 1)`.

- Isomorphisms:

  ```lean
  structure IsWeinsteinDomainIso (Φ : W ≃ₘ⟮𝓡∂ (n + 1), 𝓡∂ (n + 1)⟯ W')
      (σ Y f) (σ' Y' f') : Prop where
    mpullback_form : SmoothForm.mpullback Φ Φ.contMDiff σ' = σ
    mpullback_field : VectorField.mpullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) Φ Y' = Y
    comp_function : f' ∘ Φ = f
  ```

  with `refl`, `symm` and `trans`, and `IsWeinsteinDomain.of_iso`.
- The family:

  ```lean
  structure IsWeinsteinDeformation (σ : unitInterval → SmoothTwoForm (𝓡∂ (n + 1)) W)
      (Y : unitInterval → (x : W) → TangentSpace (𝓡∂ (n + 1)) x)
      (f : unitInterval → W → ℝ) (c : unitInterval → ℝ) : Prop where
    isSmoothFamily : IsSmoothFamily (𝓡∂ 1) σ
    contMDiff_field : …   -- as in `IsWeinsteinHomotopy`
    contMDiff_function : …
    isWeinsteinDomain : ∀ t, IsWeinsteinDomain (σ t) (Y t) (f t) (c t)
  ```

  Each `IsWeinsteinDomain` already allows birth–death points, which is
  what the plan allows at interior times. API: `symm`, `comp`, `pullback`
  along a diffeomorphism, `refl` for one domain.
- `WeinsteinDeformationEquivalent (σ₀ Y₀ f₀ c₀) (σ₁ Y₁ f₁ c₁)`, for domains
  on `W₀` and `W₁` of the same dimension: there are a compact `W` (in the
  universe of `W₀`) and a deformation on it whose ends are isomorphic, by
  `IsWeinsteinDomainIso`, to the two given domains. Theorems `refl`,
  `symm`, `trans`; `trans` pulls the second family back along the composite
  isomorphism at the seam and concatenates after reparametrizing by
  `Real.smoothTransition`, as for Stein domains, with no segment needed
  since the ends agree.
- `IsWeinsteinHomotopy.weinsteinDeformationEquivalent_scalarRegularSublevel`:
  for a Weinstein homotopy `(ω, X, f)` on a boundaryless `M` of dimension
  `n + 1` and `c` a regular value of every `f t`, with the functions
  unchanged off a compact set, the sublevels of `f 0` and `f 1` at `c`, as
  Weinstein domains by `isWeinsteinDomain_scalarRegularSublevel`, are
  deformation equivalent. The family is the pull-back of the homotopy along
  the diffeotopy of `exists_diffeotopy_comp_eq_add_of_isRegularValue`,
  restricted to the sublevel of `f 0`
  (`IsWeinsteinHomotopy.pullback_diffeotopy`).

### `Geometry/Symplectic/Weinstein/OfSteinDomain.lean`

The Weinstein domain $\mathcal W(V,\phi)$.

- `IsSteinDomainFunction.isWeinsteinDomain`: let `finrank ℝ E = n + 1`,
  `φ` a Stein domain function of `V`, `U` the open set of `exists_isOpen`
  with its complex manifold structure, and `φ` generalized Morse on the
  interior of `V`: `IsGeneralizedMorse E (fun x : interior V ↦ φ x)`, with
  `interior V` an open subset of `M` (`Morse/BirthDeath/Basic.lean`).
  Nothing is asked on the frontier, whose points are regular, or on the
  rest of `U`. The interior of `V` is `{x ∈ V | φ x < 0}`, which is the
  interior of the manifold with boundary below, and the condition passes
  to it by `IsGeneralizedMorse.comp_isLocalDiffeomorph`. The Morse form
  is a special case: if `φ` is Morse on an open set `O ⊇ V` (Tau Ceti's
  `TauCeti.IsMorse 𝓘(ℝ, E)`, `Geometry/Manifold/Morse/Basic.lean`), then
  `TauCeti.IsMorse.isGeneralizedMorse` and restriction to `interior V` by
  `IsGeneralizedMorse.comp_isLocalDiffeomorph` give the hypothesis; so
  does the weaker condition that each critical point of `φ` in `V` is
  nondegenerate.
  Then the sublevel `{x : U | φ x ≤ 0}`, with Tau Ceti's atlas, the
  pull-backs along `Subtype.val` of
  `mextDerivₗ 𝓘(ℝ, E) 1 ((ofComplexManifold E U).covectorComplexStructure
  (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ)))` and of
  `SymplecticGeometry.dCLiouvilleField φ`, the function `φ` and the level
  `0`, is a Weinstein domain. Its proof follows
  `IsWeinsteinStructure.isWeinsteinDomain_scalarRegularSublevel` step by
  step, with `isStrongFilling_scalarRegularSublevel`
  (`Liouville/Sublevel.lean`), `isLiouvilleVectorField_dCLiouvilleField`,
  `isGradientLike_dCLiouvilleField` and `mvfderiv_dCLiouvilleField_pos`,
  which need the Stein conditions only on `U`; it needs no completeness of
  the field. The sublevel is `V` as a set, and the Weinstein domain is
  independent of `U` up to `IsWeinsteinDomainIso`. The docstring cites
  [GirouxPardon2017, §6.1], and says that the library's form is twice the
  paper's.
- `IsSteinDomainFunction.weinsteinDeformationEquivalent_of_isRegularValue`:
  in the situation of `steinDeformationEquivalent_of_isRegularValue`, if
  moreover each `F t`, for `t ∈ [0, 1]`, is generalized Morse on the
  interior of `{F t ≤ 0}`, as in the theorem above, then
  $\mathcal W(\{F_0\le0\},F_0)$ and $\mathcal W(\{F_1\le0\},F_1)$ are
  deformation equivalent. The ends are slices like the others, so they
  may have birth–death points. The family is the one of the criterion:
  the forms, fields and functions of $F_t\circ\eta_t$ on the sublevel of
  `F 0`, each a Weinstein domain by the argument of the theorem above,
  with `IsWeinsteinDomain` allowing the birth–death points; the ends enter
  only through that theorem. A family generalized Morse on neighbourhoods
  of the sublevels, with Morse ends, is a special case, by restriction as
  above.
- `IsSteinDomainFunction.exists_weinsteinDeformationEquivalent_of_isRegularValue`:
  the same without the generalized Morse hypothesis at interior times:
  only `F 0` and `F 1` are Morse on neighbourhoods of their own sublevels
  `{F 0 ≤ 0}` and `{F 1 ≤ 0}`. The proof reparametrizes `F` and perturbs
  it by `Morse/BirthDeath/Family.lean` on the compact set
  `K = {(t, x) | t ∈ [0, 1], F t x ≤ δ}` for a small `δ > 0`, inside
  `isOpen_setOf_forall_mem_isManifoldStrictlyPlurisubharmonicAt` for `K`,
  and $C^1$-close to `F` on `[0, 1] × closure U` for a relatively compact
  open `U` containing the projection of `K`, as that file describes. Then
  each `{G t ≤ 0}` lies inside `K_t`, `0` stays a regular value of each
  slice, and the ends and the family off a compact set are unchanged, so
  the perturbed family meets the hypotheses of the theorem above, and its
  ends are `F 0` and `F 1`.
  Hence, among the functions of one ambient family, the choice of `φ`
  changes $\mathcal W(V,\phi)$ only up to deformation.

## What the part uses

- *Stein and Weinstein structures* (merged): `IsSteinFunction`,
  `isManifoldStrictlyPlurisubharmonicAt_iff_forall_pos`
  (`Geometry/Manifold/Complex/Plurisubharmonic.lean`); `IsWeinsteinDomain`,
  `isWeinsteinDomain_scalarRegularSublevel` (`Weinstein/Basic.lean`);
  `dCLiouvilleField` and its lemmas (`Weinstein/OfStein.lean`);
  `IsWeinsteinHomotopy`, `IsWeinsteinHomotopy.pullback_diffeotopy`
  (`Weinstein/Homotopy.lean`); `IsGeneralizedMorse`
  (`Morse/BirthDeath/Basic.lean`) and
  `nonempty_birthDeathChart_of_isManifoldBirthDeathPoint`.
- The library's `exists_diffeotopy_comp_eq_add_of_isRegularValue`
  (`Geometry/Manifold/Morse/SublevelIsotopy.lean`) and
  `isStrongFilling_scalarRegularSublevel` (`Liouville/Sublevel.lean`).
- *Nijenhuis tensor* (merged): `isIntegrable_ofComplexManifold`,
  `IsIntegrable.nijenhuis_eq_zero` (`Geometry/Manifold/Complex/Integrable.lean`).
- *Smooth families* (merged): `IsSmoothFamily` and the concatenation
  `collaredConcat` of two families over `[0, 1]`.
- Tau Ceti: the regular sublevels and their embeddings
  (`Geometry/Manifold/RegularValue/Scalar/Sublevel/Basic.lean` and
  `SmoothEmbedding.lean`), the defining functions
  (`RegularValue/Scalar/DefiningFunction.lean`,
  `RegularValue/Scalar/RegularDomain.lean`,
  `Boundary/DefiningFunction/Sublevel.lean`), the extension theorem
  (`Boundary/RegularDomain.lean`), transverse cuts
  (`Corners/TransverseCut.lean`), the Nijenhuis tensor and its pull-back
  (`Geometry/Symplectic/Manifold/Nijenhuis.lean`, `Nijenhuis/Pullback.lean`),
  `SmoothAlmostComplexStructure.pullback`, `SmoothTwoForm.Tames` and
  `Tames.pullback`,
  `IsManifoldStrictlyPlurisubharmonicAt` and `scalar_comp`
  (`Geometry/Manifold/Complex/LeviForm.lean`), the jet criterion for strict
  plurisubharmonicity (`Complex/Pseudoconvex/Strong.lean`), and Cerf genericity
  (`Geometry/Manifold/Morse/Cerf/Generic.lean`).
- Mathlib: `Manifold.IsSmoothEmbedding`, `SmoothPartitionOfUnity`,
  `IsClosed.exists_contMDiffMap_eqOn`, `Real.smoothTransition`.

## Issues

In this order; each is one pull request of a few hundred lines.

1. `Geometry/Manifold/Domain/Basic.lean`: the two predicates, their
   API, the regular sublevel and transverse-cut examples, and dimension
   zero.
2. The global defining function
   `IsDomainWithBoundary.exists_isRegularValue_preimage_Iic_eq`, in the same
   file (after 1).
3. `Geometry/Manifold/ContMDiff/Near.lean` (after 1).
4. `Geometry/Manifold/Complex/SteinDomain/Basic.lean`, with the milestone
   (after 1 and 3).
5. `Geometry/Manifold/Complex/SteinDomain/Deformation.lean`: the predicate
   for `J`, the family and the relation with `refl` and `symm` (after 4).
6. In the same file, `trans` and the criterion (after 5).
7. `Geometry/Symplectic/Weinstein/Deformation.lean` (independent of 1–6).
8. `Geometry/Manifold/Morse/BirthDeath/Family.lean` (independent).
9. `Geometry/Symplectic/Weinstein/OfSteinDomain.lean` (after 4, 6, 7 and 8).

## References

* [E. Giroux, J. Pardon, *Existence of Lefschetz fibrations on Stein and
  Weinstein domains*][GirouxPardon2017], Geom. Topol. 21 (2017),
  Definitions 1.3 and 1.8 and §6.1; read in arXiv:1411.6176v3.
* R. T. Seeley, *Extension of C∞ functions defined in a half space*, Proc.
  Amer. Math. Soc. 15 (1964), through Tau Ceti's extension theorem.
* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Proposition 5.47
  and Theorem 5.48 (regular domains and their defining functions).
