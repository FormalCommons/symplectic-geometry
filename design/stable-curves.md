# Stable curves

This is the detailed design of part 72 of `DESIGN.md`, *Stable curves*. The
part has no milestone. It builds the spaces $\overline{\mathcal M}_{0,L}$ of
stable genus-zero curves whose marked points are labelled by a finite type
$L$, their universal curves and the maps that forget marked points, as
compact metrizable spaces, and it identifies their points with isomorphism
classes of stable trees of spheres. *Floer trajectories* (part 73) uses
them in the Gromov topology (`96N76`, `4YYDM@2`) and in the Hausdorff
property (`F4NH9`, `T14QM@1`). The last section, *Smooth structure and the charts
`CurveChart 0 2 r`*, makes them smooth charts of genus-zero curves for
*Hamiltonian Floer cohomology* (#22569). The construction by cross ratios follows
McDuff–Salamon [McDuffSalamon2012], Appendix D, which the plan suggests for
a formalization in the sources of *Gromov topology on the space of Floer
trajectories* (`QKXJT`).

Paths of new files are under `SymplecticGeometry/`. Tau Ceti paths are
relative to `.lake/packages/TauCeti/TauCeti/`. Every Tau Ceti declaration
named below was checked against Tau Ceti `ee9a02b7a01f`, the version pinned
when this file was written, and those of the last section against
`9417c6f053b8`. All new
declarations are in the namespace `SymplecticGeometry.StableCurve`, except
where the last section gives another.

## Notation

- $S^2$ is `OnePoint ℂ`, with Tau Ceti's analytic manifold structure
  (`Geometry/Manifold/Instances/OnePoint/Basic.lean`) and the Möbius action
  of `PSL(2, ℂ)`.
- $L$ is a finite type of labels, `[Fintype L] [DecidableEq L]`. The plan's
  $\overline{\mathcal M}_{0,N}$ is $L=$ `Fin N`; the curves of *Floer
  trajectories*, whose marks are the two ends and $r$ further points, use
  $L=$ `Fin 2 ⊕ Fin r`. Labels rather than $\{1,\dots,N\}$ make the maps
  that forget points maps along embeddings `e : L' ↪ L`, with no
  renumbering.
- A *quadruple* is an embedding `q : Fin 4 ↪ L`, four distinct labels in
  order. The ambient space is `(Fin 4 ↪ L) → OnePoint ℂ`, a finite product
  of spheres.
- `cr a b c d` is Tau Ceti's `OnePoint.crossRatio a b c d`, the image of
  `d` under the Möbius map that sends `a`, `b`, `c` to `0`, `1`, `∞`.
  McDuff–Salamon normalize the cross ratio of $(z_1,z_2,z_3,z_4)$ so that
  $z_4\mapsto w$ sends $z_1,z_3,z_2$ to $0,1,\infty$; their $w_{ijkl}$ is
  `cr z_i z_k z_j z_l`. The library uses Tau Ceti's normalization
  throughout and translates the book's formulas by this permutation. No
  milestone depends on the choice.

## What there is, and what is missing

Tau Ceti has the cross ratio on the sphere, the Möbius group, and the
topological and combinatorial theory of nodal curves presented by their
normalizations. Its scheme-theoretic curves (`AlgebraicGeometry/Curves/`
outside `NodalGluing/` and `DualGraph/`: prestable and stable families over
schemes, stable maps, stable reduction) have no moduli space and no
analytic topology, so the part does not use them. Neither Mathlib nor Tau
Ceti has $\overline{\mathcal M}_{0,N}$.

- **Cross ratio.** `OnePoint.crossRatio` with its invariance
  `OnePoint.crossRatio_psl_smul`, the classification of ordered quadruples
  of distinct points up to Möbius maps `OnePoint.crossRatio_eq_crossRatio_iff`,
  the anharmonic relations, and its values at coincident points
  (`Topology/Compactification/OnePoint/CrossRatio/Basic.lean`); its
  continuity on quadruples of distinct points, `OnePoint.continuousOn_crossRatio`
  (`Geometry/Manifold/Instances/OnePoint/Quadruple/Basic.lean`).
- **Möbius maps.** The homeomorphism of `PSL(2, ℂ)` with the triples of
  distinct points, `OnePoint.pslHomeomorphDistinctTriples`
  (`DistinctTriples.lean`); the biholomorphisms of the sphere are the
  Möbius maps, `OnePoint.pslContinuousMulEquivDiffeomorph`
  (`BiholomorphismGroup.lean`); second countability through
  `OnePoint.diffeomorphProjectivization`.
- **Nodal curves** (`AlgebraicGeometry/Curves/NodalGluing/`, in the
  namespace `TauCeti.NodalGluing`). Gluing data `FlagPairData ι Flag X`
  for components `X i` and nodes indexed by `Flag`, the glued space
  `GluedCurve d` with its node set `nodeSet d`, marks `Marking d L` with
  the special points of a component `Marking.specialPoints` and
  `Marking.reindex` (`Basic.lean`); isomorphisms `Iso I n d d'`, given on
  the normalizations, with `Iso.gluedCurveHomeomorph` (`Iso.lean`); curves
  with ordered and unordered (auxiliary) marks, `AuxiliaryIso`,
  `AuxiliaryAut`, its subgroup `AuxiliaryAut.ordered` of automorphisms that
  fix every label, and the bundled `AuxiliaryMarkedCurve`
  (`AuxiliaryMarks.lean`); finiteness of automorphisms read off the
  components, `AuxiliaryAut.finite_ordered_iff` and
  `AuxiliaryAut.finite_ordered_iff_forall_two_lt_encard`
  (`FiniteAutomorphisms.lean`), and `AuxiliaryAut.two_lt_encard_specialPoints`
  (`UnstableComponent.lean`); the Serre graph `serreGraph d` and its
  `IsTree` (`SerreGraph.lean`, `ComponentCount.lean`); connectedness,
  `connectedSpace_gluedCurve_iff` (`Connected.lean`); the contraction of a
  tail or a bridge after a mark is forgotten,
  `FlagPairData.deleteComponent`, `contractTailMap`, `Marking.contractTail`,
  `FlagPairData.contractBridge`, `contractBridgeMap`,
  `Marking.contractBridge` (`Contraction.lean`); holomorphy of a
  node-preserving homeomorphism, `mdifferentiable_liftHomeomorph`
  (`HolomorphicLift.lean`); the dual graph `dualGraph` (`DualGraph.lean`).
- **Dual graphs.** `TauCeti.DualGraph` with `IsStable`,
  `arithmeticGenus` and `reindex`
  (`AlgebraicGeometry/Curves/DualGraph/Basic.lean`).
- **Topology.** Mathlib's `closure`, compactness of closed subsets of a
  compact space, and Urysohn's metrization theorem
  `TopologicalSpace.metrizableSpace_of_t3_secondCountable`.

What is missing is the space $\overline{\mathcal M}_{0,L}$ itself, the
cross ratios of a nodal curve, the two directions of the identification of
the space with isomorphism classes of stable trees, and the universal curve.

## Decisions

1. **The space is a closure.** For a configuration
   `p : L ↪ OnePoint ℂ` of distinct points, let
   `crossRatios p : (Fin 4 ↪ L) → OnePoint ℂ` be the map
   `q ↦ cr (p (q 0)) (p (q 1)) (p (q 2)) (p (q 3))`. The library defines
   `moduliSet L` as the closure of the range of `crossRatios`, intersected
   with the condition `3 ≤ Fintype.card L` (so that it is empty when there
   are no stable curves), and `Moduli L` as its subtype. It is compact,
   Hausdorff and metrizable at once, as a closed subset of a finite product
   of spheres; the plan asks for no more structure on it. McDuff–Salamon
   define $\overline{\mathcal M}_{0,n}$ as the set of isomorphism classes
   of stable trees and prove that the cross ratios embed it as a closed
   subset in which the configurations are dense. The library proves the
   same, as the bijection of decision 3, so the two definitions agree; the
   closure makes the topology and compactness free and leaves the analytic
   work to two theorems.
2. **Forgetting points is a projection.** For `e : L' ↪ L` the map
   `forget e` sends `w` to `fun q ↦ w (q.trans e)`. It is continuous by
   definition, and it maps `moduliSet L` into `moduliSet L'` because it
   maps the range of `crossRatios` into the range (by `p ↦ e.trans p`) and
   closures into closures. Stabilization, the contraction of the
   components that become unstable, needs no definition on the space; it
   appears only on trees (decision 5).
3. **Points are trees of spheres.** A nodal genus-zero curve with marks in
   $L$ is Tau Ceti's gluing data with every component the sphere:
   `TreeCurve L` bundles finite types `V` and `Flag` (in `Type`), gluing
   data `data : FlagPairData V Flag (fun _ ↦ OnePoint ℂ)`, marks
   `marking : Marking data L`, and the condition that `serreGraph data` is
   a tree. Stability, `TreeCurve.IsStable`, is that every component has at
   least three special points (`Marking.specialPoints`), which by
   `AuxiliaryAut.finite_ordered_iff_forall_two_lt_encard` is the finiteness
   of the automorphisms that fix every mark. An isomorphism,
   `TreeCurve.Iso C C'`, is a Tau Ceti `Iso 𝓘(ℂ) ∞ C.data C'.data` that
   carries the mark of each label to the mark of the same label; if Tau
   Ceti's `AuxiliaryIso` with no auxiliary labels serves through
   `Marking.reindex`, the issue uses it instead of the structure. The
   *cross ratios* of a stable tree are defined through projections: for a
   component `v` and a label `i`, `C.pointToward v i` is the mark of `i` if it
   lies on `v`, and otherwise the flag point on `v` of the node that leads
   from `v` towards the component of `i`. For a quadruple `q`,
   `C.crossRatios q` is the cross ratio of the four projections onto a
   component on which at least three of them are distinct; such a
   component exists (the median of the components of `q 0`, `q 1`, `q 2`
   in the tree), and the value does not depend on the choice. Where two
   of the projections coincide, Tau Ceti's `cr` already gives the value
   of the limit when the coincidence involves the fourth point, and
   `crossRatioOfPair` gives it for the other three pairs ($\infty$, $1$
   and $0$ for the positions $\{0,1\}$, $\{0,2\}$ and $\{1,2\}$), which is
   the continuous extension of `cr` to quadruples with exactly one
   coincidence. The theorems that identify the space are
   `TreeCurve.crossRatios_mem_moduliSet` (every stable tree is a limit of
   configurations, by smoothing its nodes) and
   `TreeCurve.exists_crossRatios_eq` (every point of `moduliSet L` is the
   cross-ratio vector of a stable tree), with
   `TreeCurve.nonempty_iso_iff_crossRatios_eq` (two stable trees are
   isomorphic exactly when their cross ratios agree). Together they give
   `TreeCurve.isoClassEquiv L`, a bijection from the isomorphism classes
   of stable trees to `Moduli L`. These are the results of McDuff–Salamon,
   Appendix D, on the description of the compactification by cross
   ratios; the library proves them by their route: the reconstruction of
   the tree from the cross ratios that take the values $0$, $1$,
   $\infty$, and the convergence of configurations to trees by bubbling
   of points.
4. **The universal curve is the space with one more point.** The universal
   curve over `Moduli L` is `Moduli (Option L)` with
   `proj := forget Embedding.some`, as in McDuff–Salamon. The marks are
   the sections `markSection i : Moduli L → Moduli (Option L)`: the new
   point `none` collides with the mark `i`, so `markSection i w` takes on
   a quadruple without `none` the value of `w`, on a quadruple with `none`
   but not `i` the value of `w` at the quadruple with `none` replaced by
   `i`, and on a quadruple with both the value of `crossRatioOfPair` or of
   `cr` at the coincidence of their positions. It is continuous by its
   formula, and lies in `moduliSet` as the limit of configurations in which
   the new point tends to the mark. The fibre of `proj` over the class of a
   stable tree `C` is homeomorphic to the glued curve:
   `TreeCurve.fiberHomeomorph C : GluedCurve C.data ≃ₜ proj ⁻¹' {C.toModuli}`,
   which sends a point that is not special to the tree with that point as
   the mark `none`, and a mark or a node to the tree with a new component
   that carries `none` and the two branches there. It sends the mark of
   `i` to `markSection i C.toModuli`.
5. **Forgetting points on trees.** `TreeCurve.forget e C` is the
   stabilization of `C` after the marks outside the range of `e` are
   forgotten: it contracts tails with at most one remaining mark and
   unmarked bridges, one at a time, with Tau Ceti's `Marking.contractTail`
   and `Marking.contractBridge`, until the curve is stable. The composite
   of Tau Ceti's `contractTailMap` and `contractBridgeMap` is the
   contraction `TreeCurve.contraction e C : GluedCurve C.data →
   GluedCurve (C.forget e).data`. Its cross ratios are those of `C` on the
   remaining labels, `TreeCurve.crossRatios_forget`, so
   `forget e C.toModuli = (C.forget e).toModuli`. On universal curves,
   `forget (Option.map e)` covers `forget e`, and on the fibre of a tree it
   is the contraction: `TreeCurve.forget_fiberHomeomorph`.
6. **What *Floer trajectories* needs besides.** The proof of the
   Hausdorff property (`T7W5B`) uses that points of a fibre that are not
   nodes can be followed into nearby fibres, that contracting nothing is
   an open condition, and the compactness and the contraction maps above.
   The part states the first as `isOpenMap_proj_restrict_nodeLocusCompl`:
   `proj` restricted to the open complement of `nodeLocus L` is an open
   map, where `nodeLocus L` is the set of points of `Moduli (Option L)`
   whose tree carries `none` on a component with no other mark and two
   nodes (the images of nodes under `fiberHomeomorph`). The second is
   `isOpen_setOfPred_injective_contraction`: the set of `w : Moduli L`
   over which the contraction of a representing tree is injective (no
   component is contracted) is open. The metrics, graphs and Hausdorff
   distances of the Gromov topology are *Floer trajectories*' own.
7. **Folder.** The spaces are built without a manifold structure, and the
   smooth structure of the last section is put on them afterwards, by
   cross ratios, so the folder is not `Geometry/Manifold/`. They are built from Tau Ceti's
   `AlgebraicGeometry/Curves/NodalGluing/` and `DualGraph/`, whose analytic
   nodal curves they extend, so the part's folder is
   `AlgebraicGeometry/Curves/StableCurve/`, the place in Tau Ceti where the
   files could move unchanged.
8. **The Deligne–Mumford spaces of higher genus are not built.** The plan
   takes the existence of $\overline{\mathcal M}_{g,n}$ as a complex
   orbifold with its universal curve as given (the sources of *Implicit
   atlas on the space of stable maps*, `6BGWG`), and Pardon quotes it
   [Pardon2016]; building it would need the deformation theory of nodal
   curves and the gluing of their unfoldings, far beyond what the items
   ask. What *Gromov–Witten atlas* uses of it is the data of item 4 of
   its thickening data (`Q40JG`, `KS994@1`): a manifold with a finite
   group action, a family of nodal curves over it, and an orbifold chart
   of $\overline{\mathcal M}_{g,n+r}/S_r$. The nodal curves of type
   $(g,n)$ with $r$ unordered extra marks are already Tau Ceti's: an
   `AuxiliaryMarkedCurve 𝓘(ℂ) ∞ (Fin n) (Fin r)` with finitely many compact
   connected Riemann surfaces as components and a connected glued curve,
   of arithmetic genus `(dualGraph g m).arithmeticGenus` for the
   component genera `g` (Tau Ceti's `surfaceGenus`), with isomorphisms
   `AuxiliaryIso`, whose permutations of the extra marks give the quotient
   by $S_r$, and stable when its dual graph is (`TauCeti.DualGraph.IsStable`). So this
   part adds no higher-genus definition. The design of *Gromov–Witten
   atlas* (#17340) defines the families and charts with the thickening data
   that use them and takes their existence as a hypothesis of its
   milestones; as the closing paragraph of `DESIGN.md`'s section on the
   items of #17329 says, the pull request that states those milestones
   adds the entry to `ERRATA.md`. In genus zero, *Gromov–Witten atlas* may
   use the trees of decision 3 for its curves.

## Files and their contents

All files are under `SymplecticGeometry/AlgebraicGeometry/Curves/StableCurve/`.

### `Moduli.lean`

- `crossRatios (p : L ↪ OnePoint ℂ) : (Fin 4 ↪ L) → OnePoint ℂ`, with
  `crossRatios_apply` and invariance under Möbius maps,
  `crossRatios_smul` (from `OnePoint.crossRatio_psl_smul`).
- `OnePoint.crossRatioOfPair` (decision 3), outside this folder in
  `SymplecticGeometry/Geometry/Manifold/Instances/OnePoint/Quadruple/Coincidence.lean`;
  `OnePoint.tendsto_crossRatio_crossRatioOfPair`, the lemma that it is
  the limit of `cr` at a quadruple with exactly one coincidence, is in
  `SymplecticGeometry/Geometry/Manifold/Instances/OnePoint/Quadruple/Cluster.lean`,
  a special case of `OnePoint.tendsto_crossRatio_crossRatioOfPair_of_tendsto`.
- `moduliSet L : Set ((Fin 4 ↪ L) → OnePoint ℂ)` and
  `Moduli L := ↥(moduliSet L)`, with `moduliSet_def`, `isClosed_moduliSet`,
  `crossRatios_mem_moduliSet` (for `3 ≤ Fintype.card L`),
  `moduliSet_eq_empty_iff` (exactly when `Fintype.card L < 3`), and the
  instances `CompactSpace`, `T2Space`, `MetrizableSpace` on `Moduli L`.
- `smoothLocus L`, the range of `crossRatios` in `Moduli L`, with
  `dense_smoothLocus`.
- `forget (e : L' ↪ L) (h : 3 ≤ Fintype.card L') : Moduli L → Moduli L'`,
  with `forget_apply`, `continuous_forget`, `forget_refl`, `forget_trans`,
  `forget_crossRatios` and `surjective_forget` (a compact image that
  contains the dense smooth locus).
- `proj : Moduli (Option L) → Moduli L`, `forget Embedding.some`, and
  `markSection i` with `continuous_markSection`, `proj_markSection` and
  `disjoint_range_markSection` (sections of distinct marks are disjoint).

### `Tree.lean`

- `TreeCurve L` (decision 3), `TreeCurve.IsStable` with
  `isStable_iff_finite_ordered` (through
  `AuxiliaryAut.finite_ordered_iff_forall_two_lt_encard`), and
  `TreeCurve.Iso` with `refl`, `symm`, `trans`.
- `TreeCurve.ofConfig (p : L ↪ OnePoint ℂ)`, the curve with one component,
  stable when `3 ≤ Fintype.card L`.
- `TreeCurve.pointToward v i` with its characterization by the path in the tree,
  the existence of a component where three of four projections are
  distinct, and `TreeCurve.crossRatios` with the lemma that its value does
  not depend on that component.
- `crossRatios_ofConfig` and `crossRatios_eq_of_iso`.

### `Smoothing.lean`

- `TreeCurve.crossRatios_mem_moduliSet`: the cross ratios of a stable
  tree are a limit of configurations. The configurations place the
  components of the tree at scales that tend to zero around the nodes,
  following McDuff–Salamon. Defines `TreeCurve.toModuli`.

### `Reconstruction.lean`

- `TreeCurve.nonempty_iso_iff_crossRatios_eq`: the components, nodes and
  marks of a stable tree, up to isomorphism, are determined by which cross
  ratios take the values $0$, $1$, $\infty$, and the positions of the
  special points on each component by the other values
  (on each component, by `OnePoint.existsUnique_psl_smul_eq_of_injective` and
  `OnePoint.crossRatio_psl_smul`).

### `Compactness.lean`

- `TreeCurve.exists_crossRatios_eq`: every point of `moduliSet L` is the
  cross-ratio vector of a stable tree. A sequence of configurations whose
  cross ratios converge has, after renormalizing by Möbius maps on the
  clusters of points that come together, a stable tree as its limit.
- `TreeCurve.isoClassEquiv L`, from the setoid of isomorphism to
  `Moduli L`, with `isoClassEquiv_mk`.

### `Forget/Basic.lean`

- `TreeCurve.forget e C`, `TreeCurve.contraction e C`,
  `TreeCurve.crossRatios_forget`, `toModuli_forget`; the characterization
  of the contracted components is in `Forget/Components.lean`.

### `UniversalCurve.lean`

- `TreeCurve.fiberHomeomorph C`, `fiberHomeomorph_mark` (marks go to
  `markSection`), `nodeLocus L` with `isClosed_nodeLocus` and
  `fiberHomeomorph_symm_mem_nodeSet_iff` (the node locus meets the fibre
  in the image of the nodes).
- `TreeCurve.forget_fiberHomeomorph` (decision 5).

### `ProjOpen.lean`

- `isOpenMap_proj_restrict_nodeLocusCompl` (decision 6).

### `InjectiveContraction.lean`

- `isOpen_setOfPred_injective_contraction` (decision 6).

## What the part uses

Mathlib and Tau Ceti only (decisions 1–5): Tau Ceti's cross ratio, Möbius
maps and `NodalGluing`. It uses no other part, except in the last
section, which uses the merged curve charts of *Gromov–Witten atlas*
(`StableMap/DomainCurve.lean`, `StableMap/DeligneMumford.lean`,
`StableMap/ThreePointedSphere.lean`).

## What other parts take from it

- *Floer trajectories* (`Trajectory/`, `GromovTopology.lean`,
  `Hausdorff.lean`): `Moduli`, `proj`, `forget`, `markSection`,
  `TreeCurve` with `IsStable`, `toModuli`, `isoClassEquiv`,
  `fiberHomeomorph`, `forget_fiberHomeomorph`, `contraction`, compactness
  and metrizability, `isOpenMap_proj_restrict_nodeLocusCompl` and
  `isOpen_setOfPred_injective_contraction`. A marked trajectory's curve, with
  $x^\pm$ and the points $P$, is a `TreeCurve (Fin 2 ⊕ Fin r)`, and its
  graph lies in `Moduli (Option (Fin 2 ⊕ Fin r))` times the target through
  `fiberHomeomorph`.
- *Hamiltonian Floer cohomology* (`Cohomology/Atlas.lean`):
  `genusZeroChart`, `genusZeroChartPermEquiv`,
  `genusZeroChart_fibreIso_perm`, `surjective_classify_genusZeroChart`,
  `isGluingChart_genusZeroChart` and `CurveChart.IsGluingChart`.
- *Gromov–Witten atlas*: nothing of this part; it uses Tau Ceti's nodal
  curves in every genus, as decision 8 says.

## Building issues

In this order. All are sub-issues of #17345, *Build the part Stable
curves*. Sizes are estimates.

| # | Issue | Files | Blocked by | Size |
|---|---|---|---|---|
| 1 | The space $\overline{\mathcal M}_{0,L}$, forgetful maps, the universal curve and its sections | `Moduli.lean` | — | 350 |
| 2 | Stable trees of spheres, their isomorphisms and cross ratios | `Tree.lean` | 1 | 400 |
| 3 | Smoothing: the cross ratios of a stable tree lie in the space | `Smoothing.lean` | 2 | 350 |
| 4 | Reconstruction of a stable tree from its cross ratios | `Reconstruction.lean` | 2 | 450 |
| 5 | Every point of the space comes from a stable tree | `Compactness.lean` | 3, 4 | 450 |
| 6 | Forgetting marks on trees and the contraction map | `Forget/Basic.lean` | 2, 3 | 300 |
| 7 | The fibres of the universal curve | `UniversalCurve.lean` | 5, 6 | 400 |
| 8 | Openness of the projection off the nodes and of the locus where nothing is contracted | `UniversalCurve.lean` | 7 | 350 |

Issue 1 can start at once; issues 3 and 4 can run side by side once
issue 2 is merged, and issue 6 once issue 3 is.

## Smooth structure and the charts `CurveChart 0 2 r`

This section extends the part for #22569: the Floer milestones of
*Hamiltonian Floer cohomology* take no hypothesis on charts of genus-zero
curves, so the library builds, for every `r ≥ 1`, the chart
`CurveChart 0 2 r` given by the universal curve over
$\overline{\mathcal M}_{0,2+r}$ with its action of $S_r$, and proves of it
the two clauses of `Floer.GenusZeroChartHypothesis` (Decision 11 of
`design/hamiltonian-floer-cohomology.md`). It builds only what those
clauses and the structure `CurveChart` (`StableMap/DomainCurve.lean`) ask
for: a smooth real manifold structure on the base, a smooth real manifold
structure on the smooth locus of the total space adapted to the projection,
the complex structures of the fibres and the node charts. No complex
manifold structure on the base or on the total space is stated as a result,
although the charts below are complex coordinates and their transition maps
are rational in them.

### Decisions

9. **Charts by cross ratios, with independent gluing parameters.** Near
   the class of a stable tree `C`, the coordinates of `Moduli L` are
   cross ratios, as in McDuff–Salamon [McDuffSalamon2012], Appendix D:
   for each component `v` of `C`, three special points normalize the
   sphere of `v` (`normalizedCoords` of `Moduli.lean`, for a triple of
   labels whose projections onto `v` are distinct), and the positions of
   the other special points of `v` in that normalization are the
   coordinates along the stratum; for each node `e`, with labels `a`,
   `b` on one side of `e` and `c`, `d` on the other, its gluing
   parameter `t_e` is the image of `d` under the Möbius map that sends
   `a`, `b`, `c` to `∞`, `1`, `0` (a cross ratio of the four labels),
   which vanishes exactly where the node persists. There are
   `Fintype.card L - 3` of them in all (the stratum has complex dimension
   `card L - 3 - #nodes`). The inverse of a chart is the *plumbing* of
   `C` with independent parameters: the stratum coordinates move the
   special points of each component, and each node `e` with `t_e ≠ 0` is
   smoothed by the identification `z_e w_e = t_e` of discs around its two
   flag points, while a node with `t_e = 0` stays. This extends
   `Smoothing.lean`, which smooths every node with a nonzero parameter
   of its own, all tending to `0` for a limit argument. The cross
   ratios of the plumbed curve are rational functions of the parameters
   near `0`, with the values that
   `TreeCurve.crossRatios` gives at `t_e = 0`; this formula gives both
   that a chart is a homeomorphism of a neighbourhood of `C.toModuli` onto
   an open set of `ℂ^(card L - 3)` and that the transition maps of two
   charts are smooth, since each coordinate of one chart is a cross ratio,
   hence a rational function of the coordinates of the other with a
   denominator that does not vanish on the overlap. This is the route of
   McDuff–Salamon, Appendix D, done in coordinates; it needs no
   deformation theory.
10. **The models are Euclidean.** `Moduli L` is a `ChartedSpace` over
    `EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))`, through a fixed real
    linear isometry of `Fin m → ℂ` with `EuclideanSpace ℝ (Fin (2 * m))`.
    For `L = Fin 2 ⊕ Fin r` the dimension is equal, but not by definition,
    to `curveChartDim 0 2 r`, so the base of the chart is charted over
    `CurveChartModel 0 2 r` through the isometry that `finCongr` of that
    equality induces (Mathlib's `LinearIsometryEquiv.piLpCongrLeft`). For
    `card L = 3` the space is a point and the model is `ℝ⁰`.
11. **The total space is only charted off the nodes.** `CurveChart` asks
    for a Hausdorff total space `X` and a manifold `Y`, its smooth locus,
    modelled on `ModelProd (CurveChartModel 0 2 r) ℂ`. The library takes
    `X := Moduli (Option L)` with `proj` and `Y` the open complement of
    `nodeLocus L` (`UniversalCurve.lean`), with charts of product form:
    the chart of the base at `proj x` composed with `proj`, and one fibre
    coordinate, the cross ratio of the new label `none` with three labels
    whose projections onto the component of `x` are distinct. In these
    charts `proj` is the first projection, so it is a smooth submersion,
    and the transition maps are Möbius maps in the fibre coordinate with
    coefficients smooth in the base, so the complex structure of the
    fibres is multiplication by `i` on the second factor. No manifold
    structure is put on `Moduli (Option L)` as a whole, though it is the
    space of decision 10 for `Option L`; nothing needs the comparison.
    At a point of `nodeLocus L` over a node `e` of the fibre, with the
    labels `a`, `b`, `c`, `d` of `t_e`, let `z` be the image of
    `none` under the Möbius map that sends `a`, `b`, `c` to `∞`, `1`,
    `0`, and `w` its image under the one that sends `c`, `d`, `a` to
    `∞`, `1`, `0`. In the plumbing these are the coordinates `u` and
    `v = t_e / u` of the two discs, so `z w = t_e` on a neighbourhood: this is the node chart that
    `NodalCurveFamily.exists_nodeChart` asks for, with the `t` of the
    base chart of decision 9. It is the local model of a node that
    Robbin–Salamon [RobbinSalamon2006] use in their construction of
    universal unfoldings (the proof of Theorem 5.6, in their Section 15):
    a base made of the stratum and one disc parameter per node, over
    which the family is `x y = z` near that node.
12. **The group acts by relabelling.** `Equiv.Perm (Fin r)` acts on
    `Moduli (Fin 2 ⊕ Fin r)` by `γ • w := forgetHomeomorph (σ γ⁻¹) _ w`,
    where `σ γ := Equiv.sumCongr (Equiv.refl _) γ`, and on
    `Moduli (Option (Fin 2 ⊕ Fin r))` through `Equiv.optionCongr (σ γ⁻¹)`.
    So the auxiliary marks of `γ • w` are those of `w` permuted, the mark
    `i` going to `γ i`. A relabelling permutes the cross ratios, so in the
    charts of decision 9 it is a rational map, and it is smooth on the
    base and on `Y`. It need not be free: for `r = 2` the base is the
    sphere and the swap is `z ↦ 1/z` in the coordinate of the marks
    `(0, ∞, 1, z)`, with two fixed points; `CurveChart` allows this.
13. **The fibres are the trees.** `CurveChart.fibre b` must be an
    `AuxiliaryMarkedCurve.{0, 0, 0} 𝓘(ℂ) ∞ (Fin 2) (Fin r)`. The library
    takes a stable tree that represents `b` (`exists_toModuli_eq`,
    `Compactness.lean`), read as a curve with the ordered marks `Fin 2`
    and the auxiliary marks `Fin r` (`TreeCurve.toAuxiliaryMarkedCurve`, which
    exists in `StableMap/TreeCurve.lean` with
    `TreeCurve.IsStable.isStableDomainCurve`).
    Its glued curve is the fibre by `TreeCurve.fiberHomeomorph`, and its
    marks go to `markSection` (`fiberHomeomorph_mark`). The arrow
    `fibreIso γ b` is the unique isomorphism of stable trees
    (`TreeCurve.Iso.subsingleton_of_isStable`) from the tree of `b` with
    its labels permuted by `σ γ` to the tree of `γ • b`, which exists by
    `nonempty_iso_iff_toModuli_eq`. The two axioms of `CurveChart` on
    orbits and stabilizers follow from that uniqueness: an isomorphism of
    fibres that may permute the auxiliary marks by `γ` is an isomorphism
    of labelled trees after relabelling by `σ γ`, so it exists exactly
    when `γ • b = b'`, and it is unique for its permutation; hence the
    map from the stabilizer of `b` to the automorphisms of the fibre is
    bijective. A permutation that moves an auxiliary mark acts by a
    nontrivial automorphism, as `exists_smul_ne_of_ne_one` of
    `DeligneMumford.lean` needs, also at a fixed point of the base.
14. **`classify` is onto by uniformization in genus zero.** A stable
    curve of genus zero with these marks has arithmetic genus `0`, so its
    dual graph is a tree and every component has `surfaceGenus` zero,
    since Tau Ceti's arithmetic genus is the sum of the genera of the
    components and the first Betti number of the graph
    (`TauCeti.DualGraph.arithmeticGenus_def`); this is
    Robbin–Salamon's Remark 3.9. Each component is then
    biholomorphic to `OnePoint ℂ` by Tau Ceti's
    `TauCeti.RiemannSurface.surfaceGenus_eq_zero_iff_nonempty_diffeomorph_onePoint`,
    as the library already uses it in
    `Analysis/Complex/RiemannSurface/Genus.lean`, so the curve is
    isomorphic to the curve of a stable tree, whose class is a point of
    the base. No new uniformization is needed. Surjectivity and the axiom
    on orbits give the continuous bijection `classifyQuotient` onto
    `curveModuli 0 2 r`; neither clause asks for a continuous inverse, and
    the library does not prove one.
15. **The gluing clause is a condition on the chart.**
    `CurveChart.IsGluingChart c : Prop`, for `c : CurveChart g n r`, is
    in `Geometry/Symplectic/StableMap/GluingChart.lean`, next to
    `CurveChart.HasUnfoldings`, since it depends only on the chart; it
    replaces the `Floer.IsGluingChart` of the former Decision 11. It
    states what is new over the fields of `CurveChart`, where every chart
    already has node charts `z w = t(b)` (`NodalCurveFamily.exists_nodeChart`):
    - *Remarking.* For every `b₀ : c.B`, a remarking at `b₀`
      (`CurveChart.Remarking c b₀`, a structure): an open set `U` of
      pairs `(b, y)` of a base point and a tuple `y : Fin r → c.Y`,
      containing `b₀` with the auxiliary marks over `b₀`, whose pairs
      with `y` in the fibre over `b`, pairwise distinct and off the
      ordered marks (`CurveChart.newMarkPositions c r` of
      `StableMap/Transition.lean`, a set of pairs, since
      for `r = 0` the tuple does not give the fibre; points of `Y` are off
      the nodes, so the marks are in the smooth locus), carry a base point
      `base (b, y) : c.B` and a map `move (b, y) : c.X → c.X` from the
      fibre over `b` to the fibre over `base (b, y)`. On that set, `base`
      is smooth (`ContMDiffOn` for the product manifold
      `c.B × (Fin r → c.Y)`); `move (b, y)` restricted to the fibre is the
      homeomorphism of an arrow of curves,
      from the curve with its auxiliary marks moved to `y` to
      `c.fibre (base (b, y))`, read through `fibreHomeomorph`;
      `move (b, y) x`, lifted to `Y` (`moveLift`), is smooth in
      `((b, y), x)` off the nodes, and continuous through the nodes; and
      at `b₀` with its marks, `base` is `b₀` and `move` the identity.
    - *Gluing coordinates.* For every `b₀ : c.B`, with the nodes
      `x₁, …, x_k` of its fibre, there are node charts at them, in the
      form of `NodalCurveFamily.exists_nodeChart`, with functions `t_j`,
      and a smooth map `s` from a neighbourhood of `b₀` to
      `EuclideanSpace ℝ (Fin (curveChartDim g n r - 2 * k))` such that the
      map `b ↦ (s b, t₁ b, …, t_k b)` has a bijective `mfderiv` at `b₀`:
      the gluing parameters, with coordinates along the stratum, are a
      smooth chart of the base near `b₀`.
    - *Smooth lifts.* For every `b : c.B`, `c.normalizationLift b` is
      `ContMDiffOn` off `flagPointSet (c.fibre b).data`. The fields of
      `CurveChart` make it only differentiable there
      (`CurveChart.normalizationLift_spec`), and the library otherwise
      gets its smoothness only from an unfolding
      (`CurveChart.Unfolding.contMDiffAt_normalizationLift`).
    `CurveChart.IsGluingChart.hasUnfoldings`: a chart with remarkings and
    smooth lifts has unfoldings. A remarking at `b`, restricted to tuples
    in the fibre over `b`, is precomposed with `normalizationLift b` on
    positions in the normalization; by the third clause this composite is
    smooth, which gives `contMDiff_base` and
    `contMDiffOn_normalizationLift_iso` of `CurveChart.Unfolding`. So the
    gluing proposition and the covering clause need no separate
    `HasUnfoldings`. The predicate has its example in the same file:
    `threePointedSphereChart` (`StableMap/ThreePointedSphere.lean`)
    satisfies it, with no auxiliary marks and no nodes; its lift
    `z ↦ (b, z)` is smooth.
16. **The proofs for the universal curves are in coordinates.** Remarking
    is a formula in cross ratios: for a tuple `y` in the fibre over `b`,
    `base y` is the point of `Moduli (Fin 2 ⊕ Fin r)` whose cross ratio at
    a quadruple of labels is the cross ratio, in the fibre over `b`, of
    the ordered marks and the points `y` in place of the auxiliary marks;
    `move y x` is the same with `x` as the mark `none`. In the charts of
    decision 11 each of these cross ratios is a rational function of the
    base coordinates of `b` and the fibre coordinates of the points, with
    a nonvanishing denominator near `b₀`, so `base` and `move` are smooth
    jointly off the nodes; continuity through the nodes is that of the
    cross ratios in the node charts. The gluing coordinates are the charts
    of decision 9, whose node coordinates are the `t` of the node charts
    of decision 11. The smooth lifts hold because off the flag points the
    lift is fixed by the fibre homeomorphism (the inclusion of the smooth
    locus is injective), and in the product charts of decision 11 it is
    the inclusion of the slice over `b`, with the coordinate of a
    component as fibre coordinate. The library therefore does not use
    Robbin–Salamon's theorems on universal unfoldings
    ([RobbinSalamon2006], Theorems 5.4–5.6: an unfolding is universal
    exactly when it is infinitesimally universal, a pseudomorphism into
    such an unfolding is holomorphic, and a marked nodal curve has one
    exactly when it is stable). In the analytic model they would give
    the joint smoothness of the remarking from the universality of the
    family. Their Example 6.7 says that the
    projection from $\overline{\mathcal M}_{0,n+1}$ to
    $\overline{\mathcal M}_{0,n}$, with the complex structure that the
    cross ratios of McDuff–Salamon give, is a universal family, without
    a proof in that paper; here that fact is replaced by the computation
    above. From Robbin–Salamon the design takes Remark 3.9 (decision 14)
    and the form of the base and of the family near a node (decision 11),
    which decision 9 proves for the cross-ratio charts.

### Files

New files under `AlgebraicGeometry/Curves/StableCurve/Smooth/`, unless
another path is given, in the namespace `SymplecticGeometry.StableCurve`,
except `GluingChart.lean`.

- `Smooth/Plumbing.lean`: `TreeCurve.plumb C hC s t`, the plumbing of
  decision 9 with stratum parameters `s` and gluing parameters
  `t : C.Flag → ℂ` (one per node, `C.Flag` being the type of nodes) of a
  stable tree `C` (`hC : C.IsStable`), and `TreeCurve.crossRatios_plumb`: its
  cross ratios as rational functions of `(s, t)` near `0`, equal to
  `C.crossRatios` at `(0, 0)`.
- `Smooth/Chart.lean`: `TreeCurve.chartLabels C hC` (the triples and
  quadruples of labels of decision 9), `crossRatioChart C : Moduli L → (Fin
  (card L - 3) → ℂ)`, and `crossRatioChart_plumb`,
  `plumb_crossRatioChart`: the chart is a homeomorphism of a neighbourhood
  of `C.toModuli` onto an open set, with the plumbing as inverse.
- `Smooth/Moduli.lean`: the `ChartedSpace` and `IsManifold 𝓘(ℝ, _) ∞`
  instances on `Moduli L` (decision 10), with
  `contMDiffOn_crossRatio`: every coordinate `w ↦ w q` is smooth where
  it is finite, and `contMDiff_forgetHomeomorph`.
- `Smooth/UniversalCurve.lean`: `curveSmoothLocus L`, the subtype of the
  complement of `nodeLocus L`, with its product charts (decision 11),
  `isSubmersion_proj_curveSmoothLocus`,
  `contMDiff_markSection_curveSmoothLocus` (the sections land in it), the
  vertical complex structure and its smoothness.
- `Smooth/NodeChart.lean`: the node charts at `nodeLocus L`
  (decision 11) and `nodalCurveFamily L : NodalCurveFamily _ (Moduli L)
  (Moduli (Option L)) (curveSmoothLocus L)`.
- `Smooth/Remark.lean`: `remarkBase`, `remarkMove` (decision 16), their
  smoothness off the nodes and continuity through them.
- `Geometry/Symplectic/StableMap/TreeCurve.lean`, which exists: add
  `exists_treeCurve_iso_of_isStableDomainCurve` (decision 14), the
  converse of the conversion that the file has.
- `Geometry/Symplectic/StableMap/GluingChart.lean`:
  `CurveChart.Remarking`,
  `CurveChart.IsGluingChart` (remarkings, gluing coordinates and smooth
  lifts `normalizationLift`), `CurveChart.IsGluingChart.hasUnfoldings`
  and `isGluingChart_threePointedSphereChart` (decision 15), in the
  namespace `SymplecticGeometry`.
- `Geometry/Symplectic/StableMap/GenusZeroChart/Basic.lean`:
  `genusZeroChart r : CurveChart 0 2 r` for `1 ≤ r` (decisions 12 and
  13), whose group is `Equiv.Perm (Fin r)`; the equivalence that the
  covering clause asks for, `genusZeroChartPermEquiv r :
  (genusZeroChart r).Γ ≃* Equiv.Perm (Fin r)`, with
  `genusZeroChart_fibreIso_perm : ((genusZeroChart r).fibreIso γ b).perm =
  genusZeroChartPermEquiv r γ`; and `surjective_classify_genusZeroChart`
  (decision 14).
- `Geometry/Symplectic/StableMap/GenusZeroChart/Gluing.lean`:
  `isGluingChart_genusZeroChart` (decision 16), and with
  `IsGluingChart.hasUnfoldings`, `hasUnfoldings_genusZeroChart`.

The names may change in review where a statement reads better under
another; the declarations of `GluingChart.lean` and `GenusZeroChart/`
are the ones *Hamiltonian Floer cohomology* uses.

### Building issues of the smooth charts

In this order, as sub-issues of #22569. Sizes are estimates.

| # | Issue | Files | Blocked by | Size |
|---|---|---|---|---|
| 9 | Plumbing of a stable tree with independent gluing parameters | `Smooth/Plumbing.lean` | — | 450 |
| 10 | Cross-ratio charts and their inverses | `Smooth/Chart.lean` | 9 | 450 |
| 11 | The smooth structure of `Moduli L` and smooth relabelling | `Smooth/Moduli.lean` | 10 | 350 |
| 12 | The smooth locus of the universal curve, the projection, the sections and the fibre structure | `Smooth/UniversalCurve.lean` | 11 | 450 |
| 13 | Node charts and the family of nodal curves | `Smooth/NodeChart.lean` | 12 | 400 |
| 14 | Stable genus-zero curves are trees | `StableMap/TreeCurve.lean` | — | 300 |
| 15 | The gluing condition on charts | `StableMap/GluingChart.lean` | — | 300 |
| 16 | The chart `genusZeroChart r` and its covering clause | `StableMap/GenusZeroChart/Basic.lean` | 13, 14 | 450 |
| 17 | Remarking the universal curve | `Smooth/Remark.lean` | 12 | 400 |
| 18 | The gluing condition for `genusZeroChart r` | `StableMap/GenusZeroChart/Gluing.lean` | 13, 15, 16, 17 | 350 |

Issues 9, 14 and 15 can start at once. Two issues of *Hamiltonian Floer
cohomology* use `CurveChart.IsGluingChart`, so they wait for issue 15:
#17495 (`Gluing/LocalModel.lean`, row 8 of its table) and #17498
(`Cohomology/Atlas.lean`, row 9). Row 23 of that table,
`Floer.genusZeroCharts` and
`Floer.genusZeroChartHypothesis_genusZeroCharts` in
`Cohomology/Atlas.lean` (Decision 11 there), waits for issues 16 and 18
and for #17498. The open issues that state the four Floer milestones in
their final form wait for row 23: #17504 (`Cohomology/Basic.lean`),
#17517 (`SmallHamiltonian.lean`), #17523 (`Calculation.lean`) and
#17527 (`Floer/Arnold.lean`). No other building issue of *Hamiltonian
Floer cohomology* waits for this part.

The split of #22569 along this table also creates the issue of row 23,
as a sub-issue of #22569: #17353 has already been split, and its job
does not come back for that row. The split sets issue 15 as a blocker of
#17495 and #17498, and the issue of row 23 as a blocker of #17504,
#17517, #17523 and #17527.

## References

* [D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*,
  2nd ed.][McDuffSalamon2012], Appendix D (stable curves of genus zero and
  their description by cross ratios).
* [J. Pardon, *An algebraic approach to virtual fundamental
  cycles on moduli spaces of pseudo-holomorphic curves*][Pardon2016],
  Section 9.2 (the use of Deligne–Mumford spaces in the atlas on stable
  maps).
* [J. W. Robbin, D. A. Salamon, *A construction of the Deligne–Mumford
  orbifold*][RobbinSalamon2006], arXiv:math/0407090 (the local model of a
  node and the gluing parameters as coordinates of the base).
