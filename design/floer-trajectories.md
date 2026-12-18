# Floer trajectories

The detailed design of part 73 of `DESIGN.md`, *Floer trajectories*. It
covers four items of #17329:

- *Thickened moduli spaces of Floer trajectories* (`4CBV7`, `D7YBY@4`), a
  definition;
- *Gromov topology on the space of Floer trajectories* (`96N76`,
  `4YYDM@2`), a definition;
- *The space of Floer trajectories is Hausdorff* (`F4NH9`, `T14QM@1`);
- *Compactness of the space of Floer trajectories* (`P9E7N`, `C2S2Q@1`).

The items cite Pardon [Pardon2016], Definitions 10.1.1–10.3.2, Pardon
[Pardon2019], Definition 2.23, Lemma 2.26, Theorem 2.27 and §2.10, and
Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder
[BourgeoisEliashbergHoferWysockiZehnder2003], Theorems 10.1 and 10.2. This
design compares the milestones with the plan's statements only: none of
the three sources was read for it, so their keys are under **Sources not
read** in the section `## Items of the plan` of `ERRATA.md`.

All Tau Ceti declarations named below were checked against the pinned
Tau Ceti `ee9a02b7a01f` and its Mathlib. Paths of Tau Ceti files are
relative to `.lake/packages/TauCeti/TauCeti/`; the library's files are under
`SymplecticGeometry/Geometry/Symplectic/Floer/Moduli/`, and their
declarations are in the namespace `SymplecticGeometry.Floer`.

Throughout, `M` is a closed symplectic manifold: a compact boundaryless
manifold modelled on `I : ModelWithCorners ℝ E E`, `[FiniteDimensional ℝ E]`,
`[T2Space M]`, with `ω : TauCeti.SmoothTwoForm I M` and `hω : ω.IsSymplectic`.
`M` is path-connected where a statement needs the torsor structure of caps
(as Tau Ceti's `CappedOrbit.action_vadd` does); the issues add
`[PathConnectedSpace M]` only there. The plan does not assume $M$
connected, so this is recorded as a `difference` in `ERRATA.md`
(*Capped orbits of Floer trajectories only on a connected manifold*). The dimension of `M` is `2n`, with
`n = finrank ℝ E / 2`.

## Signs: the plan against Tau Ceti

The plan's sign page (`RASC0`) defines $X_H$ by $\iota(X_H)\omega=-dH$.
Tau Ceti's `TauCeti.SmoothTwoForm.IsHamiltonianVectorField` and
`hamiltonianVectorField` use $\iota(X_H)\omega=dH$. So, as the conventions
of `DESIGN.md` say, the plan's $X_{H_t}$ is Tau Ceti's field of $-H_t$, and
every statement of this part is written for the plan's $H$, passing $-H$ to
Tau Ceti. With this one change:

- **The Floer equation.** The plan's equation
  $\partial_su+J(\partial_tu-X_{H_t}(u))=0$ is Tau Ceti's equation of a Floer
  cylinder (`Floer/CylinderAction.lean`, `Floer/Trajectory/Compactness/`) for
  the Hamiltonian $-H$, with the same $J$ and the same $(s,t)$. No
  reflection of the domain is needed.
- **The action.** Tau Ceti's capped action
  `TauCeti.Floer.CappedOrbit.action` is $\int D^*\omega+\int_0^1\mathrm{Ham}(t,x(t))\,dt$
  for a disc $D$ swept from its centre to $x$
  (`CappedOrbit.action_mk_homotopyClass`, `Floer/Cap/Orbit.lean`). With
  $\mathrm{Ham}=-H$ it is minus the plan's action
  $a(x,\bar x)=\int H_t(x)\,dt-\int\bar x^*\omega$, the discs having the
  same orientation. Tau Ceti's action increases along a Floer cylinder
  (`TauCeti.SymplecticForm.hamiltonianAction_le_hamiltonianAction`), so the
  plan's decreases, as `RASC0` says, and Tau Ceti's energy identity
  `SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_eq_cappedLoopAction_sub`
  reads $E=a(q)-a(p)$ for a cylinder from $q$ at $s=-\infty$ to $p$ at
  $s=+\infty$.
- **Recapping.** The plan lets $h\in\pi$ act by $(x,\bar x)\mapsto(x,\bar x-h)$,
  which raises $a$ by $\omega(h)$. Tau Ceti's `SphericalCapClass` glues a
  class at the centre and lowers Tau Ceti's action by its area
  (`SphericalCapClass.action_vadd`), so the plan's $h$ is Tau Ceti's
  `SphericalCapClass` translation by the class of $h$, and
  `OrbitCapClass` translation by its negative
  (`OrbitCapClass.toSphericalCapClass_vadd`).
- **The grading.** Tau Ceti's `CappedOrbit.grading` $\mu$ is $+\mathrm{CZ}$
  and equals $\operatorname{ind}_p(F)-n$ at the constant orbits of
  $\varepsilon F$ for a small multiple of a Morse function $F$
  (`CappedOrbit.exists_pos_forall_grading_const_eq_manifoldMorseIndex_sub`,
  `Floer/Cap/ConstantOrbit.lean`). For the plan's $H=\varepsilon f$ Tau Ceti
  sees $-\varepsilon f$, and gives $n-\operatorname{ind}_p(f)$. So the
  plan's grading is $\operatorname{gr}=n-\mu$, the cochain degree of
  Tau Ceti's `Floer/Grading.lean`; it has the plan's recapping law
  $\operatorname{gr}(hp)=\operatorname{gr}(p)+2\langle c_1,h\rangle$ and the
  plan's normalization.
- **The differential.** Trajectories of type $(\sigma,p,q)$ have $p$ at
  $s=+\infty$ and $q$ at $s=-\infty$, as in `D7YBY`; this part has no
  differential, and *Hamiltonian Floer cohomology* uses the direction of the
  plan.

Since every statement keeps the plan's convention, no entry of `ERRATA.md`
is needed for signs.

## What there is, and what is missing

Tau Ceti has the analysis of a single Floer cylinder and of sequences of
them, for one pair $(J,H)$ or for data that depend on $s$ only on a compact
window:

- **Orbits and caps** (`Geometry/Manifold/Flow/Periodic.lean`,
  `Floer/Cap/Loop.lean`, `Floer/Cap/Orbit.lean`, `Floer/SphericalPeriodGroup.lean`):
  `TauCeti.contractiblePeriodicSolutions`, `TauCeti.orbitLoop`, the raw caps
  `TauCeti.Floer.RawCap`, the cap classes `TauCeti.Floer.SphericalCapClass`
  and `OrbitCapClass`, `TauCeti.Floer.CappedOrbit` with `action`,
  `grading`, `action_vadd`, `grading_vadd`, and the spherical classes
  `TauCeti.sphericalClasses` (`AlgebraicTopology/Homotopy/Hurewicz/Spherical.lean`);
  finiteness of the orbits of a nondegenerate Hamiltonian,
  `TauCeti.SmoothTwoForm.IsNondegenerate.finite_contractiblePeriodicSolutions_hamiltonianVectorField`
  (`Geometry/Symplectic/Hamiltonian/PeriodicOrbit.lean`).
- **Energy** (`Floer/Manifold.lean`, `Floer/Manifold/Integral.lean`,
  `Floer/CylinderAction.lean`): the energy density
  `TauCeti.SmoothTwoForm.floerEnergyDensity`, its nonnegativity under
  tameness, the energy identity with curvature
  (`IsNondegenerate.integral_floerEnergyDensity_eq_cylinderAction_sub_sub_integral`
  for $s$-dependent data) and the curvature of $K=H_{(s,t)}dt$,
  `SmoothTwoForm.hamiltonianCurvature_eq_deriv_mul_of_eventuallyEq`.
- **Compactness off bubbling points and bubbles**
  (`Floer/Trajectory/Compactness/Closed.lean`, `Regularity.lean`,
  `Bubble.lean`, `Floer/Compactness/`): for data of period one in $t$ and
  independent of $s$ outside a compact window, a subsequence converges off
  finitely many points, and each bubbling point carries a holomorphic plane
  of area at least a fixed quantum; Gromov's graph construction
  (`Floer/Graph/Manifold.lean`, `TauCeti.SmoothTwoForm.floerGraphAlmostComplex`)
  and removable singularities (`Floer/RemovableSingularity/`).
- **Breaking** (`Floer/Breaking/Manifold.lean`,
  `Floer/Trajectory/Compactness/Breaking.lean`, `BrokenLimit.lean`,
  `JunctionOrbit.lean`, `Convergence.lean`): translates along a neck
  converge to an orbit, levels are selected at regular action values and
  meet at the neck orbits; and, for weakly exact $\omega$, the full
  convergence of a sequence of cylinders to a broken trajectory
  (`SmoothTwoForm.IsNondegenerate.exists_subseq_forall_tendstoLocallyUniformly_comp_add_of_isWeaklyExact`).
- **Implicit atlases** (`Topology/ImplicitAtlas/Basic.lean`): the fields of
  `TauCeti.ImplicitAtlas.Core` (Kuranishi maps, footprint maps, regular
  loci, actions of $\Gamma_I$), whose types the thickened spaces of this
  part are built to fill.
- **Mathlib**: simplicial sets (`SSet`, `SSet.boundary`), the Vietoris
  topology on `TopologicalSpace.NonemptyCompacts`
  (`Mathlib/Topology/Sets/VietorisTopology.lean`) with
  `IsCompact.nhds_hausdorff_eq_nhds_vietoris`
  (`Mathlib/Topology/UniformSpace/Closeds.lean`), `isOpen_iSup_iff` and
  `TopologicalSpace.coinduced`.

Missing, and built here: the families of data over simplices; the plan's
capped orbits with the full group $\pi$ (Tau Ceti's `CappedOrbit` divides
caps by the kernel of area and $c_1$, a quotient of the plan's); nodal
domains with trees of spheres; trajectories over a broken flow line on a
simplex, with $s$-dependent data along each level; their thickenings; the
Gromov topology; and the compactness theorem with sphere bubbling for a
general closed $M$ (Tau Ceti has the broken limit only for weakly exact
$\omega$, and bubbles only as planes at single points).

## Files

### `Simplex.lean`: the simplicial set $\mathcal{JH}$ and flow lines on a simplex

Imports Mathlib's `SSet` and Tau Ceti's almost complex structures and
periodic orbits; nothing of this library but *Compatible structure space*
(`Geometry/Symplectic/CompatibleSpace/`) for the extension property.

- `Floer.simplexCoords n : Set (Fin n → ℝ)`, the set
  $0\le x_1\le\dots\le x_n\le1$ (indexed from `0` in Lean), convex with
  nonempty interior, so `ContDiffOn` on it is the usual notion; and
  `Floer.simplexVertex n i`, the vertex `i : Fin (n + 1)` with its first
  `n - i` coordinates `0` and the others `1`, as in `D7YBY`. API:
  `convex_simplexCoords`, `isCompact_simplexCoords`,
  `interior_simplexCoords_nonempty`, `simplexVertex_mem`, and the affine
  map `Floer.simplexCoordsMap f` of a morphism `f : ⦋m⦌ ⟶ ⦋n⦌` of
  `SimplexCategory`, sending vertices to vertices
  (`simplexCoordsMap_vertex`, `simplexCoordsMap_comp`, `simplexCoordsMap_id`).
- `Floer.JHSimplex ω n`, a structure: a family `J` over `simplexCoords n` of
  smooth almost complex structures on `M` tamed by `ω`
  (`TauCeti.SmoothAlmostComplexStructure` with `TauCeti.SmoothTwoForm.Tames`),
  and a family `H : (Fin n → ℝ) → ℝ → M → ℝ`, `1`-periodic in time, both
  smooth on `simplexCoords n × M` jointly; both locally constant near each
  vertex; `J` compatible with `ω` at the vertices; and the time-one map of
  the plan's $X_H$ (Tau Ceti's field of $-H$) with only nondegenerate fixed
  points at the vertices. The issue first looks in Tau Ceti for a notion of
  smooth families of almost complex structures (as in
  `Floer/Transversality/Universal.lean`) and uses it if it is there. API:
  `@[ext]`, `JHSimplex.vertexJ`, `vertexH`, and `JHSimplex.pullback f`
  along `simplexCoordsMap f` with `pullback_id`, `pullback_comp`,
  `vertexH_pullback`.
- `Floer.jh ω : SSet`, with `jh.obj ⦋n⦌ = JHSimplex ω n` and maps
  `pullback`. Main theorem, part of `4CBV7`:
  `Floer.jh_exists_extension : ∀ f : (SSet.boundary n : SSet) ⟶ jh ω, ∃ g : Δ[n] ⟶ jh ω, (SSet.boundary n).ι ≫ g = f`.
  Its proof interpolates on the simplex with a cutoff that keeps the data
  constant near the vertices, fills in `J` using contractibility of the tame
  structures (*Compatible structure space*) and keeps the
  given data on the boundary.
- The flow on a simplex: `Floer.simplexFlowField n : (Fin n → ℝ) → (Fin n → ℝ)`,
  $x\mapsto(-\pi\sin(\pi x_i))_i$, with `simplexFlowField_eq_zero_iff`
  (zero on `simplexCoords n` exactly at the vertices) and invariance of
  every face. Each coordinate solves $\dot y=-\pi\sin(\pi y)$, which has the
  explicit solution $y(s)=\tfrac2\pi\arctan(e^{-\pi^2 s}\tan(\pi y_0/2))$, so the
  flow is global and preserves the order of the coordinates; the issue
  proves it from this formula rather than from a general ODE theorem.
- `Floer.SimplexFlowLine n` (a flow line, possibly constant at a vertex)
  and `Floer.BrokenSimplexFlowLine n` (a finite chain of flow lines from
  vertex `n` to vertex `0`, each ending where the next starts, non-constant
  ones counted up to translation), with the quotient by translations and
  the topology of convergence of chains. Main theorem, part of `4CBV7`:
  `Floer.brokenSimplexFlowLineHomeomorphCube (hn : 1 ≤ n) : BrokenSimplexFlowLine n ≃ₜ (Fin (n - 1) → unitInterval)`.

Issues: one for the coordinates, `JHSimplex` and `jh`; one for the
extension theorem; one for the flow and the cube.

### `Orbit.lean`: capped orbits $\mathcal P_H$

Imports Tau Ceti's `Floer/Cap/Orbit.lean`, `Floer/Cap/ConstantOrbit.lean`
and `Geometry/Symplectic/Hamiltonian/PeriodicOrbit.lean`. It defines no
second action or grading: both go through Tau Ceti's `CappedOrbit`.

- `Floer.DiscClass x`, for `x : contractiblePeriodicSolutions X 1`: the raw
  caps of `orbitLoop x` modulo gluing spheres in the kernel of the Hurewicz
  map `hurewiczIntHom M (x 0) 1`, as an
  `AddAction.orbitRel.Quotient` like Tau Ceti's `SphericalCapClass`. It is
  an `AddTorsor` under `sphericalClasses M 1` on a path-connected `M`
  (instance), with the translation of the plan: `h +ᵥ x̄` is $\bar x-h$.
  `Floer.DiscClass.toSphericalCapClass` is the projection, with
  `toSphericalCapClass_vadd` (the translation by the class of `h` in
  `SphericalPeriodGroup`).
- `Floer.DiscCappedOrbit H := Σ x : contractiblePeriodicSolutions X 1, DiscClass x`
  for `X t` the plan's $X_{H_t}$, that is
  `ω.hamiltonianVectorField (-H t)`. The `AddAction (sphericalClasses M 1)` instance acts on the
  second component (`vadd_fst`, `vadd_snd`), and the action is free:
  `Floer.DiscCappedOrbit.vadd_eq_self_iff : h +ᵥ p = p ↔ h = 0`. The name
  differs from Tau Ceti's `CappedOrbit` in its last component, so that a
  file that opens both namespaces stays unambiguous.
- `Floer.DiscCappedOrbit.toTauCeti : DiscCappedOrbit H → TauCeti.Floer.CappedOrbit ω c X`,
  with `c` the first Chern number on spherical classes, and
  `toTauCeti_vadd` (the translation of the plan's `h` is Tau Ceti's
  translation by minus its class).
- `Floer.DiscCappedOrbit.action p := -(toTauCeti p).action (Ham := -H)`, with
  `action_def`, `action_vadd : action (h +ᵥ p) = action p + ω h` (from
  `TauCeti.Floer.CappedOrbit.action_vadd`) and
  `action_mk_disc` (on the class of a smooth cap, the plan's formula).
- `Floer.DiscCappedOrbit.grading p := n - (toTauCeti p).grading`, with
  `grading_def`, `grading_vadd : grading (h +ᵥ p) = grading p + 2 * c h`, and
  the normalization `Floer.DiscCappedOrbit.exists_pos_forall_grading_const_eq_manifoldMorseIndex`:
  for a Morse function $f$ there is $\varepsilon_0>0$ such that for
  $0<\varepsilon\le\varepsilon_0$ every orbit of $\varepsilon f$ is constant
  at a critical point, and with the constant disc its grading is
  $\operatorname{ind}_p(f)$. It comes from Tau Ceti's theorem for $-f$ and
  `manifoldMorseIndex` of $-f$ being $2n-\operatorname{ind}_p(f)$; if Tau Ceti
  lacks that last identity, the issue proves it in
  `Geometry/Manifold/Morse/` of this library with its topic.
- `Floer.DiscCappedOrbit.finite_quotient`: for nondegenerate $H$ there are
  finitely many orbits of $\pi$ on `DiscCappedOrbit H`, from Tau Ceti's
  `finite_contractiblePeriodicSolutions_hamiltonianVectorField`.

Together with `Simplex.lean` this gives the *orbits* clause of `4CBV7`: the
generators over the vertex `(J_i, H_i)` of a simplex are `DiscCappedOrbit H_i`.
Issues: one for `DiscClass` and `DiscCappedOrbit` with the action of $\pi$; one
for the action, the grading and the normalization.

### `Trajectory.lean`: trajectories and their thickenings

Imports `Simplex.lean`, `Orbit.lean`, the genus-zero universal curves of
*Stable curves* and `ImplicitAtlas.lean` of *Flow category diagrams* (for
the index sets $\mathcal A(\sigma,p,q)^{\ge\mathfrak s}$). It does not use
*Gromov–Witten atlas*: the Floer thickening data have their divisors in
$M\times S^1\times\Delta^n$ with corners, the full symmetric group as
$\Gamma_\alpha$ and the whole curve $\overline{\mathcal C}_{0,2+r}$ as base,
none of which the closed-curve data of `Thickening.lean` there give, so this
file states its own data in the same shape.

- `Floer.TrajectoryDomain`: a nodal genus-zero curve with two marked points,
  given combinatorially: a number `k ≥ 1` of cylinders `ℝ × AddCircle 1`
  in a chain, and a finite forest of spheres (`OnePoint ℂ`) attached to the
  cylinders and to each other at points that are pairwise distinct on each
  component. API: the components, the special points of each component
  (`specialPoints`), the punctured domain $C^\circ$ as a type with its
  topology, and the coordinates $(s,t)$ on each cylinder, extended to the
  trees by their value at the root, as in `4YYDM`. The issue checks
  *Stable curves* and Tau Ceti's `Floer/SphereTree.lean` (whose
  `parent`, `node` and `root` are this forest's shape) before it defines
  the forest, and reuses what fits.
- `Floer.Trajectory σ p q`, for `σ : JHSimplex ω n`, `p : DiscCappedOrbit (σ.vertexH 0)`
  and `q : DiscCappedOrbit (σ.vertexH n)`: a domain, a broken flow line `ℓ` on
  the simplex with one level per cylinder, a smooth map `u` on the domain
  without the marked points and the nodes between cylinders, the plan's
  Floer equation on each cylinder for $(J,H)$ at $\ell_i(s)$, holomorphic
  spheres for $J$ at the point of attachment, limits $\gamma_i$ at the ends
  of the cylinders running from $q$ to $p$, and the disc classes glued
  along the chain (through `DiscClass`). API: `Floer.Trajectory.map w`
  (the map to $X=M\times S^1\times\Delta^n$ of `4YYDM`, defined here since
  isomorphisms use it), `Floer.Trajectory.Iso` (isomorphisms of domains
  fixing $x^\pm$ with $w'\circ\iota=w$), `Floer.Trajectory.IsStable`
  (finite automorphism group), and
  `Floer.Trajectory.isStable_iff_forall_trivial` (stability holds iff each
  component on which the data are trivial carries three or more special
  points), which the plan
  proves in `4YYDM`.
- `Floer.trajectoryModuli σ p q : Type`, the isomorphism classes of stable
  trajectories (a `Quotient` of `{x // x.IsStable}` by `Iso`). Its topology
  is the Gromov topology of `GromovTopology.lean`; the docstring of
  `trajectoryModuli` carries the milestone line of `4CBV7` for the part
  that it is.
- `Floer.ThickeningDatum ω n`, a structure for an element of
  $A^{\rm HF}(\Delta^n)$: a compact codimension-two submanifold with corners
  $D_\alpha$ of $M\times S^1\times\Delta^n$ of one of the two local models of
  `D7YBY` (stated as a predicate `Floer.IsDivisorModel` on pairs of sets
  through charts), `r ≥ 1`, a finite-dimensional real representation of
  `Equiv.Perm (Fin r)`, and an equivariant linear map to smooth sections
  of $\Omega^{0,1}\otimes_{\mathbb R}TM$ over
  $\overline{\mathcal C}_{0,2+r}\times M$ vanishing near nodes and marked
  points; and `ThickeningDatum.essBoundary`, the points of the second
  model, with `essBoundary_eq_closure` (the closure of the boundary off
  $M\times S^1\times\partial\Delta^n$).
- `Floer.ThickenedTrajectory σ p q 𝔰 I`, for a stratum `𝔰` and a finite
  subset `I` of the index set $\mathcal A(\sigma,p,q)^{\ge\mathfrak s}$: the
  data of a trajectory broken at least as `𝔰` is,
  with the perturbed equation, a vector `e α` and an identification
  `φ α` of the part $C_\alpha$ with a fibre of the universal curve for every
  `α ∈ I`, subject to the transversality to $D_\alpha$ with exactly
  $r_\alpha$ points, avoidance of `essBoundary`, and `φ α` sending these
  points to the added marked points. `Floer.thickenedModuli σ p q 𝔰 I` is the
  quotient of the stable ones by isomorphism.
- The atlas data, with the types of the fields of
  `TauCeti.ImplicitAtlas.Core`: the action of $\Gamma_I=\prod_{\alpha\in I}S_{r_\alpha}$
  (`Floer.thickenedModuli.act`, by homeomorphisms once the topology is
  there), the Kuranishi maps `Floer.thickenedModuli.kuranishi I α` (the
  vector `e α`), the footprint maps `Floer.thickenedModuli.footprintMap`
  (forgetting the data of `J \ I`) on the zero sets
  `TauCeti.kuranishiZeroSet`, and the regular locus
  `Floer.thickenedModuli.regLocus` (trivial automorphisms and a surjective
  linearization in `u`, `ℓ` and the vectors `e α`, in Sobolev completions
  $W^{k,p}$ as in `KS994`). With `trajectoryModuli`, these are `4CBV7`.
  The axioms of `ImplicitAtlas.Core` are not part of `4CBV7`; *Hamiltonian
  Floer cohomology* proves them.

The regular locus needs a linearized operator. Tau Ceti has the
linearization of the Floer operator on cylinders and its Fredholm theory
(`Floer/Linearization/`, `Floer/SemiFredholm/`, `Floer/Sobolev/`); the
issue of `regLocus` defines it through those and, where they treat only
single cylinders, as the operator on the product of the components with
matching conditions at the nodes.

Issues: one for `TrajectoryDomain`; one for `Trajectory`, `Iso`,
`IsStable` and `trajectoryModuli`; one for the stability criterion; one for
`ThickeningDatum` and `ThickenedTrajectory`; one for the atlas data and the
regular locus. If the file passes 1000 lines, the thickenings move to
`Moduli/Thickening.lean`, and the issue that moves them corrects this
design.

### `GromovTopology.lean`: the Gromov topology

Imports `Trajectory.lean` and the genus-zero spaces of *Stable curves*. It
uses nothing of holomorphic curves.

- `Floer.MarkedTrajectory σ p q r`: a stable trajectory with `r ≥ 1` extra
  points on $C^\circ$, distinct and off the nodes, making the domain with
  $x^\pm$ a stable curve; `Floer.MarkedTrajectory.toCurve`, the fibre of
  $\overline{\mathcal C}_{0,2+r}\to\overline{\mathcal M}_{0,2+r}$ that the
  domain is, unique since stable genus-zero curves have no automorphisms
  (from *Stable curves*).
- `Floer.MarkedTrajectory.graph : TopologicalSpace.NonemptyCompacts (𝒞 × X)`,
  with `𝒞` the universal curve $\overline{\mathcal C}_{0,2+r}$: the closure
  of $\{(z,w(z))\}$, which is the graph of `4YYDM` together with the loops
  $L_i$ over the points $y_i$; with `mem_graph_iff` and
  `isCompact_graph`.
- `Floer.markedModuli σ p q r`, the classes of marked trajectories, and
  `Floer.markedModuli.graph_injective` (a class is determined by its
  graph). Its topology is induced by `graph` from the Vietoris topology of
  `NonemptyCompacts`, so it needs no metric;
  `Floer.markedModuli.nhds_eq_hausdorff` shows that for any metrics on
  `𝒞` and `X` it is the topology of the Hausdorff distance of graphs, by
  `IsCompact.nhds_hausdorff_eq_nhds_vietoris`. This is the statement of
  `4YYDM` that the topology does not depend on the metrics.
- `Floer.forgetMarks r : markedModuli σ p q r → trajectoryModuli σ p q`
  (the plan's $f_r$) and the instance
  `TopologicalSpace (trajectoryModuli σ p q) := ⨆ r, coinduced (forgetMarks r) _`,
  with `Floer.isOpen_trajectoryModuli_iff` (open exactly when every
  preimage is, from `isOpen_iSup_iff`) and `continuous_forgetMarks`. Its
  docstring carries the milestone line of `96N76`.
- The same for thickened trajectories: marked thickened trajectories whose
  points include the $r_\alpha$ points of each divisor at recorded
  positions, graphs in `NonemptyCompacts (𝒞 × X × E_I)`, and the topology
  on `thickenedModuli σ p q 𝔰 I`; with `continuous_act`,
  `continuous_kuranishi`, `continuous_footprintMap`, which
  `ImplicitAtlas.Core` asks for. Part of `96N76`.

Issues: one for marked trajectories, graphs and the metric independence;
one for the topology on `trajectoryModuli`; one for the thickened version
and continuity of the atlas maps.

### `Hausdorff.lean`: Hausdorff, countable base, sequences

Imports `GromovTopology.lean`. As `T14QM` says, the proofs use only that
`w` is continuous and that the trajectories are stable, so the issue may
first prove them for an abstract space of stable maps with a continuous
`w` and a graph map, and then apply it twice (to `trajectoryModuli` and to
`thickenedModuli`), which avoids proving each step twice.

- `Floer.isOpenMap_forgetMarks`;
- `Floer.trajectoryModuli.secondCountableTopology` (instance);
- `Floer.tendsto_nhds_iff_exists_marks`: for `(x, P)` in `markedModuli`, a
  sequence `x_ν` tends to `x` exactly when for large `ν` there are marks
  `P_ν` with `(x_ν, P_ν) → (x, P)`;
- `Floer.trajectoryModuli.t2Space` (instance);
- `Floer.thickenedModuli.isOpenMap_forgetMarks`, `.secondCountableTopology`,
  `.tendsto_nhds_iff_exists_marks`, `.t2Space`.

Together these are `F4NH9`; the docstring of `t2Space` carries its
milestone line, and those of the other theorems say which clause they
state. Issues: one for openness and the countable base; one for the
sequential criterion and Hausdorffness; one for the thickened version.

### `Limit/`: the analysis of sequences of trajectories

Tau Ceti treats one cylinder with data independent of $s$ outside a
window, and broken limits only for weakly exact $\omega$. The compactness
theorem needs data that vary along a broken flow line on a simplex, trees
of spheres for any closed $M$, and both together. These steps get a folder
of their own, so that `Compactness.lean` holds only the statements of
`P9E7N`:

- `Limit/Energy.lean`: `Floer.Trajectory.energy` (the sum of the Floer
  energies of the cylinders, through `TauCeti.SmoothTwoForm.floerEnergyDensity`,
  and the areas of the spheres), `energy_nonneg`, and the identity
  `energy = a q - a p + ∫ curvature`, with the curvature of
  $K=H_{\ell(s)}dt$ equal to $\partial_s(H_{\ell(s)})$ and bounded by
  $c(\sigma)$ since `simplexFlowField` has $\int|\dot\ell_j|\,ds\le1$ in
  each coordinate along a flow line. Uses Tau Ceti's
  `IsNondegenerate.integral_floerEnergyDensity_eq_cylinderAction_sub_sub_integral`
  (`Floer/CylinderAction.lean`) on each cylinder, and the gluing of cap
  classes along a cylinder of `Floer/CylinderAction/CapClass.lean` for the
  disc classes along the chain.
- `Limit/Bubbling.lean`: Gromov compactness of the sphere trees attached
  to a sequence of cylinders, for any closed $M$: rescaling at the
  bubbling points of Tau Ceti's `Trajectory/Compactness/Bubble.lean`
  (built on `Floer/Compactness/` and on Gromov's graph construction of
  `Floer/Graph/`, which turns the $s$-dependent equation into a
  holomorphic one),
  iterated into trees with energy accounted for at each step, and the
  holomorphic spheres closed up by Tau Ceti's removable singularity
  theorem (`Floer/RemovableSingularity/`). Uses the sphere compactness of
  this library's *Energy of pseudoholomorphic curves* and Tau Ceti's
  `Geometry/Symplectic/JHolomorphic/` where they have it.
- `Limit/Breaking.lean`: the broken limit along a sequence of broken flow
  lines on $\Delta^n$: levels at regular action values and their necks,
  from Tau Ceti's `Floer/Breaking/Manifold.lean` (the limit along a neck),
  `Trajectory/Compactness/Breaking.lean`, `BrokenLimit.lean` and
  `JunctionOrbit.lean`, extended from weakly exact
  $\omega$ to the case where bubbles carry away area, using the energy
  quantum of `Limit/Bubbling.lean`.

Issues: these are the largest steps of the part. Each file gets one issue
to be split again when it is taken up, after a survey of Tau Ceti's
`Floer/Trajectory/Compactness/` and `Floer/Compactness/` at the commit
then pinned.

### `Compactness.lean`: the statements of `P9E7N`

Imports `Hausdorff.lean`, `Limit/` and `Basic.lean` of *Flow category
diagrams*.

- `Floer.Trajectory.energy_le`: $0\le E\le a(q)-a(p)+c(\sigma)$ for every
  trajectory, with `Floer.JHSimplex.variation σ` the plan's $c(\sigma)$
  (defined in `Simplex.lean` as the sum over $j$ of the maxima of
  $|\partial H/\partial x_j|$).
- `Floer.exists_subseq_eq_tendsto`: for $q_\nu$ with $a(q_\nu)$ bounded above
  and $x_\nu\in\overline{\mathcal M}(\sigma,p,q_\nu)$, a subsequence has all
  $q_\nu$ equal to one $q$ and converges in `trajectoryModuli σ p q`.
- `Floer.trajectoryModuli.compactSpace` (instance), from the previous
  theorem and second countability (`Hausdorff.lean`), which make
  sequential compactness enough.
- `Floer.finite_setOf_nonempty_action_le`: only finitely many $q$ of
  action at most a given bound have a nonempty space. It follows from
  `exists_subseq_eq_tendsto`: infinitely many such $q$ would give a sequence
  of trajectories with pairwise distinct $q_\nu$ and no subsequence with
  constant $q_\nu$. The energy bound alone does not give it, since the
  areas of $\pi$ may accumulate.
- `Floer.finite_strata`: the strata of *Flow category diagrams*, taken for
  the support of the triples with nonempty `trajectoryModuli`, are finite
  for every triple; from the previous theorem applied at each vertex of
  each face.

These are `P9E7N`; the milestone line is on `compactSpace`, and the others
name their clause. One issue for the energy bound, one for convergence and
compactness, one for the two finiteness statements.

## Build order and dependencies

`Simplex.lean` and `Orbit.lean` can start at once. `Trajectory.lean` waits
for the genus-zero curves of *Stable curves* and for `ImplicitAtlas.lean` of
*Flow category diagrams*; `GromovTopology.lean` and `Hausdorff.lean` follow
it; `Limit/Energy.lean` needs only `Trajectory.lean`, and `Limit/Bubbling.lean`
and `Limit/Breaking.lean` follow it; `Compactness.lean` comes last and also
needs `Basic.lean` of *Flow category diagrams*. The part does not build on
*Gromov–Witten atlas*.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli
  spaces of pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20
  (2016), §10.
* [J. Pardon, *Contact homology and virtual fundamental cycles*][Pardon2019],
  J. Amer. Math. Soc. 32 (2019), §2.
* [F. Bourgeois, Y. Eliashberg, H. Hofer, K. Wysocki, E. Zehnder,
  *Compactness results in symplectic field theory*][BourgeoisEliashbergHoferWysockiZehnder2003],
  Geom. Topol. 7 (2003).
