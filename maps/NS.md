<!-- Read-only: the section 'Open steps (English, exported to the annex)' of the map NS_MAP.md of the main chain, updated automatically. Pull requests that change maps/ are closed. Work toward a step goes in Contrib/<your GitHub name>/ with a line `Target: maps/NS.md, <step>`. -->

# Navier–Stokes: open steps

Objects of the chain: the explicit Galerkin scheme `ns/GalerkinQ` (rational Fourier coefficients, box truncation,
Leray projection) and the fixed statements `stmt/NSFull` (NSFull, Clay (B) periodic form), `stmt/NS` (G795,
truncation-uniform enstrophy bound for the explicit run) and `stmt/NSCNR` (G795cnR, Crank–Nicolson run with
residual at most h^4; replaces `stmt/NSCN`). Proved along the way (no axioms): energy equality and dissipation
(`ns/CN3DDissip`), small-data global bounds (`ns/CNSmallGlobal`, `ns/CondEnstP`), the planar class for all data
(`ns/PlanarGlobal`), the vertical H^1 bound of the 2½D class from the planar data (`ns/ZH1DataT`, z_h1_data_t) and the 2½D splitting (`ns/Decouple25`), the large-data local H^2 chain (`ns/H2LargeAll`),
the window chain (`ns/WindowClosed`, `ns/WindowClosedP`, `ns/GlobalCauchyP`), shell locality of triads
(`ns/ShellCouple`), the high-shell run (`ns/HighRun`, `ns/CondHigh`), and the window closeness with hypotheses only
on the window (`ns/CloseFourN` and the bounded-time chain `ns/GoodGronN` ... `ns/CloseAssembleN`), and the window
closeness for every tolerance with the cutoffs chosen (G795-C3L-3d-5: `ns/CloseWindowA`, `ns/C2Choose`, `ns/CloseArch`), with R_c chosen first (G795-C3L-3e:
`ns/CloseArchC`).

| Step | What it shows | Where it is blocked | Material needed | Modules |
|------|---------------|---------------------|-----------------|---------|
| NSFull | every smooth divergence-free periodic datum has a global smooth solution (`Open.NS.NSFull`) | the vortex-stretching term has no sign; no a priori bound of a critical quantity for large data | an a priori bound of a critical norm (R1-gap) or an energy-controlled epsilon-regularity quantity (R2-gap) | `stmt/NSFull` |
| G795 | for every datum and viscosity there is B with enstrophy of the explicit Galerkin run at most B, uniformly in the truncation | same as G852e2: the local window length shrinks with the enstrophy level, so the windows need not reach the time after which the data are small | a truncation-uniform a priori bound of the enstrophy level Zb on [0, t2] | `stmt/NS`, `ns/GlobalCauchyP`, `ns/WindowClosedP`, `ns/LocalCauchyP` |
| G795cnR | the same bound for Crank–Nicolson runs with residual at most h^4, together with the existence of such a run | existence part is NS-CN1; the bound part is G795 | NS-CN1, G795 | `stmt/NSCNR` |
| NS-CN1 | for every truncation and datum a Crank–Nicolson run with residual at most h^4 exists | the implicit midpoint step is quadratic, its exact solution is in general irrational; parity of fixed points of an involution of a list (ns/InvPar); facet-neighbour involution of Kuhn configurations (ns/Kuhn3), door switch (ns/Kuhn4), enumeration of grid lists (ns/Kuhn8); doors are kept by the facet-neighbour map and by the switch inside a simplex (ns/Kuhn5, ns/Kuhn6, ns/Kuhn7) | a contraction iteration is truncation-dependent (l1 constants), so instead: the exact energy identity of a step with residual and the one-step energy bound 2cE' <= 2cE + c^2(2E'+2E) + sum w|e, ns/InvPar, ns/Kuhn3, ns/Kuhn4, ns/Kuhn8, ns/Kuhn5, ns/Kuhn6, ns/Kuhn7 |^2 are proved (`ns/CNResid`, `ns/CNResid2`, `ns/CNResid3`, cn_energy_step; NS-CN1a, NS-CN1b); a constructive approximate zero on a rational grid (approximate Brouwer, NS-CN1c: Kuhn simplices of the grid cube, their vertices and the facet shared by neighbours are proved in `ns/Kuhn1` (verts_swap) and `ns/Kuhn2` (verts_rot); next the facet-neighbour involution, doors, the door switch inside a simplex and the parity count), and the run assembled with summable tolerances (NS-CN1d) | `ns/CNUnique3`, `ns/CNSmall`, `ns/CNResid`, `ns/CNResid2`, `ns/CNResid3`, `ns/Kuhn1`, `ns/Kuhn2`, `stmt/NSCNR` |
| bad_step_palin (G795-P) | a truncation-uniform bound M for Z + A/(K+2)^2 on bad steps (an L^2_t H^2 bound on bad steps) | absorption and the optimal Agmon cut both reduce back to it; measured cutoff-convergent on Taylor–Green, no bad steps on Kerr | an H^2 time-sum estimate on bad steps that does not depend on the truncation | `ns/CondHigh`, `ns/HighRun`, `ns/BadSplit`, `open/OPEN_LEMMAS_NS` |
| G852e2 | the same Zb, E_A, E_B at every window start on [0, t4] | this is the main problem in window form | as for G795 | `ns/WindowClosed`, `ns/WindowClosedP` |
| AXI | global bounds for axisymmetric data without swirl | no Galerkin framework in cylindrical coordinates | a Fourier–Bessel (cylindrical) Galerkin scheme with its energy identities | none yet |
| R1–R5 | the PDE-level routes: a priori L^3 bound (R1), epsilon-regularity with an energy-bounded quantity (R2), 1/2-Hölder control of the vorticity direction (R3), exclusion of nearly self-similar profiles (R4), kinetic convergence controlling the sup of vorticity (R5) | each is equivalent in strength to the main problem | a new a priori estimate | `open/OPEN_LEMMAS_NS` |
