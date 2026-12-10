<!-- Read-only: the section 'Open steps (English, exported to the annex)' of the map NS_MAP.md of the main chain, updated automatically. Pull requests that change maps/ are closed. Work toward a step goes in Contrib/<your GitHub name>/ with a line `Target: maps/NS.md, <step>`. -->

# Navier–Stokes: open steps

Objects of the chain: the explicit Galerkin scheme `ns/GalerkinQ` (rational Fourier coefficients, box truncation,
Leray projection) and the fixed statements `stmt/NSFull` (NSFull, Clay (B) periodic form), `stmt/NS` (G795,
truncation-uniform enstrophy bound for the explicit run) and `stmt/NSCNR` (G795cnR, Crank–Nicolson run with
residual at most h^4; replaces `stmt/NSCN`). Proved along the way (no axioms): energy equality and dissipation
(`ns/CN3DDissip`), small-data global bounds (`ns/CNSmallGlobal`, `ns/CondEnstP`), the planar class for all data
(`ns/PlanarGlobal`) and the 2½D splitting (`ns/Decouple25`), the large-data local H^2 chain (`ns/H2LargeAll`),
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
| NS-CN1 | for every truncation and datum a Crank–Nicolson run with residual at most h^4 exists | the implicit midpoint step is quadratic, its exact solution is in general irrational | a contraction (or Newton) iteration over the rationals with explicit bounds for small h, stopped at residual h^4 | `ns/CNUnique3`, `ns/CNSmall`, `stmt/NSCNR` |
| bad_step_palin (G795-P) | a truncation-uniform bound M for Z + A/(K+2)^2 on bad steps (an L^2_t H^2 bound on bad steps) | absorption and the optimal Agmon cut both reduce back to it; measured cutoff-convergent on Taylor–Green, no bad steps on Kerr | an H^2 time-sum estimate on bad steps that does not depend on the truncation | `ns/CondHigh`, `ns/HighRun`, `ns/BadSplit`, `open/OPEN_LEMMAS_NS` |
| G852e2 | the same Zb, E_A, E_B at every window start on [0, t4] | this is the main problem in window form | as for G795 | `ns/WindowClosed`, `ns/WindowClosedP` |
| 2½D-H1 | an H^1 bound for theta = u_z in the 2½D class (horizontal part planar) | the production term is a gradient-growth term and needs a Gronwall bound | a Gronwall inequality with the planar enstrophy budget as the rate; the weighted CN identity is proved (`ns/PassiveZW`), the commutator form is proved (`ns/ProdComm`); the nonlinearity sees only the horizontal flow (`ns/NlHoriz`); the vertical force, the Young form, the one-step H^1 inequality, the parallelogram absorption and the ratio Gronwall are proved (`ns/ZForce`, `ns/ZYoung`, `ns/ZH1Step`, `ns/ZPar`, `ns/ZGron`); the step in ratio form and the bound over T steps are proved (`ns/ZStep`, `ns/ZH1Bound`, z_h1_bound: prod(2nu - 2G_t) Z_T <= prod(2nu + 2G_t) Z_0); the Weierstrass product bound and the budget form (`ns/ZWeier`, z_h1_budget), the planar enstrophy budget (`ns/PlanarBudget`), the integer-mode/planar bridge (`ns/ZBridge`) and the rate bounds Z_t <= 4 Z(b_0), sum h nu A_t <= Z(b_0) (`ns/ZH1Final`) are proved; open: the final assembly from a data condition (`ns/ZRate`, `ns/ZH1Data`, under check) | `ns/PassiveZ`, `ns/Decouple25`, `ns/PassiveZW`, `ns/ProdComm`, `ns/NlHoriz`, `ns/ZPar`, `ns/ZForce`, `ns/ZYoung`, `ns/ZH1Step`, `ns/ZGron`, `ns/ZStep`, `ns/ZH1Bound`, `ns/ZWeier`, `ns/PlanarBudget`, `ns/ZBridge`, `ns/ZH1Final` |
| AXI | global bounds for axisymmetric data without swirl | no Galerkin framework in cylindrical coordinates | a Fourier–Bessel (cylindrical) Galerkin scheme with its energy identities | none yet |
| R1–R5 | the PDE-level routes: a priori L^3 bound (R1), epsilon-regularity with an energy-bounded quantity (R2), 1/2-Hölder control of the vorticity direction (R3), exclusion of nearly self-similar profiles (R4), kinetic convergence controlling the sup of vorticity (R5) | each is equivalent in strength to the main problem | a new a priori estimate | `open/OPEN_LEMMAS_NS` |
