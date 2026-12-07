<!-- Read-only: the section 'Open steps (English, exported to the annex)' of the map YM_MAP.md of the main chain, updated automatically. Pull requests that change maps/ are closed. Work toward a step goes in Contrib/<your GitHub name>/ with a line `Target: maps/YM.md, <step>`. -->

# Yang–Mills: open steps

Target statements: `Open.YangMills.T45` (4D SU(2) Wilson lattice Yang–Mills: a continuum limit exists, satisfies
OS0–OS3 with full Euclidean invariance, is non-trivial and has a mass gap; `work/ym/YMOpen.lean`) and T45C, the
Clay form "for every compact simple gauge group G" (statement in progress, drafts under `work/stmt/clay/`).
Proved along the way (no axioms): strong-coupling gap and area law for Z₂, every finite group and every compact group
with a Haar structure on Z^d, uniform in the volume (Lad1, Lad2, Lad4: `ym/GapZd`, `ym/ZdDegree`, `ym/ZdDist`);
exact 2D SU(2) solution by characters and the heat kernel (Lad3: `ym/Heat2D`); 4D strong coupling: uniform Cauchy
estimate for the infinite-volume limit, clustering in the limit, transfer-matrix gap (Lad5: `ym/Lad5Cauchy`,
`ym/GapLimit`, `ym/SpecGap`); one block-spin step keeps gauge covariance and reflection positivity (Lad6:
`YMChain.block_rp`); 2D blocking flow reaches strong coupling in explicit steps (`ym/Block2D`, `ym/Flow2D`).

| Step | What it shows | Where it is blocked | Material needed | Modules |
|------|---------------|---------------------|-----------------|---------|
| T45 | continuum limit of 4D SU(2) lattice YM exists, OS0–OS3, non-trivial, mass gap > 0 | needs Lad7 and Lad8 below; strong coupling alone gives no continuum limit | the weak–strong bridge, ultraviolet stability uniform in the spacing, infinite volume | `ym/YMOpen`, `YMChain`, `ym/GapZd`, `ym/Lad5Cauchy` |
| Lad7 / R7 | contraction of the block-spin map on polymer activities: a Banach norm in which the irrelevant part of K_k ↦ K_{k+1} contracts with θ < 1 uniformly in k | only 2D is exact (Schur ratios multiply); in d = 3, 4 no norm with a uniform θ is known | a norm on local activities, linearised block-map estimate, large-field bound | `ym/BridgeLogic`, `ym/Block2D`, `ym/Flow2D`, `open/OPEN_LEMMAS_YM` |
| B1 | (H_dec) for the real 4D SU(2) block map: a uniform coupling decrement per step, so every β reaches β < β0 | the logic H_dec ⇒ decay at every coupling is proved; H_dec itself is open (numerics only) | per-step effective-coupling bound (Migdal–Kadanoff type majorant made rigorous) | `ym/BridgeLogic`, `open/OPEN_LEMMAS_YM` (r2_hdec) |
| W-pos | positivity (v-good condition) of the truncated SU(2) Wilson / heat-kernel weight in every coupling range used by the bridge | proved for β ≤ 64 and large n; open region 4/5 < Q < 1 of heat-lr; lower polynomial LBAE: region I proved (`ym/VL3Join`), the L2 sandwich waits for large kernel checks (VL2 pieces, memory > 64 GB) | sparse identity checker runs (`ym/RingS`) for the VL2 pieces, then VL2Low, VL2Lds, VL3Fin | `ym/HeatLRAll`, `ym/VL2Base`, `ym/VL2Split`, `ym/VL2Bnd`, `ym/VL3Link`, `ym/VL3Join` |
| R1 | Balaban's effective actions on (Z/L)^4 obey bounds uniform in L, polymer activities decay e^{−κ d(X)} with κ uniform in k | Balaban's work is on finite tori only; no infinite-volume extension | renormalisation-group bounds formalised from scratch | — |
| R2 | induction hypothesis H_k: after k block steps S_k = β_k Σ_p (1 − Re V_p) + Σ_X K_k(X), ‖K_k(X)‖ ≤ e^{−κ|X|}, two-loop β_k, large-field probability ≤ e^{−c β_k^δ} | depends on R1 and R7 | small/large field decomposition, two-loop flow | — |
| A3 | existence of the limit along a subsequence and restoration of O(4) invariance | needs bounds uniform in the spacing (R1, R2) | compactness over countably many observables (constructive), rotation restoration | `ym/GapLimit` |
| R6 | free energy of 4D SU(2) Wilson YM is real-analytic in β on (0, ∞) | no rigorous result; the bridge here does not assume it | — (only evidence; not on the main path) | — |
| T45C-b5 | SU(2) is connected in the sense of the statement: every real point is a finite product of exp(r X) | b5a done (`stmt/clay/RPyth`, `SinSlope`); b5b done: angle of a unit-circle point (c, s) with c ≥ 0, \|s\| ≤ 1/6 (`stmt/clay/CosEq.angle_point`: real θ with C(θ) = c, S(θ) = s, via `Bisect`, `Angle`, `AngleR`, `CosPos`); open: b5c half angles (unit vector of (1 + c, s), `stmt/clay/Normalize` in check), b5d ZYZ chart, b5e covering by the binary octahedral group | REq congruence of matrix product and exp, double-angle product (C' + S' X)^2, approximate choice of a covering element | `stmt/clay/CosEq`, `stmt/clay/Normalize`, `stmt/clay/GaugeGrp` |
| T45C-c | a Haar functional HaarOK (support, normalisation, positivity, two-sided invariance) and the SU(2) moments `momS3` satisfy it | draft only | invariance as polynomial congruences with exact coefficient lists | `stmt/clay/HaarSU2` |
| T45C-d | Wilson measure and gauge-invariant observable algebra (Wilson loops, plaquette products) for a general G | not written | T45 definitions generalised from momS3 to a Haar functional h | `stmt/clay/WilsonG` (draft) |
| T45C-e | OS reconstruction space and the mass gap on the whole vacuum-orthogonal part; statement file committed after the checklist | depends on T45C-b5, c, d | reconstruction inner product, finite vectors ψ | `stmt/clay/YMClayDraft` (draft) |
