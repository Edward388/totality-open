<!-- Read-only copy of the open steps of the map BSD_MAP.md of the main chain, kept up to date by its publishing script. Do not edit: pull requests that change maps/ are closed. Work toward a step goes in Contrib/<your GitHub name>/ with a line `Target: maps/BSD.md, <step>`. -->

# Birch–Swinnerton-Dyer: open steps

Source: BSD_MAP.md of the main chain (open-steps section, partly not yet in English), updated automatically.

## Smallest missing lemma per branch (stated in work/open/OPEN_LEMMAS_BSD.lean)

- P3': Hasse for every p (Lean side; the mathematics is classical).
- R1: the p-part of G2 at the remaining primes for rank ≤ 1.
- R2: analytic rank r ≥ 2 ⇒ rank ≥ r, and Ш finite.

- 2026-11-30: n = 42486 의 계수 = 3 (점 수준, 공리 0): 하한 bsd/Rank3Lower.rank_eq3 (세 정수점의 류 + 64 경우 Bool 검사), 상한 bsd/Rank3Final.rank_le3 (2-강하 류의 덧셈성 PtCls2 + V/δ(E[2]) 위수 8 의 종속 VLin + 내림 Kernel2). Ш[2] (Selmer 5) 를 4-강하 없이 피함.
- 2026-12-04: rank ≥ 2 second generators via 2-isogenous curves (G854c): ellrank on E′: Y² = X³ + 4n²X (route i) and on F_s: Y² = X³ − 6snX² + n²X (route j), images by the dual isogeny — generators there have about half the canonical height, so a one-point search on E_n becomes a two-point search. 383 + 7 (i) and 244 + 5 (j) curves, Lean Rank2Heeg39–55, Rank2Big1–2 (certified non-squares beyond 2^256). The remaining 492 n: route (k) at effort 4.
