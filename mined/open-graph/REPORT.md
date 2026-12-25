# Open conjectures outside OEIS/Erdős: search report (work in progress)

Status: Arxiv/2408.13346 proved in Lean for all n >= 21 (`lean436/PartitionsE3.lean`, 2026-12-25; axioms propext, Classical.choice, Quot.sound).

| Statement | Search | Outcome |
|---|---|---|
| Arxiv/2602.02349 `minimum_surface_box_unique` | segmented sieve (`box3.cpp`) | **False, but already known**: we independently found n = 3232819590, boxes (1183,1617,1690) and (1274,1365,1859). Prior: formal-conjectures PRs #8687, #11012, #11359 (all k >= 3), Julian-Mostbauer/integral-box-uniqueness-4d |
| WOWII 177, 180, 182, 183, 392e, 389a, 389a.ceil | all connected graphs, 3 <= n <= 11 (`wow.cpp`, geng) | no counterexample |
| Arxiv/2603.16004 permutation game, `reverse_strategy_wins`, `second_player_wins` | proof found by descent on "pattern + one monotone run" permutations; finite check `perm.py` for k <= 6 | **True, but already known by minutes**: PR #11865 / PALOMAR-2026-12-25-000073 opened 2026-12-25 05:57 UTC with the same idea; our own check ran 06:03 UTC. Not formalized here |
| WOWII 177, 180, 182, 183, 392e, 389a (other sources) | code/repo search | taken: evanmroche/graffiti-lean (177), JasperLuo-creator/wowii-180-counterexample (81 vertices), seryn33/wowii-lean (177, 182, 183, 392e), MattiaCalzavara/Graffiti.pc-183-proof, ShakeCrane/Mathematics and shiroiyoru142857/wowii-389a |
| Arxiv/2408.13346 `oddCount_three_ge_distinctCount_three` | **proved in Lean, all n >= 21**; brute force for n <= 42 agrees | prior PARTIAL: PR #11798 / n1ghtr1der365/partitions_e3 proves n >= 100000 in Lean and checks 21..99999 by an unformalized script. The full Lean statement was still open on 2026-12-25 |
| Arxiv/2511.02892 homogeneous colouring | all cubic graphs up to 20 vertices (`homo.cpp`) | no graph needs more than 4 colours; bridgeless graphs without colouring only at n = 4, 10 (3), 14 (1), 16 (1); none at 18, 20 |
| Paper/EnergyIndependence `uniform_gap` | all connected imperfect graphs n <= 8 | smallest gap is C5 (0.236); nothing else below 0.30 |
