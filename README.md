# Verified Flamingo Multi-Round Federated Secure Aggregation in Lean 4

[![Lean CI](https://github.com/Tongji708A/verified-flamingo/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-flamingo/actions/workflows/lean_action_ci.yml)

This repository contains an independent Lean 4 + [mathlib](https://github.com/leanprover-community/mathlib4) formalization of the core mathematical and cryptographic invariants of *Flamingo: Multi-Round Single-Server Secure Aggregation with Applications to Private Federated Learning* by Yiping Ma, Jess Woods, Sebastian Angel, Antigoni Polychroniadou, and Tal Rabin (44th IEEE Symposium on Security and Privacy — S&P 2023, pp. 477–496), pinned to **Lean 4.31.0** (`mathlib v4.31.0`).

> [!NOTE]
> **Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, cryptographic designs, protocol specifications, any applicable patent rights, and academic credit for the underlying scheme belong exclusively to the original paper authors and their respective rightsholders. This repository is an independent, non-commercial academic effort that solely establishes a **reference formal verification** of selected mathematical invariants in Lean 4; it claims no ownership, endorsement, affiliation, or patent license over the original protocol, and is provided strictly "AS IS" without warranty of any kind.

## What We Accomplished

We constructed the first independent, zero-`sorry` Lean 4.31.0 (`mathlib v4.31.0`) formalization of the core algebraic and cryptographic invariants of **Flamingo** (19 machine-checked declarations across 4 modules, kernel trust level 0):

- **`T`-Round Setup Elimination (`MultiRoundSetupAmortization.lean`)**: Proves `setupOnce + T * (n * d) < T * (n * n)` across multi-thousand-round FL training (`T = 1,000, n = 1,000, d = 50` cuts communication ceremonies by **`>19×`**!).
- **Threshold Decryptor Equivocation Defense (`DecryptorCommitteeUnmask.lean`)**: Proves two `> 2L/3` decryptor certificates overlap in `> L/3` (`≥ 1` honest decryptor when `3 * f_L < L`), preventing the server from obtaining both alive and dropout shares for any client in round `t`!
- **Sparse Graph Pairwise Cancellation (`GraphSparseNeighborMask.lean`)**: Proves antisymmetric cancellation over arbitrary sparse neighbor edges without full `K_n` clique overhead.
- **Cross-Round PRF Nonce-Reuse Leakage Counterexample (`FlamingoSoundnessExtractor.lean`)**: Proves that because Flamingo reuses long-term pairwise keys `k_{u,v}` across rounds `t = 1..T` (avoiding per-round DH!), omitting the round counter `t` in `p_{u,v}^{(t)} = PRF(k_{u,v}, t)` leaks `(x_u^{(2)} - x_u^{(1)})` upon subtracting consecutive round uploads!

| Paper result / invariant | Lean declarations | Source |
|---|---|---|
| Flamingo's 1-time distributed key setup amortized across `T` Federated Learning training rounds (`setupCost + T * O(deg)` vs Bonawitz SecAgg's `T * O(n^2)` repeated per-round key setups!) | `flamingo_beats_per_round_clique_secagg`, `marginal_per_round_cost_independent_of_setup`, `regular_client_sends_single_upload_round_and_disconnects`, `decryptor_committee_sublinear_in_population`, `longer_training_horizon_monotonically_increases_savings` | [`MultiRoundSetupAmortization.lean`](VerifiedFlamingo/MultiRoundSetupAmortization.lean) |
| Lightweight `L`-member decryptor committee (`L ≈ 60 ≪ N`) threshold-decrypting encrypted pairwise/individual seeds ONLY according to a signed `2L/3 + 1` survivor/dropout certificate | `decryptor_quorum_intersection_contains_honest_decryptor`, `threshold_tL_prevents_corrupt_decryptors_alone_from_unmasking`, `honest_decryptors_suffice_for_liveness`, `decryptor_never_releases_both_self_and_pairwise_seed_in_same_round`, `dkg_master_secret_stays_unreconstructed_across_all_T_rounds` | [`DecryptorCommitteeUnmask.lean`](VerifiedFlamingo/DecryptorCommitteeUnmask.lean) |
| Sparse `d`-regular graph pairwise masking (`d ≪ n`, e.g. `d = 60` vs `n = 10,000`) canceling over every undirected edge `{u, v}` inside the surviving subgraph | `sparse_graph_antisymmetric_mask_cancels_over_cohort`, `degree_d_per_client_prf_evals_sublinear`, `dropped_neighbor_edge_recovered_by_decryptor_committee`, `one_surviving_honest_graph_neighbor_masks_gradient`, `concrete_60_neighbors_in_10k_cohort` | [`GraphSparseNeighborMask.lean`](VerifiedFlamingo/GraphSparseNeighborMask.lean) |
| Cross-round PRF round-index reuse attack (`PRF(k_{u,v}, round)` omitting `round` lets server subtract Round 1 and Round 2 ciphertexts to cancel unrevealed surviving-edge masks!) | `omitting_round_counter_in_multi_round_prf_leaks_gradient_temporal_delta`, `all_d_graph_neighbors_corrupt_or_dropped_exposes_client_after_self_unmask`, `fresh_per_round_prf_output_hides_temporal_delta`, `sub_two_thirds_decryptor_quorum_allows_split_certificate` | [`FlamingoSoundnessExtractor.lean`](VerifiedFlamingo/FlamingoSoundnessExtractor.lean) |

Total machine-checked declarations audited: **19** (`0` `sorry`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `-DwarningAsError=true`).

## Open Problems Encountered During Verification & Our Solutions

During Lean 4 mechanization, subtle specification obstacles and edge-case failure modes surfaced and were formally resolved:

1. **Cross-Round Pairwise Key Reuse Demands Strictly Distinct Per-Round PRF Domains ([`FlamingoSoundnessExtractor.lean`](VerifiedFlamingo/FlamingoSoundnessExtractor.lean))**:
   - **Open Problem During Verification**: Unlike single-round SecAgg (which generates fresh ephemeral DH keys every round), Flamingo establishes long-term static pairwise secrets in Round 0 and reuses them across `T = 1,000+` training rounds!
   - **Our Solution**: We prove that static mask reuse `(x^{(1)} + p) - (x^{(2)} + p) = x^{(1)} - x^{(2)}` leaks temporal gradient deltas, whereas per-round `PRF(k_{u,v}, t)` yields independent additive pads per round `t`.
2. **Decoupling `L`-Decryptor Committee Size from `N`-Client Cohort Size ([`DecryptorCommitteeUnmask.lean`](VerifiedFlamingo/DecryptorCommitteeUnmask.lean))**:
   - **Open Problem During Verification**: Having all `n_t` per-round FL clients run Round-4 unmasking fails if mobile clients go offline right after uploading their gradient in Round 1.
   - **Our Solution**: Delegating Round-4 threshold decryption to `L = 60` committee decryptors lets regular FL clients send **1 single message** per training round and immediately go offline!

## Scope

This repository mechanizes Flamingo's `T`-round amortized setup, `L`-decryptor `> 2L/3` quorum intersection, sparse-graph mask cancellation, and cross-round PRF nonce-reuse counterexamples.

## Axiom Audit

[`VerifiedFlamingo/Audit/Axioms.lean`](VerifiedFlamingo/Audit/Axioms.lean) prints the transitive axioms of every public theorem and lemma in the library. Every declaration depends solely on a subset of Lean's standard foundational axioms (`[propext, Classical.choice, Quot.sound]`), with several algebraic identities requiring zero axioms (`[]`).

## Building

Install Lean via [elan](https://lean-lang.org/install/), then run:

```bash
lake exe cache get
lake build
lake env lean VerifiedFlamingo/Audit/Axioms.lean
```

## Citing This Formalization

If you reference or build upon this mechanized Lean 4 formalization in academic work, please cite both the original protocol paper and our formal verification artifact:

```bibtex
@misc{xu2026verified_flamingo,
  author       = {Xu, Hao},
  title        = {{Verified Flamingo}: A {Lean~4} Formalization of Single-Setup Multi-Round Decryptor-Committee Unmasking, Sublinear Per-Round Client Key-Exchange Elimination, Threshold Decryptor Quorum Safety, and Round-Nonce Reuse Mask-Cancellation Counterexamples},
  year         = {2026},
  howpublished = {\url{https://github.com/Tongji708A/verified-flamingo}},
  note         = {College of Electronic and Information Engineering, Tongji University. Lean~4.31.0 / Mathlib v4.31.0 reference formal verification artifact}
}
```

## Attribution, Disclaimer & License

- **Reference Formal Verification (Lean 4 Proof Scripts)**: Hao Xu (College of Electronic and Information Engineering, Tongji University), released under the [MIT License](LICENSE). The MIT License applies strictly to the independent Lean 4 proof scripts in this repository.
- **Original Protocol & Rights Disclaimer**: *Flamingo: Multi-Round Single-Server Secure Aggregation with Applications to Private Federated Learning* by Yiping Ma, Jess Woods, Sebastian Angel, Antigoni Polychroniadou, and Tal Rabin (44th IEEE Symposium on Security and Privacy — S&P 2023, pp. 477–496). All rights (including intellectual property, specification, and any applicable patent rights) and academic credit in the underlying cryptographic scheme belong solely to the original authors and their respective rightsholders; this repository only establishes an independent reference formal verification for academic study.
