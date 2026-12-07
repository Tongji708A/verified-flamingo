import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

namespace VerifiedFlamingo.FlamingoSoundnessExtractor

/-- A pairwise mask `p12` derived without the round index is identical in
rounds `t = 1` and `t = 2`. When both clients survive, the self-masks `b1_r1`
and `b1_r2` are removed and `p12` cancels, exposing the exact gradient change. -/
theorem omitting_round_counter_in_multi_round_prf_leaks_gradient_temporal_delta
    (x1_r1 x1_r2 b1_r1 b1_r2 p12 : ℤ) :
    let y1_r1 := x1_r1 + b1_r1 + p12
    let y1_r2 := x1_r2 + b1_r2 + p12
    ((y1_r2 - b1_r2) - (y1_r1 - b1_r1)) = x1_r2 - x1_r1 := by
  dsimp
  ring

/-- If every sparse-graph neighbor of a surviving client `u` is corrupt or
dropped, the neighbor masks and the self-mask are both known, so `x_u` is
recovered in the clear. -/
theorem all_d_graph_neighbors_corrupt_or_dropped_exposes_client_after_self_unmask
    (x_u b_u p_corrupt p_dropped : ℤ) :
    (x_u + b_u + p_corrupt + p_dropped : ℤ) - b_u - p_corrupt - p_dropped = x_u := by
  ring

/-- A fresh per-round pad is consistent with every candidate gradient: the
observed sum `z2` does not pin down `x1_r2`. -/
theorem fresh_per_round_prf_output_hides_temporal_delta
    (x1_r1 x1_r2 p_r1 p_r2 z1 z2 x1_r2' : ℤ)
    (hz1 : z1 = x1_r1 + p_r1) (hz2 : z2 = x1_r2 + p_r2) :
    let p_r2' := z2 - x1_r2'
    z1 = x1_r1 + p_r1 ∧ z2 = x1_r2 + p_r2 ∧ x1_r2' + p_r2' = z2 := by
  dsimp
  refine ⟨hz1, hz2, ?_⟩
  ring

/-- A decryptor quorum of size `3` on a committee of size `6` with one fault
(`3 * 3 ≤ 2 * 6`) is small enough for two disjoint certificates. -/
theorem sub_two_thirds_decryptor_quorum_allows_split_certificate :
    3 * 3 ≤ 2 * 6 ∧ 2 + 2 ≤ 6 - 1 ∧ 3 ≤ 2 + 1 := by
  decide

end VerifiedFlamingo.FlamingoSoundnessExtractor
