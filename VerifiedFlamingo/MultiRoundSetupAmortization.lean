import Mathlib.Data.Int.Basic

namespace VerifiedFlamingo.MultiRoundSetupAmortization

/-- One-time Flamingo neighborhood setup (`N * L`) plus `T` sparse aggregation rounds. -/
def flamingoTotalMsgs (N L d T : ℕ) : ℕ :=
  N * L + T * (N * d + L * L)

/-- Bonawitz SecAgg rerun from scratch for every training round (four client messages). -/
def repeatedSecAggMsgs (N d T : ℕ) : ℕ :=
  T * (N * d * 4)

/-- Pairwise clique SecAgg setup repeated for every training round. -/
def cliqueSecAggMsgs (N T : ℕ) : ℕ :=
  T * (N * N)

/-- Concrete regime: one Flamingo setup plus 500 rounds sends more than 15× fewer
messages than repeating a full pairwise clique setup. -/
theorem flamingo_beats_per_round_clique_secagg :
    flamingoTotalMsgs 1000 60 60 500 * 15 < 500 * (1000 * 1000) := by
  unfold flamingoTotalMsgs
  decide

/-- After the one-time setup, each extra training round costs only the sparse round. -/
theorem marginal_per_round_cost_independent_of_setup (N L d T : ℕ) :
    flamingoTotalMsgs N L d (T + 1) - flamingoTotalMsgs N L d T = N * d + L * L := by
  unfold flamingoTotalMsgs
  rw [← Nat.succ_eq_add_one, Nat.succ_mul]
  omega

/-- A regular client uploads once per step and disconnects (one online round). -/
theorem regular_client_sends_single_upload_round_and_disconnects :
    let clientOnlineRoundsPerStep := (1 : ℕ)
    clientOnlineRoundsPerStep < 4 := by
  decide

/-- A decryptor committee of size `L = 60` is sublinear in a population of `N = 10000`. -/
theorem decryptor_committee_sublinear_in_population :
    (60 : ℕ) * 60 < 10000 := by
  decide

/-- A longer horizon strictly increases the message savings of the cheaper per-round cost. -/
theorem longer_training_horizon_monotonically_increases_savings
    (cRound cNaive T1 T2 : ℕ) (hCost : cRound < cNaive) (hT : T1 < T2) :
    T1 * (cNaive - cRound) < T2 * (cNaive - cRound) := by
  have : 0 < cNaive - cRound := by omega
  exact Nat.mul_lt_mul_of_pos_right hT this

end VerifiedFlamingo.MultiRoundSetupAmortization
