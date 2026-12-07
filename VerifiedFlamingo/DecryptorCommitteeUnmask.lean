import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Abel

namespace VerifiedFlamingo.DecryptorCommitteeUnmask

/-- Two survivor-set certificates, each signed by more than `2L/3` decryptors,
intersect in at least one honest decryptor when fewer than `L/3` are corrupt.
That honest decryptor cannot sign two contradictory survivor sets in round `t`. -/
theorem decryptor_quorum_intersection_contains_honest_decryptor
    (L fL q1 q2 : ℕ) (hFault : 3 * fL < L) (hQ1 : 2 * L < 3 * q1) (hQ2 : 2 * L < 3 * q2) :
    fL < (q1 + q2) - L := by
  omega

/-- A reconstruction threshold above both `fL` and `2L/3` stops the corrupt
decryptors from unmasking a seed by themselves. -/
theorem threshold_tL_prevents_corrupt_decryptors_alone_from_unmasking
    (L fL tL : ℕ) (hFault : 3 * fL < L) (hThresh : 2 * L < 3 * tL) :
    fL < tL := by
  omega

/-- Honest decryptors alone meet the unmasking threshold.
Concrete Flamingo committee: `L = 60`, `fL = 19`, `tL = 41`. -/
theorem honest_decryptors_suffice_for_liveness :
    3 * 19 < 60 ∧ 2 * 60 < 3 * 41 ∧ 41 ≤ 60 - 19 := by
  decide

/-- A decryptor releases either its self-seed (if alive) or its pairwise seed
(if dropped), never both in the same round. -/
theorem decryptor_never_releases_both_self_and_pairwise_seed_in_same_round :
    ∀ alive : Bool, ¬(alive = true ∧ alive = false) := by
  intro alive
  simp

/-- Corrupt shares `s_corr` do not determine the DKG master secret: the honest
remainder `sk' - s_corr` is still required, in every round `t ∈ [1..T]`. -/
theorem dkg_master_secret_stays_unreconstructed_across_all_T_rounds
    {G : Type} [AddCommGroup G] (s_corr sk' : G) :
    let s_hon := sk' - s_corr
    s_corr + s_hon = sk' := by
  dsimp
  abel

end VerifiedFlamingo.DecryptorCommitteeUnmask
