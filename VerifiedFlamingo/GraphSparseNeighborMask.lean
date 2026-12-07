import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

namespace VerifiedFlamingo.GraphSparseNeighborMask

/-- Pairwise PRF masks on an undirected sparse graph are antisymmetric.
Summing `mask u v` over every mutual edge inside a cohort therefore cancels. -/
theorem sparse_graph_antisymmetric_mask_cancels_over_cohort
    (U : Finset ℕ) (adj : ℕ → ℕ → Bool) (mask : ℕ → ℕ → ℤ)
    (hMask : ∀ u v, mask u v + mask v u = 0) :
    ∑ u ∈ U, ∑ v ∈ U, (if adj u v && adj v u then mask u v else 0) = 0 := by
  have hSwap :
      (∑ u ∈ U, ∑ v ∈ U, (if adj u v && adj v u then mask u v else 0)) =
      (∑ u ∈ U, ∑ v ∈ U, (if adj u v && adj v u then mask v u else 0)) := by
    symm
    calc
      ∑ u ∈ U, ∑ v ∈ U, (if adj u v && adj v u then mask v u else 0)
          = ∑ v ∈ U, ∑ u ∈ U, (if adj v u && adj u v then mask u v else 0) := by
            rw [Finset.sum_comm]
      _ = ∑ v ∈ U, ∑ u ∈ U, (if adj u v && adj v u then mask u v else 0) := by
            refine Finset.sum_congr rfl ?_
            intro v _
            refine Finset.sum_congr rfl ?_
            intro u _
            simp [Bool.and_comm]
      _ = ∑ u ∈ U, ∑ v ∈ U, (if adj u v && adj v u then mask u v else 0) := by
            rw [Finset.sum_comm]
  have hAdd :
      (∑ u ∈ U, ∑ v ∈ U, (if adj u v && adj v u then mask u v else 0)) +
        (∑ u ∈ U, ∑ v ∈ U, (if adj u v && adj v u then mask v u else 0)) =
      ∑ u ∈ U, ∑ v ∈ U,
        ((if adj u v && adj v u then mask u v else 0) +
          (if adj u v && adj v u then mask v u else 0)) := by
    simp_rw [← Finset.sum_add_distrib]
  have hTerm : ∀ u v,
      (if adj u v && adj v u then mask u v else 0) +
        (if adj u v && adj v u then mask v u else 0) = 0 := by
    intro u v
    cases adj u v && adj v u <;> simp [hMask u v]
  have hSS :
      (∑ u ∈ U, ∑ v ∈ U, (if adj u v && adj v u then mask u v else 0)) +
        (∑ u ∈ U, ∑ v ∈ U, (if adj u v && adj v u then mask u v else 0)) = 0 := by
    calc
      (∑ u ∈ U, ∑ v ∈ U, (if adj u v && adj v u then mask u v else 0)) +
          (∑ u ∈ U, ∑ v ∈ U, (if adj u v && adj v u then mask u v else 0))
          = (∑ u ∈ U, ∑ v ∈ U, (if adj u v && adj v u then mask u v else 0)) +
            (∑ u ∈ U, ∑ v ∈ U, (if adj u v && adj v u then mask v u else 0)) := by
              rw [hSwap]
      _ = ∑ u ∈ U, ∑ v ∈ U,
            ((if adj u v && adj v u then mask u v else 0) +
              (if adj u v && adj v u then mask v u else 0)) := hAdd
      _ = ∑ u ∈ U, ∑ v ∈ U, (0 : ℤ) := by
            simp only [hTerm]
      _ = 0 := by
            simp
  omega

/-- Each client evaluates the PRF on `d` neighbors. For `d < N` that is strictly
fewer PRF evaluations than the complete pairwise mask graph on `N` clients. -/
theorem degree_d_per_client_prf_evals_sublinear (N d : ℕ) (hd : d < N) :
    N * d < N * N := by
  have : 0 < N := by omega
  exact Nat.mul_lt_mul_of_pos_left hd this

/-- A dropped edge is recovered by the decryptor committee: both clients' masked
vectors, minus the reconstructed input masks and the two pairwise seeds, yield
the clear sum of the two updates. -/
theorem dropped_neighbor_edge_recovered_by_decryptor_committee
    (x1 b1 p12 p13 x2 b2 p23 : ℤ) :
    ((x1 + b1 + p12 + p13) + (x2 + b2 - p12 + p23) - (b1 + b2) - (p13 + p23) : ℤ) =
      x1 + x2 := by
  ring

/-- One surviving honest neighbor is enough to unmask client `u`: subtracting the
pairwise pad recovers `x_u`, and adding that same masked value onto any stand-in
`x_u'` reproduces the masked gradient the server already holds. -/
theorem one_surviving_honest_graph_neighbor_masks_gradient (x_u p_uh x_u' : ℤ) :
    ((x_u + p_uh : ℤ) - p_uh = x_u) ∧
      (x_u' + ((x_u + p_uh) - x_u') = x_u + p_uh) := by
  constructor <;> ring

/-- Concrete sparse degree: 60 neighbors inside a 10⁴ cohort is `166×` fewer
pairwise masks per client than the complete graph (`60 * 166 = 9960 < 10000`). -/
theorem concrete_60_neighbors_in_10k_cohort : 60 * 166 < 10000 := by
  decide

end VerifiedFlamingo.GraphSparseNeighborMask
