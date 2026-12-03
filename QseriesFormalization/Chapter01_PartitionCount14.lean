import QseriesFormalization.Chapter01

/-!
# Chapter 1 — `partitionCount 14 = 135` via the Euler-pentagonal recurrence

p(14) = p(13) + p(12) − p(9) − p(7) + p(2)
      = 101 + 77 − 30 − 15 + 2 = 135.

Pentagonal signs at 14 are zero (14 ∉ pentagonal-number set near 14).

Proof: `Ch01.partitionCountRec_eq_partitionCount` (Euler's pentagonal recurrence,
proved in `Chapter01` from Euler's identity and the pentagonal number theorem)
reduces the claim to evaluating the computable recurrence `partitionCountRec 14`.
-/

namespace QseriesFormalization
namespace Ch01

/-- **Chan §1: `p(14) = 135`**. -/
theorem partitionCount_fourteen : partitionCount 14 = 135 := by
  rw [← partitionCountRec_eq_partitionCount]
  decide

end Ch01
end QseriesFormalization
