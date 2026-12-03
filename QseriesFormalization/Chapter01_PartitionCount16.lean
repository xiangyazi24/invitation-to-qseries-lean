import QseriesFormalization.Chapter01

/-!
# Chapter 1 — `partitionCount 16 = 231` via the Euler-pentagonal recurrence

  p(16) = p(15) + p(14) − p(11) − p(9) + p(4) + p(1)
        = 176 + 135 − 56 − 30 + 5 + 1 = 231.

σ(16) = 0 (16 is not pentagonal).

Proof: `Ch01.partitionCountRec_eq_partitionCount` (Euler's pentagonal recurrence,
proved in `Chapter01` from Euler's identity and the pentagonal number theorem)
reduces the claim to evaluating the computable recurrence `partitionCountRec 16`.
-/

namespace QseriesFormalization
namespace Ch01

theorem partitionCount_sixteen : partitionCount 16 = 231 := by
  rw [← partitionCountRec_eq_partitionCount]
  decide

end Ch01
end QseriesFormalization
