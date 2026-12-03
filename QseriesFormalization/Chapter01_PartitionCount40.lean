import QseriesFormalization.Chapter01

/-!
# Chapter 1 — `partitionCount 40 = 37338`

40 is pentagonal (k=5 plus side: `40 = 5·(3·5+1)/2`), so σ(40) = (−1)^5 = −1.
This is the second pentagonal-driven contribution after σ(35).  The
recurrence picks up `p(0)·σ(40) = +1` (negated to `−1` in the convolution
sum, giving `+p(0)` on the RHS).

  p(40) = p(39) + p(38) − p(35) − p(33) + p(28) + p(25) − p(18) − p(14) + p(5) + p(0)
        = 31185 + 26015 − 14883 − 10143 + 3718 + 1958 − 385 − 135 + 7 + 1
        = 37338.

Proof: `Ch01.partitionCountRec_eq_partitionCount` (Euler's pentagonal recurrence,
proved in `Chapter01` from Euler's identity and the pentagonal number theorem)
reduces the claim to evaluating the computable recurrence `partitionCountRec 40`.
-/

namespace QseriesFormalization
namespace Ch01

theorem partitionCount_forty : partitionCount 40 = 37338 := by
  rw [← partitionCountRec_eq_partitionCount]
  decide

end Ch01
end QseriesFormalization
