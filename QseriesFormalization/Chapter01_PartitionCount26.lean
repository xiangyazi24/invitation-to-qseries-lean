import QseriesFormalization.Chapter01

/-!
# Chapter 1 — `partitionCount 26 = 2436`

26 is the second pentagonal number from k=4 (the "plus side"):
`26 = 4·(3·4 + 1)/2`, so σ(26) = (−1)^4 = +1.

This is the next non-zero σ after σ(22) = +1.

  p(26) = p(25) + p(24) − p(21) − p(19) + p(14) + p(11) − p(4) − p(0)
        = 1958 + 1575 − 792 − 490 + 135 + 56 − 5 − 1 = 2436.

Proof: `Ch01.partitionCountRec_eq_partitionCount` (Euler's pentagonal recurrence,
proved in `Chapter01` from Euler's identity and the pentagonal number theorem)
reduces the claim to evaluating the computable recurrence `partitionCountRec 26`.
-/

namespace QseriesFormalization
namespace Ch01

theorem partitionCount_twentysix : partitionCount 26 = 2436 := by
  rw [← partitionCountRec_eq_partitionCount]
  decide

end Ch01
end QseriesFormalization
