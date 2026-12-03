import QseriesFormalization.Chapter01

/-!
# Chapter 1 — `partitionCount 51 = 239943`

51 is the next pentagonal number after 40: `51 = 6·(3·6 − 1)/2` (k=6 minus
side), so σ(51) = (−1)^6 = +1.

  p(51) = p(50) + p(49) − p(46) − p(44) + p(39) + p(36) − p(29) − p(25)
              + p(16) + p(11) − p(0)
        = 204226 + 173525 − 105558 − 75175 + 31185 + 17977 − 4565 − 1958
              + 231 + 56 − 1
        = 239943.

Proof: `Ch01.partitionCountRec_eq_partitionCount` (Euler's pentagonal recurrence,
proved in `Chapter01` from Euler's identity and the pentagonal number theorem)
reduces the claim to evaluating the computable recurrence `partitionCountRec 51`.
-/

namespace QseriesFormalization
namespace Ch01

theorem partitionCount_fiftyone : partitionCount 51 = 239943 := by
  rw [← partitionCountRec_eq_partitionCount]
  decide

end Ch01
end QseriesFormalization
