import QseriesFormalization.Chapter01

/-!
# Chapter 1 — `partitionCount 35 = 14883`

35 is the next pentagonal number after 26: `35 = 5·(3·5 − 1)/2` (k=5
minus side), so σ(35) = (−1)^5 = −1.  At n = 35 the recurrence picks up
p(0)·σ(35) = −1·1 = −1 as the new nontrivial contribution.

  p(35) = p(34) + p(33) − p(30) − p(28) + p(23) + p(20) − p(13) − p(9) + p(0)
        = 12310 + 10143 − 5604 − 3718 + 1255 + 627 − 101 − 30 + 1
        = 14883.

Proof: `Ch01.partitionCountRec_eq_partitionCount` (Euler's pentagonal recurrence,
proved in `Chapter01` from Euler's identity and the pentagonal number theorem)
reduces the claim to evaluating the computable recurrence `partitionCountRec 35`.
-/

namespace QseriesFormalization
namespace Ch01

theorem partitionCount_thirtyfive : partitionCount 35 = 14883 := by
  rw [← partitionCountRec_eq_partitionCount]
  decide

end Ch01
end QseriesFormalization
