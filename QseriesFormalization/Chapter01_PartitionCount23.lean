import QseriesFormalization.Chapter01

/-!
# Chapter 1 — `partitionCount 23 = 1255`

For n ≥ 22, the recurrence picks up the next-pentagonal contribution
at m = 22 (σ(22) = +1).  At n = 23 this gives a non-trivial p(1)·σ(22)
term in the convolution:

  p(23) = p(22) + p(21) − p(18) − p(16) + p(11) + p(8) − p(1)
        = 1002 + 792 − 385 − 231 + 56 + 22 − 1 = 1255.

Proof: `Ch01.partitionCountRec_eq_partitionCount` (Euler's pentagonal recurrence,
proved in `Chapter01` from Euler's identity and the pentagonal number theorem)
reduces the claim to evaluating the computable recurrence `partitionCountRec 23`.
-/

namespace QseriesFormalization
namespace Ch01

theorem partitionCount_twentythree : partitionCount 23 = 1255 := by
  rw [← partitionCountRec_eq_partitionCount]
  decide

end Ch01
end QseriesFormalization
