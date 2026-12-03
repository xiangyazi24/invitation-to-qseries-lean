import QseriesFormalization.Chapter01

/-!
# Chapter 1 — `partitionCount 22 = 1002`

22 is the next pentagonal number after 15: `22 = 4·(3·4 − 1)/2`, so
`σ(22) = (−1)^4 = +1`.  The recurrence at `n = 22`:

  p(22) = p(21) + p(20) − p(17) − p(15) + p(10) + p(7) − p(0)·σ(22)
        = 792 + 627 − 297 − 176 + 42 + 15 − 1·1     (note σ(22) = +1 enters as +p(0)·1 negated)
        = 1002.

Proof: `Ch01.partitionCountRec_eq_partitionCount` (Euler's pentagonal recurrence,
proved in `Chapter01` from Euler's identity and the pentagonal number theorem)
reduces the claim to evaluating the computable recurrence `partitionCountRec 22`.
-/

namespace QseriesFormalization
namespace Ch01

theorem partitionCount_twentytwo : partitionCount 22 = 1002 := by
  rw [← partitionCountRec_eq_partitionCount]
  decide

end Ch01
end QseriesFormalization
