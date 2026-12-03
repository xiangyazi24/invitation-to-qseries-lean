import QseriesFormalization.Chapter01

/-! # Chapter 1 — `partitionCount 28 = 3718`

Proof: `Ch01.partitionCountRec_eq_partitionCount` (Euler's pentagonal recurrence,
proved in `Chapter01` from Euler's identity and the pentagonal number theorem)
reduces the claim to evaluating the computable recurrence `partitionCountRec 28`.
-/

namespace QseriesFormalization
namespace Ch01

theorem partitionCount_twentyeight : partitionCount 28 = 3718 := by
  rw [← partitionCountRec_eq_partitionCount]
  decide

end Ch01
end QseriesFormalization
