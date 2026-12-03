import QseriesFormalization.Chapter01

/-! # Chapter 1 — `partitionCount 37 = 21637`

Proof: `Ch01.partitionCountRec_eq_partitionCount` (Euler's pentagonal recurrence,
proved in `Chapter01` from Euler's identity and the pentagonal number theorem)
reduces the claim to evaluating the computable recurrence `partitionCountRec 37`.
-/

namespace QseriesFormalization
namespace Ch01

theorem partitionCount_thirtyseven : partitionCount 37 = 21637 := by
  rw [← partitionCountRec_eq_partitionCount]
  decide

end Ch01
end QseriesFormalization
