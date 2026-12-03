import QseriesFormalization.Chapter01

/-!
# Chapter 1 — `partitionCount 15 = 176` via the Euler-pentagonal recurrence

15 is a pentagonal number (15 = 3·(3·3 + 1)/2), so σ(15) = (-1)^3 = -1.
The recurrence at n = 15:

  p(15) = p(14) + p(13) − p(10) − p(8) + p(3) + p(0)
        = 135 + 101 − 42 − 22 + 3 + 1 = 176.

Proof: `Ch01.partitionCountRec_eq_partitionCount` (Euler's pentagonal recurrence,
proved in `Chapter01` from Euler's identity and the pentagonal number theorem)
reduces the claim to evaluating the computable recurrence `partitionCountRec 15`.
-/

namespace QseriesFormalization
namespace Ch01

/-- **Chan §1: `p(15) = 176`**.  Note σ(15) = -1, so `p(0) · σ(15)` enters
the recurrence non-trivially. -/
theorem partitionCount_fifteen : partitionCount 15 = 176 := by
  rw [← partitionCountRec_eq_partitionCount]
  decide

end Ch01
end QseriesFormalization
