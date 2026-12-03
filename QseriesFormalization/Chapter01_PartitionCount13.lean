import QseriesFormalization.Chapter01

/-!
# Chapter 1 — `partitionCount 13 = 101` via the Euler-pentagonal recurrence

The value is the coefficient of `q^13` in Euler's identity
`(∑ p(n) qⁿ) · (q;q)∞ = 1`.

Pentagonal signs at `0..13`: non-zero at `m ∈ {0, 1, 2, 5, 7, 12}`,
with signs `+1, -1, -1, +1, +1, -1`.  The recurrence at `n = 13` is

  p(13) − p(12) − p(11) + p(8) + p(6) − p(1) = 0,

so `p(13) = 77 + 56 − 22 − 11 + 1 = 101`.

Proof: `Ch01.partitionCountRec_eq_partitionCount` (Euler's pentagonal recurrence,
proved in `Chapter01` from Euler's identity and the pentagonal number theorem)
reduces the claim to evaluating the computable recurrence `partitionCountRec 13`.
-/

namespace QseriesFormalization
namespace Ch01

/-- **Chan §1: `p(13) = 101`**. -/
theorem partitionCount_thirteen : partitionCount 13 = 101 := by
  rw [← partitionCountRec_eq_partitionCount]
  decide

end Ch01
end QseriesFormalization
