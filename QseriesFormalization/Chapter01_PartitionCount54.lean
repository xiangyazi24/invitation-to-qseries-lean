import QseriesFormalization.Chapter01

/-!
# Chapter 1 — `partitionCount 54 = 386155`

p(54) is the unique partition count that enables **two** new Ramanujan
congruence cases simultaneously:
  - `5 ∣ p(54)` at n = 10  (since 5·10 + 4 = 54)
  - `7 ∣ p(54)` at n = 7   (since 7·7 + 5 = 54)

Verified: 386155 = 77231·5 = 55165·7.

Proof: `Ch01.partitionCountRec_eq_partitionCount` (Euler's pentagonal recurrence,
proved in `Chapter01` from Euler's identity and the pentagonal number theorem)
reduces the claim to evaluating the computable recurrence `partitionCountRec 54`.
-/

namespace QseriesFormalization
namespace Ch01

theorem partitionCount_fiftyfour : partitionCount 54 = 386155 := by
  rw [← partitionCountRec_eq_partitionCount]
  decide

end Ch01
end QseriesFormalization
