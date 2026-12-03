import QseriesFormalization.Chapter01_GenFun
import QseriesFormalization.Chapter05_Franklin

/-!
# Chapter 1 — `partitionCount 12 = 77` via the Euler-pentagonal recurrence

Chan §1 establishes the partition counting function `p(n)`.  This file
extends the verified values `partitionCount_zero .. partitionCount_eleven`
by one step:

  p(12) = 77

The coefficient of `q^12` in Euler's identity `(∑ p(n) qⁿ) · (q;q)∞ = 1` is the
Euler-pentagonal recurrence

  p(12) − p(11) − p(10) + p(7) + p(5) − p(0) = 0

(from the non-zero pentagonal coefficients at `m ∈ {1,2,5,7,12}`), so
`p(12) = 56 + 42 − 15 − 7 + 1 = 77`. The proof uses the general form of this
recurrence, `Ch01.partitionCountRec_eq_partitionCount`, and evaluates the
computable recurrence `partitionCountRec 12`.
-/

namespace QseriesFormalization
namespace Ch01

open QseriesFormalization.PartIV.Ch19

/-- Pentagonal sign values at `0..12` (small concrete computations).
Made public so downstream `Chapter01_PartitionCount{13,14,...}.lean` files
can re-use the same bundle of small `decide` checks without re-doing them. -/
theorem pentagonalSign_values :
    QseriesFormalization.PartI.Ch04Franklin.pentagonalSign 0 = 1 ∧
    QseriesFormalization.PartI.Ch04Franklin.pentagonalSign 1 = -1 ∧
    QseriesFormalization.PartI.Ch04Franklin.pentagonalSign 2 = -1 ∧
    QseriesFormalization.PartI.Ch04Franklin.pentagonalSign 3 = 0 ∧
    QseriesFormalization.PartI.Ch04Franklin.pentagonalSign 4 = 0 ∧
    QseriesFormalization.PartI.Ch04Franklin.pentagonalSign 5 = 1 ∧
    QseriesFormalization.PartI.Ch04Franklin.pentagonalSign 6 = 0 ∧
    QseriesFormalization.PartI.Ch04Franklin.pentagonalSign 7 = 1 ∧
    QseriesFormalization.PartI.Ch04Franklin.pentagonalSign 8 = 0 ∧
    QseriesFormalization.PartI.Ch04Franklin.pentagonalSign 9 = 0 ∧
    QseriesFormalization.PartI.Ch04Franklin.pentagonalSign 10 = 0 ∧
    QseriesFormalization.PartI.Ch04Franklin.pentagonalSign 11 = 0 ∧
    QseriesFormalization.PartI.Ch04Franklin.pentagonalSign 12 = -1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    decide

/-- **Chan §1: `p(12) = 77`**.

This extends the explicit-value chain `partitionCount_zero ..
partitionCount_eleven` by one. Proof: `partitionCountRec_eq_partitionCount`
(Euler's pentagonal recurrence, proved in `Chapter01` from Euler's identity
and the pentagonal number theorem) reduces the claim to evaluating the
computable recurrence `partitionCountRec 12`. -/
theorem partitionCount_twelve : partitionCount 12 = 77 := by
  rw [← partitionCountRec_eq_partitionCount]
  decide

end Ch01
end QseriesFormalization
