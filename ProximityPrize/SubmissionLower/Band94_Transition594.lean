import ProximityPrize.SubmissionLower.Z6969Pack0558

/-! # Transition sources at agreement 179594 (Band94 fork)

Verbatim copies of `Research6969.TransitionArithmetic` (Z6969Pack0558 lines 1245–1259) and
`Research6969.TransitionSources` (lines 2656–2693) in namespaces
`Research6969.TransitionArithmetic594` / `Research6969.TransitionSources594`,
with `TransitionArithmetic.agreement := 179604` replaced by `179594`.

The originals are hard-wired to 179604, so `Free.row` returns rows at
`cutoffCount _ 179604 _ _ - 1` and `Free.width` is a 179604 `WidthGuard`. The Band94 fork
(`Prefix6969KnownHelper594.Plan` sources, consumed in `Prefix6969Main594`) needs them at 179594.
Feeding the originals in would be the q25 literal-mixing failure.
PR 814 lineage credit: gunjoh001, SinatrasC, Meganpark980320, tianhanz. -/

set_option Elab.async false

namespace Research6969.TransitionArithmetic594
open _root_.Research6966.FarSourceArithmetic (Request fastPhase fastPhase_eq)
open _root_.Lower6960.HelperSource (gain surplus gain_eq_compressed)
abbrev agreement : ℕ := 179594
def value (q:Request) (h:ℕ) : ℤ :=
  (fastPhase q.bank.shape agreement h q.reserve q.slope q.excess q.seed 0-
    fastPhase q.bank.shape agreement h q.reserve q.slope q.excess q.seed 1:ℕ) -
    (P1_7.debit h q.bank:ℤ)

theorem value_eq (q:Request) (h:ℕ) (pos:0<q.slope) (narrow:q.bank.shape.J<131071-h) :
    value q h=surplus q.bank agreement h q.reserve q.slope q.excess q.seed := by
  unfold value surplus
  rw [gain_eq_compressed _ _ _ _ _ _ _ pos,fastPhase_eq _ _ _ _ _ _ _ _ narrow,fastPhase_eq _ _ _ _ _ _ _ _ narrow]

end Research6969.TransitionArithmetic594

section Band94Source0580
set_option autoImplicit true
namespace Research6969.TransitionSources594
open K1_14 (L)
open K1_14_1 (PoleData CRTLift evaluated)
open Lower6960
open TransitionArithmetic594 (agreement value value_eq)
open _root_.Research6966.FarSourceArithmetic (Request)

def request (r:ℕ) (b:P1_7.Bank):Request:=⟨b,r,b.shape.J+1,0,0⟩

structure Free (first r:ℕ) (b:P1_7.Bank) : Prop where
  rank:P3_7_1.BankOK b
  reserve_fit:2*r≤b.shape.B
  narrow:b.shape.J<131071-(first+1)
  width:HelperSource.WidthGuard b agreement first r
  positive:0<value (request r b) first
  grows:value (request r b) first≤value (request r b) (first+1)

/-- Each verified row supplies an actual nonzero interpolation polynomial
at every height in its interval. -/
theorem Free.row {first r:ℕ} {b:P1_7.Bank} (cert:Free first r b)
    {h:ℕ} {D:PoleData h} (Crt:CRTLift D) (word:K1.I→L)
    (hh:0<h) (lo:first≤h) (hi:h≤131070) :
    ∃ P∈evaluated Crt word b.shape (HelperSource.cutoffCount b.shape agreement h r-1),P≠0 := by
  let q:=request r b
  have width:=HelperSource.width_at_height _ _ _ _ _ lo (by omega) cert.reserve_fit cert.width
  have before:=cert.narrow.trans_le (Nat.sub_le_sub_left (Nat.le_succ first) _)
  have pos:=cert.positive
  have grow:=cert.grows
  rw [value_eq _ _ (Nat.succ_pos _) before] at pos
  rw [value_eq _ _ (Nat.succ_pos _) before,value_eq _ _ (Nat.succ_pos _) cert.narrow] at grow
  have gain:=HelperSource.surplus_positive b agreement first h r (b.shape.J+1) 0 0 lo hi pos grow
  rw [FreeSource.gain_eq_raw _ _ _ _ (by omega)] at gain
  exact FreeSource.nonzero_row Crt word b agreement r hh hi cert.rank width gain

end Research6969.TransitionSources594
end Band94Source0580
