import ProximityPrize.SubmissionBinaryLower.FlatZero72
import ProximityPrize.SubmissionBinaryLower.RatioStep70
set_option Elab.async false

set_option linter.all false
set_option maxHeartbeats 1200000
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430 B6430Wall1R B6407NativePlace
theorem flat_nil_toll72 {kind:TerminalSiteKind} {s:TerminalPointNumbers} {db dp dt b u n D:ℤ}
  (pr:TerminalPointRows kind s) (mv:TMove51 db dp dt kind s)
  (ft:Frame 5 0 kind.lowAllowance b kind.threeCredit s.determinantRoot
    (2*s.terminalDenominator+s.finalSource) s.finalSource (s.secondNumerator-s.firstDirection)
    s.secondNumerator s.leading s.secondDenominator u n D)
  (_dbn:0≤db) (tw:(s.finalSource+u)%8≤1)
  (nd:u=0 → 0<n → 0<s.secondNumerator → n-n%2≤D ∧ (D+s.finalSource≤0 ∨ 8∣D+2*s.finalSource))
  (ds:s.secondDenominator+s.leading+2*s.secondNumerator-(s.secondNumerator-s.firstDirection)-
    (2*s.terminalDenominator+s.finalSource)-s.finalSource-1≤D+u) :
  let k:=s.determinantRoot
  let e:=s.finalSource
  let r:=2*s.terminalDenominator+e
  let g:=s.secondNumerator
  let w:=g-s.firstDirection
  let i:=kind.lowAllowance
  404*db+316*dp-632*dt≤157*k+159*r-2*e+69*w-298*g+88*i+157*D:=by
 dsimp only
 have ok:=flatZero72 ft tw nd ds
 rcases mv with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,raw⟩|⟨rfl,rfl,_,_,_⟩
 ·simpa using ok
 ·obtain ⟨k,r,w,e⟩:=raw.paid pr
  have ou:=ft.ord
  have zd:=ft.zd
  norm_num at ou zd
  have hd:=ft.lo
  have gg:=raw.noG
  have lo:=raw.low
  clear * - k r w e ou zd hd gg lo
  omega
 clear * - ok;omega
end ProximityPrize.SubmissionBinaryLower.T60
