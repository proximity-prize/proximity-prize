import ProximityPrize.SubmissionBinaryLower.RatioLocal069
import ProximityPrize.SubmissionBinaryLower.RatioLocal169
import ProximityPrize.SubmissionBinaryLower.RatioLocal269
import ProximityPrize.SubmissionBinaryLower.ScoreSiteE32x60
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430 B6430Wall1R B6407NativePlace
theorem ratio_point69 {kind:TerminalSiteKind} {s:TerminalPointNumbers} {db dp dt b u n D y:ℤ}
  (pr:TerminalPointRows kind s) (mv:TMove51 db dp dt kind s)
  (ft:Frame 5 0 kind.lowAllowance b kind.threeCredit s.determinantRoot
    (2*s.terminalDenominator+s.finalSource) s.finalSource (s.secondNumerator-s.firstDirection)
    s.secondNumerator s.leading s.secondDenominator u n D)
  (bz:kind=.zero → b=0) (dbn:0≤db)
  (tw:(s.finalSource+u)%4 ≤ 1) (yl: -2*((s.finalSource+u)%2) ≤ y)
  (ny:u=0 → 0<n → 0<s.secondNumerator → n-n%2 ≤ D ∧ D-8 ≤ y ∧
    (s.secondNumerator-2*s.finalSource ≤ y ∨ 2*D-s.secondNumerator+2*s.finalSource ≤ y))
  (no:0<s.secondNumerator → kind.lowAllowance≤s.finalSource) :
  let k:=s.determinantRoot
  let e:=s.finalSource
  let r:=2*s.terminalDenominator+e
  let g:=s.secondNumerator
  let w:=g-s.firstDirection
  let i:=kind.lowAllowance
  let v:=kind.threeCredit
  721*db+373*dp ≤ 443*k+294*r-115*e-128*w-311*g+900*i-328*b-891*v+179*D+132*y ∧
  0 ≤ 1729*k+1271*r-1226*e-813*w-887*g+6000*i-2073*b-6000*v+45*D+842*y ∧
  0 ≤ 1828*k+1172*r-455*e-514*w-1272*g+6000*i-2179*b-6000*v+717*D+555*y:=by
 have ki:=ft.st.k
 have si:=ft.st.so
 have rn:=ft.st.rn
 have ii:=ft.st.ii
 have an:=ft.an
 have ha:4*(0:ℤ)≤s.leading:=by clear * - an;omega
 have hk:2*(0:ℤ)≤s.determinantRoot+kind.lowAllowance:=by clear * - ki;omega
 have hw:3*(0:ℤ)≤2*s.determinantRoot-(s.secondNumerator-s.firstDirection)+
     3*kind.lowAllowance-b-4*kind.threeCredit:=by clear * - si;omega
 have hr:3*(0:ℤ)≤2*s.terminalDenominator+s.finalSource+kind.lowAllowance:=by clear * - rn ii;omega
 refine ⟨?_,ratio69_1 ft tw yl ny no ha hk hw hr (.inl rfl),ratio69_2 ft tw yl ny no ha hk hw hr (.inl rfl)⟩
 rcases mv with ⟨rfl,rfl,_⟩|⟨rfl,_,raw⟩|⟨rfl,rfl,B,m,raw⟩
 ·have p:=ratio69_0 ft tw yl ny no ha hk hw hr (.inl rfl)
  simpa only [mul_zero,add_zero] using p
 ·obtain ⟨k,r,w,e⟩:=raw.paid pr
  have ord:=ft.ord
  have zd:=ft.zd
  norm_num at ord zd
  have hu:u%2=0:=by clear * - ord k r w zd;omega
  have hd:=ft.lo
  have bi:=ft.st.bi
  have lo:=raw.low
  have three:=raw.three
  have gg:=raw.noG
  clear * - hu hd k r w e gg lo three bi dbn an yl
  omega
 have so:=raw.so pr b ft.st.bi bz
 have ca:=raw.a
 have ck:=raw.det
 have cr:3*dt≤2*s.terminalDenominator+s.finalSource+kind.lowAllowance:=by
  have cb:=raw.b
  have a:=pr.first_factor
  have b1:=pr.first_source_simple
  have c:=pr.second_factor
  have cp:=pr.cross_polynomial_nonneg
  have q:=pr.D_eq
  clear * - ca cb a b1 c cp q ii
  omega
 have p:=ratio69_0 ft tw yl ny no (c:=dt) (by clear * - ca;omega)
   (by clear * - ck;omega) (by clear * - so;omega) cr (.inr raw.three)
 clear * - p
 omega
end ProximityPrize.SubmissionBinaryLower.T60
