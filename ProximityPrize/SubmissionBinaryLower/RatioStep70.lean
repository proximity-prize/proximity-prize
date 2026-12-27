import ProximityPrize.SubmissionBinaryLower.RatioPoint69
import ProximityPrize.SubmissionBinaryLower.RatioCost70
import ProximityPrize.SubmissionBinaryLower.RatioVolume70
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430 B6430Wall1R B6407NativePlace
theorem ratio_toll70 {kind:TerminalSiteKind} {s:TerminalPointNumbers} {db dp dt b u n D y:ℤ}
  (pr:TerminalPointRows kind s) (mv:TMove51 db dp dt kind s)
  (ft:Frame 5 0 kind.lowAllowance b kind.threeCredit s.determinantRoot
    (2*s.terminalDenominator+s.finalSource) s.finalSource (s.secondNumerator-s.firstDirection)
    s.secondNumerator s.leading s.secondDenominator u n D)
  (bz:kind=.zero → b=0) (dbn:0≤db)
  (tw:(s.finalSource+u)%4 ≤ 1) (yl: -2*((s.finalSource+u)%2) ≤ y)
  (ny:u=0 → 0<n → 0<s.secondNumerator → n-n%2 ≤ D ∧ D-8 ≤ y ∧
    (s.secondNumerator-2*s.finalSource ≤ y ∨ 2*D-s.secondNumerator+2*s.finalSource ≤ y))
  (no:0<s.secondNumerator → kind.lowAllowance≤s.finalSource)
  (mid:Middle69 kind.lowAllowance kind.threeCredit s.determinantRoot
    (2*s.terminalDenominator+s.finalSource) s.finalSource (s.secondNumerator-s.firstDirection)
    s.secondNumerator s.leading)
  (strong:∀ c:ℤ, 4*c≤s.leading → 2*c≤s.middle+kind.lowAllowance →
    0<s.secondNumerator → 2*s.terminalDenominator+s.finalSource+kind.lowAllowance<2*s.secondNumerator+3*c →
    s.secondNumerator-s.firstDirection+(2*s.terminalDenominator+s.finalSource)<s.leading+2*s.secondNumerator →
    u=0 ∧ 0<n ∧ (s.leading+2*s.secondNumerator-(s.secondNumerator-s.firstDirection)-
      (2*s.terminalDenominator+s.finalSource)≤n ∨
      2*s.secondNumerator+3*c-(2*s.terminalDenominator+s.finalSource)-kind.lowAllowance≤2*n)) :
  let k:=s.determinantRoot
  let e:=s.finalSource
  let r:=2*s.terminalDenominator+e
  let g:=s.secondNumerator
  let w:=g-s.firstDirection
  let i:=kind.lowAllowance
  let v:=kind.threeCredit
  8700*db+4850*dp ≤ 3002*k+1925*r-751*e-847*w-2088*g+6000*i-956*b-5999*v+1174*D+914*y ∧
  0 ≤ 2125*k+2119*r-2114*e-1311*w-1064*g+3474*i-25*b-1509*v+5*D+1060*y:=by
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
 refine ⟨?_,ratio70_vol ft tw yl ny no ha hk hw hr (.inl rfl)⟩
 rcases mv with ⟨rfl,rfl,_⟩|⟨rfl,_,raw⟩|⟨rfl,rfl,B,m,raw⟩
 ·have cb:=pr.middle_lower
  have p:=ratio70_cost ft tw yl ny no ha (by decide) (by clear * - hk;omega) hw hr (.inl rfl) mid
    (strong 0 ha (by clear * - cb;omega))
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
 have ch:=raw.pos
 have cb:=raw.b
 have p:=ratio70_cost ft tw yl ny no (c:=dt) (by clear * - ca;omega)
   (by clear * - ch;omega) ck (by clear * - so;omega) cr (.inr raw.three) mid
   (strong dt (by clear * - ca;omega) (by clear * - cb;omega))
 clear * - p
 omega
end ProximityPrize.SubmissionBinaryLower.T60
