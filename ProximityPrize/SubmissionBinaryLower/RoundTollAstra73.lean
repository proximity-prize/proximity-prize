import ProximityPrize.SubmissionBinaryLower.RoundCostAstra73
import ProximityPrize.SubmissionBinaryLower.AstraDue73
import ProximityPrize.SubmissionBinaryLower.RoundCost71
import ProximityPrize.SubmissionBinaryLower.RatioStep70
set_option linter.all false
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430 B6430Wall1R B6407NativePlace
theorem ratio_toll73 {kind:TerminalSiteKind} {s:TerminalPointNumbers} {db dp dt b u n D y zh:ℤ} {big:Bool} {cash : ℤ}
  (nonneg : 0 ≤ cash) (claim : Mark73 kind s → db = 0 → dp = 0 → 10 ≤ cash)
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
      2*s.secondNumerator+3*c-(2*s.terminalDenominator+s.finalSource)-kind.lowAllowance≤2*n))
  (zr:Z5.Round71 big (s.finalSource+u) (zh+(s.finalSource+u)))
  (sn:u=0 → 0<n → 0<s.secondNumerator → Z5.Round71 big (s.finalSource+n) (zh+s.finalSource)) :
  let k:=s.determinantRoot
  let e:=s.finalSource
  let r:=2*s.terminalDenominator+e
  let g:=s.secondNumerator
  let w:=g-s.firstDirection
  let i:=kind.lowAllowance
  let v:=kind.threeCredit
  (big=false → 106*db+62*dp-49*dt ≤ 38*k+24*r-10*e-6*w-32*g+75*i-75*v+13*D+5*y+15*zh) ∧
  (big=true → 908*db+481*dp+41*dt + 10*(2*k-w-5*db-2*dp+dt-4*v-3*i) ≤ 2*cash + 359*k+122*r-43*e-68*w-219*g+662*i-160*b-578*v+79*D+140*y):=by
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

 have site:s.secondNumerator=0 → kind.lowAllowance+kind.threeCredit>0 → s.finalSource=0:=by
  intro h hh
  have kn:kind.isNode=1:=by
   cases kind <;> simp [TerminalSiteKind.isNode,TerminalSiteKind.lowAllowance,TerminalSiteKind.threeCredit] at *
  have a:=pr.originY1 kn
  simpa [h] using a
 rcases mv with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,raw⟩|⟨rfl,rfl,B,m,raw⟩
 ·have cb:=pr.middle_lower
  have ne:=strong 0 ha (by clear * - cb;omega)
  constructor
  ·intro he
   subst big
   have p:=cost4round71 ft tw yl ny no (c:=0) (by clear * - ha;omega) (by decide)
     (by clear * - hk;omega) (by clear * - hw;omega) (by clear * - rn;omega) (.inl rfl) mid ne site zr sn
   clear * - p
   omega
  ·intro he
   subst big
   have p:=cost8astra73 ft tw yl ny no (c:=0) (by clear * - ha;omega) (by decide)
     (by clear * - hk;omega) (by clear * - hw;omega) (by clear * - rn;omega) (.inl rfl) mid ne site zr sn
   have paid := fun h => claim h rfl rfl
   unfold Mark73 at paid
   dsimp only at p
   clear * - p paid nonneg
   split at p <;> omega
 ·obtain ⟨k,r,w,e⟩:=raw.paid pr
  have ord:=ft.ord
  have zd:=ft.zd
  norm_num at ord zd
  have hu:u%8=0:=by clear * - ord k r w zd;omega
  have hd:=ft.lo
  have bi:=ft.st.bi
  have lo:=raw.low
  have three:=raw.three
  have gg:=raw.noG
  constructor
  ·intro he
   subst big
   simp [Z5.Round71] at zr
   clear * - hu hd k r w e gg lo three bi dbn an yl zr
   omega
  ·intro he
   clear * - hu hd k r w e gg lo three bi dbn an yl nonneg
   omega
 have so:=raw.so pr b ft.st.bi bz
 have ca:=raw.a
 have ck:=raw.det
 have cb:=raw.b
 have ch:=raw.pos
 have cr:3*dt≤2*s.terminalDenominator+s.finalSource:=by
  have a:=pr.first_factor
  have b1:=pr.first_source_simple
  have c:=pr.second_factor
  have cp:=pr.cross_polynomial_nonneg
  have q:=pr.D_eq
  have iv:=ft.st.iv
  have vn:=ft.st.vn
  by_contra! bad
  have ni:kind.lowAllowance=1:=by clear * - bad ca cb a b1 c cp q ii iv vn;omega
  have kn:kind.isNode=1:=raw.low.trans ni
  have fy:=pr.originY kn
  have sy:=pr.originY1 kn
  have low:=pr.cross_low
  have zn:=pr.second_denominator_nonneg
  have fd:=pr.first_denominator_nonneg
  clear * - bad ca cb a b1 c cp q ni fy sy low zn fd
  split_ifs at fy sy <;> omega
 have ne:=strong dt (by clear * - ca;omega) (by clear * - cb;omega)
 constructor
 ·intro he
  subst big
  have p:=cost4round71 ft tw yl ny no (c:=dt) ca (by clear * - ch;omega)
   ck (by clear * - so;omega) cr (.inr raw.three) mid ne site zr sn
  clear * - p
  omega
 ·intro he
  subst big
  have p:=cost8astra73 ft tw yl ny no (c:=dt) ca (by clear * - ch;omega)
   ck (by clear * - so;omega) cr (.inr raw.three) mid ne site zr sn
  dsimp only at p
  clear * - p ch cr nonneg
  split at p <;> omega
end ProximityPrize.SubmissionBinaryLower.T60
