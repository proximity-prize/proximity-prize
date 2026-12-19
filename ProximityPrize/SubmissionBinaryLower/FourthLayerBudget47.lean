import ProximityPrize.SubmissionBinaryLower.RatesL32x53
import ProximityPrize.SubmissionBinaryLower.RatesL64x53
import ProximityPrize.SubmissionBinaryLower.RatesL128x53
import ProximityPrize.SubmissionBinaryLower.RatesL256x53
import ProximityPrize.SubmissionBinaryLower.RatesL512x53
import ProximityPrize.SubmissionBinaryLower.RatesL1024x53
import ProximityPrize.SubmissionBinaryLower.RatesL2048x53
import ProximityPrize.SubmissionBinaryLower.Strong53
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthMoveLoss47
set_option Elab.async false
section
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R BetaKernel.Table B6407Table4Common B6407NativePlace
open B6407ScaledShearPullback (denominator)
open B6407TerminalResultant B6430Wall1Cuts
open Polynomial B6430Wall1R.Point39
set_option maxHeartbeats 42000000
set_option maxRecDepth 6300
/- With unit cut, pole and denominator every local movement is free.
  The full rebate is still available at the scalar sites. -/
private theorem Core48.unitE32 {x:ℕ→ℚ} {z back:ℚ} (base:Core48 x z) (bn:0≤back)
    (ri:wall1RowIII x) (le:lossEven72 x)
    (w:Witness53 .even 32 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):
  325223020740072-1085524375*x 1-3104700318*x 4-1330000000*x 5+
   1302626789*x 6+17000000*(x 4+x 5+x 6)+8451200000*560+1240000000*x 4≤
   3600000000000+17766125*back:=by
  have disj:=cut_disjunction base.row
  obtain ⟨row,hz,short39,tight42,cor,op1,op2,op3⟩:=base
  unfold evenObjective47 at op1
  unfold leadingObjective at op2
  unfold directObjective at op3
  obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=row
  unfold terminalSmall.Predicate0 at n0
  unfold terminalSmall.Predicate1 at n1
  unfold terminalSmall.Predicate2 at n3
  unfold terminalSmall.Predicate8 at p8
  unfold terminalSmall.Predicate9 at p9
  unfold terminalSmall.Predicate10 at p10
  unfold terminalSmall.Predicate11 at p11
  unfold terminalSmall.Predicate12 at p12
  unfold terminalSmall.Predicate13 at p13
  unfold terminalSmall.Predicate14 at p14
  unfold terminalSmall.Predicate15 at p15
  unfold terminalSmall.Predicate16 at p16
  unfold terminalSmall.Predicate17 at p17
  unfold sRow qDegree at s
  unfold wall1Correction qDegree uDegree yDegree at cor
  simp only [wall1RowIII,lossEven72,qDegree,uDegree,yDegree] at ri le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have mn:=band.mn
  norm_num at mn
  have pay0:=prices ⟨3505529766,1868158366,-1776406837,894977154,582737824,-271561637,-856412095,48209867,235109512,76740955,5329838,23818326,150,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw [ite_eq_left rfl];exact ⟨by decide,rfl,rfl,rateE32_0x53⟩⟩
  norm_num [Line53.total] at pay0
  rcases band.p32 rfl with ⟨lo,hi,jj⟩|⟨lo,hi,jj⟩|⟨lo,hi,jj,zz⟩|⟨lo,hi,jj,zz⟩|⟨lo,hi,jj,zz⟩|lo
  · rcases disj with cc|⟨c1,c2,c3⟩
    · linarith only [hz,ri,le,odd,s,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,short39,tight42,cor,op1,op2,op3,lo,band.zn,hi,jj,n1,p8,p9,p10,p11,p13,p15,p16,short39,op3,op1,bn,band.cap,mn,pay0,cc,band.cc,n0,n3]
    unfold terminalSmall.Predicate33 at c1
    unfold terminalSmall.Predicate35 at c2
    linarith only [hz,ri,le,odd,s,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,short39,tight42,cor,op1,op2,op3,lo,band.zn,hi,jj,n1,p9,p11,p13,p16,p17,short39,op3,op1,bn,band.cap,mn,pay0,c1,c2,c3,band.cc,n0,n3]
  · rcases disj with cc|⟨c1,c2,c3⟩
    · linarith only [n1,p8,p9,p10,p11,p13,p15,p16,short39,op3,op1,bn,mn,lo,jj,pay0,cc,band.cc,n0,n3]
    unfold terminalSmall.Predicate33 at c1
    unfold terminalSmall.Predicate35 at c2
    linarith only [n1,p9,p11,p13,p16,p17,short39,op3,op1,bn,mn,lo,jj,pay0,c1,c2,c3,band.cc,n0,n3]
  · rcases disj with cc|⟨c1,c2,c3⟩
    · linarith only [n1,p8,p9,p10,p11,p13,p15,p16,short39,tight42,op1,bn,mn,lo,jj,pay0,cc,band.cc,n0,n3]
    unfold terminalSmall.Predicate33 at c1
    unfold terminalSmall.Predicate35 at c2
    linarith only [n1,p9,p11,p13,p16,p17,short39,tight42,op1,bn,mn,lo,jj,pay0,c1,c2,c3,band.cc,n0,n3]
  · rcases disj with cc|⟨c1,c2,c3⟩
    · linarith only [n1,p8,p9,p10,p11,p13,p15,p16,short39,tight42,op1,bn,mn,lo,jj,pay0,cc,band.cc,n0,n3]
    unfold terminalSmall.Predicate33 at c1
    unfold terminalSmall.Predicate35 at c2
    linarith only [n1,p9,p11,p13,p16,p17,short39,tight42,op1,bn,mn,lo,jj,pay0,c1,c2,c3,band.cc,n0,n3]
  · rcases disj with cc|⟨c1,c2,c3⟩
    · linarith only [n1,p8,p9,p10,p11,p13,p15,p16,short39,tight42,op1,bn,mn,lo,jj,pay0,cc,band.cc,n0,n3]
    unfold terminalSmall.Predicate33 at c1
    unfold terminalSmall.Predicate35 at c2
    linarith only [n1,p9,p11,p13,p16,p17,short39,tight42,op1,bn,mn,lo,jj,pay0,c1,c2,c3,band.cc,n0,n3]
  · rcases disj with cc|⟨c1,c2,c3⟩
    · linarith only [hz,ri,le,odd,s,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,short39,tight42,cor,op1,op2,op3,lo,band.zn,n1,p9,p10,p11,p13,p15,p16,p17,short39,op3,op1,bn,band.cap,mn,pay0,cc,band.cc,n0,n3]
    unfold terminalSmall.Predicate33 at c1
    unfold terminalSmall.Predicate35 at c2
    linarith only [hz,ri,le,odd,s,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,short39,tight42,cor,op1,op2,op3,lo,band.zn,n1,p9,p11,p13,p16,p17,short39,op3,op1,bn,band.cap,mn,pay0,c1,c2,c3,band.cc,n0,n3]
private theorem Core48.unitE64 {x:ℕ→ℚ} {z back:ℚ} (base:Core48 x z) (bn:0≤back)
    (ri:wall1RowIII x) (le:lossEven72 x)
    (w:Witness53 .even 64 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):
  325223020740072-1085524375*x 1-3104700318*x 4-1330000000*x 5+
   1302626789*x 6+17000000*(x 4+x 5+x 6)+8451200000*560+1240000000*x 4≤
   3600000000000+17766125*back:=by
  have disj:=cut_disjunction base.row
  obtain ⟨row,hz,short39,tight42,cor,op1,op2,op3⟩:=base
  unfold evenObjective47 at op1
  unfold leadingObjective at op2
  unfold directObjective at op3
  obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=row
  unfold terminalSmall.Predicate0 at n0
  unfold terminalSmall.Predicate1 at n1
  unfold terminalSmall.Predicate2 at n3
  unfold terminalSmall.Predicate8 at p8
  unfold terminalSmall.Predicate9 at p9
  unfold terminalSmall.Predicate10 at p10
  unfold terminalSmall.Predicate11 at p11
  unfold terminalSmall.Predicate12 at p12
  unfold terminalSmall.Predicate13 at p13
  unfold terminalSmall.Predicate14 at p14
  unfold terminalSmall.Predicate15 at p15
  unfold terminalSmall.Predicate16 at p16
  unfold terminalSmall.Predicate17 at p17
  unfold sRow qDegree at s
  unfold wall1Correction qDegree uDegree yDegree at cor
  simp only [wall1RowIII,lossEven72,qDegree,uDegree,yDegree] at ri le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have mn:=band.mn
  norm_num at mn
  have pay0:=prices ⟨2751788275,1366840823,-1462750691,679647319,536916096,-223998060,-702816498,22095511,189069882,36709158,5329838,0,150,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw [ite_eq_left rfl];exact ⟨by decide,rfl,rfl,rateE64_0x53⟩⟩
  norm_num [Line53.total] at pay0
  rcases band.p64 rfl with ⟨ab,zz,cc0,xx0⟩|⟨ab,zz,cc0⟩|⟨lo,hi,zz⟩|⟨lo,hi,jj⟩|⟨lo,hi,jj⟩|lo
  · rcases disj with cc|⟨c1,c2,c3⟩
    · linarith only [n1,p8,p9,p10,p11,p13,p15,p16,short39,op1,bn,ri,band.cap,ab,zz,pay0,cc,cc0,n0,n3]
    unfold terminalSmall.Predicate33 at c1
    unfold terminalSmall.Predicate35 at c2
    linarith only [n1,p9,p11,p12,p13,p14,p16,short39,op1,bn,ri,band.cap,ab,pay0,c1,c2,c3,cc0,n0,n3]
  · rcases disj with cc|⟨c1,c2,c3⟩
    · linarith only [n1,p8,p9,p10,p11,p13,p15,p16,short39,op1,bn,ri,band.cap,ab,zz,pay0,cc,cc0,n0,n3]
    unfold terminalSmall.Predicate33 at c1
    unfold terminalSmall.Predicate35 at c2
    linarith only [n1,p9,p11,p12,p13,p14,p16,short39,op1,bn,ri,band.cap,ab,pay0,c1,c2,c3,cc0,n0,n3]
  · rcases disj with cc|⟨c1,c2,c3⟩
    · linarith only [n1,p8,p9,p10,p11,p13,p15,p16,short39,op1,bn,ri,band.cap,mn,pay0,cc,band.cc,n0,n3]
    unfold terminalSmall.Predicate33 at c1
    unfold terminalSmall.Predicate35 at c2
    linarith only [n3,p9,p11,p12,p16,p17,short39,op1,bn,ri,band.cap,mn,pay0,c1,c2,c3,band.cc,n0,n1]
  · rcases disj with cc|⟨c1,c2,c3⟩
    · linarith only [n1,p8,p9,p10,p11,p13,p15,p16,short39,op1,bn,ri,mn,lo,jj,pay0,cc,band.cc,n0,n3]
    unfold terminalSmall.Predicate33 at c1
    unfold terminalSmall.Predicate35 at c2
    linarith only [n1,p9,p11,p12,p16,p17,short39,op1,bn,ri,mn,lo,jj,pay0,c1,c2,c3,band.cc,n0,n3]
  · rcases disj with cc|⟨c1,c2,c3⟩
    · linarith only [n1,p8,p9,p10,p11,p13,p15,p16,short39,op1,bn,ri,mn,lo,jj,pay0,cc,band.cc,n0,n3]
    unfold terminalSmall.Predicate33 at c1
    unfold terminalSmall.Predicate35 at c2
    linarith only [n1,p9,p11,p12,p16,p17,short39,op1,bn,ri,mn,lo,jj,pay0,c1,c2,c3,band.cc,n0,n3]
  · rcases disj with cc|⟨c1,c2,c3⟩
    · linarith only [n1,p8,p9,p10,p11,p13,p15,p16,short39,op1,bn,ri,band.cap,mn,pay0,cc,band.cc,n0,n3]
    unfold terminalSmall.Predicate33 at c1
    unfold terminalSmall.Predicate35 at c2
    linarith only [n3,p9,p11,p12,p16,p17,short39,op1,bn,ri,band.cap,mn,pay0,c1,c2,c3,band.cc,n0,n1]
private theorem Core48.unitE128 {x:ℕ→ℚ} {z back:ℚ} (base:Core48 x z) (bn:0≤back)
    (ri:wall1RowIII x) (le:lossEven72 x)
    (w:Witness53 .even 128 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):
  325223020740072-1085524375*x 1-3104700318*x 4-1330000000*x 5+
   1302626789*x 6+17000000*(x 4+x 5+x 6)+8451200000*560+1240000000*x 4≤
   3600000000000+17766125*back:=by
  have disj:=cut_disjunction base.row
  obtain ⟨row,hz,short39,tight42,cor,op1,op2,op3⟩:=base
  unfold evenObjective47 at op1
  unfold leadingObjective at op2
  unfold directObjective at op3
  obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=row
  unfold terminalSmall.Predicate0 at n0
  unfold terminalSmall.Predicate1 at n1
  unfold terminalSmall.Predicate2 at n3
  unfold terminalSmall.Predicate8 at p8
  unfold terminalSmall.Predicate9 at p9
  unfold terminalSmall.Predicate10 at p10
  unfold terminalSmall.Predicate11 at p11
  unfold terminalSmall.Predicate12 at p12
  unfold terminalSmall.Predicate13 at p13
  unfold terminalSmall.Predicate14 at p14
  unfold terminalSmall.Predicate15 at p15
  unfold terminalSmall.Predicate16 at p16
  unfold terminalSmall.Predicate17 at p17
  unfold sRow qDegree at s
  unfold wall1Correction qDegree uDegree yDegree at cor
  simp only [wall1RowIII,lossEven72,qDegree,uDegree,yDegree] at ri le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have mn:=band.mn
  norm_num at mn
  have pay0:=prices ⟨2192372159,1219824145,-1269320163,582142924,473398132,-782019350,-610158686,0,356336023,1161471140,5303556,29349529,150,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw [ite_eq_left rfl];exact ⟨by decide,rfl,rfl,rateE128_0x53⟩⟩
  norm_num [Line53.total] at pay0
  have pay1:=prices ⟨2909306177,1744409073,-1634931580,737335688,622643580,-1126827830,-778301605,19541303,199178329,0,5329838,361349759,610816,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw [ite_eq_left rfl];exact ⟨by decide,rfl,rfl,rateE128_1x53⟩⟩
  norm_num [Line53.total] at pay1
  rcases band.p128 rfl with ⟨ab,jj,zz,cc0,xx0⟩|⟨ab,jj,zz,cc0⟩|⟨ab,jj⟩|⟨lo,hi,jj⟩|⟨lo,hi,jj,zz⟩|lo
  · rcases disj with cc|⟨c1,c2,c3⟩
    · linarith only [hz,n1,p8,p9,p10,p11,p13,p15,p16,short39,op3,bn,band.cap,ab,zz,pay0,cc,cc0,n0,n3]
    unfold terminalSmall.Predicate33 at c1
    unfold terminalSmall.Predicate35 at c2
    linarith only [hz,n1,p9,p11,p13,p14,p16,p17,short39,op3,bn,band.cap,ab,pay0,c1,c2,c3,cc0,n0,n3]
  · rcases disj with cc|⟨c1,c2,c3⟩
    · linarith only [hz,n1,p8,p9,p10,p11,p13,p15,p16,short39,op3,bn,ab,jj,zz,pay0,cc,cc0,n0,n3]
    unfold terminalSmall.Predicate33 at c1
    unfold terminalSmall.Predicate35 at c2
    linarith only [hz,n1,p9,p11,p13,p14,p16,p17,short39,op3,bn,ab,jj,pay0,c1,c2,c3,cc0,n0,n3]
  · rcases disj with cc|⟨c1,c2,c3⟩
    · linarith only [hz,n1,p8,p9,p10,p11,p13,p15,p16,short39,op3,bn,mn,ab,jj,pay0,cc,band.cc,n0,n3]
    unfold terminalSmall.Predicate33 at c1
    unfold terminalSmall.Predicate35 at c2
    linarith only [hz,n1,p9,p11,p13,p16,p17,short39,op3,bn,mn,ab,jj,pay0,c1,c2,c3,band.cc,n0,n3]
  · rcases disj with cc|⟨c1,c2,c3⟩
    · linarith only [hz,n1,p9,p10,p11,p13,p15,p16,p17,short39,op3,bn,mn,hi,jj,pay0,cc,band.cc,n0,n3]
    unfold terminalSmall.Predicate33 at c1
    unfold terminalSmall.Predicate35 at c2
    linarith only [hz,n1,p9,p11,p13,p16,p17,short39,op3,bn,mn,hi,jj,pay0,c1,c2,c3,band.cc,n0,n3]
  · rcases disj with cc|⟨c1,c2,c3⟩
    · linarith only [hz,n1,p9,p10,p11,p13,p14,p15,p16,p17,short39,op3,bn,lo,jj,pay0,cc,band.cc,n0,n3]
    unfold terminalSmall.Predicate33 at c1
    unfold terminalSmall.Predicate35 at c2
    linarith only [hz,n1,p9,p11,p13,p14,p16,p17,short39,op3,bn,lo,jj,pay0,c1,c2,c3,band.cc,n0,n3]
  · rcases disj with cc|⟨c1,c2,c3⟩
    · linarith only [n0,n3,p8,p9,p10,p11,p13,p15,p16,short39,op1,bn,mn,lo,pay1,cc,band.cc,n1]
    unfold terminalSmall.Predicate33 at c1
    unfold terminalSmall.Predicate35 at c2
    linarith only [n0,n3,p9,p11,p13,p16,p17,short39,op1,bn,mn,lo,pay1,c1,c2,c3,band.cc,n1]
private theorem Core48.unitE256 {x:ℕ→ℚ} {z back:ℚ} (base:Core48 x z) (bn:0≤back)
    (ri:wall1RowIII x) (le:lossEven72 x)
    (w:Witness53 .even 256 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):
  325223020740072-1085524375*x 1-3104700318*x 4-1330000000*x 5+
   1302626789*x 6+17000000*(x 4+x 5+x 6)+8451200000*560+1240000000*x 4≤
   3600000000000+17766125*back:=by
  have disj:=cut_disjunction base.row
  obtain ⟨row,hz,short39,tight42,cor,op1,op2,op3⟩:=base
  unfold evenObjective47 at op1
  unfold leadingObjective at op2
  unfold directObjective at op3
  obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=row
  unfold terminalSmall.Predicate0 at n0
  unfold terminalSmall.Predicate1 at n1
  unfold terminalSmall.Predicate2 at n3
  unfold terminalSmall.Predicate8 at p8
  unfold terminalSmall.Predicate9 at p9
  unfold terminalSmall.Predicate10 at p10
  unfold terminalSmall.Predicate11 at p11
  unfold terminalSmall.Predicate12 at p12
  unfold terminalSmall.Predicate13 at p13
  unfold terminalSmall.Predicate14 at p14
  unfold terminalSmall.Predicate15 at p15
  unfold terminalSmall.Predicate16 at p16
  unfold terminalSmall.Predicate17 at p17
  unfold sRow qDegree at s
  unfold wall1Correction qDegree uDegree yDegree at cor
  simp only [wall1RowIII,lossEven72,qDegree,uDegree,yDegree] at ri le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have mn:=band.mn
  norm_num at mn
  have pay0:=prices ⟨2220862146,1364488083,-1293901369,577004057,499021841,-830733160,-621667909,0,167428425,583560737,5306776,32287384,150,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw [ite_eq_left rfl];exact ⟨by decide,rfl,rfl,rateE256_0x53⟩⟩
  norm_num [Line53.total] at pay0
  rcases band.p256 rfl with ⟨ab,jj,zz,cc0,xx0⟩|⟨ab,jj,zz,cc0⟩|⟨ab,jj⟩|⟨lo,hi,jj⟩|⟨lo,hi,jj⟩|⟨lo,hi,jj⟩|lo
  · rcases disj with cc|⟨c1,c2,c3⟩
    · linarith only [n0,p8,p9,p10,p11,p13,p15,p16,short39,tight42,bn,ab,jj,zz,pay0,cc,cc0,n1,n3]
    unfold terminalSmall.Predicate33 at c1
    unfold terminalSmall.Predicate35 at c2
    linarith only [n0,p9,p11,p12,p13,p14,p16,short39,tight42,bn,ab,jj,pay0,c1,c2,c3,cc0,n1,n3]
  · rcases disj with cc|⟨c1,c2,c3⟩
    · linarith only [n0,p8,p9,p10,p11,p13,p15,p16,short39,tight42,bn,ab,jj,zz,pay0,cc,cc0,n1,n3]
    unfold terminalSmall.Predicate33 at c1
    unfold terminalSmall.Predicate35 at c2
    linarith only [n0,p9,p11,p12,p13,p14,p16,short39,tight42,bn,ab,jj,pay0,c1,c2,c3,cc0,n1,n3]
  · rcases disj with cc|⟨c1,c2,c3⟩
    · linarith only [n0,p8,p9,p10,p11,p13,p15,p16,short39,tight42,bn,mn,ab,jj,pay0,cc,band.cc,n1,n3]
    unfold terminalSmall.Predicate33 at c1
    unfold terminalSmall.Predicate35 at c2
    linarith only [n0,p9,p11,p13,p16,p17,short39,tight42,bn,mn,ab,jj,pay0,c1,c2,c3,band.cc,n1,n3]
  · rcases disj with cc|⟨c1,c2,c3⟩
    · linarith only [n0,p8,p9,p10,p11,p13,p15,p16,short39,tight42,bn,mn,lo,jj,pay0,cc,band.cc,n1,n3]
    unfold terminalSmall.Predicate33 at c1
    unfold terminalSmall.Predicate35 at c2
    linarith only [n0,p9,p11,p13,p16,p17,short39,tight42,bn,mn,lo,jj,pay0,c1,c2,c3,band.cc,n1,n3]
  · rcases disj with cc|⟨c1,c2,c3⟩
    · linarith only [hz,n0,n1,p8,p9,p10,p11,p13,p15,p16,short39,op1,mn,lo,jj,pay0,cc,band.cc,n3,bn]
    unfold terminalSmall.Predicate33 at c1
    unfold terminalSmall.Predicate35 at c2
    linarith only [hz,n0,n1,p9,p11,p13,p16,p17,short39,op1,mn,lo,jj,pay0,c1,c2,c3,band.cc,n3,bn]
  · rcases disj with cc|⟨c1,c2,c3⟩
    · linarith only [hz,n0,n1,p8,p9,p10,p11,p13,p15,p16,short39,op1,mn,lo,jj,pay0,cc,band.cc,n3,bn]
    unfold terminalSmall.Predicate33 at c1
    unfold terminalSmall.Predicate35 at c2
    linarith only [hz,n0,n1,p9,p11,p13,p16,p17,short39,op1,mn,lo,jj,pay0,c1,c2,c3,band.cc,n3,bn]
  · rcases disj with cc|⟨c1,c2,c3⟩
    · linarith only [n0,p8,p9,p10,p11,p13,p15,p16,short39,tight42,bn,band.cap,mn,lo,pay0,cc,band.cc,n1,n3]
    unfold terminalSmall.Predicate33 at c1
    unfold terminalSmall.Predicate35 at c2
    linarith only [n0,p9,p11,p13,p16,p17,short39,tight42,bn,band.cap,mn,lo,pay0,c1,c2,c3,band.cc,n1,n3]
private theorem Core48.unitE512 {x:ℕ→ℚ} {z back:ℚ} (base:Core48 x z) (bn:0≤back)
    (ri:wall1RowIII x) (le:lossEven72 x)
    (w:Witness53 .even 512 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):
  325223020740072-1085524375*x 1-3104700318*x 4-1330000000*x 5+
   1302626789*x 6+17000000*(x 4+x 5+x 6)+8451200000*560+1240000000*x 4≤
   3600000000000+17766125*back:=by
  have disj:=cut_disjunction base.row
  obtain ⟨row,hz,short39,tight42,cor,op1,op2,op3⟩:=base
  unfold evenObjective47 at op1
  unfold leadingObjective at op2
  unfold directObjective at op3
  obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=row
  unfold terminalSmall.Predicate0 at n0
  unfold terminalSmall.Predicate1 at n1
  unfold terminalSmall.Predicate2 at n3
  unfold terminalSmall.Predicate8 at p8
  unfold terminalSmall.Predicate9 at p9
  unfold terminalSmall.Predicate10 at p10
  unfold terminalSmall.Predicate11 at p11
  unfold terminalSmall.Predicate12 at p12
  unfold terminalSmall.Predicate13 at p13
  unfold terminalSmall.Predicate14 at p14
  unfold terminalSmall.Predicate15 at p15
  unfold terminalSmall.Predicate16 at p16
  unfold terminalSmall.Predicate17 at p17
  unfold sRow qDegree at s
  unfold wall1Correction qDegree uDegree yDegree at cor
  simp only [wall1RowIII,lossEven72,qDegree,uDegree,yDegree] at ri le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have mn:=band.mn
  norm_num at mn
  have pay0:=prices ⟨2187686805,1210283681,-1265535500,564707369,487695285,-812472590,-607660017,0,1002092039,125352381,5300789,33309253,813228,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw [ite_eq_left rfl];exact ⟨by decide,rfl,rfl,rateE512_0x53⟩⟩
  norm_num [Line53.total] at pay0
  rcases band.p512 rfl with ⟨ab,jj,zz,cc0,xx0⟩|⟨ab,jj,zz,cc0⟩|⟨ab,jj⟩|⟨ab,jj,zz⟩|lo
  · rcases disj with cc|⟨c1,c2,c3⟩
    · linarith only [hz,n1,p8,p9,p10,p11,p13,p15,p16,short39,op3,bn,ab,jj,zz,pay0,cc,cc0,n0,n3]
    unfold terminalSmall.Predicate33 at c1
    unfold terminalSmall.Predicate35 at c2
    linarith only [hz,n1,p9,p11,p13,p14,p16,p17,short39,op3,bn,ab,jj,pay0,c1,c2,c3,cc0,n0,n3]
  · rcases disj with cc|⟨c1,c2,c3⟩
    · linarith only [hz,n1,p8,p9,p10,p11,p13,p15,p16,short39,op3,bn,ab,jj,zz,pay0,cc,cc0,n0,n3]
    unfold terminalSmall.Predicate33 at c1
    unfold terminalSmall.Predicate35 at c2
    linarith only [hz,n1,p9,p11,p13,p14,p16,p17,short39,op3,bn,ab,jj,pay0,c1,c2,c3,cc0,n0,n3]
  · rcases disj with cc|⟨c1,c2,c3⟩
    · linarith only [hz,n1,p8,p9,p10,p11,p13,p15,p16,short39,op3,bn,mn,ab,jj,pay0,cc,band.cc,n0,n3]
    unfold terminalSmall.Predicate33 at c1
    unfold terminalSmall.Predicate35 at c2
    linarith only [hz,n1,p9,p11,p12,p13,p16,short39,op3,bn,mn,ab,jj,pay0,c1,c2,c3,band.cc,n0,n3]
  · rcases disj with cc|⟨c1,c2,c3⟩
    · linarith only [hz,n1,p8,p9,p10,p11,p13,p15,p16,short39,op3,bn,ab,jj,zz,pay0,cc,band.cc,n0,n3]
    unfold terminalSmall.Predicate33 at c1
    unfold terminalSmall.Predicate35 at c2
    linarith only [hz,n1,p9,p11,p12,p16,p17,short39,op3,bn,ab,jj,zz,pay0,c1,c2,c3,band.cc,n0,n3]
  · rcases disj with cc|⟨c1,c2,c3⟩
    · linarith only [hz,n1,p8,p9,p10,p11,p13,p15,p16,short39,op3,bn,band.cap,mn,lo,pay0,cc,band.cc,n0,n3]
    unfold terminalSmall.Predicate33 at c1
    unfold terminalSmall.Predicate35 at c2
    linarith only [hz,n1,p9,p11,p13,p16,p17,short39,op3,bn,band.cap,mn,lo,pay0,c1,c2,c3,band.cc,n0,n3]
private theorem Core48.unitE1024 {x:ℕ→ℚ} {z back:ℚ} (base:Core48 x z) (bn:0≤back)
    (ri:wall1RowIII x) (le:lossEven72 x)
    (w:Witness53 .even 1024 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):
  325223020740072-1085524375*x 1-3104700318*x 4-1330000000*x 5+
   1302626789*x 6+17000000*(x 4+x 5+x 6)+8451200000*560+1240000000*x 4≤
   3600000000000+17766125*back:=by
  have disj:=cut_disjunction base.row
  obtain ⟨row,hz,short39,tight42,cor,op1,op2,op3⟩:=base
  unfold evenObjective47 at op1
  unfold leadingObjective at op2
  unfold directObjective at op3
  obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=row
  unfold terminalSmall.Predicate0 at n0
  unfold terminalSmall.Predicate1 at n1
  unfold terminalSmall.Predicate2 at n3
  unfold terminalSmall.Predicate8 at p8
  unfold terminalSmall.Predicate9 at p9
  unfold terminalSmall.Predicate10 at p10
  unfold terminalSmall.Predicate11 at p11
  unfold terminalSmall.Predicate12 at p12
  unfold terminalSmall.Predicate13 at p13
  unfold terminalSmall.Predicate14 at p14
  unfold terminalSmall.Predicate15 at p15
  unfold terminalSmall.Predicate16 at p16
  unfold terminalSmall.Predicate17 at p17
  unfold sRow qDegree at s
  unfold wall1Correction qDegree uDegree yDegree at cor
  simp only [wall1RowIII,lossEven72,qDegree,uDegree,yDegree] at ri le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have mn:=band.mn
  norm_num at mn
  have pay0:=prices ⟨2197617100,1216017321,-1270753431,561943935,494804239,-824852486,-610751783,0,1000683495,0,5329838,34724489,537163,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw [ite_eq_left rfl];exact ⟨by decide,rfl,rfl,rateE1024_0x53⟩⟩
  norm_num [Line53.total] at pay0
  rcases band.p1024 rfl with ⟨ab,jj,zz,cc0,xx0⟩|lo
  · rcases disj with cc|⟨c1,c2,c3⟩
    · linarith only [n0,n1,p8,p9,p10,p11,p13,p15,p16,short39,bn,ab,zz,pay0,cc,cc0,n3]
    unfold terminalSmall.Predicate33 at c1
    unfold terminalSmall.Predicate35 at c2
    linarith only [n0,n1,p9,p11,p13,p14,p16,p17,short39,bn,ab,pay0,c1,c2,c3,cc0,n3]
  · rcases disj with cc|⟨c1,c2,c3⟩
    · linarith only [n0,n1,p8,p9,p10,p11,p13,p15,p16,short39,bn,mn,lo,pay0,cc,band.cc,n3]
    unfold terminalSmall.Predicate33 at c1
    unfold terminalSmall.Predicate35 at c2
    linarith only [n1,p9,p11,p13,p16,p17,short39,tight42,bn,mn,lo,pay0,c1,c2,c3,band.cc,n0,n3]
private theorem Core48.unitE2048 {x:ℕ→ℚ} {z back:ℚ} (base:Core48 x z) (bn:0≤back)
    (ri:wall1RowIII x) (le:lossEven72 x)
    (w:Witness53 .even 2048 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):
  325223020740072-1085524375*x 1-3104700318*x 4-1330000000*x 5+
   1302626789*x 6+17000000*(x 4+x 5+x 6)+8451200000*560+1240000000*x 4≤
   3600000000000+17766125*back:=by
  have disj:=cut_disjunction base.row
  obtain ⟨row,hz,short39,tight42,cor,op1,op2,op3⟩:=base
  unfold evenObjective47 at op1
  unfold leadingObjective at op2
  unfold directObjective at op3
  obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=row
  unfold terminalSmall.Predicate0 at n0
  unfold terminalSmall.Predicate1 at n1
  unfold terminalSmall.Predicate2 at n3
  unfold terminalSmall.Predicate8 at p8
  unfold terminalSmall.Predicate9 at p9
  unfold terminalSmall.Predicate10 at p10
  unfold terminalSmall.Predicate11 at p11
  unfold terminalSmall.Predicate12 at p12
  unfold terminalSmall.Predicate13 at p13
  unfold terminalSmall.Predicate14 at p14
  unfold terminalSmall.Predicate15 at p15
  unfold terminalSmall.Predicate16 at p16
  unfold terminalSmall.Predicate17 at p17
  unfold sRow qDegree at s
  unfold wall1Correction qDegree uDegree yDegree at cor
  simp only [wall1RowIII,lossEven72,qDegree,uDegree,yDegree] at ri le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have mn:=band.mn
  norm_num at mn
  have pay0:=prices ⟨2197532348,1215855195,-1270680251,560050662,496636567,-827635432,-611162165,0,998905499,0,5329838,35347695,378602,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw [ite_eq_left rfl];exact ⟨by decide,rfl,rfl,rateE2048_0x53⟩⟩
  norm_num [Line53.total] at pay0
  have lo:4096≤x 15-2*x 19:=by linarith only [mn,band.zn]
  rcases disj with cc|⟨c1,c2,c3⟩
  · linarith only [hz,n0,n1,p8,p9,p10,p11,p13,p15,p16,short39,op1,mn,lo,pay0,cc,band.cc,n3,bn]
  unfold terminalSmall.Predicate33 at c1
  unfold terminalSmall.Predicate35 at c2
  linarith only [hz,n0,n1,p9,p11,p13,p16,p17,short39,op1,mn,lo,pay0,c1,c2,c3,band.cc,n3,bn]
private theorem Core48.unit52 {x:ℕ→ℚ} {z back:ℚ} (base:Core48 x z) (bn:0≤back)
  (ar:UnitRows54 x z 0 0 back 0):
  325223020740072-1085524375*x 1-3104700318*x 4-1330000000*x 5+
   1302626789*x 6+17000000*(x 4+x 5+x 6)+8451200000*560+1240000000*x 4≤
   3600000000000+17766125*back:=by
 rcases ar with ⟨ri,le,ar⟩|⟨ri,le,P,level,_,w⟩
 ·have disj:=cut_disjunction base.row
  obtain ⟨row,hz,short39,tight42,cor,op1,op2,op3⟩:=base
  unfold evenObjective47 at op1
  unfold leadingObjective at op2
  unfold directObjective at op3
  obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=row
  unfold terminalSmall.Predicate0 at n0
  unfold terminalSmall.Predicate1 at n1
  unfold terminalSmall.Predicate2 at n3
  unfold terminalSmall.Predicate8 at p8
  unfold terminalSmall.Predicate9 at p9
  unfold terminalSmall.Predicate10 at p10
  unfold terminalSmall.Predicate11 at p11
  unfold terminalSmall.Predicate12 at p12
  unfold terminalSmall.Predicate13 at p13
  unfold terminalSmall.Predicate14 at p14
  unfold terminalSmall.Predicate15 at p15
  unfold terminalSmall.Predicate16 at p16
  unfold terminalSmall.Predicate17 at p17
  unfold sRow qDegree at s
  unfold wall1Correction qDegree uDegree yDegree at cor
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  rcases disj with cc | ⟨c,p,bb⟩
  ·cases ar
   case pe hh=> cases hh<;>linarith
   all_goals linarith
  ·unfold terminalSmall.Predicate33 at c
   unfold terminalSmall.Predicate35 at p
   cases ar
   case pe hh=> cases hh<;>linarith
   all_goals linarith

 unfold uDegree yDegree at w
 rcases level with rfl|rfl|rfl|rfl|rfl|rfl|rfl
 ·exact base.unitE32 bn ri le w
 ·exact base.unitE64 bn ri le w
 ·exact base.unitE128 bn ri le w
 ·exact base.unitE256 bn ri le w
 ·exact base.unitE512 bn ri le w
 ·exact base.unitE1024 bn ri le w
 ·exact base.unitE2048 bn ri le w
theorem unit_price52 {D:KerD45Data} {s:KerD45Syzygy D} (h:GInput47 s):
  325223020740072-1085524375*((D.W_F:ℤ)-5242874)-3104700318*(D.n0:ℤ)-1330000000*(D.n1:ℤ)+
   1302626789*(D.n3:ℤ)+17000000*((D.n0:ℤ)+D.n1+D.n3)+8451200000*560+1240000000*(D.n0:ℤ)≤
   3600000000000+17766125*(back49 D 1 1 1:ℤ):=by
 obtain ⟨p,q,r,R,T,A,B,input,short39,tight42,bad,zero,_⟩:=
  Fourth47.Family47.LinearJet.Pencil.move_fit47 h
 have no: ¬ terminalPrices (terminalCoordinates A B r)
   ((denominator (D.gj 2)).natDegree:ℚ):=by
  intro obj
  apply bad
  unfold terminalPrices directObjective leadingObjective evenObjective47 at obj
  simp only [terminalCoordinates] at obj
  unfold CrossObjective6430
  rcases obj with h₁ | h₂ | h₃
  ·left
   apply (Int.cast_le (R:=ℚ)).mp
   push_cast at h₁ ⊢
   linarith only [h₁]
  ·right;left
   apply (Int.cast_le (R:=ℚ)).mp
   push_cast at h₂ ⊢
   linarith only [h₂]
  ·right;right;right;right;right;right;right;right;right;right;left
   apply (Int.cast_le (R:=ℚ)).mp
   push_cast at h₃ ⊢
   linarith only [h₃]
 have moved (d:A.TerminalData B r):TSupport51 d 1 1 1:=by
  intro x m kind site pr
  left
  simp [planeMap]
 obtain ⟨_,_,proof,_⟩:=(terminal_move_reduction47 1 1 1 one_ne_zero one_ne_zero one_ne_zero moved
  input zero short39 (fun h=>bad (cross54 D h)) tight42).resolve_left no
 simp only [natDegree_one,Nat.cast_zero] at proof
 have core:=(core_leading48 input zero short39 (fun h=>bad (cross54 D h)) tight42 no).1
 have paid:=core.unit52 (back:=(rebate49 D 1 1:ℚ)) (by positivity) proof
 simp only [terminalCoordinates] at paid
 apply (Int.cast_le (R:=ℚ)).mp
 simp only [back49,one_pow,mul_one,natDegree_one,mul_zero,add_zero,Nat.sub_zero]
 push_cast at paid ⊢
 norm_num at paid ⊢
 exact paid
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
end
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
open Polynomial B6401ContactKerD B6401KerDOrders B6407Table4Common B6401Params
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47
open scoped Classical BigOperators
set_option maxHeartbeats 3200000
set_option maxRecDepth 5600
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
open B6407NativePlace B6407NativePlace.Fourth47 B6407NativePlace.Fourth47.Family47
theorem Area.unit_price52 (ar:Area D):
  325223020740072-1085524375*((D.W_F:ℤ)-5242874)-3104700318*(D.n0:ℤ)-1330000000*(D.n1:ℤ)+
   1302626789*(D.n3:ℤ)+17000000*((D.n0:ℤ)+D.n1+D.n3)+8451200000*560+1240000000*(D.n0:ℤ)≤
   3600000000000+17766125*(back49 D 1 1 1:ℤ) ∨
  325223020740072-1085524375*((D.W_F:ℤ)-5242874)-3104700318*(D.n0:ℤ)-1330000000*(D.n1:ℤ)+
   1302626789*(D.n3:ℤ)+87000000*((D.n0:ℤ)+D.n1+D.n3)+8451200000*560+1775000000*(D.n0:ℤ)≤
   4740000000000+17766125*(back49 D 1 1 1:ℤ):=by
 rcases ar.ok.1 with ⟨s,h⟩ | h
 ·exact Or.inl (AlphaTerminalLog6430.unit_price52 h)
 right
 linarith only [h,Int.natCast_nonneg D.n0,Int.natCast_nonneg D.n1,
  Int.natCast_nonneg D.n3,Int.natCast_nonneg (back49 D 1 1 1)]
def LayerBound47 (m:ℕ):ℕ:=
 if m=1 then 490000000000000000
 else if m=2 then 275000000000000000
 else if m=3 then 165000000000000000
 else if m=5 then 94000000000000000
 else if m=7 then 67000000000000000
 else if m=12 then 90000010000
 else 1650000000000000000
def LayerCap47 (m:ℕ):ℤ:=
 if m=1 then 510
 else if m=2 then 501
 else if m=3 then 486
 else if m=5 then 452
 else if m=7 then 427
 else if m=12 then 277
 else 516
def LayerBudget47 (D:KerD45Data) (m loss drop:ℕ):Prop:=
 325223020740072-1085524375*((D.W_F:ℤ)-5242874)-3104700318*(D.n0:ℤ)-1330000000*(D.n1:ℤ)+
  1302626789*(D.n3:ℤ)+7000000*((D.n0:ℤ)+
   (D.n1:ℤ)+(D.n3:ℤ))+8451200000*(loss:ℤ)≤
  LayerCap47 m*10000000000+892780000*(drop:ℤ)+17766125*(back49 D 1 1 1:ℤ)
