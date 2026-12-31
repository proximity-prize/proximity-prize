import ProximityPrize.SubmissionBinaryLower.AuxBill70
import ProximityPrize.SubmissionBinaryLower.Bare69
import ProximityPrize.SubmissionBinaryLower.PriceApply85x0
import ProximityPrize.SubmissionBinaryLower.PriceApply85x1
import ProximityPrize.SubmissionBinaryLower.PriceApply85x2
import ProximityPrize.SubmissionBinaryLower.PriceApply85x3
import ProximityPrize.SubmissionBinaryLower.PriceApply85x4
import ProximityPrize.SubmissionBinaryLower.PriceApply85x5
import ProximityPrize.SubmissionBinaryLower.PriceApply85x6
import ProximityPrize.SubmissionBinaryLower.PriceApply85x7
import ProximityPrize.SubmissionBinaryLower.PriceApply85x8
import ProximityPrize.SubmissionBinaryLower.PriceApply85x9
import ProximityPrize.SubmissionBinaryLower.PriceApply85x10
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ucl
open ube ube.ubf BetaKernel.Table uga.Frame
set_option maxRecDepth 16000
set_option maxHeartbeats 90000000

private theorem nearFit75 {x:ℕ→ℚ} {z back:ℚ} (base:Core48 x z) (gate:StableGuard63 x z)
 (riii:upy x) (q:ReserveRows75 x z 0 0 back):Fits60 x z:=by
 have row:=base.row
 have disj:=uAAX row
 obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=row
 unfold terminalSmall.uhg at n0
 unfold terminalSmall.uhV at n1
 unfold terminalSmall.uhZ at n3
 unfold terminalSmall.uhN at p8
 unfold terminalSmall.uhl at p9
 unfold terminalSmall.uhW at p10
 unfold terminalSmall.uhP at p11
 unfold terminalSmall.uhX at p12
 unfold terminalSmall.uhh at p13
 unfold terminalSmall.uhY at p14
 unfold terminalSmall.uhi at p15
 unfold terminalSmall.uhj at p16
 unfold terminalSmall.uhk at p17
 unfold sRow qDegree at s
 obtain ⟨top,tier,sf,basic,_,extra⟩:=q
 unfold uwR qDegree uDegree yDegree at tier sf basic
 unfold yDegree at top
 unfold upy qDegree uDegree yDegree at riii
 norm_num at tier sf basic
 have b0:0≤(0:ℚ):=le_rfl
 have d0:=b0
 rcases disj with cc|⟨c,p,bb⟩
 ·constructor
  ·rcases extra with lo|⟨j,lo,cap,mid,middle,cut,fit79,work79⟩
   ·unfold yDegree at lo
    linarith only[n0,p9,p10,p11,p13,p15,p16,p17,odd,riii,cc,gate.crossFour68,tier,lo,basic]
   ·unfold yDegree at lo cap
    unfold uwR qDegree uDegree yDegree at mid middle cut fit79 work79
    linarith only[n0,n3,p9,p10,p11,p13,p15,p16,p17,odd,cc,cap,gate.cross3,gate.nqFour76,mid,basic]
  ·linarith only[n0,n1,p9,p10,p11,p13,p15,p16,p17,cc,gate.wr72,gate.cross15,sf,top]
  ·linarith only[n0,n1,n3,p9,p10,p11,p13,p15,p16,p17,cc,gate.crossEven73x77,sf,top]
  ·rcases extra with lo|⟨j,lo,cap,mid,middle,cut,fit79,work79⟩
   ·unfold yDegree at lo
    linarith only[n0,p9,p10,p11,p13,p15,p16,p17,odd,cc,gate.crossFour73,gate.crossPlus73,tier,sf,lo]
   ·unfold yDegree at lo cap
    unfold uwR qDegree uDegree yDegree at mid middle cut fit79 work79
    linarith only[n0,p9,p10,p11,p13,p15,p16,p17,odd,cc,cap,gate.crossFour68,gate.crossPlus73,sf,mid,basic]
  ·linarith only[n0,n1,p9,p10,p11,p13,p15,p16,p17,cc,gate.nqFour76,gate.crossRear9,sf,top]
  ·linarith only[n0,n1,n3,p9,p10,p11,p13,p15,p16,p17,cc,gate.cross3,sf,top]
  ·linarith only[n0,n1,n3,p9,p10,p11,p13,p15,p16,p17,cc,gate.nqFour76,sf,top]
  ·rcases extra with lo|⟨j,lo,cap,mid,middle,cut,fit79,work79⟩
   ·unfold yDegree at lo
    linarith only[n0,p9,p10,p11,p13,p15,p16,p17,odd,cc,gate.crossPlus73,gate.short41b,sf,lo,basic]
   ·unfold yDegree at lo cap
    unfold uwR qDegree uDegree yDegree at mid middle cut fit79 work79
    linarith only[n0,p9,p10,p11,p13,p15,p16,p17,odd,cc,cap,gate.crossPlus73,gate.wr72,sf,mid,fit79]
  ·linarith only[n0,n3,p9,p10,p11,p13,p15,p16,p17,odd,cc,gate.crossFour68,gate.crossEven73x77,sf,top]
  ·linarith only[n0,n3,p8,p9,p10,p11,p13,p15,p16,odd,riii,cc,gate.crossFour68,tier,top]
  ·have pm:0≤max (max 0 (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19)):=le_trans (le_max_left _ _) (le_max_left _ _)
   rcases extra with lo|⟨j,lo,cap,mid,middle,cut,fit79,work79⟩
   ·unfold yDegree at lo
    linarith only[n0,n1,p9,p10,p11,p13,p15,p16,p17,cc,gate.crossPlus73,gate.wr72,sf,pm,lo]
   ·unfold yDegree at lo cap
    unfold uwR qDegree uDegree yDegree at mid middle cut fit79 work79
    linarith only[n0,n1,p9,p10,p11,p13,p15,p16,p17,odd,cc,cap,gate.crossFour73,gate.wr72,sf,mid,pm]
  ·left;linarith only[n0,n1,n3,p8,p9,p10,p11,p13,p15,p16,odd,cc,gate.nqFour76,sf,top]
 ·unfold terminalSmall.umR at c
  unfold terminalSmall.utU at p
  constructor
  ·rcases extra with lo|⟨j,lo,cap,mid,middle,cut,fit79,work79⟩
   ·unfold yDegree at lo
    linarith only[n0,n3,p9,p10,p11,p12,p13,p14,p15,p16,c,bb,gate.crossFour68,gate.nqFour76,lo,basic]
   ·unfold yDegree at lo cap
    unfold uwR qDegree uDegree yDegree at mid middle cut fit79 work79
    linarith only[n0,n3,p9,p10,p11,p12,p13,p14,p15,p16,c,bb,cap,gate.crossFour73,gate.cross3,mid,basic]
  ·linarith only[n0,n1,p9,p10,p11,p12,p13,p14,p15,p16,c,bb,gate.crossPlus73,gate.short41b,sf,top]
  ·linarith only[n0,n1,n3,p8,p9,p11,p12,p13,p14,p16,c,bb,gate.crossEven73x77,sf,top]
  ·rcases extra with lo|⟨j,lo,cap,mid,middle,cut,fit79,work79⟩
   ·unfold yDegree at lo
    linarith only[n0,n3,p9,p10,p11,p12,p13,p14,p15,p16,c,bb,gate.cross15,tier,sf,lo]
   ·unfold yDegree at lo cap
    unfold uwR qDegree uDegree yDegree at mid middle cut fit79 work79
    linarith only[n0,n3,p9,p10,p11,p12,p13,p15,p16,p,c,bb,cap,gate.cross15,sf,mid,basic]
  ·linarith only[n0,n1,n3,p8,p9,p11,p12,p13,p16,p,c,bb,gate.crossFour68,sf,top]
  ·linarith only[n0,n1,n3,p9,p10,p11,p12,p13,p14,p15,p16,c,bb,gate.cross3,sf,top]
  ·linarith only[n0,n1,n3,p8,p9,p11,p12,p13,p16,p,c,bb,gate.crossFour73,sf,top]
  ·rcases extra with lo|⟨j,lo,cap,mid,middle,cut,fit79,work79⟩
   ·unfold yDegree at lo
    linarith only[n0,p9,p10,p11,p12,p13,p14,p15,p16,c,bb,gate.crossPlus73,gate.short41b,sf,lo,basic]
   ·unfold yDegree at lo cap
    unfold uwR qDegree uDegree yDegree at mid middle cut fit79 work79
    linarith only[n0,p9,p10,p11,p12,p13,p15,p16,p,c,bb,cap,gate.crossPlus73,gate.wr72,sf,mid,fit79]
  ·linarith only[n0,n1,n3,p8,p9,p11,p13,p14,p17,bb,gate.crossFour68,sf,top]
  ·linarith only[n0,n3,p8,p9,p11,p13,p14,p17,riii,bb,gate.crossFour73,tier,top]
  ·have pm:0≤max (max 0 (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19)):=le_trans (le_max_left _ _) (le_max_left _ _)
   rcases extra with lo|⟨j,lo,cap,mid,middle,cut,fit79,work79⟩
   ·unfold yDegree at lo
    linarith only[n0,n1,p8,p9,p11,p13,p14,p16,p,c,bb,gate.crossPlus73,gate.wr72,sf,pm,lo]
   ·unfold yDegree at lo cap
    unfold uwR qDegree uDegree yDegree at mid middle cut fit79 work79
    linarith only[n0,n1,p8,p9,p10,p11,p12,p13,p15,p16,c,bb,cap,gate.crossFour73,gate.wr72,sf,mid,pm]
  ·left;linarith only[n0,n1,n3,p8,p9,p11,p12,p13,p16,p17,c,bb,gate.crossFour73,sf,top]
private theorem nearPrice75 {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ}
 (gate:StableGuard63 x z) (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (ut:du≤db)
 (A0:0≤boost) (q:ReserveRows75 x z db dt back):
 Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have row:=mv.core.row
 have disj:=mv.roof.cut row
 obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=row
 unfold terminalSmall.uhg at n0
 unfold terminalSmall.uhV at n1
 unfold terminalSmall.uhZ at n3
 unfold terminalSmall.uhN at p8
 unfold terminalSmall.uhl at p9
 unfold terminalSmall.uhW at p10
 unfold terminalSmall.uhP at p11
 unfold terminalSmall.uhX at p12
 unfold terminalSmall.uhh at p13
 unfold terminalSmall.uhY at p14
 unfold terminalSmall.uhi at p15
 unfold terminalSmall.uhj at p16
 unfold terminalSmall.uhk at p17
 unfold sRow qDegree at s
 obtain ⟨top,tier,sf,basic,second,extra⟩:=q
 unfold uwR qDegree uDegree yDegree at tier sf basic second
 unfold yDegree at top
 norm_num at tier sf basic second
 have b0:=mv.dn
 have d0:=mv.tn
 have u0:=mv.un
 have i0:=mv.roof.low
 have dx:x 9+2*ix+2≤x 1:=by linarith only[mv.hb,mv.sn]
 rcases disj with roof|⟨c,p,roof⟩
 ·refine ⟨?_,?_,?_,?_⟩
  ·rcases extra with lo|⟨j,lo,cap,mid,middle,cut,fit79,work79⟩
   ·unfold yDegree at lo
    linarith only[n0,n1,n3,p8,p10,p11,p13,p15,p16,odd,gate.crossFour73,gate.crossRear9,b0,d0,mv.sn,mv.ha,roof,lo,basic]
   ·unfold yDegree at lo cap
    unfold uwR qDegree uDegree yDegree at mid middle cut fit79 work79
    linarith only[n0,n1,p8,p9,p10,p11,p13,p15,p16,odd,gate.crossFour68,gate.cross3,gate.nqFour76,d0,mv.sn,mv.ha,roof,cap,middle,basic]
  ·rcases extra with lo|⟨j,lo,cap,mid,middle,cut,fit79,work79⟩
   ·unfold yDegree at lo
    linarith only[n1,n3,p9,p10,p11,p13,p15,p16,p17,gate.short41b,gate.cross15,sf,i0,roof,lo]
   ·unfold yDegree at lo cap
    unfold uwR qDegree uDegree yDegree at mid middle cut fit79 work79
    linarith only[n1,n3,p9,p10,p11,p13,p15,p16,p17,gate.short41b,gate.cross15,sf,top,i0,roof]
  ·intro db0 dt0 du0 ix0
   left
   have nn:0≤unit76 (x 1) (x 4) (x 5) (x 6) back:=le_max_left _ _
   have ur:-2773391360+10240*x 1+3328*back-183040*x 4-129184*x 5-26050*x 6≤unit76 (x 1) (x 4) (x 5) (x 6) back:=le_trans (le_max_left _ _) (le_max_right _ _)
   rcases extra with lo|⟨j,lo,cap,mid,middle,cut,fit79,work79⟩
   ·unfold yDegree at lo
    linarith only[n0,n1,n3,p9,p10,p11,p13,p14,p15,p16,p17,gate.crossFour68,sf,second,b0,d0,i0,roof,nn,lo]
   ·unfold yDegree at lo cap
    unfold uwR qDegree uDegree yDegree at mid middle cut fit79 work79
    linarith only[n0,n1,n3,p9,p10,p11,p13,p15,p16,p17,odd,gate.crossFour68,gate.crossRear9,b0,d0,i0,roof,ur,cap,middle,cut]
  ·intro jj ll gg j0 Jd Jm l0 Ln g0 Gb G
   have wr:-3121345040+11110*(x 1)+4642*back-255310*(x 4)-186901*(x 5)-32751*(x 6)-415800*db+318472*dt-15752*du+371360*ix-38236*jj≤work76 (x 1) (x 4) (x 5) (x 6) db dt du ix back jj:=le_trans (le_max_left _ _) (le_max_right _ _)
   have nn:0≤work76 (x 1) (x 4) (x 5) (x 6) db dt du ix back jj:=le_max_left _ _
   constructor
   ·by_contra! fail
    obtain ⟨w0,w1,w2,w3,w4,w5,w6,w7⟩:=fail
    rcases extra with lo|⟨j,lo,cap,mid,middle,cut,fit79,work79⟩
    ·unfold yDegree at lo
     linarith only[n0,n1,n3,p9,p10,p11,p13,p14,p15,p16,p17,gate.crossFour73,gate.crossRear9,tier,second,ut,A0,i0,roof,j0,l0,Gb,G,wr,lo,w3]
    ·unfold yDegree at lo cap
     unfold uwR qDegree uDegree yDegree at mid middle cut fit79 work79
     linarith only[n0,n1,n3,p9,p10,p11,p13,p14,p15,p16,p17,cap,gate.crossEven73,gate.crossRear9,tier,ut,A0,i0,roof,j0,l0,Gb,G,wr,lo,w0,work79]
   ·rcases extra with lo|⟨j,lo,cap,mid,middle,cut,fit79,work79⟩
    ·unfold yDegree at lo
     linarith only[n0,n3,p8,p9,p10,p11,p13,p15,p16,p17,odd,gate.crossFour68,tier,sf,second,b0,d0,A0,roof,Jd,Ln,g0,G,wr,lo]
    ·unfold yDegree at lo cap
     unfold uwR qDegree uDegree yDegree at mid middle cut fit79 work79
     linarith only[n0,p8,p9,p10,p11,p13,p14,p15,p16,p17,odd,cap,gate.crossFour73,sf,mid,cut,b0,ut,A0,roof,Jd,Ln,g0,G,nn,basic]
 ·unfold terminalSmall.umR at c
  unfold terminalSmall.utU at p
  refine ⟨?_,?_,?_,?_⟩
  ·rcases extra with lo|⟨j,lo,cap,mid,middle,cut,fit79,work79⟩
   ·unfold yDegree at lo
    linarith only[n0,n1,n3,p8,p9,p11,p13,p14,p17,gate.crossFour73,gate.crossRear9,b0,d0,roof,lo,basic]
   ·unfold yDegree at lo cap
    unfold uwR qDegree uDegree yDegree at mid middle cut fit79 work79
    linarith only[n0,n1,n3,p11,p13,p16,p17,odd,p,c,s,gate.crossFour73,top,b0,d0,mv.sn,mv.ha,roof,basic]
  ·rcases extra with lo|⟨j,lo,cap,mid,middle,cut,fit79,work79⟩
   ·unfold yDegree at lo
    linarith only[n1,n3,p9,p10,p11,p12,p13,p15,p16,c,s,gate.short41b,gate.cross15,sf,lo]
   ·unfold yDegree at lo cap
    unfold uwR qDegree uDegree yDegree at mid middle cut fit79 work79
    linarith only[n1,n3,p9,p10,p11,p12,p13,p15,p16,c,s,gate.short41b,gate.cross15,sf,top]
  ·intro db0 dt0 du0 ix0
   left
   have nn:0≤unit76 (x 1) (x 4) (x 5) (x 6) back:=le_max_left _ _
   have ur:-2773391360+10240*x 1+3328*back-183040*x 4-129184*x 5-26050*x 6≤unit76 (x 1) (x 4) (x 5) (x 6) back:=le_trans (le_max_left _ _) (le_max_right _ _)
   rcases extra with lo|⟨j,lo,cap,mid,middle,cut,fit79,work79⟩
   ·unfold yDegree at lo
    linarith only[n0,n1,n3,p8,p9,p11,p12,p13,p16,p,c,s,gate.crossEven73,second,b0,d0,i0,roof,ur,lo]
   ·unfold yDegree at lo cap
    unfold uwR qDegree uDegree yDegree at mid middle cut fit79 work79
    linarith only[n0,n1,n3,p9,p10,p11,p12,p13,p14,p15,p16,c,gate.crossFour73,gate.crossRear9,b0,d0,i0,roof,ur,cap,middle,cut]
  ·intro jj ll gg j0 Jd Jm l0 Ln g0 Gb G
   have wr:-3121345040+11110*(x 1)+4642*back-255310*(x 4)-186901*(x 5)-32751*(x 6)-415800*db+318472*dt-15752*du+371360*ix-38236*jj≤work76 (x 1) (x 4) (x 5) (x 6) db dt du ix back jj:=le_trans (le_max_left _ _) (le_max_right _ _)
   have nn:0≤work76 (x 1) (x 4) (x 5) (x 6) db dt du ix back jj:=le_max_left _ _
   constructor
   ·by_contra! fail
    obtain ⟨w0,w1,w2,w3,w4,w5,w6,w7⟩:=fail
    rcases extra with lo|⟨j,lo,cap,mid,middle,cut,fit79,work79⟩
    ·unfold yDegree at lo
     linarith only[n0,n1,n3,p8,p9,p11,p12,p13,p16,p,c,gate.crossFour73,gate.crossRear9,tier,second,ut,A0,i0,roof,j0,l0,Gb,G,wr,lo,w3]
    ·unfold yDegree at lo cap
     unfold uwR qDegree uDegree yDegree at mid middle cut fit79 work79
     linarith only[n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,odd,c,s,cap,gate.crossFour73,tier,ut,A0,roof,j0,l0,Gb,G,wr,w3,work79]
   ·rcases extra with lo|⟨j,lo,cap,mid,middle,cut,fit79,work79⟩
    ·unfold yDegree at lo
     linarith only[n0,n3,p8,p9,p10,p11,p12,p13,p15,p16,p,c,gate.nqFour76,tier,sf,second,b0,d0,mv.un,A0,roof,Ln,g0,G,nn,lo]
    ·unfold yDegree at lo cap
     unfold uwR qDegree uDegree yDegree at mid middle cut fit79 work79
     linarith only[n0,n1,p9,p10,p11,p12,p13,p15,p16,p17,p,c,cap,gate.crossFour68,sf,mid,cut,b0,ut,A0,roof,Jd,Ln,g0,G,nn,basic]

private theorem nearFit76 {x:ℕ→ℚ} {z back:ℚ} (base:Core48 x z) (gate:StableGuard63 x z)
 (q:AuxNear76 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10)
   (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6)):Fits60 x z:=by
 have row:=base.row
 obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=row
 unfold terminalSmall.uhg at n0
 unfold terminalSmall.uhV at n1
 unfold terminalSmall.uhZ at n3
 unfold terminalSmall.uhN at p8
 unfold terminalSmall.uhl at p9
 unfold terminalSmall.uhW at p10
 unfold terminalSmall.uhP at p11
 unfold terminalSmall.uhX at p12
 unfold terminalSmall.uhh at p13
 unfold terminalSmall.uhY at p14
 unfold terminalSmall.uhi at p15
 unfold terminalSmall.uhj at p16
 unfold terminalSmall.uhk at p17
 unfold sRow qDegree at s
 obtain ⟨b0,sm,jm,jle,jcap,pay0,payF,_⟩:=q
 constructor
 ·linarith only[gate.short41b,n0,n3,p8,p9,p10,p11,p15,p17,b0,sm,jle,jcap,payF]
 ·linarith only[gate.wr72,n0,n1,p8,p9,p10,p11,p15,p17,b0,sm,jle,jcap,payF]
 ·linarith only[gate.crossFour68,n0,n3,p8,p9,p10,p11,p15,p17,b0,sm,jle,jcap,pay0,payF]
 ·linarith only[gate.wr72,n0,n1,p8,p9,p10,p11,p15,p17,b0,sm,jle,jcap,payF]
 ·linarith only[gate.crossPlus73,n0,n1,p8,p9,p10,p11,p15,p17,b0,sm,jle,jcap,pay0,payF]
 ·linarith only[gate.crossFour68,n0,n3,p8,p9,p10,p11,p15,p17,b0,sm,jle,jcap,pay0,payF]
 ·linarith only[gate.crossFour68,n0,n3,p8,p9,p10,p11,p15,p17,b0,sm,jle,jcap,pay0,payF]
 ·linarith only[gate.short41b,n0,n3,p8,p9,p10,p11,p15,p17,b0,sm,jle,jcap,payF]
 ·linarith only[gate.wr72,gate.crossPlus73,n0,n1,p9,p10,p15,p17,b0,sm,jle,jcap,pay0,payF]
 ·linarith only[gate.short41b,n0,n3,p9,p10,p15,p17,b0,sm,jle,jcap,pay0,payF]
 ·have pm:0≤max (max 0 (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19)):=le_trans (le_max_left _ _) (le_max_left _ _)
  linarith only[gate.wr72,n0,n1,p8,p9,p10,p11,p15,p17,b0,sm,jle,jcap,payF,pm]
 ·left;linarith only[gate.wr72,gate.crossPlus73,n0,n1,p9,p10,p15,p17,b0,sm,jle,jcap,pay0,payF]
private theorem nearMove76 {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ}
 (gate:StableGuard63 x z) (mv:Move48 x z ee db dt du ix sl back) (boost0:0≤boost)
 (q:AuxNear76 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10)
   (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6)):
   Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have row:=mv.core.row
 obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=row
 unfold terminalSmall.uhg at n0
 unfold terminalSmall.uhV at n1
 unfold terminalSmall.uhZ at n3
 unfold terminalSmall.uhN at p8
 unfold terminalSmall.uhl at p9
 unfold terminalSmall.uhW at p10
 unfold terminalSmall.uhP at p11
 unfold terminalSmall.uhX at p12
 unfold terminalSmall.uhh at p13
 unfold terminalSmall.uhY at p14
 unfold terminalSmall.uhi at p15
 unfold terminalSmall.uhj at p16
 unfold terminalSmall.uhk at p17
 unfold sRow qDegree at s
 obtain ⟨b0,sm,jm,jle,jcap,pay0,payF,payN⟩:=q
 have nn:0≤unit76 (x 1) (x 4) (x 5) (x 6) back:=le_max_left _ _
 refine ⟨relaxSpan77 mv.dn mv.tn ?_,?_,?_,?_⟩
 ·linarith only[gate.short41b,gate.wr72,n0,n1,p9,p10,p15,p17,b0,sm,jle,jcap,pay0,mv.dn,mv.un,mv.sn,mv.ha,mv.hm]
 ·linarith only[gate.short41b,n1,p8,p9,p10,p11,p15,p17,b0,sm,jle,jcap,pay0,mv.dn,mv.tn,mv.un,payF]
 ·intro _ _ _ _;left;linarith only[b0,gate.short41b,jcap,mv.bn,mv.dn,mv.ha,mv.hm,mv.roof.low,mv.sn,mv.tn,mv.un,n1,nn,p10,p15,p17,pay0,payF,payN]
 ·intro j l g jn jt jo ln lm gn gm work
  have ww:0≤work76 (x 1) (x 4) (x 5) (x 6) db dt du ix back j:=le_max_left _ _
  constructor
  ·right;right;right;right;right;left;linarith only[b0,boost0,gate.short41b,gm,jcap,jn,mv.dn,mv.ha,mv.hm,mv.roof.low,mv.sn,mv.un,n0,n1,n3,p10,p15,p17,pay0,sm,work,ww,payN]
  ·linarith only[gate.short41b,n0,n3,p8,p9,p10,p11,p15,p17,b0,sm,jle,jcap,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,jn,payF,payN]
theorem uDeF {x:ℕ→ℚ} {z back:ℚ} (base:Core48 x z) (geo:Geo74 x) (gate:StableGuard63 x z)
 (pr:shift76 x z 0 0 back 0):Fits60 x z:=by
 have b:=base.uii
 rcases pr with pr|pr
 case inr => exact nearFit76 base gate pr
 rcases or_comm.mp pr with ⟨ri,le,w|w⟩|pr
 ·exact stf16 geo gate b ri le w
 ·exact stp16 geo gate b ri le w
 rcases pr with ⟨ri,le,⟨_,w⟩|⟨m,P,ne,lev,_,g,_,other⟩⟩|⟨ri,le,alt75⟩
 ·obtain ⟨sel,joint,cr,xr,sr,mix,band,_,prices,_,rebate,jw,_,spduo,duo⟩:=w
  cases sel with
  | psi => exact uDfe geo gate b ri le joint cr xr sr mix band prices rebate spduo duo
  | aux => exact uDfd geo gate b ri le joint cr xr sr mix band prices rebate spduo duo
  | skip => exact uDff geo gate b ri le joint cr xr sr mix band prices rebate jw spduo duo
 ·cases m with
  | even => exact False.elim (ne rfl)
  | g =>
   have w:=(g rfl).2
   rcases lev with rfl|rfl|rfl|rfl|rfl|rfl|rfl
   ·obtain ⟨sel,joint,cr,xr,sr,mix,band,_,prices,_,rebate,jw,_,spduo,duo⟩:=w
    cases sel with
    | psi => exact uDfn geo gate b ri le joint cr xr sr mix band prices rebate jw spduo duo
    | aux => exact uDfm geo gate b ri le joint cr xr sr mix band prices rebate spduo duo
    | skip => exact uDfo geo gate b ri le joint cr xr sr mix band prices rebate jw spduo duo
   ·obtain ⟨sel,joint,cr,xr,sr,mix,band,_,prices,_,rebate,jw,_,spduo,duo⟩:=w
    cases sel with
    | psi => exact uDft geo gate b ri le joint cr xr sr mix band prices rebate jw spduo duo
    | aux => exact uDfs geo gate b ri le joint cr xr sr mix band prices rebate spduo duo
    | skip => exact uDfu geo gate b ri le joint cr xr sr mix band prices rebate jw spduo duo
   ·obtain ⟨sel,joint,cr,xr,sr,mix,band,_,prices,_,rebate,jw,_,spduo,duo⟩:=w
    cases sel with
    | psi => exact uDfb geo gate b ri le joint cr xr sr mix band prices rebate jw spduo duo
    | aux => exact uDfa geo gate b ri le joint cr xr sr mix band prices rebate spduo duo
    | skip => exact uDfc geo gate b ri le joint cr xr sr mix band prices rebate jw spduo duo
   ·obtain ⟨sel,joint,cr,xr,sr,mix,band,_,prices,_,rebate,jw,_,spduo,duo⟩:=w
    cases sel with
    | psi => exact uDfk geo gate b ri le joint cr xr sr mix band prices rebate spduo duo
    | aux => exact uDfj geo gate b ri le joint cr xr sr mix band prices rebate spduo duo
    | skip => exact uDfl geo gate b ri le joint cr xr sr mix band prices rebate jw spduo duo
   ·obtain ⟨sel,joint,cr,xr,sr,mix,band,_,prices,_,rebate,jw,_,spduo,duo⟩:=w
    cases sel with
    | psi => exact uDfq geo gate b ri le joint cr xr sr mix band prices rebate spduo duo
    | aux => exact uDfp geo gate b ri le joint cr xr sr mix band prices rebate spduo duo
    | skip => exact uDfr geo gate b ri le joint cr xr sr mix band prices rebate jw spduo duo
   ·obtain ⟨sel,joint,cr,xr,sr,mix,band,_,prices,_,rebate,jw,_,spduo,duo⟩:=w
    cases sel with
    | psi => exact uDfY geo gate b ri le joint cr xr sr mix band prices rebate spduo duo
    | aux => exact uDfX geo gate b ri le joint cr xr sr mix band prices rebate spduo duo
    | skip => exact uDfZ geo gate b ri le joint cr xr sr mix band prices rebate spduo duo
   ·obtain ⟨sel,joint,cr,xr,sr,mix,band,_,prices,_,rebate,jw,_,spduo,duo⟩:=w
    cases sel with
    | psi => exact uDfh geo gate b ri le joint cr xr sr mix band prices rebate jw spduo duo
    | aux => exact uDfg geo gate b ri le joint cr xr sr mix band prices rebate spduo duo
    | skip => exact uDfi geo gate b ri le joint cr xr sr mix band prices rebate jw spduo duo
  | a =>
   have w:=other (by decide)
   rcases lev with rfl|rfl|rfl|rfl|rfl|rfl|rfl
   ·exact sta32 geo gate b ri le w
   ·exact sta64 geo gate b ri le w
   ·exact sta128 geo gate b ri le w
   ·exact sta256 geo gate b ri le w
   ·exact sta512 geo gate b ri le w
   ·exact uDdx geo gate b ri le w
   ·exact uDdy geo gate b ri le w
  | p =>
   have w:=other (by decide)
   rcases lev with rfl|rfl|rfl|rfl|rfl|rfl|rfl
   ·exact stp32 geo gate b ri le w
   ·exact stp64 geo gate b ri le w
   ·exact stp128 geo gate b ri le w
   ·exact stp256 geo gate b ri le w
   ·exact stp512 geo gate b ri le w
   ·exact uDgk geo gate b ri le w
   ·exact uDgl geo gate b ri le w
  | f =>
   have w:=other (by decide)
   rcases lev with rfl|rfl|rfl|rfl|rfl|rfl|rfl
   ·exact stf32 geo gate b ri le w
   ·exact stf64 geo gate b ri le w
   ·exact stf128 geo gate b ri le w
   ·exact stf256 geo gate b ri le w
   ·exact stf512 geo gate b ri le w
   ·exact uDfV geo gate b ri le w
   ·exact uDfW geo gate b ri le w
 ·rcases alt75 with rr|⟨P,lev,⟨_,aux⟩,w⟩
  ·exact nearFit75 base gate ri rr
  rcases lev with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  ·exact uDfS geo gate b ri le aux w
  ·exact uDfU geo gate b ri le aux w
  ·exact uDfP geo gate b ri le aux w
  ·exact uDfR geo gate b ri le aux w
  ·exact uDfT geo gate b ri le aux w
  ·exact uDfO geo gate b ri le aux w
  ·exact uDfQ geo gate b ri le aux w
theorem uDdD {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ}
 (geo:Geo74 x) (gate:StableGuard63 x z) (fit:Fits60 x z) (low:x 4+x 5≤20272) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<284235000000) (mv:Move48 x z ee db dt du ix sl back) (bound:du≤db)
  (boost0:0≤boost) (boostT:boost≤50*dt)
 (pr:shift76 x z db (2*dt+du) back dt boost):
   Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 rcases pr with pr|pr
 case inr => exact nearMove76 gate mv boost0 pr
 rcases or_comm.mp pr with ⟨ri,le,w|w⟩|pr
 ·exact movf16 geo gate fit mv bound boost0 boostT ri le w
 ·exact movp16 geo gate fit mv bound boost0 boostT ri le w
 rcases pr with ⟨ri,le,⟨_,w⟩|⟨m,P,ne,lev,_,g,_,other⟩⟩|⟨ri,le,alt75⟩
 ·obtain ⟨sel,joint,cr,xr,sr,mix,band,_,prices,_,rebate,jw,_,spduo,duo⟩:=w
  cases sel with
  | psi => exact uCYR geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate spduo duo
  | aux => exact uCYQ geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate spduo duo
  | skip => exact uCYS geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate spduo duo
 ·cases m with
  | even => exact False.elim (ne rfl)
  | g =>
   have w:=(g rfl).2
   rcases lev with rfl|rfl|rfl|rfl|rfl|rfl|rfl
   ·obtain ⟨sel,joint,cr,xr,sr,mix,band,_,prices,_,rebate,jw,⟨_,cut326⟩,spduo,duo⟩:=w
    cases sel with
    | psi => exact uCYa geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band (cut326 rfl) prices rebate jw spduo duo
    | aux => exact uCYZ geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate spduo duo
    | skip => exact uCYb geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate jw spduo duo
   ·obtain ⟨sel,joint,cr,xr,sr,mix,band,_,prices,_,rebate,jw,_,spduo,duo⟩:=w
    cases sel with
    | psi => exact uCYg geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate jw spduo duo
    | aux => exact uCYf geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate spduo duo
    | skip => exact uCYh geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate jw spduo duo
   ·obtain ⟨sel,joint,cr,xr,sr,mix,band,_,prices,_,rebate,jw,_,spduo,duo⟩:=w
    cases sel with
    | psi => exact uCYO geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate jw spduo duo
    | aux => exact uCYN geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate spduo duo
    | skip => exact uCYP geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate jw spduo duo
   ·obtain ⟨sel,joint,cr,xr,sr,mix,band,_,prices,_,rebate,jw,_,spduo,duo⟩:=w
    cases sel with
    | psi => exact uCYX geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate jw spduo duo
    | aux => exact uCYW geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate spduo duo
    | skip => exact uCYY geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate jw spduo duo
   ·obtain ⟨sel,joint,cr,xr,sr,mix,band,_,prices,_,rebate,jw,_,spduo,duo⟩:=w
    cases sel with
    | psi => exact uCYd geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate jw spduo duo
    | aux => exact uCYc geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate spduo duo
    | skip => exact uCYe geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate jw spduo duo
   ·obtain ⟨sel,joint,cr,xr,sr,mix,band,_,prices,_,rebate,jw,_,spduo,duo⟩:=w
    cases sel with
    | psi => exact uCYL geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate jw spduo duo
    | aux => exact uCYK geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate spduo duo
    | skip => exact uCYM geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate jw spduo duo
   ·obtain ⟨sel,joint,cr,xr,sr,mix,band,_,prices,_,rebate,jw,_,spduo,duo⟩:=w
    cases sel with
    | psi => exact uCYU geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate jw spduo duo
    | aux => exact uCYT geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate spduo duo
    | skip => exact uCYV geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate spduo duo
  | a =>
   have w:=other (by decide)
   rcases lev with rfl|rfl|rfl|rfl|rfl|rfl|rfl
   ·exact mova32 geo gate fit mv bound boost0 boostT ri le w
   ·exact mova64 geo gate fit mv bound boost0 boostT ri le w
   ·exact uCXq geo gate fit mv bound boost0 boostT ri le w
   ·exact uCXs geo gate fit mv bound boost0 boostT ri le w
   ·exact uCXt geo gate fit mv bound boost0 boostT ri le w
   ·exact uCXp geo gate fit mv bound boost0 boostT ri le w
   ·exact uCXr geo gate fit mv bound boost0 boostT ri le w
  | p =>
   have w:=other (by decide)
   rcases lev with rfl|rfl|rfl|rfl|rfl|rfl|rfl
   ·exact movp32 geo gate fit mv bound boost0 boostT ri le w
   ·exact movp64 geo gate fit mv bound boost0 boostT ri le w
   ·exact uCYt geo gate fit mv bound boost0 boostT ri le w
   ·exact uCYv geo gate fit mv bound boost0 boostT ri le w
   ·exact uCYw geo gate fit mv bound boost0 boostT ri le w
   ·exact uCYs geo gate fit mv bound boost0 boostT ri le w
   ·exact uCYu geo gate fit mv bound boost0 boostT ri le w
  | f =>
   have w:=other (by decide)
   rcases lev with rfl|rfl|rfl|rfl|rfl|rfl|rfl
   ·exact movf32 geo gate fit mv bound boost0 boostT ri le w
   ·exact movf64 geo gate fit mv bound boost0 boostT ri le w
   ·exact uCYG geo gate fit mv bound boost0 boostT ri le w
   ·exact uCYI geo gate fit mv bound boost0 boostT ri le w
   ·exact uCYJ geo gate fit mv bound boost0 boostT ri le w
   ·exact uCYF geo gate fit mv bound boost0 boostT ri le w
   ·exact uCYH geo gate fit mv bound boost0 boostT ri le w
 ·rcases alt75 with rr|⟨P,lev,⟨_,aux⟩,w⟩
  ·exact nearPrice75 gate fit mv bound boost0 rr
  rcases lev with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  ·exact uCYC geo gate fit mv bound boost0 boostT ri le w
  ·exact uCYE geo gate fit mv bound boost0 boostT ri le aux w
  ·exact uCX9 geo gate fit mv bound boost0 boostT ri le aux w
  ·exact uCYB geo gate fit mv bound boost0 boostT ri le w
  ·exact uCYD geo gate fit mv bound boost0 boostT ri le w
  ·exact uCX8 geo gate fit mv bound boost0 boostT ri le w
  ·exact uCYA geo gate fit mv bound boost0 boostT ri le w
variable {x:ℕ→ℚ} {z back:ℚ}
theorem uBXe {P:ℤ} (hp:128≤P) (level:uwV P) (geo74:Geo74 x) (gate:StableGuard63 x z) (b:Plain53 x z) (ri:ufj x) (le:lossE x)
  (ep73:P=128) (w:uiR .f P 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23)):FitsBare69 x z:=by
 subst P
 exact (stf128 geo74 gate b ri le w).uBPO b.n3
end ProximityPrize.SubmissionBinaryLower.ucl
