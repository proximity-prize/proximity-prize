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
private theorem nearFit75{x:ℕ→ℚ}{z back:ℚ}(base:Core48 x z)(gate:StableGuard63 x z)
 (riii:upy x)(q:ReserveRows75 x z 0 0 back):Fits60 x z:=by
 have row:=base.row
 have disj:=uAAX row
 obtain⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=row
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
 obtain⟨top,tier,sf,basic,_,ray,_,extra⟩:=q
 unfold uwR qDegree uDegree yDegree at ray tier sf basic
 unfold yDegree at top
 unfold upy qDegree uDegree yDegree at riii
 norm_num at ray tier sf basic
 have b0:0<=(0:ℚ):=le_rfl
 have d0:=b0
 rcases disj with cc|⟨c,p,bb⟩
 ·constructor
  ·rcases extra with lo|⟨j,lo,cap,mid,middle,cut,fit79,work79⟩
   ·unfold yDegree at lo
    linarith only[n0,p9,p10,p11,p13,p15,p16,p17,odd,riii,cc,gate.crossFour68,tier,lo,basic]
   ·unfold yDegree at lo cap
    unfold uwR qDegree uDegree yDegree at mid middle cut fit79 work79
    linarith only[n0,p9,p10,p11,p13,p15,p16,p17,odd,basic,cc,cap,fit79,gate.crossFour68,gate.nqFour76,gate.new6800006]
  ·linarith only[n0,n1,p9,p10,p11,p13,p15,p16,p17,cc,gate.wr72,gate.cross15,sf,top]
  ·linarith only[n0,n1,n3,p9,p10,p11,p13,p15,p16,p17,cc,gate.crossEven73x77,sf,top]
  ·rcases extra with lo|⟨j,lo,cap,mid,middle,cut,fit79,work79⟩
   ·unfold yDegree at lo
    linarith only[n0,p9,p10,p11,p13,p15,p16,p17,odd,sf,basic,cc,lo,gate.short41b,gate.new6800008]
   ·unfold yDegree at lo cap
    unfold uwR qDegree uDegree yDegree at mid middle cut fit79 work79
    linarith only[n0,p9,p10,p11,p13,p15,p16,p17,odd,sf,cc,cap,mid,fit79,gate.wr72,gate.new6800008]
  ·linarith only[n0,n1,p9,p10,p11,p13,p15,p16,p17,cc,gate.nqFour76,gate.crossRear9,sf,top]
  ·linarith only[n0,n1,n3,p9,p10,p11,p13,p15,p16,p17,top,sf,cc,gate.crossEven73x77]
  ·linarith only[n0,n3,p9,p10,p11,p13,p15,p16,p17,top,sf,cc,gate.cross3,gate.new6800001]
  ·rcases extra with lo|⟨j,lo,cap,mid,middle,cut,fit79,work79⟩
   ·unfold yDegree at lo
    linarith only[n0,p9,p10,p11,p13,p15,p16,p17,odd,sf,basic,cc,lo,gate.new6800000,ray]
   ·unfold yDegree at lo cap
    unfold uwR qDegree uDegree yDegree at mid middle cut fit79 work79
    linarith only[n0,p9,p10,p11,p13,p15,p16,p17,odd,top,sf,cc,cap,fit79,gate.new6800008,ray]
  ·linarith only[n0,n3,p9,p10,p11,p13,p15,p16,p17,odd,cc,gate.crossFour68,gate.crossEven73x77,sf,top]
  ·linarith only[n0,n3,p8,p9,p10,p11,p13,p15,p16,odd,riii,cc,gate.crossFour68,tier,top]
  ·have pm:0<=max (max 0 (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19)):=le_trans (le_max_left _ _) (le_max_left _ _)
   have pm6:x 6<=max (max 0 (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19)):=le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)
   rcases extra with lo|⟨j,lo,cap,mid,middle,cut,fit79,work79⟩
   ·unfold yDegree at lo
    linarith only[n0,n1,p9,p10,p11,p13,p15,p16,p17,sf,cc,lo,gate.short63,gate.new6800008,pm6]
   ·unfold yDegree at lo cap
    unfold uwR qDegree uDegree yDegree at mid middle cut fit79 work79
    linarith only[n0,n1,p9,p10,p11,p13,p15,p16,p17,odd,sf,cc,cap,mid,gate.short63,gate.new6800008,pm6]
  ·left;linarith only[n0,n3,p9,p10,p11,p13,p15,p16,p17,odd,top,sf,cc,gate.cross3,gate.new6800001]
 ·unfold terminalSmall.umR at c
  unfold terminalSmall.utU at p
  constructor
  ·rcases extra with lo|⟨j,lo,cap,mid,middle,cut,fit79,work79⟩
   ·unfold yDegree at lo
    linarith only[n0,n3,p9,p10,p11,p12,p13,p14,p15,p16,c,bb,gate.crossFour68,gate.nqFour76,lo,basic]
   ·unfold yDegree at lo cap
    unfold uwR qDegree uDegree yDegree at mid middle cut fit79 work79
    linarith only[n0,p9,p10,p11,p13,p14,p15,p16,p17,c,p,bb,cap,fit79,gate.crossFour68,gate.nqFour76,gate.new6800006]
  ·linarith only[n0,n1,p9,p10,p11,p12,p13,p14,p15,p16,c,bb,gate.crossPlus73,gate.short41b,sf,top]
  ·linarith only[n0,n1,n3,p8,p9,p11,p12,p13,p14,p16,c,bb,gate.crossEven73x77,sf,top]
  ·rcases extra with lo|⟨j,lo,cap,mid,middle,cut,fit79,work79⟩
   ·unfold yDegree at lo
    linarith only[n0,p9,p10,p11,p13,p15,p16,p17,sf,basic,c,p,bb,lo,gate.short41b,gate.new6800008]
   ·unfold yDegree at lo cap
    unfold uwR qDegree uDegree yDegree at mid middle cut fit79 work79
    linarith only[n0,p9,p10,p11,p13,p15,p16,p17,sf,c,p,bb,cap,mid,fit79,gate.wr72,gate.new6800008]
  ·linarith only[n0,n1,p9,p10,p11,p15,p16,p17,top,sf,c,p,bb,gate.crossRear9,gate.new6800004]
  ·linarith only[n0,n1,n3,p9,p10,p11,p15,p16,p17,top,sf,c,p,bb,gate.crossEven73x77]
  ·linarith only[n0,n3,p9,p10,p11,p15,p16,p17,top,sf,c,p,bb,gate.cross3,gate.new6800001]
  ·rcases extra with lo|⟨j,lo,cap,mid,middle,cut,fit79,work79⟩
   ·unfold yDegree at lo
    linarith only[n0,p9,p10,p11,p13,p15,p16,p17,sf,basic,c,p,bb,lo,gate.new6800000,ray]
   ·unfold yDegree at lo cap
    unfold uwR qDegree uDegree yDegree at mid middle cut fit79 work79
    linarith only[n0,p9,p10,p11,p13,p15,p16,p17,top,sf,c,p,bb,cap,fit79,gate.new6800008,ray]
  ·linarith only[n0,n1,n3,p8,p9,p11,p13,p14,p17,bb,gate.crossFour68,sf,top]
  ·linarith only[n0,n3,p8,p9,p11,p13,p14,p17,riii,bb,gate.crossFour73,tier,top]
  ·have pm:0<=max (max 0 (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19)):=le_trans (le_max_left _ _) (le_max_left _ _)
   have pm6:x 6<=max (max 0 (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19)):=le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)
   rcases extra with lo|⟨j,lo,cap,mid,middle,cut,fit79,work79⟩
   ·unfold yDegree at lo
    linarith only[n0,n1,p9,p10,p11,p15,p16,p17,sf,c,p,bb,lo,gate.short63,gate.new6800008,pm6]
   ·unfold yDegree at lo cap
    unfold uwR qDegree uDegree yDegree at mid middle cut fit79 work79
    linarith only[n0,n1,p9,p10,p11,p13,p15,p16,p17,sf,c,p,bb,cap,mid,gate.short63,gate.new6800008,pm6]
  ·left;linarith only[n0,n3,p9,p12,p13,p14,p16,p17,top,sf,c,p,bb,gate.cross3,gate.new6800001]
private theorem nearPrice75{x:ℕ→ℚ}{z ee db dt du ix sl back boost:ℚ}
 (gate:StableGuard63 x z)(fit:Fits60 x z)(mv:Move48 x z ee db dt du ix sl back)(ut:du<=db)
 (A0:0<=boost)(q:ReserveRows75 x z db dt back):
 Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have row:=mv.core.row
 have disj:=mv.roof.cut row
 obtain⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=row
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
 obtain⟨top,tier,sf,basic,second,ray,paylo,extra⟩:=q
 unfold uwR qDegree uDegree yDegree at ray tier sf basic second
 unfold yDegree at top
 norm_num at ray tier sf basic second
 have b0:=mv.dn
 have d0:=mv.tn
 have u0:=mv.un
 have i0:=mv.roof.low
 have dx:x 9+2*ix+2<=x 1:=by linarith only[mv.hb,mv.sn]
 rcases disj with roof|⟨c,p,roof⟩
 ·refine⟨?_,?_,?_,?_⟩
  ·rcases extra with lo|⟨j,lo,cap,mid,middle,cut,fit79,work79⟩
   ·unfold yDegree at lo
    linarith only[n0,n1,n3,p8,p10,p11,p13,p15,p16,odd,gate.crossFour73,gate.crossRear9,b0,d0,mv.sn,mv.ha,roof,lo,basic]
   ·unfold yDegree at lo cap
    unfold uwR qDegree uDegree yDegree at mid middle cut fit79 work79
    linarith only[n0,n1,n3,p8,p9,p10,p11,p13,p14,p15,p16,p17,odd,top,b0,d0,dx,roof,lo,cap,fit79,gate.new6800000,mv.sn,mv.ht,mv.ha,mv.hm,mv.hb,ut]
  ·rcases extra with lo|⟨j,lo,cap,mid,middle,cut,fit79,work79⟩
   ·unfold yDegree at lo
    linarith only[n1,n3,p9,p10,p11,p13,p15,p16,p17,gate.short41b,gate.cross15,sf,i0,roof,lo]
   ·unfold yDegree at lo cap
    unfold uwR qDegree uDegree yDegree at mid middle cut fit79 work79
    linarith only[n1,n3,p9,p10,p11,p13,p15,p16,p17,gate.short41b,gate.cross15,sf,top,i0,roof]
  ·intro db0 dt0 du0 ix0
   left
   have nn:0<=unit76 (x 1) (x 4) (x 5) (x 6) back:=le_max_left _ _
   have ur:-2735471360+10240*x 1+3328*back-183040*x 4-129184*x 5-26050*x 6<=unit76 (x 1) (x 4) (x 5) (x 6) back:=le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)
   rcases extra with lo|⟨j,lo,cap,mid,middle,cut,fit79,work79⟩
   ·unfold yDegree at lo
    linarith only[n0,n1,n3,p9,p10,p11,p13,p14,p15,p16,p17,sf,second,b0,d0,i0,roof,ur,lo,gate.crossEven73x77]
   ·unfold yDegree at lo cap
    unfold uwR qDegree uDegree yDegree at mid middle cut fit79 work79
    linarith only[n0,n1,n3,p9,p10,p11,p13,p14,p15,p16,p17,b0,d0,i0,roof,ur,cap,cut,work79,gate.crossRear9,gate.new6800001]
  ·intro jj ll gg j0 Jd Jm l0 Ln g0 Gb G
   have wr:-3069205040+11110*(x 1)+4642*back-255310*(x 4)-186901*(x 5)-32751*(x 6)-415800*db+318472*dt-15752*du+371360*ix-38236*jj<=work76 (x 1) (x 4) (x 5) (x 6) db dt du ix back jj:=le_trans (le_max_left _ _) (le_max_right _ _)
   have nn:0<=work76 (x 1) (x 4) (x 5) (x 6) db dt du ix back jj:=le_max_left _ _
   constructor
   ·by_contra! fail
    obtain⟨w0,w1,w2,w3,w4,w5,w6,w7,w8,w9,w10,w11⟩:=fail
    rcases extra with lo|⟨j,lo,cap,mid,middle,cut,fit79,work79⟩
    ·unfold yDegree at lo
     have wr10:-2786557440+8960*x 1+6912*back-380160*x 4-294336*x 5-40199*x 6-588800*db+481792*dt-15872*du+552960*ix-40896*jj<=work76 (x 1) (x 4) (x 5) (x 6) db dt du ix back jj:=le_trans (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)
     have pay80:=paylo lo
     unfold uwR qDegree uDegree yDegree at pay80
     norm_num at pay80
     linarith only[ray,tier,sf,p8,dx,mv.sn,mv.ha,ut,A0,n0,n3,p9,p10,p11,p13,p14,p15,p16,p17,basic,i0,roof,j0,l0,Gb,G,wr,w3,lo,gate.new6800000,gate.new6800004,wr10,pay80]
    ·unfold yDegree at lo cap
     unfold uwR qDegree uDegree yDegree at mid middle cut fit79 work79
     linarith only[ut,A0,n0,n1,p9,p10,p11,p13,p14,p15,p16,p17,dx,roof,j0,l0,Gb,G,wr,w3,w6,lo,cap,work79,gate.new6800004,gate.new6800011,gate.new6800012]
   ·rcases extra with lo|⟨j,lo,cap,mid,middle,cut,fit79,work79⟩
    ·unfold yDegree at lo
     linarith only[A0,n0,p9,p11,p13,p15,p16,p17,odd,sf,basic,second,b0,u0,dx,roof,Jd,Ln,g0,G,nn,lo,gate.new6800000,mv.sn,mv.ha,fit.range]
    ·unfold yDegree at lo cap
     unfold uwR qDegree uDegree yDegree at mid middle cut fit79 work79
     linarith only[A0,n0,p11,p13,p15,p16,p17,odd,b0,d0,u0,dx,roof,Ln,g0,G,nn,cap,cut,fit79,work79,gate.new6800000,mv.sn,mv.ha,mv.hm,fit.size,fit.range]
 ·unfold terminalSmall.umR at c
  unfold terminalSmall.utU at p
  refine⟨?_,?_,?_,?_⟩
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
   have nn:0<=unit76 (x 1) (x 4) (x 5) (x 6) back:=le_max_left _ _
   have ur:-2735471360+10240*x 1+3328*back-183040*x 4-129184*x 5-26050*x 6<=unit76 (x 1) (x 4) (x 5) (x 6) back:=le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)
   rcases extra with lo|⟨j,lo,cap,mid,middle,cut,fit79,work79⟩
   ·unfold yDegree at lo
    linarith only[n0,n1,n3,p9,p10,p11,p13,p15,p16,p17,sf,second,b0,d0,i0,c,p,roof,ur,lo,gate.crossEven73x77]
   ·unfold yDegree at lo cap
    unfold uwR qDegree uDegree yDegree at mid middle cut fit79 work79
    linarith only[n0,n1,n3,p9,p10,p11,p14,p15,p16,p17,b0,d0,i0,c,p,roof,ur,cap,cut,work79,gate.crossRear9,gate.new6800001]
  ·intro jj ll gg j0 Jd Jm l0 Ln g0 Gb G
   have wr:-3069205040+11110*(x 1)+4642*back-255310*(x 4)-186901*(x 5)-32751*(x 6)-415800*db+318472*dt-15752*du+371360*ix-38236*jj<=work76 (x 1) (x 4) (x 5) (x 6) db dt du ix back jj:=le_trans (le_max_left _ _) (le_max_right _ _)
   have nn:0<=work76 (x 1) (x 4) (x 5) (x 6) db dt du ix back jj:=le_max_left _ _
   constructor
   ·by_contra! fail
    obtain⟨w0,w1,w2,w3,w4,w5,w6,w7,w8,w9,w10,w11⟩:=fail
    rcases extra with lo|⟨j,lo,cap,mid,middle,cut,fit79,work79⟩
    ·unfold yDegree at lo
     have wr10:-2786557440+8960*x 1+6912*back-380160*x 4-294336*x 5-40199*x 6-588800*db+481792*dt-15872*du+552960*ix-40896*jj<=work76 (x 1) (x 4) (x 5) (x 6) db dt du ix back jj:=le_trans (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)
     have pay80:=paylo lo
     unfold uwR qDegree uDegree yDegree at pay80
     norm_num at pay80
     linarith only[ut,A0,n0,p9,p10,p11,p13,p15,p16,p17,tier,sf,second,i0,c,p,roof,j0,l0,Gb,G,wr,w3,gate.new6800000,gate.new6800004,wr10,pay80]
    ·unfold yDegree at lo cap
     unfold uwR qDegree uDegree yDegree at mid middle cut fit79 work79
     linarith only[n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,odd,c,s,cap,gate.crossFour73,tier,ut,A0,roof,j0,l0,Gb,G,wr,w3,work79]
   ·rcases extra with lo|⟨j,lo,cap,mid,middle,cut,fit79,work79⟩
    ·unfold yDegree at lo
     linarith only[A0,n0,p9,p11,p13,p15,p16,p17,sf,basic,second,b0,u0,dx,c,p,roof,Jd,Ln,g0,G,nn,lo,gate.new6800000,mv.sn,mv.ha,fit.range]
    ·unfold yDegree at lo cap
     unfold uwR qDegree uDegree yDegree at mid middle cut fit79 work79
     linarith only[A0,n0,p9,p11,p13,p15,p16,p17,b0,d0,u0,dx,c,p,roof,Ln,g0,G,nn,cap,cut,fit79,work79,gate.new6800000,mv.sn,mv.ha,fit.size,fit.range]
private theorem nearFit76{x:ℕ→ℚ}{z back:ℚ}(base:Core48 x z)(gate:StableGuard63 x z)
 (q:AuxNear76 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10)
   (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6)):Fits60 x z:=by
 have row:=base.row
 obtain⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=row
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
 obtain⟨b0,sm,jm,jle,jcap,pair,pay0,payF,payN,f80,w80⟩:=q
 constructor
 ·rcases pair with pair|pair<;>linarith only[n0,n3,p8,p9,p10,p11,p15,p17,b0,jle,gate.short41b,pair,payF,sm,f80]
 ·rcases pair with pair|pair<;>linarith only[n0,n1,p8,p9,p10,p11,p15,p17,b0,jle,gate.wr72,pair,payF,f80]
 ·rcases pair with pair|pair<;>linarith only[n3,p8,p9,p10,p11,p15,p17,b0,jle,gate.crossFour68,pair,pay0,payF,f80,sm]
 ·rcases pair with pair|pair<;>linarith only[n0,n1,p8,p9,p10,p11,p15,p17,b0,jle,gate.wr72,pair,payF,n3,gate.short41b,sm,f80]
 ·rcases pair with pair|pair<;>linarith only[n0,n1,p8,p9,p10,p11,p15,p17,b0,jle,gate.crossPlus73,pair,payF,f80,gate.wr72]
 ·rcases pair with pair|pair<;>linarith only[n3,p8,p9,p10,p11,p15,p17,b0,jle,gate.crossFour68,pair,pay0,payF,f80]
 ·rcases pair with pair|pair<;>linarith only[n3,p8,p9,p10,p11,p15,p17,b0,jle,gate.crossFour68,pair,pay0,payF,f80,sm]
 ·rcases pair with pair|pair<;>linarith only[n0,n3,p8,p9,p10,p11,p15,p17,b0,jle,gate.short41b,pair,payF,f80]
 ·rcases pair with pair|pair<;>linarith only[n0,p9,p10,p15,p17,b0,jle,gate.short41b,gate.crossFour68,gate.crossFour73,pair,payF,f80,p8,p11,gate.crossPlus73,sm]
 ·rcases pair with pair|pair<;>linarith only[n3,p9,p10,p15,p17,b0,jle,gate.short41b,pair,pay0,payF,f80,sm]
 ·have pm:x 6<=max (max 0 (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19)):=le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)
  rcases pair with pair|pair<;>linarith only[n0,n1,p8,p9,p10,p11,p15,p17,b0,jle,gate.wr72,pair,payF,pm,f80]
 ·left;rcases pair with pair|pair<;>linarith only[n0,p9,p10,p15,p17,b0,jle,gate.short41b,gate.crossFour68,gate.crossFour73,pair,payF,f80,p8,p11,gate.crossPlus73,sm]
private theorem nearMove76{x:ℕ→ℚ}{z ee db dt du ix sl back boost:ℚ}
 (gate:StableGuard63 x z)(mv:Move48 x z ee db dt du ix sl back)(bound:du<=db)(boost0:0<=boost)
 (q:AuxNear76 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10)
   (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6)):
   Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have row:=mv.core.row
 obtain⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=row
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
 obtain⟨b0,sm,jm,jle,jcap,pair,pay0,payF,payN,f80,w80⟩:=q
 have nn:0<=unit76 (x 1) (x 4) (x 5) (x 6) back:=le_max_left _ _
 refine⟨relaxSpan77 mv.dn mv.tn ?_,?_,?_,?_⟩
 ·rcases pair with pair|pair<;>linarith only[n0,p10,p15,p17,b0,jle,gate.short41b,gate.crossFour68,gate.crossFour73,pair,mv.un,mv.roof.low,mv.sn,mv.ht,mv.ha,mv.hm,pay0,payF,sm,f80]
 ·rcases pair with pair|pair<;>linarith only[n1,p8,p9,p10,p11,p15,p17,b0,jle,gate.short41b,pair,mv.dn,mv.tn,mv.un,pay0,payF,sm]
 ·intro _ _ _ _;left;rcases pair with pair|pair<;>linarith only[n1,n3,p8,p9,p10,p11,p15,p17,b0,jle,pair,mv.dn,mv.tn,mv.un,pay0,payN,f80,nn,sm,w80]
 ·intro j l g jn jt jo ln lm gn gm work
  have ww:0<=work76 (x 1) (x 4) (x 5) (x 6) db dt du ix back j:=le_max_left _ _
  constructor
  ·right;right;right;right;right;left;rcases pair with pair|pair<;>linarith only[n0,n1,n3,p8,p10,p11,p15,p17,b0,jle,pair,mv.roof.low,boost0,mv.sn,bound,mv.ha,pay0,payN,jn,ww,work,gm,gn,ln,gate.short41b,gate.crossFour68,sm,mv.dn,mv.un,mv.ht,w80]
  ·rcases pair with pair|pair<;>linarith only[n0,n3,p8,p9,p10,p11,p15,p17,b0,jle,gate.short41b,pair,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,payF,payN,jn,sm,f80,w80]
theorem uDeF{x:ℕ→ℚ}{z back heavy:ℚ}(base:Core48 x z)(geo:Geo74 x)(gate:StableGuard63 x z)
 (pr:shift76 x z 0 0 back 0 0 heavy):Fits60 x z:=by
 have b:=base.uii
 rcases pr with pr|pr
 case inr=>exact nearFit76 base gate pr
 rcases or_comm.mp pr with ⟨ri,le,w|w⟩|pr
 ·exact stf16 geo gate b ri le w
 ·exact stp16 geo gate b ri le w
 rcases pr with ⟨ri,le,⟨_,w⟩|⟨m,P,ne,lev,_,g,_,other⟩⟩|⟨ri,le,alt75⟩
 ·obtain⟨sel,joint,cr,xr,sr,mix,band,_,⟨prices,rich80⟩,_,rebate,jw,_,spduo,duo⟩:=w
  cases sel with
  | psi=>exact uDfe geo gate b ri le joint cr xr sr mix band prices rebate spduo duo
  | aux=>exact uDfd geo gate b ri le joint cr xr sr mix band prices rebate spduo duo
  | skip=>exact uDff geo gate b ri le joint cr xr sr mix band prices rebate jw spduo duo
 ·cases m with
  | even=>exact False.elim (ne rfl)
  | g =>
   have w:=(g rfl).2
   rcases lev with rfl|rfl|rfl|rfl|rfl|rfl|rfl
   ·obtain⟨sel,joint,cr,xr,sr,mix,band,_,⟨prices,rich80⟩,_,rebate,jw,_,spduo,duo⟩:=w
    cases sel with
    | psi=>exact uDfn geo gate b ri le joint cr xr sr mix band prices rebate jw spduo duo
    | aux=>exact uDfm geo gate b ri le joint cr xr sr mix band prices rebate spduo duo
    | skip=>exact uDfo geo gate b ri le joint cr xr sr mix band prices rebate jw spduo duo
   ·obtain⟨sel,joint,cr,xr,sr,mix,band,_,⟨prices,rich80⟩,_,rebate,jw,_,spduo,duo⟩:=w
    cases sel with
    | psi=>exact uDft geo gate b ri le joint cr xr sr mix band prices rebate jw spduo duo
    | aux=>exact uDfs geo gate b ri le joint cr xr sr mix band prices rebate spduo duo
    | skip=>exact uDfu geo gate b ri le joint cr xr sr mix band prices rebate jw spduo duo
   ·obtain⟨sel,joint,cr,xr,sr,mix,band,_,⟨prices,rich80⟩,_,rebate,jw,_,spduo,duo⟩:=w
    cases sel with
    | psi=>exact uDfb geo gate b ri le joint cr xr sr mix band prices rebate jw spduo duo
    | aux=>exact uDfa geo gate b ri le joint cr xr sr mix band prices rebate spduo duo
    | skip=>exact uDfc geo gate b ri le joint cr xr sr mix band prices rebate jw spduo duo
   ·obtain⟨sel,joint,cr,xr,sr,mix,band,_,⟨prices,rich80⟩,_,rebate,jw,_,spduo,duo⟩:=w
    cases sel with
    | psi=>exact uDfk geo gate b ri le joint cr xr sr mix band prices rebate spduo duo
    | aux=>exact uDfj geo gate b ri le joint cr xr sr mix band prices rebate spduo duo
    | skip=>exact uDfl geo gate b ri le joint cr xr sr mix band prices rebate jw spduo duo
   ·obtain⟨sel,joint,cr,xr,sr,mix,band,_,⟨prices,rich80⟩,_,rebate,jw,_,spduo,duo⟩:=w
    cases sel with
    | psi=>exact uDfq geo gate b ri le joint cr xr sr mix band prices rebate spduo duo
    | aux=>exact uDfp geo gate b ri le joint cr xr sr mix band prices rebate spduo duo
    | skip=>exact uDfr geo gate b ri le joint cr xr sr mix band prices rebate jw spduo duo
   ·obtain⟨sel,joint,cr,xr,sr,mix,band,_,⟨prices,rich80⟩,_,rebate,jw,_,spduo,duo⟩:=w
    cases sel with
    | psi=>exact uDfY geo gate b ri le joint cr xr sr mix band prices rebate spduo duo
    | aux=>exact uDfX geo gate b ri le joint cr xr sr mix band prices rebate spduo duo
    | skip=>exact uDfZ geo gate b ri le joint cr xr sr mix band prices rebate spduo duo
   ·obtain⟨sel,joint,cr,xr,sr,mix,band,_,⟨prices,rich80⟩,_,rebate,jw,_,spduo,duo⟩:=w
    cases sel with
    | psi=>exact uDfh geo gate b ri le joint cr xr sr mix band prices rebate jw spduo duo
    | aux=>exact uDfg geo gate b ri le joint cr xr sr mix band prices rebate spduo duo
    | skip=>exact uDfi geo gate b ri le joint cr xr sr mix band prices rebate jw spduo duo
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
theorem uDdD{x:ℕ→ℚ}{z ee db dt du ix sl back boost heavy:ℚ}
 (geo:Geo74 x)(gate:StableGuard63 x z)(fit:Fits60 x z)(low:x 4+x 5<=20272)(crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<284690000000)(mv:Move48 x z ee db dt du ix sl back)(bound:du<=db)
  (boost0:0<=boost)(boostT:boost<=50*dt)
 (hHeavy:0<=heavy)(pr:shift76 x z db (2*dt+du) back dt boost heavy):
   Price80 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost heavy:=by
 rcases pr with pr|pr
 case inr=>exact Price72.to80 hHeavy <| nearMove76 gate mv bound boost0 pr
 rcases or_comm.mp pr with ⟨ri,le,w|w⟩|pr
 ·exact Price72.to80 hHeavy <| movf16 geo gate fit mv bound boost0 boostT ri le w
 ·exact Price72.to80 hHeavy <| movp16 geo gate fit mv bound boost0 boostT ri le w
 rcases pr with ⟨ri,le,⟨_,w⟩|⟨m,P,ne,lev,_,g,_,other⟩⟩|⟨ri,le,alt75⟩
 ·obtain⟨sel,joint,cr,xr,sr,mix,band,_,⟨prices,rich80⟩,_,rebate,jw,_,spduo,duo⟩:=w
  cases sel with
  | psi=>exact Price72.to80 hHeavy <| uCYR geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate spduo duo
  | aux=>exact Price72.to80 hHeavy <| uCYQ geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate spduo duo
  | skip=>exact Price72.to80 hHeavy <| uCYS geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate spduo duo
 ·cases m with
  | even=>exact False.elim (ne rfl)
  | g =>
   have w:=(g rfl).2
   rcases lev with rfl|rfl|rfl|rfl|rfl|rfl|rfl
   ·obtain⟨sel,joint,cr,xr,sr,mix,band,_,⟨prices,rich80⟩,_,rebate,jw,⟨_,cut326⟩,spduo,duo⟩:=w
    cases sel with
    | psi=>exact uCYa geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band (cut326 rfl) hHeavy prices rich80 rebate jw spduo duo
    | aux=>exact Price72.to80 hHeavy <| uCYZ geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate spduo duo
    | skip=>exact Price72.to80 hHeavy <| uCYb geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate jw spduo duo
   ·obtain⟨sel,joint,cr,xr,sr,mix,band,_,⟨prices,rich80⟩,_,rebate,jw,_,spduo,duo⟩:=w
    cases sel with
    | psi=>exact uCYg geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band hHeavy prices rich80 rebate jw spduo duo
    | aux=>exact Price72.to80 hHeavy <| uCYf geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate spduo duo
    | skip=>exact Price72.to80 hHeavy <| uCYh geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate jw spduo duo
   ·obtain⟨sel,joint,cr,xr,sr,mix,band,_,⟨prices,rich80⟩,_,rebate,jw,_,spduo,duo⟩:=w
    cases sel with
    | psi=>exact uCYO geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band hHeavy prices rich80 rebate jw spduo duo
    | aux=>exact Price72.to80 hHeavy <| uCYN geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate spduo duo
    | skip=>exact Price72.to80 hHeavy <| uCYP geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate jw spduo duo
   ·obtain⟨sel,joint,cr,xr,sr,mix,band,_,⟨prices,rich80⟩,_,rebate,jw,_,spduo,duo⟩:=w
    cases sel with
    | psi=>exact uCYX geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band hHeavy prices rich80 rebate jw spduo duo
    | aux=>exact Price72.to80 hHeavy <| uCYW geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate spduo duo
    | skip=>exact Price72.to80 hHeavy <| uCYY geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate jw spduo duo
   ·obtain⟨sel,joint,cr,xr,sr,mix,band,_,⟨prices,rich80⟩,_,rebate,jw,_,spduo,duo⟩:=w
    cases sel with
    | psi=>exact Price72.to80 hHeavy <| uCYd geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate jw spduo duo
    | aux=>exact Price72.to80 hHeavy <| uCYc geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate spduo duo
    | skip=>exact Price72.to80 hHeavy <| uCYe geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate jw spduo duo
   ·obtain⟨sel,joint,cr,xr,sr,mix,band,_,⟨prices,rich80⟩,_,rebate,jw,_,spduo,duo⟩:=w
    cases sel with
    | psi=>exact Price72.to80 hHeavy <| uCYL geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate jw spduo duo
    | aux=>exact Price72.to80 hHeavy <| uCYK geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate spduo duo
    | skip=>exact Price72.to80 hHeavy <| uCYM geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate jw spduo duo
   ·obtain⟨sel,joint,cr,xr,sr,mix,band,_,⟨prices,rich80⟩,_,rebate,jw,_,spduo,duo⟩:=w
    cases sel with
    | psi=>exact Price72.to80 hHeavy <| uCYU geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate jw spduo duo
    | aux=>exact Price72.to80 hHeavy <| uCYT geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate spduo duo
    | skip=>exact Price72.to80 hHeavy <| uCYV geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate spduo duo
  | a =>
   have w:=other (by decide)
   rcases lev with rfl|rfl|rfl|rfl|rfl|rfl|rfl
   ·exact Price72.to80 hHeavy <| mova32 geo gate fit mv bound boost0 boostT ri le w
   ·exact mova64 geo gate fit mv bound boost0 boostT ri le hHeavy w
   ·exact Price72.to80 hHeavy <| uCXq geo gate fit mv bound boost0 boostT ri le w
   ·exact Price72.to80 hHeavy <| uCXs geo gate fit mv bound boost0 boostT ri le w
   ·exact Price72.to80 hHeavy <| uCXt geo gate fit mv bound boost0 boostT ri le w
   ·exact Price72.to80 hHeavy <| uCXp geo gate fit mv bound boost0 boostT ri le w
   ·exact Price72.to80 hHeavy <| uCXr geo gate fit mv bound boost0 boostT ri le w
  | p =>
   have w:=other (by decide)
   rcases lev with rfl|rfl|rfl|rfl|rfl|rfl|rfl
   ·exact Price72.to80 hHeavy <| movp32 geo gate fit mv bound boost0 boostT ri le w
   ·exact movp64 geo gate fit mv bound boost0 boostT ri le hHeavy w
   ·exact uCYt geo gate fit mv bound boost0 boostT ri le hHeavy w
   ·exact Price72.to80 hHeavy <| uCYv geo gate fit mv bound boost0 boostT ri le w
   ·exact Price72.to80 hHeavy <| uCYw geo gate fit mv bound boost0 boostT ri le w
   ·exact Price72.to80 hHeavy <| uCYs geo gate fit mv bound boost0 boostT ri le w
   ·exact Price72.to80 hHeavy <| uCYu geo gate fit mv bound boost0 boostT ri le w
  | f =>
   have w:=other (by decide)
   rcases lev with rfl|rfl|rfl|rfl|rfl|rfl|rfl
   ·exact Price72.to80 hHeavy <| movf32 geo gate fit mv bound boost0 boostT ri le w
   ·exact Price72.to80 hHeavy <| movf64 geo gate fit mv bound boost0 boostT ri le w
   ·exact Price72.to80 hHeavy <| uCYG geo gate fit mv bound boost0 boostT ri le w
   ·exact Price72.to80 hHeavy <| uCYI geo gate fit mv bound boost0 boostT ri le w
   ·exact Price72.to80 hHeavy <| uCYJ geo gate fit mv bound boost0 boostT ri le w
   ·exact Price72.to80 hHeavy <| uCYF geo gate fit mv bound boost0 boostT ri le w
   ·exact Price72.to80 hHeavy <| uCYH geo gate fit mv bound boost0 boostT ri le w
 ·rcases alt75 with rr|⟨P,lev,⟨_,aux⟩,w⟩
  ·exact Price72.to80 hHeavy <| nearPrice75 gate fit mv bound boost0 rr
  rcases lev with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  ·exact Price72.to80 hHeavy <| uCYC geo gate fit mv bound boost0 boostT ri le w
  ·exact Price72.to80 hHeavy <| uCYE geo gate fit mv bound boost0 boostT ri le aux w
  ·exact Price72.to80 hHeavy <| uCX9 geo gate fit mv bound boost0 boostT ri le aux w
  ·exact Price72.to80 hHeavy <| uCYB geo gate fit mv bound boost0 boostT ri le w
  ·exact Price72.to80 hHeavy <| uCYD geo gate fit mv bound boost0 boostT ri le w
  ·exact Price72.to80 hHeavy <| uCX8 geo gate fit mv bound boost0 boostT ri le w
  ·exact Price72.to80 hHeavy <| uCYA geo gate fit mv bound boost0 boostT ri le w
variable {x:ℕ→ℚ}{z back:ℚ}
theorem uBXe{P:ℤ}(hp:128<=P)(level:uwV P)(geo74:Geo74 x)(gate:StableGuard63 x z)(b:Plain53 x z)(ri:ufj x)(le:lossE x)
  (ep73:P=128){heavy:ℚ}(w:uiR .f P 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23) heavy):FitsBare69 x z:=by
 subst P
 exact(stf128 geo74 gate b ri le w).uBPO b.n3
end ProximityPrize.SubmissionBinaryLower.ucl
