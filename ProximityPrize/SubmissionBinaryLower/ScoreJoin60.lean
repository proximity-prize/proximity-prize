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
private theorem nearFit75 {x:ℕ->ℚ} {z back:ℚ} (base:Core48 x z) (gate:StableGuard63 x z)
 (rl:uo1 x) (riii:upy x) (q:ReserveRows75 x z 0 0 back):Fits60 x z:=by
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
 obtain ⟨top,tier,ca,sf,sp,wo,ex⟩:=q
 unfold uwR qDegree uDegree yDegree at tier sf
 unfold yDegree at top
 unfold upy qDegree uDegree yDegree at riii
 unfold uo1 qDegree uDegree yDegree at rl
 unfold uwR qDegree uDegree yDegree at ca sp wo
 norm_num at tier sf
 have b0:0<=(0:ℚ):=le_rfl
 have d0:=b0
 rcases disj with cc|⟨c,p,bb⟩
 .constructor
  .rcases ex with ⟨lo,_,cu,cw⟩|⟨j,lo,cap,mid,middle,cu,cw⟩
   .unfold yDegree at lo
    unfold uwR qDegree uDegree yDegree at cu cw
    linarith only[n0,n3,p9,p10,p11,p13,p15,p16,p17,odd,cc,gate.crossFour73,top,gate.cross3,b0,d0,tier,n1,p8,p12,p14,s,sf,gate.short41b,gate.short63,gate.wr72,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.nqFour76,gate.cross22,gate.crossEven73,gate.crossEven73x77,gate.crossRear9,gate.crossPlus73,gate.shortK9,gate.ex78x0,gate.ex78x1,gate.ex78x2,gate.ex78x3,gate.ex78x4,gate.ex78x5,gate.ex78x6,gate.ex78x7,gate.ex78x8,gate.ex78x9,gate.ex78x10,gate.ex78x11,gate.ex78x12,gate.ex78x13,gate.ex78x14,gate.ex78x15,gate.ex78x16,gate.ex78x17,gate.ex78x18,riii,rl,ca,sp,wo,lo,cu,cw]
   .unfold yDegree at lo cap
    unfold uwR qDegree uDegree yDegree at cu cw mid middle
    linarith only[n0,n3,p9,p10,p11,p13,p15,p16,p17,odd,cc,gate.crossFour73,top,gate.cross3,b0,d0,tier,n1,p8,p12,p14,s,sf,gate.short41b,gate.short63,gate.wr72,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.nqFour76,gate.cross22,gate.crossEven73,gate.crossEven73x77,gate.crossRear9,gate.crossPlus73,gate.shortK9,gate.ex78x0,gate.ex78x1,gate.ex78x2,gate.ex78x3,gate.ex78x4,gate.ex78x5,gate.ex78x6,gate.ex78x7,gate.ex78x8,gate.ex78x9,gate.ex78x10,gate.ex78x11,gate.ex78x12,gate.ex78x13,gate.ex78x14,gate.ex78x15,gate.ex78x16,gate.ex78x17,gate.ex78x18,riii,rl,ca,sp,wo,lo,cap,cu,cw,mid,middle]
  .linarith only[n0,n1,p9,p10,p11,p13,p15,p16,p17,top,sf,cc,gate.short41b,gate.cross3]
  .linarith only[n0,n1,n3,p8,p9,p10,p11,p13,p15,p16,top,cc,gate.crossEven73,sf]
  .linarith only[tier,gate.cross3,top,p13,odd,p11,gate.short41b,p17,cc,p10,n0,p16,p9,sf,p15,n1,n3,p8,p12,p14,s,gate.short63,gate.wr72,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.nqFour76,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossEven73x77,gate.crossRear9,gate.crossPlus73,gate.shortK9,gate.ex78x0,gate.ex78x1,gate.ex78x2,gate.ex78x3,gate.ex78x4,gate.ex78x5,gate.ex78x6,gate.ex78x7,gate.ex78x8,gate.ex78x9,gate.ex78x10,gate.ex78x11,gate.ex78x12,gate.ex78x13,gate.ex78x14,gate.ex78x15,gate.ex78x16,gate.ex78x17,gate.ex78x18,riii,rl,ca,sp,wo]
  .linarith only[n0,n1,p9,p10,p11,p13,p15,p16,p17,top,cc,gate.cross3,gate.crossFour73,sf]
  .linarith only[n0,n1,n3,p9,p10,p11,p13,p15,p16,p17,top,cc,gate.crossEven73,sf]
  .linarith only[n0,n3,p9,p10,p11,p13,p15,p16,p17,top,cc,gate.cross3,gate.crossEven73,sf]
  .rcases ex with ⟨lo,_,cu,cw⟩|⟨j,lo,cap,mid,middle,cu,cw⟩
   .unfold yDegree at lo
    unfold uwR qDegree uDegree yDegree at cu cw
    linarith only[n0,p9,p10,p11,p13,p15,p16,p17,odd,cc,gate.crossFour68,gate.crossPlus73,top,gate.cross15,b0,d0,tier,n1,n3,p8,p12,p14,s,sf,gate.short41b,gate.short63,gate.wr72,gate.cross3,gate.cross13,gate.cross18,gate.nqFour76,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossEven73x77,gate.crossRear9,gate.shortK9,gate.ex78x0,gate.ex78x1,gate.ex78x2,gate.ex78x3,gate.ex78x4,gate.ex78x5,gate.ex78x6,gate.ex78x7,gate.ex78x8,gate.ex78x9,gate.ex78x10,gate.ex78x11,gate.ex78x12,gate.ex78x13,gate.ex78x14,gate.ex78x15,gate.ex78x16,gate.ex78x17,gate.ex78x18,riii,rl,ca,sp,wo,lo,cu,cw]
   .unfold yDegree at lo cap
    unfold uwR qDegree uDegree yDegree at cu cw mid middle
    linarith only[n0,p9,p10,p11,p13,p15,p16,p17,odd,cc,gate.crossFour68,gate.crossPlus73,top,gate.cross15,b0,d0,tier,n1,n3,p8,p12,p14,s,sf,gate.short41b,gate.short63,gate.wr72,gate.cross3,gate.cross13,gate.cross18,gate.nqFour76,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossEven73x77,gate.crossRear9,gate.shortK9,gate.ex78x0,gate.ex78x1,gate.ex78x2,gate.ex78x3,gate.ex78x4,gate.ex78x5,gate.ex78x6,gate.ex78x7,gate.ex78x8,gate.ex78x9,gate.ex78x10,gate.ex78x11,gate.ex78x12,gate.ex78x13,gate.ex78x14,gate.ex78x15,gate.ex78x16,gate.ex78x17,gate.ex78x18,riii,rl,ca,sp,wo,lo,cap,cu,cw,mid,middle]
  .linarith only[n0,n1,p9,p10,p11,p13,p15,p16,p17,odd,riii,cc,top,gate.crossEven73,b0,d0,tier]
  .linarith only[n0,n3,p9,p10,p11,p13,p15,p16,p17,odd,cc,gate.crossFour68,top,gate.cross3,b0,d0,tier]
  .have pm:0<=max (max 0 (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19)):=le_trans (le_max_left _ _) (le_max_left _ _)
   linarith only[n0,n1,p9,p10,p11,p13,p15,p16,p17,odd,cc,gate.crossPlus73,top,gate.wr72,b0,d0,tier,pm,n3,p8,p12,p14,s,sf,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.nqFour76,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossEven73x77,gate.crossRear9,gate.shortK9,gate.ex78x0,gate.ex78x1,gate.ex78x2,gate.ex78x3,gate.ex78x4,gate.ex78x5,gate.ex78x6,gate.ex78x7,gate.ex78x8,gate.ex78x9,gate.ex78x10,gate.ex78x11,gate.ex78x12,gate.ex78x13,gate.ex78x14,gate.ex78x15,gate.ex78x16,gate.ex78x17,gate.ex78x18,riii,rl,ca,sp,wo]
  .left;linarith only[p16,p10,n0,top,n3,odd,p11,n1,p15,p17,cc,sf,gate.cross3,p9,p13]
 .unfold terminalSmall.umR at c
  unfold terminalSmall.utU at p
  constructor
  .rcases ex with ⟨lo,_,cu,cw⟩|⟨j,lo,cap,mid,middle,cu,cw⟩
   .unfold yDegree at lo
    unfold uwR qDegree uDegree yDegree at cu cw
    linarith only[n0,n3,p9,p10,p11,p13,p15,p16,p17,gate.crossFour73,top,gate.cross3,c,p,bb,b0,d0,tier,n1,p8,p12,p14,odd,s,sf,gate.short41b,gate.short63,gate.wr72,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.nqFour76,gate.cross22,gate.crossEven73,gate.crossEven73x77,gate.crossRear9,gate.crossPlus73,gate.shortK9,gate.ex78x0,gate.ex78x1,gate.ex78x2,gate.ex78x3,gate.ex78x4,gate.ex78x5,gate.ex78x6,gate.ex78x7,gate.ex78x8,gate.ex78x9,gate.ex78x10,gate.ex78x11,gate.ex78x12,gate.ex78x13,gate.ex78x14,gate.ex78x15,gate.ex78x16,gate.ex78x17,gate.ex78x18,riii,rl,ca,sp,wo,lo,cu,cw]
   .unfold yDegree at lo cap
    unfold uwR qDegree uDegree yDegree at cu cw mid middle
    linarith only[n0,n3,p9,p10,p11,p13,p15,p16,p17,gate.crossFour73,top,gate.cross3,c,p,bb,b0,d0,tier,n1,p8,p12,p14,odd,s,sf,gate.short41b,gate.short63,gate.wr72,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.nqFour76,gate.cross22,gate.crossEven73,gate.crossEven73x77,gate.crossRear9,gate.crossPlus73,gate.shortK9,gate.ex78x0,gate.ex78x1,gate.ex78x2,gate.ex78x3,gate.ex78x4,gate.ex78x5,gate.ex78x6,gate.ex78x7,gate.ex78x8,gate.ex78x9,gate.ex78x10,gate.ex78x11,gate.ex78x12,gate.ex78x13,gate.ex78x14,gate.ex78x15,gate.ex78x16,gate.ex78x17,gate.ex78x18,riii,rl,ca,sp,wo,lo,cap,cu,cw,mid,middle]
  .linarith only[c,p15,p12,p9,gate.cross3,p14,p11,p16,top,n1,gate.short41b,p10,p13,n0,bb,sf]
  .linarith only[n0,n1,n3,p9,p10,p11,p15,p16,p17,top,c,p,bb,gate.crossEven73,sf]
  .linarith only[bb,p15,tier,n0,p11,p10,p13,top,gate.short41b,sf,p12,p9,p14,p16,gate.cross3,c,n1,n3,p8,p17,odd,s,gate.short63,gate.wr72,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.nqFour76,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossEven73x77,gate.crossRear9,gate.crossPlus73,gate.shortK9,gate.ex78x0,gate.ex78x1,gate.ex78x2,gate.ex78x3,gate.ex78x4,gate.ex78x5,gate.ex78x6,gate.ex78x7,gate.ex78x8,gate.ex78x9,gate.ex78x10,gate.ex78x11,gate.ex78x12,gate.ex78x13,gate.ex78x14,gate.ex78x15,gate.ex78x16,gate.ex78x17,gate.ex78x18,riii,rl,ca,sp,wo]
  .linarith only[n0,n1,p9,p10,p11,p15,p16,p17,top,c,p,bb,gate.cross3,gate.crossFour73,sf]
  .linarith only[n0,n1,n3,p8,p9,p11,p16,p17,top,c,p,bb,gate.crossEven73,sf]
  .linarith only[n0,n3,p8,p9,p11,p16,p17,top,c,p,bb,gate.cross3,gate.crossEven73,sf]
  .rcases ex with ⟨lo,_,cu,cw⟩|⟨j,lo,cap,mid,middle,cu,cw⟩
   .unfold yDegree at lo
    unfold uwR qDegree uDegree yDegree at cu cw
    linarith only[n0,p9,p10,p11,p13,p15,p16,p17,gate.crossFour68,gate.crossPlus73,top,gate.cross15,c,p,bb,b0,d0,tier,n1,n3,p8,p12,p14,odd,s,sf,gate.short41b,gate.short63,gate.wr72,gate.cross3,gate.cross13,gate.cross18,gate.nqFour76,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossEven73x77,gate.crossRear9,gate.shortK9,gate.ex78x0,gate.ex78x1,gate.ex78x2,gate.ex78x3,gate.ex78x4,gate.ex78x5,gate.ex78x6,gate.ex78x7,gate.ex78x8,gate.ex78x9,gate.ex78x10,gate.ex78x11,gate.ex78x12,gate.ex78x13,gate.ex78x14,gate.ex78x15,gate.ex78x16,gate.ex78x17,gate.ex78x18,riii,rl,ca,sp,wo,lo,cu,cw]
   .unfold yDegree at lo cap
    unfold uwR qDegree uDegree yDegree at cu cw mid middle
    linarith only[n0,p9,p10,p11,p13,p15,p16,p17,gate.crossFour68,gate.crossPlus73,top,gate.cross15,c,p,bb,b0,d0,tier,n1,n3,p8,p12,p14,odd,s,sf,gate.short41b,gate.short63,gate.wr72,gate.cross3,gate.cross13,gate.cross18,gate.nqFour76,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossEven73x77,gate.crossRear9,gate.shortK9,gate.ex78x0,gate.ex78x1,gate.ex78x2,gate.ex78x3,gate.ex78x4,gate.ex78x5,gate.ex78x6,gate.ex78x7,gate.ex78x8,gate.ex78x9,gate.ex78x10,gate.ex78x11,gate.ex78x12,gate.ex78x13,gate.ex78x14,gate.ex78x15,gate.ex78x16,gate.ex78x17,gate.ex78x18,riii,rl,ca,sp,wo,lo,cap,cu,cw,mid,middle]
  .linarith only[n0,n1,p9,p10,p11,p13,p15,p16,p17,riii,top,gate.crossEven73,c,p,bb,b0,d0,tier]
  .linarith only[n0,n3,p9,p10,p12,p13,p15,p16,p17,gate.crossFour68,top,gate.cross3,c,p,bb,b0,d0,tier]
  .have pm:0<=max (max 0 (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19)):=le_trans (le_max_left _ _) (le_max_left _ _)
   linarith only[n0,n1,p9,p10,p11,p13,p15,p16,p17,gate.crossPlus73,top,gate.wr72,c,p,bb,b0,d0,tier,pm,n3,p8,p12,p14,odd,s,sf,gate.short41b,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.nqFour76,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossEven73x77,gate.crossRear9,gate.shortK9,gate.ex78x0,gate.ex78x1,gate.ex78x2,gate.ex78x3,gate.ex78x4,gate.ex78x5,gate.ex78x6,gate.ex78x7,gate.ex78x8,gate.ex78x9,gate.ex78x10,gate.ex78x11,gate.ex78x12,gate.ex78x13,gate.ex78x14,gate.ex78x15,gate.ex78x16,gate.ex78x17,gate.ex78x18,riii,rl,ca,sp,wo]
  .left;linarith only[p9,n0,p16,n1,gate.cross3,p13,sf,top,p11,c,p17,p14,n3,p12,bb]
private theorem nearPrice75 {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ}
 (riii:upy x) (rl:uo1 x) (gate:StableGuard63 x z) (fit:Fits60 x z) (mv:Move48 x z ee db dt du ix sl back) (ut:du<=db)
 (A0:0<=boost) (q:ReserveRows75 x z db dt back):
 Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 have coreCor:=mv.core.cor
 unfold url qDegree uDegree yDegree at coreCor
 unfold upy qDegree uDegree yDegree at riii
 unfold uo1 qDegree uDegree yDegree at rl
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
 obtain ⟨top,tier,care,sf,spanRow,workRow,extra⟩:=q
 unfold uwR qDegree uDegree yDegree at tier care sf spanRow workRow
 unfold yDegree at top
 norm_num at tier care sf spanRow workRow
 have b0:=mv.dn
 have d0:=mv.tn
 have u0:=mv.un
 have i0:=mv.roof.low
 have dx:x 9+2*ix+2<=x 1:=by linarith only[mv.hb,mv.sn]
 rcases disj with roof|⟨c,p,roof⟩
 .refine ⟨relaxSpan77 mv.tn ?_,?_,?_,?_⟩
  .rcases extra with ⟨lo,_,cut,_⟩|⟨j,lo,cap,mid,middle,cut,_⟩
   .unfold yDegree at lo
    unfold uwR qDegree uDegree yDegree at cut
    linarith only[gate.cross3,p15,p8,n0,lo,odd,p13,tier,p16,p9,cut,p10,n3,p11,n1,b0,roof,gate.short41b,p12,p14,p17,s,top,sf,gate.short63,gate.wr72,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.nqFour76,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossEven73x77,gate.crossRear9,gate.crossPlus73,gate.shortK9,gate.ex78x0,gate.ex78x1,gate.ex78x2,gate.ex78x3,gate.ex78x4,gate.ex78x5,gate.ex78x6,gate.ex78x7,gate.ex78x8,gate.ex78x9,gate.ex78x10,gate.ex78x11,gate.ex78x12,gate.ex78x13,gate.ex78x14,gate.ex78x15,gate.ex78x16,gate.ex78x17,gate.ex78x18,spanRow,care,workRow,i0,dx,A0,d0,u0,mv.ha,mv.sn,ut]
   .unfold yDegree at lo cap
    unfold uwR qDegree uDegree yDegree at cut mid middle
    linarith only[gate.nqFour76,p9,sf,roof,p11,n3,cap,p8,n1,top,odd,p16,p13,b0,tier,n0,p15,p10,cut,p12,p14,p17,s,gate.short41b,gate.short63,gate.wr72,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossEven73x77,gate.crossRear9,gate.crossPlus73,gate.shortK9,gate.ex78x0,gate.ex78x1,gate.ex78x2,gate.ex78x3,gate.ex78x4,gate.ex78x5,gate.ex78x6,gate.ex78x7,gate.ex78x8,gate.ex78x9,gate.ex78x10,gate.ex78x11,gate.ex78x12,gate.ex78x13,gate.ex78x14,gate.ex78x15,gate.ex78x16,gate.ex78x17,gate.ex78x18,spanRow,care,workRow,i0,dx,A0,d0,u0,mv.ha,mv.sn,ut,lo,mid,middle]
  .linarith only[n1,n3,p9,p10,p11,p13,p15,p16,p17,odd,roof,i0,gate.crossFour68,top,gate.cross3,b0,d0,tier]
  .intro db0 dt0 du0 ix0
   left
   have nn:0<=unit76 (x 1) (x 4) (x 5) (x 6) back:=le_max_left _ _
   have ur:-2850191360+10240*x 1+3328*back-183040*x 4-129184*x 5-26050*x 6<=unit76 (x 1) (x 4) (x 5) (x 6) back:=le_max_right _ _
   rcases extra with ⟨lo,reserve,cu,cut⟩|⟨j,lo,cap,mid,middle,cu,cut⟩
   .unfold yDegree at lo
    unfold uwR qDegree uDegree yDegree at cu cut reserve
    linarith only[p13,riii,p16,coreCor,p10,p11,p15,p17,p9,n1,n0,b0,d0,i0,roof,ur,lo,gate.cross3,fit.high,reserve]
   .unfold yDegree at lo cap
    unfold uwR qDegree uDegree yDegree at cu cut mid middle
    linarith only[p15,p9,n0,sf,p16,p11,p13,gate.nqFour76,p10,n3,roof,i0,p17,top,b0,care,odd,ur,cap,middle,n1,p8,p12,p14,s,tier,spanRow,workRow,dx,A0,d0,u0,mv.ha,mv.sn,ut,nn,riii,rl,fit.low,fit.area,fit.range,fit.gap,gate.short41b,gate.short63,gate.wr72,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossEven73x77,gate.crossRear9,gate.crossPlus73,gate.shortK9,gate.ex78x0,gate.ex78x1,gate.ex78x2,gate.ex78x3,gate.ex78x4,gate.ex78x5,gate.ex78x6,gate.ex78x7,gate.ex78x8,gate.ex78x9,gate.ex78x10,gate.ex78x11,gate.ex78x12,gate.ex78x13,gate.ex78x14,gate.ex78x15,gate.ex78x16,gate.ex78x17,gate.ex78x18,cut,lo,mid,db0,dt0,du0,ix0]
  .intro jj ll gg j0 Jd Jm l0 Ln g0 Gb G
   have wr:=work76_right (x 1) (x 4) (x 5) (x 6) db dt du ix back jj
   have wR19:=work19_right (x 1) (x 4) (x 5) (x 6) db dt du ix back jj
   have wR14:=work14_right (x 1) (x 4) (x 5) (x 6) db dt du ix back jj
   have wR27:=work27_right (x 1) (x 4) (x 5) (x 6) db dt du ix back jj
   have nn:0<=work76 (x 1) (x 4) (x 5) (x 6) db dt du ix back jj:=le_max_left _ _
   constructor
   .by_contra! fail
    obtain ⟨w0,w1,w2,w3,w4,w5,w6,w7,w8,w9,w10,w11⟩:=fail
    rcases extra with ⟨lo,reserve,cu,cut⟩|⟨j,lo,cap,mid,middle,cu,cut⟩
    .unfold yDegree at lo
     unfold uwR qDegree uDegree yDegree at cu cut reserve
     linarith only[p9,n0,p11,n3,p14,wR19,p13,p15,p16,G,l0,Gb,j0,lo,roof,i0,u0,p10,A0,ut,w3,tier,p17,gate.ex78x12,mv.bn,reserve]
    .unfold yDegree at lo cap
     unfold uwR qDegree uDegree yDegree at cu cut mid middle
     linarith only[ut,A0,n0,n3,p8,p9,p10,p11,p13,p15,p16,p17,odd,tier,workRow,d0,u0,roof,j0,Ln,G,wr,w3,gate.cross3,lo,cap,cut,n1,p12,p14,s,top,sf,spanRow,care,i0,dx,b0,mv.ha,mv.sn,nn,riii,rl,fit.low,fit.area,fit.range,fit.gap,gate.short41b,gate.short63,gate.wr72,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.nqFour76,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossEven73x77,gate.crossRear9,gate.crossPlus73,gate.shortK9,gate.ex78x0,gate.ex78x1,gate.ex78x2,gate.ex78x3,gate.ex78x4,gate.ex78x5,gate.ex78x6,gate.ex78x7,gate.ex78x8,gate.ex78x9,gate.ex78x10,gate.ex78x11,gate.ex78x12,gate.ex78x13,gate.ex78x14,gate.ex78x15,gate.ex78x16,gate.ex78x17,gate.ex78x18,mid,middle,wR19,wR14,wR27,Jd,Jm,l0,g0,Gb,w0,w1,w2,w4,w5,w6,w7,w8,w9,w10,w11]
   .rcases extra with ⟨lo,_,cu,cut⟩|⟨j,lo,cap,mid,middle,cu,cut⟩
    .unfold yDegree at lo
     unfold uwR qDegree uDegree yDegree at cu cut
     linarith only[nn,n0,n3,p9,p10,p11,p13,p15,p16,p17,odd,roof,i0,gate.crossFour73,top,gate.cross3,b0,d0,u0,g0,A0,Ln,G,tier,care,n1,p8,p12,p14,s,sf,spanRow,workRow,dx,mv.ha,mv.sn,ut,riii,rl,fit.low,fit.area,fit.range,fit.gap,gate.short41b,gate.short63,gate.wr72,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.nqFour76,gate.cross22,gate.crossEven73,gate.crossEven73x77,gate.crossRear9,gate.crossPlus73,gate.shortK9,gate.ex78x0,gate.ex78x1,gate.ex78x2,gate.ex78x3,gate.ex78x4,gate.ex78x5,gate.ex78x6,gate.ex78x7,gate.ex78x8,gate.ex78x9,gate.ex78x10,gate.ex78x11,gate.ex78x12,gate.ex78x13,gate.ex78x14,gate.ex78x15,gate.ex78x16,gate.ex78x17,gate.ex78x18,wr,wR19,wR14,wR27,j0,Jd,Jm,l0,Gb,mv.si,mv.ht,mv.hb,mv.hm,mv.bn,mv.core.short39,mv.core.tight42,coreCor,fit.width,fit.high,fit.size,fit.den,fit.volume,gate.highPeak72,cu,lo,cut]
    .unfold yDegree at lo cap
     unfold uwR qDegree uDegree yDegree at cu cut mid middle
     linarith only[nn,n0,n3,p9,p10,p11,p13,p15,p16,p17,odd,roof,i0,gate.crossFour73,top,gate.cross3,b0,d0,u0,g0,A0,Ln,G,tier,care,n1,p8,p12,p14,s,sf,spanRow,workRow,dx,mv.ha,mv.sn,ut,riii,rl,fit.low,fit.area,fit.range,fit.gap,gate.short41b,gate.short63,gate.wr72,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.nqFour76,gate.cross22,gate.crossEven73,gate.crossEven73x77,gate.crossRear9,gate.crossPlus73,gate.shortK9,gate.ex78x0,gate.ex78x1,gate.ex78x2,gate.ex78x3,gate.ex78x4,gate.ex78x5,gate.ex78x6,gate.ex78x7,gate.ex78x8,gate.ex78x9,gate.ex78x10,gate.ex78x11,gate.ex78x12,gate.ex78x13,gate.ex78x14,gate.ex78x15,gate.ex78x16,gate.ex78x17,gate.ex78x18,wr,wR19,wR14,wR27,j0,Jd,Jm,l0,Gb,mv.si,mv.ht,mv.hb,mv.hm,mv.bn,mv.core.short39,mv.core.tight42,coreCor,fit.width,fit.high,fit.size,fit.den,fit.volume,gate.highPeak72,cu,lo,cut,mid,middle,cap]
 .unfold terminalSmall.umR at c
  unfold terminalSmall.utU at p
  refine ⟨relaxSpan77 mv.tn ?_,?_,?_,?_⟩
  .rcases extra with ⟨lo,_,cut,_⟩|⟨j,lo,cap,mid,middle,cut,_⟩
   .unfold yDegree at lo
    unfold uwR qDegree uDegree yDegree at cut
    linarith only[p14,mv.sn,n1,gate.cross3,p12,n3,tier,lo,n0,cut,p9,mv.ha,p8,roof,p16,c,p13,p11]
   .unfold yDegree at lo cap
    unfold uwR qDegree uDegree yDegree at cut mid middle
    linarith only[middle,c,p9,p15,cap,gate.cross3,p8,dx,roof,tier,n0,p11,mv.ha,mv.sn,p12,n3,p13,cut,n1,p16]
  .linarith only[n1,n3,p9,p10,p13,p14,p15,p16,p17,gate.crossFour68,top,gate.cross3,c,p,roof,i0,b0,d0,tier]
  .intro db0 dt0 du0 ix0
   left
   have nn:0<=unit76 (x 1) (x 4) (x 5) (x 6) back:=le_max_left _ _
   have ur:-2850191360+10240*x 1+3328*back-183040*x 4-129184*x 5-26050*x 6<=unit76 (x 1) (x 4) (x 5) (x 6) back:=le_max_right _ _
   rcases extra with ⟨lo,reserve,cu,cut⟩|⟨j,lo,cap,mid,middle,cu,cut⟩
   .unfold yDegree at lo
    unfold uwR qDegree uDegree yDegree at cu cut reserve
    linarith only[p15,rl,roof,ur,reserve,p14,lo,d0,p10,n1,b0,fit.high,p9,i0,p8,gate.ex78x8,p13,riii,p17]
   .unfold yDegree at lo cap
    unfold uwR qDegree uDegree yDegree at cu cut mid middle
    linarith only[b0,cap,p13,n1,p14,i0,sf,gate.nqFour76,p16,p11,p10,p12,n0,middle,nn,c,p15,p9,roof,n3,workRow,p8,p17,odd,s,top,tier,spanRow,care,dx,A0,d0,u0,mv.ha,mv.sn,ut,riii,rl,fit.low,fit.area,fit.range,fit.gap,gate.short41b,gate.short63,gate.wr72,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossEven73x77,gate.crossRear9,gate.crossPlus73,gate.shortK9,gate.ex78x0,gate.ex78x1,gate.ex78x2,gate.ex78x3,gate.ex78x4,gate.ex78x5,gate.ex78x6,gate.ex78x7,gate.ex78x8,gate.ex78x9,gate.ex78x10,gate.ex78x11,gate.ex78x12,gate.ex78x13,gate.ex78x14,gate.ex78x15,gate.ex78x16,gate.ex78x17,gate.ex78x18,cut,lo,mid,db0,dt0,du0,ix0,ur,p]
  .intro jj ll gg j0 Jd Jm l0 Ln g0 Gb G
   have wr:=work76_right (x 1) (x 4) (x 5) (x 6) db dt du ix back jj
   have wR19:=work19_right (x 1) (x 4) (x 5) (x 6) db dt du ix back jj
   have wR14:=work14_right (x 1) (x 4) (x 5) (x 6) db dt du ix back jj
   have wR27:=work27_right (x 1) (x 4) (x 5) (x 6) db dt du ix back jj
   have nn:0<=work76 (x 1) (x 4) (x 5) (x 6) db dt du ix back jj:=le_max_left _ _
   constructor
   .by_contra! fail
    obtain ⟨w0,w1,w2,w3,w4,w5,w6,w7,w8,w9,w10,w11⟩:=fail
    rcases extra with ⟨lo,reserve,cu,cut⟩|⟨j,lo,cap,mid,middle,cu,cut⟩
    .unfold yDegree at lo
     unfold uwR qDegree uDegree yDegree at cu cut reserve
     linarith only[j0,reserve,fit.high,gate.ex78x2,p10,p15,n0,i0,lo,ut,spanRow,roof,w3,p9,p8,A0,tier,p13,p17,l0,G,Gb,p14,n1,nn]
    .unfold yDegree at lo cap
     unfold uwR qDegree uDegree yDegree at cu cut mid middle
     linarith only[gate.cross3,cap,w0,wr,p8,G,p13,n1,lo,p16,roof,c,tier,cut,d0,j0,p12,ut,Ln,n0,n3,p9,A0,p11,spanRow,i0,p,p10,p14,p15,p17,odd,s,top,sf,care,workRow,dx,b0,u0,mv.ha,mv.sn,nn,riii,rl,fit.low,fit.area,fit.range,fit.gap,gate.short41b,gate.short63,gate.wr72,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.nqFour76,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossEven73x77,gate.crossRear9,gate.crossPlus73,gate.shortK9,gate.ex78x0,gate.ex78x1,gate.ex78x2,gate.ex78x3,gate.ex78x4,gate.ex78x5,gate.ex78x6,gate.ex78x7,gate.ex78x8,gate.ex78x9,gate.ex78x10,gate.ex78x11,gate.ex78x12,gate.ex78x13,gate.ex78x14,gate.ex78x15,gate.ex78x16,gate.ex78x17,gate.ex78x18,mid,middle,wR19,wR14,wR27,Jd,Jm,l0,g0,Gb,w1,w2,w3,w4,w5,w6,w7,w8,w9,w10,w11]
   .rcases extra with ⟨lo,_,cu,cut⟩|⟨j,lo,cap,mid,middle,cu,cut⟩
    .unfold yDegree at lo
     unfold uwR qDegree uDegree yDegree at cu cut
     linarith only[nn,n0,n3,p9,p10,p11,p13,p15,p16,p17,gate.crossFour73,top,gate.cross3,c,p,roof,i0,b0,d0,u0,g0,A0,Ln,G,tier,care,n1,p8,p12,p14,odd,s,sf,spanRow,workRow,dx,mv.ha,mv.sn,ut,riii,rl,fit.low,fit.area,fit.range,fit.gap,gate.short41b,gate.short63,gate.wr72,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.nqFour76,gate.cross22,gate.crossEven73,gate.crossEven73x77,gate.crossRear9,gate.crossPlus73,gate.shortK9,gate.ex78x0,gate.ex78x1,gate.ex78x2,gate.ex78x3,gate.ex78x4,gate.ex78x5,gate.ex78x6,gate.ex78x7,gate.ex78x8,gate.ex78x9,gate.ex78x10,gate.ex78x11,gate.ex78x12,gate.ex78x13,gate.ex78x14,gate.ex78x15,gate.ex78x16,gate.ex78x17,gate.ex78x18,wr,wR19,wR14,wR27,j0,Jd,Jm,l0,Gb,mv.si,mv.ht,mv.hb,mv.hm,mv.bn,mv.core.short39,mv.core.tight42,coreCor,fit.width,fit.high,fit.size,fit.den,fit.volume,gate.highPeak72,cu,lo,cut]
    .unfold yDegree at lo cap
     unfold uwR qDegree uDegree yDegree at cu cut mid middle
     linarith only[nn,n0,n3,p9,p10,p11,p13,p15,p16,p17,gate.crossFour73,top,gate.cross3,c,p,roof,i0,b0,d0,u0,g0,A0,Ln,G,tier,care,n1,p8,p12,p14,odd,s,sf,spanRow,workRow,dx,mv.ha,mv.sn,ut,riii,rl,fit.low,fit.area,fit.range,fit.gap,gate.short41b,gate.short63,gate.wr72,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.nqFour76,gate.cross22,gate.crossEven73,gate.crossEven73x77,gate.crossRear9,gate.crossPlus73,gate.shortK9,gate.ex78x0,gate.ex78x1,gate.ex78x2,gate.ex78x3,gate.ex78x4,gate.ex78x5,gate.ex78x6,gate.ex78x7,gate.ex78x8,gate.ex78x9,gate.ex78x10,gate.ex78x11,gate.ex78x12,gate.ex78x13,gate.ex78x14,gate.ex78x15,gate.ex78x16,gate.ex78x17,gate.ex78x18,wr,wR19,wR14,wR27,j0,Jd,Jm,l0,Gb,mv.si,mv.ht,mv.hb,mv.hm,mv.bn,mv.core.short39,mv.core.tight42,coreCor,fit.width,fit.high,fit.size,fit.den,fit.volume,gate.highPeak72,cu,lo,cut,mid,middle,cap]
private theorem nearFit76 {x:ℕ->ℚ} {z back:ℚ} (base:Core48 x z) (gate:StableGuard63 x z)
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
 obtain ⟨b0,sm,pay0,payF,_⟩:=q
 constructor
 .linarith only[gate.short41b,n0,n3,p8,p9,p10,p11,p15,p17,b0,sm,payF]
 .linarith only[gate.wr72,n0,n1,p8,p9,p10,p11,p15,p17,b0,sm,payF]
 .linarith only[gate.crossFour68,n0,n3,p8,p9,p10,p11,p15,p17,b0,sm,pay0,payF]
 .linarith only[gate.wr72,n0,n1,p8,p9,p10,p11,p15,p17,b0,sm,payF]
 .linarith only[gate.crossPlus73,n0,n1,p8,p9,p10,p11,p15,p17,b0,sm,pay0,payF]
 .linarith only[gate.crossFour68,n0,n3,p8,p9,p10,p11,p15,p17,b0,sm,pay0,payF]
 .linarith only[gate.crossFour68,n0,n3,p8,p9,p10,p11,p15,p17,b0,sm,pay0,payF]
 .linarith only[gate.short41b,n0,n3,p8,p9,p10,p11,p15,p17,b0,sm,payF]
 .linarith only[gate.wr72,gate.crossPlus73,n0,n1,p9,p10,p15,p17,b0,sm,pay0,payF]
 .linarith only[gate.short41b,n0,n3,p9,p10,p15,p17,b0,sm,pay0,payF]
 .have pm:0<=max (max 0 (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19)):=le_trans (le_max_left _ _) (le_max_left _ _)
  linarith only[gate.wr72,n0,n1,p8,p9,p10,p11,p15,p17,b0,sm,payF,pm]
 .left;linarith only[gate.wr72,gate.crossPlus73,n0,n1,p9,p10,p15,p17,b0,sm,pay0,payF]
private theorem nearMove76 {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ}
 (gate:StableGuard63 x z) (mv:Move48 x z ee db dt du ix sl back) (boost0:0<=boost)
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
 obtain ⟨b0,sm,pay0,payF,payN⟩:=q
 have nn:0<=unit76 (x 1) (x 4) (x 5) (x 6) back:=le_max_left _ _
 refine ⟨relaxSpan77 mv.tn ?_,?_,?_,?_⟩
 .linarith only[gate.short41b,gate.wr72,n0,n1,p9,p10,p15,p17,b0,sm,pay0,mv.dn,mv.un,mv.sn,mv.ha,mv.hm]
 .linarith only[gate.short41b,n1,p8,p9,p10,p11,p15,p17,b0,sm,pay0,mv.dn,mv.tn,mv.un,payF]
 .intro _ _ _ _;left;linarith only[p15,p11,b0,nn,mv.ha,sm,mv.dn,pay0,mv.un,mv.sn,mv.roof.low,p8,mv.bn,mv.tn,n1,p17,mv.hb,payF,payN]
 .intro j l g jn jt jo ln lm gn gm work
  have ww:0<=work76 (x 1) (x 4) (x 5) (x 6) db dt du ix back j:=le_max_left _ _
  constructor
  .right;right;right;right;right;left;linarith only[n3,n0,mv.dn,boost0,ww,work,p10,n1,p11,p17,p15,sm,p8,mv.un,gate.short41b,mv.sn,mv.ha,mv.roof.low,pay0,b0,gm,jn,payN]
  .linarith only[gate.short41b,n0,n3,p8,p9,p10,p11,p15,p17,b0,sm,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,jn,payF,payN]
theorem uDeF {x:ℕ->ℚ} {z back:ℚ} (base:Core48 x z) (geo:Geo74 x) (gate:StableGuard63 x z)
 (pr:shift76 x z 0 0 back 0):Fits60 x z:=by
 have b:=base.uii
 rcases pr with pr|pr
 case inr => exact nearFit76 base gate pr
 rcases or_comm.mp pr with ⟨ri,le,w|w⟩|pr
 .exact stf16 geo gate b ri le w
 .exact stp16 geo gate b ri le w
 rcases pr with ⟨ri,le,⟨_,w⟩|⟨m,P,ne,lev,_,g,_,other⟩⟩|⟨ri,le,alt75⟩
 .obtain ⟨sel,joint,cr,xr,sr,mix,band,_,prices,_,rebate,jw,_,spduo,duo⟩:=w
  cases sel with
  | psi => exact uDfe geo gate b ri le joint cr xr sr mix band prices rebate spduo duo
  | aux => exact uDfd geo gate b ri le joint cr xr sr mix band prices rebate spduo duo
  | skip => exact uDff geo gate b ri le joint cr xr sr mix band prices rebate jw spduo duo
 .cases m with
  | even => exact False.elim (ne rfl)
  | g =>
   have w:=(g rfl).2
   rcases lev with rfl|rfl|rfl|rfl|rfl|rfl|rfl
   .obtain ⟨sel,joint,cr,xr,sr,mix,band,_,prices,_,rebate,jw,_,spduo,duo⟩:=w
    cases sel with
    | psi => exact uDfn geo gate b ri le joint cr xr sr mix band prices rebate jw spduo duo
    | aux => exact uDfm geo gate b ri le joint cr xr sr mix band prices rebate spduo duo
    | skip => exact uDfo geo gate b ri le joint cr xr sr mix band prices rebate jw spduo duo
   .obtain ⟨sel,joint,cr,xr,sr,mix,band,_,prices,_,rebate,jw,_,spduo,duo⟩:=w
    cases sel with
    | psi => exact uDft geo gate b ri le joint cr xr sr mix band prices rebate jw spduo duo
    | aux => exact uDfs geo gate b ri le joint cr xr sr mix band prices rebate spduo duo
    | skip => exact uDfu geo gate b ri le joint cr xr sr mix band prices rebate jw spduo duo
   .obtain ⟨sel,joint,cr,xr,sr,mix,band,_,prices,_,rebate,jw,_,spduo,duo⟩:=w
    cases sel with
    | psi => exact uDfb geo gate b ri le joint cr xr sr mix band prices rebate jw spduo duo
    | aux => exact uDfa geo gate b ri le joint cr xr sr mix band prices rebate spduo duo
    | skip => exact uDfc geo gate b ri le joint cr xr sr mix band prices rebate jw spduo duo
   .obtain ⟨sel,joint,cr,xr,sr,mix,band,_,prices,_,rebate,jw,_,spduo,duo⟩:=w
    cases sel with
    | psi => exact uDfk geo gate b ri le joint cr xr sr mix band prices rebate spduo duo
    | aux => exact uDfj geo gate b ri le joint cr xr sr mix band prices rebate spduo duo
    | skip => exact uDfl geo gate b ri le joint cr xr sr mix band prices rebate jw spduo duo
   .obtain ⟨sel,joint,cr,xr,sr,mix,band,_,prices,_,rebate,jw,_,spduo,duo⟩:=w
    cases sel with
    | psi => exact uDfq geo gate b ri le joint cr xr sr mix band prices rebate spduo duo
    | aux => exact uDfp geo gate b ri le joint cr xr sr mix band prices rebate spduo duo
    | skip => exact uDfr geo gate b ri le joint cr xr sr mix band prices rebate jw spduo duo
   .obtain ⟨sel,joint,cr,xr,sr,mix,band,_,prices,_,rebate,jw,_,spduo,duo⟩:=w
    cases sel with
    | psi => exact uDfY geo gate b ri le joint cr xr sr mix band prices rebate spduo duo
    | aux => exact uDfX geo gate b ri le joint cr xr sr mix band prices rebate spduo duo
    | skip => exact uDfZ geo gate b ri le joint cr xr sr mix band prices rebate spduo duo
   .obtain ⟨sel,joint,cr,xr,sr,mix,band,_,prices,_,rebate,jw,_,spduo,duo⟩:=w
    cases sel with
    | psi => exact uDfh geo gate b ri le joint cr xr sr mix band prices rebate jw spduo duo
    | aux => exact uDfg geo gate b ri le joint cr xr sr mix band prices rebate spduo duo
    | skip => exact uDfi geo gate b ri le joint cr xr sr mix band prices rebate jw spduo duo
  | a =>
   have w:=other (by decide)
   rcases lev with rfl|rfl|rfl|rfl|rfl|rfl|rfl
   .exact sta32 geo gate b ri le w
   .exact sta64 geo gate b ri le w
   .exact sta128 geo gate b ri le w
   .exact sta256 geo gate b ri le w
   .exact sta512 geo gate b ri le w
   .exact uDdx geo gate b ri le w
   .exact uDdy geo gate b ri le w
  | p =>
   have w:=other (by decide)
   rcases lev with rfl|rfl|rfl|rfl|rfl|rfl|rfl
   .exact stp32 geo gate b ri le w
   .exact stp64 geo gate b ri le w
   .exact stp128 geo gate b ri le w
   .exact stp256 geo gate b ri le w
   .exact stp512 geo gate b ri le w
   .exact uDgk geo gate b ri le w
   .exact uDgl geo gate b ri le w
  | f =>
   have w:=other (by decide)
   rcases lev with rfl|rfl|rfl|rfl|rfl|rfl|rfl
   .exact stf32 geo gate b ri le w
   .exact stf64 geo gate b ri le w
   .exact stf128 geo gate b ri le w
   .exact stf256 geo gate b ri le w
   .exact stf512 geo gate b ri le w
   .exact uDfV geo gate b ri le w
   .exact uDfW geo gate b ri le w
 .rcases alt75 with rr|⟨P,lev,⟨_,aux⟩,w⟩
  .exact nearFit75 base gate le ri rr
  rcases lev with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  .exact uDfS geo gate b ri le aux w
  .exact uDfU geo gate b ri le aux w
  .exact uDfP geo gate b ri le aux w
  .exact uDfR geo gate b ri le aux w
  .exact uDfT geo gate b ri le w
  .exact uDfO geo gate b ri le w
  .exact uDfQ geo gate b ri le w
theorem uDdD {x:ℕ->ℚ} {z ee db dt du ix sl back boost:ℚ}
 (geo:Geo74 x) (gate:StableGuard63 x z) (fit:Fits60 x z) (low:x 4+x 5<=20272) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<283831000000) (mv:Move48 x z ee db dt du ix sl back) (bound:du<=db)
  (boost0:0<=boost) (boostT:boost<=50*dt)
 (pr:shift76 x z db (2*dt+du) back dt boost):
   Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
 rcases pr with pr|pr
 case inr => exact nearMove76 gate mv boost0 pr
 rcases or_comm.mp pr with ⟨ri,le,w|w⟩|pr
 .exact movf16 geo gate fit mv bound boost0 boostT ri le w
 .exact movp16 geo gate fit mv bound boost0 boostT ri le w
 rcases pr with ⟨ri,le,⟨_,w⟩|⟨m,P,ne,lev,_,g,_,other⟩⟩|⟨ri,le,alt75⟩
 .obtain ⟨sel,joint,cr,xr,sr,mix,band,_,prices,_,rebate,jw,_,spduo,duo⟩:=w
  cases sel with
  | psi => exact uCYR geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate spduo duo
  | aux => exact uCYQ geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate spduo duo
  | skip => exact uCYS geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate spduo duo
 .cases m with
  | even => exact False.elim (ne rfl)
  | g =>
   have w:=(g rfl).2
   rcases lev with rfl|rfl|rfl|rfl|rfl|rfl|rfl
   .obtain ⟨sel,joint,cr,xr,sr,mix,band,_,prices,_,rebate,jw,_,spduo,duo⟩:=w
    cases sel with
    | psi => exact uCYa geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate jw spduo duo
    | aux => exact uCYZ geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate spduo duo
    | skip => exact uCYb geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate jw spduo duo
   .obtain ⟨sel,joint,cr,xr,sr,mix,band,_,prices,_,rebate,jw,_,spduo,duo⟩:=w
    cases sel with
    | psi => exact uCYg geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate jw spduo duo
    | aux => exact uCYf geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate spduo duo
    | skip => exact uCYh geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate jw spduo duo
   .obtain ⟨sel,joint,cr,xr,sr,mix,band,_,prices,_,rebate,jw,_,spduo,duo⟩:=w
    cases sel with
    | psi => exact uCYO geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate jw spduo duo
    | aux => exact uCYN geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate spduo duo
    | skip => exact uCYP geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate jw spduo duo
   .obtain ⟨sel,joint,cr,xr,sr,mix,band,_,prices,_,rebate,jw,_,spduo,duo⟩:=w
    cases sel with
    | psi => exact uCYX geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate jw spduo duo
    | aux => exact uCYW geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate spduo duo
    | skip => exact uCYY geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate jw spduo duo
   .obtain ⟨sel,joint,cr,xr,sr,mix,band,_,prices,_,rebate,jw,_,spduo,duo⟩:=w
    cases sel with
    | psi => exact uCYd geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate jw spduo duo
    | aux => exact uCYc geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate spduo duo
    | skip => exact uCYe geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate jw spduo duo
   .obtain ⟨sel,joint,cr,xr,sr,mix,band,_,prices,_,rebate,jw,_,spduo,duo⟩:=w
    cases sel with
    | psi => exact uCYL geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate jw spduo duo
    | aux => exact uCYK geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate spduo duo
    | skip => exact uCYM geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate jw spduo duo
   .obtain ⟨sel,joint,cr,xr,sr,mix,band,_,prices,_,rebate,jw,_,spduo,duo⟩:=w
    cases sel with
    | psi => exact uCYU geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate jw spduo duo
    | aux => exact uCYT geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate spduo duo
    | skip => exact uCYV geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices rebate spduo duo
  | a =>
   have w:=other (by decide)
   rcases lev with rfl|rfl|rfl|rfl|rfl|rfl|rfl
   .exact mova32 geo gate fit mv bound boost0 boostT ri le w
   .exact mova64 geo gate fit mv bound boost0 boostT ri le w
   .exact uCXq geo gate fit mv bound boost0 boostT ri le w
   .exact uCXs geo gate fit mv bound boost0 boostT ri le w
   .exact uCXt geo gate fit mv bound boost0 boostT ri le w
   .exact uCXp geo gate fit mv bound boost0 boostT ri le w
   .exact uCXr geo gate fit mv bound boost0 boostT ri le w
  | p =>
   have w:=other (by decide)
   rcases lev with rfl|rfl|rfl|rfl|rfl|rfl|rfl
   .exact movp32 geo gate fit mv bound boost0 boostT ri le w
   .exact movp64 geo gate fit mv bound boost0 boostT ri le w
   .exact uCYt geo gate fit mv bound boost0 boostT ri le w
   .exact uCYv geo gate fit mv bound boost0 boostT ri le w
   .exact uCYw geo gate fit mv bound boost0 boostT ri le w
   .exact uCYs geo gate fit mv bound boost0 boostT ri le w
   .exact uCYu geo gate fit mv bound boost0 boostT ri le w
  | f =>
   have w:=other (by decide)
   rcases lev with rfl|rfl|rfl|rfl|rfl|rfl|rfl
   .exact movf32 geo gate fit mv bound boost0 boostT ri le w
   .exact movf64 geo gate fit mv bound boost0 boostT ri le w
   .exact uCYG geo gate fit mv bound boost0 boostT ri le w
   .exact uCYI geo gate fit mv bound boost0 boostT ri le w
   .exact uCYJ geo gate fit mv bound boost0 boostT ri le w
   .exact uCYF geo gate fit mv bound boost0 boostT ri le w
   .exact uCYH geo gate fit mv bound boost0 boostT ri le w
 .rcases alt75 with rr|⟨P,lev,⟨_,aux⟩,w⟩
  .exact nearPrice75 ri le gate fit mv bound boost0 rr
  rcases lev with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  .exact uCYC geo gate fit mv bound boost0 boostT ri le w
  .exact uCYE geo gate fit mv bound boost0 boostT ri le aux w
  .exact uCX9 geo gate fit mv bound boost0 boostT ri le aux w
  .exact uCYB geo gate fit mv bound boost0 boostT ri le w
  .exact uCYD geo gate fit mv bound boost0 boostT ri le w
  .exact uCX8 geo gate fit mv bound boost0 boostT ri le w
  .exact uCYA geo gate fit mv bound boost0 boostT ri le w
variable {x:ℕ->ℚ} {z back:ℚ}
theorem uBXe {P:ℤ} (hp:128<=P) (level:uwV P) (geo74:Geo74 x) (gate:StableGuard63 x z) (b:Plain53 x z) (ri:ufj x) (le:lossE x)
  (ep73:P=128) (w:uiR .f P 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23)):FitsBare69 x z:=by
 subst P
 exact (stf128 geo74 gate b ri le w).uBPO b.n3
end ProximityPrize.SubmissionBinaryLower.ucl
