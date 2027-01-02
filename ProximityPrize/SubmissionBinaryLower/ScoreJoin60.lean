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
open jZ jZ.jY BetaKernel.Table oG.Frame
set_option maxRecDepth 16000
set_option maxHeartbeats 90000000
private theorem iGT{x:ℕ→ℚ}{z back:ℚ}(base:bP7 x z)(gate:Xu x z)
 (riii:upy x)(q:ene x z 0 0 back):aei x z:=by
 have row:=base.row
 have ckf:=aOB row
 obtain⟨n0,n1,n3,p8,p9,kM,p11,p12,mI,kU,kJ,lH,lG,odd,_,_,_,s⟩:=row
 unfold lZ.uhg at n0
 unfold lZ.uhV at n1
 unfold lZ.uhZ at n3
 unfold lZ.uhN at p8
 unfold lZ.uhl at p9
 unfold lZ.uhW at kM
 unfold lZ.uhP at p11
 unfold lZ.uhX at p12
 unfold lZ.uhh at mI
 unfold lZ.uhY at kU
 unfold lZ.uhi at kJ
 unfold lZ.uhj at lH
 unfold lZ.uhk at lG
 unfold akC kH at s
 obtain⟨top,tier,sf,basic,_,ray,_,extra⟩:=q
 unfold uwR kH nJ jH at ray tier sf basic
 unfold jH at top
 unfold upy kH nJ jH at riii
 norm_num at ray tier sf basic
 have b0:0<=(0:ℚ):=le_rfl
 have d0:=b0
 rcases ckf with cc|⟨c,p,bb⟩
 ·constructor
  ·rcases extra with lo|⟨j,lo,cap,mid,middle,jS,fit79,work79⟩
   ·unfold jH at lo
    linarith only[n0,p9,kM,p11,mI,kJ,lH,lG,odd,riii,cc,gate.crossFour68,tier,lo,basic]
   ·unfold jH at lo cap
    unfold uwR kH nJ jH at mid middle jS fit79 work79
    linarith only[n0,p9,kM,p11,mI,kJ,lH,lG,odd,basic,cc,cap,fit79,gate.crossFour68,gate.nqFour76,gate.aq6]
  ·linarith only[ray,odd,top,sf,gate.cross15,cc,lG,lH,kJ,mI,p11,kM,p9,n1,n0]
  ·linarith only[n0,n1,n3,p9,kM,p11,mI,kJ,lH,lG,cc,gate.crossEven73x77,sf,top]
  ·rcases extra with lo|⟨j,lo,cap,mid,middle,jS,fit79,work79⟩
   ·unfold jH at lo
    linarith only[ray,gate.apT,lo,cc,basic,sf,odd,lG,lH,kJ,mI,p11,kM,p9,n0]
   ·unfold jH at lo cap
    unfold uwR kH nJ jH at mid middle jS fit79 work79
    linarith only[ray,gate.apT,fit79,mid,cap,cc,sf,odd,lG,lH,kJ,mI,p11,kM,p9,n0]
  ·rcases extra with lo|⟨j,lo,cap,mid,middle,jS,fit79,work79⟩
   ·unfold jH at lo
    linarith only[gate.crossRear9,n0,n1,p9,kM,p11,mI,kJ,lH,lG,odd,ray,sf,cc,lo]
   ·unfold jH at lo cap
    unfold uwR kH nJ jH at mid middle jS fit79 work79
    linarith only[gate.crossRear9,gate.bhL,n0,n1,p9,kM,p11,mI,kJ,lH,lG,odd,sf,cc,cap,mid]
  ·linarith only[n0,n1,n3,p9,kM,p11,mI,kJ,lH,lG,top,sf,cc,gate.crossEven73x77]
  ·rcases extra with lo|⟨j,lo,cap,mid,middle,jS,fit79,work79⟩
   ·unfold jH at lo
    linarith only[gate.blH,n0,n3,p9,kM,p11,mI,kJ,lH,lG,odd,sf,basic,cc,lo]
   ·unfold jH at lo cap
    unfold uwR kH nJ jH at mid middle jS fit79 work79
    linarith only[gate.crossEven73x77,n0,n3,p9,kM,p11,mI,kJ,lH,lG,odd,sf,cc,cap,middle,fit79]
  ·rcases extra with lo|⟨j,lo,cap,mid,middle,jS,fit79,work79⟩
   ·unfold jH at lo
    linarith only[n0,p9,kM,p11,mI,kJ,lH,lG,odd,sf,basic,cc,lo,gate.aLp,ray]
   ·unfold jH at lo cap
    unfold uwR kH nJ jH at mid middle jS fit79 work79
    linarith only[mid,ray,gate.apT,fit79,cap,cc,sf,odd,lG,lH,kJ,mI,p11,kM,p9,n0]
  ·linarith only[n0,n3,p9,kM,p11,mI,kJ,lH,lG,odd,cc,gate.crossFour68,gate.crossEven73x77,sf,top]
  ·linarith only[sf,top,tier,gate.crossFour68,cc,odd,lH,kJ,mI,p11,kM,p9,p8,n3,n0]
  ·have pm:0<=max (max 0 (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19)):=le_trans (le_max_left _ _) (le_max_left _ _)
   have pm6:x 6<=max (max 0 (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19)):=le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)
   rcases extra with lo|⟨j,lo,cap,mid,middle,jS,fit79,work79⟩
   ·unfold jH at lo
    linarith only[n0,n1,p9,kM,p11,mI,kJ,lH,lG,sf,cc,lo,gate.short63,gate.apT,pm6]
   ·unfold jH at lo cap
    unfold uwR kH nJ jH at mid middle jS fit79 work79
    linarith only[ray,pm6,gate.apT,mid,cap,cc,sf,odd,lG,lH,kJ,mI,p11,kM,p9,n1,n0]
  ·left;rcases extra with lo|⟨j,lo,cap,mid,middle,jS,fit79,work79⟩
   ·unfold jH at lo
    linarith only[gate.crossEven73x77,gate.blH,n0,p9,kM,p11,mI,kJ,lH,lG,odd,sf,basic,cc,lo]
   ·unfold jH at lo cap
    unfold uwR kH nJ jH at mid middle jS fit79 work79
    linarith only[gate.crossRear9,gate.aDA,n0,p9,kM,p11,mI,kJ,lH,lG,odd,sf,cc,cap,middle,fit79]
 ·unfold lZ.umR at c
  unfold lZ.utU at p
  constructor
  ·rcases extra with lo|⟨j,lo,cap,mid,middle,jS,fit79,work79⟩
   ·unfold jH at lo
    linarith only[n0,n3,p9,kM,p11,p12,mI,kU,kJ,lH,c,bb,gate.crossFour68,gate.nqFour76,lo,basic]
   ·unfold jH at lo cap
    unfold uwR kH nJ jH at mid middle jS fit79 work79
    linarith only[n0,p9,kM,p11,mI,kU,kJ,lH,lG,c,p,bb,cap,fit79,gate.crossFour68,gate.nqFour76,gate.aq6]
  ·linarith only[ray,top,sf,gate.crossPlus73,bb,c,lH,kJ,kU,mI,p12,p11,kM,p9,n1,n0]
  ·linarith only[kJ,kM,top,sf,gate.crossEven73x77,bb,c,lH,kU,mI,p12,p11,p9,n3,n1,n0]
  ·rcases extra with lo|⟨j,lo,cap,mid,middle,jS,fit79,work79⟩
   ·unfold jH at lo
    linarith only[ray,gate.apT,lo,bb,p,c,basic,sf,lG,lH,kJ,mI,p11,kM,p9,n0]
   ·unfold jH at lo cap
    unfold uwR kH nJ jH at mid middle jS fit79 work79
    linarith only[ray,gate.apT,fit79,mid,cap,bb,p,c,sf,lG,lH,kJ,mI,p11,kM,p9,n0]
  ·rcases extra with lo|⟨j,lo,cap,mid,middle,jS,fit79,work79⟩
   ·unfold jH at lo
    linarith only[gate.crossRear9,n0,n1,p8,p9,p11,mI,lH,lG,ray,sf,c,p,bb,lo]
   ·unfold jH at lo cap
    unfold uwR kH nJ jH at mid middle jS fit79 work79
    linarith only[gate.crossRear9,gate.bhL,n0,n1,p8,p9,p11,mI,lH,lG,sf,c,p,bb,cap,mid]
  ·linarith only[n0,n1,n3,p9,kM,p11,kJ,lH,lG,top,sf,c,p,bb,gate.crossEven73x77]
  ·rcases extra with lo|⟨j,lo,cap,mid,middle,jS,fit79,work79⟩
   ·unfold jH at lo
    linarith only[gate.blH,n0,n3,p8,p9,p11,mI,lH,lG,sf,basic,c,p,bb,lo]
   ·unfold jH at lo cap
    unfold uwR kH nJ jH at mid middle jS fit79 work79
    linarith only[gate.crossEven73x77,n0,n3,p8,p9,p11,mI,lH,lG,sf,c,p,bb,cap,middle,fit79]
  ·rcases extra with lo|⟨j,lo,cap,mid,middle,jS,fit79,work79⟩
   ·unfold jH at lo
    linarith only[n0,p9,kM,p11,mI,kJ,lH,lG,sf,basic,c,p,bb,lo,gate.aLp,ray]
   ·unfold jH at lo cap
    unfold uwR kH nJ jH at mid middle jS fit79 work79
    linarith only[mid,ray,gate.apT,fit79,cap,bb,p,c,sf,lG,lH,kJ,mI,p11,kM,p9,n0]
  ·linarith only[c,lH,kJ,p12,kM,top,sf,gate.crossFour68,bb,lG,kU,mI,p9,n3,n1,n0]
  ·linarith only[sf,top,tier,gate.crossFour73,bb,lG,kU,mI,p11,p9,p8,n3,n0]
  ·have pm:0<=max (max 0 (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19)):=le_trans (le_max_left _ _) (le_max_left _ _)
   have pm6:x 6<=max (max 0 (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19)):=le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)
   rcases extra with lo|⟨j,lo,cap,mid,middle,jS,fit79,work79⟩
   ·unfold jH at lo
    linarith only[n0,n1,p9,kM,p11,kJ,lH,lG,sf,c,p,bb,lo,gate.short63,gate.apT,pm6]
   ·unfold jH at lo cap
    unfold uwR kH nJ jH at mid middle jS fit79 work79
    linarith only[ray,pm6,gate.apT,mid,cap,bb,p,c,sf,lG,lH,kJ,mI,p11,kM,p9,n1,n0]
  ·left;rcases extra with lo|⟨j,lo,cap,mid,middle,jS,fit79,work79⟩
   ·unfold jH at lo
    linarith only[gate.crossEven73x77,gate.blH,n0,p9,p12,mI,kU,lH,lG,sf,basic,c,p,bb,lo]
   ·unfold jH at lo cap
    unfold uwR kH nJ jH at mid middle jS fit79 work79
    linarith only[gate.crossRear9,gate.aDA,n0,p8,p9,p11,mI,lH,lG,sf,c,p,bb,cap,middle,fit79]
private theorem isV{x:ℕ→ℚ}{z ee db dt du ix sl back lI:ℚ}
 (gate:Xu x z)(fit:aei x z)(mv:al5 x z ee db dt du ix sl back)(ut:du<=db)
 (A0:0<=lI)(q:ene x z db dt back):
 Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back lI:=by
 have row:=mv.core.row
 have ckf:=mv.Ov.jS row
 obtain⟨n0,n1,n3,p8,p9,kM,p11,p12,mI,kU,kJ,lH,lG,odd,_,_,_,s⟩:=row
 unfold lZ.uhg at n0
 unfold lZ.uhV at n1
 unfold lZ.uhZ at n3
 unfold lZ.uhN at p8
 unfold lZ.uhl at p9
 unfold lZ.uhW at kM
 unfold lZ.uhP at p11
 unfold lZ.uhX at p12
 unfold lZ.uhh at mI
 unfold lZ.uhY at kU
 unfold lZ.uhi at kJ
 unfold lZ.uhj at lH
 unfold lZ.uhk at lG
 unfold akC kH at s
 obtain⟨top,tier,sf,basic,second,ray,paylo,extra⟩:=q
 unfold uwR kH nJ jH at ray tier sf basic second
 unfold jH at top
 norm_num at ray tier sf basic second
 have b0:=mv.dn
 have d0:=mv.tn
 have u0:=mv.un
 have i0:=mv.Ov.low
 have dx:x 9+2*ix+2<=x 1:=by linarith only[mv.hb,mv.sn]
 rcases ckf with Ov|⟨c,p,Ov⟩
 ·refine⟨?_,?_,?_,?_⟩
  ·rcases extra with lo|⟨j,lo,cap,mid,middle,jS,fit79,work79⟩
   ·unfold jH at lo
    linarith only[n0,n1,n3,p8,kM,p11,mI,kJ,lH,odd,gate.crossFour73,gate.crossRear9,b0,d0,mv.sn,mv.ha,Ov,lo,basic]
   ·unfold jH at lo cap
    unfold uwR kH nJ jH at mid middle jS fit79 work79
    linarith only[n0,n1,n3,p8,p9,kM,p11,mI,kU,kJ,lH,lG,odd,top,b0,d0,dx,Ov,lo,cap,fit79,gate.aLp,mv.sn,mv.ht,mv.ha,mv.hm,mv.hb,ut]
  ·rcases extra with lo|⟨j,lo,cap,mid,middle,jS,fit79,work79⟩
   ·unfold jH at lo
    linarith only[n1,n3,p9,kM,p11,mI,kJ,lH,lG,gate.short41b,gate.cross15,sf,i0,Ov,lo]
   ·unfold jH at lo cap
    unfold uwR kH nJ jH at mid middle jS fit79 work79
    linarith only[n1,n3,p9,kM,p11,mI,kJ,lH,lG,gate.short41b,gate.cross15,sf,top,i0,Ov]
  ·intro db0 dt0 du0 ix0
   left
   have nn:0<=aft (x 1) (x 4) (x 5) (x 6) back:=le_max_left _ _
   have ur:-2735471360+10240*x 1+3328*back-183040*x 4-129184*x 5-26050*x 6<=aft (x 1) (x 4) (x 5) (x 6) back:=le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)
   rcases extra with lo|⟨j,lo,cap,mid,middle,jS,fit79,work79⟩
   ·unfold jH at lo
    linarith only[n0,n1,n3,p9,kM,p11,mI,kU,kJ,lH,lG,sf,second,b0,d0,i0,Ov,ur,lo,gate.crossEven73x77]
   ·unfold jH at lo cap
    unfold uwR kH nJ jH at mid middle jS fit79 work79
    linarith only[n0,n1,n3,p9,kM,p11,mI,kU,kJ,lH,lG,b0,d0,i0,Ov,ur,cap,jS,work79,gate.crossRear9,gate.aDA]
  ·intro jj ll gg j0 Jd Jm l0 Ln g0 Gb G
   have wr:-3069205040+11110*(x 1)+4642*back-255310*(x 4)-186901*(x 5)-32751*(x 6)-415800*db+318472*dt-15752*du+371360*ix-38236*jj<=acx (x 1) (x 4) (x 5) (x 6) db dt du ix back jj:=le_trans (le_max_left _ _) (le_max_right _ _)
   have nn:0<=acx (x 1) (x 4) (x 5) (x 6) db dt du ix back jj:=le_max_left _ _
   constructor
   ·by_contra! fail
    obtain⟨w0,w1,w2,w3,w4,w5,w6,w7,w8,w9,w10,w11⟩:=fail
    rcases extra with lo|⟨j,lo,cap,mid,middle,jS,fit79,work79⟩
    ·unfold jH at lo
     have wr10:-2786557440+8960*x 1+6912*back-380160*x 4-294336*x 5-40199*x 6-588800*db+481792*dt-15872*du+552960*ix-40896*jj<=acx (x 1) (x 4) (x 5) (x 6) db dt du ix back jj:=le_trans (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)
     have pay80:=paylo lo
     unfold uwR kH nJ jH at pay80
     norm_num at pay80
     have px9:-52592103268+73007*max 0 ((x 5)-jj)+35972*max 0 (x 6)+165851*(x 1)+12429*back+36223*(x 4)-213620*(x 5)-242471*(x 6)-207405*db-733720*dt-178281*du-456000*ix+330636*jj<=acx (x 1) (x 4) (x 5) (x 6) db dt du ix back jj:=(le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_left _ _)) (le_max_left _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _))
     simp only[max_eq_right (sub_nonneg.mpr Jm),max_eq_right n3] at px9
     have px11:-44423403463+58588*max 0 ((x 5)-jj)+24938*max 0 (x 6)+141373*(x 1)+10125*back+35731*(x 4)-160765*(x 5)-204611*(x 6)-181493*db-616502*dt-151499*du-384000*ix+262310*jj<=acx (x 1) (x 4) (x 5) (x 6) db dt du ix back jj:=(le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_left _ _)) (le_max_left _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _))
     simp only[max_eq_right (sub_nonneg.mpr Jm),max_eq_right n3] at px11
     obtain⟨_,_,_,_,_,_,w11r6,_⟩:=w11
     linarith only[ut,A0,gate.aLp,gate.aDA,n0,n3,p9,kM,p11,mI,kU,kJ,lH,lG,basic,i0,Ov,j0,l0,Gb,G,w11r6,lo,pay80,px9,px11]
    ·unfold jH at lo cap
     unfold uwR kH nJ jH at mid middle jS fit79 work79
     linarith only[ut,A0,n0,n1,p9,kM,p11,mI,kU,kJ,lH,lG,dx,Ov,j0,l0,Gb,G,wr,w3,w6,lo,cap,work79,gate.bhL,gate.aM3,gate.a2c]
   ·rcases extra with lo|⟨j,lo,cap,mid,middle,jS,fit79,work79⟩
    ·unfold jH at lo
     linarith only[A0,n0,p9,p11,mI,kJ,lH,lG,odd,sf,basic,second,b0,u0,dx,Ov,Jd,Ln,g0,G,nn,lo,gate.aLp,mv.sn,mv.ha,fit.range]
    ·unfold jH at lo cap
     unfold uwR kH nJ jH at mid middle jS fit79 work79
     linarith only[A0,n0,p11,mI,kJ,lH,lG,odd,b0,d0,u0,dx,Ov,Ln,g0,G,nn,cap,jS,fit79,work79,gate.aLp,mv.sn,mv.ha,mv.hm,fit.size,fit.range]
 ·unfold lZ.umR at c
  unfold lZ.utU at p
  refine⟨?_,?_,?_,?_⟩
  ·rcases extra with lo|⟨j,lo,cap,mid,middle,jS,fit79,work79⟩
   ·unfold jH at lo
    linarith only[tier,basic,lo,Ov,b0,gate.crossRear9,gate.crossFour73,lG,kU,mI,p11,p9,p8,n3,n1,n0]
   ·unfold jH at lo cap
    unfold uwR kH nJ jH at mid middle jS fit79 work79
    linarith only[Ov,mv.ha,mv.sn,b0,gate.crossFour73,s,c,p,odd,lG,lH,mI,p11,n3,n1,n0,fit79,middle,cap,lo]
  ·rcases extra with lo|⟨j,lo,cap,mid,middle,jS,fit79,work79⟩
   ·unfold jH at lo
    linarith only[n1,n3,p9,kM,p11,p12,mI,kJ,lH,c,s,gate.short41b,gate.cross15,sf,lo]
   ·unfold jH at lo cap
    unfold uwR kH nJ jH at mid middle jS fit79 work79
    linarith only[n1,n3,p9,kM,p11,p12,mI,kJ,lH,c,s,gate.short41b,gate.cross15,sf,top]
  ·intro db0 dt0 du0 ix0
   left
   have nn:0<=aft (x 1) (x 4) (x 5) (x 6) back:=le_max_left _ _
   have ur:-2735471360+10240*x 1+3328*back-183040*x 4-129184*x 5-26050*x 6<=aft (x 1) (x 4) (x 5) (x 6) back:=le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)
   rcases extra with lo|⟨j,lo,cap,mid,middle,jS,fit79,work79⟩
   ·unfold jH at lo
    linarith only[n0,n1,n3,p9,kM,p11,mI,kJ,lH,lG,sf,second,b0,d0,i0,c,p,Ov,ur,lo,gate.crossEven73x77]
   ·unfold jH at lo cap
    unfold uwR kH nJ jH at mid middle jS fit79 work79
    linarith only[n0,n1,n3,p9,kM,p11,kU,kJ,lH,lG,b0,d0,i0,c,p,Ov,ur,cap,jS,work79,gate.crossRear9,gate.aDA]
  ·intro jj ll gg j0 Jd Jm l0 Ln g0 Gb G
   have wr:-3069205040+11110*(x 1)+4642*back-255310*(x 4)-186901*(x 5)-32751*(x 6)-415800*db+318472*dt-15752*du+371360*ix-38236*jj<=acx (x 1) (x 4) (x 5) (x 6) db dt du ix back jj:=le_trans (le_max_left _ _) (le_max_right _ _)
   have nn:0<=acx (x 1) (x 4) (x 5) (x 6) db dt du ix back jj:=le_max_left _ _
   constructor
   ·by_contra! fail
    obtain⟨w0,w1,w2,w3,w4,w5,w6,w7,w8,w9,w10,w11⟩:=fail
    rcases extra with lo|⟨j,lo,cap,mid,middle,jS,fit79,work79⟩
    ·unfold jH at lo
     have wr10:-2786557440+8960*x 1+6912*back-380160*x 4-294336*x 5-40199*x 6-588800*db+481792*dt-15872*du+552960*ix-40896*jj<=acx (x 1) (x 4) (x 5) (x 6) db dt du ix back jj:=le_trans (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)
     have pay80:=paylo lo
     unfold uwR kH nJ jH at pay80
     norm_num at pay80
     have px9:-52592103268+73007*max 0 ((x 5)-jj)+35972*max 0 (x 6)+165851*(x 1)+12429*back+36223*(x 4)-213620*(x 5)-242471*(x 6)-207405*db-733720*dt-178281*du-456000*ix+330636*jj<=acx (x 1) (x 4) (x 5) (x 6) db dt du ix back jj:=(le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_left _ _)) (le_max_left _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _))
     simp only[max_eq_right (sub_nonneg.mpr Jm),max_eq_right n3] at px9
     have px11:-44423403463+58588*max 0 ((x 5)-jj)+24938*max 0 (x 6)+141373*(x 1)+10125*back+35731*(x 4)-160765*(x 5)-204611*(x 6)-181493*db-616502*dt-151499*du-384000*ix+262310*jj<=acx (x 1) (x 4) (x 5) (x 6) db dt du ix back jj:=(le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_left _ _)) (le_max_left _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _))
     simp only[max_eq_right (sub_nonneg.mpr Jm),max_eq_right n3] at px11
     obtain⟨_,_,_,_,_,_,w11r6,_⟩:=w11
     linarith only[ut,A0,gate.aLp,n0,n1,n3,p9,kM,p11,p12,mI,kJ,lH,second,i0,c,p,Ov,j0,l0,Gb,G,w3,w11r6,pay80,px9,px11]
    ·unfold jH at lo cap
     unfold uwR kH nJ jH at mid middle jS fit79 work79
     linarith only[lo,work79,w3,wr,G,Gb,l0,j0,Ov,A0,ut,tier,gate.crossFour73,cap,s,c,lH,kJ,kU,mI,p12,p11,kM,p9,p8,n3,n1,n0]
   ·rcases extra with lo|⟨j,lo,cap,mid,middle,jS,fit79,work79⟩
    ·unfold jH at lo
     linarith only[A0,n0,p9,p11,mI,kJ,lH,lG,sf,basic,second,b0,u0,dx,c,p,Ov,Jd,Ln,g0,G,nn,lo,gate.aLp,mv.sn,mv.ha,fit.range]
    ·unfold jH at lo cap
     unfold uwR kH nJ jH at mid middle jS fit79 work79
     linarith only[A0,n0,p9,p11,mI,kJ,lH,lG,b0,d0,u0,dx,c,p,Ov,Ln,g0,G,nn,cap,jS,fit79,work79,gate.aLp,mv.sn,mv.ha,fit.size,fit.range]

private theorem iGU{x:ℕ→ℚ}{z back:ℚ}(base:bP7 x z)(gate:Xu x z)
 (q:cb3 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10)
   (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6)):aei x z:=by
 have row:=base.row
 obtain⟨n0,n1,n3,p8,p9,kM,p11,p12,mI,kU,kJ,lH,lG,odd,_,_,_,s⟩:=row
 unfold lZ.uhg at n0
 unfold lZ.uhV at n1
 unfold lZ.uhZ at n3
 unfold lZ.uhN at p8
 unfold lZ.uhl at p9
 unfold lZ.uhW at kM
 unfold lZ.uhP at p11
 unfold lZ.uhX at p12
 unfold lZ.uhh at mI
 unfold lZ.uhY at kU
 unfold lZ.uhi at kJ
 unfold lZ.uhj at lH
 unfold lZ.uhk at lG
 unfold akC kH at s
 obtain⟨b0,sm,jm,jle,jcap,pair,bbT,payF,bWj,f80,w80⟩:=q
 constructor
 ·rcases pair with pair|pair<;>linarith only[n0,n3,p8,p9,kM,p11,kJ,lG,b0,jle,gate.short41b,pair,payF,sm,f80]
 ·rcases pair with pair|pair<;>linarith only[n0,n1,p8,p9,kM,p11,kJ,lG,b0,jle,gate.wr72,pair,payF,f80]
 ·rcases pair with pair|pair<;>linarith only[n3,p8,p9,kM,p11,kJ,lG,b0,jle,gate.crossFour68,pair,bbT,payF,f80,sm]
 ·rcases pair with pair|pair<;>linarith only[n0,n1,p8,p9,kM,p11,kJ,lG,b0,jle,gate.wr72,pair,payF,n3,gate.short41b,sm,f80]
 ·rcases pair with pair|pair<;>linarith only[n0,n1,p8,p9,kM,p11,kJ,lG,b0,jle,gate.crossPlus73,pair,payF,f80,gate.wr72]
 ·rcases pair with pair|pair<;>linarith only[n3,p8,p9,kM,p11,kJ,lG,b0,jle,gate.crossFour68,pair,bbT,payF,f80]
 ·rcases pair with pair|pair<;>linarith only[n3,p8,p9,kM,p11,kJ,lG,b0,jle,gate.crossFour68,pair,bbT,payF,f80,sm]
 ·rcases pair with pair|pair<;>linarith only[n0,n3,p8,p9,kM,p11,kJ,lG,b0,jle,gate.short41b,pair,payF,f80,jcap]
 ·rcases pair with pair|pair<;>linarith only[n0,p9,kM,kJ,lG,b0,jle,gate.short41b,gate.crossFour68,gate.crossFour73,pair,payF,f80,p8,p11,gate.crossPlus73,sm]
 ·rcases pair with pair|pair<;>linarith only[n3,p9,kM,kJ,lG,b0,jle,gate.short41b,pair,bbT,payF,f80,sm]
 ·have pm:x 6<=max (max 0 (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19)):=le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)
  rcases pair with pair|pair<;>linarith only[n0,n1,p8,p9,kM,p11,kJ,lG,b0,jle,gate.wr72,pair,payF,pm,f80]
 ·left;rcases pair with pair|pair<;>linarith only[n0,p9,kM,kJ,lG,b0,jle,gate.short41b,gate.crossFour68,gate.crossFour73,pair,payF,f80,p8,p11,gate.crossPlus73,sm]
private theorem iz1{x:ℕ→ℚ}{z ee db dt du ix sl back lI:ℚ}
 (gate:Xu x z)(mv:al5 x z ee db dt du ix sl back)(bound:du<=db)(boost0:0<=lI)
 (q:cb3 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10)
   (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6)):
   Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back lI:=by
 have row:=mv.core.row
 obtain⟨n0,n1,n3,p8,p9,kM,p11,p12,mI,kU,kJ,lH,lG,odd,_,_,_,s⟩:=row
 unfold lZ.uhg at n0
 unfold lZ.uhV at n1
 unfold lZ.uhZ at n3
 unfold lZ.uhN at p8
 unfold lZ.uhl at p9
 unfold lZ.uhW at kM
 unfold lZ.uhP at p11
 unfold lZ.uhX at p12
 unfold lZ.uhh at mI
 unfold lZ.uhY at kU
 unfold lZ.uhi at kJ
 unfold lZ.uhj at lH
 unfold lZ.uhk at lG
 unfold akC kH at s
 obtain⟨b0,sm,jm,jle,jcap,pair,bbT,payF,bWj,f80,w80⟩:=q
 have nn:0<=aft (x 1) (x 4) (x 5) (x 6) back:=le_max_left _ _
 refine⟨aMY mv.dn mv.tn ?_,?_,?_,?_⟩
 ·rcases pair with pair|pair<;>linarith only[n0,kM,kJ,lG,b0,jle,gate.short41b,gate.crossFour68,gate.crossFour73,pair,mv.un,mv.Ov.low,mv.sn,mv.ht,mv.ha,mv.hm,bbT,payF,sm,f80]
 ·rcases pair with pair|pair<;>linarith only[n1,p8,p9,kM,p11,kJ,lG,b0,jle,gate.short41b,pair,mv.dn,mv.tn,mv.un,bbT,payF,sm]
 ·intro _ _ _ _;left;rcases pair with pair|pair<;>linarith only[n1,n3,p8,p9,kM,p11,kJ,lG,b0,jle,pair,mv.dn,mv.tn,mv.un,bbT,bWj,f80,nn,sm,w80]
 ·intro j l g jn jt jo ln lm gn gm work
  have ww:0<=acx (x 1) (x 4) (x 5) (x 6) db dt du ix back j:=le_max_left _ _
  constructor
  ·right;right;right;right;right;left;rcases pair with pair|pair
   ·linarith only[n0,n1,n3,p8,kM,p11,kJ,lG,b0,jle,pair,mv.Ov.low,boost0,mv.sn,bound,mv.ha,bbT,bWj,jn,ww,work,gm,gn,ln,gate.short41b,gate.crossFour68,sm,mv.dn,mv.un,mv.ht,w80]
   ·linarith only[boost0,p8,kM,p11,kJ,lG,b0,bWj,f80,jn,lm,gm,work,ww,pair,gate.short41b,mv.dn,mv.tn,mv.un,mv.sn,mv.si,mv.ha,mv.bn,w80]
  ·rcases pair with pair|pair<;>linarith only[n0,n3,p8,p9,kM,p11,kJ,lG,b0,jle,gate.short41b,pair,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,payF,bWj,jn,sm,f80,w80]
theorem mHJ{x:ℕ→ℚ}{z back heavy:ℚ}(base:bP7 x z)(geo:Geo74 x)(gate:Xu x z)
 (pr:eyZ x z 0 0 back 0 0 heavy):aei x z:=by
 have b:=base.uii
 rcases pr with pr|pr
 case inr=>exact iGU base gate pr
 rcases or_comm.mp pr with ⟨ri,le,w|w⟩|pr
 ·exact jUK geo gate b ri le w
 ·exact jUO geo gate b ri le w
 rcases pr with ⟨ri,le,⟨_,w⟩|⟨m,P,ne,lev,_,g,_,other⟩⟩|⟨ri,le,alt75⟩
 ·obtain⟨sel,joint,cr,xr,sr,mix,band,_,⟨prices,rich80⟩,_,aeP,jw,_,spduo,TF⟩:=w
  cases sel with
  | psi=>exact mI1 geo gate b ri le joint cr xr sr mix band prices aeP spduo TF
  | aux=>exact mI0 geo gate b ri le joint cr xr sr mix band prices aeP spduo TF
  | skip=>exact mI2 geo gate b ri le joint cr xr sr mix band prices aeP jw spduo TF
 ·cases m with
  | even=>exact False.elim (ne rfl)
  | g =>
   have w:=(g rfl).2
   rcases lev with rfl|rfl|rfl|rfl|rfl|rfl|rfl
   ·obtain⟨sel,joint,cr,xr,sr,mix,band,_,⟨prices,rich80⟩,_,aeP,jw,_,spduo,TF⟩:=w
    cases sel with
    | psi=>exact mJa geo gate b ri le joint cr xr sr mix band prices aeP jw spduo TF
    | aux=>exact mI9 geo gate b ri le joint cr xr sr mix band prices aeP spduo TF
    | skip=>exact mJb geo gate b ri le joint cr xr sr mix band prices aeP jw spduo TF
   ·obtain⟨sel,joint,cr,xr,sr,mix,band,_,⟨prices,rich80⟩,_,aeP,jw,_,spduo,TF⟩:=w
    cases sel with
    | psi=>exact mJg geo gate b ri le joint cr xr sr mix band prices aeP jw spduo TF
    | aux=>exact mJf geo gate b ri le joint cr xr sr mix band prices aeP spduo TF
    | skip=>exact mJh geo gate b ri le joint cr xr sr mix band prices aeP jw spduo TF
   ·obtain⟨sel,joint,cr,xr,sr,mix,band,_,⟨prices,rich80⟩,_,aeP,jw,_,spduo,TF⟩:=w
    cases sel with
    | psi=>exact mIY geo gate b ri le joint cr xr sr mix band prices aeP jw spduo TF
    | aux=>exact mIX geo gate b ri le joint cr xr sr mix band prices aeP spduo TF
    | skip=>exact mIZ geo gate b ri le joint cr xr sr mix band prices aeP jw spduo TF
   ·obtain⟨sel,joint,cr,xr,sr,mix,band,_,⟨prices,rich80⟩,_,aeP,jw,_,spduo,TF⟩:=w
    cases sel with
    | psi=>exact mI7 geo gate b ri le joint cr xr sr mix band prices aeP spduo TF
    | aux=>exact mI6 geo gate b ri le joint cr xr sr mix band prices aeP spduo TF
    | skip=>exact mI8 geo gate b ri le joint cr xr sr mix band prices aeP jw spduo TF
   ·obtain⟨sel,joint,cr,xr,sr,mix,band,_,⟨prices,rich80⟩,_,aeP,jw,_,spduo,TF⟩:=w
    cases sel with
    | psi=>exact mJd geo gate b ri le joint cr xr sr mix band prices aeP spduo TF
    | aux=>exact mJc geo gate b ri le joint cr xr sr mix band prices aeP spduo TF
    | skip=>exact mJe geo gate b ri le joint cr xr sr mix band prices aeP jw spduo TF
   ·obtain⟨sel,joint,cr,xr,sr,mix,band,_,⟨prices,rich80⟩,_,aeP,jw,_,spduo,TF⟩:=w
    cases sel with
    | psi=>exact mIV geo gate b ri le joint cr xr sr mix band prices aeP spduo TF
    | aux=>exact mIU geo gate b ri le joint cr xr sr mix band prices aeP spduo TF
    | skip=>exact mIW geo gate b ri le joint cr xr sr mix band prices aeP spduo TF
   ·obtain⟨sel,joint,cr,xr,sr,mix,band,_,⟨prices,rich80⟩,_,aeP,jw,_,spduo,TF⟩:=w
    cases sel with
    | psi=>exact mI4 geo gate b ri le joint cr xr sr mix band prices aeP jw spduo TF
    | aux=>exact mI3 geo gate b ri le joint cr xr sr mix band prices aeP spduo TF
    | skip=>exact mI5 geo gate b ri le joint cr xr sr mix band prices aeP jw spduo TF
  | a =>
   have w:=other (by decide)
   rcases lev with rfl|rfl|rfl|rfl|rfl|rfl|rfl
   ·exact jUz geo gate b ri le w
   ·exact jUA geo gate b ri le w
   ·exact jcv geo gate b ri le w
   ·exact jcw geo gate b ri le w
   ·exact jcx geo gate b ri le w
   ·exact mHs geo gate b ri le w
   ·exact mHt geo gate b ri le w
  | p =>
   have w:=other (by decide)
   rcases lev with rfl|rfl|rfl|rfl|rfl|rfl|rfl
   ·exact jUP geo gate b ri le w
   ·exact jUQ geo gate b ri le w
   ·exact jcL geo gate b ri le w
   ·exact jcM geo gate b ri le w
   ·exact jcN geo gate b ri le w
   ·exact mJ5 geo gate b ri le w
   ·exact mJ6 geo gate b ri le w
  | f =>
   have w:=other (by decide)
   rcases lev with rfl|rfl|rfl|rfl|rfl|rfl|rfl
   ·exact jUL geo gate b ri le w
   ·exact jUM geo gate b ri le w
   ·exact eDb geo gate b ri le w
   ·exact jcJ geo gate b ri le w
   ·exact jcK geo gate b ri le w
   ·exact mIS geo gate b ri le w
   ·exact mIT geo gate b ri le w
 ·rcases alt75 with rr|⟨P,lev,⟨_,aux⟩,w⟩
  ·exact iGT base gate ri rr
  rcases lev with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  ·exact mIP geo gate b ri le aux w
  ·exact mIR geo gate b ri le aux w
  ·exact mIM geo gate b ri le aux w
  ·exact mIO geo gate b ri le aux w
  ·exact mIQ geo gate b ri le aux w
  ·exact mIL geo gate b ri le aux w
  ·exact mIN geo gate b ri le aux w
theorem mGZ{x:ℕ→ℚ}{z ee db dt du ix sl back lI heavy:ℚ}
 (geo:Geo74 x)(gate:Xu x z)(fit:aei x z)(low:x 4+x 5<=20272)(crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<285150000000)(mv:al5 x z ee db dt du ix sl back)(bound:du<=db)
  (boost0:0<=lI)(boostT:lI<=50*dt)
 (hHeavy:0<=heavy)(hL81:heavy<=x 5)(pr:eyZ x z db (2*dt+du) back dt lI heavy):
   aS2 (x 1) (x 4) (x 5) (x 6) db dt du ix back lI heavy:=by
 rcases pr with pr|pr
 case inr=>exact Price72.aq4 hHeavy <| iz1 gate mv bound boost0 pr
 rcases or_comm.mp pr with ⟨ri,le,w|w⟩|pr
 ·exact Price72.aq4 hHeavy <| i9V geo gate fit mv bound boost0 boostT ri le w
 ·exact Price72.aq4 hHeavy <| i9Y geo gate fit mv bound boost0 boostT ri le w
 rcases pr with ⟨ri,le,⟨_,w⟩|⟨m,P,ne,lev,_,g,_,other⟩⟩|⟨ri,le,alt75⟩
 ·obtain⟨sel,joint,cr,xr,sr,mix,band,_,⟨prices,rich80⟩,_,aeP,jw,_,spduo,TF⟩:=w
  cases sel with
  | psi=>exact Price72.aq4 hHeavy <| l3X geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices aeP spduo TF
  | aux=>exact Price72.aq4 hHeavy <| l3W geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices aeP spduo TF
  | skip=>exact Price72.aq4 hHeavy <| l3Y geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices aeP spduo TF
 ·cases m with
  | even=>exact False.elim (ne rfl)
  | g =>
   have w:=(g rfl).2
   rcases lev with rfl|rfl|rfl|rfl|rfl|rfl|rfl
   ·obtain⟨sel,joint,cr,xr,sr,mix,band,_,⟨prices,rich80⟩,_,aeP,jw,⟨_,cut326⟩,spduo,TF⟩:=w
    cases sel with
    | psi=>exact l36 geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band (cut326 rfl) hHeavy hL81 prices rich80 aeP jw spduo TF
    | aux=>exact Price72.aq4 hHeavy <| l35 geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices aeP spduo TF
    | skip=>exact Price72.aq4 hHeavy <| l37 geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band (cut326 rfl) prices aeP jw spduo TF
   ·obtain⟨sel,joint,cr,xr,sr,mix,band,_,⟨prices,rich80⟩,_,aeP,jw,_,spduo,TF⟩:=w
    cases sel with
    | psi=>exact l4c geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band hHeavy hL81 prices rich80 aeP jw spduo TF
    | aux=>exact Price72.aq4 hHeavy <| l4b geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices aeP spduo TF
    | skip=>exact l4d geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band hHeavy prices rich80 aeP jw spduo TF
   ·obtain⟨sel,joint,cr,xr,sr,mix,band,_,⟨prices,rich80⟩,_,aeP,jw,_,spduo,TF⟩:=w
    cases sel with
    | psi=>exact l3U geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band hHeavy hL81 prices rich80 aeP jw spduo TF
    | aux=>exact Price72.aq4 hHeavy <| l3T geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices aeP spduo TF
    | skip=>exact Price72.aq4 hHeavy <| l3V geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices aeP jw spduo TF
   ·obtain⟨sel,joint,cr,xr,sr,mix,band,_,⟨prices,rich80⟩,_,aeP,jw,_,spduo,TF⟩:=w
    cases sel with
    | psi=>exact l33 geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band hHeavy prices rich80 aeP jw spduo TF
    | aux=>exact l32 geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band hHeavy prices rich80 aeP spduo TF
    | skip=>exact l34 geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band hHeavy prices rich80 aeP jw spduo TF
   ·obtain⟨sel,joint,cr,xr,sr,mix,band,_,⟨prices,rich80⟩,_,aeP,jw,_,spduo,TF⟩:=w
    cases sel with
    | psi=>exact Price72.aq4 hHeavy <| l39 geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices aeP jw spduo TF
    | aux=>exact Price72.aq4 hHeavy <| l38 geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices aeP spduo TF
    | skip=>exact Price72.aq4 hHeavy <| l4a geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices aeP jw spduo TF
   ·obtain⟨sel,joint,cr,xr,sr,mix,band,_,⟨prices,rich80⟩,_,aeP,jw,_,spduo,TF⟩:=w
    cases sel with
    | psi=>exact Price72.aq4 hHeavy <| l3R geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices aeP jw spduo TF
    | aux=>exact Price72.aq4 hHeavy <| l3Q geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices aeP spduo TF
    | skip=>exact Price72.aq4 hHeavy <| l3S geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices aeP jw spduo TF
   ·obtain⟨sel,joint,cr,xr,sr,mix,band,_,⟨prices,rich80⟩,_,aeP,jw,_,spduo,TF⟩:=w
    cases sel with
    | psi=>exact Price72.aq4 hHeavy <| l30 geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices aeP jw spduo TF
    | aux=>exact Price72.aq4 hHeavy <| l3Z geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices aeP spduo TF
    | skip=>exact Price72.aq4 hHeavy <| l31 geo gate fit mv bound boost0 boostT ri le joint cr xr sr mix band prices aeP spduo TF
  | a =>
   have w:=other (by decide)
   rcases lev with rfl|rfl|rfl|rfl|rfl|rfl|rfl
   ·exact Price72.aq4 hHeavy <| i9R geo gate fit mv bound boost0 boostT ri le w
   ·exact i9S geo gate fit mv bound boost0 boostT ri le hHeavy hL81 w
   ·exact Price72.aq4 hHeavy <| l3p geo gate fit mv bound boost0 boostT ri le w
   ·exact Price72.aq4 hHeavy <| l3r geo gate fit mv bound boost0 boostT ri le w
   ·exact Price72.aq4 hHeavy <| l3s geo gate fit mv bound boost0 boostT ri le w
   ·exact Price72.aq4 hHeavy <| l3o geo gate fit mv bound boost0 boostT ri le w
   ·exact Price72.aq4 hHeavy <| l3q geo gate fit mv bound boost0 boostT ri le w
  | p =>
   have w:=other (by decide)
   rcases lev with rfl|rfl|rfl|rfl|rfl|rfl|rfl
   ·exact i9Z geo gate fit mv bound boost0 boostT ri le hHeavy hL81 w
   ·exact i90 geo gate fit mv bound boost0 boostT ri le hHeavy hL81 w
   ·exact l4p geo gate fit mv bound boost0 boostT ri le hHeavy hL81 w
   ·exact Price72.aq4 hHeavy <| l4r geo gate fit mv bound boost0 boostT ri le w
   ·exact Price72.aq4 hHeavy <| l4s geo gate fit mv bound boost0 boostT ri le w
   ·exact Price72.aq4 hHeavy <| l4o geo gate fit mv bound boost0 boostT ri le w
   ·exact Price72.aq4 hHeavy <| l4q geo gate fit mv bound boost0 boostT ri le w
  | f =>
   have w:=other (by decide)
   rcases lev with rfl|rfl|rfl|rfl|rfl|rfl|rfl
   ·exact i9W geo gate fit mv bound boost0 boostT ri le hHeavy w
   ·exact i9X geo gate fit mv bound boost0 boostT ri le hHeavy w
   ·exact Price72.aq4 hHeavy <| hV9 geo gate fit mv bound boost0 boostT ri le w
   ·exact Price72.aq4 hHeavy <| l3O geo gate fit mv bound boost0 boostT ri le w
   ·exact Price72.aq4 hHeavy <| l3P geo gate fit mv bound boost0 boostT ri le w
   ·exact Price72.aq4 hHeavy <| l3M geo gate fit mv bound boost0 boostT ri le w
   ·exact Price72.aq4 hHeavy <| l3N geo gate fit mv bound boost0 boostT ri le w
 ·rcases alt75 with rr|⟨P,lev,⟨_,aux⟩,w⟩
  ·exact Price72.aq4 hHeavy <| isV gate fit mv bound boost0 rr
  rcases lev with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  ·exact Price72.aq4 hHeavy <| l3J geo gate fit mv bound boost0 boostT ri le w
  ·exact Price72.aq4 hHeavy <| l3L geo gate fit mv bound boost0 boostT ri le aux w
  ·exact Price72.aq4 hHeavy <| l2Q geo gate fit mv bound boost0 boostT ri le aux w
  ·exact Price72.aq4 hHeavy <| l3I geo gate fit mv bound boost0 boostT ri le w
  ·exact Price72.aq4 hHeavy <| l3K geo gate fit mv bound boost0 boostT ri le w
  ·exact Price72.aq4 hHeavy <| l2P geo gate fit mv bound boost0 boostT ri le w
  ·exact Price72.aq4 hHeavy <| l3H geo gate fit mv bound boost0 boostT ri le w
variable {x:ℕ→ℚ}{z back:ℚ}
theorem lkK{P:ℤ}(hp:128<=P)(level:uwV P)(geo74:Geo74 x)(gate:Xu x z)(b:apm x z)(ri:ufj x)(le:afU x)
  (ep73:P=128){heavy:ℚ}(w:uiR .f P 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23) heavy):aku x z:=by
 subst P
 exact(eDb geo74 gate b ri le w).hTS b.n3
end ProximityPrize.SubmissionBinaryLower.ucl
