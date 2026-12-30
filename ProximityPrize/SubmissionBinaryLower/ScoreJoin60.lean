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
open ube ube.MY BetaKernel.Table uga.Frame
set_option maxRecDepth 16000
set_option maxHeartbeats 90000000
private theorem K4 {x:ℕ->ℚ} {z back:ℚ} (base:EXy x z) (gate:AMn x z)
 (FWI:upy x) (le:uo1 x) (q:IaQ x z 0 0 back):AZj x z:=by
 have row:=base.row
 have AYr:=FWk row
 obtain ⟨n0,n1,n3,p8,p9,Nh,Ns,Tb,PE,OY,NI,Ox,Oa,odd,_,_,_,s⟩:=row
 unfold terminalSmall.uhg at n0
 unfold terminalSmall.uhV at n1
 unfold terminalSmall.uhZ at n3
 unfold terminalSmall.uhN at p8
 unfold terminalSmall.uhl at p9
 unfold terminalSmall.uhW at Nh
 unfold terminalSmall.uhP at Ns
 unfold terminalSmall.uhX at Tb
 unfold terminalSmall.uhh at PE
 unfold terminalSmall.uhY at OY
 unfold terminalSmall.uhi at NI
 unfold terminalSmall.uhj at Ox
 unfold terminalSmall.uhk at Oa
 unfold Azt Nc at s
 obtain ⟨top,PI,FzP,sf,spanRow,workRow,flare,extra⟩:=q
 unfold uwR Nc QY LV at PI sf FzP spanRow workRow
 unfold LV at top
 unfold upy Nc QY LV at FWI
 unfold uo1 Nc QY LV at le
 norm_num at PI sf FzP spanRow workRow
 have b0:0<=(0:ℚ):=le_rfl
 have d0:=b0
 rcases AYr with cc|⟨c,p,bb⟩
 .constructor
  .rcases extra with ⟨cl,ca,cb⟩|⟨jr,cl,jh,mr,mm,ca,cb⟩
   .unfold LV at cl
    unfold uwR Nc QY LV at ca cb
    linarith only[n0,n3,p9,Nh,Ns,PE,NI,Ox,Oa,odd,cc,gate.AEZ,top,gate.APS,b0,d0,PI,n1,p8,Tb,OY,s,sf,FzP,spanRow,workRow,gate.AAk,gate.AM3,gate.Azd,gate.AP7,gate.A5c,gate.AZF,gate.BSB,gate.AMo,gate.AMw,gate.Asj,gate.ATI,gate.AY1,gate.AhO,gate.AOL,gate.Fk7,gate.Epq,gate.DzX,gate.Fk8,gate.Bce,gate.Fk9,gate.CRF,gate.CWW,gate.Ibx,gate.BmK,gate.EGf,gate.OyS,gate.A5f,gate.Orw,gate.Orx,gate.BQn,FWI,base.hz,base.Ac6,base.Rl,le,cl,ca,cb]
   .unfold LV at cl jh
    unfold uwR Nc QY LV at mr mm ca cb
    linarith only[n0,n3,p9,Nh,Ns,PE,NI,Ox,Oa,odd,cc,gate.AEZ,top,gate.APS,b0,d0,PI,n1,p8,Tb,OY,s,sf,FzP,spanRow,workRow,gate.AAk,gate.AM3,gate.Azd,gate.AP7,gate.A5c,gate.AZF,gate.BSB,gate.AMo,gate.AMw,gate.Asj,gate.ATI,gate.AY1,gate.AhO,gate.AOL,gate.Fk7,gate.Epq,gate.DzX,gate.Fk8,gate.Bce,gate.Fk9,gate.CRF,gate.CWW,gate.Ibx,gate.BmK,gate.EGf,gate.OyS,gate.A5f,gate.Orw,gate.Orx,gate.BQn,FWI,base.hz,base.Ac6,base.Rl,le,cl,jh,mr,mm,ca,cb]
  .linarith only[n0,n1,p9,Nh,Ns,PE,NI,Ox,Oa,top,sf,cc,gate.AAk,gate.APS]
  .linarith only[n0,n1,n3,p8,p9,Nh,Ns,PE,NI,Ox,top,cc,gate.ATI,sf]
  .linarith only[PI,gate.APS,top,PE,odd,Ns,gate.AAk,Oa,cc,Nh,n0,Ox,p9,sf,NI,n1,n3,p8,Tb,OY,s,b0,d0,FzP,spanRow,workRow,gate.AM3,gate.Azd,gate.AP7,gate.A5c,gate.AZF,gate.BSB,gate.AMo,gate.AMw,gate.Asj,gate.AEZ,gate.ATI,gate.AY1,gate.AhO,gate.AOL,gate.Fk7,gate.Epq,gate.DzX,gate.Fk8,gate.Bce,gate.Fk9,gate.CRF,gate.CWW,gate.Ibx,gate.BmK,gate.EGf,gate.OyS,gate.A5f,gate.Orw,gate.Orx,gate.BQn,FWI,base.hz,base.Ac6,base.Rl]
  .linarith only[n0,n1,p9,Nh,Ns,PE,NI,Ox,Oa,top,cc,gate.APS,gate.AEZ,sf]
  .linarith only[n0,n1,n3,p9,Nh,Ns,PE,NI,Ox,Oa,top,cc,gate.ATI,sf]
  .linarith only[n0,n3,p9,Nh,Ns,PE,NI,Ox,Oa,top,cc,gate.APS,gate.ATI,sf]
  .rcases extra with ⟨cl,ca,cb⟩|⟨jr,cl,jh,mr,mm,ca,cb⟩
   .unfold LV at cl
    unfold uwR Nc QY LV at ca cb
    linarith only[n0,p9,Nh,Ns,PE,NI,Ox,Oa,odd,cc,gate.AMo,gate.AOL,top,gate.AZF,b0,d0,PI,n1,n3,p8,Tb,OY,s,sf,FzP,spanRow,workRow,gate.AAk,gate.AM3,gate.Azd,gate.AP7,gate.APS,gate.A5c,gate.BSB,gate.AMw,gate.Asj,gate.AEZ,gate.ATI,gate.AY1,gate.AhO,gate.Fk7,gate.Epq,gate.DzX,gate.Fk8,gate.Bce,gate.Fk9,gate.CRF,gate.CWW,gate.Ibx,gate.BmK,gate.EGf,gate.OyS,gate.A5f,gate.Orw,gate.Orx,gate.BQn,FWI,base.hz,base.Ac6,base.Rl,le,cl,ca,cb]
   .unfold LV at cl jh
    unfold uwR Nc QY LV at mr mm ca cb
    linarith only[n0,p9,Nh,Ns,PE,NI,Ox,Oa,odd,cc,gate.AMo,gate.AOL,top,gate.AZF,b0,d0,PI,n1,n3,p8,Tb,OY,s,sf,FzP,spanRow,workRow,gate.AAk,gate.AM3,gate.Azd,gate.AP7,gate.APS,gate.A5c,gate.BSB,gate.AMw,gate.Asj,gate.AEZ,gate.ATI,gate.AY1,gate.AhO,gate.Fk7,gate.Epq,gate.DzX,gate.Fk8,gate.Bce,gate.Fk9,gate.CRF,gate.CWW,gate.Ibx,gate.BmK,gate.EGf,gate.OyS,gate.A5f,gate.Orw,gate.Orx,gate.BQn,FWI,base.hz,base.Ac6,base.Rl,le,cl,jh,mr,mm,ca,cb]
  .linarith only[n0,n1,p9,Nh,Ns,PE,NI,Ox,Oa,odd,FWI,cc,top,gate.ATI,b0,d0,PI]
  .linarith only[n0,n3,p9,Nh,Ns,PE,NI,Ox,Oa,odd,cc,gate.AMo,top,gate.APS,b0,d0,PI]
  .have pm:0<=max (max 0 (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19)):=le_trans (le_max_left _ _) (le_max_left _ _)
   linarith only[n0,n1,p9,Nh,Ns,PE,NI,Ox,Oa,odd,cc,gate.AOL,top,gate.AM3,b0,d0,PI,pm,n3,p8,Tb,OY,s,sf,FzP,spanRow,workRow,gate.AAk,gate.Azd,gate.AP7,gate.APS,gate.A5c,gate.AZF,gate.BSB,gate.AMo,gate.AMw,gate.Asj,gate.AEZ,gate.ATI,gate.AY1,gate.AhO,gate.Fk7,gate.Epq,gate.DzX,gate.Fk8,gate.Bce,gate.Fk9,gate.CRF,gate.CWW,gate.Ibx,gate.BmK,gate.EGf,gate.OyS,gate.A5f,gate.Orw,gate.Orx,gate.BQn,FWI,base.hz,base.Ac6,base.Rl]
  .left;linarith only[Ox,Nh,n0,top,n3,odd,Ns,n1,NI,Oa,cc,sf,gate.APS,p9,PE]
 .unfold terminalSmall.umR at c
  unfold terminalSmall.utU at p
  constructor
  .rcases extra with ⟨cl,ca,cb⟩|⟨jr,cl,jh,mr,mm,ca,cb⟩
   .unfold LV at cl
    unfold uwR Nc QY LV at ca cb
    linarith only[n0,n3,p9,Nh,Ns,PE,NI,Ox,Oa,gate.AEZ,top,gate.APS,c,p,bb,b0,d0,PI,n1,p8,Tb,OY,odd,s,sf,FzP,spanRow,workRow,gate.AAk,gate.AM3,gate.Azd,gate.AP7,gate.A5c,gate.AZF,gate.BSB,gate.AMo,gate.AMw,gate.Asj,gate.ATI,gate.AY1,gate.AhO,gate.AOL,gate.Fk7,gate.Epq,gate.DzX,gate.Fk8,gate.Bce,gate.Fk9,gate.CRF,gate.CWW,gate.Ibx,gate.BmK,gate.EGf,gate.OyS,gate.A5f,gate.Orw,gate.Orx,gate.BQn,FWI,base.hz,base.Ac6,base.Rl,le,cl,ca,cb]
   .unfold LV at cl jh
    unfold uwR Nc QY LV at mr mm ca cb
    linarith only[n0,n3,p9,Nh,Ns,PE,NI,Ox,Oa,gate.AEZ,top,gate.APS,c,p,bb,b0,d0,PI,n1,p8,Tb,OY,odd,s,sf,FzP,spanRow,workRow,gate.AAk,gate.AM3,gate.Azd,gate.AP7,gate.A5c,gate.AZF,gate.BSB,gate.AMo,gate.AMw,gate.Asj,gate.ATI,gate.AY1,gate.AhO,gate.AOL,gate.Fk7,gate.Epq,gate.DzX,gate.Fk8,gate.Bce,gate.Fk9,gate.CRF,gate.CWW,gate.Ibx,gate.BmK,gate.EGf,gate.OyS,gate.A5f,gate.Orw,gate.Orx,gate.BQn,FWI,base.hz,base.Ac6,base.Rl,le,cl,jh,mr,mm,ca,cb]
  .linarith only[c,NI,Tb,p9,gate.APS,OY,Ns,Ox,top,n1,gate.AAk,Nh,PE,n0,bb,sf]
  .linarith only[n0,n1,n3,p9,Nh,Ns,NI,Ox,Oa,top,c,p,bb,gate.ATI,sf]
  .linarith only[bb,NI,PI,n0,Ns,Nh,PE,top,gate.AAk,sf,Tb,p9,OY,Ox,gate.APS,c,n1,n3,p8,Oa,odd,s,b0,d0,FzP,spanRow,workRow,gate.AM3,gate.Azd,gate.AP7,gate.A5c,gate.AZF,gate.BSB,gate.AMo,gate.AMw,gate.Asj,gate.AEZ,gate.ATI,gate.AY1,gate.AhO,gate.AOL,gate.Fk7,gate.Epq,gate.DzX,gate.Fk8,gate.Bce,gate.Fk9,gate.CRF,gate.CWW,gate.Ibx,gate.BmK,gate.EGf,gate.OyS,gate.A5f,gate.Orw,gate.Orx,gate.BQn,FWI,base.hz,base.Ac6,base.Rl,p]
  .linarith only[n0,n1,p9,Nh,Ns,NI,Ox,Oa,top,c,p,bb,gate.APS,gate.AEZ,sf]
  .linarith only[n0,n1,n3,p8,p9,Ns,Ox,Oa,top,c,p,bb,gate.ATI,sf]
  .linarith only[n0,n3,p8,p9,Ns,Ox,Oa,top,c,p,bb,gate.APS,gate.ATI,sf]
  .rcases extra with ⟨cl,ca,cb⟩|⟨jr,cl,jh,mr,mm,ca,cb⟩
   .unfold LV at cl
    unfold uwR Nc QY LV at ca cb
    linarith only[n0,p9,Nh,Ns,PE,NI,Ox,Oa,gate.AMo,gate.AOL,top,gate.AZF,c,p,bb,b0,d0,PI,n1,n3,p8,Tb,OY,odd,s,sf,FzP,spanRow,workRow,gate.AAk,gate.AM3,gate.Azd,gate.AP7,gate.APS,gate.A5c,gate.BSB,gate.AMw,gate.Asj,gate.AEZ,gate.ATI,gate.AY1,gate.AhO,gate.Fk7,gate.Epq,gate.DzX,gate.Fk8,gate.Bce,gate.Fk9,gate.CRF,gate.CWW,gate.Ibx,gate.BmK,gate.EGf,gate.OyS,gate.A5f,gate.Orw,gate.Orx,gate.BQn,FWI,base.hz,base.Ac6,base.Rl,le,cl,ca,cb]
   .unfold LV at cl jh
    unfold uwR Nc QY LV at mr mm ca cb
    linarith only[n0,p9,Nh,Ns,PE,NI,Ox,Oa,gate.AMo,gate.AOL,top,gate.AZF,c,p,bb,b0,d0,PI,n1,n3,p8,Tb,OY,odd,s,sf,FzP,spanRow,workRow,gate.AAk,gate.AM3,gate.Azd,gate.AP7,gate.APS,gate.A5c,gate.BSB,gate.AMw,gate.Asj,gate.AEZ,gate.ATI,gate.AY1,gate.AhO,gate.Fk7,gate.Epq,gate.DzX,gate.Fk8,gate.Bce,gate.Fk9,gate.CRF,gate.CWW,gate.Ibx,gate.BmK,gate.EGf,gate.OyS,gate.A5f,gate.Orw,gate.Orx,gate.BQn,FWI,base.hz,base.Ac6,base.Rl,le,cl,jh,mr,mm,ca,cb]
  .linarith only[n0,n1,p9,Nh,Ns,PE,NI,Ox,Oa,FWI,top,gate.ATI,c,p,bb,b0,d0,PI]
  .linarith only[n0,n3,p9,Nh,Tb,PE,NI,Ox,Oa,gate.AMo,top,gate.APS,c,p,bb,b0,d0,PI]
  .have pm:0<=max (max 0 (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19)):=le_trans (le_max_left _ _) (le_max_left _ _)
   linarith only[n0,n1,p9,Nh,Ns,PE,NI,Ox,Oa,gate.AOL,top,gate.AM3,c,p,bb,b0,d0,PI,pm,n3,p8,Tb,OY,odd,s,sf,FzP,spanRow,workRow,gate.AAk,gate.Azd,gate.AP7,gate.APS,gate.A5c,gate.AZF,gate.BSB,gate.AMo,gate.AMw,gate.Asj,gate.AEZ,gate.ATI,gate.AY1,gate.AhO,gate.Fk7,gate.Epq,gate.DzX,gate.Fk8,gate.Bce,gate.Fk9,gate.CRF,gate.CWW,gate.Ibx,gate.BmK,gate.EGf,gate.OyS,gate.A5f,gate.Orw,gate.Orx,gate.BQn,FWI,base.hz,base.Ac6,base.Rl]
  .left;linarith only[p9,n0,Ox,n1,gate.APS,PE,sf,top,Ns,c,Oa,OY,n3,Tb,bb]
private theorem K2 {x:ℕ->ℚ} {z ee db dt du ix sl back Ov:ℚ}
 (gate:AMn x z) (SP:AZj x z) (mv:A1i x z ee db dt du ix sl back) (ut:du<=db)
 (A0:0<=Ov) (ASk:Ov<=50*dt) (FWI:upy x) (le:uo1 x) (q:IaQ x z db dt back):
 Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back Ov:=by
 unfold upy Nc QY LV at FWI
 unfold uo1 Nc QY LV at le
 have cor:=mv.core.cor
 unfold url Nc QY LV at cor
 have ur0:=mv.AAS.low
 have row:=mv.core.row
 have AYr:=mv.AAS.MG row
 obtain ⟨n0,n1,n3,p8,p9,Nh,Ns,Tb,PE,OY,NI,Ox,Oa,odd,_,_,_,s⟩:=row
 unfold terminalSmall.uhg at n0
 unfold terminalSmall.uhV at n1
 unfold terminalSmall.uhZ at n3
 unfold terminalSmall.uhN at p8
 unfold terminalSmall.uhl at p9
 unfold terminalSmall.uhW at Nh
 unfold terminalSmall.uhP at Ns
 unfold terminalSmall.uhX at Tb
 unfold terminalSmall.uhh at PE
 unfold terminalSmall.uhY at OY
 unfold terminalSmall.uhi at NI
 unfold terminalSmall.uhj at Ox
 unfold terminalSmall.uhk at Oa
 unfold Azt Nc at s
 obtain ⟨top,PI,FzP,sf,spanRow,workRow,flare,extra⟩:=q
 unfold uwR Nc QY LV at PI FzP sf spanRow workRow flare
 unfold LV at top
 norm_num at PI FzP sf spanRow workRow flare
 have b0:=mv.dn
 have d0:=mv.tn
 have u0:=mv.un
 have i0:=mv.AAS.low
 have dx:x 9+2*ix+2<=x 1:=by linarith only[mv.hb,mv.sn]
 rcases AYr with AAS|⟨c,p,AAS⟩
 .refine ⟨B4q mv.tn ?_,?_,?_,?_⟩
  .rcases extra with ⟨lo,MG,_⟩|⟨j,lo,Kw,mid,middle,MG,_⟩
   .unfold LV at lo
    unfold uwR Nc QY LV at MG
    linarith only[gate.APS,NI,p8,n0,lo,odd,PE,PI,Ox,p9,MG,Nh,n3,Ns,n1,b0,AAS,gate.AAk,Tb,OY,Oa,s,top,sf,d0,FzP,spanRow,workRow,gate.AM3,gate.Azd,gate.AP7,gate.A5c,gate.AZF,gate.BSB,gate.AMo,gate.AMw,gate.Asj,gate.AEZ,gate.ATI,gate.AY1,gate.AhO,gate.AOL,gate.Fk7,gate.Epq,gate.DzX,gate.Fk8,gate.Bce,gate.Fk9,gate.CRF,gate.CWW,gate.Ibx,gate.BmK,gate.EGf,gate.OyS,gate.A5f,gate.Orw,gate.Orx,gate.BQn,SP.low,SP.high,SP.den,SP.Ay6,SP.size,SP.O1,SP.width,SP.range,SP.Bjy,SP.volume,SP.variation,mv.core.hz,mv.core.Ac6,mv.core.Rl,ut,A0,u0,i0,dx,mv.ha,mv.hb,mv.sn]
   .unfold LV at lo Kw
    unfold uwR Nc QY LV at MG mid middle
    linarith only[gate.AMw,p9,sf,AAS,Ns,n3,Kw,p8,n1,top,odd,Ox,PE,b0,PI,n0,NI,Nh,MG,Tb,OY,Oa,s,d0,FzP,spanRow,workRow,gate.AAk,gate.AM3,gate.Azd,gate.AP7,gate.APS,gate.A5c,gate.AZF,gate.BSB,gate.AMo,gate.Asj,gate.AEZ,gate.ATI,gate.AY1,gate.AhO,gate.AOL,gate.Fk7,gate.Epq,gate.DzX,gate.Fk8,gate.Bce,gate.Fk9,gate.CRF,gate.CWW,gate.Ibx,gate.BmK,gate.EGf,gate.OyS,gate.A5f,gate.Orw,gate.Orx,gate.BQn,SP.low,SP.high,SP.den,SP.Ay6,SP.size,SP.O1,SP.width,SP.range,SP.Bjy,SP.volume,SP.variation,mv.core.hz,mv.core.Ac6,mv.core.Rl,ut,A0,u0,i0,dx,mv.ha,mv.hb,mv.sn]
  .linarith only[n1,n3,p9,Nh,Ns,PE,NI,Ox,Oa,odd,AAS,i0,gate.AMo,top,gate.APS,b0,d0,PI]
  .intro db0 dt0 du0 ix0
   left
   have nn:0<=Atz (x 1) (x 4) (x 5) (x 6) back:=le_max_left _ _
   have ur:-2888591360+10240*x 1+3328*back-183040*x 4-129184*x 5-26050*x 6<=Atz (x 1) (x 4) (x 5) (x 6) back:=le_max_right _ _
   rcases extra with ⟨lo,cu0,MG⟩|⟨j,lo,Kw,mid,middle,cu0,MG⟩
   .unfold LV at lo
    unfold uwR Nc QY LV at MG cu0
    rcases mv.AAS.fst with ef|ef<;>linarith only[flare,n0,n1,n3,p9,Nh,Ns,PE,NI,Ox,Oa,odd,lo,sf,workRow,b0,i0,AAS,nn,gate.APS,p8,Tb,OY,s,top,PI,d0,FzP,spanRow,gate.AAk,gate.AM3,gate.Azd,gate.AP7,gate.A5c,gate.AZF,gate.BSB,gate.AMo,gate.AMw,gate.Asj,gate.AEZ,gate.ATI,gate.AY1,gate.AhO,gate.AOL,gate.Fk7,gate.Epq,gate.DzX,gate.Fk8,gate.Bce,gate.Fk9,gate.CRF,gate.CWW,gate.Ibx,gate.BmK,gate.EGf,gate.OyS,gate.A5f,gate.Orw,gate.Orx,gate.BQn,SP.low,SP.high,SP.den,SP.Ay6,SP.size,SP.O1,SP.width,SP.range,SP.Bjy,SP.volume,SP.variation,mv.core.hz,mv.core.Ac6,mv.core.Rl,ut,A0,u0,dx,mv.ha,mv.hb,mv.sn,FWI,le,ASk,ur0,cu0,MG,mv.hm,mv.bn,mv.ht,mv.si,db0,dt0,du0,ix0,nn,ur,ef,cor,mv.AAS.DUJ,mv.AAS.CZw,mv.AAS.BgV,mv.AAS.lk,mv.AAS.lq,gate.AfW]
   .unfold LV at lo Kw
    unfold uwR Nc QY LV at MG mid middle cu0
    rcases mv.AAS.fst with ef|ef<;>linarith only[flare,NI,p9,n0,sf,Ox,Ns,PE,gate.AMw,Nh,n3,AAS,i0,Oa,top,b0,FzP,odd,ur,Kw,middle,n1,p8,Tb,OY,s,PI,d0,spanRow,workRow,gate.AAk,gate.AM3,gate.Azd,gate.AP7,gate.APS,gate.A5c,gate.AZF,gate.BSB,gate.AMo,gate.Asj,gate.AEZ,gate.ATI,gate.AY1,gate.AhO,gate.AOL,gate.Fk7,gate.Epq,gate.DzX,gate.Fk8,gate.Bce,gate.Fk9,gate.CRF,gate.CWW,gate.Ibx,gate.BmK,gate.EGf,gate.OyS,gate.A5f,gate.Orw,gate.Orx,gate.BQn,SP.low,SP.high,SP.den,SP.Ay6,SP.size,SP.O1,SP.width,SP.range,SP.Bjy,SP.volume,SP.variation,mv.core.hz,mv.core.Ac6,mv.core.Rl,ut,A0,u0,dx,mv.ha,mv.hb,mv.sn,FWI,le,ASk,ur0,Kw,mid,middle,cu0,MG,mv.hm,mv.bn,mv.ht,mv.si,db0,dt0,du0,ix0,nn,ur,ef,cor,mv.AAS.DUJ,mv.AAS.CZw,mv.AAS.BgV,mv.AAS.lk,mv.AAS.lq,gate.AfW]
  .intro jj ll gg j0 Jd Jm l0 Ln g0 Gb G
   have wr:-3226945040+11110*(x 1)+4642*back-255310*(x 4)-186901*(x 5)-32751*(x 6)-415800*db+318472*dt-15752*du+371360*ix-38236*jj<=Afr (x 1) (x 4) (x 5) (x 6) db dt du ix back jj:=le_trans (le_max_left _ _) (le_max_right _ _)
   have wr2:-1273124160+440*x 1+9768*back-537240*x 4-441804*x 5-43001*x 6-783200*db+693088*dt-10208*du+781440*ix-31944*jj<=Afr (x 1) (x 4) (x 5) (x 6) db dt du ix back jj:=le_trans (le_max_right _ _) (le_max_right _ _)
   have nn:0<=Afr (x 1) (x 4) (x 5) (x 6) db dt du ix back jj:=le_max_left _ _
   constructor
   .by_contra! fail
    obtain ⟨w0,w1,w2,w3,w4,w5,w6,w7,w8,w9,w10,w11⟩:=fail
    rcases extra with ⟨lo,cu0,MG⟩|⟨j,lo,Kw,mid,middle,cu0,MG⟩
    .unfold LV at lo
     unfold uwR Nc QY LV at MG cu0
     rcases mv.AAS.fst with ef|ef<;>linarith only[flare,w3,p9,NI,PE,g0,wr,lo,b0,G,mv.ha,nn,Nh,A0,Ns,Jd,sf,Ox,gate.AMw,n0,n3,ut,Ln,odd,p8,mv.sn,AAS,MG,n1,Tb,OY,Oa,s,top,PI,d0,FzP,spanRow,workRow,gate.AAk,gate.AM3,gate.Azd,gate.AP7,gate.APS,gate.A5c,gate.AZF,gate.BSB,gate.AMo,gate.Asj,gate.AEZ,gate.ATI,gate.AY1,gate.AhO,gate.AOL,gate.Fk7,gate.Epq,gate.DzX,gate.Fk8,gate.Bce,gate.Fk9,gate.CRF,gate.CWW,gate.Ibx,gate.BmK,gate.EGf,gate.OyS,gate.A5f,gate.Orw,gate.Orx,gate.BQn,SP.low,SP.high,SP.den,SP.Ay6,SP.size,SP.O1,SP.width,SP.range,SP.Bjy,SP.volume,SP.variation,mv.core.hz,mv.core.Ac6,mv.core.Rl,u0,i0,dx,mv.hb,FWI,le,ASk,ur0,cu0,mv.hm,mv.bn,mv.ht,mv.si,j0,Jd,Jm,l0,Ln,g0,Gb,G,nn,wr,wr2,w0,w1,w2,w3,w4,w5,w6,w7,w8,w9,w10,w11,ef,cor,mv.AAS.DUJ,mv.AAS.CZw,mv.AAS.BgV,mv.AAS.lk,mv.AAS.lq,gate.AfW]
    .unfold LV at lo Kw
     unfold uwR Nc QY LV at MG mid middle
     linarith only[ut,A0,n0,n3,p8,p9,Nh,Ns,PE,NI,Ox,Oa,odd,PI,workRow,d0,u0,AAS,j0,Ln,G,wr,w3,gate.APS,lo,Kw,MG,n1,Tb,OY,s,top,sf,b0,FzP,spanRow,gate.AAk,gate.AM3,gate.Azd,gate.AP7,gate.A5c,gate.AZF,gate.BSB,gate.AMo,gate.AMw,gate.Asj,gate.AEZ,gate.ATI,gate.AY1,gate.AhO,gate.AOL,gate.Fk7,gate.Epq,gate.DzX,gate.Fk8,gate.Bce,gate.Fk9,gate.CRF,gate.CWW,gate.Ibx,gate.BmK,gate.EGf,gate.OyS,gate.A5f,gate.Orw,gate.Orx,gate.BQn,SP.low,SP.high,SP.den,SP.Ay6,SP.size,SP.O1,SP.width,SP.range,SP.Bjy,SP.volume,SP.variation,mv.core.hz,mv.core.Ac6,mv.core.Rl,i0,dx,mv.ha,mv.hb,mv.sn]
   .rcases extra with ⟨cl,ca,cb⟩|⟨jr,cl,jh,mr,mm,ca,cb⟩
    .unfold LV at cl
     unfold uwR Nc QY LV at ca cb
     linarith only[nn,n0,n3,p9,Nh,Ns,PE,NI,Ox,Oa,odd,AAS,i0,gate.AEZ,top,gate.APS,b0,d0,u0,g0,A0,Ln,G,PI,FzP,n1,p8,Tb,OY,s,sf,spanRow,workRow,gate.AAk,gate.AM3,gate.Azd,gate.AP7,gate.A5c,gate.AZF,gate.BSB,gate.AMo,gate.AMw,gate.Asj,gate.ATI,gate.AY1,gate.AhO,gate.AOL,gate.Fk7,gate.Epq,gate.DzX,gate.Fk8,gate.Bce,gate.Fk9,gate.CRF,gate.CWW,gate.Ibx,gate.BmK,gate.EGf,gate.OyS,gate.A5f,gate.Orw,gate.Orx,gate.BQn,SP.low,SP.high,SP.den,SP.Ay6,SP.size,SP.O1,SP.width,SP.range,SP.Bjy,SP.volume,SP.variation,mv.core.hz,mv.core.Ac6,mv.core.Rl,ut,dx,mv.ha,mv.hb,mv.sn,FWI,le,ASk,ur0,mv.hm,mv.bn,mv.ht,mv.si,j0,Jd,Jm,l0,Ln,g0,Gb,G,nn,wr,wr2,cl,ca,cb]
    .unfold LV at cl jh
     unfold uwR Nc QY LV at ca cb mr mm
     linarith only[nn,n0,n3,p9,Nh,Ns,PE,NI,Ox,Oa,odd,AAS,i0,gate.AEZ,top,gate.APS,b0,d0,u0,g0,A0,Ln,G,PI,FzP,n1,p8,Tb,OY,s,sf,spanRow,workRow,gate.AAk,gate.AM3,gate.Azd,gate.AP7,gate.A5c,gate.AZF,gate.BSB,gate.AMo,gate.AMw,gate.Asj,gate.ATI,gate.AY1,gate.AhO,gate.AOL,gate.Fk7,gate.Epq,gate.DzX,gate.Fk8,gate.Bce,gate.Fk9,gate.CRF,gate.CWW,gate.Ibx,gate.BmK,gate.EGf,gate.OyS,gate.A5f,gate.Orw,gate.Orx,gate.BQn,SP.low,SP.high,SP.den,SP.Ay6,SP.size,SP.O1,SP.width,SP.range,SP.Bjy,SP.volume,SP.variation,mv.core.hz,mv.core.Ac6,mv.core.Rl,ut,dx,mv.ha,mv.hb,mv.sn,FWI,le,ASk,ur0,mv.hm,mv.bn,mv.ht,mv.si,j0,Jd,Jm,l0,Ln,g0,Gb,G,nn,wr,wr2,cl,ca,cb,jh,mr,mm]
 .unfold terminalSmall.umR at c
  unfold terminalSmall.utU at p
  refine ⟨B4q mv.tn ?_,?_,?_,?_⟩
  .rcases extra with ⟨lo,MG,_⟩|⟨j,lo,Kw,mid,middle,MG,_⟩
   .unfold LV at lo
    unfold uwR Nc QY LV at MG
    linarith only[OY,mv.sn,n1,gate.APS,Tb,n3,PI,lo,n0,MG,p9,mv.ha,p8,AAS,Ox,c,PE,Ns]
   .unfold LV at lo Kw
    unfold uwR Nc QY LV at MG mid middle
    linarith only[middle,c,p9,NI,Kw,gate.APS,p8,dx,AAS,PI,n0,Ns,mv.ha,mv.sn,Tb,n3,PE,MG,n1,Ox]
  .linarith only[n1,n3,p9,Nh,PE,OY,NI,Ox,Oa,gate.AMo,top,gate.APS,c,p,AAS,i0,b0,d0,PI]
  .intro db0 dt0 du0 ix0
   left
   have nn:0<=Atz (x 1) (x 4) (x 5) (x 6) back:=le_max_left _ _
   have ur:-2888591360+10240*x 1+3328*back-183040*x 4-129184*x 5-26050*x 6<=Atz (x 1) (x 4) (x 5) (x 6) back:=le_max_right _ _
   rcases extra with ⟨lo,cu0,MG⟩|⟨j,lo,Kw,mid,middle,cu0,MG⟩
   .unfold LV at lo
    unfold uwR Nc QY LV at MG cu0
    rcases mv.AAS.fst with ef|ef<;>linarith only[flare,OY,gate.APS,lo,AAS,PE,Ns,Nh,n0,n3,c,sf,workRow,NI,nn,p9,n1,Ox,i0,Tb,b0,p8,Oa,odd,s,top,PI,d0,FzP,spanRow,gate.AAk,gate.AM3,gate.Azd,gate.AP7,gate.A5c,gate.AZF,gate.BSB,gate.AMo,gate.AMw,gate.Asj,gate.AEZ,gate.ATI,gate.AY1,gate.AhO,gate.AOL,gate.Fk7,gate.Epq,gate.DzX,gate.Fk8,gate.Bce,gate.Fk9,gate.CRF,gate.CWW,gate.Ibx,gate.BmK,gate.EGf,gate.OyS,gate.A5f,gate.Orw,gate.Orx,gate.BQn,SP.low,SP.high,SP.den,SP.Ay6,SP.size,SP.O1,SP.width,SP.range,SP.Bjy,SP.volume,SP.variation,mv.core.hz,mv.core.Ac6,mv.core.Rl,ut,A0,u0,dx,mv.ha,mv.hb,mv.sn,p,FWI,le,ASk,ur0,cu0,MG,mv.hm,mv.bn,mv.ht,mv.si,db0,dt0,du0,ix0,nn,ur,ef,cor,mv.AAS.DUJ,mv.AAS.CZw,mv.AAS.BgV,mv.AAS.lk,mv.AAS.lq,gate.AfW]
   .unfold LV at lo Kw
    unfold uwR Nc QY LV at MG mid middle cu0
    rcases mv.AAS.fst with ef|ef<;>linarith only[flare,b0,Kw,PE,n1,OY,i0,sf,gate.AMw,Ox,Ns,Nh,Tb,n0,middle,nn,c,NI,p9,AAS,n3,workRow,p8,Oa,odd,s,top,PI,d0,FzP,spanRow,gate.AAk,gate.AM3,gate.Azd,gate.AP7,gate.APS,gate.A5c,gate.AZF,gate.BSB,gate.AMo,gate.Asj,gate.AEZ,gate.ATI,gate.AY1,gate.AhO,gate.AOL,gate.Fk7,gate.Epq,gate.DzX,gate.Fk8,gate.Bce,gate.Fk9,gate.CRF,gate.CWW,gate.Ibx,gate.BmK,gate.EGf,gate.OyS,gate.A5f,gate.Orw,gate.Orx,gate.BQn,SP.low,SP.high,SP.den,SP.Ay6,SP.size,SP.O1,SP.width,SP.range,SP.Bjy,SP.volume,SP.variation,mv.core.hz,mv.core.Ac6,mv.core.Rl,ut,A0,u0,dx,mv.ha,mv.hb,mv.sn,p,FWI,le,ASk,ur0,Kw,mid,middle,cu0,MG,mv.hm,mv.bn,mv.ht,mv.si,db0,dt0,du0,ix0,nn,ur,ef,cor,mv.AAS.DUJ,mv.AAS.CZw,mv.AAS.BgV,mv.AAS.lk,mv.AAS.lq,gate.AfW]
  .intro jj ll gg j0 Jd Jm l0 Ln g0 Gb G
   have wr:-3226945040+11110*(x 1)+4642*back-255310*(x 4)-186901*(x 5)-32751*(x 6)-415800*db+318472*dt-15752*du+371360*ix-38236*jj<=Afr (x 1) (x 4) (x 5) (x 6) db dt du ix back jj:=le_trans (le_max_left _ _) (le_max_right _ _)
   have wr2:-1273124160+440*x 1+9768*back-537240*x 4-441804*x 5-43001*x 6-783200*db+693088*dt-10208*du+781440*ix-31944*jj<=Afr (x 1) (x 4) (x 5) (x 6) db dt du ix back jj:=le_trans (le_max_right _ _) (le_max_right _ _)
   have nn:0<=Afr (x 1) (x 4) (x 5) (x 6) db dt du ix back jj:=le_max_left _ _
   constructor
   .by_contra! fail
    obtain ⟨w0,w1,w2,w3,w4,w5,w6,w7,w8,w9,w10,w11⟩:=fail
    rcases extra with ⟨lo,cu0,MG⟩|⟨j,lo,Kw,mid,middle,cu0,MG⟩
    .unfold LV at lo
     unfold uwR Nc QY LV at MG cu0
     rcases mv.AAS.fst with ef|ef<;>linarith only[flare,lo,AAS,c,w3,nn,mv.sn,u0,Ox,G,dx,Ln,gate.AMw,sf,p,wr,ut,A0,Jd,g0,mv.ha,Ns,MG,Oa,n0,n3,PE,NI,p9,n1,p8,Nh,Tb,OY,odd,s,top,PI,b0,d0,FzP,spanRow,workRow,gate.AAk,gate.AM3,gate.Azd,gate.AP7,gate.APS,gate.A5c,gate.AZF,gate.BSB,gate.AMo,gate.Asj,gate.AEZ,gate.ATI,gate.AY1,gate.AhO,gate.AOL,gate.Fk7,gate.Epq,gate.DzX,gate.Fk8,gate.Bce,gate.Fk9,gate.CRF,gate.CWW,gate.Ibx,gate.BmK,gate.EGf,gate.OyS,gate.A5f,gate.Orw,gate.Orx,gate.BQn,SP.low,SP.high,SP.den,SP.Ay6,SP.size,SP.O1,SP.width,SP.range,SP.Bjy,SP.volume,SP.variation,mv.core.hz,mv.core.Ac6,mv.core.Rl,i0,mv.hb,FWI,le,ASk,ur0,cu0,mv.hm,mv.bn,mv.ht,mv.si,j0,Jd,Jm,l0,Ln,g0,Gb,G,nn,wr,wr2,w0,w1,w2,w3,w4,w5,w6,w7,w8,w9,w10,w11,ef,cor,mv.AAS.DUJ,mv.AAS.CZw,mv.AAS.BgV,mv.AAS.lk,mv.AAS.lq,gate.AfW]
    .unfold LV at lo Kw
     unfold uwR Nc QY LV at MG mid middle
     linarith only[gate.APS,Kw,w0,wr,p8,G,PE,n1,lo,Ox,AAS,c,PI,MG,d0,j0,Tb,ut,Ln,n0,n3,p9,A0,Ns,spanRow,i0,p,Nh,OY,NI,Oa,odd,s,top,sf,b0,FzP,workRow,gate.AAk,gate.AM3,gate.Azd,gate.AP7,gate.A5c,gate.AZF,gate.BSB,gate.AMo,gate.AMw,gate.Asj,gate.AEZ,gate.ATI,gate.AY1,gate.AhO,gate.AOL,gate.Fk7,gate.Epq,gate.DzX,gate.Fk8,gate.Bce,gate.Fk9,gate.CRF,gate.CWW,gate.Ibx,gate.BmK,gate.EGf,gate.OyS,gate.A5f,gate.Orw,gate.Orx,gate.BQn,SP.low,SP.high,SP.den,SP.Ay6,SP.size,SP.O1,SP.width,SP.range,SP.Bjy,SP.volume,SP.variation,mv.core.hz,mv.core.Ac6,mv.core.Rl,u0,dx,mv.ha,mv.hb,mv.sn]
   .rcases extra with ⟨cl,ca,cb⟩|⟨jr,cl,jh,mr,mm,ca,cb⟩
    .unfold LV at cl
     unfold uwR Nc QY LV at ca cb
     linarith only[nn,n0,n3,p9,Nh,Ns,PE,NI,Ox,Oa,gate.AEZ,top,gate.APS,c,p,AAS,i0,b0,d0,u0,g0,A0,Ln,G,PI,FzP,n1,p8,Tb,OY,odd,s,sf,spanRow,workRow,gate.AAk,gate.AM3,gate.Azd,gate.AP7,gate.A5c,gate.AZF,gate.BSB,gate.AMo,gate.AMw,gate.Asj,gate.ATI,gate.AY1,gate.AhO,gate.AOL,gate.Fk7,gate.Epq,gate.DzX,gate.Fk8,gate.Bce,gate.Fk9,gate.CRF,gate.CWW,gate.Ibx,gate.BmK,gate.EGf,gate.OyS,gate.A5f,gate.Orw,gate.Orx,gate.BQn,SP.low,SP.high,SP.den,SP.Ay6,SP.size,SP.O1,SP.width,SP.range,SP.Bjy,SP.volume,SP.variation,mv.core.hz,mv.core.Ac6,mv.core.Rl,ut,dx,mv.ha,mv.hb,mv.sn,FWI,le,ASk,ur0,mv.hm,mv.bn,mv.ht,mv.si,j0,Jd,Jm,l0,Ln,g0,Gb,G,nn,wr,wr2,cl,ca,cb]
    .unfold LV at cl jh
     unfold uwR Nc QY LV at ca cb mr mm
     linarith only[nn,n0,n3,p9,Nh,Ns,PE,NI,Ox,Oa,gate.AEZ,top,gate.APS,c,p,AAS,i0,b0,d0,u0,g0,A0,Ln,G,PI,FzP,n1,p8,Tb,OY,odd,s,sf,spanRow,workRow,gate.AAk,gate.AM3,gate.Azd,gate.AP7,gate.A5c,gate.AZF,gate.BSB,gate.AMo,gate.AMw,gate.Asj,gate.ATI,gate.AY1,gate.AhO,gate.AOL,gate.Fk7,gate.Epq,gate.DzX,gate.Fk8,gate.Bce,gate.Fk9,gate.CRF,gate.CWW,gate.Ibx,gate.BmK,gate.EGf,gate.OyS,gate.A5f,gate.Orw,gate.Orx,gate.BQn,SP.low,SP.high,SP.den,SP.Ay6,SP.size,SP.O1,SP.width,SP.range,SP.Bjy,SP.volume,SP.variation,mv.core.hz,mv.core.Ac6,mv.core.Rl,ut,dx,mv.ha,mv.hb,mv.sn,FWI,le,ASk,ur0,mv.hm,mv.bn,mv.ht,mv.si,j0,Jd,Jm,l0,Ln,g0,Gb,G,nn,wr,wr2,cl,ca,cb,jh,mr,mm]
private theorem K5 {x:ℕ->ℚ} {z back:ℚ} (base:EXy x z) (gate:AMn x z)
 (q:FEU 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10)
   (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6)):AZj x z:=by
 have row:=base.row
 obtain ⟨n0,n1,n3,p8,p9,Nh,Ns,Tb,PE,OY,NI,Ox,Oa,odd,_,_,_,s⟩:=row
 unfold terminalSmall.uhg at n0
 unfold terminalSmall.uhV at n1
 unfold terminalSmall.uhZ at n3
 unfold terminalSmall.uhN at p8
 unfold terminalSmall.uhl at p9
 unfold terminalSmall.uhW at Nh
 unfold terminalSmall.uhP at Ns
 unfold terminalSmall.uhX at Tb
 unfold terminalSmall.uhh at PE
 unfold terminalSmall.uhY at OY
 unfold terminalSmall.uhi at NI
 unfold terminalSmall.uhj at Ox
 unfold terminalSmall.uhk at Oa
 unfold Azt Nc at s
 obtain ⟨b0,sm,Ctq,C2Z,_⟩:=q
 constructor
 .linarith only[gate.AAk,n0,n3,p8,p9,Nh,Ns,NI,Oa,b0,sm,C2Z]
 .linarith only[gate.AM3,n0,n1,p8,p9,Nh,Ns,NI,Oa,b0,sm,C2Z]
 .linarith only[gate.AMo,n0,n3,p8,p9,Nh,Ns,NI,Oa,b0,sm,Ctq,C2Z]
 .linarith only[gate.AM3,n0,n1,p8,p9,Nh,Ns,NI,Oa,b0,sm,C2Z]
 .linarith only[gate.AOL,n0,n1,p8,p9,Nh,Ns,NI,Oa,b0,sm,Ctq,C2Z]
 .linarith only[gate.AMo,n0,n3,p8,p9,Nh,Ns,NI,Oa,b0,sm,Ctq,C2Z]
 .linarith only[gate.AMo,n0,n3,p8,p9,Nh,Ns,NI,Oa,b0,sm,Ctq,C2Z]
 .linarith only[gate.AAk,n0,n3,p8,p9,Nh,Ns,NI,Oa,b0,sm,C2Z]
 .linarith only[gate.AM3,gate.AOL,n0,n1,p9,Nh,NI,Oa,b0,sm,Ctq,C2Z]
 .linarith only[gate.AAk,n0,n3,p9,Nh,NI,Oa,b0,sm,Ctq,C2Z]
 .have pm:0<=max (max 0 (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19)):=le_trans (le_max_left _ _) (le_max_left _ _)
  linarith only[gate.AM3,n0,n1,p8,p9,Nh,Ns,NI,Oa,b0,sm,C2Z,pm]
 .left;linarith only[gate.AM3,gate.AOL,n0,n1,p9,Nh,NI,Oa,b0,sm,Ctq,C2Z]
private theorem K3 {x:ℕ->ℚ} {z ee db dt du ix sl back Ov:ℚ}
 (gate:AMn x z) (mv:A1i x z ee db dt du ix sl back) (AIg:0<=Ov)
 (q:FEU db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10)
   (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6)):
   Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back Ov:=by
 have row:=mv.core.row
 obtain ⟨n0,n1,n3,p8,p9,Nh,Ns,Tb,PE,OY,NI,Ox,Oa,odd,_,_,_,s⟩:=row
 unfold terminalSmall.uhg at n0
 unfold terminalSmall.uhV at n1
 unfold terminalSmall.uhZ at n3
 unfold terminalSmall.uhN at p8
 unfold terminalSmall.uhl at p9
 unfold terminalSmall.uhW at Nh
 unfold terminalSmall.uhP at Ns
 unfold terminalSmall.uhX at Tb
 unfold terminalSmall.uhh at PE
 unfold terminalSmall.uhY at OY
 unfold terminalSmall.uhi at NI
 unfold terminalSmall.uhj at Ox
 unfold terminalSmall.uhk at Oa
 unfold Azt Nc at s
 obtain ⟨b0,sm,Ctq,C2Z,H9B⟩:=q
 have nn:0<=Atz (x 1) (x 4) (x 5) (x 6) back:=le_max_left _ _
 refine ⟨B4q mv.tn ?_,?_,?_,?_⟩
 .linarith only[gate.AAk,gate.AM3,n0,n1,p9,Nh,NI,Oa,b0,sm,Ctq,mv.dn,mv.un,mv.sn,mv.ha,mv.hm]
 .linarith only[gate.AAk,n1,p8,p9,Nh,Ns,NI,Oa,b0,sm,Ctq,mv.dn,mv.tn,mv.un,C2Z]
 .intro _ _ _ _;left;linarith only[NI,Ns,b0,nn,mv.ha,sm,mv.dn,Ctq,mv.un,mv.sn,mv.AAS.low,p8,mv.bn,mv.tn,n1,Oa,mv.hb,C2Z,H9B]
 .intro j l g jn jt jo ln lm gn gm work
  have ww:0<=Afr (x 1) (x 4) (x 5) (x 6) db dt du ix back j:=le_max_left _ _
  constructor
  .right;right;right;right;right;left;linarith only[n3,n0,mv.dn,AIg,ww,work,Nh,n1,Ns,Oa,NI,sm,p8,mv.un,gate.AAk,mv.sn,mv.ha,mv.AAS.low,Ctq,b0,gm,jn,H9B]
  .linarith only[gate.AAk,n0,n3,p8,p9,Nh,Ns,NI,Oa,b0,sm,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,jn,C2Z,H9B]
theorem Syt {x:ℕ->ℚ} {z back:ℚ} (base:EXy x z) (RU:Geo74 x) (gate:AMn x z)
 (pr:AAl x z 0 0 back 0):AZj x z:=by
 have b:=base.uii
 rcases pr with pr|pr
 case inr=>exact K5 base gate pr
 rcases or_comm.mp pr with ⟨ri,le,w|w⟩|pr
 .exact Pec RU gate b ri le w
 .exact Pef RU gate b ri le w
 rcases pr with ⟨ri,le,⟨_,w⟩|⟨m,P,ne,OA,_,g,_,other⟩⟩|⟨ri,le,alt75⟩
 .obtain ⟨sel,joint,cr,xr,sr,mix,LN,_,Mh,_,AD0,jw,_,AVX,Ww⟩:=w
  cases sel with
  | WV=>exact S0G RU gate b ri le joint cr xr sr mix LN Mh AD0 AVX Ww
  | aux=>exact S0F RU gate b ri le joint cr xr sr mix LN Mh AD0 AVX Ww
  | skip=>exact S0H RU gate b ri le joint cr xr sr mix LN Mh AD0 jw AVX Ww
 .cases m with
  | even=>exact False.elim (ne rfl)
  | g=>
   have w:=(g rfl).2
   rcases OA with rfl|rfl|rfl|rfl|rfl|rfl|rfl
   .obtain ⟨sel,joint,cr,xr,sr,mix,LN,_,Mh,_,AD0,jw,_,AVX,Ww⟩:=w
    cases sel with
    | WV=>exact S0P RU gate b ri le joint cr xr sr mix LN Mh AD0 jw AVX Ww
    | aux=>exact S0O RU gate b ri le joint cr xr sr mix LN Mh AD0 AVX Ww
    | skip=>exact S0Q RU gate b ri le joint cr xr sr mix LN Mh AD0 jw AVX Ww
   .obtain ⟨sel,joint,cr,xr,sr,mix,LN,_,Mh,_,AD0,jw,_,AVX,Ww⟩:=w
    cases sel with
    | WV=>exact S0V RU gate b ri le joint cr xr sr mix LN Mh AD0 jw AVX Ww
    | aux=>exact S0U RU gate b ri le joint cr xr sr mix LN Mh AD0 AVX Ww
    | skip=>exact S0W RU gate b ri le joint cr xr sr mix LN Mh AD0 jw AVX Ww
   .obtain ⟨sel,joint,cr,xr,sr,mix,LN,_,Mh,_,AD0,jw,_,AVX,Ww⟩:=w
    cases sel with
    | WV=>exact S0D RU gate b ri le joint cr xr sr mix LN Mh AD0 jw AVX Ww
    | aux=>exact S0C RU gate b ri le joint cr xr sr mix LN Mh AD0 AVX Ww
    | skip=>exact S0E RU gate b ri le joint cr xr sr mix LN Mh AD0 jw AVX Ww
   .obtain ⟨sel,joint,cr,xr,sr,mix,LN,_,Mh,_,AD0,jw,_,AVX,Ww⟩:=w
    cases sel with
    | WV=>exact S0M RU gate b ri le joint cr xr sr mix LN Mh AD0 AVX Ww
    | aux=>exact S0L RU gate b ri le joint cr xr sr mix LN Mh AD0 AVX Ww
    | skip=>exact S0N RU gate b ri le joint cr xr sr mix LN Mh AD0 jw AVX Ww
   .obtain ⟨sel,joint,cr,xr,sr,mix,LN,_,Mh,_,AD0,jw,_,AVX,Ww⟩:=w
    cases sel with
    | WV=>exact S0S RU gate b ri le joint cr xr sr mix LN Mh AD0 AVX Ww
    | aux=>exact S0R RU gate b ri le joint cr xr sr mix LN Mh AD0 AVX Ww
    | skip=>exact S0T RU gate b ri le joint cr xr sr mix LN Mh AD0 jw AVX Ww
   .obtain ⟨sel,joint,cr,xr,sr,mix,LN,_,Mh,_,AD0,jw,_,AVX,Ww⟩:=w
    cases sel with
    | WV=>exact S0A RU gate b ri le joint cr xr sr mix LN Mh AD0 AVX Ww
    | aux=>exact Sz9 RU gate b ri le joint cr xr sr mix LN Mh AD0 AVX Ww
    | skip=>exact S0B RU gate b ri le joint cr xr sr mix LN Mh AD0 AVX Ww
   .obtain ⟨sel,joint,cr,xr,sr,mix,LN,_,Mh,_,AD0,jw,_,AVX,Ww⟩:=w
    cases sel with
    | WV=>exact S0J RU gate b ri le joint cr xr sr mix LN Mh AD0 jw AVX Ww
    | aux=>exact S0I RU gate b ri le joint cr xr sr mix LN Mh AD0 AVX Ww
    | skip=>exact S0K RU gate b ri le joint cr xr sr mix LN Mh AD0 jw AVX Ww
  | a=>
   have w:=other (by decide)
   rcases OA with rfl|rfl|rfl|rfl|rfl|rfl|rfl
   .exact PeV RU gate b ri le w
   .exact PeW RU gate b ri le w
   .exact O4S RU gate b ri le w
   .exact O4T RU gate b ri le w
   .exact O4U RU gate b ri le w
   .exact Syc RU gate b ri le w
   .exact Syd RU gate b ri le w
  | p=>
   have w:=other (by decide)
   rcases OA with rfl|rfl|rfl|rfl|rfl|rfl|rfl
   .exact Peg RU gate b ri le w
   .exact Peh RU gate b ri le w
   .exact O4e RU gate b ri le w
   .exact O4f RU gate b ri le w
   .exact O4g RU gate b ri le w
   .exact S1K RU gate b ri le w
   .exact S1L RU gate b ri le w
  | f=>
   have w:=other (by decide)
   rcases OA with rfl|rfl|rfl|rfl|rfl|rfl|rfl
   .exact Ped RU gate b ri le w
   .exact Pee RU gate b ri le w
   .exact Imy RU gate b ri le w
   .exact O4c RU gate b ri le w
   .exact O4d RU gate b ri le w
   .exact Sz7 RU gate b ri le w
   .exact Sz8 RU gate b ri le w
 .rcases alt75 with rr|⟨P,OA,⟨_,aux⟩,w⟩
  .exact K4 base gate ri le rr
  rcases OA with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  .exact Sz4 RU gate b ri le aux w
  .exact Sz6 RU gate b ri le aux w
  .exact Sz1 RU gate b ri le aux w
  .exact Sz3 RU gate b ri le w
  .exact Sz5 RU gate b ri le w
  .exact Sz0 RU gate b ri le w
  .exact Sz2 RU gate b ri le w
theorem SyG {x:ℕ->ℚ} {z ee db dt du ix sl back Ov:ℚ}
 (RU:Geo74 x) (gate:AMn x z) (SP:AZj x z) (low:x 4+x 5<=20272) (K7:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<283796000000) (mv:A1i x z ee db dt du ix sl back) (bound:du<=db)
  (AIg:0<=Ov) (ASk:Ov<=50*dt)
 (pr:AAl x z db (2*dt+du) back dt Ov):
   Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back Ov:=by
 rcases pr with pr|pr
 case inr=>exact K3 gate mv AIg pr
 rcases or_comm.mp pr with ⟨ri,le,w|w⟩|pr
 .exact O2Q RU gate SP mv bound AIg ASk ri le w
 .exact O2U RU gate SP mv bound AIg ASk ri le w
 rcases pr with ⟨ri,le,⟨_,w⟩|⟨m,P,ne,OA,_,g,_,other⟩⟩|⟨ri,le,alt75⟩
 .obtain ⟨sel,joint,cr,xr,sr,mix,LN,_,Mh,_,AD0,jw,_,AVX,Ww⟩:=w
  cases sel with
  | WV=>exact SQ4 RU gate SP mv bound AIg ASk ri le joint cr xr sr mix LN Mh AD0 AVX Ww
  | aux=>exact SQ3 RU gate SP mv bound AIg ASk ri le joint cr xr sr mix LN Mh AD0 AVX Ww
  | skip=>exact SQ5 RU gate SP mv bound AIg ASk ri le joint cr xr sr mix LN Mh AD0 AVX Ww
 .cases m with
  | even=>exact False.elim (ne rfl)
  | g=>
   have w:=(g rfl).2
   rcases OA with rfl|rfl|rfl|rfl|rfl|rfl|rfl
   .obtain ⟨sel,joint,cr,xr,sr,mix,LN,_,Mh,_,AD0,jw,_,AVX,Ww⟩:=w
    cases sel with
    | WV=>exact SRD RU gate SP mv bound AIg ASk ri le joint cr xr sr mix LN Mh AD0 jw AVX Ww
    | aux=>exact SRC RU gate SP mv bound AIg ASk ri le joint cr xr sr mix LN Mh AD0 AVX Ww
    | skip=>exact SRE RU gate SP mv bound AIg ASk ri le joint cr xr sr mix LN Mh AD0 jw AVX Ww
   .obtain ⟨sel,joint,cr,xr,sr,mix,LN,_,Mh,_,AD0,jw,_,AVX,Ww⟩:=w
    cases sel with
    | WV=>exact SRJ RU gate SP mv bound AIg ASk ri le joint cr xr sr mix LN Mh AD0 jw AVX Ww
    | aux=>exact SRI RU gate SP mv bound AIg ASk ri le joint cr xr sr mix LN Mh AD0 AVX Ww
    | skip=>exact SRK RU gate SP mv bound AIg ASk ri le joint cr xr sr mix LN Mh AD0 jw AVX Ww
   .obtain ⟨sel,joint,cr,xr,sr,mix,LN,_,Mh,_,AD0,jw,_,AVX,Ww⟩:=w
    cases sel with
    | WV=>exact SQ1 RU gate SP mv bound AIg ASk ri le joint cr xr sr mix LN Mh AD0 jw AVX Ww
    | aux=>exact SQ0 RU gate SP mv bound AIg ASk ri le joint cr xr sr mix LN Mh AD0 AVX Ww
    | skip=>exact SQ2 RU gate SP mv bound AIg ASk ri le joint cr xr sr mix LN Mh AD0 jw AVX Ww
   .obtain ⟨sel,joint,cr,xr,sr,mix,LN,_,Mh,_,AD0,jw,_,AVX,Ww⟩:=w
    cases sel with
    | WV=>exact SRA RU gate SP mv bound AIg ASk ri le joint cr xr sr mix LN Mh AD0 jw AVX Ww
    | aux=>exact SQ9 RU gate SP mv bound AIg ASk ri le joint cr xr sr mix LN Mh AD0 AVX Ww
    | skip=>exact SRB RU gate SP mv bound AIg ASk ri le joint cr xr sr mix LN Mh AD0 jw AVX Ww
   .obtain ⟨sel,joint,cr,xr,sr,mix,LN,_,Mh,_,AD0,jw,_,AVX,Ww⟩:=w
    cases sel with
    | WV=>exact SRG RU gate SP mv bound AIg ASk ri le joint cr xr sr mix LN Mh AD0 jw AVX Ww
    | aux=>exact SRF RU gate SP mv bound AIg ASk ri le joint cr xr sr mix LN Mh AD0 AVX Ww
    | skip=>exact SRH RU gate SP mv bound AIg ASk ri le joint cr xr sr mix LN Mh AD0 jw AVX Ww
   .obtain ⟨sel,joint,cr,xr,sr,mix,LN,_,Mh,_,AD0,jw,_,AVX,Ww⟩:=w
    cases sel with
    | WV=>exact SQy RU gate SP mv bound AIg ASk ri le joint cr xr sr mix LN Mh AD0 jw AVX Ww
    | aux=>exact SQx RU gate SP mv bound AIg ASk ri le joint cr xr sr mix LN Mh AD0 AVX Ww
    | skip=>exact SQz RU gate SP mv bound AIg ASk ri le joint cr xr sr mix LN Mh AD0 jw AVX Ww
   .obtain ⟨sel,joint,cr,xr,sr,mix,LN,_,Mh,_,AD0,jw,_,AVX,Ww⟩:=w
    cases sel with
    | WV=>exact SQ7 RU gate SP mv bound AIg ASk ri le joint cr xr sr mix LN Mh AD0 jw AVX Ww
    | aux=>exact SQ6 RU gate SP mv bound AIg ASk ri le joint cr xr sr mix LN Mh AD0 AVX Ww
    | skip=>exact SQ8 RU gate SP mv bound AIg ASk ri le joint cr xr sr mix LN Mh AD0 AVX Ww
  | a=>
   have w:=other (by decide)
   rcases OA with rfl|rfl|rfl|rfl|rfl|rfl|rfl
   .exact O2M RU gate SP mv bound AIg ASk ri le w
   .exact O2N RU gate SP mv bound AIg ASk ri le w
   .exact SQX RU gate SP mv bound AIg ASk ri le w
   .exact SQZ RU gate SP mv bound AIg ASk ri le w
   .exact SQa RU gate SP mv bound AIg ASk ri le w
   .exact SQW RU gate SP mv bound AIg ASk ri le w
   .exact SQY RU gate SP mv bound AIg ASk ri le w
  | p=>
   have w:=other (by decide)
   rcases OA with rfl|rfl|rfl|rfl|rfl|rfl|rfl
   .exact O2V RU gate SP mv bound AIg ASk ri le w
   .exact O2W RU gate SP mv bound AIg ASk ri le w
   .exact SRW RU gate SP mv bound AIg ASk ri le w
   .exact SRY RU gate SP mv bound AIg ASk ri le w
   .exact SRZ RU gate SP mv bound AIg ASk ri le w
   .exact SRV RU gate SP mv bound AIg ASk ri le w
   .exact SRX RU gate SP mv bound AIg ASk ri le w
  | f=>
   have w:=other (by decide)
   rcases OA with rfl|rfl|rfl|rfl|rfl|rfl|rfl
   .exact O2R RU gate SP mv bound AIg ASk ri le w
   .exact O2S RU gate SP mv bound AIg ASk ri le w
   .exact M8J RU gate SP mv bound AIg ASk ri le w
   .exact SQv RU gate SP mv bound AIg ASk ri le w
   .exact SQw RU gate SP mv bound AIg ASk ri le w
   .exact SQt RU gate SP mv bound AIg ASk ri le w
   .exact SQu RU gate SP mv bound AIg ASk ri le w
 .rcases alt75 with rr|⟨P,OA,⟨_,aux⟩,w⟩
  .exact K2 gate SP mv bound AIg ASk ri le rr
  rcases OA with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  .exact SQq RU gate SP mv bound AIg ASk ri le w
  .exact SQs RU gate SP mv bound AIg ASk ri le aux w
  .exact SP5 RU gate SP mv bound AIg ASk ri le aux w
  .exact SQp RU gate SP mv bound AIg ASk ri le w
  .exact SQr RU gate SP mv bound AIg ASk ri le w
  .exact SP4 RU gate SP mv bound AIg ASk ri le w
  .exact SQo RU gate SP mv bound AIg ASk ri le w
variable {x:ℕ->ℚ} {z back:ℚ}
theorem RlH {P:ℤ} (hp:128<=P) (level:uwV P) (K6:Geo74 x) (gate:AMn x z) (b:BAw x z) (ri:ufj x) (le:AfX x)
  (MDl:P=128) (w:uiR .f P 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) 0 (x 23)):Ayu x z:=by
 subst P
 exact (Imy K6 gate b ri le w).uBPO b.n3
end ProximityPrize.SubmissionBinaryLower.ucl
