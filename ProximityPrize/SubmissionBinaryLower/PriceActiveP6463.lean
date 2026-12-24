import ProximityPrize.SubmissionBinaryLower.MoveDebitP64w00allxmov12863
import ProximityPrize.SubmissionBinaryLower.MoveDebitP64wide0all63
import ProximityPrize.SubmissionBinaryLower.Price60
import ProximityPrize.SubmissionBinaryLower.PriceSiteP64y60
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 22000000
set_option maxRecDepth 7600
set_option linter.unusedVariables false
theorem activeP64y60 {P:ℤ} (hp:64≤P) (lev:Levels53 P) {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (short41b:1000*x 1+1289*(2*x 4+x 5)≤309384512+1209*x 6) (extra:unpaid63 x z) (low:x 4+x 5≤18746) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<276925000000) (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowI x) (le:lossE x)
 (w:Witness53 .p P db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):
 Price60 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
  have b:=mv.base53
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have still:=mv.core.plain53
  have endcross:=extra.2
  have pp:64≤(P:ℚ):=by exact_mod_cast hp
  have mn:4*((x 18-x 19)/2)+2*64≤x 15-2*x 19:=by linarith only[pp,band.mn]
  have p0:=prices ⟨1522509477,1418182333,-1331568027,365537066,734463174,-448078999,-324069446,0,78425916,38284520,20000000,166435599,-321265385,50933720,8352131,15967409,39992794⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rP64y60p0 hp⟩
  norm_num[Line53.total,Line53.offset] at p0
  have p1:=prices ⟨10895346435,9051134202,-9721303252,3979864386,4114112771,-4730348332,-2603886901,0,383192151,2694401046,0,2960,-1994534161,500994875,82253805,159902462,197635614⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rP64y60p1 hp⟩
  norm_num[Line53.total,Line53.offset] at p1
  have p2:=prices ⟨12859256939,9245665531,-23103251726,5220367568,6331263655,-5125566770,-3579860993,809851801,479509526,1880347632,40492591,960,-2962475517,128888015,110939794,194790788,322391017⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rP64y60p2 hp⟩
  norm_num[Line53.total,Line53.offset] at p2
  have q0:=prices ⟨70177561,69718078,-65328737,17811660,36160514,-17544390,-15938117,0,3917712,0,1000001,8102694,-15768817,0,401569,803136,1958856⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rP64a62p0 hp⟩
  norm_num[Line53.total,Line53.offset] at q0
  have q2:=prices ⟨53356821,53356821,-47759234,11789958,27552381,-39342337,-11103921,0,2537098,0,1000000,6421537,-11769639,0,325166,809914,1402059⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rP64a62p2 hp⟩
  norm_num[Line53.total,Line53.offset] at q2
  simp only[Fee53] at fee
  rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  · rw[max_eq_left cut] at fee
    constructor
    · linarith only[b.n1,b.dn,b.p11,b.un,b.p16,b.n0,b.p17,b.n3,b.ht,b.p15,b.cor,b.sn,b.ha,b.hb,b.r6,endcross,mn,band.cap,band.cc,band.xx,p1,fee,still.r0,pp]
    · linarith only[b.p10,band.cc,fee,band.cap,band.xx,mn,p1,endcross,b.p15,short41b,b.si,b.hz,b.cor,b.un,b.p16,b.p8,b.n1,b.p9,b.p11,b.r6,b.sn,b.tn,b.dn,pp]
    · intro db0 dt0 du0 ix0
      linarith only[b.p14,b.p10,b.p11,p0,band.cc,p1,b.p9,b.r6,b.p8,band.xx,band.cap,b.p15,low,p2,crs3,b.p16,q0,q2,fee,db0,dt0,du0,ix0,pp]
    intro j l g jn jt jo ln lm gn gm failure
    refine ⟨?_,?_,?_⟩
    · have casesP:P=64∨128≤P:=by unfold Levels53 at lev;omega
      rcases casesP with rfl|hp2
      · have mn2:=band.mn
        norm_num at mn2
        have debitP64wide0all:=prices ⟨802743829320,774687549797,-727633778637,193401708951,407799712144,-331184812373,-171836581535,0,51008068259,101028256503,10937931273,73358017307,-182003144961,5788210573,5204135643,10697256239,21515805647⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact debitP64wide0all⟩
        norm_num[Line53.total,Line53.offset] at debitP64wide0all
        linarith only[b.hz,b.dn,b.op3,b.r6,b.n0,b.p8,b.p9,b.p11,b.p14,b.p15,b.p10,b.p16,b.s,b.sn,b.ha,low,u0,mn,band.cap,band.cc,band.xx,fee,jn,lm,gn,failure,debitP64wide0all]
      · have pp2:128≤(P:ℚ):=by exact_mod_cast hp2
        have mn2:4*((x 18-x 19)/2)+2*128≤x 15-2*x 19:=by linarith only[pp2,band.mn]
        have debitP64w00allxmov128:=prices ⟨794814506486,777332061077,-730135583629,194366697479,408893437280,-230626185013,-166027616509,0,51042623461,250499381,10975362431,69809735929,-189794701640,2683554960,6639055759,13340817524,20536004373⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact debitP64w00allxmov128 hp2⟩
        norm_num[Line53.total,Line53.offset] at debitP64w00allxmov128
        linarith only[band.cc,fee,gn,b.n1,band.xx,b.p11,u0,band.cap,b.tn,b.sn,b.n3,b.dn,b.n0,b.p10,b.p8,b.bn,failure,b.p14,b.p15,b.p16,b.cor,b.r6,b.p9,jn,b.ha,debitP64w00allxmov128,pp2]
    · linarith only[jt,b.sn,b.un,lm,gn,b.dn,failure,fee,b.ha,b.bn,still.r0,band.cap,low,b.n0,b.r6,b.op1,short41b,b.hb,b.r4,b.r0,p2,band.cc,q2,b.p16,b.p14,b.p15,band.xx,pp]
    · linarith only[b.hm,b.bn,b.p14,b.n0,p2,band.cap,b.ht,jt,b.p10,b.sn,b.p15,band.xx,still.r0,gn,b.p16,fee,lm,b.p9,b.ha,b.dn,failure,b.un,jo,band.cc,q2,b.r0,endcross,pp]
  rw[max_eq_right cut] at fee
  constructor
  · linarith only[b.un,b.sn,b.si,endcross,b.hm,band.xx,b.cor,b.n3,band.cc,b.dn,b.p10,b.ht,b.n1,band.cap,b.n0,cut,mn,b.p9,p1,b.p15,fee,pp]
  · linarith only[mn,b.p8,band.xx,b.cor,short41b,b.p11,endcross,b.hz,b.p9,p1,band.cap,fee,b.p10,b.n1,band.cc,b.p15,b.tn,b.dn,b.un,cut,pp]
  · intro db0 dt0 du0 ix0
    linarith only[band.xx,cut,dt0,b.p9,band.cc,b.p10,mn,p2,low,p0,p1,q2,band.cap,fee,b.p11,crs3,b.p8,q0,du0,db0,b.p15,pp]
  intro j l g jn jt jo ln lm gn gm failure
  refine ⟨?_,?_,?_⟩
  · have casesP:P=64∨128≤P:=by unfold Levels53 at lev;omega
    rcases casesP with rfl|hp2
    · have mn2:=band.mn
      norm_num at mn2
      have debitP64wide0all:=prices ⟨802743829320,774687549797,-727633778637,193401708951,407799712144,-331184812373,-171836581535,0,51008068259,101028256503,10937931273,73358017307,-182003144961,5788210573,5204135643,10697256239,21515805647⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact debitP64wide0all⟩
      norm_num[Line53.total,Line53.offset] at debitP64wide0all
      linarith only[b.dn,b.p11,b.ha,b.n3,jn,mn,b.short39,b.p10,b.sn,b.p15,fee,gn,debitP64wide0all,b.n1,b.tn,lm,failure,b.p17,b.n0,band.xx,band.cc,b.p8,u0,band.cap,b.p14]
    · have pp2:128≤(P:ℚ):=by exact_mod_cast hp2
      have mn2:4*((x 18-x 19)/2)+2*128≤x 15-2*x 19:=by linarith only[pp2,band.mn]
      have debitP64w00allxmov128:=prices ⟨794814506486,777332061077,-730135583629,194366697479,408893437280,-230626185013,-166027616509,0,51042623461,250499381,10975362431,69809735929,-189794701640,2683554960,6639055759,13340817524,20536004373⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact debitP64w00allxmov128 hp2⟩
      norm_num[Line53.total,Line53.offset] at debitP64w00allxmov128
      linarith only[band.cap,b.cor,b.n0,b.p14,failure,b.dn,debitP64w00allxmov128,b.n1,b.p15,lm,jn,b.p10,b.op1,p2,band.xx,fee,b.n3,b.p11,mn2,band.cc,b.p17,b.sn,b.tn,gn,b.p8,b.ha,pp2]
  · linarith only[jt,low,b.n0,band.xx,b.p15,band.cap,b.p10,failure,b.sn,b.dn,band.cc,b.p8,b.hm,gn,b.op1,b.p11,b.p14,cut,b.un,short41b,lm,p2,mn,b.ha,b.bn,fee,pp]
  · linarith only[gn,band.cap,b.p10,b.ha,b.sn,b.p15,b.hm,p2,band.xx,jt,b.dn,b.n0,fee,mn,endcross,band.cc,b.ht,b.un,failure,cut,b.p11,jo,b.bn,b.p8,lm,b.p14,pp]
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
