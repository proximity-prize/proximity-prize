import ProximityPrize.SubmissionBinaryLower.MoveDebitG256w00allx63
import ProximityPrize.SubmissionBinaryLower.MoveDebitG256w01allxhiY63
import ProximityPrize.SubmissionBinaryLower.MoveDebitG256w01allxmov256eq63
import ProximityPrize.SubmissionBinaryLower.MoveDebitG256w01allxmov512eqc063
import ProximityPrize.SubmissionBinaryLower.Price60
import ProximityPrize.SubmissionBinaryLower.PriceSiteG256y60
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 22000000
set_option maxRecDepth 7600
set_option linter.unusedVariables false
theorem activeG256y60 {P:ℤ} (hp:256≤P) (lev:Levels53 P) {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (short41b:1000*x 1+1289*(2*x 4+x 5)≤309384512+1209*x 6) (extra:unpaid63 x z) (low:x 4+x 5≤18746) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<276925000000) (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowI x) (le:lossE x)
 (w:Witness53 .g P db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):
 Price60 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
  have b:=mv.base53
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have still:=mv.core.plain53
  have endcross:=extra.2
  have pp:256≤(P:ℚ):=by exact_mod_cast hp
  have mn:4*((x 18-x 19)/2)+2*256≤x 15-2*x 19:=by linarith only[pp,band.mn]
  have p0:=prices ⟨1379528681,1379528681,-1331708218,322538383,777461857,-637134172,-227833198,0,34394842,171948838,20000000,135916846,-416367200,2120,40790127,27310403,19030846⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rG256y60p0 hp⟩
  norm_num[Line53.total,Line53.offset] at p0
  have p1:=prices ⟨8044652534,5578096649,-15689365966,3440637817,4404050526,-7844684103,-2137440352,1000,132991214,4998697468,0,960,-2303086640,2120,216744797,303386,160701839⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rG256y60p1 hp⟩
  norm_num[Line53.total,Line53.offset] at p1
  have q0:=prices ⟨612222,321897,-615705,150000,358553,-363201,-103513,2,22446,7,9255,64581,-193674,17,19421,12756,8647⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rG256a62p0 hp⟩
  norm_num[Line53.total,Line53.offset] at q0
  have q1:=prices ⟨6484184,6495140,-6630655,1600477,3872598,-5472954,-1137902,0,188723,4594379,100000,676540,-2070099,109721,201757,134869,95385⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rG256a62p1 hp⟩
  norm_num[Line53.total,Line53.offset] at q1
  have debitG256w00allx:=prices ⟨766988132989,733692736052,-735301291109,161771792814,445739157901,-307440848360,-123364926002,0,31896309065,0,11052649994,77432959197,-234325980498,0,21965131109,4665645102,14718724551⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact debitG256w00allx hp⟩
  norm_num[Line53.total,Line53.offset] at debitG256w00allx
  have debitG256w01allxhiY:=prices ⟨765901591004,747101248852,-739257986360,179245016519,431521864457,-610766879874,-126374463572,0,34618258782,0,11111848726,75235872776,-230031557381,0,22586323924,15233766144,10531205280⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact debitG256w01allxhiY hp⟩
  norm_num[Line53.total,Line53.offset] at debitG256w01allxhiY
  simp only[Fee53] at fee
  rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  · rw[max_eq_left cut] at fee
    constructor
    · linarith only[band.xx,b.r4,endcross,b.ht,b.p15,b.r0,b.un,b.r6,p1,b.p9,band.cap,fee,b.sn,b.p11,band.cc,b.dn,b.hb,b.p14,b.p16,b.n3,b.n1,mn,b.n0,pp]
    · linarith only[b.p8,band.xx,p1,b.p11,b.n3,band.cap,b.r6,b.n1,mn,fee,short41b,b.p10,b.p9,band.cc,b.tn,b.sn,b.p16,b.un,b.si,b.p15,b.p14,b.dn,b.op1,pp]
    · intro db0 dt0 du0 ix0
      linarith only[b.p11,b.p16,b.p15,b.p10,b.n1,b.r6,p1,b.n0,b.ixn,b.tn,b.dn,b.p9,b.op3,b.p14,mn,band.xx,q0,fee,band.cap,b.un,b.p17,short41b,band.cc,pp]
    intro j l g jn jt jo ln lm gn gm failure
    refine ⟨?_,?_,?_⟩
    · linarith only[b.hz,debitG256w00allx,band.cc,b.p8,b.n3,b.ha,b.dn,b.sn,jn,b.p14,band.xx,band.cap,b.n1,mn,b.p11,fee,endcross,b.p10,b.tn,gn,b.n0,b.p16,failure,b.p9,b.p15,p1,b.r6,pp]
    · linarith only[still.r0,mn,b.un,b.p14,q0,jt,band.xx,lm,b.ha,band.cap,b.p8,b.sn,b.ht,b.p15,p1,b.hm,gn,b.hb,fee,band.cc,b.dn,failure,b.op1,b.p16,b.n0,b.p11,b.n3,pp]
    · linarith only[b.sn,b.hm,b.dn,mn,endcross,band.cap,b.ht,b.p11,lm,jo,b.p14,b.ha,p1,b.p8,gn,band.cc,debitG256w00allx,band.xx,b.un,b.p15,b.n0,failure,still.r0,b.p16,b.hb,fee,jt,pp]
  rw[max_eq_right cut] at fee
  constructor
  · linarith only[b.n3,b.n1,band.xx,mn,b.p14,endcross,b.sn,b.p10,b.r4,b.p9,b.p15,band.cap,b.dn,b.hm,b.ht,p1,b.un,fee,band.cc,cut,b.n0,pp]
  · linarith only[b.p11,b.dn,b.n1,band.xx,p1,b.p10,b.p14,b.un,cut,b.op1,b.p8,b.p15,b.tn,fee,band.cap,short41b,band.cc,b.p9,mn,b.n3,pp]
  · intro db0 dt0 du0 ix0
    linarith only[b.p11,du0,b.p10,ri,p0,b.n1,db0,b.n0,band.xx,b.p8,fee,q1,p1,mn,endcross,b.bn,dt0,band.cap,b.p15,b.p9,band.cc,pp]
  intro j l g jn jt jo ln lm gn gm failure
  refine ⟨?_,?_,?_⟩
  · have casesP:P=256∨P=512∨P=1024∨2048≤P:=by unfold Levels53 at lev;omega
    rcases casesP with rfl|rfl|rfl|hp2
    · have mn2:=band.mn
      norm_num at mn2
      have debitG256w01allxmov256eq:=prices ⟨815346037964,770484582708,-723657617097,173044901616,424884570578,-597929471092,-125288444939,0,35775060167,878577002708,10878441293,116299141087,-226255487307,0,22403375772,14225216961,10440703727⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact debitG256w01allxmov256eq⟩
      norm_num[Line53.total,Line53.offset] at debitG256w01allxmov256eq
      rcases band.p256 rfl with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|i0
      · linarith only[fee,b.p15,b.ha,b.p14,debitG256w00allx,b.n3,b.sn,b.p8,i3,jn,u0,i1,b.n1,gn,b.p9,i4,debitG256w01allxmov256eq,b.tn,b.bn,b.n0,b.p11,failure,b.p10,mn,b.dn]
      · linarith only[band.xx,b.p11,jn,b.p10,fee,b.ha,i0,b.hz,i2,i3,b.tn,b.n1,b.dn,gn,b.n3,u0,failure,b.n0,b.sn,cut,debitG256w01allxmov256eq,endcross,b.p9,b.p8,b.p15,i1]
      · linarith only[b.op3,i0,failure,b.hz,b.sn,b.p11,gn,b.n3,band.cc,jn,b.p10,band.xx,b.dn,b.tn,b.ha,debitG256w01allxmov256eq,b.p8,i1,mn,b.n0,b.p9,u0,b.p15,b.n1,cut,fee]
      · linarith only[b.hz,b.n0,i0,debitG256w01allxmov256eq,b.sn,b.ha,b.p15,b.s,i2,cut,gn,mn,band.cc,b.p9,lm,b.dn,u0,failure,band.xx,b.n3,b.op1,b.p10,jn,fee,b.p11,b.p8]
      · linarith only[b.sn,b.n0,cut,b.ha,b.op3,b.tn,debitG256w01allxmov256eq,i0,band.cc,mn,fee,b.p9,gn,b.n1,jn,b.p15,b.n3,u0,failure,b.hz,band.xx,b.dn,i2,b.p8,b.p10,b.p11]
      · linarith only[i0,u0,b.dn,gn,mn,b.bn,cut,b.n0,b.p11,b.n3,b.ha,b.p8,b.sn,i2,b.p15,debitG256w01allxmov256eq,band.xx,b.p9,failure,fee,b.p10,jn,lm,b.s,band.cc]
      · linarith only[b.n3,u0,i0,cut,b.dn,b.sn,b.p10,band.cc,b.n0,b.p8,b.ha,b.p11,band.xx,fee,jn,b.op3,b.p15,mn,b.n1,gn,b.tn,b.hz,debitG256w01allxhiY,failure,b.p9]
    · have mn2:=band.mn
      norm_num at mn2
      have debitG256w01allxmov512eqc0:=prices ⟨768943101841,743849217439,-758278712177,176280913541,433696290932,-609977203372,-124370783464,0,5000000000005,476701538465,11097490971,76756206414,-233385979680,0,23101998645,15899965957,10364231938⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact debitG256w01allxmov512eqc0⟩
      norm_num[Line53.total,Line53.offset] at debitG256w01allxmov512eqc0
      rcases band.p512 rfl with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1⟩|⟨i0,i1,i2⟩|i0
      · linarith only[b.tn,failure,i4,jn,gn,fee,b.n1,debitG256w01allxmov512eqc0,u0,b.p11,i2,debitG256w00allx,b.p8,b.bn,i0,b.p15,b.n3,i1,b.hm,i3,b.p10,b.dn,b.sn,lm,b.ha]
      · linarith only[i2,b.n3,debitG256w01allxmov512eqc0,b.n1,b.p17,fee,jn,i0,b.sn,b.p15,i3,b.tn,b.ha,b.p11,b.p10,b.p8,i1,b.dn,failure,b.bn,lm,u0,b.n0,band.xx,gn]
      · linarith only[band.cc,b.hz,i1,b.op1,jn,p1,band.xx,gn,b.sn,mn2,b.n3,b.p10,i0,b.n0,b.p9,fee,failure,b.cor,b.p8,b.dn,b.n1,b.tn,b.p11,q1,b.p15,b.ha]
      · linarith only[b.p8,jn,b.n3,b.hz,i0,b.p14,band.cc,failure,b.cor,b.op1,gn,b.p15,i1,b.ha,b.p10,fee,b.n1,b.tn,p1,b.n0,b.sn,q1,b.p11,band.xx,lm,b.dn]
      · linarith only[b.p15,mn2,u0,b.tn,b.p8,b.p9,b.op3,b.n3,gn,failure,fee,b.dn,cut,b.sn,band.cc,b.p10,jn,band.xx,b.n0,b.ha,b.p11,b.n1,i0,debitG256w01allxhiY,b.hz]
    · have mn2:=band.mn
      norm_num at mn2
      rcases band.p1024 rfl with ⟨i0,i1,i2,i3,i4⟩|i0
      · linarith only[i1,mn2,fee,b.n3,b.tn,failure,u0,b.p8,q1,b.n1,gn,b.ha,b.p10,ri,i3,b.sn,b.n0,b.bn,b.p15,b.p11,jn,i4,b.p14,b.dn,b.p9]
      · linarith only[mn2,b.p9,i0,b.p8,gn,fee,b.hb,b.tn,jn,b.n0,b.p15,b.n3,u0,debitG256w01allxhiY,b.p11,b.dn,band.cc,b.p17,b.n1,b.sn,b.ha,b.hz,failure,endcross,band.xx]
    · have pp2:2048≤(P:ℚ):=by exact_mod_cast hp2
      have mn2:4*((x 18-x 19)/2)+2*2048≤x 15-2*x 19:=by linarith only[pp2,band.mn]
      linarith only[b.dn,b.p8,b.p10,b.bn,b.p17,b.sn,jn,gn,debitG256w01allxhiY,b.n0,failure,band.cc,mn2,fee,b.p15,b.ha,b.n3,band.xx,b.p14,u0,b.n1,lm,b.tn,b.p11,pp2]
  · linarith only[lm,cut,b.op1,failure,b.p14,band.cap,band.cc,b.n0,q0,b.sn,b.ht,b.ha,b.p11,b.p8,b.hb,band.xx,jt,b.un,b.dn,mn,b.hm,p1,gn,b.n3,fee,b.p15,pp]
  · linarith only[gn,b.bn,p1,band.cap,failure,b.sn,band.cc,jo,b.p8,b.p11,endcross,debitG256w00allx,mn,fee,b.n0,band.xx,b.ha,b.p15,b.dn,b.hm,lm,b.hb,jt,b.ht,b.p14,b.un,pp]
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
