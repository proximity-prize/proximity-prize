import ProximityPrize.SubmissionBinaryLower.Price72
import ProximityPrize.SubmissionBinaryLower.LocalJointG256Price72E
import ProximityPrize.SubmissionBinaryLower.LocalJointG256Price72D
import ProximityPrize.SubmissionBinaryLower.LocalJointG256Price72Z
import ProximityPrize.SubmissionBinaryLower.DropAux72
import ProximityPrize.SubmissionBinaryLower.DropPrice722
import ProximityPrize.SubmissionBinaryLower.DropPrice721
import ProximityPrize.SubmissionBinaryLower.DropPrice720
import ProximityPrize.SubmissionBinaryLower.LocalPay72PriceProofG25663x100
import ProximityPrize.SubmissionBinaryLower.LocalPay72PriceProofG25663x162
import ProximityPrize.SubmissionBinaryLower.LocalPay72PriceProofG25663x217tr1
import ProximityPrize.SubmissionBinaryLower.LocalPay72PriceProofG25663x227tr0
import ProximityPrize.SubmissionBinaryLower.LocalPay72PriceProofG25663x227tr4
import ProximityPrize.SubmissionBinaryLower.LocalPay72PriceProofG25663x236

import ProximityPrize.SubmissionBinaryLower.LocalPay72PriceProofG25663x259
import ProximityPrize.SubmissionBinaryLower.LocalPay72PriceProofG25663x262tr1
import ProximityPrize.SubmissionBinaryLower.LocalPay72PriceProofG25663x262tr2

import ProximityPrize.SubmissionBinaryLower.LocalPay72PriceProofG25663x419
import ProximityPrize.SubmissionBinaryLower.LocalPay72PriceProofG25663x474taltr5
import ProximityPrize.SubmissionBinaryLower.LocalPay72PriceProofG25663x789

import ProximityPrize.SubmissionBinaryLower.Price71
import ProximityPrize.SubmissionBinaryLower.LocalPay71PriceProofG25663x141hh0u0r1
import ProximityPrize.SubmissionBinaryLower.LocalPay71PriceProofG25663x142
import ProximityPrize.SubmissionBinaryLower.LocalPay71PriceProofG25663x145
import ProximityPrize.SubmissionBinaryLower.LocalPay71PriceProofG25663x163
import ProximityPrize.SubmissionBinaryLower.LocalPay71PriceProofG25663x178
import ProximityPrize.SubmissionBinaryLower.LocalPay71PriceProofG25663x181
import ProximityPrize.SubmissionBinaryLower.LocalPay71PriceProofG25663x225
import ProximityPrize.SubmissionBinaryLower.LocalPay71PriceProofG25663x232
import ProximityPrize.SubmissionBinaryLower.LocalPay71PriceProofG25663x252
import ProximityPrize.SubmissionBinaryLower.LocalPay71PriceProofG25663x262

import ProximityPrize.SubmissionBinaryLower.LocalPay71PriceProofG25663x302
import ProximityPrize.SubmissionBinaryLower.LocalPay71PriceProofG25663x312

import ProximityPrize.SubmissionBinaryLower.LocalPay71PriceProofG25663x478gen71s0r17
import ProximityPrize.SubmissionBinaryLower.LocalPay71PriceProofG25663x478gen71s0r18
import ProximityPrize.SubmissionBinaryLower.LocalPay71PriceProofG25663x478gen71s0r19


import ProximityPrize.SubmissionBinaryLower.LocalPay71PriceProofG25663x70
import ProximityPrize.SubmissionBinaryLower.LocalPay71PriceProofG25663x97y0r12
import ProximityPrize.SubmissionBinaryLower.AnyGPsi70
import ProximityPrize.SubmissionBinaryLower.AnyGAux70
import ProximityPrize.SubmissionBinaryLower.Pay69PriceProofG25663N4
import ProximityPrize.SubmissionBinaryLower.AffineLocal0x68
import ProximityPrize.SubmissionBinaryLower.AffineLocal1x68
import ProximityPrize.SubmissionBinaryLower.AffineLocal2x68
import ProximityPrize.SubmissionBinaryLower.AffineLocal4x68
import ProximityPrize.SubmissionBinaryLower.AffineLocal5x68
import ProximityPrize.SubmissionBinaryLower.LocalG256At1024x65
import ProximityPrize.SubmissionBinaryLower.LocalG256At2048x65
import ProximityPrize.SubmissionBinaryLower.LocalG256At256x65
import ProximityPrize.SubmissionBinaryLower.LocalG256At512x65
import ProximityPrize.SubmissionBinaryLower.PointG25663
import ProximityPrize.SubmissionBinaryLower.StationaryG64Bound64
import ProximityPrize.SubmissionBinaryLower.PriceSiteExtra61
import ProximityPrize.SubmissionBinaryLower.PriceSiteG256y60
import ProximityPrize.SubmissionBinaryLower.Price60
set_option Elab.async false

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 12000000
set_option maxRecDepth 7200
private def WitG256New70 (sel:FifthJet.Trial) (P:ℤ) (db dt back δ R z K U y low b v a:ℚ):Prop:=
 ∃ (j c x S W:ℚ),Band53 P z y j c x∧Fee53 .g z y (8*z+2*K-4*U-4*R) S ∧
  (∀ d:Line53,Eligible53 .g P d → 0≤d.total P db dt back δ R z K U y low b v a j c x S) ∧
  MixFee62 sel z y (8*z+2*K-4*U-4*R) W ∧
  Rebate72 P sel z y j (8*z+2*K-4*U-4*R) S W ∧
  JWitness72 P sel db dt back δ R z K U y low b v a j c x S W ∧
  ∀ (d:Line53) (C:ℤ),MixEligible62 sel P d C → 0≤d.total P db dt back δ R z K U y low b v a j c x S + C*W

private def PriceG256New70 (t n m v db dt du ix back:ℚ):Prop:=
 ∀j l g:ℚ,0≤ j → j≤dt → j≤m → 0≤ l → l≤n → 0≤ g → g≤db→
   -340868128000+1100000*t+20000*back+3863250*n+1413000*m-1336750*v-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j-8100000*l+12000000*g≤0 →
   (1384613170649856-4398279200*t-80038240*back-3046649318*n-5673928600*m+5315231162*v-7225152160*db-1284435840*dt+4478317440*du-6403059200*ix-17925441118*j-12200000000*l+20840000000*g<0 ∨
    1284076797476992-4080424400*t-87101680*back-2577184851*n-2789394400*m+4978354149*v-7862777960*db-2103794880*dt+4167526080*du-6968134400*ix-19906763251*j-12200000000*l+20840000000*g<0 ∨
    1384613266649856-4398279200*t-80038240*back-5478925358*n-5673928600*m+5315231162*v-7225152160*db-1284435840*dt+4478317440*du-6403059200*ix-17925546518*j-7600000000*l+20840000000*g<0 ∨
    1200856531791488-3807119600*t-93175120*back-2173094689*n-3814346440*m+4687838271*v-8411034840*db-2808313920*dt+3900294720*du-7454009600*ix-17745870769*j-12200000000*l+20840000000*g<0 ∨
    1111233166107264-3503538800*t-99921360*back-1729438377*n-2868127840*m+4375527543*v-9020027000*db-3590877760*dt+3603460160*du-7993708800*ix-17109353017*j-12200000000*l+20840000000*g<0 ∨
    1314669249190016-4178553200*t-84921040*back-2717975113*n-4976208520*m+5074039447*v-7665929200*db-1850840640*dt+4263474240*du-6793683200*ix-18059411353*j-12200000000*l+20840000000*g<0 ∨
    1127994428699520-3561182000*t-98640400*back-1813420525*n-3047282880*m+4434357795*v-8904392360*db-3442286400*dt+3659822400*du-7891232000*ix-17253281205*j-12200000000*l+20840000000*g<0)

private theorem activeG256y60psi70 {P:ℤ} (hp:256≤P) (lev:Levels53 P) {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (fit65:Fits60 x z) (low:x 4+x 5≤19000) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<281067000000) (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowI x) (le:lossE x)
 (w:WitG256New70 .psi P db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):
 PriceG256New70 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
  have b:=mv.base53
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨joint,cr,xr,sr,w2,band,fee,prices,mfee,drop72,j72,duo⟩:=w
  have pp:256≤(P:ℚ):=by exact_mod_cast hp
  have mn:4*((x 18-x 19)/2)+2*256≤x 15-2*x 19:=by linarith only[pp,band.mn]
  simp only[Fee53] at fee
  have p1:=prices ⟨8044652534,5578096649,-15689365966,3440637817,4404050526,-7844684103,-2137440352,1000,132991214,4998697468,0,960,-2303086640,2120,216744797,303386,160701839⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rG256y60p1 hp⟩
  norm_num[Line53.total,Line53.offset] at p1
  have q0:=prices ⟨612222,321897,-615705,150000,358553,-363201,-103513,2,22446,7,9255,64581,-193674,17,19421,12756,8647⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rG256a62p0 hp⟩
  norm_num[Line53.total,Line53.offset] at q0
  intro j l g jn jt jo ln lm gn gm failure
  simp only[MixFee62] at mfee
  rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee mfee
   have levels:P=256∨P=512∨P=1024∨P=2048:=by unfold Levels53 at lev;omega
   rcases levels with heq|heq|heq|heq
   ·have hpp:(P:ℚ)=256:=by exact_mod_cast heq
    have fine:=band.fine (by omega)
    have fine256:=band.fine256 (by omega)
    have rate70_3:=duo ⟨1779856524,1852557918,-1740642407,390620949,1047309611,-1437914560,-283658625,0,37834961,2875834119,26160209,38944877,-567099270,100,55114770,0,8760194⟩ 44634074 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At256x65_8⟩
    norm_num[Line53.total,Line53.offset] at rate70_3
    have rate70_4:=duo ⟨1651725210,1203138469,-1729518106,346902196,1023598789,-1370484985,-260323979,0,37152691,2740974970,27853215,41464926,-553670159,100,53705823,0,5737012⟩ 47869960 ⟨by decide,by decide,by decide,by rw[heq];exact cashG256x68p47a988ab15⟩
    norm_num[Line53.total,Line53.offset] at rate70_4
    have rate70_5:=duo ⟨9153956739,4536978542,-9533685365,1651143669,6617360102,-8268487771,-1365600621,0,218298595,12000005000,219334404,323101713,-3594033823,100,359546225,29033959,0⟩ 344792175 ⟨by decide,by decide,by decide,by rw[heq];exact fixG70s4h256⟩
    norm_num[Line53.total,Line53.offset] at rate70_5
    rcases band.p256 heq with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|i0
    ·have extra71x0:=duo ⟨16263749163,3000,-29999997000,3402571963,11597428437,-15000000000,-2660040290,0,30000000000,30000000120,361891765,533094600,-6297178429,30000000010,616778990,0,0⟩ 638343778 ⟨by decide,by decide,by decide,by rw[heq];exact pay71PriceProofG25663x141hh0u0r1⟩
     norm_num[Line53.total,Line53.offset] at extra71x0
     have extra71x1:=duo ⟨30000003000,30000003000,-29999997000,-1574756684,27771392263,-26196619579,-1574764684,0,919057829,30000005000,1296757304,1910228523,-14967156960,100,1483879326,0,334531139⟩ 1003477568 ⟨by decide,by decide,by decide,by rw[heq];exact pay71PriceProofG25663x70⟩
     norm_num[Line53.total,Line53.offset] at extra71x1
     right;right;right;right;left
     linarith only[u0,b.p9,b.p10,b.p14,b.p15,b.p16,b.dn,b.tn,b.r0,b.r3,b.r4,b.r6,fee,mfee,jn,lm,gn,failure,hpp,rate70_3,rate70_4,i0,i1,i3,extra71x0,extra71x1]
    ·have extra71x0:=duo ⟨16263749163,3000,-29999997000,3402571963,11597428437,-15000000000,-2660040290,0,30000000000,30000000120,361891765,533094600,-6297178429,30000000010,616778990,0,0⟩ 638343778 ⟨by decide,by decide,by decide,by rw[heq];exact pay71PriceProofG25663x141hh0u0r1⟩
     norm_num[Line53.total,Line53.offset] at extra71x0
     have extra71x1:=duo ⟨30000003000,30000003000,-29999997000,-1574756684,27771392263,-26196619579,-1574764684,0,919057829,30000005000,1296757304,1910228523,-14967156960,100,1483879326,0,334531139⟩ 1003477568 ⟨by decide,by decide,by decide,by rw[heq];exact pay71PriceProofG25663x70⟩
     norm_num[Line53.total,Line53.offset] at extra71x1
     right;right;right;right;left
     linarith only[u0,b.p9,b.p10,b.p14,b.p15,b.p16,b.dn,b.tn,b.r0,b.r3,b.r4,b.r6,fee,mfee,jn,lm,gn,failure,hpp,rate70_3,rate70_4,i0,i1,i3,extra71x0,extra71x1]
    ·have extra71x0:=duo ⟨30000003000,30000003000,-29999997000,-1574756684,27771392263,-26196619579,-1574764684,0,919057829,30000005000,1296757304,1910228523,-14967156960,100,1483879326,0,334531139⟩ 1003477568 ⟨by decide,by decide,by decide,by rw[heq];exact pay71PriceProofG25663x70⟩
     norm_num[Line53.total,Line53.offset] at extra71x0
     right;right;right;right;left
     linarith only[fit65.den,u0,b.p9,b.p10,b.p14,b.p15,b.p16,b.dn,b.tn,b.r0,b.r3,b.r4,b.r6,band.cc,band.xx,fee,mfee,p1,jn,lm,gn,failure,hpp,rate70_3,rate70_4,i0,i1,extra71x0]

    ·have extra72a100x0:=duo ⟨28115209978,26841331826,-29999997000,5148042627,19327786522,-24475813149,-4328251586,0,710338232,30000005000,545394527,802532916,-10317850084,100,1000167895,0,472781020⟩ 343692553 ⟨by decide,by decide,by decide,by rw[heq];exact pay72PriceProofG25663x100⟩
     norm_num[Line53.total,Line53.offset] at extra72a100x0
     have extra72a100x1:=duo ⟨18597875479,18597875479,-39999997000,2483992511,17516007889,-20000000000,-2505942659,0,800480228,35010065150,750503256,1105549220,-9679871188,10,996805153,733194907,0⟩ 582177676 ⟨by decide,by decide,by decide,by rw[heq];exact pay72PriceProofG25663x227tr4⟩
     norm_num[Line53.total,Line53.offset] at extra72a100x1
     right;right;right;left
     linarith only[b.tn,u0,b.n0,b.n1,b.n3,b.p9,b.p15,b.p16,b.dn,b.sn,b.ha,b.r0,b.r3,b.r4,b.r6,band.cc,band.xx,fee,mfee,pp,mn,jn,lm,gn,failure,i0,i2,extra72a100x0,extra72a100x1]
    ·have extra71x0:=prices ⟨4814386393,4530750429,-4448158303,1579597192,2014714323,-3594311115,-974329748,0,65587260,2296515264,0,200,-1067524241,10,102286362,0,73153222⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71PriceProofG25663x478gen71s0r19 (by omega)⟩
     norm_num[Line53.total,Line53.offset] at extra71x0
     have extra71x1:=duo ⟨30000003000,30000003000,-29999997000,-1574756684,27771392263,-26196619579,-1574764684,0,919057829,30000005000,1296757304,1910228523,-14967156960,100,1483879326,0,334531139⟩ 1003477568 ⟨by decide,by decide,by decide,by rw[heq];exact pay71PriceProofG25663x70⟩
     norm_num[Line53.total,Line53.offset] at extra71x1
     right;right;right;right;left
     linarith only[fit65.den,u0,b.n3,b.p9,b.p15,b.p16,b.dn,b.tn,b.sn,b.ha,b.r0,b.r3,b.r4,b.r6,band.cc,band.xx,fee,mfee,mn,p1,jn,lm,gn,failure,hpp,i0,i2,extra71x0,extra71x1]
    ·have ct81a0:=prices ⟨17730337,17787734,-16708074,3629808,10175181,-13804390,-2802598,0,386645,50,251154,2211314,-5329808,20,506365,96331,335045⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact pointG256_2_63⟩
     norm_num[Line53.total,Line53.offset] at ct81a0
     have extra71x0:=prices ⟨4814386393,4530750429,-4448158303,1579597192,2014714323,-3594311115,-974329748,0,65587260,2296515264,0,200,-1067524241,10,102286362,0,73153222⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71PriceProofG25663x478gen71s0r19 (by omega)⟩
     norm_num[Line53.total,Line53.offset] at extra71x0
     have extra71x1:=duo ⟨30000003000,30000003000,-29999997000,-1574756684,27771392263,-26196619579,-1574764684,0,919057829,30000005000,1296757304,1910228523,-14967156960,100,1483879326,0,334531139⟩ 1003477568 ⟨by decide,by decide,by decide,by rw[heq];exact pay71PriceProofG25663x70⟩
     norm_num[Line53.total,Line53.offset] at extra71x1
     right;right;right;right;left
     linarith only[fit65.den,u0,b.n3,b.p9,b.p15,b.p16,b.dn,b.tn,b.sn,b.ha,b.r0,b.r3,b.r4,b.r6,band.cc,band.xx,fee,mfee,pp,mn,p1,jn,lm,gn,failure,i0,i2,extra71x0,extra71x1]
    ·have ct82a0:=duo ⟨1644287223,1205619114,-1731864888,341603337,1030828795,-1372416132,-255178212,0,29879241,5000,27888327,41086914,-554391906,100,55291951,0,5504135⟩ 47282147 ⟨by decide,by decide,by decide,by rw[heq];exact cashG256x68p6cace8e338⟩
     norm_num[Line53.total,Line53.offset] at ct82a0
     have ct82a2:=prices ⟨17730337,17787734,-16708074,3629808,10175181,-13804390,-2802598,0,386645,50,251154,2211314,-5329808,20,506365,96331,335045⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact pointG256_2_63⟩
     norm_num[Line53.total,Line53.offset] at ct82a2
     have extra71x0:=duo ⟨30000003000,30000003000,-29999997000,-1574756684,27771392263,-26196619579,-1574764684,0,919057829,30000005000,1296757304,1910228523,-14967156960,100,1483879326,0,334531139⟩ 1003477568 ⟨by decide,by decide,by decide,by rw[heq];exact pay71PriceProofG25663x70⟩
     norm_num[Line53.total,Line53.offset] at extra71x0
     right;right;right;right;left
     linarith only[fit65.den,u0,b.p9,b.p10,b.p14,b.p15,b.p16,b.dn,b.tn,b.r0,b.r3,b.r4,b.r6,band.cc,band.xx,fee,mfee,p1,jn,lm,gn,failure,hpp,fine256,i0,ct82a0,ct82a2,extra71x0]
   ·have hpp:(P:ℚ)=512:=by exact_mod_cast heq
    have fine:=band.fine (by omega)
    have fine256:=band.fine256 (by omega)
    have big:512≤P:=by omega
    have rate70_2:=duo ⟨1754015519,1861176161,-1748795582,359080969,1085558767,-1444623736,-275547253,0,37660526,2889252472,26282194,39313941,-581672522,100,57411669,0,28916263⟩ 15297580 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At512x65_11⟩
    norm_num[Line53.total,Line53.offset] at rate70_2
    have rate70_3:=duo ⟨5731513148,1026978682,-7119572322,862510029,4776679977,-5639174006,-777581898,0,170722704,6068054911,181754055,270170683,-2622126360,388978478,271307876,114336864,0⟩ 198981711 ⟨by decide,by decide,by decide,by exact anyG70s4h512 (by omega)⟩
    norm_num[Line53.total,Line53.offset] at rate70_3
    have rate70_4:=duo ⟨1642020581,1206375063,-1732580043,337305552,1035715074,-1373004627,-254772275,0,32756540,2746014253,27899027,41732139,-560333261,100,56523228,0,5323562⟩ 47722381 ⟨by decide,by decide,by decide,by rw[heq];exact cashG512x68p9e20c25c59⟩
    norm_num[Line53.total,Line53.offset] at rate70_4
    rcases band.p512 heq with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1⟩|⟨i0,i1,i2⟩|i0
    ·have extra72a134x0:=duo ⟨21968531141,3000,-39999997000,3835223824,16164776576,-20000000000,-3200028652,0,40000000000,40000000120,540378508,804392200,-8804659230,40000000010,900545850,134144495,0⟩ 800007090 ⟨by decide,by decide,by decide,by rw[heq];exact pay72PriceProofG25663x257tr12⟩
     norm_num[Line53.total,Line53.offset] at extra72a134x0
     have extra72a134x1:=duo ⟨15720087338,15720087338,-29999997000,-1313537963,23995711741,-22682173378,-1313538163,0,693533151,120,1098117631,1634626723,-12926947363,10,1290930650,0,276697135⟩ 878825125 ⟨by decide,by decide,by decide,by rw[heq];exact pay71PriceProofG25663x97y0r12⟩
     norm_num[Line53.total,Line53.offset] at extra72a134x1
     right;right;right;right;left
     linarith only[b.tn,u0,b.n0,b.n3,b.p9,b.p15,b.p16,b.dn,b.sn,b.ha,b.r0,b.r3,b.r4,b.r6,fee,mfee,jn,lm,gn,failure,hpp,rate70_2,i0,i1,i3,i4,band.mn,extra72a134x0,extra72a134x1]

    ·have extra72a136x0:=duo ⟨21968531141,3000,-39999997000,3835223824,16164776576,-20000000000,-3200028652,0,40000000000,40000000120,540378508,804392200,-8804659230,40000000010,900545850,134144495,0⟩ 800007090 ⟨by decide,by decide,by decide,by rw[heq];exact pay72PriceProofG25663x257tr12⟩
     norm_num[Line53.total,Line53.offset] at extra72a136x0
     have extra72a136x1:=duo ⟨27170998771,30000003000,-29999997000,2875954654,27124061346,-30000000000,-3277350602,0,1186085496,30000005000,1192335637,1774882019,-15033728553,100,1592261319,1249553792,0⟩ 819337984 ⟨by decide,by decide,by decide,by rw[heq];exact pay72PriceProofG25663x259⟩
     norm_num[Line53.total,Line53.offset] at extra72a136x1
     right;right;right;right;left
     linarith only[b.tn,u0,b.n0,b.n3,b.p9,b.p15,b.p16,b.dn,b.sn,b.ha,b.r0,b.r3,b.r4,b.r6,band.xx,fee,mfee,jn,lm,gn,failure,hpp,rate70_2,i0,i1,i2,i3,extra72a136x0,extra72a136x1]
    ·right;right;right;left
     linarith only[b.tn,crs3,u0,b.n0,b.n1,b.p9,b.p15,b.p16,b.dn,b.sn,b.ha,b.r0,b.r3,b.r4,b.r6,band.cc,band.xx,fee,mfee,p1,jn,lm,gn,failure,hpp,rate70_2,rate70_3,i0,i1,band.mn]
    ·have qfine512:=band.fine512 (by omega)
     have extra71x0:=prices ⟨5062281047,4530750429,-4448158303,1579597192,2014714323,-3594311115,-974329748,0,65587260,2296515264,0,200,-1067524241,10,102286362,0,73153222⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71PriceProofG25663x478gen71s0r17 (by omega)⟩
     norm_num[Line53.total,Line53.offset] at extra71x0
     have extra71x1:=duo ⟨15720087338,15720087338,-29999997000,-1313537963,23995711741,-22682173378,-1313538163,0,693533151,120,1098117631,1634626723,-12926947363,10,1290930650,0,276697135⟩ 878825125 ⟨by decide,by decide,by decide,by rw[heq];exact pay71PriceProofG25663x97y0r12⟩
     norm_num[Line53.total,Line53.offset] at extra71x1
     right;right;right;right;left
     linarith only[b.tn,b.hz,u0,b.n0,b.n3,b.p9,b.p15,b.p16,b.dn,b.sn,b.ha,b.r0,b.r3,b.r4,b.r6,band.cc,fee,mfee,jn,lm,gn,failure,hpp,rate70_2,i0,i1,qfine512,extra71x0,extra71x1]
    ·have ct100a0:=duo ⟨1640378946,1206922565,-1733098001,337863939,1035582910,-1373430849,-252113106,0,27831230,5000,27906776,41546485,-559187399,100,56034455,0,4790453⟩ 48656917 ⟨by decide,by decide,by decide,by rw[heq];exact cashG512x68pd97a308cbb⟩
     norm_num[Line53.total,Line53.offset] at ct100a0
     have qfine512:=band.fine512 (by omega)
     right;right;right;right;left
     linarith only[b.tn,u0,b.n0,b.n1,b.p9,b.p14,b.p15,b.p16,b.dn,b.sn,b.ha,b.r0,b.r3,b.r4,b.r6,band.cc,band.xx,fee,mfee,jn,lm,gn,failure,hpp,rate70_2,rate70_3,i0,ct100a0,qfine512]
   ·have hpp:(P:ℚ)=1024:=by exact_mod_cast heq
    have fine:=band.fine (by omega)
    have fine256:=band.fine256 (by omega)
    have sup:1024≤P:=by omega
    have big:512≤P:=by omega
    have rate70_3:=duo ⟨1619647147,1213836835,-1739639154,311990426,1066839082,-1378813508,-246957287,0,30936499,5000,28004643,41451442,-570295036,100,56066504,0,26389885⟩ 18087676 ⟨by decide,by decide,by decide,by rw[heq];exact cashG1024x68p55a5a11f93⟩
    norm_num[Line53.total,Line53.offset] at rate70_3
    have rate70_5:=duo ⟨5731513148,1026978682,-7119572322,862510029,4776679977,-5639174006,-777581898,0,170722704,6068054911,181754055,270170683,-2622126360,388978478,271307876,114336864,0⟩ 198981711 ⟨by decide,by decide,by decide,by exact anyG70s4h512 (by omega)⟩
    norm_num[Line53.total,Line53.offset] at rate70_5
    rcases band.p1024 heq with ⟨i0,i1,i2,i3,i4⟩|i0
    ·have extra71x0:=duo ⟨20720176419,23332066590,-22217298386,3901136795,14630567735,-18531688529,-3162248264,0,30000000000,30000005000,440542318,659534349,-7894589548,100,787805799,0,0⟩ 790562058 ⟨by decide,by decide,by decide,by rw[heq];exact pay71PriceProofG25663x178⟩
     norm_num[Line53.total,Line53.offset] at extra71x0

     have extra72a162x0:=duo ⟨27946993183,26847897382,-29999997000,5015298822,19460820723,-24476103545,-4227591501,0,30000000000,30000005000,545261953,813912350,-10390019563,100,1008593595,0,458371876⟩ 371717383 ⟨by decide,by decide,by decide,by rw[heq];exact pay72PriceProofG25663x162⟩
     norm_num[Line53.total,Line53.offset] at extra72a162x0
     right;right;right;left
     linarith only[b.tn,crs3,u0,b.n0,b.n1,b.p9,b.p15,b.p16,b.dn,b.sn,b.ha,b.r0,b.r3,b.r4,b.r6,fee,mfee,p1,jn,lm,gn,failure,hpp,rate70_5,i0,i1,i3,i4,band.mn,extra72a162x0]
    ·have qfine512:=band.fine512 (by omega)
     right;right;right;left
     linarith only[crs3,u0,b.n1,b.n3,b.p9,b.p13,b.p15,b.p16,b.dn,b.tn,b.sn,b.ha,b.r0,b.r3,b.r4,b.r6,band.cc,band.xx,fee,mfee,jn,lm,gn,failure,hpp,rate70_3,rate70_5,i0,band.mn,qfine512]
   ·have hpp:(P:ℚ)=2048:=by exact_mod_cast heq
    have fine:=band.fine (by omega)
    have fine256:=band.fine256 (by omega)
    have fine2048:=band.fine2048 (by omega)
    have sup:1024≤P:=by omega
    have big:512≤P:=by omega
    have rate70_0:=duo ⟨1771353450,1855393781,-1743325238,381148608,1058989629,-1440122238,-279789945,0,30901059,1144552644,26200349,39213121,-568803875,3449999826,56109577,0,8312594⟩ 45009703 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At2048x65_1⟩
    norm_num[Line53.total,Line53.offset] at rate70_0
    have rate70_2:=duo ⟨5731513148,1026978682,-7119572322,862510029,4776679977,-5639174006,-777581898,0,170722704,6068054911,181754055,270170683,-2622126360,388978478,271307876,114336864,0⟩ 198981711 ⟨by decide,by decide,by decide,by exact anyG70s4h512 (by omega)⟩
    norm_num[Line53.total,Line53.offset] at rate70_2
    have extra72a174x0:=prices ⟨29479599510,3000,-39999997000,-2725490300,40000000200,-37274509500,-2725490500,0,1767988613,120,2155979515,3040556861,-20775635626,10,1888317331,1201708367,1068955042⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay72PriceProofG25663x398taltr7 (by omega)⟩
    norm_num[Line53.total,Line53.offset] at extra72a174x0
    have extra72a174x1:=prices ⟨1000003000,979067899,-939808584,194443981,573192396,-767620377,-146452404,0,20861360,5000,14857234,21083582,-306908807,100,30045037,7592115,18217590⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay72PriceProofG25663x799 (by omega)⟩
    norm_num[Line53.total,Line53.offset] at extra72a174x1
    right;right;right;right;left
    linarith only[mfee,b.p10,rate70_2,fit65.gap,u0,b.n1,b.p9,b.p14,b.p15,b.p16,b.dn,b.tn,b.sn,b.ha,b.r0,b.r3,b.r4,b.r6,band.cc,band.xx,fee,p1,jn,lm,gn,failure,hpp,fine2048,band.mn,extra72a174x0,extra72a174x1]
  ·rw[max_eq_right cut] at fee mfee
   have levels:P=256∨P=512∨P=1024∨P=2048:=by unfold Levels53 at lev;omega
   rcases levels with heq|heq|heq|heq
   ·have hpp:(P:ℚ)=256:=by exact_mod_cast heq
    have fine:=band.fine (by omega)
    have fine256:=band.fine256 (by omega)
    have rate70_1:=prices ⟨17730337,17787734,-16708074,3629808,10175181,-13804390,-2802598,0,386645,50,251154,2211314,-5329808,20,506365,96331,335045⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact pointG256_2_63⟩
    norm_num[Line53.total,Line53.offset] at rate70_1
    have rate70_3:=duo ⟨1779856524,1852557918,-1740642407,390620949,1047309611,-1437914560,-283658625,0,37834961,2875834119,26160209,38944877,-567099270,100,55114770,0,8760194⟩ 44634074 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At256x65_8⟩
    norm_num[Line53.total,Line53.offset] at rate70_3
    have rate70_4:=duo ⟨1651725210,1203138469,-1729518106,346902196,1023598789,-1370484985,-260323979,0,37152691,2740974970,27853215,41464926,-553670159,100,53705823,0,5737012⟩ 47869960 ⟨by decide,by decide,by decide,by rw[heq];exact cashG256x68p47a988ab15⟩
    norm_num[Line53.total,Line53.offset] at rate70_4
    have rate70_5:=duo ⟨9153956739,4536978542,-9533685365,1651143669,6617360102,-8268487771,-1365600621,0,218298595,12000005000,219334404,323101713,-3594033823,100,359546225,29033959,0⟩ 344792175 ⟨by decide,by decide,by decide,by rw[heq];exact fixG70s4h256⟩
    norm_num[Line53.total,Line53.offset] at rate70_5
    have rate70_8:=duo ⟨1644287223,1205619114,-1731864888,341603337,1030828795,-1372416132,-255178212,0,29879241,5000,27888327,41086914,-554391906,100,55291951,0,5504135⟩ 47282147 ⟨by decide,by decide,by decide,by rw[heq];exact cashG256x68p6cace8e338⟩
    norm_num[Line53.total,Line53.offset] at rate70_8
    rcases band.p256 heq with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|i0
    ·have extra71x0:=duo ⟨16263749163,3000,-29999997000,3402571963,11597428437,-15000000000,-2660040290,0,30000000000,30000000120,361891765,533094600,-6297178429,30000000010,616778990,0,0⟩ 638343778 ⟨by decide,by decide,by decide,by rw[heq];exact pay71PriceProofG25663x141hh0u0r1⟩
     norm_num[Line53.total,Line53.offset] at extra71x0
     have extra71x1:=duo ⟨21223826706,24838620075,-22008419001,3917844281,14641846895,-18559675175,-3201514070,0,508032173,30000005000,454983511,677250827,-7909527807,100,776815704,0,0⟩ 800378499 ⟨by decide,by decide,by decide,by rw[heq];exact pay71PriceProofG25663x142⟩
     norm_num[Line53.total,Line53.offset] at extra71x1
     have extra71x2:=duo ⟨30000003000,30000003000,-29999997000,-1574756684,27771392263,-26196619579,-1574764684,0,919057829,30000005000,1296757304,1910228523,-14967156960,100,1483879326,0,334531139⟩ 1003477568 ⟨by decide,by decide,by decide,by rw[heq];exact pay71PriceProofG25663x70⟩
     norm_num[Line53.total,Line53.offset] at extra71x2
     obtain ⟨feeGain,mfeeGain⟩:=drop72.1
     rw[max_eq_right cut] at feeGain
     change 2*w2+10*(P:ℚ)≤28*((x 18-x 19)/2)+5*(x 15-2*x 19-4*((x 18-x 19)/2))+2*max 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) at mfeeGain
     rw[max_eq_right cut] at mfeeGain
     by_contra! never
     obtain ⟨_,_,_,_,no4,_,no6⟩:=never
     obtain ⟨mode,J,jfee,jpr⟩:=j72
     cases mode with
     | e =>
      have payJet:=jpr ⟨105137248138,91728444693,-114752215441,20280435697,72516272567,-92796707865,-15312980232,0,150000000000,150000000120,2296832143,3383410619,-40397565404,150000000010,3901416181,0,375495301⟩ 2701759155 1300472060 ⟨by decide,by decide,by decide,by rw[heq];exact JointG256Price72E⟩
      norm_num[Line53.total,Line53.offset] at payJet
      simp only[JFee72] at jfee
      linarith only[u0,b.n0,b.n1,b.p9,b.p10,b.p15,b.p16,b.dn,b.tn,b.r3,b.r4,b.r6,pp,mn,jn,lm,gn,failure,i0,i1,i2,i3,i4,extra71x0,extra71x2,feeGain,mfeeGain,payJet,jfee,no4,no6]
     | d =>
      have payJet:=jpr ⟨28940134802,24716400659,-30361991008,6776223877,17811955480,-24588178957,-3923446398,0,660454180,49176358034,599474329,892321177,-10801026698,150000000010,1039885812,165889827,0⟩ 980861600 129322286 ⟨by decide,by decide,by decide,by rw[heq];exact JointG256Price72D⟩
      norm_num[Line53.total,Line53.offset] at payJet
      simp only[JFee72] at jfee
      linarith only[u0,b.n0,b.n1,b.p9,b.p10,b.p15,b.p16,b.dn,b.tn,b.r3,b.r4,b.r6,pp,mn,jn,lm,gn,failure,i0,i1,i2,i3,i4,extra71x0,extra71x2,feeGain,mfeeGain,payJet,jfee,no4,no6]
     | z =>
      have payJet:=jpr ⟨150000003000,150000003000,-149999997000,57377584240,150000000200,-92622415960,-341332721,0,150000000000,150000000120,5212103543,11727233161,-127321321778,150000000010,15133337158,11840606080,111053421⟩ 0 150000000000 ⟨by decide,by decide,by decide,by rw[heq];exact JointG256Price72Z⟩
      norm_num[Line53.total,Line53.offset] at payJet
      simp only[JFee72] at jfee
      linarith only[u0,b.n0,b.n1,b.p9,b.p10,b.p15,b.p16,b.dn,b.tn,b.r3,b.r4,b.r6,pp,mn,jn,lm,gn,failure,i0,i1,i2,i3,i4,extra71x0,extra71x2,feeGain,mfeeGain,payJet,jfee,no4,no6]
    ·have extra71x0:=duo ⟨16263749163,3000,-29999997000,3402571963,11597428437,-15000000000,-2660040290,0,30000000000,30000000120,361891765,533094600,-6297178429,30000000010,616778990,0,0⟩ 638343778 ⟨by decide,by decide,by decide,by rw[heq];exact pay71PriceProofG25663x141hh0u0r1⟩
     norm_num[Line53.total,Line53.offset] at extra71x0
     have extra71x1:=duo ⟨21223826706,24838620075,-22008419001,3917844281,14641846895,-18559675175,-3201514070,0,508032173,30000005000,454983511,677250827,-7909527807,100,776815704,0,0⟩ 800378499 ⟨by decide,by decide,by decide,by rw[heq];exact pay71PriceProofG25663x142⟩
     norm_num[Line53.total,Line53.offset] at extra71x1
     have extra71x2:=duo ⟨30000003000,30000003000,-29999997000,-1574756684,27771392263,-26196619579,-1574764684,0,919057829,30000005000,1296757304,1910228523,-14967156960,100,1483879326,0,334531139⟩ 1003477568 ⟨by decide,by decide,by decide,by rw[heq];exact pay71PriceProofG25663x70⟩
     norm_num[Line53.total,Line53.offset] at extra71x2
     obtain ⟨feeGain,mfeeGain⟩:=drop72.1
     rw[max_eq_right cut] at feeGain
     change 2*w2+10*(P:ℚ)≤28*((x 18-x 19)/2)+5*(x 15-2*x 19-4*((x 18-x 19)/2))+2*max 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) at mfeeGain
     rw[max_eq_right cut] at mfeeGain
     have usepayDrop72x259a0r0:=duo ⟨2993590707,2607051856,-3263948999,561219163,2078092411,-2639311174,-453459138,0,40000000000,5278622468,65367833,97300588,-1127224950,40000000010,110189974,2092183,0⟩ 113364785 ⟨by decide,by decide,by decide,by rw[heq];exact payDrop72x259a0r0⟩
     norm_num[Line53.total,Line53.offset] at usepayDrop72x259a0r0
     by_contra! no72
     obtain ⟨no0,no1,no2,no3,no4,no5,no6⟩:=no72
     linarith only[u0,b.n1,b.p9,b.p10,b.p15,b.dn,b.tn,b.r3,b.r4,band.xx,jn,lm,gn,failure,hpp,i0,i1,i2,i3,extra71x0,extra71x2,feeGain,mfeeGain,usepayDrop72x259a0r0,no3,no4]
    ·have extra71x0:=duo ⟨16263749163,3000,-29999997000,3402571963,11597428437,-15000000000,-2660040290,0,30000000000,30000000120,361891765,533094600,-6297178429,30000000010,616778990,0,0⟩ 638343778 ⟨by decide,by decide,by decide,by rw[heq];exact pay71PriceProofG25663x141hh0u0r1⟩
     norm_num[Line53.total,Line53.offset] at extra71x0
     have extra71x1:=duo ⟨21223826706,24838620075,-22008419001,3917844281,14641846895,-18559675175,-3201514070,0,508032173,30000005000,454983511,677250827,-7909527807,100,776815704,0,0⟩ 800378499 ⟨by decide,by decide,by decide,by rw[heq];exact pay71PriceProofG25663x142⟩
     norm_num[Line53.total,Line53.offset] at extra71x1
     have extra71x2:=duo ⟨30000003000,30000003000,-29999997000,-1574756684,27771392263,-26196619579,-1574764684,0,919057829,30000005000,1296757304,1910228523,-14967156960,100,1483879326,0,334531139⟩ 1003477568 ⟨by decide,by decide,by decide,by rw[heq];exact pay71PriceProofG25663x70⟩
     norm_num[Line53.total,Line53.offset] at extra71x2
     obtain ⟨feeGain,mfeeGain⟩:=drop72.1
     rw[max_eq_right cut] at feeGain
     change 2*w2+10*(P:ℚ)≤28*((x 18-x 19)/2)+5*(x 15-2*x 19-4*((x 18-x 19)/2))+2*max 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) at mfeeGain
     rw[max_eq_right cut] at mfeeGain
     have usepayDrop72x267a0r0:=duo ⟨22612220772,15328357610,-25384923409,4273743919,15726256481,-20000000000,-3467910830,0,564735959,40000000120,494463057,736011295,-8507957519,10,826522849,0,0⟩ 866977721 ⟨by decide,by decide,by decide,by rw[heq];exact payDrop72x267a0r0⟩
     norm_num[Line53.total,Line53.offset] at usepayDrop72x267a0r0
     by_contra! no72
     obtain ⟨no0,no1,no2,no3,no4,no5,no6⟩:=no72
     linarith only[u0,ri,b.n0,b.n3,b.p8,b.p9,b.p14,b.p15,b.dn,b.r0,b.r3,b.r4,band.cc,jn,lm,gn,failure,hpp,i0,i1,extra71x1,mfeeGain,usepayDrop72x267a0r0,no3,no4]

    ·have extra72a217x0:=duo ⟨28035890869,28035890869,-39999997000,5226569087,19443186744,-24669755431,-4263350467,0,675026912,40000000120,603108941,897731317,-10503412900,1695472548,1031410637,0,0⟩ 1062961759 ⟨by decide,by decide,by decide,by rw[heq];exact pay72PriceProofG25663x217tr1⟩
     norm_num[Line53.total,Line53.offset] at extra72a217x0
     right;right;right;right;left
     linarith only[b.tn,u0,ri,b.n0,b.n3,b.p9,b.p10,b.p14,b.p15,b.dn,b.r3,b.r4,band.cc,band.xx,fee,mfee,jn,lm,gn,failure,hpp,rate70_4,rate70_5,i0,i2,extra72a217x0]
    ·have extra71x0:=duo ⟨16263749163,3000,-29999997000,3402571963,11597428437,-15000000000,-2660040290,0,30000000000,30000000120,361891765,533094600,-6297178429,30000000010,616778990,0,0⟩ 638343778 ⟨by decide,by decide,by decide,by rw[heq];exact pay71PriceProofG25663x141hh0u0r1⟩
     norm_num[Line53.total,Line53.offset] at extra71x0
     have extra71x1:=duo ⟨21223826706,24838620075,-22008419001,3917844281,14641846895,-18559675175,-3201514070,0,508032173,30000005000,454983511,677250827,-7909527807,100,776815704,0,0⟩ 800378499 ⟨by decide,by decide,by decide,by rw[heq];exact pay71PriceProofG25663x142⟩
     norm_num[Line53.total,Line53.offset] at extra71x1
     have extra71x2:=duo ⟨29193516806,26897773430,-29999997000,5606015307,18855862764,-24461862071,-4393040352,0,601955569,22025958712,545120589,1217960179,-10176361884,100,1024314306,0,56661004⟩ 928193603 ⟨by decide,by decide,by decide,by rw[heq];exact pay71PriceProofG25663x145⟩
     norm_num[Line53.total,Line53.offset] at extra71x2
     have extra71x3:=duo ⟨30000003000,30000003000,-29999997000,-1574756684,27771392263,-26196619579,-1574764684,0,919057829,30000005000,1296757304,1910228523,-14967156960,100,1483879326,0,334531139⟩ 1003477568 ⟨by decide,by decide,by decide,by rw[heq];exact pay71PriceProofG25663x70⟩
     norm_num[Line53.total,Line53.offset] at extra71x3

     have extra72a227x0:=duo ⟨36564243059,32112470245,-39999997000,6762262452,25595252838,-32357514890,-5511116798,0,809583557,32602562655,798098997,1175661408,-13844720202,10,1394503728,0,0⟩ 1377784248 ⟨by decide,by decide,by decide,by rw[heq];exact pay72PriceProofG25663x227tr0⟩
     norm_num[Line53.total,Line53.offset] at extra72a227x0
     have extra72a227x1:=duo ⟨18597875479,18597875479,-39999997000,2483992511,17516007889,-20000000000,-2505942659,0,800480228,35010065150,750503256,1105549220,-9679871188,10,996805153,733194907,0⟩ 582177676 ⟨by decide,by decide,by decide,by rw[heq];exact pay72PriceProofG25663x227tr4⟩
     norm_num[Line53.total,Line53.offset] at extra72a227x1
     by_contra! nope72
     obtain ⟨no0,no1,no2,no3,no4,no5,no6⟩:=nope72
     linarith only[b.tn,u0,ri,b.n0,b.p9,b.p10,b.p14,b.p15,b.dn,b.r3,b.r4,band.cc,band.xx,mfee,jn,lm,gn,failure,hpp,rate70_5,i0,i2,extra71x2,extra72a227x0,extra72a227x1,no3,no4]
    ·have extra71x0:=duo ⟨16263749163,3000,-29999997000,3402571963,11597428437,-15000000000,-2660040290,0,30000000000,30000000120,361891765,533094600,-6297178429,30000000010,616778990,0,0⟩ 638343778 ⟨by decide,by decide,by decide,by rw[heq];exact pay71PriceProofG25663x141hh0u0r1⟩
     norm_num[Line53.total,Line53.offset] at extra71x0
     have extra71x1:=duo ⟨29193516806,26897773430,-29999997000,5606015307,18855862764,-24461862071,-4393040352,0,601955569,22025958712,545120589,1217960179,-10176361884,100,1024314306,0,56661004⟩ 928193603 ⟨by decide,by decide,by decide,by rw[heq];exact pay71PriceProofG25663x145⟩
     norm_num[Line53.total,Line53.offset] at extra71x1
     right;right;right;left
     linarith only[b.tn,u0,ri,b.n0,b.n1,b.p9,b.p10,b.p14,b.p15,b.dn,b.r3,b.r4,band.cc,band.xx,fee,mfee,jn,lm,gn,failure,hpp,rate70_5,i0,i2,extra71x0,extra71x1]
    ·have qfine256:=band.fine256 (by omega)

     have extra72a236x0:=duo ⟨28115209978,26841331826,-29999997000,5148042627,19327786522,-24475813149,-4328251586,0,710338232,30000005000,545394527,802532916,-10317850084,100,1000167895,0,472781020⟩ 343692553 ⟨by decide,by decide,by decide,by rw[heq];exact pay72PriceProofG25663x100⟩
     norm_num[Line53.total,Line53.offset] at extra72a236x0
     have extra72a236x1:=duo ⟨18597875479,18597875479,-39999997000,2483992511,17516007889,-20000000000,-2505942659,0,800480228,35010065150,750503256,1105549220,-9679871188,10,996805153,733194907,0⟩ 582177676 ⟨by decide,by decide,by decide,by rw[heq];exact pay72PriceProofG25663x227tr4⟩
     norm_num[Line53.total,Line53.offset] at extra72a236x1
     have extra72a236x2:=duo ⟨30000003000,30000003000,-29999997000,5415308308,19436078311,-24851370619,-4303867928,0,566291066,5000,581792947,2285275428,-10465281951,100,1055723594,0,23712042⟩ 1004830867 ⟨by decide,by decide,by decide,by rw[heq];exact pay72PriceProofG25663x236⟩
     norm_num[Line53.total,Line53.offset] at extra72a236x2
     right;right;right;left
     linarith only[b.tn,crs3,u0,b.n0,b.p15,b.dn,b.sn,b.ha,b.ixn,b.r3,b.r4,band.cc,band.xx,band.zn,fee,mfee,pp,p1,jn,lm,gn,failure,fine256,rate70_8,i0,extra72a236x0,extra72a236x1,extra72a236x2]
   ·have hpp:(P:ℚ)=512:=by exact_mod_cast heq
    have fine:=band.fine (by omega)
    have fine256:=band.fine256 (by omega)
    have big:512≤P:=by omega
    have rate70_1:=duo ⟨1754015519,1861176161,-1748795582,359080969,1085558767,-1444623736,-275547253,0,37660526,2889252472,26282194,39313941,-581672522,100,57411669,0,28916263⟩ 15297580 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At512x65_11⟩
    norm_num[Line53.total,Line53.offset] at rate70_1
    have rate70_2:=duo ⟨1771240425,1855431476,-1743360899,381649224,1058518359,-1440151583,-279160715,0,33699160,2880308165,26200882,39192327,-572392089,100,57701251,0,8571999⟩ 44074183 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At512x65_12⟩
    norm_num[Line53.total,Line53.offset] at rate70_2
    have rate70_3:=duo ⟨1642020581,1206375063,-1732580043,337305552,1035715074,-1373004627,-254772275,0,32756540,2746014253,27899027,41732139,-560333261,100,56523228,0,5323562⟩ 47722381 ⟨by decide,by decide,by decide,by rw[heq];exact cashG512x68p9e20c25c59⟩
    norm_num[Line53.total,Line53.offset] at rate70_3
    have rate70_4:=duo ⟨5731513148,1026978682,-7119572322,862510029,4776679977,-5639174006,-777581898,0,170722704,6068054911,181754055,270170683,-2622126360,388978478,271307876,114336864,0⟩ 198981711 ⟨by decide,by decide,by decide,by exact anyG70s4h512 (by omega)⟩
    norm_num[Line53.total,Line53.offset] at rate70_4
    have rate70_6:=duo ⟨1640378946,1206922565,-1733098001,337863939,1035582910,-1373430849,-252113106,0,27831230,5000,27906776,41546485,-559187399,100,56034455,0,4790453⟩ 48656917 ⟨by decide,by decide,by decide,by rw[heq];exact cashG512x68pd97a308cbb⟩
    norm_num[Line53.total,Line53.offset] at rate70_6
    rcases band.p512 heq with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1⟩|⟨i0,i1,i2⟩|i0
    ·have extra71x0:=duo ⟨17020467237,19243717980,-17922038227,3163826564,11836189436,-15000000000,-2543346116,0,30000000000,30000005000,359870434,538241701,-6425298173,1365518499,652571225,0,0⟩ 635836545 ⟨by decide,by decide,by decide,by rw[heq];exact pay71PriceProofG25663x163⟩
     norm_num[Line53.total,Line53.offset] at extra71x0
     have extra71x1:=duo ⟨15720087338,15720087338,-29999997000,-1313537963,23995711741,-22682173378,-1313538163,0,693533151,120,1098117631,1634626723,-12926947363,10,1290930650,0,276697135⟩ 878825125 ⟨by decide,by decide,by decide,by rw[heq];exact pay71PriceProofG25663x97y0r12⟩
     norm_num[Line53.total,Line53.offset] at extra71x1
     obtain ⟨feeGain,mfeeGain⟩:=drop72.1
     rw[max_eq_right cut] at feeGain
     change 2*w2+10*(P:ℚ)≤28*((x 18-x 19)/2)+5*(x 15-2*x 19-4*((x 18-x 19)/2))+2*max 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) at mfeeGain
     rw[max_eq_right cut] at mfeeGain
     have usepayDrop72x325a0r0:=duo ⟨16305318312,3000,-20414364601,2831825582,11984154385,-14815979567,-2402696986,0,379959338,40000000120,398770808,596417578,-6492195822,10,656102790,87913236,0⟩ 600674192 ⟨by decide,by decide,by decide,by rw[heq];exact payDrop72x325a0r0⟩
     norm_num[Line53.total,Line53.offset] at usepayDrop72x325a0r0
     by_contra! no72
     obtain ⟨no0,no1,no2,no3,no4,no5,no6⟩:=no72
     linarith only[u0,b.n1,b.n3,b.p8,b.p9,b.p14,b.p15,b.dn,b.tn,b.r0,b.r3,b.r4,jn,lm,gn,failure,hpp,i0,i1,i3,i4,extra71x0,extra71x1,feeGain,mfeeGain,usepayDrop72x325a0r0,no4]
    ·have extra72a258x0:=duo ⟨21968531141,3000,-39999997000,3835223824,16164776576,-20000000000,-3200028652,0,40000000000,40000000120,540378508,804392200,-8804659230,40000000010,900545850,134144495,0⟩ 800007090 ⟨by decide,by decide,by decide,by rw[heq];exact pay72PriceProofG25663x257tr12⟩
     norm_num[Line53.total,Line53.offset] at extra72a258x0
     have extra72a258x1:=duo ⟨27170998771,30000003000,-29999997000,2875954654,27124061346,-30000000000,-3277350602,0,1186085496,30000005000,1192335637,1774882019,-15033728553,100,1592261319,1249553792,0⟩ 819337984 ⟨by decide,by decide,by decide,by rw[heq];exact pay72PriceProofG25663x259⟩
     norm_num[Line53.total,Line53.offset] at extra72a258x1
     have extra72a258x2:=duo ⟨17020467237,19243717980,-17922038227,3163826564,11836189436,-15000000000,-2543346116,0,30000000000,30000005000,359870434,538241701,-6425298173,1365518499,652571225,0,0⟩ 635836545 ⟨by decide,by decide,by decide,by rw[heq];exact pay71PriceProofG25663x163⟩
     norm_num[Line53.total,Line53.offset] at extra72a258x2
     right;right;right;right;left
     linarith only[b.tn,u0,ri,b.n0,b.n3,b.p9,b.p10,b.p15,b.dn,b.r3,b.r4,band.xx,mfee,jn,lm,gn,failure,hpp,i0,i1,i2,i3,extra72a258x0,extra72a258x1,extra72a258x2]
    ·have extra72a259x0:=duo ⟨27170998771,30000003000,-29999997000,2875954654,27124061346,-30000000000,-3277350602,0,1186085496,30000005000,1192335637,1774882019,-15033728553,100,1592261319,1249553792,0⟩ 819337984 ⟨by decide,by decide,by decide,by rw[heq];exact pay72PriceProofG25663x259⟩
     norm_num[Line53.total,Line53.offset] at extra72a259x0
     have extra72a259x1:=duo ⟨23185061633,40000003000,-39999997000,4274678692,15725321708,-20000000000,-3388694928,0,411555816,120,473576905,704953242,-8504087613,40000000010,855262846,0,0⟩ 847172738 ⟨by decide,by decide,by decide,by rw[heq];exact pay72PriceProofG25663x262tr2⟩
     norm_num[Line53.total,Line53.offset] at extra72a259x1
     right;right;right;right;left
     linarith only[u0,b.n1,b.p9,b.p10,b.p15,b.dn,b.tn,b.r3,b.r4,band.cc,band.xx,fee,mfee,jn,lm,gn,failure,hpp,rate70_1,rate70_3,i0,i1,band.mn,extra72a259x0,extra72a259x1]
    ·have qfine512:=band.fine512 (by omega)

     have qfine512:=band.fine512 (by omega)
     have extra72a262x0:=duo ⟨36480065633,32301767353,-39999997000,6728575764,25641875379,-32370450744,-5376913569,0,698020635,120,794500052,1182670270,-13894460690,10,1403691385,71441665,0⟩ 1344228392 ⟨by decide,by decide,by decide,by rw[heq];exact pay72PriceProofG25663x262tr1⟩
     norm_num[Line53.total,Line53.offset] at extra72a262x0
     have extra72a262x1:=duo ⟨23185061633,40000003000,-39999997000,4274678692,15725321708,-20000000000,-3388694928,0,411555816,120,473576905,704953242,-8504087613,40000000010,855262846,0,0⟩ 847172738 ⟨by decide,by decide,by decide,by rw[heq];exact pay72PriceProofG25663x262tr2⟩
     norm_num[Line53.total,Line53.offset] at extra72a262x1
     by_contra! nope72
     obtain ⟨no0,no1,no2,no3,no4,no5,no6⟩:=nope72
     linarith only[u0,ri,b.p9,b.p10,b.p14,b.p15,b.dn,b.tn,b.r3,b.r4,band.cc,band.xx,mfee,jn,lm,gn,failure,hpp,rate70_4,i0,qfine512,extra72a262x0,extra72a262x1,no3,no4]
    ·have qfine512:=band.fine512 (by omega)
     right;right;right;left
     linarith only[b.tn,u0,ri,b.n0,b.n1,b.n3,b.p8,b.p10,b.p11,b.p15,b.dn,b.sn,b.ha,b.r4,band.cc,band.xx,fee,mfee,jn,lm,gn,failure,hpp,rate70_4,rate70_6,i0,band.mn,qfine512]
   ·have hpp:(P:ℚ)=1024:=by exact_mod_cast heq
    have fine:=band.fine (by omega)
    have fine256:=band.fine256 (by omega)
    have sup:1024≤P:=by omega
    have big:512≤P:=by omega
    have rate70_4:=duo ⟨1641972478,1206391106,-1732595221,335564549,1037468567,-1373017116,-256374861,0,31747378,2404512491,27899254,41765130,-557198443,386,54988949,0,5257072⟩ 48322500 ⟨by decide,by decide,by decide,by rw[heq];exact cashG1024x68p4889f8cd69⟩
    norm_num[Line53.total,Line53.offset] at rate70_4
    have rate70_5:=duo ⟨5731513148,1026978682,-7119572322,862510029,4776679977,-5639174006,-777581898,0,170722704,6068054911,181754055,270170683,-2622126360,388978478,271307876,114336864,0⟩ 198981711 ⟨by decide,by decide,by decide,by exact anyG70s4h512 (by omega)⟩
    norm_num[Line53.total,Line53.offset] at rate70_5
    rcases band.p1024 heq with ⟨i0,i1,i2,i3,i4⟩|i0
    ·have extra71x0:=duo ⟨20720176419,23332066590,-22217298386,3901136795,14630567735,-18531688529,-3162248264,0,30000000000,30000005000,440542318,659534349,-7894589548,100,787805799,0,0⟩ 790562058 ⟨by decide,by decide,by decide,by rw[heq];exact pay71PriceProofG25663x178⟩
     norm_num[Line53.total,Line53.offset] at extra71x0
     obtain ⟨feeGain,mfeeGain⟩:=drop72.1
     rw[max_eq_right cut] at feeGain
     change 2*w2+10*(P:ℚ)≤28*((x 18-x 19)/2)+5*(x 15-2*x 19-4*((x 18-x 19)/2))+2*max 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) at mfeeGain
     rw[max_eq_right cut] at mfeeGain
     have minGain:=band.mn
     have usepayDrop72x366a0r0:=duo ⟨34931729869,3000,-39999997000,5946005717,21347465436,-27293470754,-4716598939,0,40000000000,40000000120,637562092,952001954,-11535856625,40000000010,1150103122,0,0⟩ 1155907390 ⟨by decide,by decide,by decide,by rw[heq];exact payDrop72x366a0r0⟩
     norm_num[Line53.total,Line53.offset] at usepayDrop72x366a0r0
     by_contra! no72
     obtain ⟨no0,no1,no2,no3,no4,no5,no6⟩:=no72
     linarith only[u0,b.p8,b.p9,b.p15,b.dn,b.tn,b.r0,b.r3,b.r4,jn,lm,gn,failure,cut,hpp,rate70_4,rate70_5,i0,i1,i3,i4,extra71x0,minGain,mfeeGain,usepayDrop72x366a0r0,no3,no4]
    ·have ct191a0:=duo ⟨1771624699,1779233286,-1671227201,370509347,1010303560,-1380805886,-274993212,0,30779057,10,25121519,167693982,-537704240,10000,51882821,0,9145429⟩ 41312016 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At1024x65_6⟩
     norm_num[Line53.total,Line53.offset] at ct191a0
     have qfine512:=band.fine512 (by omega)
     have extra71x0:=duo ⟨28550210993,25272818561,-29999997000,5188437758,19191057578,-24379479336,-4150579741,0,519705433,5000,575060042,858679538,-10359758275,100,1033473666,0,0⟩ 1037644935 ⟨by decide,by decide,by decide,by rw[heq];exact pay71PriceProofG25663x181⟩
     norm_num[Line53.total,Line53.offset] at extra71x0
     have extra71x1:=prices ⟨4814386393,4530750429,-4448158303,1579597192,2014714323,-3594311115,-974329748,0,65587260,2296515264,0,200,-1067524241,10,102286362,0,73153222⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71PriceProofG25663x478gen71s0r19 (by omega)⟩
     norm_num[Line53.total,Line53.offset] at extra71x1
     have extra71x2:=duo ⟨1000003000,979067899,-939808584,202335912,565300465,-767620377,-148274337,0,15878258,5000,13957234,20859957,-303897248,100,30026756,0,4290587⟩ 24196824 ⟨by decide,by decide,by decide,by rw[heq];exact pay71PriceProofG25663x680⟩
     norm_num[Line53.total,Line53.offset] at extra71x2
     right;right;right;left
     linarith only[u0,b.n1,b.n3,b.p15,b.dn,b.tn,b.sn,b.ha,b.ixn,b.r3,b.r4,band.cc,band.zn,fee,mfee,jn,lm,gn,failure,hpp,i0,qfine512,extra71x0,extra71x1,extra71x2]
   ·have hpp:(P:ℚ)=2048:=by exact_mod_cast heq
    have fine:=band.fine (by omega)
    have fine256:=band.fine256 (by omega)
    have fine2048:=band.fine2048 (by omega)
    have sup:1024≤P:=by omega
    have big:512≤P:=by omega
    have rate70_0:=duo ⟨1771353450,1855393781,-1743325238,381148608,1058989629,-1440122238,-279789945,0,30901059,1144552644,26200349,39213121,-568803875,3449999826,56109577,0,8312594⟩ 45009703 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At2048x65_1⟩
    norm_num[Line53.total,Line53.offset] at rate70_0
    have rate70_2:=duo ⟨5731513148,1026978682,-7119572322,862510029,4776679977,-5639174006,-777581898,0,170722704,6068054911,181754055,270170683,-2622126360,388978478,271307876,114336864,0⟩ 198981711 ⟨by decide,by decide,by decide,by exact anyG70s4h512 (by omega)⟩
    norm_num[Line53.total,Line53.offset] at rate70_2
    have qfine2048:=band.fine2048 (by omega)
    obtain ⟨feeGain,mfeeGain⟩:=drop72.1
    rw[max_eq_right cut] at feeGain
    change 2*w2+10*(P:ℚ)≤28*((x 18-x 19)/2)+5*(x 15-2*x 19-4*((x 18-x 19)/2))+2*max 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) at mfeeGain
    rw[max_eq_right cut] at mfeeGain
    have minGain:=band.mn
    have qfine2048:=band.fine2048 (by omega)
    by_contra! no72
    obtain ⟨no0,no1,no2,no3,no4,no5,no6⟩:=no72
    linarith only[crs3,u0,ri,b.n0,b.n1,b.p8,b.p9,b.p14,b.p15,b.dn,b.r0,b.r3,b.r4,band.cc,band.xx,p1,jn,lm,gn,failure,hpp,rate70_0,rate70_2,qfine2048,minGain,feeGain,mfeeGain,no4]

private theorem activeG256y60aux70 {P:ℤ} (hp:256≤P) (lev:Levels53 P) {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (fit65:Fits60 x z) (low:x 4+x 5≤19000) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<281067000000) (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowI x) (le:lossE x)
 (w:WitG256New70 .aux P db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):
 PriceG256New70 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
  have b:=mv.base53
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨joint,cr,xr,sr,w2,band,fee,prices,mfee,drop72,j72,duo⟩:=w
  have pp:256≤(P:ℚ):=by exact_mod_cast hp
  have mn:4*((x 18-x 19)/2)+2*256≤x 15-2*x 19:=by linarith only[pp,band.mn]
  simp only[Fee53] at fee
  have p1:=prices ⟨8044652534,5578096649,-15689365966,3440637817,4404050526,-7844684103,-2137440352,1000,132991214,4998697468,0,960,-2303086640,2120,216744797,303386,160701839⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rG256y60p1 hp⟩
  norm_num[Line53.total,Line53.offset] at p1
  have q0:=prices ⟨612222,321897,-615705,150000,358553,-363201,-103513,2,22446,7,9255,64581,-193674,17,19421,12756,8647⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rG256a62p0 hp⟩
  norm_num[Line53.total,Line53.offset] at q0
  intro j l g jn jt jo ln lm gn gm failure
  simp only[MixFee62] at mfee
  rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   have levels:P=256∨P=512∨P=1024∨P=2048:=by unfold Levels53 at lev;omega
   rcases levels with heq|heq|heq|heq
   ·have hpp:(P:ℚ)=256:=by exact_mod_cast heq
    have fine:=band.fine (by omega)
    have fine256:=band.fine256 (by omega)
    have rate70_1:=duo ⟨1786530609,1774262010,-1666524191,549333572,827609269,-1376935820,-71822755,0,288792096,2007464843,25051154,242329667,-746770184,156095136,48030165,36859206,5985230⟩ 26014189 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At256x65_6⟩
    norm_num[Line53.total,Line53.offset] at rate70_1
    rcases band.p256 heq with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|i0
    ·have ct233a0:=duo ⟨11760540692,2838935792,-11999997000,3717970742,6730374691,-4174068165,-287126915,-22,1580634004,5000,279073494,412740314,-5969817464,922269342,460913825,532142872,24896271⟩ 153711540 ⟨by decide,by decide,by decide,by exact anyG70s5h256 (by omega)⟩
     norm_num[Line53.total,Line53.offset] at ct233a0
     have ct233a2:=duo ⟨1786606743,1774196680,-2628563513,549253707,827654683,-1376908285,-71724455,0,15000000020,2007585497,25050605,242496128,-746860921,15000000000,48024493,36830806,5977038⟩ 26031813 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At256x65_1⟩
     norm_num[Line53.total,Line53.offset] at ct233a2
     have extra71x0:=duo ⟨30000003000,3000,-29999997000,3222808854,21304984333,-24527777187,3222800854,0,5541035855,30000005000,1226389359,1806571127,-18764075587,3233841718,1358129850,1105703733,214427438⟩ 538973603 ⟨by decide,by decide,by decide,by rw[heq];exact pay71PriceProofG25663x232⟩
     norm_num[Line53.total,Line53.offset] at extra71x0
     right;right;right;right;left
     linarith only[b.tn,fit65.den,u0,b.n0,b.p9,b.p10,b.p14,b.p15,b.p16,b.dn,b.r0,b.r3,b.r4,b.r6,fee,mfee,p1,jn,lm,gm,failure,hpp,rate70_1,i0,i1,i3,i4,ct233a2,extra71x0]
    ·have ct234a0:=duo ⟨11760540692,2838935792,-11999997000,3717970742,6730374691,-4174068165,-287126915,-22,1580634004,5000,279073494,412740314,-5969817464,922269342,460913825,532142872,24896271⟩ 153711540 ⟨by decide,by decide,by decide,by exact anyG70s5h256 (by omega)⟩
     norm_num[Line53.total,Line53.offset] at ct234a0
     have ct234a2:=duo ⟨1786606743,1774196680,-2628563513,549253707,827654683,-1376908285,-71724455,0,15000000020,2007585497,25050605,242496128,-746860921,15000000000,48024493,36830806,5977038⟩ 26031813 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At256x65_1⟩
     norm_num[Line53.total,Line53.offset] at ct234a2
     have extra72a342x0:=duo ⟨30000003000,3000,-29999997000,3222808854,21304984333,-24527777187,3222800854,0,5541035855,30000005000,1226389359,1806571127,-18764075587,3233841718,1358129850,1105703733,214427438⟩ 538973603 ⟨by decide,by decide,by decide,by rw[heq];exact pay71PriceProofG25663x232⟩
     norm_num[Line53.total,Line53.offset] at extra72a342x0
     right;right;right;right;left
     linarith only[b.tn,fit65.den,u0,b.n0,b.p9,b.p10,b.p14,b.p15,b.p16,b.dn,b.r0,b.r3,b.r4,b.r6,band.xx,fee,mfee,pp,p1,jn,lm,gm,failure,rate70_1,i0,i1,i3,ct234a2,extra72a342x0]
    ·have extra71x0:=duo ⟨30000003000,3000,-29999997000,3222808854,21304984333,-24527777187,3222800854,0,5541035855,30000005000,1226389359,1806571127,-18764075587,3233841718,1358129850,1105703733,214427438⟩ 538973603 ⟨by decide,by decide,by decide,by rw[heq];exact pay71PriceProofG25663x232⟩
     norm_num[Line53.total,Line53.offset] at extra71x0
     right;right;right;right;left
     linarith only[b.tn,fit65.gap,u0,b.n0,b.n1,b.p9,b.p10,b.p15,b.p16,b.dn,b.r0,b.r3,b.r4,b.r6,band.cc,band.xx,fee,mfee,pp,mn,p1,jn,lm,gm,failure,rate70_1,i0,i1,extra71x0]
    ·have extra71x0:=duo ⟨30000003000,3000,-29999997000,3222808854,21304984333,-24527777187,3222800854,0,5541035855,30000005000,1226389359,1806571127,-18764075587,3233841718,1358129850,1105703733,214427438⟩ 538973603 ⟨by decide,by decide,by decide,by rw[heq];exact pay71PriceProofG25663x232⟩
     norm_num[Line53.total,Line53.offset] at extra71x0
     right;right;right;right;left
     linarith only[b.tn,fit65.gap,u0,b.n0,b.n1,b.p9,b.p10,b.p15,b.p16,b.dn,b.r0,b.r3,b.r4,b.r6,band.cc,band.xx,fee,mfee,pp,mn,p1,jn,lm,gm,failure,rate70_1,i0,i2,extra71x0]
    ·have ct237a0:=duo ⟨358362232,250819430,-349537901,114112800,172759064,-286855864,-17355980,0,37665050,5000,5835646,14378479,-152724508,23005404,11664559,11847343,1446332⟩ 3834217 ⟨by decide,by decide,by decide,by rw[heq];exact cashG256x68p7a65db1022⟩
     norm_num[Line53.total,Line53.offset] at ct237a0
     have extra72a353x0:=duo ⟨30000003000,3000,-29999997000,3222808854,21304984333,-24527777187,3222800854,0,5541035855,30000005000,1226389359,1806571127,-18764075587,3233841718,1358129850,1105703733,214427438⟩ 538973603 ⟨by decide,by decide,by decide,by rw[heq];exact pay71PriceProofG25663x232⟩
     norm_num[Line53.total,Line53.offset] at extra72a353x0
     right;right;right;right;left
     linarith only[b.tn,fit65.gap,u0,b.n0,b.n1,b.p8,b.p9,b.p10,b.p15,b.p16,b.dn,b.r0,b.r3,b.r6,band.cc,band.xx,fee,mfee,mn,p1,jn,lm,gm,failure,hpp,rate70_1,i0,i2,extra72a353x0]
    ·have ct238a0:=duo ⟨358362232,250819430,-349537901,114112800,172759064,-286855864,-17355980,0,37665050,5000,5835646,14378479,-152724508,23005404,11664559,11847343,1446332⟩ 3834217 ⟨by decide,by decide,by decide,by rw[heq];exact cashG256x68p7a65db1022⟩
     norm_num[Line53.total,Line53.offset] at ct238a0
     right;left;linarith only[b.n1,b.p8,b.p9,b.p11,b.p14,b.p15,b.p16,b.op1,b.sn,b.ht,b.ha,b.hb,mv.core.plain53.r0,band.cc,band.xx,u0,fee,mfee,pp,p1,jn,ln,lm,gn,gm,failure,i0,i2,ct238a0,b.hz,jo,hpp]
    ·have ct239a0:=duo ⟨358362232,250819430,-349537901,114112800,172759064,-286855864,-17355980,0,37665050,5000,5835646,14378479,-152724508,23005404,11664559,11847343,1446332⟩ 3834217 ⟨by decide,by decide,by decide,by rw[heq];exact cashG256x68p7a65db1022⟩
     norm_num[Line53.total,Line53.offset] at ct239a0
     have qfine256:=band.fine256 (by omega)
     right;left
     linarith only[b.tn,fit65.variation,u0,b.n0,b.n1,b.p9,b.p10,b.p14,b.p15,b.p16,b.op1,b.dn,b.r0,b.r3,b.r4,b.r6,band.cc,band.xx,fee,mfee,p1,jn,lm,gm,failure,hpp,i0,ct239a0,qfine256]
   ·have hpp:(P:ℚ)=512:=by exact_mod_cast heq
    have fine:=band.fine (by omega)
    have fine256:=band.fine256 (by omega)
    have big:512≤P:=by omega
    have rate70_1:=duo ⟨1774880742,1778147362,-1670199877,558127555,821839975,-1379960510,-82056819,0,235777788,256076803,25106149,224044042,-734481054,133721999,51254573,44549383,6838068⟩ 22285333 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At512x65_10⟩
    norm_num[Line53.total,Line53.offset] at rate70_1
    have rate70_2:=duo ⟨1630797852,1210117959,-1736120961,522369374,853565044,-1375918417,-53045125,0,252859175,5000,27952005,41613811,-764038654,3351647455,55887390,50379639,4420427⟩ 23304822 ⟨by decide,by decide,by decide,by rw[heq];exact cashG512x68p279d7c6de0⟩
    norm_num[Line53.total,Line53.offset] at rate70_2
    have rate70_3:=duo ⟨11760540692,2838935792,-11999997000,3717970742,6730374691,-4174068165,-287126915,-22,1580634004,5000,279073494,412740314,-5969817464,922269342,460913825,532142872,24896271⟩ 153711540 ⟨by decide,by decide,by decide,by exact anyG70s5h256 (by omega)⟩
    norm_num[Line53.total,Line53.offset] at rate70_3
    have extra71x0:=duo ⟨24182896868,30000003000,-25928612231,4731208599,30000008000,-30000000000,4731200599,0,7642082630,5000,1696473267,2660711447,-26726984124,30000000100,1988893509,1687315469,279887401⟩ 746032205 ⟨by decide,by decide,by decide,by rw[heq];exact pay71PriceProofG25663x252⟩
    norm_num[Line53.total,Line53.offset] at extra71x0
    right;right;right;right;left
    linarith only[b.tn,b.hz,fit65.den,u0,b.n0,b.p9,b.p10,b.p14,b.p15,b.p16,b.dn,b.r0,b.r3,b.r4,b.r6,band.cap,band.cc,band.xx,fee,mfee,p1,jn,lm,gn,failure,hpp,rate70_1,rate70_2,band.mn,extra71x0]
   ·have hpp:(P:ℚ)=1024:=by exact_mod_cast heq
    have fine:=band.fine (by omega)
    have fine256:=band.fine256 (by omega)
    have sup:1024≤P:=by omega
    have big:512≤P:=by omega
    have rate70_0:=duo ⟨1776834566,1777495741,-2758876506,555809358,823650895,-1379453233,-81183782,0,232966481,10,25096925,167529811,-735571952,132540264,51578149,45684619,6765315⟩ 22088377 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At1024x65_7⟩
    norm_num[Line53.total,Line53.offset] at rate70_0
    have rate70_1:=duo ⟨11760540692,2838935792,-11999997000,3717970742,6730374691,-4174068165,-287126915,-22,1580634004,5000,279073494,412740314,-5969817464,922269342,460913825,532142872,24896271⟩ 153711540 ⟨by decide,by decide,by decide,by exact anyG70s5h256 (by omega)⟩
    norm_num[Line53.total,Line53.offset] at rate70_1
    have qfine512:=band.fine512 (by omega)
    have extra71x0:=duo ⟨30000003000,3000,-29999997000,4629935420,30000008000,-30000000000,4629927420,0,7047605905,5000,1731496871,2597250556,-26601014847,4210821647,2001197222,1940062516,250324856⟩ 701803591 ⟨by decide,by decide,by decide,by rw[heq];exact pay71PriceProofG25663x262⟩
    norm_num[Line53.total,Line53.offset] at extra71x0
    right;right;right;right;left
    linarith only[b.tn,fit65.den,u0,b.n0,b.n3,b.p9,b.p10,b.p14,b.p15,b.p16,b.dn,b.r0,b.r3,b.r4,b.r6,band.cc,band.xx,fee,mfee,p1,jn,lm,gm,failure,hpp,rate70_0,band.mn,qfine512,extra71x0]
   ·have hpp:(P:ℚ)=2048:=by exact_mod_cast heq
    have fine:=band.fine (by omega)
    have fine256:=band.fine256 (by omega)
    have fine2048:=band.fine2048 (by omega)
    have sup:1024≤P:=by omega
    have big:512≤P:=by omega
    have mixploc3:=duo ⟨1747274793,1863424263,-1750922369,562530500,883859351,-1446373851,-61775602,0,284356019,1161911176,26314014,39399667,-795637039,3488433626,56366419,45718266,5147967⟩ 25812724 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At2048x65_3⟩
    norm_num[Line53.total,Line53.offset] at mixploc3
    have extra72a398x0:=prices ⟨29479599510,3000,-39999997000,-2725490300,40000000200,-37274509500,-2725490500,0,1767988613,120,2155979515,3040556861,-20775635626,10,1888317331,1201708367,1068955042⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay72PriceProofG25663x398taltr7 (by omega)⟩
    norm_num[Line53.total,Line53.offset] at extra72a398x0
    right;right;right;right;left
    linarith only[b.n3,fit65.den,b.tn,crs3,u0,b.n0,b.n1,b.p8,b.p9,b.p14,b.p15,b.p16,b.dn,b.r0,b.r3,b.r4,b.r6,band.cc,band.xx,fee,mfee,p1,jn,lm,gn,failure,hpp,fine2048,mixploc3,band.mn,extra72a398x0]
  ·rw[max_eq_right cut] at fee
   have levels:P=256∨P=512∨P=1024∨P=2048:=by unfold Levels53 at lev;omega
   rcases levels with heq|heq|heq|heq
   ·have hpp:(P:ℚ)=256:=by exact_mod_cast heq
    have fine:=band.fine (by omega)
    have fine256:=band.fine256 (by omega)
    have rate70_0:=duo ⟨1786606743,1774196680,-2628563513,549253707,827654683,-1376908285,-71724455,0,15000000020,2007585497,25050605,242496128,-746860921,15000000000,48024493,36830806,5977038⟩ 26031813 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At256x65_1⟩
    norm_num[Line53.total,Line53.offset] at rate70_0
    have rate70_1:=duo ⟨1786530609,1774262010,-1666524191,549333572,827609269,-1376935820,-71822755,0,288792096,2007464843,25051154,242329667,-746770184,156095136,48030165,36859206,5985230⟩ 26014189 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At256x65_6⟩
    norm_num[Line53.total,Line53.offset] at rate70_1
    have rate70_2:=duo ⟨11760540692,2838935792,-11999997000,3717970742,6730374691,-4174068165,-287126915,-22,1580634004,5000,279073494,412740314,-5969817464,922269342,460913825,532142872,24896271⟩ 153711540 ⟨by decide,by decide,by decide,by exact anyG70s5h256 (by omega)⟩
    norm_num[Line53.total,Line53.offset] at rate70_2
    have rate70_3:=duo ⟨358362232,250819430,-349537901,114112800,172759064,-286855864,-17355980,0,37665050,5000,5835646,14378479,-152724508,23005404,11664559,11847343,1446332⟩ 3834217 ⟨by decide,by decide,by decide,by rw[heq];exact cashG256x68p7a65db1022⟩
    norm_num[Line53.total,Line53.offset] at rate70_3
    rcases band.p256 heq with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|i0
    ·have extra71x0:=duo ⟨30000003000,30000003000,30000003000,4697176312,30000008000,-25302831688,4697168312,0,7901960887,30000005000,1734858916,2555585897,-26764775334,4569934949,1979813909,1709652289,254636856⟩ 761655808 ⟨by decide,by decide,by decide,by rw[heq];exact pay71PriceProofG25663x225⟩
     norm_num[Line53.total,Line53.offset] at extra71x0
     have extra71x1:=duo ⟨30000003000,5065773702,-29999997000,-56999867,17589901218,-17532885351,-57007867,0,2651908758,30000005000,1394903185,2038113812,-11160738234,1660168856,542416359,1613552303,0⟩ 276694793 ⟨by decide,by decide,by decide,by rw[heq];exact pay71PriceProofG25663x289⟩
     norm_num[Line53.total,Line53.offset] at extra71x1

     have extra72a419x0:=duo ⟨30000003000,30000003000,3170897401,16907702575,30000008000,-13092305425,-2250475156,0,5688234143,30000005000,1286050621,1894456756,-25935869165,3974721965,2113182254,2960351439,0⟩ 573472789 ⟨by decide,by decide,by decide,by rw[heq];exact pay72PriceProofG25663x419⟩
     norm_num[Line53.total,Line53.offset] at extra72a419x0
     right;right;right;left
     linarith only[b.tn,u0,b.n0,b.n1,b.p9,b.p10,b.p15,b.dn,b.r3,b.r4,fee,mfee,mn,jn,lm,gm,failure,hpp,rate70_0,i0,i1,i3,i4,extra71x0,extra71x1,extra72a419x0]
    ·have extra72a420x0:=duo ⟨30000003000,30000003000,3170897401,16907702575,30000008000,-13092305425,-2250475156,0,5688234143,30000005000,1286050621,1894456756,-25935869165,3974721965,2113182254,2960351439,0⟩ 573472789 ⟨by decide,by decide,by decide,by rw[heq];exact pay72PriceProofG25663x419⟩
     norm_num[Line53.total,Line53.offset] at extra72a420x0
     have extra72a420x1:=duo ⟨30000003000,30000003000,30000003000,4697176312,30000008000,-25302831688,4697168312,0,7901960887,30000005000,1734858916,2555585897,-26764775334,4569934949,1979813909,1709652289,254636856⟩ 761655808 ⟨by decide,by decide,by decide,by rw[heq];exact pay71PriceProofG25663x225⟩
     norm_num[Line53.total,Line53.offset] at extra72a420x1
     have extra72a420x2:=duo ⟨30000003000,5065773702,-29999997000,-56999867,17589901218,-17532885351,-57007867,0,2651908758,30000005000,1394903185,2038113812,-11160738234,1660168856,542416359,1613552303,0⟩ 276694793 ⟨by decide,by decide,by decide,by rw[heq];exact pay71PriceProofG25663x289⟩
     norm_num[Line53.total,Line53.offset] at extra72a420x2
     right;right;right;left
     linarith only[b.tn,u0,b.n0,b.n1,b.p9,b.p10,b.p15,b.dn,b.r3,b.r4,band.xx,fee,mfee,jn,lm,gm,failure,hpp,rate70_0,i0,i1,i2,i3,extra72a420x0,extra72a420x1,extra72a420x2]
    ·have extra71x0:=duo ⟨30000003000,30000003000,30000003000,4697176312,30000008000,-25302831688,4697168312,0,7901960887,30000005000,1734858916,2555585897,-26764775334,4569934949,1979813909,1709652289,254636856⟩ 761655808 ⟨by decide,by decide,by decide,by rw[heq];exact pay71PriceProofG25663x225⟩
     norm_num[Line53.total,Line53.offset] at extra71x0
     have extra71x1:=duo ⟨30000003000,5065773702,-29999997000,-56999867,17589901218,-17532885351,-57007867,0,2651908758,30000005000,1394903185,2038113812,-11160738234,1660168856,542416359,1613552303,0⟩ 276694793 ⟨by decide,by decide,by decide,by rw[heq];exact pay71PriceProofG25663x289⟩
     norm_num[Line53.total,Line53.offset] at extra71x1
     right;right;right;left
     linarith only[b.tn,b.hz,u0,b.n0,b.n3,b.p9,b.p10,b.p15,b.dn,b.r3,b.r4,band.cc,band.xx,fee,mfee,mn,jn,lm,gm,failure,hpp,rate70_1,rate70_2,i0,i1,extra71x0,extra71x1]
    ·have extra71x0:=duo ⟨30000003000,3000,-29999997000,3222808854,21304984333,-24527777187,3222800854,0,5541035855,30000005000,1226389359,1806571127,-18764075587,3233841718,1358129850,1105703733,214427438⟩ 538973603 ⟨by decide,by decide,by decide,by rw[heq];exact pay71PriceProofG25663x232⟩
     norm_num[Line53.total,Line53.offset] at extra71x0
     have extra71x1:=duo ⟨30000003000,5065773702,-29999997000,-56999867,17589901218,-17532885351,-57007867,0,2651908758,30000005000,1394903185,2038113812,-11160738234,1660168856,542416359,1613552303,0⟩ 276694793 ⟨by decide,by decide,by decide,by rw[heq];exact pay71PriceProofG25663x289⟩
     norm_num[Line53.total,Line53.offset] at extra71x1
     right;right;right;left
     linarith only[b.tn,b.hz,u0,b.n0,b.n3,b.p9,b.p10,b.p15,b.dn,b.r3,b.r4,band.cc,band.xx,fee,mfee,mn,jn,lm,gm,failure,hpp,rate70_1,rate70_2,i0,i2,extra71x0,extra71x1]
    ·have extra72a433x0:=duo ⟨30000003000,30000003000,3170897401,16907702575,30000008000,-13092305425,-2250475156,0,5688234143,30000005000,1286050621,1894456756,-25935869165,3974721965,2113182254,2960351439,0⟩ 573472789 ⟨by decide,by decide,by decide,by rw[heq];exact pay72PriceProofG25663x419⟩
     norm_num[Line53.total,Line53.offset] at extra72a433x0
     have extra72a433x1:=duo ⟨30000003000,3000,-29999997000,3222808854,21304984333,-24527777187,3222800854,0,5541035855,30000005000,1226389359,1806571127,-18764075587,3233841718,1358129850,1105703733,214427438⟩ 538973603 ⟨by decide,by decide,by decide,by rw[heq];exact pay71PriceProofG25663x232⟩
     norm_num[Line53.total,Line53.offset] at extra72a433x1
     have extra72a433x2:=duo ⟨30000003000,5065773702,-29999997000,-56999867,17589901218,-17532885351,-57007867,0,2651908758,30000005000,1394903185,2038113812,-11160738234,1660168856,542416359,1613552303,0⟩ 276694793 ⟨by decide,by decide,by decide,by rw[heq];exact pay71PriceProofG25663x289⟩
     norm_num[Line53.total,Line53.offset] at extra72a433x2
     right;right;right;left
     linarith only[b.tn,crs3,u0,b.n0,b.p9,b.p10,b.p15,b.dn,b.r3,b.r4,band.cc,band.xx,fee,mfee,pp,mn,jn,lm,gm,failure,rate70_1,rate70_3,i0,i2,extra72a433x0,extra72a433x1,extra72a433x2]
    ·right;left;linarith only[b.n0,b.n1,b.p9,b.p10,b.p15,b.op1,b.sn,b.ht,b.hb,b.r4,band.cc,band.xx,u0,fee,mfee,pp,mn,p1,jn,lm,gn,gm,failure,cut,i0,i2,rate70_3,b.hz,jo,hpp]
    ·have qfine256:=band.fine256 (by omega)
     right;left
     linarith only[b.tn,u0,b.n0,b.n1,b.p8,b.p11,b.p15,b.op1,b.dn,b.sn,b.ht,b.ha,b.ixn,b.r3,band.cc,band.xx,fee,mfee,mn,p1,jn,lm,gm,failure,cut,hpp,rate70_3,i0,qfine256]
   ·have hpp:(P:ℚ)=512:=by exact_mod_cast heq
    have fine:=band.fine (by omega)
    have fine256:=band.fine256 (by omega)
    have big:512≤P:=by omega
    have rate70_2:=duo ⟨1630797852,1210117959,-1736120961,522369374,853565044,-1375918417,-53045125,0,252859175,5000,27952005,41613811,-764038654,3351647455,55887390,50379639,4420427⟩ 23304822 ⟨by decide,by decide,by decide,by rw[heq];exact cashG512x68p279d7c6de0⟩
    norm_num[Line53.total,Line53.offset] at rate70_2
    have rate70_3:=duo ⟨11760540692,2838935792,-11999997000,3717970742,6730374691,-4174068165,-287126915,-22,1580634004,5000,279073494,412740314,-5969817464,922269342,460913825,532142872,24896271⟩ 153711540 ⟨by decide,by decide,by decide,by exact anyG70s5h256 (by omega)⟩
    norm_num[Line53.total,Line53.offset] at rate70_3
    have extra71x0:=duo ⟨24182896868,30000003000,-25928612231,4731208599,30000008000,-30000000000,4731200599,0,7642082630,5000,1696473267,2660711447,-26726984124,30000000100,1988893509,1687315469,279887401⟩ 746032205 ⟨by decide,by decide,by decide,by rw[heq];exact pay71PriceProofG25663x252⟩
    norm_num[Line53.total,Line53.offset] at extra71x0
    have extra71x1:=duo ⟨30000003000,30000003000,-29766848874,9071073438,18263654589,-27334712027,-385746893,0,3728324814,5000,818312003,1624133669,-16110779707,30000000100,1293133774,1683118477,32145581⟩ 373305664 ⟨by decide,by decide,by decide,by rw[heq];exact pay71PriceProofG25663x302⟩
    norm_num[Line53.total,Line53.offset] at extra71x1
    obtain ⟨feeGain,mfeeGain⟩:=drop72.1
    rw[max_eq_right cut] at feeGain
    change 2*w2+10*(P:ℚ)≤36*((x 18-x 19)/2)+5*(x 15-2*x 19-4*((x 18-x 19)/2)) at mfeeGain
    have minGain:=band.mn
    have usepayDrop72x566b0r2:=duo ⟨28483374605,24370909273,-39999997000,8705776228,15698283608,-24404059436,-648720163,0,40000000000,40000000120,598568751,1385242775,-14010769711,40000000010,1061478717,1133473909,54060014⟩ 391859546 ⟨by decide,by decide,by decide,by rw[heq];exact payDrop72x566b0r2⟩
    norm_num[Line53.total,Line53.offset] at usepayDrop72x566b0r2
    have usepayDrop72x566b1r1:=duo ⟨34952697272,13779730243,-39999997000,10306600117,12536744275,-22843343992,-1687653692,0,5599945365,120,155490301,2781210362,-11570208831,2905037592,715289234,60291698,140637788⟩ 484172930 ⟨by decide,by decide,by decide,by rw[heq];exact payDrop72x566b1r1⟩
    norm_num[Line53.total,Line53.offset] at usepayDrop72x566b1r1
    have qfine512:=band.fine512 (by omega)
    by_contra! no72
    obtain ⟨no0,no1,no2,no3,no4,no5,no6⟩:=no72
    have cases72:(x 15-2*x 19=1024∧joint≤1∧(x 18-x 19)/2=0∧cr≤0∧xr≤0)∨2048≤x 15-2*x 19:=by
     rcases band.p512 heq with a|⟨a,_⟩|⟨a,_⟩|⟨a,_⟩|a
     ·exact .inl a
     ·right;linarith only[a]
     ·right;linarith only[a]
     ·right;linarith only[a]
     ·right;linarith only[a]
    rcases cases72 with ⟨ar0,ar1,ar2,ar3,ar4⟩|ar0
    ·linarith only[u0,ri,b.n3,b.p9,b.p10,b.p15,b.dn,b.tn,b.r3,b.r4,jn,lm,gn,failure,hpp,minGain,feeGain,mfeeGain,ar0,ar1,ar3,ar4,usepayDrop72x566b0r2,usepayDrop72x566b1r1,no3,no4]
    ·linarith only[u0,b.n1,b.p9,b.p10,b.p15,b.dn,b.tn,b.r3,b.r4,band.cc,band.xx,jn,lm,gn,failure,hpp,extra71x0,extra71x1,minGain,qfine512,feeGain,mfeeGain,ar0,usepayDrop72x566b1r1,no3,no4]
   ·have hpp:(P:ℚ)=1024:=by exact_mod_cast heq
    have fine:=band.fine (by omega)
    have fine256:=band.fine256 (by omega)
    have sup:1024≤P:=by omega
    have big:512≤P:=by omega
    have rate70_0:=duo ⟨1776834566,1777495741,-2758876506,555809358,823650895,-1379453233,-81183782,0,232966481,10,25096925,167529811,-735571952,132540264,51578149,45684619,6765315⟩ 22088377 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At1024x65_7⟩
    norm_num[Line53.total,Line53.offset] at rate70_0
    have rate70_1:=duo ⟨11760540692,2838935792,-11999997000,3717970742,6730374691,-4174068165,-287126915,-22,1580634004,5000,279073494,412740314,-5969817464,922269342,460913825,532142872,24896271⟩ 153711540 ⟨by decide,by decide,by decide,by exact anyG70s5h256 (by omega)⟩
    norm_num[Line53.total,Line53.offset] at rate70_1
    have qfine512:=band.fine512 (by omega)
    have extra71x0:=duo ⟨30000003000,3000,30000003000,8163169160,30000008000,-30000000000,309,0,4457474023,5000,1761725639,2642593709,-23536517334,3304648615,1781785486,3072142914,0⟩ 479762867 ⟨by decide,by decide,by decide,by rw[heq];exact pay71PriceProofG25663x312⟩
    norm_num[Line53.total,Line53.offset] at extra71x0
    right;right;right;right;left
    linarith only[b.tn,u0,ri,b.n0,b.n1,b.n3,b.p9,b.p10,b.p14,b.p15,b.dn,b.r3,b.r4,band.cc,band.xx,fee,mfee,jn,lm,gm,failure,hpp,rate70_0,band.mn,qfine512,extra71x0]
   ·have hpp:(P:ℚ)=2048:=by exact_mod_cast heq
    have fine:=band.fine (by omega)
    have fine256:=band.fine256 (by omega)
    have fine2048:=band.fine2048 (by omega)
    have sup:1024≤P:=by omega
    have big:512≤P:=by omega
    have mixploc3:=duo ⟨1747274793,1863424263,-1750922369,562530500,883859351,-1446373851,-61775602,0,284356019,1161911176,26314014,39399667,-795637039,3488433626,56366419,45718266,5147967⟩ 25812724 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At2048x65_3⟩
    norm_num[Line53.total,Line53.offset] at mixploc3
    have extra72a474x0:=prices ⟨29479599510,3000,-39999997000,-2725490300,40000000200,-37274509500,-2725490500,0,1767988613,120,2155979515,3040556861,-20775635626,10,1888317331,1201708367,1068955042⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay72PriceProofG25663x398taltr7 (by omega)⟩
    norm_num[Line53.total,Line53.offset] at extra72a474x0
    have extra72a474x1:=prices ⟨40000003000,3000,-39999997000,88934313,40000000200,-40000000000,-6507722432,0,3026760675,120,2697374684,4038209600,-18266398565,10,1307830546,4346084727,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay72PriceProofG25663x474taltr5 (by omega)⟩
    norm_num[Line53.total,Line53.offset] at extra72a474x1
    right;right;right;left
    linarith only[b.tn,crs3,u0,b.n0,b.n3,b.p8,b.p9,b.p14,b.p15,b.dn,b.r0,b.r3,b.r4,band.cc,band.xx,fee,mfee,p1,jn,lm,gn,failure,hpp,fine2048,mixploc3,band.mn,extra72a474x0,extra72a474x1]

private theorem activeG256y60skip70 {P:ℤ} (hp:256≤P) (lev:Levels53 P) {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (fit65:Fits60 x z) (low:x 4+x 5≤19000) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<281067000000) (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowI x) (le:lossE x)
 (w:WitG256New70 .skip P db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):
 PriceG256New70 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
  have b:=mv.base53
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨joint,cr,xr,sr,w2,band,fee,prices,mfee,drop72,j72,duo⟩:=w
  have pp:256≤(P:ℚ):=by exact_mod_cast hp
  have mn:4*((x 18-x 19)/2)+2*256≤x 15-2*x 19:=by linarith only[pp,band.mn]
  simp only[Fee53] at fee
  have p1:=prices ⟨8044652534,5578096649,-15689365966,3440637817,4404050526,-7844684103,-2137440352,1000,132991214,4998697468,0,960,-2303086640,2120,216744797,303386,160701839⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rG256y60p1 hp⟩
  norm_num[Line53.total,Line53.offset] at p1
  have q0:=prices ⟨612222,321897,-615705,150000,358553,-363201,-103513,2,22446,7,9255,64581,-193674,17,19421,12756,8647⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rG256a62p0 hp⟩
  norm_num[Line53.total,Line53.offset] at q0
  intro j l g jn jt jo ln lm gn gm failure
  simp only[MixFee62] at mfee
  rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   have levels:P=256∨P=512∨P=1024∨P=2048:=by unfold Levels53 at lev;omega
   rcases levels with heq|heq|heq|heq
   ·have hpp:(P:ℚ)=256:=by exact_mod_cast heq
    have fine:=band.fine (by omega)
    have fine256:=band.fine256 (by omega)
    have rate70_1:=duo ⟨1791803465,1772503458,-1664860536,354516375,1021057458,-1375566813,-426599404,0,15000000020,2751133676,25026263,166320062,-392746786,15000010000,1525607,45917918,27655400⟩ 0 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At256x65_3⟩
    norm_num[Line53.total,Line53.offset] at rate70_1
    have rate70_2:=duo ⟨1791803465,1772503458,-1664860536,354516375,1021057458,-1375566813,-426599404,0,131206233,2751133676,25026263,166320062,-392746786,10000,1525607,45917918,27655400⟩ 0 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At256x65_4⟩
    norm_num[Line53.total,Line53.offset] at rate70_2
    have rate70_3:=duo ⟨1726137347,1178321251,-1706040105,308905305,1042275835,-1351165141,-411672558,0,124931685,5000,27501945,40816631,-392002642,100,894040,52558944,25639517⟩ 0 ⟨by decide,by decide,by decide,by rw[heq];exact cashG256x68pb9177ed997⟩
    norm_num[Line53.total,Line53.offset] at rate70_3
    rcases band.p256 heq with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|i0
    ·have extra71x0:=duo ⟨30000003000,8682503021,-29999997000,-5026127994,30000008000,-13708636015,-5026135994,0,3873538210,30000005000,1747510708,2230605376,-11277072138,30000000100,0,541523030,1072501005⟩ 0 ⟨by decide,by decide,by decide,by rw[heq];exact pay71PriceProofG25663x354⟩
     norm_num[Line53.total,Line53.offset] at extra71x0
     right;right;right;right;left
     linarith only[b.hz,fit65.den,u0,b.p9,b.p10,b.p15,b.p16,b.dn,b.tn,b.r0,b.r3,b.r4,b.r6,fee,mn,p1,jn,lm,gm,failure,hpp,rate70_2,rate70_3,i0,i1,i3,i4,extra71x0]
    ·have extra71x0:=duo ⟨30000003000,8682503021,-29999997000,-5026127994,30000008000,-13708636015,-5026135994,0,3873538210,30000005000,1747510708,2230605376,-11277072138,30000000100,0,541523030,1072501005⟩ 0 ⟨by decide,by decide,by decide,by rw[heq];exact pay71PriceProofG25663x354⟩
     norm_num[Line53.total,Line53.offset] at extra71x0
     right;right;right;right;left
     linarith only[b.hz,fit65.gap,u0,b.p9,b.p10,b.p15,b.p16,b.dn,b.tn,b.r0,b.r3,b.r4,b.r6,band.xx,fee,p1,jn,lm,gm,failure,hpp,rate70_2,rate70_3,i0,i1,i2,i3,extra71x0]

    ·have extra72a516x0:=duo ⟨30000003000,8682503021,-29999997000,-5026127994,30000008000,-13708636015,-5026135994,0,3873538210,30000005000,1747510708,2230605376,-11277072138,30000000100,0,541523030,1072501005⟩ 0 ⟨by decide,by decide,by decide,by rw[heq];exact pay71PriceProofG25663x354⟩
     norm_num[Line53.total,Line53.offset] at extra72a516x0
     right;right;right;right;left
     linarith only[fit65.gap,u0,b.p9,b.p10,b.p15,b.p16,b.dn,b.tn,b.r0,b.r3,b.r4,b.r6,band.cc,band.xx,fee,pp,mn,p1,jn,lm,gm,failure,rate70_2,rate70_3,i0,i1,extra72a516x0]

    ·have extra72a518x0:=duo ⟨30000003000,8682503021,-29999997000,-5026127994,30000008000,-13708636015,-5026135994,0,3873538210,30000005000,1747510708,2230605376,-11277072138,30000000100,0,541523030,1072501005⟩ 0 ⟨by decide,by decide,by decide,by rw[heq];exact pay71PriceProofG25663x354⟩
     norm_num[Line53.total,Line53.offset] at extra72a518x0
     right;right;right;right;left
     linarith only[fit65.gap,u0,b.p9,b.p10,b.p15,b.p16,b.dn,b.tn,b.r0,b.r3,b.r4,b.r6,band.cc,band.xx,fee,pp,mn,p1,jn,lm,gm,failure,rate70_2,rate70_3,i0,i2,extra72a518x0]
    ·right;left;linarith only[b.n0,b.n3,b.p11,b.p15,b.p16,b.p17,b.sn,b.ha,b.hb,b.ixn,b.r6,fit65.den,band.cc,band.xx,pp,u0,fee,mn,p1,jn,lm,gn,gm,failure,rate70_2,rate70_3,i0,i2]
    ·right;left
     linarith only[b.tn,fit65.den,u0,b.n0,b.n1,b.n3,b.p8,b.p10,b.p11,b.p15,b.p16,b.dn,b.sn,b.ha,b.ixn,b.r6,band.cc,band.xx,fee,p1,jn,lm,gm,failure,hpp,rate70_3,i0,i2,band.mn]
    ·by_contra! nope71
     obtain ⟨no0,no1,no2,no3,no4,no5,no6⟩:=nope71
     linarith only[b.tn,u0,b.n0,b.n1,b.n3,b.p9,b.p10,b.p15,b.p16,b.dn,b.r0,b.r3,b.r4,b.r6,band.cc,band.xx,fee,pp,mn,jn,lm,gm,failure,fine256,rate70_3,i0,no1,no3]
   ·have hpp:(P:ℚ)=512:=by exact_mod_cast heq
    have fine:=band.fine (by omega)
    have fine256:=band.fine256 (by omega)
    have big:512≤P:=by omega
    have rate70_0:=duo ⟨1790044105,1773050284,-1665436117,345977566,1030038372,-1376015833,-430725405,0,15000000020,2752031716,25034378,167221836,-388491912,15000000000,1170533,52536119,25133492⟩ 0 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At512x65_3⟩
    norm_num[Line53.total,Line53.offset] at rate70_0
    have rate70_1:=duo ⟨1791594112,1772573279,-1664926590,345922992,1029705196,-1375621168,-431475292,0,131029922,1628822535,25027251,168021180,-386212303,10000,0,52610867,25376411⟩ 0 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At512x65_9⟩
    norm_num[Line53.total,Line53.offset] at rate70_1
    have rate70_2:=duo ⟨12000003000,3000,-11999997000,834826163,10839899882,-11674710046,-2677505692,0,1069097722,5000,408855821,951548378,-4483330195,100,140920659,352557883,318759991⟩ 0 ⟨by decide,by decide,by decide,by exact anyG70s6h512 (by omega)⟩
    norm_num[Line53.total,Line53.offset] at rate70_2
    rcases band.p512 heq with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1⟩|⟨i0,i1,i2⟩|i0
    ·right;right;right;right;left
     linarith only[b.tn,fit65.gap,u0,b.n0,b.n1,b.p9,b.p10,b.p15,b.p16,b.dn,b.r0,b.r3,b.r4,b.r6,fee,p1,jn,lm,gm,failure,hpp,rate70_1,rate70_2,i0,i1,i3,i4,band.mn]
    ·right;right;right;right;left
     linarith only[b.tn,crs3,u0,b.n0,b.n1,b.p8,b.p9,b.p15,b.p16,b.dn,b.r0,b.r3,b.r4,b.r6,band.xx,fee,p1,jn,lm,gm,failure,hpp,rate70_1,rate70_2,i0,i1,i2,i3]
    ·right;right;right;right;left
     linarith only[b.tn,crs3,u0,b.n0,b.n1,b.p8,b.p9,b.p15,b.p16,b.dn,b.r0,b.r3,b.r4,b.r6,band.cc,band.xx,fee,p1,jn,lm,gm,failure,hpp,rate70_1,rate70_2,i0,i1,band.mn]
    ·right;right;right;right;left
     linarith only[b.tn,fit65.gap,u0,b.n0,b.n1,b.p9,b.p10,b.p15,b.p16,b.dn,b.r0,b.r3,b.r4,b.r6,band.cc,band.xx,fee,p1,jn,lm,gm,failure,hpp,rate70_1,rate70_2,i0,i1,i2]
    ·right;left;linarith only[b.n0,b.n3,b.p9,b.p10,b.p11,b.p15,b.p16,b.sn,b.ha,b.hm,fit65.den,mv.core.plain53.r0,band.cc,band.xx,u0,fee,p1,jn,lm,gn,gm,failure,hpp,fine256,rate70_1,i0,band.mn,rate70_2]
   ·have hpp:(P:ℚ)=1024:=by exact_mod_cast heq
    have fine:=band.fine (by omega)
    have fine256:=band.fine256 (by omega)
    have sup:1024≤P:=by omega
    have big:512≤P:=by omega
    have rate70_0:=duo ⟨1788226195,1773696515,-1665989212,342762827,1033739784,-1376495590,-429171883,0,127783123,10,25043150,168217142,-387552968,10000,0,54315033,24957319⟩ 0 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At1024x65_8⟩
    norm_num[Line53.total,Line53.offset] at rate70_0
    have rate70_1:=duo ⟨12000003000,3000,-11999997000,834826163,10839899882,-11674710046,-2677505692,0,1069097722,5000,408855821,951548378,-4483330195,100,140920659,352557883,318759991⟩ 0 ⟨by decide,by decide,by decide,by exact anyG70s6h512 (by omega)⟩
    norm_num[Line53.total,Line53.offset] at rate70_1
    have qfine512:=band.fine512 (by omega)
    right;right;right;right;left
    linarith only[b.tn,fit65.gap,u0,b.n0,b.n1,b.p9,b.p10,b.p14,b.p15,b.p16,b.dn,b.r0,b.r3,b.r4,b.r6,band.cc,band.xx,fee,p1,jn,lm,gm,failure,hpp,rate70_0,rate70_1,band.mn,qfine512]
   ·have hpp:(P:ℚ)=2048:=by exact_mod_cast heq
    have fine:=band.fine (by omega)
    have fine256:=band.fine256 (by omega)
    have fine2048:=band.fine2048 (by omega)
    have sup:1024≤P:=by omega
    have big:512≤P:=by omega
    have mixploc2:=duo ⟨1860595789,1825630537,-1715168114,354225594,1062742390,-1416951984,-442254398,0,132817855,1073355697,25779071,38636137,-398696460,2862076534,114586,55022373,25964111⟩ 0 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At2048x65_2⟩
    norm_num[Line53.total,Line53.offset] at mixploc2
    have extra72a561x0:=prices ⟨29479599510,3000,-39999997000,-2725490300,40000000200,-37274509500,-2725490500,0,1767988613,120,2155979515,3040556861,-20775635626,10,1888317331,1201708367,1068955042⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay72PriceProofG25663x398taltr7 (by omega)⟩
    norm_num[Line53.total,Line53.offset] at extra72a561x0
    right;right;right;right;left
    linarith only[b.n3,fit65.den,b.tn,crs3,u0,b.n0,b.n1,b.p9,b.p14,b.p15,b.p16,b.dn,b.sn,b.ha,b.r0,b.r3,b.r4,b.r6,band.cc,band.xx,fee,p1,jn,lm,gn,failure,hpp,fine2048,mixploc2,band.mn,extra72a561x0]
  ·rw[max_eq_right cut] at fee
   have levels:P=256∨P=512∨P=1024∨P=2048:=by unfold Levels53 at lev;omega
   rcases levels with heq|heq|heq|heq
   ·have hpp:(P:ℚ)=256:=by exact_mod_cast heq
    have fine:=band.fine (by omega)
    have fine256:=band.fine256 (by omega)
    have rate70_1:=duo ⟨1791803465,1772503458,-1664860536,354516375,1021057458,-1375566813,-426599404,0,15000000020,2751133676,25026263,166320062,-392746786,15000010000,1525607,45917918,27655400⟩ 0 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At256x65_3⟩
    norm_num[Line53.total,Line53.offset] at rate70_1
    have rate70_2:=duo ⟨1791803465,1772503458,-1664860536,354516375,1021057458,-1375566813,-426599404,0,131206233,2751133676,25026263,166320062,-392746786,10000,1525607,45917918,27655400⟩ 0 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At256x65_4⟩
    norm_num[Line53.total,Line53.offset] at rate70_2
    have rate70_3:=duo ⟨1726137347,1178321251,-1706040105,308905305,1042275835,-1351165141,-411672558,0,124931685,5000,27501945,40816631,-392002642,100,894040,52558944,25639517⟩ 0 ⟨by decide,by decide,by decide,by rw[heq];exact cashG256x68pb9177ed997⟩
    norm_num[Line53.total,Line53.offset] at rate70_3
    rcases band.p256 heq with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|i0
    ·have extra71x0:=duo ⟨30000003000,8682503021,-29999997000,-5026127994,30000008000,-13708636015,-5026135994,0,3873538210,30000005000,1747510708,2230605376,-11277072138,30000000100,0,541523030,1072501005⟩ 0 ⟨by decide,by decide,by decide,by rw[heq];exact pay71PriceProofG25663x354⟩
     norm_num[Line53.total,Line53.offset] at extra71x0
     right;right;right;right;left
     linarith only[b.hz,fit65.den,u0,b.p8,b.p9,b.p10,b.p15,b.p16,b.dn,b.tn,b.r0,b.r4,b.r6,fee,mn,p1,jn,lm,gm,failure,hpp,rate70_2,rate70_3,i0,i1,i3,i4,extra71x0]
    ·have extra71x0:=duo ⟨30000003000,8682503021,-29999997000,-5026127994,30000008000,-13708636015,-5026135994,0,3873538210,30000005000,1747510708,2230605376,-11277072138,30000000100,0,541523030,1072501005⟩ 0 ⟨by decide,by decide,by decide,by rw[heq];exact pay71PriceProofG25663x354⟩
     norm_num[Line53.total,Line53.offset] at extra71x0
     right;right;right;right;left
     linarith only[b.hz,fit65.gap,u0,b.p8,b.p9,b.p10,b.p15,b.dn,b.tn,b.r0,b.r4,band.xx,fee,p1,jn,lm,gm,failure,cut,hpp,rate70_2,rate70_3,i0,i1,i2,i3,extra71x0]

    ·have extra72a584x0:=duo ⟨30000003000,8682503021,-29999997000,-5026127994,30000008000,-13708636015,-5026135994,0,3873538210,30000005000,1747510708,2230605376,-11277072138,30000000100,0,541523030,1072501005⟩ 0 ⟨by decide,by decide,by decide,by rw[heq];exact pay71PriceProofG25663x354⟩
     norm_num[Line53.total,Line53.offset] at extra72a584x0
     right;right;right;right;left
     linarith only[fit65.gap,u0,b.p8,b.p9,b.p10,b.p15,b.dn,b.tn,b.r0,b.r4,band.cc,band.xx,fee,pp,mn,p1,jn,lm,gm,failure,cut,rate70_2,rate70_3,i0,i1,extra72a584x0]

    ·have extra72a586x0:=duo ⟨30000003000,8682503021,-29999997000,-5026127994,30000008000,-13708636015,-5026135994,0,3873538210,30000005000,1747510708,2230605376,-11277072138,30000000100,0,541523030,1072501005⟩ 0 ⟨by decide,by decide,by decide,by rw[heq];exact pay71PriceProofG25663x354⟩
     norm_num[Line53.total,Line53.offset] at extra72a586x0
     right;right;right;right;left
     linarith only[fit65.gap,u0,b.p8,b.p9,b.p10,b.p15,b.dn,b.tn,b.r0,b.r4,band.cc,band.xx,fee,pp,mn,p1,jn,lm,gm,failure,cut,rate70_2,rate70_3,i0,i2,extra72a586x0]
    ·right;left;linarith only[b.n0,b.n3,b.p9,b.p15,b.sn,b.hb,b.ixn,b.r4,fit65.den,band.cc,band.xx,pp,u0,fee,mn,p1,jn,lm,gn,gm,failure,cut,rate70_2,rate70_3,i0,i2]
    ·right;left
     linarith only[b.tn,fit65.den,u0,b.n0,b.n1,b.n3,b.p8,b.p10,b.p11,b.p15,b.dn,b.sn,b.ha,b.r4,band.cc,band.xx,fee,p1,jn,lm,gm,failure,cut,hpp,rate70_3,i0,i2,band.mn]
    ·by_contra! nope71
     obtain ⟨no0,no1,no2,no3,no4,no5,no6⟩:=nope71
     linarith only[b.tn,u0,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p15,b.p16,b.dn,b.r0,b.r4,b.r6,band.cc,band.xx,fee,pp,mn,jn,lm,gm,failure,fine256,rate70_3,i0,no1,no3]
   ·have hpp:(P:ℚ)=512:=by exact_mod_cast heq
    have fine:=band.fine (by omega)
    have fine256:=band.fine256 (by omega)
    have big:512≤P:=by omega
    have rate70_0:=duo ⟨1790044105,1773050284,-1665436117,345977566,1030038372,-1376015833,-430725405,0,15000000020,2752031716,25034378,167221836,-388491912,15000000000,1170533,52536119,25133492⟩ 0 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At512x65_3⟩
    norm_num[Line53.total,Line53.offset] at rate70_0
    have rate70_1:=duo ⟨1791594112,1772573279,-1664926590,345922992,1029705196,-1375621168,-431475292,0,131029922,1628822535,25027251,168021180,-386212303,10000,0,52610867,25376411⟩ 0 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At512x65_9⟩
    norm_num[Line53.total,Line53.offset] at rate70_1
    have rate70_2:=duo ⟨12000003000,3000,-11999997000,834826163,10839899882,-11674710046,-2677505692,0,1069097722,5000,408855821,951548378,-4483330195,100,140920659,352557883,318759991⟩ 0 ⟨by decide,by decide,by decide,by exact anyG70s6h512 (by omega)⟩
    norm_num[Line53.total,Line53.offset] at rate70_2
    rcases band.p512 heq with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1⟩|⟨i0,i1,i2⟩|i0
    ·by_contra! nope71
     obtain ⟨no0,no1,no2,no3,no4,no5,no6⟩:=nope71
     linarith only[b.tn,crs3,u0,b.n0,b.n1,b.p8,b.p9,b.p10,b.p13,b.p15,b.dn,b.r0,b.r4,fee,p1,jn,lm,gm,failure,hpp,rate70_1,rate70_2,i0,i1,i3,i4,band.mn,no3,no4]
    ·by_contra! nope72
     obtain ⟨no0,no1,no2,no3,no4,no5,no6⟩:=nope72
     linarith only[b.tn,crs3,u0,b.n0,b.n1,b.p8,b.p9,b.p10,b.p15,b.dn,b.r0,b.r3,band.xx,fee,p1,jn,lm,gm,failure,hpp,rate70_1,rate70_2,i0,i1,i2,i3,no3,no4]
    ·right;left
     linarith only[b.tn,fit65.den,u0,b.n0,b.n3,b.p8,b.p10,b.p11,b.p15,b.dn,b.sn,b.ha,b.r4,band.cc,band.xx,fee,p1,jn,lm,gm,failure,cut,hpp,rate70_1,rate70_2,i0,i1,band.mn]
    ·right;left
     linarith only[b.tn,fit65.den,u0,b.n0,b.n3,b.p15,b.dn,b.sn,b.ha,b.ixn,b.r3,b.r4,band.cc,band.xx,fee,p1,jn,lm,gm,failure,cut,hpp,rate70_1,rate70_2,i0,i1,i2]
    ·right;left;linarith only[b.n0,b.n3,b.p10,b.p15,b.sn,b.ha,b.hm,b.ixn,fit65.den,band.cc,band.xx,u0,fee,p1,jn,lm,gn,gm,failure,cut,hpp,fine256,rate70_1,i0,band.mn,rate70_2]
   ·have hpp:(P:ℚ)=1024:=by exact_mod_cast heq
    have fine:=band.fine (by omega)
    have fine256:=band.fine256 (by omega)
    have sup:1024≤P:=by omega
    have big:512≤P:=by omega
    have mixploc8:=duo ⟨1788226195,1773696515,-1665989212,342762827,1033739784,-1376495590,-429171883,0,127783123,10,25043150,168217142,-387552968,10000,0,54315033,24957319⟩ 0 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At1024x65_8⟩
    norm_num[Line53.total,Line53.offset] at mixploc8
    have qfine512:=band.fine512 (by omega)
    have extra71x0:=duo ⟨12000003000,3000,-11999997000,834826163,10839899882,-11674710046,-2677505692,0,1069097722,5000,408855821,951548378,-4483330195,100,140920659,352557883,318759991⟩ 0 ⟨by decide,by decide,by decide,by exact anyG70s6h512 (by omega)⟩
    norm_num[Line53.total,Line53.offset] at extra71x0
    have extra71x1:=duo ⟨1788226195,1773696515,-1665989212,342762827,1033739784,-1376495590,-429171883,0,127783123,10,25043150,168217142,-387552968,10000,0,54315033,24957319⟩ 0 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At1024x65_8⟩
    norm_num[Line53.total,Line53.offset] at extra71x1
    have extra71x2:=prices ⟨8044652534,5578096649,-15689365966,3440637817,4404050526,-7844684103,-2137440352,1000,132991214,4998697468,0,960,-2303086640,2120,216744797,303386,160701839⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rG256y60p1 (by omega)⟩
    norm_num[Line53.total,Line53.offset] at extra71x2
    right;left
    linarith only[b.tn,fit65.den,u0,b.n0,b.n3,b.p9,b.p14,b.p15,b.dn,b.ixn,b.r3,b.r4,band.cc,band.xx,fee,jn,lm,gm,failure,cut,hpp,band.mn,qfine512,extra71x0,extra71x1,extra71x2]
   ·have hpp:(P:ℚ)=2048:=by exact_mod_cast heq
    have fine:=band.fine (by omega)
    have fine256:=band.fine256 (by omega)
    have fine2048:=band.fine2048 (by omega)
    have sup:1024≤P:=by omega
    have big:512≤P:=by omega
    have mixploc2:=duo ⟨1860595789,1825630537,-1715168114,354225594,1062742390,-1416951984,-442254398,0,132817855,1073355697,25779071,38636137,-398696460,2862076534,114586,55022373,25964111⟩ 0 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At2048x65_2⟩
    norm_num[Line53.total,Line53.offset] at mixploc2
    left;linarith [b.hz,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p12,b.p13,b.p14,b.p15,b.p16,b.p17,b.odd,b.s,b.short39,b.tight42,b.cor,b.op3,b.op2,b.op1,b.bn,b.en,b.tail,b.dn,b.tn,b.un,b.sn,b.si,b.ht,b.ha,b.hb,b.hm,b.ixn,b.r0,b.r1,b.r2,b.r3,b.r4,b.r5,b.r6,b.r7,band.cap,band.cc,band.xx,band.mn,band.zn,mfee,b.n0,b.n1,b.p9,b.p10,b.p14,b.p15,b.op1,b.ht,b.ixn,b.r4,u0,band.cc,band.xx,band.mn,p1,jn,lm,gn,gm,failure,fee,cut,hpp,fine2048,mixploc2]

theorem activeG256y60 {P:ℤ} (hp:256≤P) (lev:Levels53 P) {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ}
 (fit65:Fits60 x z) (low:x 4+x 5≤19000) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<281067000000) (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowI x) (le:lossE x)
 (w:MixWitness62 P db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost):
 Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
  have firstLine70:PriceG256New70 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
   obtain ⟨choice,hc⟩ : ∃ sel,WitG256New70 sel P db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) := by
    obtain ⟨sel,j,c,xr,sr,W,band,fee,prices,mfee,drop72,_,j72,duo⟩:=w
    exact ⟨sel,j,c,xr,sr,W,band,fee,prices,mfee,drop72,j72,duo⟩
   cases choice with
   | psi => exact activeG256y60psi70 hp lev fit65 low crs3 mv u0 ri le hc
   | aux => exact activeG256y60aux70 hp lev fit65 low crs3 mv u0 ri le hc
   | skip => exact activeG256y60skip70 hp lev fit65 low crs3 mv u0 ri le hc
  have b:=mv.base53
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨sel,joint,cr,xr,sr,w2,band,fee,prices,mfee,drop72,jB72,j72,duo⟩:=w
  have pp:256≤(P:ℚ):=by exact_mod_cast hp
  have mn:4*((x 18-x 19)/2)+2*256≤x 15-2*x 19:=by linarith only[pp,band.mn]
  simp only[Fee53] at fee
  have p1:=prices ⟨8044652534,5578096649,-15689365966,3440637817,4404050526,-7844684103,-2137440352,1000,132991214,4998697468,0,960,-2303086640,2120,216744797,303386,160701839⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rG256y60p1 hp⟩
  norm_num[Line53.total,Line53.offset] at p1
  have q0:=prices ⟨612222,321897,-615705,150000,358553,-363201,-103513,2,22446,7,9255,64581,-193674,17,19421,12756,8647⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rG256a62p0 hp⟩
  norm_num[Line53.total,Line53.offset] at q0
  have spare25670:joint+256≤x 15-2*x 19:=by
   rcases band.over256 lev hp with near|far
   ·linarith only[near,mn,band.zn]
   ·linarith only[far,mn,band.fine256 hp]
  constructor
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    have qfine256:=band.fine256 (by omega)
    have extra71x0:=prices ⟨5062281047,4530750429,-4448158303,1579597192,2014714323,-3594311115,-974329748,0,65587260,2296515264,0,200,-1067524241,10,102286362,0,73153222⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71PriceProofG25663x478gen71s0r18 (by omega)⟩
    norm_num[Line53.total,Line53.offset] at extra71x0
    have extra71x1:=prices ⟨4814386393,4530750429,-4448158303,1579597192,2014714323,-3594311115,-974329748,0,65587260,2296515264,0,200,-1067524241,10,102286362,0,73153222⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71PriceProofG25663x478gen71s0r19 (by omega)⟩
    norm_num[Line53.total,Line53.offset] at extra71x1
    linarith only[b.tn,crs3,b.n1,b.p9,b.p15,b.p16,b.dn,b.un,b.sn,b.ht,b.ha,b.r0,b.r3,b.r4,b.r6,band.cc,band.xx,fee,pp,mn,p1,spare25670,qfine256,extra71x0,extra71x1]
   ·rw[max_eq_right cut] at fee
    have qfine256:=band.fine256 (by omega)
    have extra71x0:=prices ⟨5062281047,4530750429,-4448158303,1579597192,2014714323,-3594311115,-974329748,0,65587260,2296515264,0,200,-1067524241,10,102286362,0,73153222⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71PriceProofG25663x478gen71s0r18 (by omega)⟩
    norm_num[Line53.total,Line53.offset] at extra71x0
    have extra71x1:=prices ⟨4814386393,4530750429,-4448158303,1579597192,2014714323,-3594311115,-974329748,0,65587260,2296515264,0,200,-1067524241,10,102286362,0,73153222⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71PriceProofG25663x478gen71s0r19 (by omega)⟩
    norm_num[Line53.total,Line53.offset] at extra71x1
    linarith only[b.tn,crs3,b.n1,b.p9,b.p10,b.p15,b.dn,b.un,b.ht,b.r3,b.r4,band.cc,band.xx,fee,pp,mn,p1,spare25670,cut,qfine256,extra71x0,extra71x1]
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.hz,b.n1,b.n3,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.op1,b.dn,b.tn,b.un,b.ixn,b.r6,pp,mn,band.cap,band.cc,band.xx,p1,fee]
   ·rw[max_eq_right cut] at fee
    linarith only[b.hz,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.op1,b.dn,b.tn,b.un,pp,mn,band.cap,band.cc,band.xx,p1,fee,cut]
  ·intro db0 dt0 du0 ix0
   rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    have levels:P=256∨P=512∨P=1024∨P=2048:=by unfold Levels53 at lev;omega
    rcases levels with heq|heq|heq|heq
    ·have hpp:(P:ℚ)=256:=by exact_mod_cast heq
     have fine:=band.fine (by omega)
     have fine256:=band.fine256 (by omega)
     have locpi0:=prices ⟨17426513,17889062,-16803934,4029264,9854608,-13883273,-2899387,0,465578,10340632,252588,1734431,-5263781,0,521811,334016,241616⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cLocalG256At256x65_0⟩
     norm_num[Line53.total,Line53.offset] at locpi0
     have narrow:2*joint+510≤x 15-2*x 19 ∨ 5120≤x 15-2*x 19:=by
      rcases band.p256 heq with ⟨u,v,_⟩|⟨u,v,_⟩|⟨u,v⟩|⟨u,_,v⟩|⟨u,_,v⟩|⟨u,_,v⟩|u
      ·left;linarith only[u,v]
      ·left;linarith only[u,v]
      ·left;linarith only[u,v]
      ·left;linarith only[u,v]
      ·left;linarith only[u,v]
      ·left;linarith only[u,v]
      exact .inr u
     rcases narrow with hit|hit
     ·cases sel with
      | psi =>
        simp only[MixFee62] at mfee
        rw[max_eq_left cut] at mfee
        have ct506a0:=duo ⟨1756704275,1756704275,-1674803335,378572420,1005183256,-1383748656,-285442838,0,38095650,1010823088,25175024,201142977,-531095833,10000,51321637,0,11371886⟩ 37245053 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At256x65_7⟩
        norm_num[Line53.total,Line53.offset] at ct506a0
        have ct506a2:=duo ⟨1779856524,1852557918,-1740642407,390620949,1047309611,-1437914560,-283658625,0,37834961,2875834119,26160209,38944877,-567099270,100,55114770,0,8760194⟩ 44634074 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At256x65_8⟩
        norm_num[Line53.total,Line53.offset] at ct506a2
        have ct506a4:=duo ⟨1651725210,1203138469,-1729518106,346902196,1023598789,-1370484985,-260323979,0,37152691,2740974970,27853215,41464926,-553670159,100,53705823,0,5737012⟩ 47869960 ⟨by decide,by decide,by decide,by rw[heq];exact cashG256x68p47a988ab15⟩
        norm_num[Line53.total,Line53.offset] at ct506a4
        have extra71x0:=prices ⟨5062281047,4530750429,-4448158303,1579597192,2014714323,-3594311115,-974329748,0,65587260,2296515264,0,200,-1067524241,10,102286362,0,73153222⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71PriceProofG25663x478gen71s0r17 (by omega)⟩
        norm_num[Line53.total,Line53.offset] at extra71x0
        have extra71x1:=duo ⟨30000003000,30000003000,-29999997000,-1574756684,27771392263,-26196619579,-1574764684,0,919057829,30000005000,1296757304,1910228523,-14967156960,100,1483879326,0,334531139⟩ 1003477568 ⟨by decide,by decide,by decide,by rw[heq];exact pay71PriceProofG25663x70⟩
        norm_num[Line53.total,Line53.offset] at extra71x1
        have extra72a717x0:=duo ⟨28115209978,26841331826,-29999997000,5148042627,19327786522,-24475813149,-4328251586,0,710338232,30000005000,545394527,802532916,-10317850084,100,1000167895,0,472781020⟩ 343692553 ⟨by decide,by decide,by decide,by rw[heq];exact pay72PriceProofG25663x100⟩
        norm_num[Line53.total,Line53.offset] at extra72a717x0
        have extra72a717x1:=duo ⟨30000003000,30000003000,-29999997000,5415308308,19436078311,-24851370619,-4303867928,0,566291066,5000,581792947,2285275428,-10465281951,100,1055723594,0,23712042⟩ 1004830867 ⟨by decide,by decide,by decide,by rw[heq];exact pay72PriceProofG25663x236⟩
        norm_num[Line53.total,Line53.offset] at extra72a717x1
        left;linarith only[b.n0,b.n1,b.n3,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.dn,b.tn,b.un,b.r6,band.cc,fee,pp,mn,ix0,hit,mfee,extra71x0,extra72a717x0,extra72a717x1]
      | aux =>
        simp only[MixFee62] at mfee
        have ct506a0:=duo ⟨358362232,250819430,-349537901,114112800,172759064,-286855864,-17355980,0,37665050,5000,5835646,14378479,-152724508,23005404,11664559,11847343,1446332⟩ 3834217 ⟨by decide,by decide,by decide,by rw[heq];exact cashG256x68p7a65db1022⟩
        norm_num[Line53.total,Line53.offset] at ct506a0
        have extra71x0:=duo ⟨30000003000,30000003000,30000003000,4697176312,30000008000,-25302831688,4697168312,0,7901960887,30000005000,1734858916,2555585897,-26764775334,4569934949,1979813909,1709652289,254636856⟩ 761655808 ⟨by decide,by decide,by decide,by rw[heq];exact pay71PriceProofG25663x225⟩
        norm_num[Line53.total,Line53.offset] at extra71x0
        have extra71x1:=duo ⟨30000003000,3000,-29999997000,3222808854,21304984333,-24527777187,3222800854,0,5541035855,30000005000,1226389359,1806571127,-18764075587,3233841718,1358129850,1105703733,214427438⟩ 538973603 ⟨by decide,by decide,by decide,by rw[heq];exact pay71PriceProofG25663x232⟩
        norm_num[Line53.total,Line53.offset] at extra71x1
        have extra71x2:=prices ⟨5062281047,4530750429,-4448158303,1579597192,2014714323,-3594311115,-974329748,0,65587260,2296515264,0,200,-1067524241,10,102286362,0,73153222⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71PriceProofG25663x478gen71s0r18 (by omega)⟩
        norm_num[Line53.total,Line53.offset] at extra71x2
        have extra71x3:=prices ⟨4814386393,4530750429,-4448158303,1579597192,2014714323,-3594311115,-974329748,0,65587260,2296515264,0,200,-1067524241,10,102286362,0,73153222⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71PriceProofG25663x478gen71s0r19 (by omega)⟩
        norm_num[Line53.total,Line53.offset] at extra71x3
        left;linarith only[b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p17,b.dn,b.tn,band.cc,band.xx,fee,mn,du0,hpp,hit,mfee,extra71x0,extra71x1,extra71x2,extra71x3]
      | skip =>
        simp only[MixFee62] at mfee
        have ct506a0:=duo ⟨1791803465,1772503458,-1664860536,354516375,1021057458,-1375566813,-426599404,0,131206233,2751133676,25026263,166320062,-392746786,10000,1525607,45917918,27655400⟩ 0 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At256x65_4⟩
        norm_num[Line53.total,Line53.offset] at ct506a0
        have ct506a2:=duo ⟨1726137347,1178321251,-1706040105,308905305,1042275835,-1351165141,-411672558,0,124931685,5000,27501945,40816631,-392002642,100,894040,52558944,25639517⟩ 0 ⟨by decide,by decide,by decide,by rw[heq];exact cashG256x68pb9177ed997⟩
        norm_num[Line53.total,Line53.offset] at ct506a2
        left;linarith only[b.n0,b.n1,b.n3,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.dn,b.tn,b.un,b.ixn,b.r6,fit65.den,band.cc,band.xx,fee,pp,mn,p1,hit,ct506a0,ct506a2,b.hz,hpp]
     ·have extra71x0:=prices ⟨1000003000,979067899,-939808584,218420891,549215486,-767620377,-152275148,0,24706495,5000,13957234,966092546,-297704768,100,30631234,20326491,12689596⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay71PriceProofG25663x624⟩
      norm_num[Line53.total,Line53.offset] at extra71x0
      have extra72a740x0:=prices ⟨17730337,17787734,-16708074,3629808,10175181,-13804390,-2802598,0,386645,50,251154,2211314,-5329808,20,506365,96331,335045⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pointG256_2_63⟩
      norm_num[Line53.total,Line53.offset] at extra72a740x0
      left;linarith only[crs3,b.n0,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.bn,b.ixn,b.r6,band.cc,band.xx,fee,mn,p1,q0,db0,dt0,du0,hpp,fine256,hit,extra72a740x0]
    ·have hpp:(P:ℚ)=512:=by exact_mod_cast heq
     have fine:=band.fine (by omega)
     have fine256:=band.fine256 (by omega)
     cases sel with
     | psi =>
       simp only[MixFee62] at mfee
       rw[max_eq_left cut] at mfee
       have room70:2*joint+1016≤x 15-2*x 19:=by
        rcases band.p512 heq with ⟨a,c,_⟩|⟨a,c,_⟩|⟨a,c⟩|⟨a,c,_⟩|a
        ·linarith only[a,c]
        ·linarith only[a,c]
        ·linarith only[a,c]
        ·linarith only[a,c,band.zn]
        ·linarith only[a,band.mn,hpp,fine256]
       have ct517a0:=duo ⟨1754015519,1861176161,-1748795582,359080969,1085558767,-1444623736,-275547253,0,37660526,2889252472,26282194,39313941,-581672522,100,57411669,0,28916263⟩ 15297580 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At512x65_11⟩
       norm_num[Line53.total,Line53.offset] at ct517a0
       have ct517a2:=duo ⟨1640378946,1206922565,-1733098001,337863939,1035582910,-1373430849,-252113106,0,27831230,5000,27906776,41546485,-559187399,100,56034455,0,4790453⟩ 48656917 ⟨by decide,by decide,by decide,by rw[heq];exact cashG512x68pd97a308cbb⟩
       norm_num[Line53.total,Line53.offset] at ct517a2
       have qfine512:=band.fine512 (by omega)
       have extra72a759x0:=duo ⟨23185061633,40000003000,-39999997000,4274678692,15725321708,-20000000000,-3388694928,0,411555816,120,473576905,704953242,-8504087613,40000000010,855262846,0,0⟩ 847172738 ⟨by decide,by decide,by decide,by rw[heq];exact pay72PriceProofG25663x262tr2⟩
       norm_num[Line53.total,Line53.offset] at extra72a759x0
       left;linarith only[b.tn,fit65.gap,b.n0,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.dn,b.ixn,b.r6,band.cc,band.xx,fee,p1,dt0,du0,hpp,mfee,room70,ct517a0,ct517a2,band.mn,qfine512,extra72a759x0]
     | aux =>
       simp only[MixFee62] at mfee
       have cp70_1:=duo ⟨1630797852,1210117959,-1736120961,522369374,853565044,-1375918417,-53045125,0,252859175,5000,27952005,41613811,-764038654,3351647455,55887390,50379639,4420427⟩ 23304822 ⟨by decide,by decide,by decide,by rw[heq];exact cashG512x68p279d7c6de0⟩
       norm_num[Line53.total,Line53.offset] at cp70_1
       have cp70_2:=duo ⟨1865435965,1747946257,-1641628520,484701530,871754878,-1356449388,-7576514,0,396340163,2712898826,24678674,366179461,-803652539,3471623153,47180442,4876016,9664837⟩ 34221813 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At512x65_5⟩
       norm_num[Line53.total,Line53.offset] at cp70_2
       have cp70_3:=duo ⟨1774880742,1778147362,-1670199877,558127555,821839975,-1379960510,-82056819,0,235777788,256076803,25106149,224044042,-734481054,133721999,51254573,44549383,6838068⟩ 22285333 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At512x65_10⟩
       norm_num[Line53.total,Line53.offset] at cp70_3
       left;linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.dn,b.tn,b.un,b.ixn,b.r6,fit65.gap,band.cap,band.cc,band.xx,fee,p1,hpp,band.mn,cp70_1,cp70_2,cp70_3,mfee]
     | skip =>
       simp only[MixFee62] at mfee
       have cp70_1:=duo ⟨1791594112,1772573279,-1664926590,345922992,1029705196,-1375621168,-431475292,0,131029922,1628822535,25027251,168021180,-386212303,10000,0,52610867,25376411⟩ 0 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At512x65_9⟩
       norm_num[Line53.total,Line53.offset] at cp70_1
       have cp70_2:=duo ⟨12000003000,3000,-11999997000,834826163,10839899882,-11674710046,-2677505692,0,1069097722,5000,408855821,951548378,-4483330195,100,140920659,352557883,318759991⟩ 0 ⟨by decide,by decide,by decide,by exact anyG70s6h512 (by omega)⟩
       norm_num[Line53.total,Line53.offset] at cp70_2
       have qfine512:=band.fine512 (by omega)
       left;linarith only[fit65.gap,b.n0,b.n1,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r6,band.cc,band.xx,fee,p1,spare25670,db0,dt0,du0,ix0,hpp,cp70_1,cp70_2,band.mn,qfine512]

    ·have hpp:(P:ℚ)=1024:=by exact_mod_cast heq
     have fine:=band.fine (by omega)
     have fine256:=band.fine256 (by omega)
     have locpi0:=prices ⟨1752578300,1785595500,-1677261300,397218100,988591800,-1385749900,-279433000,0,43491500,5000,25212000,189024500,-532952600,0,52997500,37130900,23286100⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cLocalG256At1024x65_0⟩
     norm_num[Line53.total,Line53.offset] at locpi0
     rcases band.p1024 heq with ⟨lowY,lowJ,lowZ,lowC,lowX⟩|bigY
     ·have ct543a0:=prices ⟨1780659500,1776230100,-1668401300,356666300,1021852800,-1378459100,-274119100,0,15000005000,2274102800,25079400,233100800,-540438800,0,51416600,12150400,33147400⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cLocalG256At1024x65_1⟩
      norm_num[Line53.total,Line53.offset] at ct543a0
      left;linarith only[b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.op1,b.bn,b.dn,b.tn,b.un,b.ixn,b.r6,fee,p1,q0,hpp,lowY,lowJ,lowZ,lowC,lowX,ct543a0,b.hz]
     ·have qfine512:=band.fine512 (by omega)
      have extra71x0:=prices ⟨1771571028,1779211680,-1671264711,366300172,1014512547,-1380812119,-279236985,0,36589655,50,25121588,218895579,-532151777,20,49884592,10684728,33395475⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pointGOver512_0_63 (by omega)⟩
      norm_num[Line53.total,Line53.offset] at extra71x0
      have qfine512:=band.fine512 (by omega)
      have extra72a789x0:=prices ⟨1000003000,979067899,-939808584,195510764,572125613,-767620377,-146989300,0,20948713,5000,13957234,980190533,-306042111,100,29892114,7951991,18069298⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay72PriceProofG25663x789⟩
      norm_num[Line53.total,Line53.offset] at extra72a789x0
      left;linarith only[b.tn,crs3,b.n0,b.n1,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.bn,b.dn,b.un,b.ixn,b.r6,band.cc,band.xx,fee,p1,dt0,hpp,bigY,qfine512,band.mn,extra72a789x0]
    ·have hpp:(P:ℚ)=2048:=by exact_mod_cast heq
     have fine:=band.fine (by omega)
     have fine256:=band.fine256 (by omega)
     have fine2048:=band.fine2048 (by omega)
     have locpi0:=prices ⟨1754427460,1784968743,-1676653154,395895491,989382385,-1385270856,-277695790,0,43507908,10,25202700,191940585,-534878196,10000,53532710,37494505,23141316⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact cLocalG256At2048x65_0 (by omega)⟩
     norm_num[Line53.total,Line53.offset] at locpi0
     have qfine2048:=band.fine2048 (by omega)
     have extra71x0:=prices ⟨1771571028,1779211680,-1671264711,366300172,1014512547,-1380812119,-279236985,0,36589655,50,25121588,218895579,-532151777,20,49884592,10684728,33395475⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pointGOver512_0_63 (by omega)⟩
     norm_num[Line53.total,Line53.offset] at extra71x0
     have extra72a799x0:=prices ⟨29479599510,3000,-39999997000,-2725490300,40000000200,-37274509500,-2725490500,0,1767988613,120,2155979515,3040556861,-20775635626,10,1888317331,1201708367,1068955042⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay72PriceProofG25663x398taltr7 (by omega)⟩
     norm_num[Line53.total,Line53.offset] at extra72a799x0
     have extra72a799x1:=prices ⟨1000003000,979067899,-939808584,194443981,573192396,-767620377,-146452404,0,20861360,5000,14857234,21083582,-306908807,100,30045037,7592115,18217590⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay72PriceProofG25663x799 (by omega)⟩
     norm_num[Line53.total,Line53.offset] at extra72a799x1
     left;linarith only[b.n3,fit65.den,b.tn,fit65.gap,b.n0,b.n1,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.dn,b.r6,band.cc,band.xx,fee,p1,dt0,du0,ix0,hpp,fine2048,band.mn,extra72a799x0,extra72a799x1]
   ·rw[max_eq_right cut] at fee
    have levels:P=256∨P=512∨P=1024∨P=2048:=by unfold Levels53 at lev;omega
    rcases levels with heq|heq|heq|heq
    ·have hpp:(P:ℚ)=256:=by exact_mod_cast heq
     have fine:=band.fine (by omega)
     have fine256:=band.fine256 (by omega)
     have locpi0:=prices ⟨17426513,17889062,-16803934,4029264,9854608,-13883273,-2899387,0,465578,10340632,252588,1734431,-5263781,0,521811,334016,241616⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cLocalG256At256x65_0⟩
     norm_num[Line53.total,Line53.offset] at locpi0
     have narrow:2*joint+510≤x 15-2*x 19 ∨ 5120≤x 15-2*x 19:=by
      rcases band.p256 heq with ⟨u,v,_⟩|⟨u,v,_⟩|⟨u,v⟩|⟨u,_,v⟩|⟨u,_,v⟩|⟨u,_,v⟩|u
      ·left;linarith only[u,v]
      ·left;linarith only[u,v]
      ·left;linarith only[u,v]
      ·left;linarith only[u,v]
      ·left;linarith only[u,v]
      ·left;linarith only[u,v]
      exact .inr u
     rcases narrow with hit|hit
     ·cases sel with
      | psi =>
        simp only[MixFee62] at mfee
        rw[max_eq_right cut] at mfee
        have ct578a0:=duo ⟨1756704275,1756704275,-1674803335,378572420,1005183256,-1383748656,-285442838,0,38095650,1010823088,25175024,201142977,-531095833,10000,51321637,0,11371886⟩ 37245053 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At256x65_7⟩
        norm_num[Line53.total,Line53.offset] at ct578a0
        have ct578a2:=duo ⟨1779856524,1852557918,-1740642407,390620949,1047309611,-1437914560,-283658625,0,37834961,2875834119,26160209,38944877,-567099270,100,55114770,0,8760194⟩ 44634074 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At256x65_8⟩
        norm_num[Line53.total,Line53.offset] at ct578a2
        have ct578a4:=duo ⟨1651725210,1203138469,-1729518106,346902196,1023598789,-1370484985,-260323979,0,37152691,2740974970,27853215,41464926,-553670159,100,53705823,0,5737012⟩ 47869960 ⟨by decide,by decide,by decide,by rw[heq];exact cashG256x68p47a988ab15⟩
        norm_num[Line53.total,Line53.offset] at ct578a4
        have extra71x0:=duo ⟨29193516806,26897773430,-29999997000,5606015307,18855862764,-24461862071,-4393040352,0,601955569,22025958712,545120589,1217960179,-10176361884,100,1024314306,0,56661004⟩ 928193603 ⟨by decide,by decide,by decide,by rw[heq];exact pay71PriceProofG25663x145⟩
        norm_num[Line53.total,Line53.offset] at extra71x0
        have extra71x1:=prices ⟨5062281047,4530750429,-4448158303,1579597192,2014714323,-3594311115,-974329748,0,65587260,2296515264,0,200,-1067524241,10,102286362,0,73153222⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71PriceProofG25663x478gen71s0r17 (by omega)⟩
        norm_num[Line53.total,Line53.offset] at extra71x1
        have extra71x2:=duo ⟨30000003000,30000003000,-29999997000,-1574756684,27771392263,-26196619579,-1574764684,0,919057829,30000005000,1296757304,1910228523,-14967156960,100,1483879326,0,334531139⟩ 1003477568 ⟨by decide,by decide,by decide,by rw[heq];exact pay71PriceProofG25663x70⟩
        norm_num[Line53.total,Line53.offset] at extra71x2
        obtain ⟨feeGain,mfeeGain⟩:=drop72.1
        rw[max_eq_right cut] at feeGain
        change 2*w2+10*(P:ℚ)≤28*((x 18-x 19)/2)+5*(x 15-2*x 19-4*((x 18-x 19)/2))+2*max 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) at mfeeGain
        rw[max_eq_right cut] at mfeeGain
        have usepayDrop72x1011a0r1:=prices ⟨6794611849,6443015013,-25783764946,3761771677,9130112696,-12891883973,-2568561144,0,400256246,120,234397895,40000000200,-4957413028,10,499039076,344945356,214046762⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact payDrop72x1011a0r1⟩
        norm_num[Line53.total,Line53.offset] at usepayDrop72x1011a0r1
        have usepayDrop72x994a1r0:=duo ⟨8658779960,9789476684,-12777894290,2058638848,5660659798,-7719298246,-1524769892,0,197588616,9194488871,140982461,40000000200,-3040205477,10,299493573,0,49435939⟩ 232884655 ⟨by decide,by decide,by decide,by rw[heq];exact payDrop72x994a1r0⟩
        norm_num[Line53.total,Line53.offset] at usepayDrop72x994a1r0
        by_cases hard:0<341668128000-1100000*x 1-20000*back-1433000*x 4-1403000*x 5+1346750*x 6
        swap
        ·exact .inl (le_of_not_gt hard)
        right
        refine ⟨?_,?_,?_⟩
        ·linarith only[ri,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.dn,band.cc,band.xx,fee,pp,mn,spare25670,dt0,du0,mfee,extra71x2,hard,usepayDrop72x1011a0r1]
        ·linarith only[b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.dn,band.cc,pp,mn,dt0,du0,hit,ct578a4,extra71x0,extra71x1,extra71x2,feeGain,mfeeGain,usepayDrop72x994a1r0]
        ·linarith only[b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.dn,band.cc,pp,mn,dt0,du0,hit,ct578a2,extra71x1,extra71x2,feeGain,mfeeGain,usepayDrop72x994a1r0]
      | aux =>
        simp only[MixFee62] at mfee
        have ct585a0:=duo ⟨358362232,250819430,-349537901,114112800,172759064,-286855864,-17355980,0,37665050,5000,5835646,14378479,-152724508,23005404,11664559,11847343,1446332⟩ 3834217 ⟨by decide,by decide,by decide,by rw[heq];exact cashG256x68p7a65db1022⟩
        norm_num[Line53.total,Line53.offset] at ct585a0
        have extra71x0:=duo ⟨1786530609,1774262010,-1666524191,549333572,827609269,-1376935820,-71822755,0,288792096,2007464843,25051154,242329667,-746770184,156095136,48030165,36859206,5985230⟩ 26014189 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At256x65_6⟩
        norm_num[Line53.total,Line53.offset] at extra71x0
        left;linarith only[b.tn,fit65.den,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.dn,b.un,band.cc,band.xx,fee,pp,mn,p1,dt0,hit,mfee,ct585a0,extra71x0]
      | skip =>
        simp only[MixFee62] at mfee
        have ct590a0:=duo ⟨1791803465,1772503458,-1664860536,354516375,1021057458,-1375566813,-426599404,0,131206233,2751133676,25026263,166320062,-392746786,10000,1525607,45917918,27655400⟩ 0 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At256x65_4⟩
        norm_num[Line53.total,Line53.offset] at ct590a0
        have ct590a2:=duo ⟨1726137347,1178321251,-1706040105,308905305,1042275835,-1351165141,-411672558,0,124931685,5000,27501945,40816631,-392002642,100,894040,52558944,25639517⟩ 0 ⟨by decide,by decide,by decide,by rw[heq];exact cashG256x68pb9177ed997⟩
        norm_num[Line53.total,Line53.offset] at ct590a2
        left;linarith only[b.n0,b.n1,b.n3,b.p9,b.p10,b.p15,b.dn,b.tn,b.un,b.sn,b.hm,b.ixn,fit65.den,band.cc,band.xx,fee,pp,mn,p1,cut,hit,ct590a0,ct590a2,b.hz,hpp]
     ·have extra71x0:=prices ⟨1000003000,979067899,-939808584,218420891,549215486,-767620377,-152275148,0,24706495,5000,13957234,966092546,-297704768,100,30631234,20326491,12689596⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay71PriceProofG25663x624⟩
      norm_num[Line53.total,Line53.offset] at extra71x0
      obtain ⟨feeGain,mfeeGain⟩:=drop72.1
      rw[max_eq_right cut] at feeGain
      have qfine256:=band.fine256 (by omega)
      have usepayDrop72x1011a0r1:=prices ⟨6794611849,6443015013,-25783764946,3761771677,9130112696,-12891883973,-2568561144,0,400256246,120,234397895,40000000200,-4957413028,10,499039076,344945356,214046762⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact payDrop72x1011a0r1⟩
      norm_num[Line53.total,Line53.offset] at usepayDrop72x1011a0r1
      have usepayDrop72x1011a1r0:=prices ⟨10000003000,9789476684,-9507014544,2191630497,5527668149,-7719298246,-1528908011,0,248980630,120,140982461,40000000200,-2996666850,10,308292494,205605355,127409001⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact payDrop72x1011a1r0⟩
      norm_num[Line53.total,Line53.offset] at usepayDrop72x1011a1r0
      by_cases hard:0<341668128000-1100000*x 1-20000*back-1433000*x 4-1403000*x 5+1346750*x 6
      swap
      ·exact .inl (le_of_not_gt hard)
      right
      refine ⟨?_,?_,?_⟩
      ·linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.bn,b.dn,b.un,band.cc,band.xx,fee,mn,dt0,hpp,hit,qfine256,hard,usepayDrop72x1011a0r1]
      ·linarith only[ri,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.bn,b.dn,b.un,band.cc,band.xx,mn,dt0,hpp,hit,qfine256,feeGain,usepayDrop72x1011a0r1,usepayDrop72x1011a1r0]
      ·linarith only[fit65.den,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.dn,b.un,band.cc,band.xx,mn,p1,dt0,cut,hpp,hit,extra71x0,qfine256,feeGain,usepayDrop72x1011a0r1]
    ·have hpp:(P:ℚ)=512:=by exact_mod_cast heq
     have fine:=band.fine (by omega)
     have fine256:=band.fine256 (by omega)
     have locpi0:=prices ⟨17491843,17867274,-16783322,3998760,9868150,-13866311,-2823186,0,448575,27732771,252280,1836973,-5336112,0,538224,355293,235265⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cLocalG256At512x65_0⟩
     norm_num[Line53.total,Line53.offset] at locpi0
     have locpi1:=prices ⟨17490731,17867645,-16783673,4003096,9864103,-13866599,-2820666,0,431926,7203980,252285,1835228,-5310117,0,527383,361712,235055⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cLocalG256At512x65_1⟩
     norm_num[Line53.total,Line53.offset] at locpi1
     have locpi2:=prices ⟨17496592,17865690,-16781823,4002486,9863192,-13865078,-2811703,0,424846,50,252257,1844428,-5306785,0,527271,362991,234309⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cLocalG256At512x65_2⟩
     norm_num[Line53.total,Line53.offset] at locpi2
     cases sel with
     | psi =>
       simp only[MixFee62] at mfee
       rw[max_eq_right cut] at mfee
       have cp70_1:=duo ⟨1754015519,1861176161,-1748795582,359080969,1085558767,-1444623736,-275547253,0,37660526,2889252472,26282194,39313941,-581672522,100,57411669,0,28916263⟩ 15297580 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At512x65_11⟩
       norm_num[Line53.total,Line53.offset] at cp70_1
       have cp70_2:=duo ⟨1771240425,1855431476,-1743360899,381649224,1058518359,-1440151583,-279160715,0,33699160,2880308165,26200882,39192327,-572392089,100,57701251,0,8571999⟩ 44074183 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At512x65_12⟩
       norm_num[Line53.total,Line53.offset] at cp70_2
       have cp70_3:=duo ⟨1642020581,1206375063,-1732580043,337305552,1035715074,-1373004627,-254772275,0,32756540,2746014253,27899027,41732139,-560333261,100,56523228,0,5323562⟩ 47722381 ⟨by decide,by decide,by decide,by rw[heq];exact cashG512x68p9e20c25c59⟩
       norm_num[Line53.total,Line53.offset] at cp70_3
       have cp70_4:=duo ⟨1640378946,1206922565,-1733098001,337863939,1035582910,-1373430849,-252113106,0,27831230,5000,27906776,41546485,-559187399,100,56034455,0,4790453⟩ 48656917 ⟨by decide,by decide,by decide,by rw[heq];exact cashG512x68pd97a308cbb⟩
       norm_num[Line53.total,Line53.offset] at cp70_4
       rcases band.p512 heq with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1⟩|⟨i0,i1,i2⟩|i0
       ·left;linarith only[b.n0,b.n1,b.p9,b.p10,b.p15,b.dn,b.tn,b.un,b.sn,b.hm,b.ixn,fit65.gap,fee,p1,hpp,i0,i1,i2,i3,i4,cp70_1,cp70_2,cp70_3,mfee]
       ·left;linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.dn,b.tn,b.un,fit65.gap,band.xx,fee,p1,hpp,i0,i1,i2,i3,cp70_1,cp70_2,cp70_3,mfee]
       ·left;linarith only[fit65.den,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,band.cc,band.xx,fee,p1,db0,dt0,du0,hpp,mfee,cp70_1,cp70_2,cp70_3,i0,i1,band.mn]
       ·left;linarith only[b.n0,b.n1,b.n3,b.p9,b.p10,b.p14,b.p15,b.dn,b.tn,b.un,b.sn,b.hm,b.ixn,fit65.den,band.cc,band.xx,fee,p1,hpp,mfee,cp70_1,cp70_4,i0,i1,b.hz]
       ·have qfine512:=band.fine512 (by omega)
        left;linarith only[fit65.den,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.dn,b.tn,b.un,band.cc,band.xx,fee,p1,hpp,mfee,cp70_1,cp70_4,i0,band.mn,qfine512]
     | aux =>
       simp only[MixFee62] at mfee
       have cp70_1:=duo ⟨1630797852,1210117959,-1736120961,522369374,853565044,-1375918417,-53045125,0,252859175,5000,27952005,41613811,-764038654,3351647455,55887390,50379639,4420427⟩ 23304822 ⟨by decide,by decide,by decide,by rw[heq];exact cashG512x68p279d7c6de0⟩
       norm_num[Line53.total,Line53.offset] at cp70_1
       have cp70_2:=duo ⟨1865435965,1747946257,-1641628520,484701530,871754878,-1356449388,-7576514,0,396340163,2712898826,24678674,366179461,-803652539,3471623153,47180442,4876016,9664837⟩ 34221813 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At512x65_5⟩
       norm_num[Line53.total,Line53.offset] at cp70_2
       have cp70_3:=duo ⟨1774880742,1778147362,-1670199877,558127555,821839975,-1379960510,-82056819,0,235777788,256076803,25106149,224044042,-734481054,133721999,51254573,44549383,6838068⟩ 22285333 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At512x65_10⟩
       norm_num[Line53.total,Line53.offset] at cp70_3
       left;linarith only[b.n0,b.n1,b.p9,b.p10,b.p14,b.p15,b.dn,b.tn,b.un,b.sn,b.hm,b.ixn,fit65.gap,band.cap,band.cc,band.xx,fee,p1,hpp,band.mn,cp70_1,cp70_2,cp70_3,mfee]
     | skip =>
       simp only[MixFee62] at mfee
       have cp70_1:=duo ⟨1791594112,1772573279,-1664926590,345922992,1029705196,-1375621168,-431475292,0,131029922,1628822535,25027251,168021180,-386212303,10000,0,52610867,25376411⟩ 0 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At512x65_9⟩
       norm_num[Line53.total,Line53.offset] at cp70_1
       have cp70_2:=duo ⟨12000003000,3000,-11999997000,834826163,10839899882,-11674710046,-2677505692,0,1069097722,5000,408855821,951548378,-4483330195,100,140920659,352557883,318759991⟩ 0 ⟨by decide,by decide,by decide,by exact anyG70s6h512 (by omega)⟩
       norm_num[Line53.total,Line53.offset] at cp70_2
       have qfine512:=band.fine512 (by omega)
       left;linarith only[fit65.gap,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.un,band.cc,band.xx,fee,p1,spare25670,db0,dt0,cut,hpp,cp70_1,cp70_2,band.mn,qfine512]

    ·have hpp:(P:ℚ)=1024:=by exact_mod_cast heq
     have fine:=band.fine (by omega)
     have fine256:=band.fine256 (by omega)
     cases sel with
     | psi =>
       simp only[MixFee62] at mfee
       rw[max_eq_right cut] at mfee
       have cp70_1:=duo ⟨1619647147,1213836835,-1739639154,311990426,1066839082,-1378813508,-246957287,0,30936499,5000,28004643,41451442,-570295036,100,56066504,0,26389885⟩ 18087676 ⟨by decide,by decide,by decide,by rw[heq];exact cashG1024x68p55a5a11f93⟩
       norm_num[Line53.total,Line53.offset] at cp70_1
       have cp70_2:=duo ⟨1771624699,1779233286,-1671227201,370509347,1010303560,-1380805886,-274993212,0,30779057,10,25121519,167693982,-537704240,10000,51882821,0,9145429⟩ 41312016 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At1024x65_6⟩
       norm_num[Line53.total,Line53.offset] at cp70_2
       have qfine512:=band.fine512 (by omega)
       have extra71x0:=duo ⟨28550210993,25272818561,-29999997000,5188437758,19191057578,-24379479336,-4150579741,0,519705433,5000,575060042,858679538,-10359758275,100,1033473666,0,0⟩ 1037644935 ⟨by decide,by decide,by decide,by rw[heq];exact pay71PriceProofG25663x181⟩
       norm_num[Line53.total,Line53.offset] at extra71x0
       have extra71x1:=duo ⟨1000003000,979067899,-939808584,202335912,565300465,-767620377,-148274337,0,15878258,5000,13957234,20859957,-303897248,100,30026756,0,4290587⟩ 24196824 ⟨by decide,by decide,by decide,by rw[heq];exact pay71PriceProofG25663x680⟩
       norm_num[Line53.total,Line53.offset] at extra71x1
       obtain ⟨feeGain,mfeeGain⟩:=drop72.1
       rw[max_eq_right cut] at feeGain
       change 2*w2+10*(P:ℚ)≤28*((x 18-x 19)/2)+5*(x 15-2*x 19-4*((x 18-x 19)/2))+2*max 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) at mfeeGain
       rw[max_eq_right cut] at mfeeGain
       have minGain:=band.mn
       have qfine512:=band.fine512 (by omega)
       have usepayDrop72x1074a1r1:=duo ⟨10000003000,9789476684,-9507014544,2028592068,5690706578,-7719298246,-1488437131,0,159775226,120,140982461,9820433069,-3059438989,10,302327938,0,42503140⟩ 244599863 ⟨by decide,by decide,by decide,by rw[heq];exact payDrop72x1074a1r1⟩
       norm_num[Line53.total,Line53.offset] at usepayDrop72x1074a1r1
       by_cases hard:0<341668128000-1100000*x 1-20000*back-1433000*x 4-1403000*x 5+1346750*x 6
       swap
       ·exact .inl (le_of_not_gt hard)
       right
       refine ⟨?_,?_,?_⟩
       ·linarith only[b.hz,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.op1,b.tn,band.cc,band.xx,p1,db0,du0,hpp,cp70_1,qfine512,extra71x0,minGain,feeGain,mfeeGain,hard]
       ·linarith only[fit65.gap,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.tn,band.cc,band.xx,p1,db0,du0,hpp,cp70_1,qfine512,extra71x0,minGain,feeGain,mfeeGain,usepayDrop72x1074a1r1]
       ·linarith only[fit65.den,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.tn,band.cc,band.xx,p1,db0,du0,hpp,cp70_1,qfine512,minGain,feeGain,mfeeGain,usepayDrop72x1074a1r1]
     | aux =>
       simp only[MixFee62] at mfee
       have cp70_1:=duo ⟨1776834566,1777495741,-2758876506,555809358,823650895,-1379453233,-81183782,0,232966481,10,25096925,167529811,-735571952,132540264,51578149,45684619,6765315⟩ 22088377 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At1024x65_7⟩
       norm_num[Line53.total,Line53.offset] at cp70_1
       have cp70_2:=duo ⟨11760540692,2838935792,-11999997000,3717970742,6730374691,-4174068165,-287126915,-22,1580634004,5000,279073494,412740314,-5969817464,922269342,460913825,532142872,24896271⟩ 153711540 ⟨by decide,by decide,by decide,by exact anyG70s5h256 (by omega)⟩
       norm_num[Line53.total,Line53.offset] at cp70_2
       left;linarith only[b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.dn,b.tn,b.un,fit65.den,band.cc,band.xx,fee,p1,cut,hpp,fine256,band.mn,cp70_1,mfee,cp70_2]
     | skip =>
       simp only[MixFee62] at mfee
       have cp70_1:=duo ⟨1788226195,1773696515,-1665989212,342762827,1033739784,-1376495590,-429171883,0,127783123,10,25043150,168217142,-387552968,10000,0,54315033,24957319⟩ 0 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At1024x65_8⟩
       norm_num[Line53.total,Line53.offset] at cp70_1
       have cp70_2:=duo ⟨12000003000,3000,-11999997000,834826163,10839899882,-11674710046,-2677505692,0,1069097722,5000,408855821,951548378,-4483330195,100,140920659,352557883,318759991⟩ 0 ⟨by decide,by decide,by decide,by exact anyG70s6h512 (by omega)⟩
       norm_num[Line53.total,Line53.offset] at cp70_2
       left;linarith only[b.n0,b.n1,b.p9,b.p10,b.p14,b.p15,b.dn,b.tn,b.un,b.sn,b.hm,b.ixn,fit65.gap,band.cap,band.cc,band.xx,fee,p1,cut,hpp,band.mn,cp70_1,cp70_2]

    ·have hpp:(P:ℚ)=2048:=by exact_mod_cast heq
     have fine:=band.fine (by omega)
     have fine256:=band.fine256 (by omega)
     have fine2048:=band.fine2048 (by omega)
     have locpi0:=prices ⟨1754427460,1784968743,-1676653154,395895491,989382385,-1385270856,-277695790,0,43507908,10,25202700,191940585,-534878196,10000,53532710,37494505,23141316⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact cLocalG256At2048x65_0 (by omega)⟩
     norm_num[Line53.total,Line53.offset] at locpi0
     obtain ⟨feeGain,mfeeGain⟩:=drop72.1
     rw[max_eq_right cut] at feeGain
     have minGain:=band.mn
     have usepayDrop72x1096a1r2:=prices ⟨40000003000,40000003000,-39999997000,9235263965,23390127647,-32625391211,-6404134844,0,1026778506,120,593820515,889040446,-12742277757,10,1297227350,916755808,533677904⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact payDrop72x1096a1r2 (by omega)⟩
     norm_num[Line53.total,Line53.offset] at usepayDrop72x1096a1r2
     by_cases hard:0<341668128000-1100000*x 1-20000*back-1433000*x 4-1403000*x 5+1346750*x 6
     swap
     ·exact .inl (le_of_not_gt hard)
     right
     refine ⟨?_,?_,?_⟩
     ·linarith only[b.hz,b.p8,b.p9,b.p10,b.p11,b.p13,b.p14,b.p15,b.p16,b.op1,b.bn,b.dn,b.tn,b.un,band.cc,band.xx,p1,cut,hpp,fine2048,minGain,feeGain,hard,usepayDrop72x1096a1r2]
     ·linarith only[crs3,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.bn,b.dn,b.tn,b.un,band.cc,band.xx,p1,cut,hpp,fine2048,minGain,feeGain,usepayDrop72x1096a1r2]
     ·linarith only[crs3,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.bn,b.dn,b.tn,b.un,band.cc,band.xx,p1,cut,hpp,fine2048,minGain,feeGain,usepayDrop72x1096a1r2]
  intro j l g jn jt jo ln lm gn gm failure
  refine ⟨?_,?_⟩
  ·simp only [add_zero] at failure ⊢
   rcases firstLine70 j l g jn jt jo ln lm gn gm failure with u|u|u|u|u|u|u
   ·exact .inl u
   ·exact .inr (.inl u)
   ·exact .inr (.inr (.inl u))
   ·exact .inr (.inr (.inr (.inl u)))
   ·exact .inr (.inr (.inr (.inr (.inl u))))
   ·exact .inr (.inr (.inr (.inr (.inr (.inl u)))))
   ·exact .inr (.inr (.inr (.inr (.inr (.inr (.inl u))))))
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.tn,b.n3,b.p14,b.p15,b.p16,b.op1,b.dn,b.un,b.sn,b.ht,b.ha,b.hb,b.r0,b.r4,b.r6,fit65.range,pp,mn,band.cap,band.cc,band.xx,p1,q0,jt,ln,lm,gn,failure,fee]
   ·rw[max_eq_right cut] at fee
    linarith only[b.tn,b.n3,b.p8,b.p11,b.p14,b.p15,b.op1,b.dn,b.un,b.sn,b.ha,b.hb,b.r4,fit65.range,pp,mn,band.cap,band.cc,band.xx,p1,q0,jt,ln,lm,gn,failure,fee,cut]
