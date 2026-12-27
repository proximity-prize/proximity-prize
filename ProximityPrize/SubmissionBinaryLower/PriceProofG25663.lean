import ProximityPrize.SubmissionBinaryLower.G1024Psi73psiex428a0n0R
import ProximityPrize.SubmissionBinaryLower.G32Psi73psidx199a0n0sb
import ProximityPrize.SubmissionBinaryLower.G512Psi73psidx403a0n0R
import ProximityPrize.SubmissionBinaryLower.G512Psi73psidx1153a0n0R
import ProximityPrize.SubmissionBinaryLower.JoinPrices73moref2bd063f
import ProximityPrize.SubmissionBinaryLower.JoinPrices73more900b0a77
import ProximityPrize.SubmissionBinaryLower.G256Solo73x520a0n0
import ProximityPrize.SubmissionBinaryLower.G256Solo73x125a0n0
import ProximityPrize.SubmissionBinaryLower.G256Psi73psizx279a0n0R
import ProximityPrize.SubmissionBinaryLower.G256Psi73psiex351a0n0R
import ProximityPrize.SubmissionBinaryLower.G256Psi73psiex1098a0n0R
import ProximityPrize.SubmissionBinaryLower.G128Boost73psiex301a0n0Y4
import ProximityPrize.SubmissionBinaryLower.G256Psi73psidx1098a0n0P
import ProximityPrize.SubmissionBinaryLower.G1024Psi73psizx1207a0n0R
import ProximityPrize.SubmissionBinaryLower.G1024Psi73psiex1207a0n0R
import ProximityPrize.SubmissionBinaryLower.G32Psi73psiex169a0n0sbH
import ProximityPrize.SubmissionBinaryLower.JoinPrices73more4d135bd0
import ProximityPrize.SubmissionBinaryLower.Price72
import ProximityPrize.SubmissionBinaryLower.JoinPrices73Prob
import ProximityPrize.SubmissionBinaryLower.JoinPrices73Drop
import ProximityPrize.SubmissionBinaryLower.LocalPay72PriceProofG25663x100


import ProximityPrize.SubmissionBinaryLower.LocalPay71PriceProofG25663x252

import ProximityPrize.SubmissionBinaryLower.LocalPay72PriceProofG25663x419

import ProximityPrize.SubmissionBinaryLower.LocalPay71PriceProofG25663x141hh0u0r1

import ProximityPrize.SubmissionBinaryLower.LocalPay72PriceProofG25663x262tr2
import ProximityPrize.SubmissionBinaryLower.LocalPay71PriceProofG25663x478gen71s0r19


import ProximityPrize.SubmissionBinaryLower.LocalPay72PriceProofG25663x799

import ProximityPrize.SubmissionBinaryLower.Price71



import ProximityPrize.SubmissionBinaryLower.LocalPay71PriceProofG25663x163










import ProximityPrize.SubmissionBinaryLower.LocalPay71PriceProofG25663x478gen71s0r17
import ProximityPrize.SubmissionBinaryLower.LocalPay71PriceProofG25663x478gen71s0r18




import ProximityPrize.SubmissionBinaryLower.LocalPay71PriceProofG25663x97y0r12
import ProximityPrize.SubmissionBinaryLower.PriceH70Other128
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
private def WitG256New70 (sel:FifthJet.Trial) (P:ℤ) (db dt back δ R z K U y low b v a boost:ℚ):Prop:=
 ∃ (j c x S W:ℚ),Band53 P z y j c x∧Fee53 .g z y (8*z+2*K-4*U-4*R) S ∧
  (∀ d:Line53,Eligible53 .g P d → 0≤d.total P db dt back δ R z K U y low b v a j c x S) ∧
  MixFee62 sel z y (8*z+2*K-4*U-4*R) W ∧
  Rebate72 P sel z y j (8*z+2*K-4*U-4*R) S W ∧
  JWitnessB72 P sel db dt (back+boost) δ R z K U y low b v a j c x S W ∧
  JWitness72 P sel db dt back δ R z K U y low b v a j c x S W ∧
  ∀ (d:Line53) (C:ℤ),MixEligible62 sel P d C → 0≤d.total P db dt back δ R z K U y low b v a j c x S + C*W

private def PriceG256New70 (t n m v db dt du ix back boost:ℚ):Prop:=
 ∀j l g:ℚ,0≤ j → j≤dt → j≤m → 0≤ l → l≤n → 0≤ g → g≤db→
   -341516128000+1100000*t+20000*(back+boost)+3863250*n+1413000*m-1336750*v-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j-8100000*l+12000000*g≤0 →
   (1387204070649856-4398279200*t-80038240*back-3046649318*n-5673928600*m+5315231162*v-7225152160*db-1284435840*dt+4478317440*du-6403059200*ix-17925441118*j-12200000000*l+20840000000*g<0 ∨
    1286300809476992-4080424400*t-87101680*back-2577184851*n-2789394400*m+4978354149*v-7862777960*db-2103794880*dt+4167526080*du-6968134400*ix-19906763251*j-12200000000*l+20840000000*g<0 ∨
    1387205366649856-4398279200*t-80038240*back-5478925358*n-5673928600*m+5315231162*v-7225152160*db-1284435840*dt+4478317440*du-6403059200*ix-17925546518*j-7600000000*l+20840000000*g<0 ∨
    1202808589236608-3807119600*t-93175120*back-2173094689*n-3814346440*m+4687838271*v-8411034840*db-2808313920*dt+3900294720*du-7454009600*ix-17745870769*j-12200000000*l+20840000000*g<0 ∨
    1112924046107264-3503538800*t-99921360*back-1729438377*n-2868127840*m+4375527543*v-9020027000*db-3590877760*dt+3603460160*du-7993708800*ix-17109353017*j-12200000000*l+20840000000*g<0 ∨
    1316998209190016-4178553200*t-84921040*back-2717975113*n-4976208520*m+5074039447*v-7665929200*db-1850840640*dt+4263474240*du-6793683200*ix-18059411353*j-12200000000*l+20840000000*g<0 ∨
    1129732028699520-3561182000*t-98640400*(back+boost)-1813420525*n-3047282880*m+4434357795*v-8904392360*db-3442286400*dt+3659822400*du-7891232000*ix-17253281205*j-12200000000*l+20840000000*g<0 ∨
    1149687952809984-3629052800*t-97132160*(back+boost)+1369518808*n-3259896440*m+4505231208*v-9538319880*db-3267330560*dt+3726184960*du-7770572800*ix-17407055312*j-17968000000*l+27200000000*g<0)

private theorem activeG256y60psi70 {P:ℤ} (hp:256≤P) (lev:Levels53 P) {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ}
 (gate:StableGuard63 x z) (boost0:0≤boost) (boostT:boost≤50*dt) (fit65:Fits60 x z) (low:x 4+x 5≤19000) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<281528000000) (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowI x) (le:lossE x)
 (w:WitG256New70 .psi P db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost):
 PriceG256New70 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
  have b:=mv.base53
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨joint,cr,xr,sr,w2,band,fee,prices,mfee,drop72,jB72,j72,duo⟩:=w
  have pp:256≤(P:ℚ):=by exact_mod_cast hp
  have mn:4*((x 18-x 19)/2)+2*256≤x 15-2*x 19:=by linarith only[pp,band.mn]
  simp only[Fee53] at fee
  have p1:=prices ⟨8044652534,5578096649,-15689365966,3440637817,4404050526,-7844684103,-2137440352,1000,132991214,4998697468,0,960,-2303086640,2120,216744797,303386,160701839⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rG256y60p1 hp⟩
  norm_num[Line53.total,Line53.offset] at p1
  intro j l g jn jt jo ln lm gn gm failureB
  have failure:-341516128000+1100000*x 1+20000*back+3863250*x 4+1413000*x 5-1336750*x 6-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j-8100000*l+12000000*g≤0:=by linarith only[failureB,boost0]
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
    rcases band.p256 heq with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|i0
    ·have extra71x0:=duo ⟨16263749163,3000,-29999997000,3402571963,11597428437,-15000000000,-2660040290,0,30000000000,30000000120,361891765,533094600,-6297178429,30000000010,616778990,0,0⟩ 638343778 ⟨by decide,by decide,by decide,by rw[heq];exact pay71PriceProofG25663x141hh0u0r1⟩
     norm_num[Line53.total,Line53.offset] at extra71x0
     have extra71x1:=duo ⟨30000003000,30000003000,-29999997000,-1574756684,27771392263,-26196619579,-1574764684,0,919057829,30000005000,1296757304,1910228523,-14967156960,100,1483879326,0,334531139⟩ 1003477568 ⟨by decide,by decide,by decide,by rw[heq];exact pay71PriceProofG25663x70⟩
     norm_num[Line53.total,Line53.offset] at extra71x1
     right;right;right;right;left
     have f73:=drop72.1.1
     rw[max_eq_left cut] at f73
     have w73:=drop72.1.2
     change 2*w2+10*(P:ℚ)≤28*((x 18-x 19)/2)+5*(x 15-2*x 19-4*((x 18-x 19)/2))+2*max 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) at w73
     rw[max_eq_left cut] at w73
     have freshOffer73x17:=duo ⟨28115209978,26841331826,-29999997000,5148042627,19327786522,-24475813149,-4328251586,0,710338232,30000005000,545394527,802532916,-10317850084,100,1000167895,0,472781020⟩ 343692553 ⟨by decide,by decide,by decide,by rw[heq];exact pay72PriceProofG25663x100⟩
     norm_num[Line53.total,Line53.offset] at freshOffer73x17
     linarith only[hpp,u0,b.p9,b.p14,b.p15,b.p16,b.tn,b.r0,b.r3,b.r4,b.r6,jn,lm,gn,failure,hpp,rate70_4,i0,i1,i3,extra71x0,extra71x1,mv.un,mv.sn,mv.ha,f73,w73,freshOffer73x17]
    ·have extra71x0:=duo ⟨16263749163,3000,-29999997000,3402571963,11597428437,-15000000000,-2660040290,0,30000000000,30000000120,361891765,533094600,-6297178429,30000000010,616778990,0,0⟩ 638343778 ⟨by decide,by decide,by decide,by rw[heq];exact pay71PriceProofG25663x141hh0u0r1⟩
     norm_num[Line53.total,Line53.offset] at extra71x0
     have extra71x1:=duo ⟨30000003000,30000003000,-29999997000,-1574756684,27771392263,-26196619579,-1574764684,0,919057829,30000005000,1296757304,1910228523,-14967156960,100,1483879326,0,334531139⟩ 1003477568 ⟨by decide,by decide,by decide,by rw[heq];exact pay71PriceProofG25663x70⟩
     norm_num[Line53.total,Line53.offset] at extra71x1
     right;right;right;right;left
     have f73:=drop72.1.1
     rw[max_eq_left cut] at f73
     have w73:=drop72.1.2
     change 2*w2+10*(P:ℚ)≤28*((x 18-x 19)/2)+5*(x 15-2*x 19-4*((x 18-x 19)/2))+2*max 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) at w73
     rw[max_eq_left cut] at w73
     have freshOffer73x17:=duo ⟨28115209978,26841331826,-29999997000,5148042627,19327786522,-24475813149,-4328251586,0,710338232,30000005000,545394527,802532916,-10317850084,100,1000167895,0,472781020⟩ 343692553 ⟨by decide,by decide,by decide,by rw[heq];exact pay72PriceProofG25663x100⟩
     norm_num[Line53.total,Line53.offset] at freshOffer73x17
     linarith only[hpp,u0,b.p9,b.p14,b.p15,b.p16,b.dn,b.tn,b.r0,b.r3,b.r4,b.r6,jn,lm,gn,failure,hpp,rate70_3,rate70_4,i0,i1,i3,extra71x0,extra71x1,f73,w73,freshOffer73x17]
    ·have extra71x0:=duo ⟨30000003000,30000003000,-29999997000,-1574756684,27771392263,-26196619579,-1574764684,0,919057829,30000005000,1296757304,1910228523,-14967156960,100,1483879326,0,334531139⟩ 1003477568 ⟨by decide,by decide,by decide,by rw[heq];exact pay71PriceProofG25663x70⟩
     norm_num[Line53.total,Line53.offset] at extra71x0
     right;right;right;right;left
     have f73:=drop72.1.1
     rw[max_eq_left cut] at f73
     have w73:=drop72.1.2
     change 2*w2+10*(P:ℚ)≤28*((x 18-x 19)/2)+5*(x 15-2*x 19-4*((x 18-x 19)/2))+2*max 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) at w73
     rw[max_eq_left cut] at w73
     have freshOffer73x17:=duo ⟨28115209978,26841331826,-29999997000,5148042627,19327786522,-24475813149,-4328251586,0,710338232,30000005000,545394527,802532916,-10317850084,100,1000167895,0,472781020⟩ 343692553 ⟨by decide,by decide,by decide,by rw[heq];exact pay72PriceProofG25663x100⟩
     norm_num[Line53.total,Line53.offset] at freshOffer73x17
     linarith only[hpp,fit65.den,u0,b.p9,b.p14,b.p15,b.p16,b.dn,b.tn,b.r0,b.r3,b.r4,b.r6,band.cc,band.xx,p1,jn,lm,gn,failure,hpp,rate70_3,rate70_4,i0,i1,extra71x0,f73,w73,freshOffer73x17]

    ·have extra72a100x0:=duo ⟨28115209978,26841331826,-29999997000,5148042627,19327786522,-24475813149,-4328251586,0,710338232,30000005000,545394527,802532916,-10317850084,100,1000167895,0,472781020⟩ 343692553 ⟨by decide,by decide,by decide,by rw[heq];exact pay72PriceProofG25663x100⟩
     norm_num[Line53.total,Line53.offset] at extra72a100x0
     have extra72a100x1:=duo ⟨18597875479,18597875479,-39999997000,2483992511,17516007889,-20000000000,-2505942659,0,800480228,35010065150,750503256,1105549220,-9679871188,10,996805153,733194907,0⟩ 582177676 ⟨by decide,by decide,by decide,by rw[heq];exact pay72PriceProofG25663x227tr4⟩
     norm_num[Line53.total,Line53.offset] at extra72a100x1
     right;right;right;left
     linarith only[b.tn,u0,b.n0,b.n1,b.n3,b.p9,b.p15,b.p16,b.dn,b.sn,b.ha,b.r0,b.r3,b.r4,b.r6,band.cc,band.xx,fee,mfee,pp,mn,jn,lm,gn,failure,i0,i2,extra72a100x0,extra72a100x1]
    ·have extra71x1:=duo ⟨30000003000,30000003000,-29999997000,-1574756684,27771392263,-26196619579,-1574764684,0,919057829,30000005000,1296757304,1910228523,-14967156960,100,1483879326,0,334531139⟩ 1003477568 ⟨by decide,by decide,by decide,by rw[heq];exact pay71PriceProofG25663x70⟩
     norm_num[Line53.total,Line53.offset] at extra71x1
     right;right;right;right;left
     have f73:=drop72.1.1
     rw[max_eq_left cut] at f73
     have w73:=drop72.1.2
     change 2*w2+10*(P:ℚ)≤28*((x 18-x 19)/2)+5*(x 15-2*x 19-4*((x 18-x 19)/2))+2*max 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) at w73
     rw[max_eq_left cut] at w73
     have freshOffer73x17:=duo ⟨28115209978,26841331826,-29999997000,5148042627,19327786522,-24475813149,-4328251586,0,710338232,30000005000,545394527,802532916,-10317850084,100,1000167895,0,472781020⟩ 343692553 ⟨by decide,by decide,by decide,by rw[heq];exact pay72PriceProofG25663x100⟩
     norm_num[Line53.total,Line53.offset] at freshOffer73x17
     linarith only[hpp,fit65.den,u0,b.n3,b.p9,b.p15,b.p16,b.dn,b.sn,b.ha,b.r0,b.r3,b.r4,b.r6,band.cc,band.xx,mn,p1,jn,lm,gn,failure,hpp,i0,i2,extra71x1,b.n0,f73,w73,freshOffer73x17]
    ·have extra71x0:=prices ⟨4814386393,4530750429,-4448158303,1579597192,2014714323,-3594311115,-974329748,0,65587260,2296515264,0,200,-1067524241,10,102286362,0,73153222⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71PriceProofG25663x478gen71s0r19 (by omega)⟩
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
     have f73:=drop72.1.1
     rw[max_eq_left cut] at f73
     linarith only[hpp,fit65.den,u0,b.p9,b.p14,b.p15,b.p16,b.dn,b.tn,b.r0,b.r3,b.r4,b.r6,band.cc,band.xx,mfee,p1,jn,lm,gn,failure,hpp,fine256,i0,ct82a0,ct82a2,extra71x0,b.p17,f73]
   ·have hpp:(P:ℚ)=512:=by exact_mod_cast heq
    have fine:=band.fine (by omega)
    have fine256:=band.fine256 (by omega)
    have big:512≤P:=by omega
    have rate70_2:=duo ⟨1754015519,1861176161,-1748795582,359080969,1085558767,-1444623736,-275547253,0,37660526,2889252472,26282194,39313941,-581672522,100,57411669,0,28916263⟩ 15297580 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At512x65_11⟩
    norm_num[Line53.total,Line53.offset] at rate70_2
    have rate70_3:=duo ⟨5731513148,1026978682,-7119572322,862510029,4776679977,-5639174006,-777581898,0,170722704,6068054911,181754055,270170683,-2622126360,388978478,271307876,114336864,0⟩ 198981711 ⟨by decide,by decide,by decide,by exact anyG70s4h512 (by omega)⟩
    norm_num[Line53.total,Line53.offset] at rate70_3
    rcases band.p512 heq with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1⟩|⟨i0,i1,i2⟩|i0
    ·have extra72a134x0:=duo ⟨21968531141,3000,-39999997000,3835223824,16164776576,-20000000000,-3200028652,0,40000000000,40000000120,540378508,804392200,-8804659230,40000000010,900545850,134144495,0⟩ 800007090 ⟨by decide,by decide,by decide,by rw[heq];exact pay72PriceProofG25663x257tr12⟩
     norm_num[Line53.total,Line53.offset] at extra72a134x0
     have extra72a134x1:=duo ⟨15720087338,15720087338,-29999997000,-1313537963,23995711741,-22682173378,-1313538163,0,693533151,120,1098117631,1634626723,-12926947363,10,1290930650,0,276697135⟩ 878825125 ⟨by decide,by decide,by decide,by rw[heq];exact pay71PriceProofG25663x97y0r12⟩
     norm_num[Line53.total,Line53.offset] at extra72a134x1
     right;right;right;right;left
     linarith only[b.tn,u0,b.n0,b.n3,b.p9,b.p15,b.p16,b.dn,b.sn,b.ha,b.r0,b.r3,b.r4,b.r6,fee,mfee,jn,lm,gn,failure,hpp,rate70_2,i0,i1,i3,i4,band.mn,extra72a134x0,extra72a134x1]

    ·have extra72a136x0:=duo ⟨21968531141,3000,-39999997000,3835223824,16164776576,-20000000000,-3200028652,0,40000000000,40000000120,540378508,804392200,-8804659230,40000000010,900545850,134144495,0⟩ 800007090 ⟨by decide,by decide,by decide,by rw[heq];exact pay72PriceProofG25663x257tr12⟩
     norm_num[Line53.total,Line53.offset] at extra72a136x0
     right;right;right;right;left
     have freshOffer73x9:=duo ⟨15720087338,15720087338,-29999997000,-1313537963,23995711741,-22682173378,-1313538163,0,693533151,120,1098117631,1634626723,-12926947363,10,1290930650,0,276697135⟩ 878825125 ⟨by decide,by decide,by decide,by rw[heq];exact pay71PriceProofG25663x97y0r12⟩
     norm_num[Line53.total,Line53.offset] at freshOffer73x9
     linarith only[hpp,u0,b.n0,b.n3,b.p9,b.p15,b.p16,b.dn,b.sn,b.ha,b.r0,b.r3,b.r4,b.r6,band.xx,fee,mfee,jn,lm,gn,failure,hpp,rate70_2,i0,i1,i2,i3,extra72a136x0,freshOffer73x9]
    ·right;right;right;left
     have cc73:=band.cutAll73 (by omega)
     have f73:=drop72.1.1
     rw[max_eq_left cut] at f73
     have w73:=drop72.1.2
     change 2*w2+10*(P:ℚ)≤28*((x 18-x 19)/2)+5*(x 15-2*x 19-4*((x 18-x 19)/2))+2*max 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) at w73
     rw[max_eq_left cut] at w73
     have freshOffer73x9:=duo ⟨15720087338,15720087338,-29999997000,-1313537963,23995711741,-22682173378,-1313538163,0,693533151,120,1098117631,1634626723,-12926947363,10,1290930650,0,276697135⟩ 878825125 ⟨by decide,by decide,by decide,by rw[heq];exact pay71PriceProofG25663x97y0r12⟩
     norm_num[Line53.total,Line53.offset] at freshOffer73x9
     linarith only[hpp,b.tn,crs3,u0,b.p9,b.p15,b.p16,b.dn,b.sn,b.ha,b.r0,b.r3,b.r4,b.r6,band.xx,jn,lm,gn,failure,hpp,rate70_2,rate70_3,i0,i1,band.mn,mv.ht,cc73,f73,w73,freshOffer73x9]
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
     have freshOffer73x9:=duo ⟨15720087338,15720087338,-29999997000,-1313537963,23995711741,-22682173378,-1313538163,0,693533151,120,1098117631,1634626723,-12926947363,10,1290930650,0,276697135⟩ 878825125 ⟨by decide,by decide,by decide,by rw[heq];exact pay71PriceProofG25663x97y0r12⟩
     norm_num[Line53.total,Line53.offset] at freshOffer73x9
     linarith only[hpp,b.tn,u0,b.n0,b.p9,b.p15,b.p16,b.dn,b.sn,b.ha,b.r0,b.r3,b.r4,b.r6,band.cc,band.xx,fee,mfee,jn,lm,gn,failure,hpp,rate70_2,rate70_3,i0,ct100a0,qfine512,freshOffer73x9]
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
     have cc73:=band.cutAll73 (by omega)
     have f73:=drop72.1.1
     rw[max_eq_left cut] at f73
     have w73:=drop72.1.2
     change 2*w2+10*(P:ℚ)≤28*((x 18-x 19)/2)+5*(x 15-2*x 19-4*((x 18-x 19)/2))+2*max 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) at w73
     rw[max_eq_left cut] at w73
     have p73G1024Pay73Mainx222a0n0:=prices ⟨157342055800228050187422318592,157342055800228050187422318592,-302225529968836953971723091968,-13062379834254186821135335824,242846172718786688900708041104,-229783792884532502079572705280,-13062379834254186821135335824,0,10577876933961377272133276743,-5614472067418659020800000,11667518102208095012941873152,17383253126266684910900391936,-131211549104811292095439555412,0,13129607050469806478058302328,8529079978857113355537686198,5900654049915956050569720834⟩ ⟨by decide,by decide,by decide,by rw[heq];exact G1024Pay73Mainx222a0n0⟩
     norm_num[Line53.total,Line53.offset] at p73G1024Pay73Mainx222a0n0
     have freshOffer73x7:=duo ⟨28550210993,25272818561,-29999997000,5188437758,19191057578,-24379479336,-4150579741,0,519705433,5000,575060042,858679538,-10359758275,100,1033473666,0,0⟩ 1037644935 ⟨by decide,by decide,by decide,by rw[heq];exact pay71PriceProofG25663x181⟩
     norm_num[Line53.total,Line53.offset] at freshOffer73x7
     linarith only[hpp,u0,b.n1,b.n3,b.p9,b.p15,b.p16,b.dn,b.tn,b.sn,b.ha,b.r0,b.r3,b.r4,b.r6,band.xx,jn,lm,gn,failure,hpp,rate70_3,i0,qfine512,cc73,f73,w73,freshOffer73x7,p73G1024Pay73Mainx222a0n0]
   ·have hpp:(P:ℚ)=2048:=by exact_mod_cast heq
    have fine:=band.fine (by omega)
    have fine256:=band.fine256 (by omega)
    have fine2048:=band.fine2048 (by omega)
    have sup:1024≤P:=by omega
    have big:512≤P:=by omega
    have rate70_2:=duo ⟨5731513148,1026978682,-7119572322,862510029,4776679977,-5639174006,-777581898,0,170722704,6068054911,181754055,270170683,-2622126360,388978478,271307876,114336864,0⟩ 198981711 ⟨by decide,by decide,by decide,by exact anyG70s4h512 (by omega)⟩
    norm_num[Line53.total,Line53.offset] at rate70_2
    have extra72a174x0:=prices ⟨29479599510,3000,-39999997000,-2725490300,40000000200,-37274509500,-2725490500,0,1767988613,120,2155979515,3040556861,-20775635626,10,1888317331,1201708367,1068955042⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay72PriceProofG25663x398taltr7 (by omega)⟩
    norm_num[Line53.total,Line53.offset] at extra72a174x0
    have extra72a174x1:=prices ⟨1000003000,979067899,-939808584,194443981,573192396,-767620377,-146452404,0,20861360,5000,14857234,21083582,-306908807,100,30045037,7592115,18217590⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay72PriceProofG25663x799 (by omega)⟩
    norm_num[Line53.total,Line53.offset] at extra72a174x1
    right;right;right;right;left
    have cc73:=band.cutAll73 (by omega)
    have f73:=drop72.1.1
    rw[max_eq_left cut] at f73
    linarith only[hpp,mfee,b.p10,rate70_2,fit65.gap,u0,b.p9,b.p14,b.p15,b.p16,b.dn,b.tn,b.sn,b.ha,b.r0,b.r4,b.r6,band.xx,p1,jn,lm,gn,failure,hpp,fine2048,band.mn,extra72a174x0,extra72a174x1,cc73,f73]
  ·rw[max_eq_right cut] at fee mfee
   have levels:P=256∨P=512∨P=1024∨P=2048:=by unfold Levels53 at lev;omega
   rcases levels with heq|heq|heq|heq
   ·have hpp:(P:ℚ)=256:=by exact_mod_cast heq
    have fine:=band.fine (by omega)
    have fine256:=band.fine256 (by omega)
    have rate70_5:=duo ⟨9153956739,4536978542,-9533685365,1651143669,6617360102,-8268487771,-1365600621,0,218298595,12000005000,219334404,323101713,-3594033823,100,359546225,29033959,0⟩ 344792175 ⟨by decide,by decide,by decide,by rw[heq];exact fixG70s4h256⟩
    norm_num[Line53.total,Line53.offset] at rate70_5
    have rate70_8:=duo ⟨1644287223,1205619114,-1731864888,341603337,1030828795,-1372416132,-255178212,0,29879241,5000,27888327,41086914,-554391906,100,55291951,0,5504135⟩ 47282147 ⟨by decide,by decide,by decide,by rw[heq];exact cashG256x68p6cace8e338⟩
    norm_num[Line53.total,Line53.offset] at rate70_8
    rcases band.p256 heq with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2⟩|i0
    ·have extra71x0:=duo ⟨16263749163,3000,-29999997000,3402571963,11597428437,-15000000000,-2660040290,0,30000000000,30000000120,361891765,533094600,-6297178429,30000000010,616778990,0,0⟩ 638343778 ⟨by decide,by decide,by decide,by rw[heq];exact pay71PriceProofG25663x141hh0u0r1⟩
     norm_num[Line53.total,Line53.offset] at extra71x0
     have extra71x2:=duo ⟨30000003000,30000003000,-29999997000,-1574756684,27771392263,-26196619579,-1574764684,0,919057829,30000005000,1296757304,1910228523,-14967156960,100,1483879326,0,334531139⟩ 1003477568 ⟨by decide,by decide,by decide,by rw[heq];exact pay71PriceProofG25663x70⟩
     norm_num[Line53.total,Line53.offset] at extra71x2
     obtain ⟨feeGain,mfeeGain⟩:=drop72.1
     rw[max_eq_right cut] at feeGain
     change 2*w2+10*(P:ℚ)≤28*((x 18-x 19)/2)+5*(x 15-2*x 19-4*((x 18-x 19)/2))+2*max 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) at mfeeGain
     rw[max_eq_right cut] at mfeeGain
     by_contra! never
     obtain ⟨no0,no1,no2,no3,no4,no5,no6,no7⟩:=never











     have p73G256Solo73x125a0n0:=prices ⟨615407334101410982655693035520,615407334101410982655693035520,-1018536755694036415753963545600,271170907690022412608420184072,467989777792644424963418173944,-739160685482666837571838358016,-177881106282646314142259892216,0,483417301470452965487436526556,1478321370965333675143676716032,5366300649314266319516547072,7987769357312614808935549952,-250858883624396042863132292334,0,23708667917746600846433715252,1005145856438149363665035781,17000974931566132376266924887⟩ ⟨by decide,by decide,by decide,by rw[heq];exact G256Solo73x125a0n0⟩
     norm_num[Line53.total,Line53.offset] at p73G256Solo73x125a0n0
     have freshOffer73x16:=duo ⟨18597875479,18597875479,-39999997000,2483992511,17516007889,-20000000000,-2505942659,0,800480228,35010065150,750503256,1105549220,-9679871188,10,996805153,733194907,0⟩ 582177676 ⟨by decide,by decide,by decide,by rw[heq];exact pay72PriceProofG25663x227tr4⟩
     norm_num[Line53.total,Line53.offset] at freshOffer73x16
     obtain ⟨mode73,J73,⟨cap73,_⟩,tab73⟩:=jB72
     cases mode73 <;> simp only[JFee72] at cap73
     ·have cash73:=tab73 ⟨370434520901101539349650432,370434520901101539349650432,-737525885835465171097763840,81837055780788221056932544,286925887136944364491949376,-368762942917732585548881920,-61572185266519167560704320,0,12374666410609747876568705,645971327516850755260777472,8996127825241520113311744,-112451597815519001416396800,-159705985464197731561330374,0,15332726669750454873607454,0,1587977381997497165446250⟩ (10629114170637300393837330) (5077149330848658803715082) ⟨by decide,by decide,by decide,by rw[heq];exact G256Psi73psiex319a0n0R⟩
      norm_num[Line53.total,Line53.offset] at cash73
      linarith only[hpp,u0,b.n0,b.n1,b.p9,b.p10,b.p15,b.tn,b.r3,b.r4,pp,mn,jn,lm,failure,i0,i1,i3,i4,feeGain,mfeeGain,mv.un,ri,b.n3,p73G256Solo73x125a0n0,boostT,no6,cash73,cap73]
     ·have cash73:=tab73 ⟨2076800598971620864,2076800598971620864,-3830590261048227840,553852982474757240,1412522862919091080,-1966375845393848320,-314857838721994632,0,50583118173392619,2961879439851475968,45731795669346304,-497751797228813824,-862373827709977176,48035530221416206,82547668791181578,19965464820752972,0⟩ (78714459680498658) (0) ⟨by decide,by decide,by decide,by rw[heq];exact G256Psi73psidx319a0n0T⟩
      norm_num[Line53.total,Line53.offset] at cash73
      linarith only[hpp,u0,b.n0,b.p9,b.p15,b.r3,b.r4,pp,jn,lm,gn,i0,i1,i2,i3,i4,mfeeGain,mv.sn,mv.ha,b.n3,failureB,no7,cash73,cap73]
     ·have cash73:=tab73 ⟨5188416346860350953430260224,5188416346860350953430260224,-9983338502364457212598272000,1023711768730439846116105912,3967957482451788760183030088,-4991669251182228606299136000,-811368259546577235269629768,0,4490201623773362118638771646,9983338502364457212598272000,117929369612766598552576000,-757180834429611058689923840,-2245100811886681059319385823,0,157268648231659611733537577,35642321542116097426289982,2498936827721195140572693⟩ (195345254403480723395689363) (0) ⟨by decide,by decide,by decide,by rw[heq];exact G256Psi73psizx279a0n0R⟩
      norm_num[Line53.total,Line53.offset] at cash73
      linarith only[hpp,u0,b.n1,b.p9,b.p10,b.p15,b.tn,b.r3,b.r4,pp,mn,jn,lm,gn,failure,i0,i1,i3,i4,extra71x0,extra71x2,feeGain,mfeeGain,mv.un,b.n3,freshOffer73x16,no6,cash73,cap73]





    ·have extra71x0:=duo ⟨16263749163,3000,-29999997000,3402571963,11597428437,-15000000000,-2660040290,0,30000000000,30000000120,361891765,533094600,-6297178429,30000000010,616778990,0,0⟩ 638343778 ⟨by decide,by decide,by decide,by rw[heq];exact pay71PriceProofG25663x141hh0u0r1⟩
     norm_num[Line53.total,Line53.offset] at extra71x0
     have extra71x2:=duo ⟨30000003000,30000003000,-29999997000,-1574756684,27771392263,-26196619579,-1574764684,0,919057829,30000005000,1296757304,1910228523,-14967156960,100,1483879326,0,334531139⟩ 1003477568 ⟨by decide,by decide,by decide,by rw[heq];exact pay71PriceProofG25663x70⟩
     norm_num[Line53.total,Line53.offset] at extra71x2
     obtain ⟨feeGain,mfeeGain⟩:=drop72.1
     rw[max_eq_right cut] at feeGain
     change 2*w2+10*(P:ℚ)≤28*((x 18-x 19)/2)+5*(x 15-2*x 19-4*((x 18-x 19)/2))+2*max 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) at mfeeGain
     rw[max_eq_right cut] at mfeeGain
     have usepayDrop72x259a0r0:=duo ⟨2993590707,2607051856,-3263948999,561219163,2078092411,-2639311174,-453459138,0,40000000000,5278622468,65367833,97300588,-1127224950,40000000010,110189974,2092183,0⟩ 113364785 ⟨by decide,by decide,by decide,by rw[heq];exact payDrop72x259a0r0⟩
     norm_num[Line53.total,Line53.offset] at usepayDrop72x259a0r0
     by_contra! no72
     obtain ⟨no0,no1,no2,no3,no4,no5,no6,no7⟩:=no72
     have f73:=drop72.1.1
     rw[max_eq_right cut] at f73
     have freshOffer73x12:=duo ⟨22612220772,15328357610,-25384923409,4273743919,15726256481,-20000000000,-3467910830,0,564735959,40000000120,494463057,736011295,-8507957519,10,826522849,0,0⟩ 866977721 ⟨by decide,by decide,by decide,by rw[heq];exact payDrop72x267a0r0⟩
     norm_num[Line53.total,Line53.offset] at freshOffer73x12
     have freshOffer73x16:=duo ⟨18597875479,18597875479,-39999997000,2483992511,17516007889,-20000000000,-2505942659,0,800480228,35010065150,750503256,1105549220,-9679871188,10,996805153,733194907,0⟩ 582177676 ⟨by decide,by decide,by decide,by rw[heq];exact pay72PriceProofG25663x227tr4⟩
     norm_num[Line53.total,Line53.offset] at freshOffer73x16
     obtain ⟨mode73,J73,⟨cap73,_⟩,tab73⟩:=jB72
     cases mode73 <;> simp only[JFee72] at cap73
     ·have cash73:=tab73 ⟨370434520901101539349650432,370434520901101539349650432,-737525885835465171097763840,81837055780788221056932544,286925887136944364491949376,-368762942917732585548881920,-61572185266519167560704320,0,12374666410609747876568705,645971327516850755260777472,8996127825241520113311744,-112451597815519001416396800,-159705985464197731561330374,0,15332726669750454873607454,0,1587977381997497165446250⟩ (10629114170637300393837330) (5077149330848658803715082) ⟨by decide,by decide,by decide,by rw[heq];exact G256Psi73psiex319a0n0R⟩
      norm_num[Line53.total,Line53.offset] at cash73
      linarith only[hpp,u0,b.n1,b.p9,b.p10,b.p15,b.tn,b.r3,b.r4,band.xx,jn,lm,failure,hpp,i0,i1,i2,i3,mfeeGain,usepayDrop72x259a0r0,mv.un,b.n0,b.n3,gm,f73,freshOffer73x16,no6,cash73,cap73]
     ·have cash73:=tab73 ⟨2076800598971620864,2076800598971620864,-3830590261048227840,553852982474757240,1412522862919091080,-1966375845393848320,-314857838721994632,0,50583118173392619,2961879439851475968,45731795669346304,-497751797228813824,-862373827709977176,48035530221416206,82547668791181578,19965464820752972,0⟩ (78714459680498658) (0) ⟨by decide,by decide,by decide,by rw[heq];exact G256Psi73psidx319a0n0T⟩
      norm_num[Line53.total,Line53.offset] at cash73
      linarith only[hpp,u0,b.p9,b.p10,b.p15,b.dn,b.tn,b.r3,b.r4,band.xx,jn,lm,gn,failure,hpp,i0,i1,i2,i3,extra71x2,mfeeGain,b.n3,f73,freshOffer73x12,freshOffer73x16,boostT,no6,cash73,cap73]
     ·have cash73:=tab73 ⟨5188416346860350953430260224,5188416346860350953430260224,-9983338502364457212598272000,1023711768730439846116105912,3967957482451788760183030088,-4991669251182228606299136000,-811368259546577235269629768,0,4490201623773362118638771646,9983338502364457212598272000,117929369612766598552576000,-757180834429611058689923840,-2245100811886681059319385823,0,157268648231659611733537577,35642321542116097426289982,2498936827721195140572693⟩ (195345254403480723395689363) (0) ⟨by decide,by decide,by decide,by rw[heq];exact G256Psi73psizx279a0n0R⟩
      norm_num[Line53.total,Line53.offset] at cash73
      linarith only[hpp,u0,b.n1,b.p9,b.p10,b.p15,b.tn,b.r3,b.r4,band.xx,jn,lm,gn,failure,hpp,i0,i1,i2,i3,extra71x0,extra71x2,feeGain,mfeeGain,no3,mv.un,b.n3,no6,cash73,cap73]
    ·have extra71x1:=duo ⟨21223826706,24838620075,-22008419001,3917844281,14641846895,-18559675175,-3201514070,0,508032173,30000005000,454983511,677250827,-7909527807,100,776815704,0,0⟩ 800378499 ⟨by decide,by decide,by decide,by rw[heq];exact pay71PriceProofG25663x142⟩
     norm_num[Line53.total,Line53.offset] at extra71x1
     obtain ⟨feeGain,mfeeGain⟩:=drop72.1
     rw[max_eq_right cut] at feeGain
     change 2*w2+10*(P:ℚ)≤28*((x 18-x 19)/2)+5*(x 15-2*x 19-4*((x 18-x 19)/2))+2*max 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) at mfeeGain
     rw[max_eq_right cut] at mfeeGain
     have usepayDrop72x267a0r0:=duo ⟨22612220772,15328357610,-25384923409,4273743919,15726256481,-20000000000,-3467910830,0,564735959,40000000120,494463057,736011295,-8507957519,10,826522849,0,0⟩ 866977721 ⟨by decide,by decide,by decide,by rw[heq];exact payDrop72x267a0r0⟩
     norm_num[Line53.total,Line53.offset] at usepayDrop72x267a0r0
     by_contra! no72
     obtain ⟨no0,no1,no2,no3,no4,no5,no6,no7⟩:=no72
     have cc73:=band.cutAll73 (by omega)
     obtain ⟨mode73,J73,⟨cap73,_⟩,tab73⟩:=jB72
     cases mode73 <;> simp only[JFee72] at cap73
     ·have cash73:=tab73 ⟨370434520901101539349650432,370434520901101539349650432,-737525885835465171097763840,81837055780788221056932544,286925887136944364491949376,-368762942917732585548881920,-61572185266519167560704320,0,12374666410609747876568705,645971327516850755260777472,8996127825241520113311744,-112451597815519001416396800,-159705985464197731561330374,0,15332726669750454873607454,0,1587977381997497165446250⟩ (10629114170637300393837330) (5077149330848658803715082) ⟨by decide,by decide,by decide,by rw[heq];exact G256Psi73psiex319a0n0R⟩
      norm_num[Line53.total,Line53.offset] at cash73
      linarith only[hpp,u0,ri,b.n0,b.n3,b.p8,b.p9,b.p15,b.r0,b.r3,jn,failure,hpp,i0,i1,extra71x1,mfeeGain,usepayDrop72x267a0r0,no3,no4,mv.un,mv.sn,mv.si,band.mn,gm,feeGain,cc73,boostT,cash73,cap73]
     ·have cash73:=tab73 ⟨2076800598971620864,2076800598971620864,-3830590261048227840,553852982474757240,1412522862919091080,-1966375845393848320,-314857838721994632,0,50583118173392619,2961879439851475968,45731795669346304,-497751797228813824,-862373827709977176,48035530221416206,82547668791181578,19965464820752972,0⟩ (78714459680498658) (0) ⟨by decide,by decide,by decide,by rw[heq];exact G256Psi73psidx319a0n0T⟩
      norm_num[Line53.total,Line53.offset] at cash73
      linarith only[hpp,u0,b.n0,b.n3,b.p8,b.p9,b.p14,b.p15,b.r0,b.r3,band.cc,jn,lm,hpp,i0,i1,mfeeGain,no3,no4,mv.un,mv.sn,mv.si,b.n1,band.xx,gm,boostT,failureB,cash73,cap73]
     ·have cash73:=tab73 ⟨5188416346860350953430260224,5188416346860350953430260224,-9983338502364457212598272000,1023711768730439846116105912,3967957482451788760183030088,-4991669251182228606299136000,-811368259546577235269629768,0,4490201623773362118638771646,9983338502364457212598272000,117929369612766598552576000,-757180834429611058689923840,-2245100811886681059319385823,0,157268648231659611733537577,35642321542116097426289982,2498936827721195140572693⟩ (195345254403480723395689363) (0) ⟨by decide,by decide,by decide,by rw[heq];exact G256Psi73psizx279a0n0R⟩
      norm_num[Line53.total,Line53.offset] at cash73
      linarith only[hpp,u0,b.n0,b.n3,b.p8,b.p9,b.p15,b.r0,b.r3,b.r4,band.cc,jn,lm,failure,hpp,i0,i1,extra71x1,mfeeGain,usepayDrop72x267a0r0,no4,crs3,mv.un,mv.ht,le,band.mn,band.xx,fee,boostT,cash73,cap73]

    ·have extra72a217x0:=duo ⟨28035890869,28035890869,-39999997000,5226569087,19443186744,-24669755431,-4263350467,0,675026912,40000000120,603108941,897731317,-10503412900,1695472548,1031410637,0,0⟩ 1062961759 ⟨by decide,by decide,by decide,by rw[heq];exact pay72PriceProofG25663x217tr1⟩
     norm_num[Line53.total,Line53.offset] at extra72a217x0

     by_contra! none73
     obtain ⟨no0,no1,no2,no3,no4,no5,no6,no7⟩:=none73
     have cc73:=band.cutAll73 (by omega)
     have f73:=drop72.1.1
     rw[max_eq_right cut] at f73
     have w73:=drop72.1.2
     change 2*w2+10*(P:ℚ)≤28*((x 18-x 19)/2)+5*(x 15-2*x 19-4*((x 18-x 19)/2))+2*max 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) at w73
     rw[max_eq_right cut] at w73
     have freshOffer73x16:=duo ⟨18597875479,18597875479,-39999997000,2483992511,17516007889,-20000000000,-2505942659,0,800480228,35010065150,750503256,1105549220,-9679871188,10,996805153,733194907,0⟩ 582177676 ⟨by decide,by decide,by decide,by rw[heq];exact pay72PriceProofG25663x227tr4⟩
     norm_num[Line53.total,Line53.offset] at freshOffer73x16
     obtain ⟨mode73,J73,⟨cap73,_⟩,tab73⟩:=jB72
     cases mode73 <;> simp only[JFee72] at cap73
     ·have cash73:=tab73 ⟨370434520901101539349650432,370434520901101539349650432,-737525885835465171097763840,81837055780788221056932544,286925887136944364491949376,-368762942917732585548881920,-61572185266519167560704320,0,12374666410609747876568705,645971327516850755260777472,8996127825241520113311744,-112451597815519001416396800,-159705985464197731561330374,0,15332726669750454873607454,0,1587977381997497165446250⟩ (10629114170637300393837330) (5077149330848658803715082) ⟨by decide,by decide,by decide,by rw[heq];exact G256Psi73psiex319a0n0R⟩
      norm_num[Line53.total,Line53.offset] at cash73
      linarith only[hpp,u0,ri,b.n0,b.n3,b.p9,b.p10,b.p15,b.r4,band.xx,jn,failure,hpp,rate70_5,i0,i2,mv.un,mv.sn,mv.si,b.n1,band.mn,gm,cc73,f73,w73,freshOffer73x16,no4,boostT,cash73,cap73]
     ·have cash73:=tab73 ⟨2076800598971620864,2076800598971620864,-3830590261048227840,553852982474757240,1412522862919091080,-1966375845393848320,-314857838721994632,0,50583118173392619,2961879439851475968,45731795669346304,-497751797228813824,-862373827709977176,48035530221416206,82547668791181578,19965464820752972,0⟩ (78714459680498658) (0) ⟨by decide,by decide,by decide,by rw[heq];exact G256Psi73psidx319a0n0T⟩
      norm_num[Line53.total,Line53.offset] at cash73
      linarith only[hpp,b.tn,u0,ri,b.n3,b.p9,b.p10,b.p14,b.p15,b.r3,b.r4,band.cc,band.xx,jn,lm,gn,failure,hpp,rate70_5,i0,i2,extra72a217x0,crs3,mv.un,mv.ht,w73,no6,cash73,cap73]
     ·have cash73:=tab73 ⟨5188416346860350953430260224,5188416346860350953430260224,-9983338502364457212598272000,1023711768730439846116105912,3967957482451788760183030088,-4991669251182228606299136000,-811368259546577235269629768,0,4490201623773362118638771646,9983338502364457212598272000,117929369612766598552576000,-757180834429611058689923840,-2245100811886681059319385823,0,157268648231659611733537577,35642321542116097426289982,2498936827721195140572693⟩ (195345254403480723395689363) (0) ⟨by decide,by decide,by decide,by rw[heq];exact G256Psi73psizx279a0n0R⟩
      norm_num[Line53.total,Line53.offset] at cash73
      linarith only[hpp,b.tn,u0,ri,b.n0,b.n3,b.p9,b.p10,b.p15,b.r3,b.r4,band.cc,band.xx,fee,jn,lm,failure,hpp,rate70_5,i0,i2,extra72a217x0,fit65.size,mv.un,mv.ht,b.odd,w73,no6,cash73,cap73]
    ·have extra71x3:=duo ⟨30000003000,30000003000,-29999997000,-1574756684,27771392263,-26196619579,-1574764684,0,919057829,30000005000,1296757304,1910228523,-14967156960,100,1483879326,0,334531139⟩ 1003477568 ⟨by decide,by decide,by decide,by rw[heq];exact pay71PriceProofG25663x70⟩
     norm_num[Line53.total,Line53.offset] at extra71x3

     have extra72a227x0:=duo ⟨36564243059,32112470245,-39999997000,6762262452,25595252838,-32357514890,-5511116798,0,809583557,32602562655,798098997,1175661408,-13844720202,10,1394503728,0,0⟩ 1377784248 ⟨by decide,by decide,by decide,by rw[heq];exact pay72PriceProofG25663x227tr0⟩
     norm_num[Line53.total,Line53.offset] at extra72a227x0
     have extra72a227x1:=duo ⟨18597875479,18597875479,-39999997000,2483992511,17516007889,-20000000000,-2505942659,0,800480228,35010065150,750503256,1105549220,-9679871188,10,996805153,733194907,0⟩ 582177676 ⟨by decide,by decide,by decide,by rw[heq];exact pay72PriceProofG25663x227tr4⟩
     norm_num[Line53.total,Line53.offset] at extra72a227x1
     by_contra! nope72
     obtain ⟨no0,no1,no2,no3,no4,no5,no6,no7⟩:=nope72
     have cc73:=band.cutAll73 (by omega)
     have f73:=drop72.1.1
     rw[max_eq_right cut] at f73
     have w73:=drop72.1.2
     change 2*w2+10*(P:ℚ)≤28*((x 18-x 19)/2)+5*(x 15-2*x 19-4*((x 18-x 19)/2))+2*max 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) at w73
     rw[max_eq_right cut] at w73
     obtain ⟨mode73,J73,⟨cap73,_⟩,tab73⟩:=jB72
     cases mode73 <;> simp only[JFee72] at cap73
     ·have cash73:=tab73 ⟨370434520901101539349650432,370434520901101539349650432,-737525885835465171097763840,81837055780788221056932544,286925887136944364491949376,-368762942917732585548881920,-61572185266519167560704320,0,12374666410609747876568705,645971327516850755260777472,8996127825241520113311744,-112451597815519001416396800,-159705985464197731561330374,0,15332726669750454873607454,0,1587977381997497165446250⟩ (10629114170637300393837330) (5077149330848658803715082) ⟨by decide,by decide,by decide,by rw[heq];exact G256Psi73psiex319a0n0R⟩
      norm_num[Line53.total,Line53.offset] at cash73
      linarith only[hpp,u0,b.p9,b.p10,b.p15,b.r3,b.r4,jn,lm,gn,hpp,i0,i2,no4,mv.un,b.n3,band.mn,cc73,f73,w73,boostT,failureB,no6,cash73,cap73]
     ·have cash73:=tab73 ⟨2076800598971620864,2076800598971620864,-3830590261048227840,553852982474757240,1412522862919091080,-1966375845393848320,-314857838721994632,0,50583118173392619,2961879439851475968,45731795669346304,-497751797228813824,-862373827709977176,48035530221416206,82547668791181578,19965464820752972,0⟩ (78714459680498658) (0) ⟨by decide,by decide,by decide,by rw[heq];exact G256Psi73psidx319a0n0T⟩
      norm_num[Line53.total,Line53.offset] at cash73
      linarith only[hpp,u0,b.n0,b.p9,b.p10,b.p14,b.p15,b.r4,band.cc,band.xx,jn,lm,hpp,i0,i2,extra72a227x1,no3,no4,fit65.volume,mv.un,mv.sn,mv.si,b.n3,gm,w73,boostT,failureB,cash73,cap73]
     ·have cash73:=tab73 ⟨5188416346860350953430260224,5188416346860350953430260224,-9983338502364457212598272000,1023711768730439846116105912,3967957482451788760183030088,-4991669251182228606299136000,-811368259546577235269629768,0,4490201623773362118638771646,9983338502364457212598272000,117929369612766598552576000,-757180834429611058689923840,-2245100811886681059319385823,0,157268648231659611733537577,35642321542116097426289982,2498936827721195140572693⟩ (195345254403480723395689363) (0) ⟨by decide,by decide,by decide,by rw[heq];exact G256Psi73psizx279a0n0R⟩
      norm_num[Line53.total,Line53.offset] at cash73
      linarith only[hpp,u0,b.n0,b.p9,b.p10,b.p15,b.r3,b.r4,band.cc,band.xx,jn,lm,failure,hpp,rate70_5,i0,i2,extra72a227x0,extra72a227x1,no4,mv.un,b.n3,b.p17,fee,cc73,w73,boostT,cash73,cap73]
    ·have extra71x0:=duo ⟨16263749163,3000,-29999997000,3402571963,11597428437,-15000000000,-2660040290,0,30000000000,30000000120,361891765,533094600,-6297178429,30000000010,616778990,0,0⟩ 638343778 ⟨by decide,by decide,by decide,by rw[heq];exact pay71PriceProofG25663x141hh0u0r1⟩
     norm_num[Line53.total,Line53.offset] at extra71x0
     have extra71x1:=duo ⟨29193516806,26897773430,-29999997000,5606015307,18855862764,-24461862071,-4393040352,0,601955569,22025958712,545120589,1217960179,-10176361884,100,1024314306,0,56661004⟩ 928193603 ⟨by decide,by decide,by decide,by rw[heq];exact pay71PriceProofG25663x145⟩
     norm_num[Line53.total,Line53.offset] at extra71x1
     right;right;right;left
     linarith only[b.tn,u0,ri,b.n0,b.n1,b.p9,b.p10,b.p14,b.p15,b.dn,b.r3,b.r4,band.cc,band.xx,fee,mfee,jn,lm,gn,failure,hpp,rate70_5,i0,i2,extra71x0,extra71x1]
    ·have qfine256:=band.fine256 (by omega)

     have extra72a236x0:=duo ⟨28115209978,26841331826,-29999997000,5148042627,19327786522,-24475813149,-4328251586,0,710338232,30000005000,545394527,802532916,-10317850084,100,1000167895,0,472781020⟩ 343692553 ⟨by decide,by decide,by decide,by rw[heq];exact pay72PriceProofG25663x100⟩
     norm_num[Line53.total,Line53.offset] at extra72a236x0
     have extra72a236x2:=duo ⟨30000003000,30000003000,-29999997000,5415308308,19436078311,-24851370619,-4303867928,0,566291066,5000,581792947,2285275428,-10465281951,100,1055723594,0,23712042⟩ 1004830867 ⟨by decide,by decide,by decide,by rw[heq];exact pay72PriceProofG25663x236⟩
     norm_num[Line53.total,Line53.offset] at extra72a236x2

     by_contra! none73
     obtain ⟨no0,no1,no2,no3,no4,no5,no6,no7⟩:=none73
     have w73:=drop72.1.2
     change 2*w2+10*(P:ℚ)≤28*((x 18-x 19)/2)+5*(x 15-2*x 19-4*((x 18-x 19)/2))+2*max 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) at w73
     rw[max_eq_right cut] at w73
     have freshOffer73x3:=duo ⟨30000003000,30000003000,-29999997000,-1574756684,27771392263,-26196619579,-1574764684,0,919057829,30000005000,1296757304,1910228523,-14967156960,100,1483879326,0,334531139⟩ 1003477568 ⟨by decide,by decide,by decide,by rw[heq];exact pay71PriceProofG25663x70⟩
     norm_num[Line53.total,Line53.offset] at freshOffer73x3
     have freshOffer73x15:=duo ⟨36564243059,32112470245,-39999997000,6762262452,25595252838,-32357514890,-5511116798,0,809583557,32602562655,798098997,1175661408,-13844720202,10,1394503728,0,0⟩ 1377784248 ⟨by decide,by decide,by decide,by rw[heq];exact pay72PriceProofG25663x227tr0⟩
     norm_num[Line53.total,Line53.offset] at freshOffer73x15
     obtain ⟨mode73,J73,⟨cap73,_⟩,tab73⟩:=jB72
     cases mode73 <;> simp only[JFee72] at cap73
     ·have cash73:=tab73 ⟨1195358660316930769582414209062045474304,1195358660316930769582414209062045474304,-1585142628244696079816287304954584764672,224054401861211096024231637482397108868,966225803308463356784186644451935197692,-1190280205169674452808418281934332306560,-175886476361066847757633312665568516988,0,44105149129759989861027270168115102710,-3538749514668684844931775238400000,33148075595042393441663123208889689600,2539227573628158386997963563856583872,-538586448211019773877571615042278174880,0,53532019716083601705198381272926821486,0,963995501832788219872679200949209458⟩ (41079632973253986813233095775771336073) (17326156453476660968268894500536753094) ⟨by decide,by decide,by decide,by rw[heq];exact G256Psi73psiex351a0n0R⟩
      norm_num[Line53.total,Line53.offset] at cash73
      linarith only[hpp,b.tn,crs3,u0,b.n0,b.p15,b.dn,b.sn,b.ha,b.ixn,b.r3,b.r4,band.cc,band.xx,fee,pp,p1,jn,failure,fine256,i0,extra72a236x0,extra72a236x2,b.n3,b.odd,gm,w73,freshOffer73x15,no6,cash73,cap73]
     ·have cash73:=tab73 ⟨6915938453748637455843840,6915938453748637455843840,-9587307834240426411196416,1988631221430746828378960,4766078143645921621139120,-6754709365076668449518080,-1005196336404980139625136,0,174582035465937342788862,0,161916079650425523877376,80614544335984503162880,-3020584298470906373823862,148711431206287369040800,294539215341349587918190,107814317620099500271500,0⟩ (251299084101245034906284) (5594989818869655949449) ⟨by decide,by decide,by decide,by rw[heq];exact G256Psi73psidx351a0n0R⟩
      norm_num[Line53.total,Line53.offset] at cash73
      linarith only[hpp,b.tn,crs3,u0,b.n0,b.p15,b.dn,b.sn,b.ha,b.ixn,b.r3,b.r4,band.cc,band.xx,band.zn,fee,pp,p1,jn,failure,fine256,rate70_8,i0,b.n3,gm,w73,freshOffer73x15,no6,no7,cash73,cap73]
     ·have cash73:=tab73 ⟨5188416346860350953430260224,5188416346860350953430260224,-9983338502364457212598272000,1023711768730439846116105912,3967957482451788760183030088,-4991669251182228606299136000,-811368259546577235269629768,0,4490201623773362118638771646,9983338502364457212598272000,117929369612766598552576000,-757180834429611058689923840,-2245100811886681059319385823,0,157268648231659611733537577,35642321542116097426289982,2498936827721195140572693⟩ (195345254403480723395689363) (0) ⟨by decide,by decide,by decide,by rw[heq];exact G256Psi73psizx279a0n0R⟩
      norm_num[Line53.total,Line53.offset] at cash73
      linarith only[hpp,crs3,u0,b.n0,b.p15,b.dn,b.sn,b.ha,b.ixn,b.r4,band.cc,band.xx,fee,pp,jn,failure,fine256,rate70_8,i0,extra72a236x2,mv.ht,mv.hb,b.n3,b.odd,gm,w73,freshOffer73x3,no6,no7,cash73,cap73]
   ·have hpp:(P:ℚ)=512:=by exact_mod_cast heq
    have fine:=band.fine (by omega)
    have fine256:=band.fine256 (by omega)
    have big:512≤P:=by omega
    have rate70_1:=duo ⟨1754015519,1861176161,-1748795582,359080969,1085558767,-1444623736,-275547253,0,37660526,2889252472,26282194,39313941,-581672522,100,57411669,0,28916263⟩ 15297580 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At512x65_11⟩
    norm_num[Line53.total,Line53.offset] at rate70_1
    have rate70_3:=duo ⟨1642020581,1206375063,-1732580043,337305552,1035715074,-1373004627,-254772275,0,32756540,2746014253,27899027,41732139,-560333261,100,56523228,0,5323562⟩ 47722381 ⟨by decide,by decide,by decide,by rw[heq];exact cashG512x68p9e20c25c59⟩
    norm_num[Line53.total,Line53.offset] at rate70_3
    have rate70_4:=duo ⟨5731513148,1026978682,-7119572322,862510029,4776679977,-5639174006,-777581898,0,170722704,6068054911,181754055,270170683,-2622126360,388978478,271307876,114336864,0⟩ 198981711 ⟨by decide,by decide,by decide,by exact anyG70s4h512 (by omega)⟩
    norm_num[Line53.total,Line53.offset] at rate70_4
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
     obtain ⟨no0,no1,no2,no3,no4,no5,no6,no7⟩:=no72
     have freshOffer73x1:=duo ⟨21968531141,3000,-39999997000,3835223824,16164776576,-20000000000,-3200028652,0,40000000000,40000000120,540378508,804392200,-8804659230,40000000010,900545850,134144495,0⟩ 800007090 ⟨by decide,by decide,by decide,by rw[heq];exact pay72PriceProofG25663x257tr12⟩
     norm_num[Line53.total,Line53.offset] at freshOffer73x1
     obtain ⟨mode73,J73,⟨cap73,_⟩,tab73⟩:=jB72
     cases mode73 <;> simp only[JFee72] at cap73
     ·have cash73:=tab73 ⟨1487894991232592028821105664,1487894991232592028821105664,-2963148579387878135695114240,319708657147821947627412224,1161865632546117120220144896,-1481574289693939067847557120,-239194569791066174650266880,0,1299343676864756304873443850,2963148579387878135695114240,36152388405394925108854784,-451904855067436563860684800,-649671838432378152436721925,0,64685067276849623871344683,0,5744916944980869446121683⟩ (42563891612823935324201671) (20960991785802054997759505) ⟨by decide,by decide,by decide,by rw[heq];exact G512Psi73psiex379a0n0R⟩
      norm_num[Line53.total,Line53.offset] at cash73
      linarith only[hpp,u0,b.n1,b.n3,b.p8,b.p9,b.p15,b.r0,b.r3,jn,lm,failure,hpp,i0,i1,i3,i4,extra71x1,feeGain,mfeeGain,usepayDrop72x325a0r0,no4,mv.un,mv.sn,mv.si,b.n0,gm,no1,boostT,cash73,cap73]
     ·have cash73:=tab73 ⟨4279889914084550028414976,4279889914084550028414976,-8131472760951527726947840,1173013299619163034768860,2892723080856600828705060,-4065736380475763863473920,-618781055201823494767140,0,3631879165400346510547960,8131472760951527726947840,94867431400450510445824,-1136971012827388666968960,-1815939582700173255273980,88436309346890356900007,178315433738815620569195,58168754980725176948830,0⟩ (154695263800455873691785) (0) ⟨by decide,by decide,by decide,by rw[heq];exact G512Psi73psidx379a0n0R⟩
      norm_num[Line53.total,Line53.offset] at cash73
      linarith only[hpp,u0,b.n1,b.n3,b.p8,b.p9,b.p14,b.p15,b.dn,b.r0,b.r3,jn,failure,hpp,i0,i1,i3,i4,mfeeGain,no4,mv.sn,mv.si,b.n0,ln,gm,no3,boostT,cash73,cap73]
     ·have cash73:=tab73 ⟨5200994122425154944085507023901258240,5200994122425154944085507023901258240,-10108509226925574585243183551449415680,988950844122776266030191171612382736,4065303769340011026591400604112325104,-5054254613462787292621591775724707840,-783139398436300437897103576447594992,0,4630670890665853800246366489703766496,16898118162586118513346225327629696256,120569146191193486130820006187040768,-1507114327389918576635250077338009600,-2315335445332926900123183244851883248,0,169524124082766753758686065470137468,41624840699967878626108203827382811,154768768669768350323680458053609⟩ (195320543303065804423304852737737921) (0) ⟨by decide,by decide,by decide,by rw[heq];exact G512Psi73psizx379a0n0R⟩
      norm_num[Line53.total,Line53.offset] at cash73
      linarith only[hpp,u0,b.n1,b.n3,b.p8,b.p9,b.p15,b.r0,b.r3,jn,lm,failure,hpp,i0,i1,i3,i4,extra71x0,extra71x1,feeGain,mfeeGain,no4,mv.un,b.n0,band.mn,gm,freshOffer73x1,boostT,cash73,cap73]
    ·have extra72a258x1:=duo ⟨27170998771,30000003000,-29999997000,2875954654,27124061346,-30000000000,-3277350602,0,1186085496,30000005000,1192335637,1774882019,-15033728553,100,1592261319,1249553792,0⟩ 819337984 ⟨by decide,by decide,by decide,by rw[heq];exact pay72PriceProofG25663x259⟩
     norm_num[Line53.total,Line53.offset] at extra72a258x1
     have extra72a258x2:=duo ⟨17020467237,19243717980,-17922038227,3163826564,11836189436,-15000000000,-2543346116,0,30000000000,30000005000,359870434,538241701,-6425298173,1365518499,652571225,0,0⟩ 635836545 ⟨by decide,by decide,by decide,by rw[heq];exact pay71PriceProofG25663x163⟩
     norm_num[Line53.total,Line53.offset] at extra72a258x2

     by_contra! none73
     obtain ⟨no0,no1,no2,no3,no4,no5,no6,no7⟩:=none73
     have f73:=drop72.1.1
     rw[max_eq_right cut] at f73
     have w73:=drop72.1.2
     change 2*w2+10*(P:ℚ)≤28*((x 18-x 19)/2)+5*(x 15-2*x 19-4*((x 18-x 19)/2))+2*max 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) at w73
     rw[max_eq_right cut] at w73
     have freshOffer73x10:=duo ⟨16305318312,3000,-20414364601,2831825582,11984154385,-14815979567,-2402696986,0,379959338,40000000120,398770808,596417578,-6492195822,10,656102790,87913236,0⟩ 600674192 ⟨by decide,by decide,by decide,by rw[heq];exact payDrop72x325a0r0⟩
     norm_num[Line53.total,Line53.offset] at freshOffer73x10
     obtain ⟨mode73,J73,⟨cap73,_⟩,tab73⟩:=jB72
     cases mode73 <;> simp only[JFee72] at cap73
     ·have cash73:=tab73 ⟨1487894991232592028821105664,1487894991232592028821105664,-2963148579387878135695114240,319708657147821947627412224,1161865632546117120220144896,-1481574289693939067847557120,-239194569791066174650266880,0,1299343676864756304873443850,2963148579387878135695114240,36152388405394925108854784,-451904855067436563860684800,-649671838432378152436721925,0,64685067276849623871344683,0,5744916944980869446121683⟩ (42563891612823935324201671) (20960991785802054997759505) ⟨by decide,by decide,by decide,by rw[heq];exact G512Psi73psiex379a0n0R⟩
      norm_num[Line53.total,Line53.offset] at cash73
      linarith only[hpp,u0,ri,b.n0,b.n3,b.p9,b.p10,b.p15,b.dn,b.r4,band.xx,jn,failure,hpp,i0,i1,i2,i3,extra72a258x1,extra72a258x2,mv.sn,mv.si,gm,f73,w73,freshOffer73x10,no4,boostT,cash73,cap73]
     ·have cash73:=tab73 ⟨421072896,421072896,-802616320,123302204,278005956,-401308160,-71578820,0,333092710,802616320,7296512,-91206400,-166546355,9010505,16253618,0,648483⟩ (15949256) (0) ⟨by decide,by decide,by decide,by rw[heq];exact G512Psi73psidx1153a0n0R⟩
      norm_num[Line53.total,Line53.offset] at cash73
      linarith only[hpp,b.tn,u0,ri,b.n0,b.n3,b.p9,b.p10,b.p15,b.r3,b.r4,band.xx,jn,lm,failure,hpp,i0,i1,i2,i3,extra72a258x1,mv.un,f73,w73,boost0,no6,no7,cash73,cap73]
     ·have cash73:=tab73 ⟨5200994122425154944085507023901258240,5200994122425154944085507023901258240,-10108509226925574585243183551449415680,988950844122776266030191171612382736,4065303769340011026591400604112325104,-5054254613462787292621591775724707840,-783139398436300437897103576447594992,0,4630670890665853800246366489703766496,16898118162586118513346225327629696256,120569146191193486130820006187040768,-1507114327389918576635250077338009600,-2315335445332926900123183244851883248,0,169524124082766753758686065470137468,41624840699967878626108203827382811,154768768669768350323680458053609⟩ (195320543303065804423304852737737921) (0) ⟨by decide,by decide,by decide,by rw[heq];exact G512Psi73psizx379a0n0R⟩
      norm_num[Line53.total,Line53.offset] at cash73
      linarith only[hpp,b.tn,u0,ri,b.n0,b.n3,b.p9,b.p10,b.p15,b.r3,b.r4,band.xx,jn,lm,failure,hpp,i0,i1,i2,i3,extra72a258x1,extra72a258x2,mv.un,fee,w73,freshOffer73x10,no6,cash73,cap73]
    ·have extra72a259x0:=duo ⟨27170998771,30000003000,-29999997000,2875954654,27124061346,-30000000000,-3277350602,0,1186085496,30000005000,1192335637,1774882019,-15033728553,100,1592261319,1249553792,0⟩ 819337984 ⟨by decide,by decide,by decide,by rw[heq];exact pay72PriceProofG25663x259⟩
     norm_num[Line53.total,Line53.offset] at extra72a259x0

     by_contra! none73
     obtain ⟨no0,no1,no2,no3,no4,no5,no6,no7⟩:=none73
     have cc73:=band.cutAll73 (by omega)
     have f73:=drop72.1.1
     rw[max_eq_right cut] at f73
     have w73:=drop72.1.2
     change 2*w2+10*(P:ℚ)≤28*((x 18-x 19)/2)+5*(x 15-2*x 19-4*((x 18-x 19)/2))+2*max 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) at w73
     rw[max_eq_right cut] at w73
     have freshOffer73x9:=duo ⟨15720087338,15720087338,-29999997000,-1313537963,23995711741,-22682173378,-1313538163,0,693533151,120,1098117631,1634626723,-12926947363,10,1290930650,0,276697135⟩ 878825125 ⟨by decide,by decide,by decide,by rw[heq];exact pay71PriceProofG25663x97y0r12⟩
     norm_num[Line53.total,Line53.offset] at freshOffer73x9
     have freshOffer73x10:=duo ⟨16305318312,3000,-20414364601,2831825582,11984154385,-14815979567,-2402696986,0,379959338,40000000120,398770808,596417578,-6492195822,10,656102790,87913236,0⟩ 600674192 ⟨by decide,by decide,by decide,by rw[heq];exact payDrop72x325a0r0⟩
     norm_num[Line53.total,Line53.offset] at freshOffer73x10
     obtain ⟨mode73,J73,⟨cap73,_⟩,tab73⟩:=jB72
     cases mode73 <;> simp only[JFee72] at cap73
     ·have cash73:=tab73 ⟨1487894991232592028821105664,1487894991232592028821105664,-2963148579387878135695114240,319708657147821947627412224,1161865632546117120220144896,-1481574289693939067847557120,-239194569791066174650266880,0,1299343676864756304873443850,2963148579387878135695114240,36152388405394925108854784,-451904855067436563860684800,-649671838432378152436721925,0,64685067276849623871344683,0,5744916944980869446121683⟩ (42563891612823935324201671) (20960991785802054997759505) ⟨by decide,by decide,by decide,by rw[heq];exact G512Psi73psiex379a0n0R⟩
      norm_num[Line53.total,Line53.offset] at cash73
      linarith only[hpp,u0,b.n1,b.p9,b.p15,b.r3,b.r4,band.xx,jn,lm,failure,hpp,rate70_1,rate70_3,i0,i1,band.mn,extra72a259x0,mv.sn,mv.ha,b.n0,b.n3,gm,cc73,f73,w73,no1,no7,cash73,cap73]
     ·have cash73:=tab73 ⟨421072896,421072896,-802616320,123302204,278005956,-401308160,-71578820,0,333092710,802616320,7296512,-91206400,-166546355,9010505,16253618,0,648483⟩ (15949256) (0) ⟨by decide,by decide,by decide,by rw[heq];exact G512Psi73psidx1153a0n0R⟩
      norm_num[Line53.total,Line53.offset] at cash73
      linarith only[hpp,u0,b.n1,b.p9,b.p10,b.p15,b.tn,b.r3,b.r4,band.cc,band.xx,jn,lm,gn,failure,hpp,i0,i1,band.mn,mv.un,b.n3,f73,w73,freshOffer73x9,freshOffer73x10,no4,no6,cash73,cap73]
     ·have cash73:=tab73 ⟨5200994122425154944085507023901258240,5200994122425154944085507023901258240,-10108509226925574585243183551449415680,988950844122776266030191171612382736,4065303769340011026591400604112325104,-5054254613462787292621591775724707840,-783139398436300437897103576447594992,0,4630670890665853800246366489703766496,16898118162586118513346225327629696256,120569146191193486130820006187040768,-1507114327389918576635250077338009600,-2315335445332926900123183244851883248,0,169524124082766753758686065470137468,41624840699967878626108203827382811,154768768669768350323680458053609⟩ (195320543303065804423304852737737921) (0) ⟨by decide,by decide,by decide,by rw[heq];exact G512Psi73psizx379a0n0R⟩
      norm_num[Line53.total,Line53.offset] at cash73
      linarith only[hpp,u0,b.n1,b.p9,b.p10,b.p15,b.tn,b.r4,band.cc,band.xx,fee,mfee,jn,lm,failure,hpp,rate70_1,rate70_3,i0,i1,band.mn,crs3,mv.un,mv.sn,mv.ht,mv.ha,b.n0,b.n3,no7,cash73,cap73]
    ·have qfine512:=band.fine512 (by omega)

     have qfine512:=band.fine512 (by omega)
     have extra72a262x0:=duo ⟨36480065633,32301767353,-39999997000,6728575764,25641875379,-32370450744,-5376913569,0,698020635,120,794500052,1182670270,-13894460690,10,1403691385,71441665,0⟩ 1344228392 ⟨by decide,by decide,by decide,by rw[heq];exact pay72PriceProofG25663x262tr1⟩
     norm_num[Line53.total,Line53.offset] at extra72a262x0
     by_contra! nope72
     obtain ⟨no0,no1,no2,no3,no4,no5,no6,no7⟩:=nope72
     have w73:=drop72.1.2
     change 2*w2+10*(P:ℚ)≤28*((x 18-x 19)/2)+5*(x 15-2*x 19-4*((x 18-x 19)/2))+2*max 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) at w73
     rw[max_eq_right cut] at w73
     have freshOffer73x2:=duo ⟨27170998771,30000003000,-29999997000,2875954654,27124061346,-30000000000,-3277350602,0,1186085496,30000005000,1192335637,1774882019,-15033728553,100,1592261319,1249553792,0⟩ 819337984 ⟨by decide,by decide,by decide,by rw[heq];exact pay72PriceProofG25663x259⟩
     norm_num[Line53.total,Line53.offset] at freshOffer73x2
     obtain ⟨mode73,J73,⟨cap73,_⟩,tab73⟩:=jB72
     cases mode73 <;> simp only[JFee72] at cap73
     ·have cash73:=tab73 ⟨394833052804360029651689097216,394833052804360029651689097216,-538941160509266080580027356160,84929358016727169092071938040,308131106409259861213709330440,-393060464425987030305781268480,-62723926444924880528081978376,0,14536358492573077281099002985,22188507416060522189134748672,9589078430690866410082779136,-117460410634816291278431859200,-171968182360293047748544261736,0,17007474770887695500600974352,0,1404066517028283625144921696⟩ (11468782060146369256585729506) (5622248065652374395080423007) ⟨by decide,by decide,by decide,by rw[heq];exact G512Psi73psiex403a0n0R⟩
      norm_num[Line53.total,Line53.offset] at cash73
      linarith only[hpp,u0,ri,b.p9,b.p10,b.p15,b.tn,b.r3,b.r4,band.cc,band.xx,mfee,jn,lm,gn,failure,hpp,i0,qfine512,extra72a262x0,no4,mv.un,b.n0,b.n3,b.p17,fee,no6,cash73,cap73]
     ·have cash73:=tab73 ⟨13216705900070920192,13216705900070920192,-25025195410026618880,3690387290815539688,8822210414197769752,-12512597705013309440,-1874461231053845016,0,296537171689680400,0,290972062260973568,-3473874591571962368,-5580062858459101758,290136225532455874,543313565274687240,193928627267759976,0⟩ (468615307763461254) (6665434488152673) ⟨by decide,by decide,by decide,by rw[heq];exact G512Psi73psidx403a0n0R⟩
      norm_num[Line53.total,Line53.offset] at cash73
      linarith only[hpp,u0,ri,b.p9,b.p10,b.p14,b.p15,b.r4,band.cc,band.xx,jn,lm,failure,hpp,rate70_4,i0,extra72a262x0,no4,mv.un,b.n0,b.n3,gm,i1,w73,freshOffer73x2,boostT,cash73,cap73]
     ·have cash73:=tab73 ⟨5200994122425154944085507023901258240,5200994122425154944085507023901258240,-10108509226925574585243183551449415680,988950844122776266030191171612382736,4065303769340011026591400604112325104,-5054254613462787292621591775724707840,-783139398436300437897103576447594992,0,4630670890665853800246366489703766496,16898118162586118513346225327629696256,120569146191193486130820006187040768,-1507114327389918576635250077338009600,-2315335445332926900123183244851883248,0,169524124082766753758686065470137468,41624840699967878626108203827382811,154768768669768350323680458053609⟩ (195320543303065804423304852737737921) (0) ⟨by decide,by decide,by decide,by rw[heq];exact G512Psi73psizx379a0n0R⟩
      norm_num[Line53.total,Line53.offset] at cash73
      linarith only[hpp,u0,ri,b.p9,b.p10,b.p15,b.tn,b.r3,b.r4,band.cc,band.xx,jn,lm,gn,failure,hpp,rate70_4,i0,qfine512,extra72a262x0,no3,no4,mv.un,b.n3,fee,w73,no6,cash73,cap73]
    ·have qfine512:=band.fine512 (by omega)

     by_contra! none73
     obtain ⟨no0,no1,no2,no3,no4,no5,no6,no7⟩:=none73
     have f73:=drop72.1.1
     rw[max_eq_right cut] at f73
     have w73:=drop72.1.2
     change 2*w2+10*(P:ℚ)≤28*((x 18-x 19)/2)+5*(x 15-2*x 19-4*((x 18-x 19)/2))+2*max 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) at w73
     rw[max_eq_right cut] at w73
     have freshOffer73x9:=duo ⟨15720087338,15720087338,-29999997000,-1313537963,23995711741,-22682173378,-1313538163,0,693533151,120,1098117631,1634626723,-12926947363,10,1290930650,0,276697135⟩ 878825125 ⟨by decide,by decide,by decide,by rw[heq];exact pay71PriceProofG25663x97y0r12⟩
     norm_num[Line53.total,Line53.offset] at freshOffer73x9
     have freshOffer73x13:=duo ⟨36480065633,32301767353,-39999997000,6728575764,25641875379,-32370450744,-5376913569,0,698020635,120,794500052,1182670270,-13894460690,10,1403691385,71441665,0⟩ 1344228392 ⟨by decide,by decide,by decide,by rw[heq];exact pay72PriceProofG25663x262tr1⟩
     norm_num[Line53.total,Line53.offset] at freshOffer73x13
     linarith only[hpp,b.tn,u0,b.n0,b.n3,b.p8,b.p10,b.p11,b.p15,b.sn,b.ha,b.r4,band.cc,band.xx,jn,lm,gn,failure,hpp,i0,qfine512,mv.un,b.p14,f73,w73,freshOffer73x9,freshOffer73x13,no3,no4]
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
     obtain ⟨no0,no1,no2,no3,no4,no5,no6,no7⟩:=no72
     have f73:=drop72.1.1
     rw[max_eq_right cut] at f73
     obtain ⟨mode73,J73,⟨cap73,_⟩,tab73⟩:=jB72
     cases mode73 <;> simp only[JFee72] at cap73
     ·have cash73:=tab73 ⟨1945148785525930519743920128,1945148785525930519743920128,-4274683545412152406372714496,488866521438179927699030496,1774750265561499110545915424,-2263616786999679038244945920,-368434622060549853027155488,0,1973227699079318184479861410,4274683545412152406372714496,54599959901249188697636864,-682499498765614858720460800,-986613849539659092239930705,0,96492476013399295443028743,0,8962735809921695888550647⟩ (65220448085372375591136931) (32164158671133098481009581) ⟨by decide,by decide,by decide,by rw[heq];exact G1024Psi73psiex428a0n0R⟩
      norm_num[Line53.total,Line53.offset] at cash73
      linarith only[hpp,u0,b.p8,b.p9,b.p15,b.r0,b.r3,jn,failure,cut,hpp,i0,i1,i3,extra71x0,minGain,mfeeGain,no3,no4,mv.un,mv.sn,mv.si,b.n0,b.n1,b.n3,gm,f73,boostT,cash73,cap73]
     ·have cash73:=tab73 ⟨26443577954621139968,26443577954621139968,-41688030879039714304,7205135687916216824,17833965222114262536,-25039100910030479360,-3814939807791378952,0,22302713175530368532,41688030879039714304,582367968180641792,-6296826438808934912,-11151356587765184266,544445247684809674,1077068777129468216,372844808731503672,0⟩ (953734951947844738) (1068670682865979) ⟨by decide,by decide,by decide,by rw[heq];exact G1024Psi73psidx428a0n0R⟩
      norm_num[Line53.total,Line53.offset] at cash73
      linarith only[hpp,u0,b.p8,b.p9,b.p15,b.r0,b.r3,jn,failure,cut,hpp,i0,i1,i3,i4,extra71x0,mfeeGain,no3,no4,mv.un,mv.sn,mv.si,b.n0,b.n3,b.p14,ln,gm,boostT,cash73,cap73]
     ·have cash73:=tab73 ⟨152765399040000,140356638760960,-145234332876800,29716005781816,88208161898184,-117924167680000,-18393760243400,0,90599800631443,0,2153724116992,10399800414208,-52847256446202,0,4219240506964,375910196338,131839727744⟩ (4202920877618) (0) ⟨by decide,by decide,by decide,by rw[heq];exact G1024Psi73psizx1207a0n0R⟩
      norm_num[Line53.total,Line53.offset] at cash73
      linarith only[hpp,u0,b.p8,b.p9,b.p15,b.r0,b.r3,jn,lm,failure,hpp,rate70_4,rate70_5,i0,i1,i3,i4,extra71x0,mfeeGain,usepayDrop72x366a0r0,no3,no4,mv.un,ri,b.n0,gm,feeGain,boostT,cash73,cap73]
    ·have qfine512:=band.fine512 (by omega)
     have extra71x0:=duo ⟨28550210993,25272818561,-29999997000,5188437758,19191057578,-24379479336,-4150579741,0,519705433,5000,575060042,858679538,-10359758275,100,1033473666,0,0⟩ 1037644935 ⟨by decide,by decide,by decide,by rw[heq];exact pay71PriceProofG25663x181⟩
     norm_num[Line53.total,Line53.offset] at extra71x0
     have extra71x1:=prices ⟨4814386393,4530750429,-4448158303,1579597192,2014714323,-3594311115,-974329748,0,65587260,2296515264,0,200,-1067524241,10,102286362,0,73153222⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71PriceProofG25663x478gen71s0r19 (by omega)⟩
     norm_num[Line53.total,Line53.offset] at extra71x1

     by_contra! none73
     obtain ⟨no0,no1,no2,no3,no4,no5,no6,no7⟩:=none73
     have w73:=drop72.1.2
     change 2*w2+10*(P:ℚ)≤28*((x 18-x 19)/2)+5*(x 15-2*x 19-4*((x 18-x 19)/2))+2*max 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) at w73
     rw[max_eq_right cut] at w73
     have freshOffer73x0:=duo ⟨1619647147,1213836835,-1739639154,311990426,1066839082,-1378813508,-246957287,0,30936499,5000,28004643,41451442,-570295036,100,56066504,0,26389885⟩ 18087676 ⟨by decide,by decide,by decide,by rw[heq];exact cashG1024x68p55a5a11f93⟩
     norm_num[Line53.total,Line53.offset] at freshOffer73x0
     linarith only[hpp,u0,b.n1,b.p15,b.tn,b.sn,b.ha,b.ixn,b.r3,b.r4,band.cc,band.zn,fee,jn,lm,gn,failure,hpp,i0,qfine512,extra71x0,extra71x1,mv.un,w73,freshOffer73x0,no3,no4]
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
    obtain ⟨no0,no1,no2,no3,no4,no5,no6,no7⟩:=no72
    have cc73:=band.cutAll73 (by omega)
    have f73:=drop72.1.1
    rw[max_eq_right cut] at f73
    rcases band.eleven73 heq with ⟨extra73_0a0c0,extra73_0a0c1,extra73_0a0c2,extra73_0a0c3⟩|⟨extra73_0a1c0,extra73_0a1c1⟩|extra73_0a2
    ·linarith only[hpp,crs3,u0,ri,b.n0,b.n1,b.p8,b.p9,b.p14,b.p15,b.dn,b.r0,b.r3,b.r4,band.xx,p1,jn,lm,failure,hpp,rate70_0,rate70_2,minGain,mfeeGain,cc73,f73,boost0,no6,no7,extra73_0a0c3]
    ·linarith only[hpp,crs3,u0,ri,b.n0,b.n1,b.p8,b.p9,b.p15,b.dn,b.r0,b.r3,b.r4,band.xx,p1,jn,lm,failure,hpp,rate70_0,rate70_2,qfine2048,minGain,mfeeGain,cc73,f73,boost0,no6,no7,extra73_0a1c0]
    ·linarith only[hpp,crs3,u0,ri,b.n0,b.n1,b.p8,b.p9,b.p15,b.dn,b.r0,b.r3,b.r4,band.xx,p1,jn,lm,failure,hpp,rate70_0,rate70_2,qfine2048,minGain,mfeeGain,cc73,f73,boost0,no6,no7,extra73_0a2]

private theorem activeG256y60aux70 {P:ℤ} (hp:256≤P) (lev:Levels53 P) {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ}
 (gate:StableGuard63 x z) (boost0:0≤boost) (boostT:boost≤50*dt) (fit65:Fits60 x z) (low:x 4+x 5≤19000) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<281528000000) (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowI x) (le:lossE x)
 (w:WitG256New70 .aux P db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost):
 PriceG256New70 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
  have b:=mv.base53
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨joint,cr,xr,sr,w2,band,fee,prices,mfee,drop72,jB72,j72,duo⟩:=w
  have pp:256≤(P:ℚ):=by exact_mod_cast hp
  have mn:4*((x 18-x 19)/2)+2*256≤x 15-2*x 19:=by linarith only[pp,band.mn]
  simp only[Fee53] at fee
  have p1:=prices ⟨8044652534,5578096649,-15689365966,3440637817,4404050526,-7844684103,-2137440352,1000,132991214,4998697468,0,960,-2303086640,2120,216744797,303386,160701839⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rG256y60p1 hp⟩
  norm_num[Line53.total,Line53.offset] at p1
  intro j l g jn jt jo ln lm gn gm failureB
  have failure:-341516128000+1100000*x 1+20000*back+3863250*x 4+1413000*x 5-1336750*x 6-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j-8100000*l+12000000*g≤0:=by linarith only[failureB,boost0]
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
    ·have ct233a2:=duo ⟨1786606743,1774196680,-2628563513,549253707,827654683,-1376908285,-71724455,0,15000000020,2007585497,25050605,242496128,-746860921,15000000000,48024493,36830806,5977038⟩ 26031813 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At256x65_1⟩
     norm_num[Line53.total,Line53.offset] at ct233a2
     have extra71x0:=duo ⟨30000003000,3000,-29999997000,3222808854,21304984333,-24527777187,3222800854,0,5541035855,30000005000,1226389359,1806571127,-18764075587,3233841718,1358129850,1105703733,214427438⟩ 538973603 ⟨by decide,by decide,by decide,by rw[heq];exact pay71PriceProofG25663x232⟩
     norm_num[Line53.total,Line53.offset] at extra71x0
     right;right;right;right;left
     linarith only[b.tn,fit65.den,u0,b.n0,b.p9,b.p10,b.p14,b.p15,b.p16,b.dn,b.r0,b.r3,b.r4,b.r6,fee,mfee,p1,jn,lm,gm,failure,hpp,rate70_1,i0,i1,i3,i4,ct233a2,extra71x0]
    ·have ct234a2:=duo ⟨1786606743,1774196680,-2628563513,549253707,827654683,-1376908285,-71724455,0,15000000020,2007585497,25050605,242496128,-746860921,15000000000,48024493,36830806,5977038⟩ 26031813 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At256x65_1⟩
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
    ·have extra72a353x0:=duo ⟨30000003000,3000,-29999997000,3222808854,21304984333,-24527777187,3222800854,0,5541035855,30000005000,1226389359,1806571127,-18764075587,3233841718,1358129850,1105703733,214427438⟩ 538973603 ⟨by decide,by decide,by decide,by rw[heq];exact pay71PriceProofG25663x232⟩
     norm_num[Line53.total,Line53.offset] at extra72a353x0
     right;right;right;right;left
     linarith only[b.tn,fit65.gap,u0,b.n0,b.n1,b.p8,b.p9,b.p10,b.p15,b.p16,b.dn,b.r0,b.r3,b.r6,band.cc,band.xx,fee,mfee,mn,p1,jn,lm,gm,failure,hpp,rate70_1,i0,i2,extra72a353x0]
    ·have ct238a0:=duo ⟨358362232,250819430,-349537901,114112800,172759064,-286855864,-17355980,0,37665050,5000,5835646,14378479,-152724508,23005404,11664559,11847343,1446332⟩ 3834217 ⟨by decide,by decide,by decide,by rw[heq];exact cashG256x68p7a65db1022⟩
     norm_num[Line53.total,Line53.offset] at ct238a0
     by_contra! none73
     obtain ⟨no0,no1,no2,no3,no4,no5,no6,no7⟩:=none73
     have p73G256Solo73x520a0n0:=prices ⟨79515674941994801871283837868912640,79515674941994801871283837868912640,-54423927540246513541614511062410240,-2802745472224895875272806966153520,43219162107901525586533361289712432,-40416416635676629711260554323558912,-2802745472224895875272806966153520,0,2062898417648530480682245377122613,54423927540246513541614511062410240,2208768748388744496424551051914240,3262953832847008915172632235782400,-22783828158509846623802928495818688,0,2130532948169163797836140055241772,1394286742682136834447618897722318,1119870681976308992123945731298294⟩ ⟨by decide,by decide,by decide,by rw[heq];exact G256Solo73x520a0n0⟩
     norm_num[Line53.total,Line53.offset] at p73G256Solo73x520a0n0
     linarith only[hpp,b.p8,b.p9,b.p11,b.p14,b.p15,b.op1,b.sn,b.ht,b.ha,b.hb,band.cc,band.xx,fee,mfee,pp,jn,lm,gn,gm,failure,i0,i2,ct238a0,fit65.range,mv.tn,mv.un,b.p17,no4,p73G256Solo73x520a0n0]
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
    ·have extra71x1:=duo ⟨30000003000,5065773702,-29999997000,-56999867,17589901218,-17532885351,-57007867,0,2651908758,30000005000,1394903185,2038113812,-11160738234,1660168856,542416359,1613552303,0⟩ 276694793 ⟨by decide,by decide,by decide,by rw[heq];exact pay71PriceProofG25663x289⟩
     norm_num[Line53.total,Line53.offset] at extra71x1

     have extra72a419x0:=duo ⟨30000003000,30000003000,3170897401,16907702575,30000008000,-13092305425,-2250475156,0,5688234143,30000005000,1286050621,1894456756,-25935869165,3974721965,2113182254,2960351439,0⟩ 573472789 ⟨by decide,by decide,by decide,by rw[heq];exact pay72PriceProofG25663x419⟩
     norm_num[Line53.total,Line53.offset] at extra72a419x0
     right;right;right;left
     have f73:=drop72.1.1
     rw[max_eq_right cut] at f73
     have w73:=drop72.1.2
     change 2*w2+10*(P:ℚ)≤36*((x 18-x 19)/2)+5*(x 15-2*x 19-4*((x 18-x 19)/2)) at w73
     have p73G256Pay73auxx589a0n1M:=duo ⟨1274143165875716241897211328318789488698981726208,1274143165875716241897211328318789488698981726208,-4265196694009186284983336380302011823406233903104,656428261200798310581081821796721962334426317840,1476170085803794831910586368354283949368690633712,-2132598347004593142491668190151005911703116951552,-6423320897115200384140037985431215980367356912,0,297988373568568793144666034815220549097436543261,5269161013738823471952116864054944071459153255936,73487338245333981576322316518442636669416163840,132277208841601166837380169733196746004949094912,-1297500257561420015493455576377118000612155757080,201333377192061601663721145148560655875524220986,100134730036994817465331099099059557805747547540,141174735077675552266931344473663668688930731482,2471924035835413150601515722017928824769133466⟩ (30079321057193024698394900337448493593296744752) ⟨by decide,by decide,by decide,by rw[heq];exact G256Pay73auxx589a0n1M⟩
     norm_num[Line53.total,Line53.offset] at p73G256Pay73auxx589a0n1M
     have freshOffer73x26:=duo ⟨30000003000,3000,-29999997000,3222808854,21304984333,-24527777187,3222800854,0,5541035855,30000005000,1226389359,1806571127,-18764075587,3233841718,1358129850,1105703733,214427438⟩ 538973603 ⟨by decide,by decide,by decide,by rw[heq];exact pay71PriceProofG25663x232⟩
     norm_num[Line53.total,Line53.offset] at freshOffer73x26
     linarith only[hpp,u0,b.n0,b.p9,b.p10,b.p15,b.dn,b.r3,b.r4,mn,jn,lm,gm,failure,hpp,rate70_0,i0,i1,i3,i4,extra72a419x0,b.n3,f73,w73,freshOffer73x26,p73G256Pay73auxx589a0n1M]
    ·have extra72a420x0:=duo ⟨30000003000,30000003000,3170897401,16907702575,30000008000,-13092305425,-2250475156,0,5688234143,30000005000,1286050621,1894456756,-25935869165,3974721965,2113182254,2960351439,0⟩ 573472789 ⟨by decide,by decide,by decide,by rw[heq];exact pay72PriceProofG25663x419⟩
     norm_num[Line53.total,Line53.offset] at extra72a420x0
     have extra72a420x1:=duo ⟨30000003000,30000003000,30000003000,4697176312,30000008000,-25302831688,4697168312,0,7901960887,30000005000,1734858916,2555585897,-26764775334,4569934949,1979813909,1709652289,254636856⟩ 761655808 ⟨by decide,by decide,by decide,by rw[heq];exact pay71PriceProofG25663x225⟩
     norm_num[Line53.total,Line53.offset] at extra72a420x1
     have extra72a420x2:=duo ⟨30000003000,5065773702,-29999997000,-56999867,17589901218,-17532885351,-57007867,0,2651908758,30000005000,1394903185,2038113812,-11160738234,1660168856,542416359,1613552303,0⟩ 276694793 ⟨by decide,by decide,by decide,by rw[heq];exact pay71PriceProofG25663x289⟩
     norm_num[Line53.total,Line53.offset] at extra72a420x2
     right;right;right;left
     linarith only[b.tn,u0,b.n0,b.n1,b.p9,b.p10,b.p15,b.dn,b.r3,b.r4,band.xx,fee,mfee,jn,lm,gm,failure,hpp,rate70_0,i0,i1,i2,i3,extra72a420x0,extra72a420x1,extra72a420x2]
    ·right;right;right;left
     have f73:=drop72.1.1
     rw[max_eq_right cut] at f73
     have w73:=drop72.1.2
     change 2*w2+10*(P:ℚ)≤36*((x 18-x 19)/2)+5*(x 15-2*x 19-4*((x 18-x 19)/2)) at w73
     have p73G256Pay73auxx589a0n1M:=duo ⟨1274143165875716241897211328318789488698981726208,1274143165875716241897211328318789488698981726208,-4265196694009186284983336380302011823406233903104,656428261200798310581081821796721962334426317840,1476170085803794831910586368354283949368690633712,-2132598347004593142491668190151005911703116951552,-6423320897115200384140037985431215980367356912,0,297988373568568793144666034815220549097436543261,5269161013738823471952116864054944071459153255936,73487338245333981576322316518442636669416163840,132277208841601166837380169733196746004949094912,-1297500257561420015493455576377118000612155757080,201333377192061601663721145148560655875524220986,100134730036994817465331099099059557805747547540,141174735077675552266931344473663668688930731482,2471924035835413150601515722017928824769133466⟩ (30079321057193024698394900337448493593296744752) ⟨by decide,by decide,by decide,by rw[heq];exact G256Pay73auxx589a0n1M⟩
     norm_num[Line53.total,Line53.offset] at p73G256Pay73auxx589a0n1M
     have freshOffer73x24:=duo ⟨30000003000,30000003000,3170897401,16907702575,30000008000,-13092305425,-2250475156,0,5688234143,30000005000,1286050621,1894456756,-25935869165,3974721965,2113182254,2960351439,0⟩ 573472789 ⟨by decide,by decide,by decide,by rw[heq];exact pay72PriceProofG25663x419⟩
     norm_num[Line53.total,Line53.offset] at freshOffer73x24
     linarith only[hpp,b.hz,u0,b.n0,b.n3,b.p9,b.p10,b.p15,b.r3,b.r4,band.cc,band.xx,mn,jn,lm,gm,failure,hpp,rate70_1,rate70_2,i0,i1,mv.un,f73,w73,freshOffer73x24,p73G256Pay73auxx589a0n1M]
    ·right;right;right;left
     have f73:=drop72.1.1
     rw[max_eq_right cut] at f73
     have w73:=drop72.1.2
     change 2*w2+10*(P:ℚ)≤36*((x 18-x 19)/2)+5*(x 15-2*x 19-4*((x 18-x 19)/2)) at w73
     have p73G256Pay73auxx589a0n1M:=duo ⟨1274143165875716241897211328318789488698981726208,1274143165875716241897211328318789488698981726208,-4265196694009186284983336380302011823406233903104,656428261200798310581081821796721962334426317840,1476170085803794831910586368354283949368690633712,-2132598347004593142491668190151005911703116951552,-6423320897115200384140037985431215980367356912,0,297988373568568793144666034815220549097436543261,5269161013738823471952116864054944071459153255936,73487338245333981576322316518442636669416163840,132277208841601166837380169733196746004949094912,-1297500257561420015493455576377118000612155757080,201333377192061601663721145148560655875524220986,100134730036994817465331099099059557805747547540,141174735077675552266931344473663668688930731482,2471924035835413150601515722017928824769133466⟩ (30079321057193024698394900337448493593296744752) ⟨by decide,by decide,by decide,by rw[heq];exact G256Pay73auxx589a0n1M⟩
     norm_num[Line53.total,Line53.offset] at p73G256Pay73auxx589a0n1M
     have freshOffer73x24:=duo ⟨30000003000,30000003000,3170897401,16907702575,30000008000,-13092305425,-2250475156,0,5688234143,30000005000,1286050621,1894456756,-25935869165,3974721965,2113182254,2960351439,0⟩ 573472789 ⟨by decide,by decide,by decide,by rw[heq];exact pay72PriceProofG25663x419⟩
     norm_num[Line53.total,Line53.offset] at freshOffer73x24
     linarith only[hpp,b.hz,u0,b.n0,b.n3,b.p9,b.p10,b.p15,b.r3,b.r4,band.cc,band.xx,mn,jn,lm,gm,failure,hpp,rate70_1,rate70_2,i0,i2,mv.un,f73,w73,freshOffer73x24,p73G256Pay73auxx589a0n1M]
    ·have extra72a433x0:=duo ⟨30000003000,30000003000,3170897401,16907702575,30000008000,-13092305425,-2250475156,0,5688234143,30000005000,1286050621,1894456756,-25935869165,3974721965,2113182254,2960351439,0⟩ 573472789 ⟨by decide,by decide,by decide,by rw[heq];exact pay72PriceProofG25663x419⟩
     norm_num[Line53.total,Line53.offset] at extra72a433x0
     right;right;right;left
     have cc73:=band.cutAll73 (by omega)
     have f73:=drop72.1.1
     rw[max_eq_right cut] at f73
     have w73:=drop72.1.2
     change 2*w2+10*(P:ℚ)≤36*((x 18-x 19)/2)+5*(x 15-2*x 19-4*((x 18-x 19)/2)) at w73
     have p73G256Pay73auxx589a0n1M:=duo ⟨1274143165875716241897211328318789488698981726208,1274143165875716241897211328318789488698981726208,-4265196694009186284983336380302011823406233903104,656428261200798310581081821796721962334426317840,1476170085803794831910586368354283949368690633712,-2132598347004593142491668190151005911703116951552,-6423320897115200384140037985431215980367356912,0,297988373568568793144666034815220549097436543261,5269161013738823471952116864054944071459153255936,73487338245333981576322316518442636669416163840,132277208841601166837380169733196746004949094912,-1297500257561420015493455576377118000612155757080,201333377192061601663721145148560655875524220986,100134730036994817465331099099059557805747547540,141174735077675552266931344473663668688930731482,2471924035835413150601515722017928824769133466⟩ (30079321057193024698394900337448493593296744752) ⟨by decide,by decide,by decide,by rw[heq];exact G256Pay73auxx589a0n1M⟩
     norm_num[Line53.total,Line53.offset] at p73G256Pay73auxx589a0n1M
     linarith only[hpp,b.tn,u0,b.n0,b.p9,b.p10,b.p15,b.dn,b.r4,band.cc,band.xx,pp,jn,lm,gm,failure,rate70_1,rate70_3,i0,i2,extra72a433x0,b.n3,cc73,f73,w73,p73G256Pay73auxx589a0n1M]
    ·by_contra! none73
     obtain ⟨no0,no1,no2,no3,no4,no5,no6,no7⟩:=none73
     have f73:=drop72.1.1
     rw[max_eq_right cut] at f73
     have w73:=drop72.1.2
     change 2*w2+10*(P:ℚ)≤36*((x 18-x 19)/2)+5*(x 15-2*x 19-4*((x 18-x 19)/2)) at w73
     have freshOffer73x23:=duo ⟨30000003000,5065773702,-29999997000,-56999867,17589901218,-17532885351,-57007867,0,2651908758,30000005000,1394903185,2038113812,-11160738234,1660168856,542416359,1613552303,0⟩ 276694793 ⟨by decide,by decide,by decide,by rw[heq];exact pay71PriceProofG25663x289⟩
     norm_num[Line53.total,Line53.offset] at freshOffer73x23
     linarith only[hpp,b.n1,b.p9,b.p10,b.p15,b.sn,b.hb,b.r4,band.cc,band.xx,u0,pp,mn,jn,lm,gm,failure,cut,i0,i2,rate70_3,mv.tn,mv.un,b.n3,f73,w73,freshOffer73x23,no3]
    ·have qfine256:=band.fine256 (by omega)
     right;left
     linarith only[b.tn,u0,b.n0,b.n1,b.p8,b.p11,b.p15,b.op1,b.dn,b.sn,b.ht,b.ha,b.ixn,b.r3,band.cc,band.xx,fee,mfee,mn,p1,jn,lm,gm,failure,cut,hpp,rate70_3,i0,qfine256]
   ·have hpp:(P:ℚ)=512:=by exact_mod_cast heq
    have fine:=band.fine (by omega)
    have fine256:=band.fine256 (by omega)
    have big:512≤P:=by omega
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
    obtain ⟨no0,no1,no2,no3,no4,no5,no6,no7⟩:=no72
    have cases72:(x 15-2*x 19=1024∧joint≤1∧(x 18-x 19)/2=0∧cr≤0∧xr≤0)∨2048≤x 15-2*x 19:=by
     rcases band.p512 heq with a|⟨a,_⟩|⟨a,_⟩|⟨a,_⟩|a
     ·exact .inl a
     ·right;linarith only[a]
     ·right;linarith only[a]
     ·right;linarith only[a]
     ·right;linarith only[a]
    rcases cases72 with ⟨ar0,ar1,ar2,ar3,ar4⟩|ar0
    ·linarith only[u0,ri,b.n3,b.p9,b.p10,b.p15,b.dn,b.tn,b.r3,b.r4,jn,lm,gn,failure,hpp,minGain,feeGain,mfeeGain,ar0,ar1,ar3,ar4,usepayDrop72x566b0r2,usepayDrop72x566b1r1,no3,no4]
    ·by_contra! none73
     obtain ⟨no0,no1,no2,no3,no4,no5,no6,no7⟩:=none73
     have cc73:=band.cutAll73 (by omega)
     rcases band.p512 heq with ⟨extra73_0a0c0,extra73_0a0c1,extra73_0a0c2,extra73_0a0c3,extra73_0a0c4⟩|⟨extra73_0a1c0,extra73_0a1c1,extra73_0a1c2,extra73_0a1c3⟩|⟨extra73_0a2c0,extra73_0a2c1⟩|⟨extra73_0a3c0,extra73_0a3c1,extra73_0a3c2⟩|extra73_0a4
     ·linarith only[hpp,ar0,extra73_0a0c0]
     ·linarith only[hpp,u0,b.p9,b.p10,b.p15,b.dn,b.r3,b.r4,band.xx,jn,lm,gn,failure,hpp,feeGain,mfeeGain,usepayDrop72x566b1r1,no4,ri,b.n3,usepayDrop72x566b0r2,cc73,boost0,no6,no7,extra73_0a1c0,extra73_0a1c1,extra73_0a1c2]
     ·linarith only[hpp,u0,b.n1,b.p9,b.p10,b.p15,b.dn,b.tn,b.r3,b.r4,band.xx,jn,lm,gn,failure,hpp,extra71x0,extra71x1,minGain,qfine512,feeGain,mfeeGain,usepayDrop72x566b1r1,no3,no4,cc73,extra73_0a2c0]
     ·linarith only[hpp,u0,b.n1,b.p9,b.p10,b.p15,b.tn,b.r3,b.r4,band.xx,jn,lm,failure,hpp,extra71x0,extra71x1,minGain,qfine512,feeGain,mfeeGain,usepayDrop72x566b1r1,no3,no4,mv.un,b.n3,cc73,extra73_0a3c0]
     ·linarith only[hpp,u0,b.n1,b.p9,b.p10,b.p15,b.tn,b.r3,b.r4,band.xx,jn,lm,failure,hpp,extra71x0,extra71x1,minGain,qfine512,feeGain,mfeeGain,usepayDrop72x566b1r1,no3,no4,mv.un,b.n3,cc73,extra73_0a4]
   ·have hpp:(P:ℚ)=1024:=by exact_mod_cast heq
    have fine:=band.fine (by omega)
    have fine256:=band.fine256 (by omega)
    have sup:1024≤P:=by omega
    have big:512≤P:=by omega
    have rate70_0:=duo ⟨1776834566,1777495741,-2758876506,555809358,823650895,-1379453233,-81183782,0,232966481,10,25096925,167529811,-735571952,132540264,51578149,45684619,6765315⟩ 22088377 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At1024x65_7⟩
    norm_num[Line53.total,Line53.offset] at rate70_0
    have qfine512:=band.fine512 (by omega)
    right;right;right;right;left
    have cc73:=band.cutAll73 (by omega)
    have p73G1024Pay73auxx668a0n1M:=duo ⟨11345852942002396697302025785083904,7032060545561001744913655040103424,-11498592923003440257242857388360704,3183593467695078592076317240282480,6594029999350651833112608220957328,-9777623467045730425188925461239808,-105605463219297512090715010682512,0,17833074149581124610016717050437706,-71433899282840217907056640,299457717765728556337247263119360,447147467675479896865442168179200,-5808350800473412938374804344456575,888198827067544653508296506682154,463602114942103367450702487840490,619278437858085287103533266842680,8800456458839780721563216007820⟩ (134460194604729683202381619919737) ⟨by decide,by decide,by decide,by rw[heq];exact G1024Pay73auxx668a0n1M⟩
    norm_num[Line53.total,Line53.offset] at p73G1024Pay73auxx668a0n1M
    linarith only[hpp,b.tn,u0,ri,b.n1,b.n3,b.p9,b.p10,b.p14,b.p15,b.r3,b.r4,band.xx,fee,mfee,jn,lm,gm,failure,hpp,rate70_0,band.mn,crs3,mv.un,p1,cc73,p73G1024Pay73auxx668a0n1M]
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
    have cc73:=band.cutAll73 (by omega)
    linarith only[hpp,crs3,u0,b.n0,b.n3,b.p8,b.p9,b.p14,b.p15,b.dn,b.r0,b.r3,b.r4,band.xx,fee,mfee,p1,jn,lm,gn,failure,hpp,fine2048,mixploc3,band.mn,extra72a474x0,extra72a474x1,cc73]

private theorem activeG256y60skip70 {P:ℤ} (hp:256≤P) (lev:Levels53 P) {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ}
 (gate:StableGuard63 x z) (boost0:0≤boost) (boostT:boost≤50*dt) (fit65:Fits60 x z) (low:x 4+x 5≤19000) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<281528000000) (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowI x) (le:lossE x)
 (w:WitG256New70 .skip P db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost):
 PriceG256New70 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
  have b:=mv.base53
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨joint,cr,xr,sr,w2,band,fee,prices,mfee,drop72,jB72,j72,duo⟩:=w
  have pp:256≤(P:ℚ):=by exact_mod_cast hp
  have mn:4*((x 18-x 19)/2)+2*256≤x 15-2*x 19:=by linarith only[pp,band.mn]
  simp only[Fee53] at fee
  have p1:=prices ⟨8044652534,5578096649,-15689365966,3440637817,4404050526,-7844684103,-2137440352,1000,132991214,4998697468,0,960,-2303086640,2120,216744797,303386,160701839⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rG256y60p1 hp⟩
  norm_num[Line53.total,Line53.offset] at p1
  intro j l g jn jt jo ln lm gn gm failureB
  have failure:-341516128000+1100000*x 1+20000*back+3863250*x 4+1413000*x 5-1336750*x 6-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j-8100000*l+12000000*g≤0:=by linarith only[failureB,boost0]
  simp only[MixFee62] at mfee
  rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  ·rw[max_eq_left cut] at fee
   have levels:P=256∨P=512∨P=1024∨P=2048:=by unfold Levels53 at lev;omega
   rcases levels with heq|heq|heq|heq
   ·have hpp:(P:ℚ)=256:=by exact_mod_cast heq
    have fine:=band.fine (by omega)
    have fine256:=band.fine256 (by omega)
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
    ·by_contra! none73
     obtain ⟨no0,no1,no2,no3,no4,no5,no6,no7⟩:=none73
     have cc73:=band.cutAll73 (by omega)
     have f73:=drop72.1.1
     rw[max_eq_left cut] at f73
     have p73G256Solo73x520a0n0:=prices ⟨79515674941994801871283837868912640,79515674941994801871283837868912640,-54423927540246513541614511062410240,-2802745472224895875272806966153520,43219162107901525586533361289712432,-40416416635676629711260554323558912,-2802745472224895875272806966153520,0,2062898417648530480682245377122613,54423927540246513541614511062410240,2208768748388744496424551051914240,3262953832847008915172632235782400,-22783828158509846623802928495818688,0,2130532948169163797836140055241772,1394286742682136834447618897722318,1119870681976308992123945731298294⟩ ⟨by decide,by decide,by decide,by rw[heq];exact G256Solo73x520a0n0⟩
     norm_num[Line53.total,Line53.offset] at p73G256Solo73x520a0n0
     linarith only[hpp,b.n3,b.p11,b.p15,b.p16,b.p17,b.sn,b.ha,b.hb,b.ixn,b.r6,band.xx,pp,u0,jn,lm,gn,gm,failure,rate70_3,i0,i2,mv.tn,b.n1,band.mn,cc73,f73,no3,p73G256Solo73x520a0n0]
    ·right;left
     linarith only[b.tn,fit65.den,u0,b.n0,b.n1,b.n3,b.p8,b.p10,b.p11,b.p15,b.p16,b.dn,b.sn,b.ha,b.ixn,b.r6,band.cc,band.xx,fee,p1,jn,lm,gm,failure,hpp,rate70_3,i0,i2,band.mn]
    ·by_contra! nope71
     obtain ⟨no0,no1,no2,no3,no4,no5,no6,no7⟩:=nope71
     linarith only[b.tn,u0,b.n0,b.n1,b.n3,b.p9,b.p10,b.p15,b.p16,b.dn,b.r0,b.r3,b.r4,b.r6,band.cc,band.xx,fee,pp,mn,jn,lm,gm,failure,fine256,rate70_3,i0,no1,no3]
   ·have hpp:(P:ℚ)=512:=by exact_mod_cast heq
    have fine:=band.fine (by omega)
    have fine256:=band.fine256 (by omega)
    have big:512≤P:=by omega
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
    ·by_contra! none73
     obtain ⟨no0,no1,no2,no3,no4,no5,no6,no7⟩:=none73
     have cc73:=band.cutAll73 (by omega)
     have f73:=drop72.1.1
     rw[max_eq_left cut] at f73
     linarith only[hpp,b.n0,b.n3,b.p9,b.p10,b.p11,b.p15,b.p16,b.sn,b.ha,fit65.den,band.xx,u0,p1,jn,lm,gn,gm,failure,hpp,fine256,i0,band.mn,rate70_2,b.n1,b.p8,b.r6,cc73,f73,no3]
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
    ·by_contra! none73
     obtain ⟨no0,no1,no2,no3,no4,no5,no6,no7⟩:=none73
     have f73:=drop72.1.1
     rw[max_eq_right cut] at f73
     have p73G256Solo73x520a0n0:=prices ⟨79515674941994801871283837868912640,79515674941994801871283837868912640,-54423927540246513541614511062410240,-2802745472224895875272806966153520,43219162107901525586533361289712432,-40416416635676629711260554323558912,-2802745472224895875272806966153520,0,2062898417648530480682245377122613,54423927540246513541614511062410240,2208768748388744496424551051914240,3262953832847008915172632235782400,-22783828158509846623802928495818688,0,2130532948169163797836140055241772,1394286742682136834447618897722318,1119870681976308992123945731298294⟩ ⟨by decide,by decide,by decide,by rw[heq];exact G256Solo73x520a0n0⟩
     norm_num[Line53.total,Line53.offset] at p73G256Solo73x520a0n0
     linarith only[hpp,b.n0,b.n3,b.p9,b.p15,b.sn,b.hb,b.ixn,b.r4,band.cc,band.xx,pp,u0,mn,jn,gn,gm,failure,cut,rate70_2,rate70_3,i0,i2,mv.tn,f73,no3,p73G256Solo73x520a0n0]
    ·right;left
     linarith only[b.tn,fit65.den,u0,b.n0,b.n1,b.n3,b.p8,b.p10,b.p11,b.p15,b.dn,b.sn,b.ha,b.r4,band.cc,band.xx,fee,p1,jn,lm,gm,failure,cut,hpp,rate70_3,i0,i2,band.mn]
    ·by_contra! nope71
     obtain ⟨no0,no1,no2,no3,no4,no5,no6,no7⟩:=nope71
     linarith only[b.tn,u0,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p15,b.p16,b.dn,b.r0,b.r4,b.r6,band.cc,band.xx,fee,pp,mn,jn,lm,gm,failure,fine256,rate70_3,i0,no1,no3]
   ·have hpp:(P:ℚ)=512:=by exact_mod_cast heq
    have fine:=band.fine (by omega)
    have fine256:=band.fine256 (by omega)
    have big:512≤P:=by omega
    have rate70_1:=duo ⟨1791594112,1772573279,-1664926590,345922992,1029705196,-1375621168,-431475292,0,131029922,1628822535,25027251,168021180,-386212303,10000,0,52610867,25376411⟩ 0 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At512x65_9⟩
    norm_num[Line53.total,Line53.offset] at rate70_1
    have rate70_2:=duo ⟨12000003000,3000,-11999997000,834826163,10839899882,-11674710046,-2677505692,0,1069097722,5000,408855821,951548378,-4483330195,100,140920659,352557883,318759991⟩ 0 ⟨by decide,by decide,by decide,by exact anyG70s6h512 (by omega)⟩
    norm_num[Line53.total,Line53.offset] at rate70_2
    rcases band.p512 heq with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1⟩|⟨i0,i1,i2⟩|i0
    ·by_contra! nope71
     obtain ⟨no0,no1,no2,no3,no4,no5,no6,no7⟩:=nope71
     linarith only[b.tn,crs3,u0,b.n0,b.n1,b.p8,b.p9,b.p10,b.p13,b.p15,b.dn,b.r0,b.r4,fee,p1,jn,lm,gm,failure,hpp,rate70_1,rate70_2,i0,i1,i3,i4,band.mn,no3,no4]
    ·by_contra! nope72
     obtain ⟨no0,no1,no2,no3,no4,no5,no6,no7⟩:=nope72
     linarith only[b.tn,crs3,u0,b.n0,b.n1,b.p8,b.p9,b.p10,b.p15,b.dn,b.r0,b.r3,band.xx,fee,p1,jn,lm,gm,failure,hpp,rate70_1,rate70_2,i0,i1,i2,i3,no3,no4]
    ·right;left
     linarith only[b.tn,fit65.den,u0,b.n0,b.n3,b.p8,b.p10,b.p11,b.p15,b.dn,b.sn,b.ha,b.r4,band.cc,band.xx,fee,p1,jn,lm,gm,failure,cut,hpp,rate70_1,rate70_2,i0,i1,band.mn]
    ·right;left
     linarith only[b.tn,fit65.den,u0,b.n0,b.n3,b.p15,b.dn,b.sn,b.ha,b.ixn,b.r3,b.r4,band.cc,band.xx,fee,p1,jn,lm,gm,failure,cut,hpp,rate70_1,rate70_2,i0,i1,i2]
    ·right;left
     have cc73:=band.cutAll73 (by omega)
     have f73:=drop72.1.1
     rw[max_eq_right cut] at f73
     have p73G512Pay73Mainx202a0n0:=prices ⟨767061116796159753166884978858762376192,767061116796159753166884978858762376192,-5074422012891973206351012654388183629824,-72493064473079804611273789548431530256,2609704070919066407786780116742523345168,-2537211006445986603175506327194091814912,-162183637296003175207287000156858833168,0,95779944919382529220560647667468680677,-15959112464788040669449856064092603247104,122376021681153161628974655829283225600,182165449416802277739130844820161601536,-1390179875820469027086367707110522337463,0,145431345038978479748049061434757942592,88192232681353571641913000534601265793,63894215461475948344550189988096403937⟩ ⟨by decide,by decide,by decide,by rw[heq];exact G512Pay73Mainx202a0n0⟩
     norm_num[Line53.total,Line53.offset] at p73G512Pay73Mainx202a0n0
     linarith only[hpp,b.n0,b.n3,b.p10,b.p15,b.sn,b.ha,b.hm,b.ixn,fit65.den,band.xx,u0,p1,jn,lm,gn,gm,failure,cut,hpp,rate70_1,i0,band.mn,rate70_2,cc73,f73,p73G512Pay73Mainx202a0n0]
   ·have hpp:(P:ℚ)=1024:=by exact_mod_cast heq
    have fine:=band.fine (by omega)
    have fine256:=band.fine256 (by omega)
    have sup:1024≤P:=by omega
    have big:512≤P:=by omega
    have qfine512:=band.fine512 (by omega)
    have extra71x0:=duo ⟨12000003000,3000,-11999997000,834826163,10839899882,-11674710046,-2677505692,0,1069097722,5000,408855821,951548378,-4483330195,100,140920659,352557883,318759991⟩ 0 ⟨by decide,by decide,by decide,by exact anyG70s6h512 (by omega)⟩
    norm_num[Line53.total,Line53.offset] at extra71x0
    have extra71x1:=duo ⟨1788226195,1773696515,-1665989212,342762827,1033739784,-1376495590,-429171883,0,127783123,10,25043150,168217142,-387552968,10000,0,54315033,24957319⟩ 0 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At1024x65_8⟩
    norm_num[Line53.total,Line53.offset] at extra71x1
    have extra71x2:=prices ⟨8044652534,5578096649,-15689365966,3440637817,4404050526,-7844684103,-2137440352,1000,132991214,4998697468,0,960,-2303086640,2120,216744797,303386,160701839⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rG256y60p1 (by omega)⟩
    norm_num[Line53.total,Line53.offset] at extra71x2

    by_contra! none73
    obtain ⟨no0,no1,no2,no3,no4,no5,no6,no7⟩:=none73
    have f73:=drop72.1.1
    rw[max_eq_right cut] at f73
    linarith only[hpp,u0,b.n0,b.p9,b.p14,b.p15,b.ixn,b.r3,b.r4,band.cc,band.xx,jn,lm,gm,failure,hpp,band.mn,qfine512,extra71x0,extra71x1,extra71x2,fit65.high,crs3,mv.un,b.n1,f73,no4]
   ·have hpp:(P:ℚ)=2048:=by exact_mod_cast heq
    have fine:=band.fine (by omega)
    have fine256:=band.fine256 (by omega)
    have fine2048:=band.fine2048 (by omega)
    have sup:1024≤P:=by omega
    have big:512≤P:=by omega
    have mixploc2:=duo ⟨1860595789,1825630537,-1715168114,354225594,1062742390,-1416951984,-442254398,0,132817855,1073355697,25779071,38636137,-398696460,2862076534,114586,55022373,25964111⟩ 0 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At2048x65_2⟩
    norm_num[Line53.total,Line53.offset] at mixploc2
    left
    have cc73:=band.cutAll73 (by omega)
    have f73:=drop72.1.1
    rw[max_eq_right cut] at f73
    linarith only[crs3,u0,le,p1,jn,jo,ln,lm,gm,failure,cut,hpp,fine2048,mixploc2,b.p8,b.p10,b.p11,b.p15,b.un,b.sn,b.ht,b.ha,b.hb,band.xx,cc73,band.mn,f73]

theorem activeG256y60 {P:ℤ} (hp:256≤P) (lev:Levels53 P) {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ}
 (gate:StableGuard63 x z) (boost0:0≤boost) (boostT:boost≤50*dt) (fit65:Fits60 x z) (low:x 4+x 5≤19000) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<281528000000) (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowI x) (le:lossE x)
 (w:MixWitness62 P db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost):
 Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
  have firstLine70:PriceG256New70 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
   obtain ⟨choice,hc⟩ : ∃ sel,WitG256New70 sel P db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost := by
    obtain ⟨sel,j,c,xr,sr,W,band,fee,prices,mfee,drop72,jB72,j72,duo⟩:=w
    exact ⟨sel,j,c,xr,sr,W,band,fee,prices,mfee,drop72,jB72,j72,duo⟩
   cases choice with
   | psi => exact activeG256y60psi70 hp lev gate boost0 boostT fit65 low crs3 mv u0 ri le hc
   | aux => exact activeG256y60aux70 hp lev gate boost0 boostT fit65 low crs3 mv u0 ri le hc
   | skip => exact activeG256y60skip70 hp lev gate boost0 boostT fit65 low crs3 mv u0 ri le hc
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
    linarith only[b.tn,crs3,b.p9,b.p15,b.p16,b.un,b.sn,b.ht,b.ha,b.r0,b.r3,b.r4,band.cc,band.xx,fee,pp,mn,p1,spare25670,extra71x0,mv.core.plain53.r0,fit65.low,fit65.variation,b.n0]
   ·rw[max_eq_right cut] at fee
    have qfine256:=band.fine256 (by omega)
    have extra71x0:=prices ⟨5062281047,4530750429,-4448158303,1579597192,2014714323,-3594311115,-974329748,0,65587260,2296515264,0,200,-1067524241,10,102286362,0,73153222⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71PriceProofG25663x478gen71s0r18 (by omega)⟩
    norm_num[Line53.total,Line53.offset] at extra71x0
    linarith only[b.tn,crs3,b.n1,b.p9,b.p15,b.dn,b.un,b.ht,b.r3,b.r4,band.cc,band.xx,fee,pp,mn,p1,spare25670,cut,extra71x0,fit65.spread,b.n0]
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
        have extra71x0:=prices ⟨5062281047,4530750429,-4448158303,1579597192,2014714323,-3594311115,-974329748,0,65587260,2296515264,0,200,-1067524241,10,102286362,0,73153222⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71PriceProofG25663x478gen71s0r17 (by omega)⟩
        norm_num[Line53.total,Line53.offset] at extra71x0
        have extra72a717x0:=duo ⟨28115209978,26841331826,-29999997000,5148042627,19327786522,-24475813149,-4328251586,0,710338232,30000005000,545394527,802532916,-10317850084,100,1000167895,0,472781020⟩ 343692553 ⟨by decide,by decide,by decide,by rw[heq];exact pay72PriceProofG25663x100⟩
        norm_num[Line53.total,Line53.offset] at extra72a717x0
        have extra72a717x1:=duo ⟨30000003000,30000003000,-29999997000,5415308308,19436078311,-24851370619,-4303867928,0,566291066,5000,581792947,2285275428,-10465281951,100,1055723594,0,23712042⟩ 1004830867 ⟨by decide,by decide,by decide,by rw[heq];exact pay72PriceProofG25663x236⟩
        norm_num[Line53.total,Line53.offset] at extra72a717x1
        left
        have cc73:=band.cutAll73 (by omega)
        have f73:=drop72.1.1
        rw[max_eq_left cut] at f73
        have w73:=drop72.1.2
        change 2*w2+10*(P:ℚ)≤28*((x 18-x 19)/2)+5*(x 15-2*x 19-4*((x 18-x 19)/2))+2*max 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) at w73
        rw[max_eq_left cut] at w73
        have p73G256Solo73x125a0n0:=prices ⟨615407334101410982655693035520,615407334101410982655693035520,-1018536755694036415753963545600,271170907690022412608420184072,467989777792644424963418173944,-739160685482666837571838358016,-177881106282646314142259892216,0,483417301470452965487436526556,1478321370965333675143676716032,5366300649314266319516547072,7987769357312614808935549952,-250858883624396042863132292334,0,23708667917746600846433715252,1005145856438149363665035781,17000974931566132376266924887⟩ ⟨by decide,by decide,by decide,by rw[heq];exact G256Solo73x125a0n0⟩
        norm_num[Line53.total,Line53.offset] at p73G256Solo73x125a0n0
        have freshOffer73x7:=prices ⟨4814386393,4530750429,-4448158303,1579597192,2014714323,-3594311115,-974329748,0,65587260,2296515264,0,200,-1067524241,10,102286362,0,73153222⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71PriceProofG25663x478gen71s0r19 (by omega)⟩
        norm_num[Line53.total,Line53.offset] at freshOffer73x7
        have freshOffer73x8:=prices ⟨17730337,17787734,-16708074,3629808,10175181,-13804390,-2802598,0,386645,50,251154,2211314,-5329808,20,506365,96331,335045⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact pointG256_2_63⟩
        norm_num[Line53.total,Line53.offset] at freshOffer73x8
        have freshOffer73x33:=duo ⟨8658779960,9789476684,-12777894290,2058638848,5660659798,-7719298246,-1524769892,0,197588616,9194488871,140982461,40000000200,-3040205477,10,299493573,0,49435939⟩ 232884655 ⟨by decide,by decide,by decide,by rw[heq];exact payDrop72x994a1r0⟩
        norm_num[Line53.total,Line53.offset] at freshOffer73x33
        rcases band.p256 heq with ⟨extra73_0a0c0,extra73_0a0c1,extra73_0a0c2,extra73_0a0c3,extra73_0a0c4⟩|⟨extra73_0a1c0,extra73_0a1c1,extra73_0a1c2,extra73_0a1c3⟩|⟨extra73_0a2c0,extra73_0a2c1⟩|⟨extra73_0a3c0,extra73_0a3c1,extra73_0a3c2⟩|⟨extra73_0a4c0,extra73_0a4c1,extra73_0a4c2⟩|⟨extra73_0a5c0,extra73_0a5c1,extra73_0a5c2⟩|extra73_0a6
        ·linarith only[hpp,b.n0,b.n1,b.n3,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.dn,b.tn,b.un,b.r6,pp,mn,ix0,hit,extra72a717x0,band.xx,cc73,f73,w73,p73G256Solo73x125a0n0,extra73_0a0c0]
        ·linarith only[hpp,b.n0,b.n1,b.n3,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.dn,b.tn,b.un,b.r6,pp,mn,ix0,hit,extra72a717x0,band.xx,cc73,f73,w73,p73G256Solo73x125a0n0,extra73_0a1c0]
        ·linarith only[hpp,b.n0,b.n1,b.n3,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.dn,b.tn,b.un,b.r6,pp,mn,ix0,hit,extra72a717x0,band.xx,cc73,f73,w73,p73G256Solo73x125a0n0,extra73_0a2c1]
        ·linarith only[hpp,b.n0,b.n1,b.n3,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.dn,b.tn,b.un,b.r6,pp,mn,ix0,hit,extra72a717x0,band.xx,cc73,f73,w73,p73G256Solo73x125a0n0,extra73_0a3c2]
        ·linarith only[hpp,b.n0,b.n1,b.n3,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.dn,b.tn,b.un,b.r6,band.cc,pp,ix0,extra72a717x0,band.mn,f73,w73,freshOffer73x7,extra73_0a4c0,extra73_0a4c2]
        ·linarith only[hpp,b.n0,b.n1,b.n3,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.dn,b.un,b.r6,pp,mn,ix0,extra71x0,extra72a717x0,cc73,f73,w73,freshOffer73x33,extra73_0a5c0,extra73_0a5c2]
        ·linarith only[hpp,b.n0,b.n1,b.n3,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.dn,b.tn,b.un,b.r6,band.cc,pp,ix0,hit,mfee,extra72a717x1,fit65.gap,band.xx,p1,f73,freshOffer73x8,extra73_0a6]
      | aux =>
        simp only[MixFee62] at mfee
        have extra71x1:=duo ⟨30000003000,3000,-29999997000,3222808854,21304984333,-24527777187,3222800854,0,5541035855,30000005000,1226389359,1806571127,-18764075587,3233841718,1358129850,1105703733,214427438⟩ 538973603 ⟨by decide,by decide,by decide,by rw[heq];exact pay71PriceProofG25663x232⟩
        norm_num[Line53.total,Line53.offset] at extra71x1
        have extra71x2:=prices ⟨5062281047,4530750429,-4448158303,1579597192,2014714323,-3594311115,-974329748,0,65587260,2296515264,0,200,-1067524241,10,102286362,0,73153222⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71PriceProofG25663x478gen71s0r18 (by omega)⟩
        norm_num[Line53.total,Line53.offset] at extra71x2
        have extra71x3:=prices ⟨4814386393,4530750429,-4448158303,1579597192,2014714323,-3594311115,-974329748,0,65587260,2296515264,0,200,-1067524241,10,102286362,0,73153222⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71PriceProofG25663x478gen71s0r19 (by omega)⟩
        norm_num[Line53.total,Line53.offset] at extra71x3
        left
        have cc73:=band.cutAll73 (by omega)
        have f73:=drop72.1.1
        rw[max_eq_left cut] at f73
        have freshOffer73x20:=duo ⟨1786530609,1774262010,-1666524191,549333572,827609269,-1376935820,-71822755,0,288792096,2007464843,25051154,242329667,-746770184,156095136,48030165,36859206,5985230⟩ 26014189 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At256x65_6⟩
        norm_num[Line53.total,Line53.offset] at freshOffer73x20
        linarith only[hpp,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.dn,b.tn,band.cc,band.xx,du0,hpp,hit,mfee,extra71x1,extra71x2,extra71x3,fit65.high,cc73,f73,freshOffer73x20]
      | skip =>
        simp only[MixFee62] at mfee
        have ct506a0:=duo ⟨1791803465,1772503458,-1664860536,354516375,1021057458,-1375566813,-426599404,0,131206233,2751133676,25026263,166320062,-392746786,10000,1525607,45917918,27655400⟩ 0 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At256x65_4⟩
        norm_num[Line53.total,Line53.offset] at ct506a0
        have ct506a2:=duo ⟨1726137347,1178321251,-1706040105,308905305,1042275835,-1351165141,-411672558,0,124931685,5000,27501945,40816631,-392002642,100,894040,52558944,25639517⟩ 0 ⟨by decide,by decide,by decide,by rw[heq];exact cashG256x68pb9177ed997⟩
        norm_num[Line53.total,Line53.offset] at ct506a2
        left;linarith only[b.n0,b.n1,b.n3,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.dn,b.tn,b.un,b.ixn,b.r6,fit65.den,band.cc,band.xx,fee,pp,mn,p1,hit,ct506a0,ct506a2,b.hz,hpp]
     ·have extra72a740x0:=prices ⟨17730337,17787734,-16708074,3629808,10175181,-13804390,-2802598,0,386645,50,251154,2211314,-5329808,20,506365,96331,335045⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pointG256_2_63⟩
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
       have qfine512:=band.fine512 (by omega)
       have extra72a759x0:=duo ⟨23185061633,40000003000,-39999997000,4274678692,15725321708,-20000000000,-3388694928,0,411555816,120,473576905,704953242,-8504087613,40000000010,855262846,0,0⟩ 847172738 ⟨by decide,by decide,by decide,by rw[heq];exact pay72PriceProofG25663x262tr2⟩
       norm_num[Line53.total,Line53.offset] at extra72a759x0
       left
       have cc73:=band.cutAll73 (by omega)
       have f73:=drop72.1.1
       rw[max_eq_left cut] at f73
       have freshOffer73x9:=duo ⟨15720087338,15720087338,-29999997000,-1313537963,23995711741,-22682173378,-1313538163,0,693533151,120,1098117631,1634626723,-12926947363,10,1290930650,0,276697135⟩ 878825125 ⟨by decide,by decide,by decide,by rw[heq];exact pay71PriceProofG25663x97y0r12⟩
       norm_num[Line53.total,Line53.offset] at freshOffer73x9
       rcases band.p512 heq with ⟨extra73_0a0c0,extra73_0a0c1,extra73_0a0c2,extra73_0a0c3,extra73_0a0c4⟩|⟨extra73_0a1c0,extra73_0a1c1,extra73_0a1c2,extra73_0a1c3⟩|⟨extra73_0a2c0,extra73_0a2c1⟩|⟨extra73_0a3c0,extra73_0a3c1,extra73_0a3c2⟩|extra73_0a4
       ·linarith only[hpp,b.tn,fit65.gap,b.n0,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.dn,b.ixn,b.r6,band.xx,p1,du0,hpp,mfee,room70,ct517a0,band.mn,extra72a759x0,cc73,f73,freshOffer73x9,extra73_0a0c0]
       ·linarith only[hpp,b.tn,fit65.gap,b.n0,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.dn,b.ixn,b.r6,band.xx,p1,du0,hpp,mfee,room70,ct517a0,band.mn,extra72a759x0,cc73,f73,freshOffer73x9,extra73_0a1c0]
       ·linarith only[hpp,b.tn,fit65.gap,b.n0,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.dn,b.ixn,b.r6,band.xx,p1,du0,hpp,mfee,room70,ct517a0,band.mn,b.n1,cc73,f73,freshOffer73x9,extra73_0a2c1]
       ·linarith only[hpp,b.tn,fit65.gap,b.n0,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.dn,b.ixn,b.r6,band.xx,p1,du0,hpp,mfee,ct517a0,band.mn,qfine512,extra72a759x0,cc73,f73,freshOffer73x9,extra73_0a3c0]
       ·linarith only[hpp,b.tn,fit65.gap,b.n0,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.dn,b.ixn,b.r6,band.xx,p1,du0,hpp,mfee,ct517a0,band.mn,qfine512,extra72a759x0,cc73,f73,freshOffer73x9,extra73_0a4]
     | aux =>
       simp only[MixFee62] at mfee
       have cp70_2:=duo ⟨1865435965,1747946257,-1641628520,484701530,871754878,-1356449388,-7576514,0,396340163,2712898826,24678674,366179461,-803652539,3471623153,47180442,4876016,9664837⟩ 34221813 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At512x65_5⟩
       norm_num[Line53.total,Line53.offset] at cp70_2
       left
       have f73:=drop72.1.1
       rw[max_eq_left cut] at f73
       have freshOffer73x14:=duo ⟨24182896868,30000003000,-25928612231,4731208599,30000008000,-30000000000,4731200599,0,7642082630,5000,1696473267,2660711447,-26726984124,30000000100,1988893509,1687315469,279887401⟩ 746032205 ⟨by decide,by decide,by decide,by rw[heq];exact pay71PriceProofG25663x252⟩
       norm_num[Line53.total,Line53.offset] at freshOffer73x14
       have freshOffer73x16:=duo ⟨34952697272,13779730243,-39999997000,10306600117,12536744275,-22843343992,-1687653692,0,5599945365,120,155490301,2781210362,-11570208831,2905037592,715289234,60291698,140637788⟩ 484172930 ⟨by decide,by decide,by decide,by rw[heq];exact payDrop72x566b1r1⟩
       norm_num[Line53.total,Line53.offset] at freshOffer73x16
       linarith only[hpp,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.dn,b.tn,b.un,b.ixn,b.r6,band.cap,band.cc,band.xx,p1,hpp,band.mn,cp70_2,mfee,fit65.den,b.n3,f73,freshOffer73x14,freshOffer73x16]
     | skip =>
       simp only[MixFee62] at mfee
       have cp70_1:=duo ⟨1791594112,1772573279,-1664926590,345922992,1029705196,-1375621168,-431475292,0,131029922,1628822535,25027251,168021180,-386212303,10000,0,52610867,25376411⟩ 0 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At512x65_9⟩
       norm_num[Line53.total,Line53.offset] at cp70_1
       have cp70_2:=duo ⟨12000003000,3000,-11999997000,834826163,10839899882,-11674710046,-2677505692,0,1069097722,5000,408855821,951548378,-4483330195,100,140920659,352557883,318759991⟩ 0 ⟨by decide,by decide,by decide,by exact anyG70s6h512 (by omega)⟩
       norm_num[Line53.total,Line53.offset] at cp70_2
       have qfine512:=band.fine512 (by omega)
       left
       have cc73:=band.cutAll73 (by omega)
       have f73:=drop72.1.1
       rw[max_eq_left cut] at f73
       linarith only[hpp,fit65.gap,b.n0,b.n1,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r6,band.xx,p1,spare25670,db0,dt0,du0,ix0,hpp,cp70_1,cp70_2,band.mn,qfine512,cc73,f73]

    ·have hpp:(P:ℚ)=1024:=by exact_mod_cast heq
     have fine:=band.fine (by omega)
     have fine256:=band.fine256 (by omega)
     rcases band.p1024 heq with ⟨lowY,lowJ,lowZ,lowC,lowX⟩|bigY
     ·have ct543a0:=prices ⟨1780659500,1776230100,-1668401300,356666300,1021852800,-1378459100,-274119100,0,15000005000,2274102800,25079400,233100800,-540438800,0,51416600,12150400,33147400⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cLocalG256At1024x65_1⟩
      norm_num[Line53.total,Line53.offset] at ct543a0
      left
      have f73:=drop72.1.1
      rw[max_eq_left cut] at f73
      have p73G1024Pay73Mainx1028a0n0S:=prices ⟨1621743796222315910323200,1621743796222315910323200,-1983029732816835128374144,408318120319269723315060,1197026604348232255593100,-1605344724667501978908160,-309029249477267935616140,0,45178765484594939146915,2758725259156971384169344,29174078271799298432000,43676061785915276224000,-640316317502726682551090,0,62591895144679084053380,16233589777801752691510,37916440843400565362560⟩ ⟨by decide,by decide,by decide,by rw[heq];exact G1024Pay73Mainx1028a0n0S⟩
      norm_num[Line53.total,Line53.offset] at p73G1024Pay73Mainx1028a0n0S
      linarith only[hpp,b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.dn,b.tn,b.un,b.ixn,b.r6,hpp,lowY,lowJ,lowZ,lowC,lowX,ct543a0,b.n1,f73,p73G1024Pay73Mainx1028a0n0S]
     ·have qfine512:=band.fine512 (by omega)
      have qfine512:=band.fine512 (by omega)
      have extra72a789x0:=prices ⟨1000003000,979067899,-939808584,195510764,572125613,-767620377,-146989300,0,20948713,5000,13957234,980190533,-306042111,100,29892114,7951991,18069298⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay72PriceProofG25663x789⟩
      norm_num[Line53.total,Line53.offset] at extra72a789x0
      left;linarith only[b.tn,crs3,b.n0,b.n1,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.bn,b.dn,b.un,b.ixn,b.r6,band.cc,band.xx,fee,p1,dt0,hpp,bigY,qfine512,band.mn,extra72a789x0]
    ·have hpp:(P:ℚ)=2048:=by exact_mod_cast heq
     have fine:=band.fine (by omega)
     have fine256:=band.fine256 (by omega)
     have fine2048:=band.fine2048 (by omega)
     have qfine2048:=band.fine2048 (by omega)
     have extra72a799x1:=prices ⟨1000003000,979067899,-939808584,194443981,573192396,-767620377,-146452404,0,20861360,5000,14857234,21083582,-306908807,100,30045037,7592115,18217590⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay72PriceProofG25663x799 (by omega)⟩
     norm_num[Line53.total,Line53.offset] at extra72a799x1
     left
     have cc73:=band.cutAll73 (by omega)
     linarith only[hpp,b.n3,fit65.den,b.tn,b.n0,b.n1,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.dn,b.r6,band.xx,fee,p1,du0,ix0,hpp,fine2048,band.mn,extra72a799x1,cc73]
   ·rw[max_eq_right cut] at fee
    have levels:P=256∨P=512∨P=1024∨P=2048:=by unfold Levels53 at lev;omega
    rcases levels with heq|heq|heq|heq
    ·have hpp:(P:ℚ)=256:=by exact_mod_cast heq
     have fine:=band.fine (by omega)
     have fine256:=band.fine256 (by omega)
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
        by_cases hard:0<342316128000-1100000*x 1-20000*back-1433000*x 4-1403000*x 5+1346750*x 6
        swap
        ·exact .inl (le_of_not_gt hard)
        right
        refine ⟨?_,?_,?_⟩
        ·linarith only[ri,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.dn,band.cc,band.xx,fee,pp,mn,spare25670,dt0,du0,mfee,extra71x2,hard,usepayDrop72x1011a0r1]
        ·have cc73:=band.cutAll73 (by omega)
         have w73:=drop72.1.2
         change 2*w2+10*(P:ℚ)≤28*((x 18-x 19)/2)+5*(x 15-2*x 19-4*((x 18-x 19)/2))+2*max 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) at w73
         rw[max_eq_right cut] at w73
         obtain ⟨mode73,J73,⟨cap73,_⟩,tab73⟩:=jB72
         cases mode73 <;> simp only[JFee72] at cap73
         ·have cash73:=tab73 ⟨116698754058240,116698754058240,-163014238865408,28474327631156,75488027568844,-103962355200000,-19870122995404,0,3232439136590,114669788238848,1898730650880,-5353716519424,-41753153023874,0,4052732598491,0,1061072330544⟩ (1784313757219) (1321672277925) ⟨by decide,by decide,by decide,by rw[heq];exact G256Psi73psiex1098a0n0R⟩
          norm_num[Line53.total,Line53.offset] at cash73
          linarith only[hpp,b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.dn,pp,mn,dt0,du0,hit,feeGain,b.n1,cc73,w73,boostT,cash73,cap73]
         ·have cash73:=tab73 ⟨118583215751424,118583215751424,-179518456319232,31634859647800,71770716032200,-103405575680000,-18960130144712,0,2481229291594,128923466526720,1888561832192,-5700258203520,-42396406547704,1658929512561,4041199346005,0,245398450376⟩ (4003837185050) (0) ⟨by decide,by decide,by decide,by rw[heq];exact G256Psi73psidx1098a0n0P⟩
          norm_num[Line53.total,Line53.offset] at cash73
          linarith only[hpp,b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.dn,band.cc,pp,mn,dt0,du0,hit,ct578a4,extra71x1,extra71x2,feeGain,mfeeGain,b.n1,boostT,cash73,cap73]
         ·have cash73:=tab73 ⟨5188416346860350953430260224,5188416346860350953430260224,-9983338502364457212598272000,1023711768730439846116105912,3967957482451788760183030088,-4991669251182228606299136000,-811368259546577235269629768,0,4490201623773362118638771646,9983338502364457212598272000,117929369612766598552576000,-757180834429611058689923840,-2245100811886681059319385823,0,157268648231659611733537577,35642321542116097426289982,2498936827721195140572693⟩ (195345254403480723395689363) (0) ⟨by decide,by decide,by decide,by rw[heq];exact G256Psi73psizx279a0n0R⟩
          norm_num[Line53.total,Line53.offset] at cash73
          linarith only[hpp,b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.dn,band.cc,pp,mn,dt0,du0,hit,extra71x0,extra71x1,extra71x2,feeGain,mfeeGain,b.n1,band.xx,boostT,cash73,cap73]
        ·have cc73:=band.cutAll73 (by omega)
         have w73:=drop72.1.2
         change 2*w2+10*(P:ℚ)≤28*((x 18-x 19)/2)+5*(x 15-2*x 19-4*((x 18-x 19)/2))+2*max 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) at w73
         rw[max_eq_right cut] at w73
         have freshOffer73x7:=prices ⟨4814386393,4530750429,-4448158303,1579597192,2014714323,-3594311115,-974329748,0,65587260,2296515264,0,200,-1067524241,10,102286362,0,73153222⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71PriceProofG25663x478gen71s0r19 (by omega)⟩
         norm_num[Line53.total,Line53.offset] at freshOffer73x7
         have freshOffer73x17:=duo ⟨28115209978,26841331826,-29999997000,5148042627,19327786522,-24475813149,-4328251586,0,710338232,30000005000,545394527,802532916,-10317850084,100,1000167895,0,472781020⟩ 343692553 ⟨by decide,by decide,by decide,by rw[heq];exact pay72PriceProofG25663x100⟩
         norm_num[Line53.total,Line53.offset] at freshOffer73x17
         have freshOffer73x18:=duo ⟨30000003000,30000003000,-29999997000,5415308308,19436078311,-24851370619,-4303867928,0,566291066,5000,581792947,2285275428,-10465281951,100,1055723594,0,23712042⟩ 1004830867 ⟨by decide,by decide,by decide,by rw[heq];exact pay72PriceProofG25663x236⟩
         norm_num[Line53.total,Line53.offset] at freshOffer73x18
         obtain ⟨mode73,J73,⟨cap73,_⟩,tab73⟩:=jB72
         cases mode73 <;> simp only[JFee72] at cap73
         ·have cash73:=tab73 ⟨116698754058240,116698754058240,-163014238865408,28474327631156,75488027568844,-103962355200000,-19870122995404,0,3232439136590,114669788238848,1898730650880,-5353716519424,-41753153023874,0,4052732598491,0,1061072330544⟩ (1784313757219) (1321672277925) ⟨by decide,by decide,by decide,by rw[heq];exact G256Psi73psiex1098a0n0R⟩
          norm_num[Line53.total,Line53.offset] at cash73
          linarith only[hpp,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.dn,pp,mn,dt0,du0,hit,ct578a2,feeGain,cc73,w73,freshOffer73x7,freshOffer73x17,boostT,cash73,cap73]
         ·have cash73:=tab73 ⟨118583215751424,118583215751424,-179518456319232,31634859647800,71770716032200,-103405575680000,-18960130144712,0,2481229291594,128923466526720,1888561832192,-5700258203520,-42396406547704,1658929512561,4041199346005,0,245398450376⟩ (4003837185050) (0) ⟨by decide,by decide,by decide,by rw[heq];exact G256Psi73psidx1098a0n0P⟩
          norm_num[Line53.total,Line53.offset] at cash73
          linarith only[hpp,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.dn,band.cc,pp,mn,dt0,du0,hit,ct578a2,extra71x1,extra71x2,feeGain,mfeeGain,boostT,cash73,cap73]
         ·have cash73:=tab73 ⟨5188416346860350953430260224,5188416346860350953430260224,-9983338502364457212598272000,1023711768730439846116105912,3967957482451788760183030088,-4991669251182228606299136000,-811368259546577235269629768,0,4490201623773362118638771646,9983338502364457212598272000,117929369612766598552576000,-757180834429611058689923840,-2245100811886681059319385823,0,157268648231659611733537577,35642321542116097426289982,2498936827721195140572693⟩ (195345254403480723395689363) (0) ⟨by decide,by decide,by decide,by rw[heq];exact G256Psi73psizx279a0n0R⟩
          norm_num[Line53.total,Line53.offset] at cash73
          linarith only[hpp,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.dn,pp,mn,dt0,du0,hit,feeGain,mfeeGain,band.xx,cc73,freshOffer73x7,freshOffer73x17,freshOffer73x18,boostT,cash73,cap73]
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
     ·obtain ⟨feeGain,mfeeGain⟩:=drop72.1
      rw[max_eq_right cut] at feeGain
      have qfine256:=band.fine256 (by omega)
      have usepayDrop72x1011a0r1:=prices ⟨6794611849,6443015013,-25783764946,3761771677,9130112696,-12891883973,-2568561144,0,400256246,120,234397895,40000000200,-4957413028,10,499039076,344945356,214046762⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact payDrop72x1011a0r1⟩
      norm_num[Line53.total,Line53.offset] at usepayDrop72x1011a0r1
      by_cases hard:0<342316128000-1100000*x 1-20000*back-1433000*x 4-1403000*x 5+1346750*x 6
      swap
      ·exact .inl (le_of_not_gt hard)
      right
      refine ⟨?_,?_,?_⟩
      ·linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.bn,b.dn,b.un,band.cc,band.xx,fee,mn,dt0,hpp,hit,qfine256,hard,usepayDrop72x1011a0r1]
      ·cases sel with
       | psi =>
         have cc73:=band.cutAll73 (by omega)
         have f73:=drop72.1.1
         rw[max_eq_right cut] at f73
         have w73:=drop72.1.2
         change 2*w2+10*(P:ℚ)≤28*((x 18-x 19)/2)+5*(x 15-2*x 19-4*((x 18-x 19)/2))+2*max 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) at w73
         rw[max_eq_right cut] at w73
         have freshOffer73x7:=prices ⟨4814386393,4530750429,-4448158303,1579597192,2014714323,-3594311115,-974329748,0,65587260,2296515264,0,200,-1067524241,10,102286362,0,73153222⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71PriceProofG25663x478gen71s0r19 (by omega)⟩
         norm_num[Line53.total,Line53.offset] at freshOffer73x7
         have freshOffer73x3:=duo ⟨30000003000,30000003000,-29999997000,-1574756684,27771392263,-26196619579,-1574764684,0,919057829,30000005000,1296757304,1910228523,-14967156960,100,1483879326,0,334531139⟩ 1003477568 ⟨by decide,by decide,by decide,by rw[heq];exact pay71PriceProofG25663x70⟩
         norm_num[Line53.total,Line53.offset] at freshOffer73x3
         have freshOffer73x9:=duo ⟨1644287223,1205619114,-1731864888,341603337,1030828795,-1372416132,-255178212,0,29879241,5000,27888327,41086914,-554391906,100,55291951,0,5504135⟩ 47282147 ⟨by decide,by decide,by decide,by rw[heq];exact cashG256x68p6cace8e338⟩
         norm_num[Line53.total,Line53.offset] at freshOffer73x9
         linarith only[hpp,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.dn,b.un,mn,dt0,hpp,hit,qfine256,b.n3,cc73,f73,freshOffer73x7,w73,freshOffer73x3,freshOffer73x9]
       | aux =>
         have cc73:=band.cutAll73 (by omega)
         have w73:=drop72.1.2
         change 2*w2+10*(P:ℚ)≤36*((x 18-x 19)/2)+5*(x 15-2*x 19-4*((x 18-x 19)/2)) at w73
         have p73G256Pay73auxx589a0n1M:=duo ⟨1274143165875716241897211328318789488698981726208,1274143165875716241897211328318789488698981726208,-4265196694009186284983336380302011823406233903104,656428261200798310581081821796721962334426317840,1476170085803794831910586368354283949368690633712,-2132598347004593142491668190151005911703116951552,-6423320897115200384140037985431215980367356912,0,297988373568568793144666034815220549097436543261,5269161013738823471952116864054944071459153255936,73487338245333981576322316518442636669416163840,132277208841601166837380169733196746004949094912,-1297500257561420015493455576377118000612155757080,201333377192061601663721145148560655875524220986,100134730036994817465331099099059557805747547540,141174735077675552266931344473663668688930731482,2471924035835413150601515722017928824769133466⟩ (30079321057193024698394900337448493593296744752) ⟨by decide,by decide,by decide,by rw[heq];exact G256Pay73auxx589a0n1M⟩
         norm_num[Line53.total,Line53.offset] at p73G256Pay73auxx589a0n1M
         have freshOffer73x8:=prices ⟨17730337,17787734,-16708074,3629808,10175181,-13804390,-2802598,0,386645,50,251154,2211314,-5329808,20,506365,96331,335045⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact pointG256_2_63⟩
         norm_num[Line53.total,Line53.offset] at freshOffer73x8
         have freshOffer73x19:=duo ⟨358362232,250819430,-349537901,114112800,172759064,-286855864,-17355980,0,37665050,5000,5835646,14378479,-152724508,23005404,11664559,11847343,1446332⟩ 3834217 ⟨by decide,by decide,by decide,by rw[heq];exact cashG256x68p7a65db1022⟩
         norm_num[Line53.total,Line53.offset] at freshOffer73x19
         linarith only[hpp,ri,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.dn,b.un,band.xx,mn,dt0,hpp,hit,qfine256,feeGain,cc73,freshOffer73x8,w73,p73G256Pay73auxx589a0n1M,freshOffer73x19]
       | skip =>
         have cc73:=band.cutAll73 (by omega)
         have p73G256Solo73x520a0n0:=prices ⟨79515674941994801871283837868912640,79515674941994801871283837868912640,-54423927540246513541614511062410240,-2802745472224895875272806966153520,43219162107901525586533361289712432,-40416416635676629711260554323558912,-2802745472224895875272806966153520,0,2062898417648530480682245377122613,54423927540246513541614511062410240,2208768748388744496424551051914240,3262953832847008915172632235782400,-22783828158509846623802928495818688,0,2130532948169163797836140055241772,1394286742682136834447618897722318,1119870681976308992123945731298294⟩ ⟨by decide,by decide,by decide,by rw[heq];exact G256Solo73x520a0n0⟩
         norm_num[Line53.total,Line53.offset] at p73G256Solo73x520a0n0
         have freshOffer73x8:=prices ⟨17730337,17787734,-16708074,3629808,10175181,-13804390,-2802598,0,386645,50,251154,2211314,-5329808,20,506365,96331,335045⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact pointG256_2_63⟩
         norm_num[Line53.total,Line53.offset] at freshOffer73x8
         have freshOffer73x27:=duo ⟨1791803465,1772503458,-1664860536,354516375,1021057458,-1375566813,-426599404,0,131206233,2751133676,25026263,166320062,-392746786,10000,1525607,45917918,27655400⟩ 0 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At256x65_4⟩
         norm_num[Line53.total,Line53.offset] at freshOffer73x27
         linarith only[hpp,b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.dn,b.un,band.xx,mn,dt0,hpp,hit,qfine256,feeGain,usepayDrop72x1011a0r1,b.n3,cc73,freshOffer73x8,p73G256Solo73x520a0n0,freshOffer73x27]
      ·cases sel with
       | psi =>
         have cc73:=band.cutAll73 (by omega)
         have f73:=drop72.1.1
         rw[max_eq_right cut] at f73
         have w73:=drop72.1.2
         change 2*w2+10*(P:ℚ)≤28*((x 18-x 19)/2)+5*(x 15-2*x 19-4*((x 18-x 19)/2))+2*max 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) at w73
         rw[max_eq_right cut] at w73
         have freshOffer73x7:=prices ⟨4814386393,4530750429,-4448158303,1579597192,2014714323,-3594311115,-974329748,0,65587260,2296515264,0,200,-1067524241,10,102286362,0,73153222⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71PriceProofG25663x478gen71s0r19 (by omega)⟩
         norm_num[Line53.total,Line53.offset] at freshOffer73x7
         have freshOffer73x9:=duo ⟨1644287223,1205619114,-1731864888,341603337,1030828795,-1372416132,-255178212,0,29879241,5000,27888327,41086914,-554391906,100,55291951,0,5504135⟩ 47282147 ⟨by decide,by decide,by decide,by rw[heq];exact cashG256x68p6cace8e338⟩
         norm_num[Line53.total,Line53.offset] at freshOffer73x9
         linarith only[hpp,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.dn,b.un,mn,dt0,cut,hpp,hit,qfine256,b.n3,cc73,f73,freshOffer73x7,w73,freshOffer73x9]
       | aux =>
         have w73:=drop72.1.2
         change 2*w2+10*(P:ℚ)≤36*((x 18-x 19)/2)+5*(x 15-2*x 19-4*((x 18-x 19)/2)) at w73
         have freshOffer73x7:=prices ⟨4814386393,4530750429,-4448158303,1579597192,2014714323,-3594311115,-974329748,0,65587260,2296515264,0,200,-1067524241,10,102286362,0,73153222⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71PriceProofG25663x478gen71s0r19 (by omega)⟩
         norm_num[Line53.total,Line53.offset] at freshOffer73x7
         have freshOffer73x8:=prices ⟨17730337,17787734,-16708074,3629808,10175181,-13804390,-2802598,0,386645,50,251154,2211314,-5329808,20,506365,96331,335045⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact pointG256_2_63⟩
         norm_num[Line53.total,Line53.offset] at freshOffer73x8
         have freshOffer73x19:=duo ⟨358362232,250819430,-349537901,114112800,172759064,-286855864,-17355980,0,37665050,5000,5835646,14378479,-152724508,23005404,11664559,11847343,1446332⟩ 3834217 ⟨by decide,by decide,by decide,by rw[heq];exact cashG256x68p7a65db1022⟩
         norm_num[Line53.total,Line53.offset] at freshOffer73x19
         linarith only[hpp,fit65.den,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.dn,b.un,band.cc,band.xx,mn,p1,dt0,hpp,hit,qfine256,feeGain,freshOffer73x7,freshOffer73x8,w73,freshOffer73x19]
       | skip =>
         have cc73:=band.cutAll73 (by omega)
         have freshOffer73x8:=prices ⟨17730337,17787734,-16708074,3629808,10175181,-13804390,-2802598,0,386645,50,251154,2211314,-5329808,20,506365,96331,335045⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact pointG256_2_63⟩
         norm_num[Line53.total,Line53.offset] at freshOffer73x8
         have freshOffer73x27:=duo ⟨1791803465,1772503458,-1664860536,354516375,1021057458,-1375566813,-426599404,0,131206233,2751133676,25026263,166320062,-392746786,10000,1525607,45917918,27655400⟩ 0 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At256x65_4⟩
         norm_num[Line53.total,Line53.offset] at freshOffer73x27
         linarith only[hpp,fit65.den,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.dn,b.un,band.xx,mn,dt0,hpp,hit,qfine256,feeGain,usepayDrop72x1011a0r1,mv.ht,cc73,freshOffer73x8,freshOffer73x27]
    ·have hpp:(P:ℚ)=512:=by exact_mod_cast heq
     have fine:=band.fine (by omega)
     have fine256:=band.fine256 (by omega)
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
       ·left
        have f73:=drop72.1.1
        rw[max_eq_right cut] at f73
        have w73:=drop72.1.2
        change 2*w2+10*(P:ℚ)≤28*((x 18-x 19)/2)+5*(x 15-2*x 19-4*((x 18-x 19)/2))+2*max 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) at w73
        rw[max_eq_right cut] at w73
        have p73G512Pay73Mainx188a0n0:=prices ⟨6158175166527164904701601945538541568,0,-235676789234520096494447436333004107776,-2488442724890581216945764709466456696,120326837342150629464169482875968510584,-117838394617260048247223718166502053888,-8646617891417746121647366655004998264,0,334051747177041949322399329332628364340,380861074520472844839726187420256673792,5584010972536644167126105811048175616,8351667573750300651123201859838041728,-65171302114368609786737373650856048514,0,6562826903944971392215716642412581232,3927375259594416398332891687184303393,3015318746645052780319536891072534823⟩ ⟨by decide,by decide,by decide,by rw[heq];exact G512Pay73Mainx188a0n0⟩
        norm_num[Line53.total,Line53.offset] at p73G512Pay73Mainx188a0n0
        obtain ⟨mode73,J73,⟨cap73,_⟩,tab73⟩:=jB72
        cases mode73 <;> simp only[JFee72] at cap73
        ·have cash73:=tab73 ⟨207937536,207937536,-406123520,55389724,147672036,-203061760,-38094820,0,164545550,406123520,3692032,-46150400,-82272775,0,8139238,0,1999263⟩ (3525916) (2641740) ⟨by decide,by decide,by decide,by rw[heq];exact G512Psi73psiex1153a0n0R⟩
         norm_num[Line53.total,Line53.offset] at cash73
         linarith only[hpp,b.n0,b.n1,b.p9,b.p10,b.p15,b.dn,b.tn,b.un,b.sn,b.hm,b.ixn,i0,i1,i2,i3,b.n3,f73,w73,boostT,cash73,cap73]
        ·have cash73:=tab73 ⟨421072896,421072896,-802616320,123302204,278005956,-401308160,-71578820,0,333092710,802616320,7296512,-91206400,-166546355,9010505,16253618,0,648483⟩ (15949256) (0) ⟨by decide,by decide,by decide,by rw[heq];exact G512Psi73psidx1153a0n0R⟩
         norm_num[Line53.total,Line53.offset] at cash73
         linarith only[hpp,b.n0,b.n1,b.p9,b.p10,b.p15,b.dn,b.tn,b.un,b.sn,b.hm,b.ixn,i0,i1,i2,i3,b.n3,f73,w73,boostT,cash73,cap73]
        ·have cash73:=tab73 ⟨5200994122425154944085507023901258240,5200994122425154944085507023901258240,-10108509226925574585243183551449415680,988950844122776266030191171612382736,4065303769340011026591400604112325104,-5054254613462787292621591775724707840,-783139398436300437897103576447594992,0,4630670890665853800246366489703766496,16898118162586118513346225327629696256,120569146191193486130820006187040768,-1507114327389918576635250077338009600,-2315335445332926900123183244851883248,0,169524124082766753758686065470137468,41624840699967878626108203827382811,154768768669768350323680458053609⟩ (195320543303065804423304852737737921) (0) ⟨by decide,by decide,by decide,by rw[heq];exact G512Psi73psizx379a0n0R⟩
         norm_num[Line53.total,Line53.offset] at cash73
         linarith only[hpp,b.n0,b.n1,b.p9,b.p10,b.p15,b.dn,b.tn,b.un,b.sn,b.hm,b.ixn,p1,hpp,i0,i1,i2,i3,i4,fit65.den,b.n3,f73,w73,p73G512Pay73Mainx188a0n0,boostT,cash73,cap73]
       ·left
        have f73:=drop72.1.1
        rw[max_eq_right cut] at f73
        have w73:=drop72.1.2
        change 2*w2+10*(P:ℚ)≤28*((x 18-x 19)/2)+5*(x 15-2*x 19-4*((x 18-x 19)/2))+2*max 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) at w73
        rw[max_eq_right cut] at w73
        obtain ⟨mode73,J73,⟨cap73,_⟩,tab73⟩:=jB72
        cases mode73 <;> simp only[JFee72] at cap73
        ·have cash73:=tab73 ⟨207937536,207937536,-406123520,55389724,147672036,-203061760,-38094820,0,164545550,406123520,3692032,-46150400,-82272775,0,8139238,0,1999263⟩ (3525916) (2641740) ⟨by decide,by decide,by decide,by rw[heq];exact G512Psi73psiex1153a0n0R⟩
         norm_num[Line53.total,Line53.offset] at cash73
         linarith only[hpp,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.dn,b.tn,b.un,i0,i1,i2,i3,b.n3,f73,w73,boostT,cash73,cap73]
        ·have cash73:=tab73 ⟨421072896,421072896,-802616320,123302204,278005956,-401308160,-71578820,0,333092710,802616320,7296512,-91206400,-166546355,9010505,16253618,0,648483⟩ (15949256) (0) ⟨by decide,by decide,by decide,by rw[heq];exact G512Psi73psidx1153a0n0R⟩
         norm_num[Line53.total,Line53.offset] at cash73
         linarith only[hpp,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.dn,b.tn,b.un,i0,i1,i2,i3,b.n3,f73,w73,boostT,cash73,cap73]
        ·have cash73:=tab73 ⟨5200994122425154944085507023901258240,5200994122425154944085507023901258240,-10108509226925574585243183551449415680,988950844122776266030191171612382736,4065303769340011026591400604112325104,-5054254613462787292621591775724707840,-783139398436300437897103576447594992,0,4630670890665853800246366489703766496,16898118162586118513346225327629696256,120569146191193486130820006187040768,-1507114327389918576635250077338009600,-2315335445332926900123183244851883248,0,169524124082766753758686065470137468,41624840699967878626108203827382811,154768768669768350323680458053609⟩ (195320543303065804423304852737737921) (0) ⟨by decide,by decide,by decide,by rw[heq];exact G512Psi73psizx379a0n0R⟩
         norm_num[Line53.total,Line53.offset] at cash73
         linarith only[hpp,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.dn,b.tn,b.un,band.xx,p1,hpp,i0,i1,i2,i3,cp70_1,fit65.den,b.n3,f73,w73,boostT,cash73,cap73]
       ·left;linarith only[fit65.den,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,band.cc,band.xx,fee,p1,db0,dt0,du0,hpp,mfee,cp70_1,cp70_2,cp70_3,i0,i1,band.mn]
       ·left
        have f73:=drop72.1.1
        rw[max_eq_right cut] at f73
        have w73:=drop72.1.2
        change 2*w2+10*(P:ℚ)≤28*((x 18-x 19)/2)+5*(x 15-2*x 19-4*((x 18-x 19)/2))+2*max 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) at w73
        rw[max_eq_right cut] at w73
        obtain ⟨mode73,J73,⟨cap73,_⟩,tab73⟩:=jB72
        cases mode73 <;> simp only[JFee72] at cap73
        ·have cash73:=tab73 ⟨394833052804360029651689097216,394833052804360029651689097216,-538941160509266080580027356160,84929358016727169092071938040,308131106409259861213709330440,-393060464425987030305781268480,-62723926444924880528081978376,0,14536358492573077281099002985,22188507416060522189134748672,9589078430690866410082779136,-117460410634816291278431859200,-171968182360293047748544261736,0,17007474770887695500600974352,0,1404066517028283625144921696⟩ (11468782060146369256585729506) (5622248065652374395080423007) ⟨by decide,by decide,by decide,by rw[heq];exact G512Psi73psiex403a0n0R⟩
         norm_num[Line53.total,Line53.offset] at cash73
         linarith only[hpp,b.n0,b.n1,b.n3,b.p9,b.p10,b.p15,b.dn,b.tn,b.un,b.sn,b.hm,b.ixn,fit65.den,band.cc,band.xx,p1,hpp,cp70_1,i0,i1,i2,f73,w73,boostT,cash73,cap73]
        ·have cash73:=tab73 ⟨13216705900070920192,13216705900070920192,-25025195410026618880,3690387290815539688,8822210414197769752,-12512597705013309440,-1874461231053845016,0,296537171689680400,0,290972062260973568,-3473874591571962368,-5580062858459101758,290136225532455874,543313565274687240,193928627267759976,0⟩ (468615307763461254) (6665434488152673) ⟨by decide,by decide,by decide,by rw[heq];exact G512Psi73psidx403a0n0R⟩
         norm_num[Line53.total,Line53.offset] at cash73
         linarith only[hpp,b.n0,b.n1,b.n3,b.p9,b.p10,b.p14,b.p15,b.dn,b.tn,b.un,b.sn,b.hm,b.ixn,fit65.den,band.cc,band.xx,p1,hpp,cp70_1,i0,i1,f73,w73,boostT,cash73,cap73]
        ·have cash73:=tab73 ⟨5200994122425154944085507023901258240,5200994122425154944085507023901258240,-10108509226925574585243183551449415680,988950844122776266030191171612382736,4065303769340011026591400604112325104,-5054254613462787292621591775724707840,-783139398436300437897103576447594992,0,4630670890665853800246366489703766496,16898118162586118513346225327629696256,120569146191193486130820006187040768,-1507114327389918576635250077338009600,-2315335445332926900123183244851883248,0,169524124082766753758686065470137468,41624840699967878626108203827382811,154768768669768350323680458053609⟩ (195320543303065804423304852737737921) (0) ⟨by decide,by decide,by decide,by rw[heq];exact G512Psi73psizx379a0n0R⟩
         norm_num[Line53.total,Line53.offset] at cash73
         linarith only[hpp,b.n0,b.n1,b.n3,b.p9,b.p10,b.p14,b.p15,b.dn,b.tn,b.un,b.sn,b.hm,b.ixn,fit65.den,band.cc,band.xx,p1,hpp,cp70_1,i0,i1,f73,w73,boostT,cash73,cap73]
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
       left
       have cc73:=band.cutAll73 (by omega)
       have f73:=drop72.1.1
       rw[max_eq_right cut] at f73
       have w73:=drop72.1.2
       change 2*w2+10*(P:ℚ)≤36*((x 18-x 19)/2)+5*(x 15-2*x 19-4*((x 18-x 19)/2)) at w73
       have freshOffer73x14:=duo ⟨24182896868,30000003000,-25928612231,4731208599,30000008000,-30000000000,4731200599,0,7642082630,5000,1696473267,2660711447,-26726984124,30000000100,1988893509,1687315469,279887401⟩ 746032205 ⟨by decide,by decide,by decide,by rw[heq];exact pay71PriceProofG25663x252⟩
       norm_num[Line53.total,Line53.offset] at freshOffer73x14
       have freshOffer73x15:=duo ⟨30000003000,30000003000,-29766848874,9071073438,18263654589,-27334712027,-385746893,0,3728324814,5000,818312003,1624133669,-16110779707,30000000100,1293133774,1683118477,32145581⟩ 373305664 ⟨by decide,by decide,by decide,by rw[heq];exact pay71PriceProofG25663x302⟩
       norm_num[Line53.total,Line53.offset] at freshOffer73x15
       have freshOffer73x16:=duo ⟨34952697272,13779730243,-39999997000,10306600117,12536744275,-22843343992,-1687653692,0,5599945365,120,155490301,2781210362,-11570208831,2905037592,715289234,60291698,140637788⟩ 484172930 ⟨by decide,by decide,by decide,by rw[heq];exact payDrop72x566b1r1⟩
       norm_num[Line53.total,Line53.offset] at freshOffer73x16
       have freshOffer73x19:=duo ⟨28483374605,24370909273,-39999997000,8705776228,15698283608,-24404059436,-648720163,0,40000000000,40000000120,598568751,1385242775,-14010769711,40000000010,1061478717,1133473909,54060014⟩ 391859546 ⟨by decide,by decide,by decide,by rw[heq];exact payDrop72x566b0r2⟩
       norm_num[Line53.total,Line53.offset] at freshOffer73x19
       rcases band.p512 heq with ⟨extra73_0a0c0,extra73_0a0c1,extra73_0a0c2,extra73_0a0c3,extra73_0a0c4⟩|⟨extra73_0a1c0,extra73_0a1c1,extra73_0a1c2,extra73_0a1c3⟩|⟨extra73_0a2c0,extra73_0a2c1⟩|⟨extra73_0a3c0,extra73_0a3c1,extra73_0a3c2⟩|extra73_0a4
       ·linarith only[hpp,b.n0,b.n1,b.p9,b.p10,b.p15,b.dn,b.tn,b.un,b.sn,b.hm,b.ixn,band.xx,hpp,band.mn,b.n3,cc73,f73,w73,freshOffer73x14,freshOffer73x16,freshOffer73x19,extra73_0a0c0,extra73_0a0c1]
       ·linarith only[hpp,b.n0,b.n1,b.p9,b.p10,b.p15,b.dn,b.tn,b.un,b.sn,b.hm,b.ixn,band.xx,hpp,band.mn,cp70_1,cp70_3,spare25670,cc73,f73,w73,freshOffer73x14,freshOffer73x16,extra73_0a1c0]
       ·linarith only[hpp,b.n0,b.n1,b.p9,b.p10,b.p14,b.p15,b.dn,b.tn,b.un,b.sn,b.hm,b.ixn,fit65.gap,band.cap,band.xx,p1,hpp,cp70_2,cp70_3,cc73,f73,w73,freshOffer73x15,extra73_0a2c0]
       ·linarith only[hpp,b.n0,b.n1,b.p9,b.p10,b.p14,b.p15,b.dn,b.tn,b.un,b.sn,b.hm,b.ixn,fit65.gap,band.cap,band.xx,p1,hpp,cp70_2,cp70_3,cc73,f73,w73,freshOffer73x15,extra73_0a3c0]
       ·linarith only[hpp,b.n0,b.n1,b.p9,b.p10,b.p14,b.p15,b.dn,b.tn,b.un,b.sn,b.hm,b.ixn,fit65.gap,band.cap,band.xx,p1,hpp,cp70_2,cp70_3,cc73,f73,w73,freshOffer73x15,extra73_0a4]
     | skip =>
       simp only[MixFee62] at mfee
       have cp70_1:=duo ⟨1791594112,1772573279,-1664926590,345922992,1029705196,-1375621168,-431475292,0,131029922,1628822535,25027251,168021180,-386212303,10000,0,52610867,25376411⟩ 0 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At512x65_9⟩
       norm_num[Line53.total,Line53.offset] at cp70_1
       have cp70_2:=duo ⟨12000003000,3000,-11999997000,834826163,10839899882,-11674710046,-2677505692,0,1069097722,5000,408855821,951548378,-4483330195,100,140920659,352557883,318759991⟩ 0 ⟨by decide,by decide,by decide,by exact anyG70s6h512 (by omega)⟩
       norm_num[Line53.total,Line53.offset] at cp70_2
       have qfine512:=band.fine512 (by omega)
       left
       have cc73:=band.cutAll73 (by omega)
       have f73:=drop72.1.1
       rw[max_eq_right cut] at f73
       linarith only[hpp,fit65.gap,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.un,band.xx,p1,spare25670,db0,dt0,cut,hpp,cp70_1,cp70_2,band.mn,qfine512,cc73,f73]

    ·have hpp:(P:ℚ)=1024:=by exact_mod_cast heq
     have fine:=band.fine (by omega)
     have fine256:=band.fine256 (by omega)
     cases sel with
     | psi =>
       simp only[MixFee62] at mfee
       rw[max_eq_right cut] at mfee
       have cp70_1:=duo ⟨1619647147,1213836835,-1739639154,311990426,1066839082,-1378813508,-246957287,0,30936499,5000,28004643,41451442,-570295036,100,56066504,0,26389885⟩ 18087676 ⟨by decide,by decide,by decide,by rw[heq];exact cashG1024x68p55a5a11f93⟩
       norm_num[Line53.total,Line53.offset] at cp70_1
       have qfine512:=band.fine512 (by omega)
       have extra71x0:=duo ⟨28550210993,25272818561,-29999997000,5188437758,19191057578,-24379479336,-4150579741,0,519705433,5000,575060042,858679538,-10359758275,100,1033473666,0,0⟩ 1037644935 ⟨by decide,by decide,by decide,by rw[heq];exact pay71PriceProofG25663x181⟩
       norm_num[Line53.total,Line53.offset] at extra71x0
       obtain ⟨feeGain,mfeeGain⟩:=drop72.1
       rw[max_eq_right cut] at feeGain
       change 2*w2+10*(P:ℚ)≤28*((x 18-x 19)/2)+5*(x 15-2*x 19-4*((x 18-x 19)/2))+2*max 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) at mfeeGain
       rw[max_eq_right cut] at mfeeGain
       have minGain:=band.mn
       have qfine512:=band.fine512 (by omega)
       by_cases hard:0<342316128000-1100000*x 1-20000*back-1433000*x 4-1403000*x 5+1346750*x 6
       swap
       ·exact .inl (le_of_not_gt hard)
       right
       refine ⟨?_,?_,?_⟩
       ·linarith only[b.hz,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.op1,b.tn,band.cc,band.xx,p1,db0,du0,hpp,cp70_1,qfine512,extra71x0,minGain,feeGain,mfeeGain,hard]
       ·have cc73:=band.cutAll73 (by omega)
        have w73:=drop72.1.2
        change 2*w2+10*(P:ℚ)≤28*((x 18-x 19)/2)+5*(x 15-2*x 19-4*((x 18-x 19)/2))+2*max 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) at w73
        rw[max_eq_right cut] at w73
        obtain ⟨mode73,J73,⟨cap73,_⟩,tab73⟩:=jB72
        cases mode73 <;> simp only[JFee72] at cap73
        ·have cash73:=tab73 ⟨7949617195008,7949617195008,-7989530828800,1755529905344,4731632974656,-6487162880000,-1209292358464,0,6485400059548,0,118479183872,731227157504,-2622445045616,0,254223379962,0,61391894508⟩ (118147406092) (86035009661) ⟨by decide,by decide,by decide,by rw[heq];exact G1024Psi73psiex1207a0n0R⟩
         norm_num[Line53.total,Line53.offset] at cash73
         linarith only[hpp,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.tn,db0,du0,hpp,minGain,feeGain,mfeeGain,cc73,boostT,cash73,cap73]
        ·have cash73:=tab73 ⟨1830247494656,1830247494656,-3210240000000,490760214780,1114359785220,-1605120000000,-284135471876,0,1385830248753,0,29315328000,-83248419328,-664978885213,43524043979,63588337423,0,1730852477⟩ (65841310538) (0) ⟨by decide,by decide,by decide,by rw[heq];exact G1024Psi73psidx1207a0n0R⟩
         norm_num[Line53.total,Line53.offset] at cash73
         linarith only[hpp,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.tn,db0,du0,hpp,minGain,feeGain,mfeeGain,b.n3,cc73,boostT,cash73,cap73]
        ·have cash73:=tab73 ⟨152765399040000,140356638760960,-145234332876800,29716005781816,88208161898184,-117924167680000,-18393760243400,0,90599800631443,0,2153724116992,10399800414208,-52847256446202,0,4219240506964,375910196338,131839727744⟩ (4202920877618) (0) ⟨by decide,by decide,by decide,by rw[heq];exact G1024Psi73psizx1207a0n0R⟩
         norm_num[Line53.total,Line53.offset] at cash73
         linarith only[hpp,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.tn,band.xx,db0,du0,hpp,minGain,feeGain,cc73,w73,boostT,cash73,cap73]
       ·have cc73:=band.cutAll73 (by omega)
        have freshOffer73x8:=prices ⟨4814386393,4530750429,-4448158303,1579597192,2014714323,-3594311115,-974329748,0,65587260,2296515264,0,200,-1067524241,10,102286362,0,73153222⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71PriceProofG25663x478gen71s0r19 (by omega)⟩
        norm_num[Line53.total,Line53.offset] at freshOffer73x8
        obtain ⟨mode73,J73,⟨cap73,_⟩,tab73⟩:=jB72
        cases mode73 <;> simp only[JFee72] at cap73
        ·have cash73:=tab73 ⟨7949617195008,7949617195008,-7989530828800,1755529905344,4731632974656,-6487162880000,-1209292358464,0,6485400059548,0,118479183872,731227157504,-2622445045616,0,254223379962,0,61391894508⟩ (118147406092) (86035009661) ⟨by decide,by decide,by decide,by rw[heq];exact G1024Psi73psiex1207a0n0R⟩
         norm_num[Line53.total,Line53.offset] at cash73
         linarith only[hpp,fit65.den,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.tn,db0,du0,hpp,qfine512,minGain,feeGain,mfeeGain,mv.ht,cut,cc73,freshOffer73x8,boostT,cash73,cap73]
        ·have cash73:=tab73 ⟨1830247494656,1830247494656,-3210240000000,490760214780,1114359785220,-1605120000000,-284135471876,0,1385830248753,0,29315328000,-83248419328,-664978885213,43524043979,63588337423,0,1730852477⟩ (65841310538) (0) ⟨by decide,by decide,by decide,by rw[heq];exact G1024Psi73psidx1207a0n0R⟩
         norm_num[Line53.total,Line53.offset] at cash73
         linarith only[hpp,fit65.den,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.tn,band.xx,p1,db0,du0,hpp,cp70_1,qfine512,minGain,feeGain,mfeeGain,cc73,boostT,cash73,cap73]
        ·have cash73:=tab73 ⟨152765399040000,140356638760960,-145234332876800,29716005781816,88208161898184,-117924167680000,-18393760243400,0,90599800631443,0,2153724116992,10399800414208,-52847256446202,0,4219240506964,375910196338,131839727744⟩ (4202920877618) (0) ⟨by decide,by decide,by decide,by rw[heq];exact G1024Psi73psizx1207a0n0R⟩
         norm_num[Line53.total,Line53.offset] at cash73
         linarith only[hpp,fit65.den,b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.tn,band.xx,p1,db0,du0,hpp,cp70_1,qfine512,minGain,feeGain,mfeeGain,cc73,boostT,cash73,cap73]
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
     obtain ⟨feeGain,mfeeGain⟩:=drop72.1
     rw[max_eq_right cut] at feeGain
     have minGain:=band.mn
     have usepayDrop72x1096a1r2:=prices ⟨40000003000,40000003000,-39999997000,9235263965,23390127647,-32625391211,-6404134844,0,1026778506,120,593820515,889040446,-12742277757,10,1297227350,916755808,533677904⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact payDrop72x1096a1r2 (by omega)⟩
     norm_num[Line53.total,Line53.offset] at usepayDrop72x1096a1r2
     by_cases hard:0<342316128000-1100000*x 1-20000*back-1433000*x 4-1403000*x 5+1346750*x 6
     swap
     ·exact .inl (le_of_not_gt hard)
     right
     refine ⟨?_,?_,?_⟩
     ·cases sel with
      | psi =>
        have cc73:=band.cutAll73 (by omega)
        have f73:=drop72.1.1
        rw[max_eq_right cut] at f73
        have w73:=drop72.1.2
        change 2*w2+10*(P:ℚ)≤28*((x 18-x 19)/2)+5*(x 15-2*x 19-4*((x 18-x 19)/2))+2*max 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) at w73
        rw[max_eq_right cut] at w73
        have freshOffer73x0:=duo ⟨5731513148,1026978682,-7119572322,862510029,4776679977,-5639174006,-777581898,0,170722704,6068054911,181754055,270170683,-2622126360,388978478,271307876,114336864,0⟩ 198981711 ⟨by decide,by decide,by decide,by exact anyG70s4h512 (by omega)⟩
        norm_num[Line53.total,Line53.offset] at freshOffer73x0
        have freshOffer73x5:=duo ⟨1771353450,1855393781,-1743325238,381148608,1058989629,-1440122238,-279789945,0,30901059,1144552644,26200349,39213121,-568803875,3449999826,56109577,0,8312594⟩ 45009703 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At2048x65_1⟩
        norm_num[Line53.total,Line53.offset] at freshOffer73x5
        linarith only[hpp,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.op1,b.bn,b.dn,b.tn,b.un,band.xx,p1,cut,hpp,fine2048,minGain,hard,b.n0,cc73,f73,w73,freshOffer73x0,freshOffer73x5]
      | aux =>
        have cc73:=band.cutAll73 (by omega)
        have f73:=drop72.1.1
        rw[max_eq_right cut] at f73
        have w73:=drop72.1.2
        change 2*w2+10*(P:ℚ)≤36*((x 18-x 19)/2)+5*(x 15-2*x 19-4*((x 18-x 19)/2)) at w73
        have freshOffer73x2:=prices ⟨29479599510,3000,-39999997000,-2725490300,40000000200,-37274509500,-2725490500,0,1767988613,120,2155979515,3040556861,-20775635626,10,1888317331,1201708367,1068955042⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay72PriceProofG25663x398taltr7 (by omega)⟩
        norm_num[Line53.total,Line53.offset] at freshOffer73x2
        have freshOffer73x7:=prices ⟨40000003000,3000,-39999997000,88934313,40000000200,-40000000000,-6507722432,0,3026760675,120,2697374684,4038209600,-18266398565,10,1307830546,4346084727,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay72PriceProofG25663x474taltr5 (by omega)⟩
        norm_num[Line53.total,Line53.offset] at freshOffer73x7
        have freshOffer73x6:=duo ⟨1747274793,1863424263,-1750922369,562530500,883859351,-1446373851,-61775602,0,284356019,1161911176,26314014,39399667,-795637039,3488433626,56366419,45718266,5147967⟩ 25812724 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At2048x65_3⟩
        norm_num[Line53.total,Line53.offset] at freshOffer73x6
        linarith only[hpp,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.op1,b.bn,b.dn,b.tn,b.un,band.xx,p1,hpp,fine2048,minGain,hard,b.n0,cc73,f73,freshOffer73x2,freshOffer73x7,w73,freshOffer73x6]
      | skip =>
        have cc73:=band.cutAll73 (by omega)
        have p73G2048Pay73skipx1241a0n1M:=duo ⟨1141665067253812704673374555884482717559751072,1141665067253812704673374555884482717559751072,-1183505341049283811400198831726836908552484464,221902214951127286386605159169664068267676904,684699094288881606645186840745916167082472880,-906601291563731821971301487830868589019429784,-281935195915677535066940426940126317567740696,-8838138535530245256042355823165360000,2041060710323006637727020763986589061205472729,-44185327816960285122994445176656718704148480,16794580362226827381784852870326346194513920,113378360492500000937006308010083659072179154,-256684962814274026375129742065605279881502211,0,1106202539549807730552057539877922482213,36800059942528572806479051438527386227501831,16255770338180914873776732405699724880277514⟩ (0) ⟨by decide,by decide,by decide,by rw[heq];exact G2048Pay73skipx1241a0n1M⟩
        norm_num[Line53.total,Line53.offset] at p73G2048Pay73skipx1241a0n1M
        linarith only[hpp,b.p8,b.p9,b.p10,b.p11,b.p15,b.op1,b.bn,b.dn,b.tn,b.un,band.xx,p1,cut,hpp,minGain,feeGain,hard,usepayDrop72x1096a1r2,b.n0,b.n1,b.n3,cc73,p73G2048Pay73skipx1241a0n1M]
     ·cases sel with
      | psi =>
        have cc73:=band.cutAll73 (by omega)
        have w73:=drop72.1.2
        change 2*w2+10*(P:ℚ)≤28*((x 18-x 19)/2)+5*(x 15-2*x 19-4*((x 18-x 19)/2))+2*max 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) at w73
        rw[max_eq_right cut] at w73
        have freshOffer73x0:=duo ⟨5731513148,1026978682,-7119572322,862510029,4776679977,-5639174006,-777581898,0,170722704,6068054911,181754055,270170683,-2622126360,388978478,271307876,114336864,0⟩ 198981711 ⟨by decide,by decide,by decide,by exact anyG70s4h512 (by omega)⟩
        norm_num[Line53.total,Line53.offset] at freshOffer73x0
        have freshOffer73x5:=duo ⟨1771353450,1855393781,-1743325238,381148608,1058989629,-1440122238,-279789945,0,30901059,1144552644,26200349,39213121,-568803875,3449999826,56109577,0,8312594⟩ 45009703 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At2048x65_1⟩
        norm_num[Line53.total,Line53.offset] at freshOffer73x5
        linarith only[hpp,crs3,b.n0,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.bn,b.dn,b.tn,b.un,band.xx,p1,cut,hpp,fine2048,minGain,feeGain,cc73,w73,freshOffer73x0,freshOffer73x5]
      | aux =>
        have cc73:=band.cutAll73 (by omega)
        have f73:=drop72.1.1
        rw[max_eq_right cut] at f73
        have w73:=drop72.1.2
        change 2*w2+10*(P:ℚ)≤36*((x 18-x 19)/2)+5*(x 15-2*x 19-4*((x 18-x 19)/2)) at w73
        have freshOffer73x2:=prices ⟨29479599510,3000,-39999997000,-2725490300,40000000200,-37274509500,-2725490500,0,1767988613,120,2155979515,3040556861,-20775635626,10,1888317331,1201708367,1068955042⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay72PriceProofG25663x398taltr7 (by omega)⟩
        norm_num[Line53.total,Line53.offset] at freshOffer73x2
        have freshOffer73x7:=prices ⟨40000003000,3000,-39999997000,88934313,40000000200,-40000000000,-6507722432,0,3026760675,120,2697374684,4038209600,-18266398565,10,1307830546,4346084727,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay72PriceProofG25663x474taltr5 (by omega)⟩
        norm_num[Line53.total,Line53.offset] at freshOffer73x7
        have freshOffer73x6:=duo ⟨1747274793,1863424263,-1750922369,562530500,883859351,-1446373851,-61775602,0,284356019,1161911176,26314014,39399667,-795637039,3488433626,56366419,45718266,5147967⟩ 25812724 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At2048x65_3⟩
        norm_num[Line53.total,Line53.offset] at freshOffer73x6
        linarith only[hpp,crs3,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.dn,b.tn,b.un,band.xx,p1,hpp,fine2048,minGain,cc73,f73,freshOffer73x2,freshOffer73x7,w73,freshOffer73x6]
      | skip =>
        have cc73:=band.cutAll73 (by omega)
        have f73:=drop72.1.1
        rw[max_eq_right cut] at f73
        have p73G2048Pay73skipx1241a0n1M:=duo ⟨1141665067253812704673374555884482717559751072,1141665067253812704673374555884482717559751072,-1183505341049283811400198831726836908552484464,221902214951127286386605159169664068267676904,684699094288881606645186840745916167082472880,-906601291563731821971301487830868589019429784,-281935195915677535066940426940126317567740696,-8838138535530245256042355823165360000,2041060710323006637727020763986589061205472729,-44185327816960285122994445176656718704148480,16794580362226827381784852870326346194513920,113378360492500000937006308010083659072179154,-256684962814274026375129742065605279881502211,0,1106202539549807730552057539877922482213,36800059942528572806479051438527386227501831,16255770338180914873776732405699724880277514⟩ (0) ⟨by decide,by decide,by decide,by rw[heq];exact G2048Pay73skipx1241a0n1M⟩
        norm_num[Line53.total,Line53.offset] at p73G2048Pay73skipx1241a0n1M
        have freshOffer73x2:=prices ⟨29479599510,3000,-39999997000,-2725490300,40000000200,-37274509500,-2725490500,0,1767988613,120,2155979515,3040556861,-20775635626,10,1888317331,1201708367,1068955042⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay72PriceProofG25663x398taltr7 (by omega)⟩
        norm_num[Line53.total,Line53.offset] at freshOffer73x2
        linarith only[hpp,crs3,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.dn,b.tn,b.un,band.xx,p1,hpp,fine2048,minGain,b.n3,cc73,f73,freshOffer73x2,p73G2048Pay73skipx1241a0n1M]
     ·cases sel with
      | psi =>
        have cc73:=band.cutAll73 (by omega)
        have w73:=drop72.1.2
        change 2*w2+10*(P:ℚ)≤28*((x 18-x 19)/2)+5*(x 15-2*x 19-4*((x 18-x 19)/2))+2*max 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) at w73
        rw[max_eq_right cut] at w73
        have freshOffer73x0:=duo ⟨5731513148,1026978682,-7119572322,862510029,4776679977,-5639174006,-777581898,0,170722704,6068054911,181754055,270170683,-2622126360,388978478,271307876,114336864,0⟩ 198981711 ⟨by decide,by decide,by decide,by exact anyG70s4h512 (by omega)⟩
        norm_num[Line53.total,Line53.offset] at freshOffer73x0
        have freshOffer73x5:=duo ⟨1771353450,1855393781,-1743325238,381148608,1058989629,-1440122238,-279789945,0,30901059,1144552644,26200349,39213121,-568803875,3449999826,56109577,0,8312594⟩ 45009703 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At2048x65_1⟩
        norm_num[Line53.total,Line53.offset] at freshOffer73x5
        linarith only[hpp,crs3,b.n0,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.bn,b.dn,b.tn,b.un,band.xx,p1,cut,hpp,fine2048,minGain,feeGain,cc73,w73,freshOffer73x0,freshOffer73x5]
      | aux =>
        have cc73:=band.cutAll73 (by omega)
        have f73:=drop72.1.1
        rw[max_eq_right cut] at f73
        have w73:=drop72.1.2
        change 2*w2+10*(P:ℚ)≤36*((x 18-x 19)/2)+5*(x 15-2*x 19-4*((x 18-x 19)/2)) at w73
        have freshOffer73x2:=prices ⟨29479599510,3000,-39999997000,-2725490300,40000000200,-37274509500,-2725490500,0,1767988613,120,2155979515,3040556861,-20775635626,10,1888317331,1201708367,1068955042⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay72PriceProofG25663x398taltr7 (by omega)⟩
        norm_num[Line53.total,Line53.offset] at freshOffer73x2
        have freshOffer73x7:=prices ⟨40000003000,3000,-39999997000,88934313,40000000200,-40000000000,-6507722432,0,3026760675,120,2697374684,4038209600,-18266398565,10,1307830546,4346084727,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay72PriceProofG25663x474taltr5 (by omega)⟩
        norm_num[Line53.total,Line53.offset] at freshOffer73x7
        have freshOffer73x6:=duo ⟨1747274793,1863424263,-1750922369,562530500,883859351,-1446373851,-61775602,0,284356019,1161911176,26314014,39399667,-795637039,3488433626,56366419,45718266,5147967⟩ 25812724 ⟨by decide,by decide,by decide,by rw[heq];exact cLocalG256At2048x65_3⟩
        norm_num[Line53.total,Line53.offset] at freshOffer73x6
        linarith only[hpp,crs3,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.dn,b.tn,b.un,band.xx,p1,hpp,fine2048,minGain,cc73,f73,freshOffer73x2,freshOffer73x7,w73,freshOffer73x6]
      | skip =>
        have cc73:=band.cutAll73 (by omega)
        have f73:=drop72.1.1
        rw[max_eq_right cut] at f73
        have p73G2048Pay73skipx1241a0n1M:=duo ⟨1141665067253812704673374555884482717559751072,1141665067253812704673374555884482717559751072,-1183505341049283811400198831726836908552484464,221902214951127286386605159169664068267676904,684699094288881606645186840745916167082472880,-906601291563731821971301487830868589019429784,-281935195915677535066940426940126317567740696,-8838138535530245256042355823165360000,2041060710323006637727020763986589061205472729,-44185327816960285122994445176656718704148480,16794580362226827381784852870326346194513920,113378360492500000937006308010083659072179154,-256684962814274026375129742065605279881502211,0,1106202539549807730552057539877922482213,36800059942528572806479051438527386227501831,16255770338180914873776732405699724880277514⟩ (0) ⟨by decide,by decide,by decide,by rw[heq];exact G2048Pay73skipx1241a0n1M⟩
        norm_num[Line53.total,Line53.offset] at p73G2048Pay73skipx1241a0n1M
        have freshOffer73x2:=prices ⟨29479599510,3000,-39999997000,-2725490300,40000000200,-37274509500,-2725490500,0,1767988613,120,2155979515,3040556861,-20775635626,10,1888317331,1201708367,1068955042⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay72PriceProofG25663x398taltr7 (by omega)⟩
        norm_num[Line53.total,Line53.offset] at freshOffer73x2
        linarith only[hpp,crs3,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.dn,b.tn,b.un,band.xx,p1,hpp,fine2048,minGain,b.n3,cc73,f73,freshOffer73x2,p73G2048Pay73skipx1241a0n1M]
  intro j l g jn jt jo ln lm gn gm failureB
  have failure:-341516128000+1100000*x 1+20000*back+3863250*x 4+1413000*x 5-1336750*x 6-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j-8100000*l+12000000*g≤0:=by linarith only[failureB,boost0]
  refine ⟨?_,?_⟩
  ·exact firstLine70 j l g jn jt jo ln lm gn gm failureB
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.tn,b.n3,b.p14,b.p15,b.p16,b.op1,b.dn,b.un,b.sn,b.ht,b.ha,b.hb,b.r0,b.r4,b.r6,fit65.range,pp,mn,band.cap,band.cc,band.xx,p1,q0,jt,ln,lm,gn,failure,fee]
   ·rw[max_eq_right cut] at fee
    linarith only[b.tn,b.n3,b.p8,b.p11,b.p14,b.p15,b.op1,b.dn,b.un,b.sn,b.ha,b.hb,b.r4,fit65.range,pp,mn,band.cap,band.cc,band.xx,p1,q0,jt,ln,lm,gn,failure,fee,cut]
