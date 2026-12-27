import ProximityPrize.SubmissionBinaryLower.StableGuard72
import ProximityPrize.SubmissionBinaryLower.JetRatesFinal72
import ProximityPrize.SubmissionBinaryLower.BranchG128Cert0x66
import ProximityPrize.SubmissionBinaryLower.Fits72
import ProximityPrize.SubmissionBinaryLower.ScoreGUpper70
import ProximityPrize.SubmissionBinaryLower.ScoreSiteG128x60
import ProximityPrize.SubmissionBinaryLower.SourceBounds72
import ProximityPrize.SubmissionBinaryLower.StrongExtraG72
import ProximityPrize.SubmissionBinaryLower.TriBands72
import ProximityPrize.SubmissionBinaryLower.Price71
import ProximityPrize.SubmissionBinaryLower.LocalPay71PriceProofG25663x252
import ProximityPrize.SubmissionBinaryLower.LocalPay71PriceProofG25663x312
import ProximityPrize.SubmissionBinaryLower.LocalPay71PriceProofG25663x97y0r12
import ProximityPrize.SubmissionBinaryLower.AnyGPsi70
import ProximityPrize.SubmissionBinaryLower.AnyGAux70
import ProximityPrize.SubmissionBinaryLower.Pay69PriceProofG25663N4
import ProximityPrize.SubmissionBinaryLower.AffineLocal0x68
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

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 45000000
set_option maxRecDepth 7200
private def WitG256New70 (sel:FifthJet.Trial) (P:ℤ) (db dt back δ R z K U y low b v a:ℚ):Prop:=
 ∃ (j c x S W:ℚ),Band53 P z y j c x∧Fee53 .g z y (8*z+2*K-4*U-4*R) S ∧
  (∀ d:Line53,Eligible53 .g P d → 0≤d.total P db dt back δ R z K U y low b v a j c x S) ∧
  MixFee62 sel z y (8*z+2*K-4*U-4*R) W ∧
  ∀ (d:Line53) (C:ℤ),MixEligible62 sel P d C → 0≤d.total P db dt back δ R z K U y low b v a j c x S + C*W

private def PriceG256New70 (t n m v db dt du ix back:ℚ):Prop:=
 ∀j l g:ℚ,0≤ j → j≤dt → j≤m → 0≤ l → l≤n → 0≤ g → g≤db→
   -340868128000+1100000*t+20000*back+3863250*n+1413000*m-1336750*v-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j-8100000*l+12000000*g≤0 →
   (1384613170649856-4398279200*t-80038240*back-3046649318*n-5673928600*m+5315231162*v-7225152160*db-1284435840*dt+4478317440*du-6403059200*ix-17925441118*j-12200000000*l+20840000000*g<0 ∨
    1284076797476992-4080424400*t-87101680*back-2577184851*n-2789394400*m+4978354149*v-7862777960*db-2103794880*dt+4167526080*du-6968134400*ix-19906763251*j-12200000000*l+20840000000*g<0 ∨
    1384613170649856-4398279200*t-80038240*back-5478925358*n-5673928600*m+5315231162*v-7225152160*db-1284435840*dt+4478317440*du-6403059200*ix-17925546518*j-7600000000*l+20840000000*g<0 ∨
    1200856251791488-3807119600*t-93175120*back-2173094689*n-3814346440*m+4687838271*v-8411034840*db-2808313920*dt+3900294720*du-7454009600*ix-17745870769*j-12200000000*l+20840000000*g<0 ∨
    1111233166107264-3503538800*t-99921360*back-1729438377*n-2868127840*m+4375527543*v-9020027000*db-3590877760*dt+3603460160*du-7993708800*ix-17109353017*j-12200000000*l+20840000000*g<0 ∨
    1314669249190016-4178553200*t-84921040*back-2717975113*n-4976208520*m+5074039447*v-7665929200*db-1850840640*dt+4263474240*du-6793683200*ix-18059411353*j-12200000000*l+20840000000*g<0)


/-- The joint degree bounds at height 256, grouped by the requested fees. -/
private theorem bandCharge256x72 {z y j c x:ℚ} (band:Band53 256 z y j c x):
  5*j≤2*y+24 ∧
  ((y≤4608∧13*j≤4*y) ∨
    (5120≤y)) ∧
  ((y≤2560∧7*j≤y) ∨
    (3072≤y∧y≤4608∧5*j+1940≤2*y) ∨
    (5120≤y)) ∧
  ((y=512∧j≤1∧z=0∧c≤0∧x≤0) ∨
    (1024≤y∧y≤2560∧7*j≤y∧45*j+4096≤8*y) ∨
    (3072≤y∧y≤4608∧5*j+1940≤2*y) ∨
    (5120≤y)):=by
 have zn:=band.zn
 have mn:=band.mn
 norm_num at mn
 have fine:=band.fine256 (by decide)
 have two: (y=512∧j≤1∧z=0∧c≤0∧x≤0) ∨
    (1024≤y∧y≤2560∧7*j≤y∧45*j+4096≤8*y) ∨
    (3072≤y∧y≤4608∧5*j+1940≤2*y) ∨
    (5120≤y):=by
  rcases band.p256 rfl with a|a|a|a|a|a|a
  ·exact .inl a
  ·exact .inr (.inl ⟨by linarith only[a],by linarith only[a],by linarith only[a],by linarith only[a]⟩)
  ·exact .inr (.inl ⟨by linarith only[a],by linarith only[a],by linarith only[a],by linarith only[a]⟩)
  ·exact .inr (.inl ⟨by linarith only[a],by linarith only[a],by linarith only[a],by linarith only[a]⟩)
  ·exact .inr (.inr (.inl ⟨by linarith only[a],by linarith only[a],by linarith only[a]⟩))
  ·exact .inr (.inr (.inl ⟨by linarith only[a],by linarith only[a],by linarith only[a]⟩))
  ·exact .inr (.inr (.inr a))
 have one: (y≤2560∧7*j≤y) ∨
    (3072≤y∧y≤4608∧5*j+1940≤2*y) ∨
    (5120≤y):=by
  rcases two with a|a|a
  ·exact .inl ⟨by linarith only[a],by linarith only[a]⟩
  ·exact .inl ⟨a.2.1,a.2.2.1⟩
  exact .inr a
 have small: (y≤4608∧13*j≤4*y) ∨
    (5120≤y):=by
  rcases band.p256 rfl with a|a|a|a|a|a|a
  ·exact .inl ⟨by linarith only[a],by linarith only[a]⟩
  ·exact .inl ⟨by linarith only[a],by linarith only[a]⟩
  ·exact .inl ⟨by linarith only[a],by linarith only[a]⟩
  ·exact .inl ⟨by linarith only[a],by linarith only[a]⟩
  ·exact .inl ⟨by linarith only[a],by linarith only[a]⟩
  ·exact .inl ⟨by linarith only[a],by linarith only[a]⟩
  ·exact .inr a
 refine ⟨?_,small,one,two⟩
 rcases small with a|a
 ·linarith only[a,mn,zn]
 ·linarith only[a,mn,fine]

set_option maxHeartbeats 45000000 in
private theorem jetPrice256x72 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard72 x z) (fit65:Fits72 x z) (src:SourceBounds72 x z)
 (fan72:10000000*x 1+22114247*x 4+11055568*x 5-11050377*x 6-1111269*z <2805127363175)
 (low:x 4+x 5≤19000) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<281065840378) (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowI x) (le:lossE x)
 (w:TriWitness72 256 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):
 Price71 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
  have b:=mv.base53
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨mode,sel,joint,cr,xr,sr,w2,v2,band,fee,prices,mfee,duo,jet,large,triple⟩:=w
  obtain ⟨slim,coarse0,coarse1,coarse2⟩:=bandCharge256x72 band
  have mn:=band.mn
  norm_num at mn
  simp only[Fee53] at fee
  have fine256:=band.fine256 (by decide)
  have oldG0:=prices ⟨251506889,109817879,-415363707,91490545,116191358,-188305586,-57079708,0,3264103,113197927,0,5000000000,-59936693,20,5566440,0,4250860⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteG128x0x60 (by decide)⟩
  norm_num[Line53.total,Line53.offset] at oldG0
  have oldG4:=prices ⟨73296875,31644963,-40885418,9973636,23064221,-11448876,-11202962,-5930454,705127,50,0,5000000000,-7159767,20,899566,0,395728⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact planG128gapx66 (by decide)⟩
  norm_num[Line53.total,Line53.offset] at oldG4
  have oldG6:=prices ⟨17730337,17787734,-16708074,3629808,10175181,-13804390,-2802598,0,386645,50,251154,2211314,-5329808,20,506365,96331,335045⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pointG256_2_63⟩
  norm_num[Line53.total,Line53.offset] at oldG6
  have oldG12:=prices ⟨1003615034,401807687,-564456898,206027533,260852255,-466879188,-124362507,0,7269733,50,0,150000500,-139195225,0,13512666,228177,9384453⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact stableG128_0_63 (by decide)⟩
  norm_num[Line53.total,Line53.offset] at oldG12
  have oldG13:=prices ⟨8044652534,5578096649,-15689365966,3440637817,4404050526,-7844684103,-2137440352,1000,132991214,4998697468,0,960,-2303086640,2120,216744797,303386,160701839⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rG256y60p1 (by decide)⟩
  norm_num[Line53.total,Line53.offset] at oldG13
  have oldG14:=prices ⟨612222,321897,-615705,150000,358553,-363201,-103513,2,22446,7,9255,64581,-193674,17,19421,12756,8647⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rG256a62p0 (by decide)⟩
  norm_num[Line53.total,Line53.offset] at oldG14
  have oldG17:=prices ⟨5062281047,4530750429,-4448158303,1579597192,2014714323,-3594311115,-974329748,0,65587260,2296515264,0,200,-1067524241,10,102286362,0,73153222⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71PriceProofG25663x478gen71s0r17 (by decide)⟩
  norm_num[Line53.total,Line53.offset] at oldG17
  have oldG19:=prices ⟨31204381,15602316,-24569925,5404605,6880958,-12284962,-3327712,0,225234,16163223,0,5000000000,-3652927,20,350285,0,250204⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact Join70G128u147big (by decide)⟩
  norm_num[Line53.total,Line53.offset] at oldG19
  have oldG20:=prices ⟨31203934204,15601968602,-24570021570,5381490481,6903537804,-12285012285,-3338924790,0,230528927,8084015582,0,100000006000,-3639736110,16012,350090408,0,248820053⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact quota70g147h256three⟩
  norm_num[Line53.total,Line53.offset] at oldG20
  constructor
  ·right
   rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.n0,b.n1,b.n3,b.p9,b.p15,b.p16,b.un,b.sn,b.ha,b.r0,b.r3,b.r4,b.r6,gate.short41b,gate.crossFour68,band.cc,mn,band.cap,band.xx,oldG12,oldG13,oldG20,fee]
   ·rw[max_eq_right cut] at fee
    linarith only[b.n0,b.n1,b.n3,b.p8,b.p9,b.p15,b.un,b.r0,b.r3,b.r4,gate.short41b,gate.crossFour68,band.cc,mn,band.cap,band.xx,oldG12,oldG13,oldG20,fee,cut]
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.n1,b.n3,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.dn,b.tn,b.un,gate.short41b,gate.cross15,mv.core.plain53.r0,band.cc,mn,band.cap,band.xx,oldG13,fee]
   ·rw[max_eq_right cut] at fee
    linarith only[b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.dn,b.tn,b.un,gate.short41b,gate.cross15,band.cc,mn,band.cap,band.xx,band.zn,oldG13,fee]
  ·intro eqdb eqdt eqdu eqix
   rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    cases sel with
    | psi =>
     simp only[MixFee62] at mfee
     rw[max_eq_left cut] at mfee
     have ratepsi2:=duo ⟨1644287223,1205619114,-1731864888,341603337,1030828795,-1372416132,-255178212,0,29879241,5000,27888327,41086914,-554391906,100,55291951,0,5504135⟩ 47282147 ⟨by decide,by decide,by decide,by exact cashG256x68p6cace8e338⟩
     norm_num[Line53.total,Line53.offset] at ratepsi2
     cases mode with
     | e =>
      simp only[jetFee72] at jet
      have payG256e472H:=triple _ _ _ (payG256e472)
      norm_num[Line53.total,Line53.offset] at payG256e472H
      have payG256eUnit72H:=triple _ _ _ (payG256eUnit72)
      norm_num[Line53.total,Line53.offset] at payG256eUnit72H
      rcases coarse1 with coarse1|coarse1|coarse1
      ·linarith only[b.n0,b.n1,b.n3,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.dn,mv.core.plain53.r0,band.cc,mn,oldG19,fee,mfee,eqdt,eqdu,jet,payG256eUnit72H,coarse1]
      ·linarith only[b.n0,b.n1,b.n3,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.dn,b.tn,b.un,mv.core.plain53.r0,band.cc,oldG17,fee,mfee,jet,payG256e472H,payG256eUnit72H,coarse1]
      ·linarith only[b.n0,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.dn,b.tn,b.un,mv.core.plain53.r0,band.cc,mn,band.xx,ratepsi2,oldG6,oldG20,slim,fee,mfee,jet,payG256e472H,coarse1]
     | d =>
      simp only[jetFee72] at jet
      have payG256d472H:=triple _ _ _ (payG256d472)
      norm_num[Line53.total,Line53.offset] at payG256d472H
      have payG256dUnit72H:=triple _ _ _ (payG256dUnit72)
      norm_num[Line53.total,Line53.offset] at payG256dUnit72H
      rcases coarse0 with coarse0|coarse0
      ·linarith only[b.n0,b.n1,b.n3,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.dn,b.tn,b.un,mv.core.plain53.r0,band.cc,mn,band.xx,fee,mfee,payG256d472H,payG256dUnit72H,coarse0]
      ·linarith only[b.n0,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.dn,b.tn,b.un,mv.core.plain53.r0,band.cc,mn,band.xx,ratepsi2,oldG6,oldG20,slim,fee,mfee,payG256d472H,coarse0]
     | z =>
      simp only[jetFee72] at jet
      have payG256z72H:=triple _ _ _ (payG256z72)
      norm_num[Line53.total,Line53.offset] at payG256z72H
      linarith only[b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p17,b.dn,b.un,band.cc,band.cap,band.xx,fine256,oldG12,oldG20,fee,mfee,payG256z72H]
    | aux =>
     simp only[MixFee62] at mfee
     have rateaux12:=duo ⟨11760540692,2838935792,-11999997000,3717970742,6730374691,-4174068165,-287126915,-22,1580634004,5000,279073494,412740314,-5969817464,922269342,460913825,532142872,24896271⟩ 153711540 ⟨by decide,by decide,by decide,by exact anyG70s5h256 (by decide)⟩
     norm_num[Line53.total,Line53.offset] at rateaux12
     have rateaux17:=duo ⟨358362232,250819430,-349537901,114112800,172759064,-286855864,-17355980,0,37665050,5000,5835646,14378479,-152724508,23005404,11664559,11847343,1446332⟩ 3834217 ⟨by decide,by decide,by decide,by exact cashG256x68p7a65db1022⟩
     norm_num[Line53.total,Line53.offset] at rateaux17
     have rateaux23:=duo ⟨1786530609,1774262010,-1666524191,549333572,827609269,-1376935820,-71822755,0,288792096,2007464843,25051154,242329667,-746770184,156095136,48030165,36859206,5985230⟩ 26014189 ⟨by decide,by decide,by decide,by exact cLocalG256At256x65_6⟩
     norm_num[Line53.total,Line53.offset] at rateaux23
     linarith only[b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.dn,b.un,gate.crossFour68,band.cc,mn,band.xx,rateaux12,rateaux17,oldG13,rateaux23,oldG20,slim,fee,mfee,eqdt]
    | skip =>
     simp only[MixFee62] at mfee
     have rateskip18:=duo ⟨1791803465,1772503458,-1664860536,354516375,1021057458,-1375566813,-426599404,0,131206233,2751133676,25026263,166320062,-392746786,10000,1525607,45917918,27655400⟩ 0 ⟨by decide,by decide,by decide,by exact cLocalG256At256x65_4⟩
     norm_num[Line53.total,Line53.offset] at rateskip18
     have rateskip19:=duo ⟨1726137347,1178321251,-1706040105,308905305,1042275835,-1351165141,-411672558,0,124931685,5000,27501945,40816631,-392002642,100,894040,52558944,25639517⟩ 0 ⟨by decide,by decide,by decide,by exact cashG256x68pb9177ed997⟩
     norm_num[Line53.total,Line53.offset] at rateskip19
     linarith only[b.n1,b.n3,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.dn,b.tn,b.un,mv.core.plain53.r0,band.cc,mn,band.cap,band.xx,oldG4,oldG13,rateskip18,rateskip19,oldG20,fee]
   ·rw[max_eq_right cut] at fee
    cases sel with
    | psi =>
     simp only[MixFee62] at mfee
     rw[max_eq_right cut] at mfee
     have ratepsi2:=duo ⟨1644287223,1205619114,-1731864888,341603337,1030828795,-1372416132,-255178212,0,29879241,5000,27888327,41086914,-554391906,100,55291951,0,5504135⟩ 47282147 ⟨by decide,by decide,by decide,by exact cashG256x68p6cace8e338⟩
     norm_num[Line53.total,Line53.offset] at ratepsi2
     cases mode with
     | e =>
      simp only[jetFee72] at jet
      have payG256e472H:=triple _ _ _ (payG256e472)
      norm_num[Line53.total,Line53.offset] at payG256e472H
      have payG256eUnit72H:=triple _ _ _ (payG256eUnit72)
      norm_num[Line53.total,Line53.offset] at payG256eUnit72H
      rcases coarse1 with coarse1|coarse1|coarse1
      ·linarith only[b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.dn,b.tn,b.un,band.cc,mn,oldG19,fee,cut,mfee,jet,payG256eUnit72H,coarse1]
      ·linarith only[b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.dn,b.tn,b.un,band.cc,mn,oldG17,fee,cut,mfee,jet,payG256e472H,coarse1]
      ·linarith only[b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.dn,b.tn,b.un,band.cc,mn,band.xx,ratepsi2,oldG6,oldG17,oldG20,slim,fee,mfee,coarse1]
     | d =>
      simp only[jetFee72] at jet
      have payG256d472H:=triple _ _ _ (payG256d472)
      norm_num[Line53.total,Line53.offset] at payG256d472H
      have payG256dUnit72H:=triple _ _ _ (payG256dUnit72)
      norm_num[Line53.total,Line53.offset] at payG256dUnit72H
      rcases coarse0 with coarse0|coarse0
      ·linarith only[b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.dn,b.tn,b.un,ri,band.cc,mn,band.xx,fee,mfee,payG256d472H,payG256dUnit72H,coarse0]
      ·linarith only[b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.dn,b.un,band.cc,mn,band.xx,oldG6,oldG17,oldG20,slim,fee,mfee,eqdt,payG256d472H,coarse0]
     | z =>
      simp only[jetFee72] at jet
      have payG256z72H:=triple _ _ _ (payG256z72)
      norm_num[Line53.total,Line53.offset] at payG256z72H
      linarith only[b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.dn,b.un,ri,band.cc,mn,band.cap,band.xx,fine256,oldG12,oldG20,fee,mfee,payG256z72H]
    | aux =>
     simp only[MixFee62] at mfee
     have rateaux12:=duo ⟨11760540692,2838935792,-11999997000,3717970742,6730374691,-4174068165,-287126915,-22,1580634004,5000,279073494,412740314,-5969817464,922269342,460913825,532142872,24896271⟩ 153711540 ⟨by decide,by decide,by decide,by exact anyG70s5h256 (by decide)⟩
     norm_num[Line53.total,Line53.offset] at rateaux12
     have rateaux17:=duo ⟨358362232,250819430,-349537901,114112800,172759064,-286855864,-17355980,0,37665050,5000,5835646,14378479,-152724508,23005404,11664559,11847343,1446332⟩ 3834217 ⟨by decide,by decide,by decide,by exact cashG256x68p7a65db1022⟩
     norm_num[Line53.total,Line53.offset] at rateaux17
     have rateaux23:=duo ⟨1786530609,1774262010,-1666524191,549333572,827609269,-1376935820,-71822755,0,288792096,2007464843,25051154,242329667,-746770184,156095136,48030165,36859206,5985230⟩ 26014189 ⟨by decide,by decide,by decide,by exact cLocalG256At256x65_6⟩
     norm_num[Line53.total,Line53.offset] at rateaux23
     linarith only[b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.dn,b.tn,b.un,gate.crossFour68,band.cc,mn,band.xx,rateaux12,rateaux17,oldG13,rateaux23,oldG20,slim,fee,mfee]
    | skip =>
     simp only[MixFee62] at mfee
     have rateskip18:=duo ⟨1791803465,1772503458,-1664860536,354516375,1021057458,-1375566813,-426599404,0,131206233,2751133676,25026263,166320062,-392746786,10000,1525607,45917918,27655400⟩ 0 ⟨by decide,by decide,by decide,by exact cLocalG256At256x65_4⟩
     norm_num[Line53.total,Line53.offset] at rateskip18
     have rateskip19:=duo ⟨1726137347,1178321251,-1706040105,308905305,1042275835,-1351165141,-411672558,0,124931685,5000,27501945,40816631,-392002642,100,894040,52558944,25639517⟩ 0 ⟨by decide,by decide,by decide,by exact cashG256x68pb9177ed997⟩
     norm_num[Line53.total,Line53.offset] at rateskip19
     linarith only[b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.dn,b.tn,b.un,band.cc,mn,band.cap,band.xx,oldG4,oldG13,rateskip18,rateskip19,oldG20,fee,cut]
  intro j l g jn hn jn1 ln l1 gn gd hbad
  refine ⟨?_,?_⟩
  ·by_contra fail
   push Not at fail
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5⟩:=fail
   rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    cases sel with
    | psi =>
     simp only[MixFee62] at mfee
     rw[max_eq_left cut] at mfee
     have ratepsi2:=duo ⟨1644287223,1205619114,-1731864888,341603337,1030828795,-1372416132,-255178212,0,29879241,5000,27888327,41086914,-554391906,100,55291951,0,5504135⟩ 47282147 ⟨by decide,by decide,by decide,by exact cashG256x68p6cace8e338⟩
     norm_num[Line53.total,Line53.offset] at ratepsi2
     cases mode with
     | e =>
      simp only[jetFee72] at jet
      have payG256e472H:=triple _ _ _ (payG256e472)
      norm_num[Line53.total,Line53.offset] at payG256e472H
      have payG256e72H:=triple _ _ _ (payG256e72)
      norm_num[Line53.total,Line53.offset] at payG256e72H
      have payG256eUnit72H:=triple _ _ _ (payG256eUnit72)
      norm_num[Line53.total,Line53.offset] at payG256eUnit72H
      rcases coarse1 with coarse1|coarse1|coarse1
      ·linarith only[b.n0,b.n1,b.n3,b.p9,b.p14,b.p15,b.p16,b.dn,b.sn,b.ha,b.r0,b.r3,b.r4,b.r6,u0,band.cc,mn,fee,mfee,jn,l1,gn,hbad,bad4,jet,payG256e72H,payG256eUnit72H,coarse1]
      ·linarith only[b.n0,b.n1,b.n3,b.p9,b.p14,b.p15,b.p16,b.dn,b.sn,b.ha,b.r0,b.r3,b.r4,b.r6,u0,band.cc,band.xx,oldG6,oldG17,fee,mfee,jn,l1,gn,hbad,bad4,jet,payG256e472H,coarse1]
      ·linarith only[b.n0,b.n1,b.n3,b.p8,b.p9,b.p14,b.p15,b.p16,b.dn,b.r0,b.r3,b.r4,b.r6,u0,band.cc,band.xx,fine256,oldG6,fee,mfee,jn,l1,gn,hbad,bad4,jet,payG256e472H,coarse1]
     | d =>
      simp only[jetFee72] at jet
      have payG256d472H:=triple _ _ _ (payG256d472)
      norm_num[Line53.total,Line53.offset] at payG256d472H
      have payG256d72H:=triple _ _ _ (payG256d72)
      norm_num[Line53.total,Line53.offset] at payG256d72H
      have payG256dUnit72H:=triple _ _ _ (payG256dUnit72)
      norm_num[Line53.total,Line53.offset] at payG256dUnit72H
      rcases coarse2 with coarse2|coarse2|coarse2|coarse2
      ·linarith only[b.n0,b.n1,b.n3,b.p9,b.p10,b.p14,b.p15,b.p16,b.dn,b.r0,b.r3,b.r4,b.r6,u0,fee,mfee,jn,l1,gn,hbad,bad4,payG256d72H,payG256dUnit72H,coarse2]
      ·linarith only[b.n0,b.n1,b.n3,b.p8,b.p9,b.p14,b.p15,b.p16,b.dn,b.r0,b.r3,b.r4,b.r6,u0,band.cc,band.xx,fee,mfee,jn,l1,gn,hbad,bad4,payG256d72H,payG256dUnit72H,coarse2]
      ·linarith only[b.n0,b.n1,b.n3,b.p8,b.p9,b.p14,b.p15,b.p16,b.dn,b.r0,b.r3,b.r4,b.r6,u0,band.cc,band.xx,fee,mfee,jn,l1,gn,hbad,bad4,payG256d472H,payG256dUnit72H,coarse2]
      ·linarith only[b.n0,b.n3,b.p8,b.p9,b.p14,b.p15,b.p16,b.dn,b.r0,b.r3,b.r4,b.r6,u0,band.cc,band.xx,ratepsi2,oldG6,slim,fee,mfee,jn,l1,gn,hbad,bad4,payG256d472H,coarse2]
     | z =>
      simp only[jetFee72] at jet
      have payG256z72H:=triple _ _ _ (payG256z72)
      norm_num[Line53.total,Line53.offset] at payG256z72H
      linarith only[b.n0,b.n1,b.n3,b.p9,b.p10,b.p14,b.p15,b.p16,b.dn,b.r0,b.r3,b.r4,b.r6,u0,band.cc,band.cap,band.xx,fine256,oldG12,oldG20,fee,mfee,jn,l1,hbad,bad4,payG256z72H]
    | aux =>
     simp only[MixFee62] at mfee
     have rateaux17:=duo ⟨358362232,250819430,-349537901,114112800,172759064,-286855864,-17355980,0,37665050,5000,5835646,14378479,-152724508,23005404,11664559,11847343,1446332⟩ 3834217 ⟨by decide,by decide,by decide,by exact cashG256x68p7a65db1022⟩
     norm_num[Line53.total,Line53.offset] at rateaux17
     have rateaux23:=duo ⟨1786530609,1774262010,-1666524191,549333572,827609269,-1376935820,-71822755,0,288792096,2007464843,25051154,242329667,-746770184,156095136,48030165,36859206,5985230⟩ 26014189 ⟨by decide,by decide,by decide,by exact cLocalG256At256x65_6⟩
     norm_num[Line53.total,Line53.offset] at rateaux23
     have payG256aux72H:=triple _ _ _ (payG256aux72 (mode:=mode))
     norm_num[Line53.total,Line53.offset] at payG256aux72H
     rcases coarse0 with coarse0|coarse0
     ·linarith only[b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p14,b.p15,b.p16,b.dn,b.r0,b.r3,b.r6,u0,band.cc,mn,band.xx,rateaux23,fee,mfee,jn,l1,gd,hbad,bad4,payG256aux72H,coarse0]
     ·linarith only[b.n0,b.n1,b.n3,b.p9,b.p10,b.p14,b.p15,b.p16,b.dn,b.r0,b.r3,b.r4,b.r6,u0,band.cc,band.xx,rateaux17,slim,fee,mfee,jn,l1,gn,hbad,bad3,payG256aux72H,coarse0]
    | skip =>
     simp only[MixFee62] at mfee
     have rateskip18:=duo ⟨1791803465,1772503458,-1664860536,354516375,1021057458,-1375566813,-426599404,0,131206233,2751133676,25026263,166320062,-392746786,10000,1525607,45917918,27655400⟩ 0 ⟨by decide,by decide,by decide,by exact cLocalG256At256x65_4⟩
     norm_num[Line53.total,Line53.offset] at rateskip18
     have rateskip19:=duo ⟨1726137347,1178321251,-1706040105,308905305,1042275835,-1351165141,-411672558,0,124931685,5000,27501945,40816631,-392002642,100,894040,52558944,25639517⟩ 0 ⟨by decide,by decide,by decide,by exact cashG256x68pb9177ed997⟩
     norm_num[Line53.total,Line53.offset] at rateskip19
     have rateskip20:=duo ⟨30000003000,8682503021,-29999997000,-5026127994,30000008000,-13708636015,-5026135994,0,3873538210,30000005000,1747510708,2230605376,-11277072138,30000000100,0,541523030,1072501005⟩ 0 ⟨by decide,by decide,by decide,by exact pay71PriceProofG25663x354⟩
     norm_num[Line53.total,Line53.offset] at rateskip20
     linarith only[b.n1,b.n3,b.p8,b.p11,b.p15,b.p16,b.dn,b.tn,b.sn,b.ha,b.hb,b.ixn,b.r6,u0,band.cc,mn,band.cap,band.xx,rateskip18,rateskip19,rateskip20,fee,jn,l1,gd,hbad,bad4]
   ·rw[max_eq_right cut] at fee
    cases sel with
    | psi =>
     simp only[MixFee62] at mfee
     rw[max_eq_right cut] at mfee
     have ratepsi2:=duo ⟨1644287223,1205619114,-1731864888,341603337,1030828795,-1372416132,-255178212,0,29879241,5000,27888327,41086914,-554391906,100,55291951,0,5504135⟩ 47282147 ⟨by decide,by decide,by decide,by exact cashG256x68p6cace8e338⟩
     norm_num[Line53.total,Line53.offset] at ratepsi2
     cases mode with
     | e =>
      simp only[jetFee72] at jet
      have payG256e472H:=triple _ _ _ (payG256e472)
      norm_num[Line53.total,Line53.offset] at payG256e472H
      have payG256e72H:=triple _ _ _ (payG256e72)
      norm_num[Line53.total,Line53.offset] at payG256e72H
      have payG256eUnit72H:=triple _ _ _ (payG256eUnit72)
      norm_num[Line53.total,Line53.offset] at payG256eUnit72H
      rcases coarse0 with coarse0|coarse0
      ·linarith only[b.n0,b.n1,b.n3,b.p8,b.p9,b.p15,b.dn,b.r0,b.r3,b.r4,ri,u0,band.cc,mn,fee,mfee,jn,l1,gn,hbad,bad4,jet,payG256e472H,payG256e72H,payG256eUnit72H,coarse0]
      ·linarith only[b.n0,b.n1,b.n3,b.p8,b.p9,b.p15,b.dn,b.r0,b.r3,b.r4,ri,u0,band.cc,mn,ratepsi2,slim,fee,mfee,jn,l1,gn,hbad,bad4,jet,payG256e472H,coarse0]
     | d =>
      simp only[jetFee72] at jet
      have payG256d472H:=triple _ _ _ (payG256d472)
      norm_num[Line53.total,Line53.offset] at payG256d472H
      have payG256d72H:=triple _ _ _ (payG256d72)
      norm_num[Line53.total,Line53.offset] at payG256d72H
      have payG256dUnit72H:=triple _ _ _ (payG256dUnit72)
      norm_num[Line53.total,Line53.offset] at payG256dUnit72H
      rcases coarse2 with coarse2|coarse2|coarse2|coarse2
      ·linarith only[b.n0,b.n1,b.n3,b.p8,b.p9,b.p15,b.dn,b.r0,b.r3,b.r4,u0,band.zn,fee,cut,mfee,jn,l1,gn,hbad,bad4,payG256d72H,payG256dUnit72H,coarse2]
      ·linarith only[b.n0,b.n1,b.n3,b.p8,b.p9,b.p15,b.dn,b.r0,b.r3,b.r4,ri,u0,band.cc,band.xx,fee,mfee,jn,l1,gn,hbad,bad4,payG256d472H,payG256d72H,payG256dUnit72H,coarse2]
      ·linarith only[b.n0,b.n1,b.n3,b.p8,b.p9,b.p15,b.dn,b.r0,b.r3,b.r4,u0,band.cc,band.xx,band.zn,oldG17,fee,mfee,jn,l1,gn,hbad,bad4,payG256d472H,payG256dUnit72H,coarse2]
      ·linarith only[b.n0,b.n3,b.p8,b.p9,b.p14,b.p15,b.dn,b.r0,b.r3,b.r4,u0,band.cc,band.xx,ratepsi2,oldG6,oldG17,slim,fee,mfee,jn,l1,gn,hbad,bad4,payG256d472H,coarse2]
     | z =>
      simp only[jetFee72] at jet
      have payG256z72H:=triple _ _ _ (payG256z72)
      norm_num[Line53.total,Line53.offset] at payG256z72H
      linarith only[b.n0,b.n1,b.n3,b.p9,b.p10,b.p14,b.p15,b.dn,b.r3,b.r4,ri,u0,band.cc,band.cap,band.xx,fine256,oldG12,oldG20,fee,mfee,jn,l1,hbad,bad4,payG256z72H]
    | aux =>
     simp only[MixFee62] at mfee
     have rateaux17:=duo ⟨358362232,250819430,-349537901,114112800,172759064,-286855864,-17355980,0,37665050,5000,5835646,14378479,-152724508,23005404,11664559,11847343,1446332⟩ 3834217 ⟨by decide,by decide,by decide,by exact cashG256x68p7a65db1022⟩
     norm_num[Line53.total,Line53.offset] at rateaux17
     have rateaux23:=duo ⟨1786530609,1774262010,-1666524191,549333572,827609269,-1376935820,-71822755,0,288792096,2007464843,25051154,242329667,-746770184,156095136,48030165,36859206,5985230⟩ 26014189 ⟨by decide,by decide,by decide,by exact cLocalG256At256x65_6⟩
     norm_num[Line53.total,Line53.offset] at rateaux23
     have payG256aux72H:=triple _ _ _ (payG256aux72 (mode:=mode))
     norm_num[Line53.total,Line53.offset] at payG256aux72H
     linarith only[b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p15,b.dn,b.r0,b.r3,u0,band.cc,mn,band.xx,rateaux17,rateaux23,slim,fee,cut,mfee,jn,l1,gd,hbad,bad4,payG256aux72H]
    | skip =>
     simp only[MixFee62] at mfee
     have rateskip18:=duo ⟨1791803465,1772503458,-1664860536,354516375,1021057458,-1375566813,-426599404,0,131206233,2751133676,25026263,166320062,-392746786,10000,1525607,45917918,27655400⟩ 0 ⟨by decide,by decide,by decide,by exact cLocalG256At256x65_4⟩
     norm_num[Line53.total,Line53.offset] at rateskip18
     have rateskip19:=duo ⟨1726137347,1178321251,-1706040105,308905305,1042275835,-1351165141,-411672558,0,124931685,5000,27501945,40816631,-392002642,100,894040,52558944,25639517⟩ 0 ⟨by decide,by decide,by decide,by exact cashG256x68pb9177ed997⟩
     norm_num[Line53.total,Line53.offset] at rateskip19
     have rateskip20:=duo ⟨30000003000,8682503021,-29999997000,-5026127994,30000008000,-13708636015,-5026135994,0,3873538210,30000005000,1747510708,2230605376,-11277072138,30000000100,0,541523030,1072501005⟩ 0 ⟨by decide,by decide,by decide,by exact pay71PriceProofG25663x354⟩
     norm_num[Line53.total,Line53.offset] at rateskip20
     linarith only[b.n1,b.n3,b.p8,b.p11,b.p15,b.dn,b.tn,b.sn,b.ha,b.hb,b.ixn,u0,band.cc,mn,band.cap,band.xx,rateskip18,rateskip19,rateskip20,fee,cut,jn,l1,gd,hbad,bad4]
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.n0,b.p15,b.p16,b.dn,b.un,b.sn,b.ha,b.r0,b.r3,b.r4,b.r6,fit65.low,fit65.width,fit65.range,band.cc,mn,band.cap,band.xx,band.zn,oldG0,oldG13,oldG14,fee,hn,l1,gn,hbad]
   ·rw[max_eq_right cut] at fee
    linarith only[b.n0,b.p15,b.dn,b.un,b.sn,b.ha,b.r3,b.r4,fit65.low,fit65.width,fit65.range,band.cc,mn,band.cap,band.xx,band.zn,oldG0,oldG13,oldG14,fee,cut,hn,l1,gn,hbad]

/-- The joint degree bounds at height 512, grouped by the requested fees. -/
private theorem bandCharge512x72 {z y j c x:ℚ} (band:Band53 512 z y j c x):
  4*j≤y ∧
  ((y≤3072∧14*j≤y) ∨
    (4096≤y)) ∧
  ((y=1024∧j≤1∧z=0∧c≤0∧x≤0) ∨
    (2048≤y∧y≤3072∧14*j≤y) ∨
    (4096≤y)) ∧
  ((y=1024∧j≤1∧z=0∧c≤0∧x≤0) ∨
    (2048≤y∧y≤3072∧14*j≤y) ∨
    (y=4096∧2*j+z≤2048∧z≤512) ∨
    (5120≤y)):=by
 have zn:=band.zn
 have mn:=band.mn
 norm_num at mn
 have fine:=band.fine512 (by decide)
 have two: (y=1024∧j≤1∧z=0∧c≤0∧x≤0) ∨
    (2048≤y∧y≤3072∧14*j≤y) ∨
    (y=4096∧2*j+z≤2048∧z≤512) ∨
    (5120≤y):=by
  rcases band.p512 rfl with a|a|a|a|a
  ·exact .inl a
  ·exact .inr (.inl ⟨by linarith only[a],by linarith only[a],by linarith only[a]⟩)
  ·exact .inr (.inl ⟨by linarith only[a],by linarith only[a],by linarith only[a]⟩)
  ·exact .inr (.inr (.inl a))
  ·exact .inr (.inr (.inr a))
 have one: (y=1024∧j≤1∧z=0∧c≤0∧x≤0) ∨
    (2048≤y∧y≤3072∧14*j≤y) ∨
    (4096≤y):=by
  rcases two with a|a|a|a
  ·exact .inl a
  ·exact .inr (.inl a)
  ·exact .inr (.inr (by linarith only[a]))
  ·exact .inr (.inr (by linarith only[a]))
 have small: (y≤3072∧14*j≤y) ∨
    (4096≤y):=by
  rcases one with a|a|a
  ·exact .inl ⟨by linarith only[a],by linarith only[a]⟩
  ·exact .inl a.2
  exact .inr a
 refine ⟨?_,small,one,two⟩
 rcases two with a|a|a|a
 ·linarith only[a]
 ·linarith only[a]
 ·linarith only[a,zn]
 ·linarith only[a,mn,fine]

set_option maxHeartbeats 45000000 in
private theorem jetPrice512x72 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard72 x z) (fit65:Fits72 x z) (src:SourceBounds72 x z)
 (fan72:10000000*x 1+22114247*x 4+11055568*x 5-11050377*x 6-1111269*z <2805127363175)
 (low:x 4+x 5≤19000) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<281065840378) (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowI x) (le:lossE x)
 (w:TriWitness72 512 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):
 Price71 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
  have b:=mv.base53
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨mode,sel,joint,cr,xr,sr,w2,v2,band,fee,prices,mfee,duo,jet,large,triple⟩:=w
  obtain ⟨slim,coarse0,coarse1,coarse2⟩:=bandCharge512x72 band
  have mn:=band.mn
  norm_num at mn
  simp only[Fee53] at fee
  have fine512:=band.fine512 (by decide)
  have oldG0:=prices ⟨251506889,109817879,-415363707,91490545,116191358,-188305586,-57079708,0,3264103,113197927,0,5000000000,-59936693,20,5566440,0,4250860⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteG128x0x60 (by decide)⟩
  norm_num[Line53.total,Line53.offset] at oldG0
  have oldG1:=prices ⟨196263349,158633468,-217422020,64174731,95256771,-124383815,-48171377,-17523824,5972812,0,0,5000000000,-40575716,20,4482362,1854358,1963151⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteG128x1x60 (by decide)⟩
  norm_num[Line53.total,Line53.offset] at oldG1
  have oldG4:=prices ⟨73296875,31644963,-40885418,9973636,23064221,-11448876,-11202962,-5930454,705127,50,0,5000000000,-7159767,20,899566,0,395728⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact planG128gapx66 (by decide)⟩
  norm_num[Line53.total,Line53.offset] at oldG4
  have oldG13:=prices ⟨1003615034,401807687,-564456898,206027533,260852255,-466879188,-124362507,0,7269733,50,0,150000500,-139195225,0,13512666,228177,9384453⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact stableG128_0_63 (by decide)⟩
  norm_num[Line53.total,Line53.offset] at oldG13
  have oldG14:=prices ⟨8044652534,5578096649,-15689365966,3440637817,4404050526,-7844684103,-2137440352,1000,132991214,4998697468,0,960,-2303086640,2120,216744797,303386,160701839⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rG256y60p1 (by decide)⟩
  norm_num[Line53.total,Line53.offset] at oldG14
  have oldG15:=prices ⟨612222,321897,-615705,150000,358553,-363201,-103513,2,22446,7,9255,64581,-193674,17,19421,12756,8647⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rG256a62p0 (by decide)⟩
  norm_num[Line53.total,Line53.offset] at oldG15
  have oldG16:=prices ⟨5062281047,4530750429,-4448158303,1579597192,2014714323,-3594311115,-974329748,0,65587260,2296515264,0,200,-1067524241,10,102286362,0,73153222⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71PriceProofG25663x478gen71s0r17 (by decide)⟩
  norm_num[Line53.total,Line53.offset] at oldG16
  have oldG18:=prices ⟨31204381,15602316,-24569925,5404605,6880958,-12284962,-3327712,0,225234,16163223,0,5000000000,-3652927,20,350285,0,250204⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact Join70G128u147big (by decide)⟩
  norm_num[Line53.total,Line53.offset] at oldG18
  constructor
  ·right
   rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.n0,b.n1,b.n3,b.p9,b.p15,b.p16,b.un,b.sn,b.ha,b.r0,b.r3,b.r4,b.r6,gate.short41b,gate.crossFour68,band.cc,mn,band.cap,band.xx,oldG13,oldG14,oldG18,fee]
   ·rw[max_eq_right cut] at fee
    linarith only[b.n0,b.n1,b.n3,b.p8,b.p9,b.p15,b.un,b.r0,b.r3,b.r4,gate.short41b,gate.crossFour68,band.cc,mn,band.cap,band.xx,oldG13,oldG14,oldG18,fee,cut]
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.n1,b.n3,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.dn,b.tn,b.un,gate.short41b,gate.cross15,mv.core.plain53.r0,band.cc,mn,band.cap,band.xx,oldG14,fee]
   ·rw[max_eq_right cut] at fee
    linarith only[b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p17,b.dn,b.tn,b.un,gate.short41b,gate.cross15,band.cc,mn,band.cap,band.xx,oldG14,fee]
  ·intro eqdb eqdt eqdu eqix
   rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    cases sel with
    | psi =>
     simp only[MixFee62] at mfee
     rw[max_eq_left cut] at mfee
     have ratepsi13:=duo ⟨1754015519,1861176161,-1748795582,359080969,1085558767,-1444623736,-275547253,0,37660526,2889252472,26282194,39313941,-581672522,100,57411669,0,28916263⟩ 15297580 ⟨by decide,by decide,by decide,by exact cLocalG256At512x65_11⟩
     norm_num[Line53.total,Line53.offset] at ratepsi13
     have ratepsi19:=duo ⟨15720087338,15720087338,-29999997000,-1313537963,23995711741,-22682173378,-1313538163,0,693533151,120,1098117631,1634626723,-12926947363,10,1290930650,0,276697135⟩ 878825125 ⟨by decide,by decide,by decide,by exact pay71PriceProofG25663x97y0r12⟩
     norm_num[Line53.total,Line53.offset] at ratepsi19
     linarith only[b.n0,b.n1,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.dn,b.un,mv.core.plain53.r0,band.cc,mn,band.xx,band.zn,oldG4,ratepsi13,ratepsi19,oldG14,oldG18,slim,fee,mfee]
    | aux =>
     simp only[MixFee62] at mfee
     have rateaux2:=duo ⟨1630797852,1210117959,-1736120961,522369374,853565044,-1375918417,-53045125,0,252859175,5000,27952005,41613811,-764038654,3351647455,55887390,50379639,4420427⟩ 23304822 ⟨by decide,by decide,by decide,by exact cashG512x68p279d7c6de0⟩
     norm_num[Line53.total,Line53.offset] at rateaux2
     have rateaux14:=duo ⟨1865435965,1747946257,-1641628520,484701530,871754878,-1356449388,-7576514,0,396340163,2712898826,24678674,366179461,-803652539,3471623153,47180442,4876016,9664837⟩ 34221813 ⟨by decide,by decide,by decide,by exact cLocalG256At512x65_5⟩
     norm_num[Line53.total,Line53.offset] at rateaux14
     have rateaux15:=duo ⟨1774880742,1778147362,-1670199877,558127555,821839975,-1379960510,-82056819,0,235777788,256076803,25106149,224044042,-734481054,133721999,51254573,44549383,6838068⟩ 22285333 ⟨by decide,by decide,by decide,by exact cLocalG256At512x65_10⟩
     norm_num[Line53.total,Line53.offset] at rateaux15
     linarith only[b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.dn,b.tn,b.un,band.cc,mn,band.xx,fine512,oldG1,rateaux2,rateaux14,rateaux15,oldG14,fee,mfee]
    | skip =>
     simp only[MixFee62] at mfee
     have rateskip7:=duo ⟨12000003000,3000,-11999997000,834826163,10839899882,-11674710046,-2677505692,0,1069097722,5000,408855821,951548378,-4483330195,100,140920659,352557883,318759991⟩ 0 ⟨by decide,by decide,by decide,by exact anyG70s6h512 (by decide)⟩
     norm_num[Line53.total,Line53.offset] at rateskip7
     have rateskip12:=duo ⟨1791594112,1772573279,-1664926590,345922992,1029705196,-1375621168,-431475292,0,131029922,1628822535,25027251,168021180,-386212303,10000,0,52610867,25376411⟩ 0 ⟨by decide,by decide,by decide,by exact cLocalG256At512x65_9⟩
     norm_num[Line53.total,Line53.offset] at rateskip12
     linarith only[b.n0,b.n1,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.dn,b.un,mv.core.plain53.r0,band.cc,mn,band.cap,band.xx,fine512,oldG4,rateskip7,rateskip12,oldG14,oldG18,fee]
   ·rw[max_eq_right cut] at fee
    cases sel with
    | psi =>
     simp only[MixFee62] at mfee
     rw[max_eq_right cut] at mfee
     have ratepsi7:=duo ⟨1640378946,1206922565,-1733098001,337863939,1035582910,-1373430849,-252113106,0,27831230,5000,27906776,41546485,-559187399,100,56034455,0,4790453⟩ 48656917 ⟨by decide,by decide,by decide,by exact cashG512x68pd97a308cbb⟩
     norm_num[Line53.total,Line53.offset] at ratepsi7
     have ratepsi8:=duo ⟨1642020581,1206375063,-1732580043,337305552,1035715074,-1373004627,-254772275,0,32756540,2746014253,27899027,41732139,-560333261,100,56523228,0,5323562⟩ 47722381 ⟨by decide,by decide,by decide,by exact cashG512x68p9e20c25c59⟩
     norm_num[Line53.total,Line53.offset] at ratepsi8
     have ratepsi13:=duo ⟨1754015519,1861176161,-1748795582,359080969,1085558767,-1444623736,-275547253,0,37660526,2889252472,26282194,39313941,-581672522,100,57411669,0,28916263⟩ 15297580 ⟨by decide,by decide,by decide,by exact cLocalG256At512x65_11⟩
     norm_num[Line53.total,Line53.offset] at ratepsi13
     have ratepsi14:=duo ⟨1771240425,1855431476,-1743360899,381649224,1058518359,-1440151583,-279160715,0,33699160,2880308165,26200882,39192327,-572392089,100,57701251,0,8571999⟩ 44074183 ⟨by decide,by decide,by decide,by exact cLocalG256At512x65_12⟩
     norm_num[Line53.total,Line53.offset] at ratepsi14
     have ratepsi19:=duo ⟨15720087338,15720087338,-29999997000,-1313537963,23995711741,-22682173378,-1313538163,0,693533151,120,1098117631,1634626723,-12926947363,10,1290930650,0,276697135⟩ 878825125 ⟨by decide,by decide,by decide,by exact pay71PriceProofG25663x97y0r12⟩
     norm_num[Line53.total,Line53.offset] at ratepsi19
     rcases coarse1 with coarse1|coarse1|coarse1
     ·linarith only[b.n0,b.n1,b.p8,b.p10,b.p11,b.p15,b.dn,b.un,b.sn,b.ha,b.ixn,mn,oldG4,ratepsi8,ratepsi13,ratepsi14,oldG14,oldG18,fee,mfee,coarse1]
     ·linarith only[b.n0,b.n1,b.p8,b.p11,b.p15,b.dn,b.un,b.sn,b.ha,b.hb,b.ixn,band.cc,mn,band.xx,oldG4,ratepsi8,ratepsi13,ratepsi14,oldG14,oldG18,fee,mfee,coarse1]
     ·linarith only[b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.dn,b.tn,b.un,band.cc,mn,ratepsi7,ratepsi19,oldG16,slim,fee,mfee,coarse1]
    | aux =>
     simp only[MixFee62] at mfee
     have rateaux2:=duo ⟨1630797852,1210117959,-1736120961,522369374,853565044,-1375918417,-53045125,0,252859175,5000,27952005,41613811,-764038654,3351647455,55887390,50379639,4420427⟩ 23304822 ⟨by decide,by decide,by decide,by exact cashG512x68p279d7c6de0⟩
     norm_num[Line53.total,Line53.offset] at rateaux2
     have rateaux14:=duo ⟨1865435965,1747946257,-1641628520,484701530,871754878,-1356449388,-7576514,0,396340163,2712898826,24678674,366179461,-803652539,3471623153,47180442,4876016,9664837⟩ 34221813 ⟨by decide,by decide,by decide,by exact cLocalG256At512x65_5⟩
     norm_num[Line53.total,Line53.offset] at rateaux14
     have rateaux15:=duo ⟨1774880742,1778147362,-1670199877,558127555,821839975,-1379960510,-82056819,0,235777788,256076803,25106149,224044042,-734481054,133721999,51254573,44549383,6838068⟩ 22285333 ⟨by decide,by decide,by decide,by exact cLocalG256At512x65_10⟩
     norm_num[Line53.total,Line53.offset] at rateaux15
     linarith only[b.n0,b.n1,b.p8,b.p9,b.p11,b.p14,b.p15,b.dn,b.un,b.sn,b.hb,b.ixn,band.cc,mn,band.cap,band.xx,rateaux2,oldG4,rateaux14,rateaux15,oldG14,oldG18,fee,mfee]
    | skip =>
     simp only[MixFee62] at mfee
     have rateskip7:=duo ⟨12000003000,3000,-11999997000,834826163,10839899882,-11674710046,-2677505692,0,1069097722,5000,408855821,951548378,-4483330195,100,140920659,352557883,318759991⟩ 0 ⟨by decide,by decide,by decide,by exact anyG70s6h512 (by decide)⟩
     norm_num[Line53.total,Line53.offset] at rateskip7
     have rateskip12:=duo ⟨1791594112,1772573279,-1664926590,345922992,1029705196,-1375621168,-431475292,0,131029922,1628822535,25027251,168021180,-386212303,10000,0,52610867,25376411⟩ 0 ⟨by decide,by decide,by decide,by exact cLocalG256At512x65_9⟩
     norm_num[Line53.total,Line53.offset] at rateskip12
     linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.dn,b.un,band.cc,mn,band.cap,band.xx,fine512,oldG4,rateskip7,rateskip12,oldG14,oldG18,fee,cut]
  intro j l g jn hn jn1 ln l1 gn gd hbad
  refine ⟨?_,?_⟩
  ·by_contra fail
   push Not at fail
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5⟩:=fail
   rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    cases sel with
    | psi =>
     simp only[MixFee62] at mfee
     rw[max_eq_left cut] at mfee
     have ratepsi13:=duo ⟨1754015519,1861176161,-1748795582,359080969,1085558767,-1444623736,-275547253,0,37660526,2889252472,26282194,39313941,-581672522,100,57411669,0,28916263⟩ 15297580 ⟨by decide,by decide,by decide,by exact cLocalG256At512x65_11⟩
     norm_num[Line53.total,Line53.offset] at ratepsi13
     have ratepsi19:=duo ⟨15720087338,15720087338,-29999997000,-1313537963,23995711741,-22682173378,-1313538163,0,693533151,120,1098117631,1634626723,-12926947363,10,1290930650,0,276697135⟩ 878825125 ⟨by decide,by decide,by decide,by exact pay71PriceProofG25663x97y0r12⟩
     norm_num[Line53.total,Line53.offset] at ratepsi19
     linarith only[b.n0,b.n3,b.p9,b.p14,b.p15,b.p16,b.dn,b.sn,b.ha,b.r0,b.r3,b.r4,b.r6,u0,fit65.den,band.cc,mn,band.xx,ratepsi13,ratepsi19,oldG14,slim,fee,mfee,jn,l1,gn,hbad,bad4]
    | aux =>
     simp only[MixFee62] at mfee
     have rateaux8:=duo ⟨24182896868,30000003000,-25928612231,4731208599,30000008000,-30000000000,4731200599,0,7642082630,5000,1696473267,2660711447,-26726984124,30000000100,1988893509,1687315469,279887401⟩ 746032205 ⟨by decide,by decide,by decide,by exact pay71PriceProofG25663x252⟩
     norm_num[Line53.total,Line53.offset] at rateaux8
     have rateaux14:=duo ⟨1865435965,1747946257,-1641628520,484701530,871754878,-1356449388,-7576514,0,396340163,2712898826,24678674,366179461,-803652539,3471623153,47180442,4876016,9664837⟩ 34221813 ⟨by decide,by decide,by decide,by exact cLocalG256At512x65_5⟩
     norm_num[Line53.total,Line53.offset] at rateaux14
     linarith only[b.n0,b.n3,b.p8,b.p11,b.p15,b.p16,b.dn,b.sn,b.ha,b.hb,b.ixn,b.r6,u0,fit65.den,band.cc,mn,band.cap,band.xx,fine512,rateaux8,rateaux14,oldG14,fee,mfee,jn,l1,gd,hbad,bad4]
    | skip =>
     simp only[MixFee62] at mfee
     have rateskip7:=duo ⟨12000003000,3000,-11999997000,834826163,10839899882,-11674710046,-2677505692,0,1069097722,5000,408855821,951548378,-4483330195,100,140920659,352557883,318759991⟩ 0 ⟨by decide,by decide,by decide,by exact anyG70s6h512 (by decide)⟩
     norm_num[Line53.total,Line53.offset] at rateskip7
     have rateskip12:=duo ⟨1791594112,1772573279,-1664926590,345922992,1029705196,-1375621168,-431475292,0,131029922,1628822535,25027251,168021180,-386212303,10000,0,52610867,25376411⟩ 0 ⟨by decide,by decide,by decide,by exact cLocalG256At512x65_9⟩
     norm_num[Line53.total,Line53.offset] at rateskip12
     linarith only[b.n0,b.n1,b.p8,b.p9,b.p15,b.p16,b.dn,b.r0,b.r3,b.r4,b.r6,u0,fit65.gap,band.cc,mn,band.cap,band.xx,band.zn,rateskip7,rateskip12,oldG14,fee,jn,l1,gd,hbad,bad4]
   ·rw[max_eq_right cut] at fee
    cases sel with
    | psi =>
     simp only[MixFee62] at mfee
     rw[max_eq_right cut] at mfee
     have ratepsi7:=duo ⟨1640378946,1206922565,-1733098001,337863939,1035582910,-1373430849,-252113106,0,27831230,5000,27906776,41546485,-559187399,100,56034455,0,4790453⟩ 48656917 ⟨by decide,by decide,by decide,by exact cashG512x68pd97a308cbb⟩
     norm_num[Line53.total,Line53.offset] at ratepsi7
     have ratepsi13:=duo ⟨1754015519,1861176161,-1748795582,359080969,1085558767,-1444623736,-275547253,0,37660526,2889252472,26282194,39313941,-581672522,100,57411669,0,28916263⟩ 15297580 ⟨by decide,by decide,by decide,by exact cLocalG256At512x65_11⟩
     norm_num[Line53.total,Line53.offset] at ratepsi13
     have ratepsi19:=duo ⟨15720087338,15720087338,-29999997000,-1313537963,23995711741,-22682173378,-1313538163,0,693533151,120,1098117631,1634626723,-12926947363,10,1290930650,0,276697135⟩ 878825125 ⟨by decide,by decide,by decide,by exact pay71PriceProofG25663x97y0r12⟩
     norm_num[Line53.total,Line53.offset] at ratepsi19
     cases mode with
     | e =>
      simp only[jetFee72] at jet
      have payG512e72H:=triple _ _ _ (payG512e72)
      norm_num[Line53.total,Line53.offset] at payG512e72H
      linarith only[b.n0,b.n1,b.n3,b.p9,b.p10,b.p15,b.dn,b.r3,b.r4,u0,band.cc,mn,ratepsi13,ratepsi19,oldG16,slim,fee,mfee,jn,l1,gn,hbad,bad4,jet,payG512e72H]
     | d =>
      simp only[jetFee72] at jet
      have payG512d72H:=triple _ _ _ (payG512d72)
      norm_num[Line53.total,Line53.offset] at payG512d72H
      rcases coarse2 with coarse2|coarse2|coarse2|coarse2
      ·linarith only[b.n0,b.n1,b.n3,b.p9,b.p10,b.p14,b.p15,b.dn,b.r3,b.r4,ri,u0,oldG16,fee,mfee,jn,l1,gn,hbad,bad4,payG512d72H,coarse2]
      ·linarith only[b.n0,b.n1,b.n3,b.p9,b.p10,b.p15,b.dn,b.r3,b.r4,ri,u0,band.cc,mn,band.xx,oldG16,fee,mfee,jn,l1,gn,hbad,bad4,payG512d72H,coarse2]
      ·linarith only[b.n0,b.n1,b.n3,b.p9,b.p10,b.p15,b.dn,b.r3,b.r4,ri,u0,band.cc,band.xx,ratepsi7,slim,fee,mfee,jn,l1,gn,hbad,bad4,payG512d72H,coarse2]
      ·linarith only[b.n0,b.n1,b.n3,b.p9,b.p10,b.p15,b.dn,b.r3,b.r4,ri,u0,band.cc,mn,band.xx,fine512,ratepsi7,fee,mfee,jn,l1,gn,hbad,bad4,payG512d72H,coarse2]
     | z =>
      simp only[jetFee72] at jet
      have payG512z72H:=triple _ _ _ (payG512z72)
      norm_num[Line53.total,Line53.offset] at payG512z72H
      linarith only[b.n0,b.n1,b.n3,b.p9,b.p10,b.p14,b.p15,b.dn,b.r3,b.r4,ri,u0,band.cc,band.cap,band.xx,fine512,fee,mfee,jn,l1,gn,hbad,bad3,bad4,payG512z72H]
    | aux =>
     simp only[MixFee62] at mfee
     have rateaux8:=duo ⟨24182896868,30000003000,-25928612231,4731208599,30000008000,-30000000000,4731200599,0,7642082630,5000,1696473267,2660711447,-26726984124,30000000100,1988893509,1687315469,279887401⟩ 746032205 ⟨by decide,by decide,by decide,by exact pay71PriceProofG25663x252⟩
     norm_num[Line53.total,Line53.offset] at rateaux8
     have rateaux14:=duo ⟨1865435965,1747946257,-1641628520,484701530,871754878,-1356449388,-7576514,0,396340163,2712898826,24678674,366179461,-803652539,3471623153,47180442,4876016,9664837⟩ 34221813 ⟨by decide,by decide,by decide,by exact cLocalG256At512x65_5⟩
     norm_num[Line53.total,Line53.offset] at rateaux14
     have rateaux15:=duo ⟨1774880742,1778147362,-1670199877,558127555,821839975,-1379960510,-82056819,0,235777788,256076803,25106149,224044042,-734481054,133721999,51254573,44549383,6838068⟩ 22285333 ⟨by decide,by decide,by decide,by exact cLocalG256At512x65_10⟩
     norm_num[Line53.total,Line53.offset] at rateaux15
     have payG512aux72H:=triple _ _ _ (payG512aux72 (mode:=mode))
     norm_num[Line53.total,Line53.offset] at payG512aux72H
     rcases coarse1 with coarse1|coarse1|coarse1
     ·linarith only[b.n0,b.n1,b.n3,b.p8,b.p9,b.p15,b.dn,b.r0,b.r3,b.r4,u0,mn,rateaux8,rateaux14,fee,mfee,jn,l1,gn,hbad,bad4,payG512aux72H,coarse1]
     ·linarith only[b.n0,b.n1,b.n3,b.p9,b.p10,b.p15,b.dn,b.r3,b.r4,u0,band.cc,mn,band.xx,rateaux8,rateaux14,fee,mfee,jn,l1,gn,hbad,bad4,payG512aux72H,coarse1]
     ·linarith only[b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p15,b.dn,b.r0,b.r3,u0,band.cc,mn,band.xx,rateaux8,rateaux15,slim,fee,mfee,jn,l1,gd,hbad,bad3,payG512aux72H,coarse1]
    | skip =>
     simp only[MixFee62] at mfee
     have rateskip7:=duo ⟨12000003000,3000,-11999997000,834826163,10839899882,-11674710046,-2677505692,0,1069097722,5000,408855821,951548378,-4483330195,100,140920659,352557883,318759991⟩ 0 ⟨by decide,by decide,by decide,by exact anyG70s6h512 (by decide)⟩
     norm_num[Line53.total,Line53.offset] at rateskip7
     have rateskip12:=duo ⟨1791594112,1772573279,-1664926590,345922992,1029705196,-1375621168,-431475292,0,131029922,1628822535,25027251,168021180,-386212303,10000,0,52610867,25376411⟩ 0 ⟨by decide,by decide,by decide,by exact cLocalG256At512x65_9⟩
     norm_num[Line53.total,Line53.offset] at rateskip12
     linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p15,b.dn,b.r0,b.r3,u0,band.cc,mn,band.cap,band.xx,fine512,fan72,rateskip7,rateskip12,oldG14,fee,jn,l1,gd,hbad,bad3,bad4]
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.n0,b.p14,b.p15,b.p16,b.dn,b.un,b.sn,b.ha,b.r0,b.r3,b.r4,b.r6,fit65.low,fit65.width,fit65.range,band.cc,mn,band.cap,band.xx,oldG0,oldG14,oldG15,fee,hn,l1,gn,hbad]
   ·rw[max_eq_right cut] at fee
    linarith only[b.n0,b.p14,b.p15,b.dn,b.un,b.sn,b.ha,b.r3,b.r4,fit65.low,fit65.width,fit65.range,band.cc,mn,band.cap,band.xx,oldG0,oldG14,oldG15,fee,cut,hn,l1,gn,hbad]

set_option maxHeartbeats 45000000 in
private theorem jetPrice1024x72 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard72 x z) (fit65:Fits72 x z) (src:SourceBounds72 x z)
 (fan72:10000000*x 1+22114247*x 4+11055568*x 5-11050377*x 6-1111269*z <2805127363175)
 (low:x 4+x 5≤19000) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<281065840378) (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowI x) (le:lossE x)
 (w:TriWitness72 1024 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):
 Price71 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
  have b:=mv.base53
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨mode,sel,joint,cr,xr,sr,w2,v2,band,fee,prices,mfee,duo,jet,large,triple⟩:=w
  have mn:=band.mn
  norm_num at mn
  simp only[Fee53] at fee
  have fine512:=band.fine512 (by decide)
  have oldG0:=prices ⟨251506889,109817879,-415363707,91490545,116191358,-188305586,-57079708,0,3264103,113197927,0,5000000000,-59936693,20,5566440,0,4250860⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteG128x0x60 (by decide)⟩
  norm_num[Line53.total,Line53.offset] at oldG0
  have oldG4:=prices ⟨73296875,31644963,-40885418,9973636,23064221,-11448876,-11202962,-5930454,705127,50,0,5000000000,-7159767,20,899566,0,395728⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact planG128gapx66 (by decide)⟩
  norm_num[Line53.total,Line53.offset] at oldG4
  have oldG8:=prices ⟨32703153,1351701,-29139949,6547841,8022734,-5139069,-3999576,0,225362,50,0,5000000000,-4204193,21,392457,2639,291833⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact stG128range0x64 (by decide)⟩
  norm_num[Line53.total,Line53.offset] at oldG8
  have oldG10:=prices ⟨1003615034,401807687,-564456898,206027533,260852255,-466879188,-124362507,0,7269733,50,0,150000500,-139195225,0,13512666,228177,9384453⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact stableG128_0_63 (by decide)⟩
  norm_num[Line53.total,Line53.offset] at oldG10
  have oldG12:=prices ⟨1780659500,1776230100,-1668401300,356666300,1021852800,-1378459100,-274119100,0,15000005000,2274102800,25079400,233100800,-540438800,0,51416600,12150400,33147400⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact cLocalG256At1024x65_1⟩
  norm_num[Line53.total,Line53.offset] at oldG12
  have oldG13:=prices ⟨8044652534,5578096649,-15689365966,3440637817,4404050526,-7844684103,-2137440352,1000,132991214,4998697468,0,960,-2303086640,2120,216744797,303386,160701839⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rG256y60p1 (by decide)⟩
  norm_num[Line53.total,Line53.offset] at oldG13
  have oldG14:=prices ⟨612222,321897,-615705,150000,358553,-363201,-103513,2,22446,7,9255,64581,-193674,17,19421,12756,8647⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rG256a62p0 (by decide)⟩
  norm_num[Line53.total,Line53.offset] at oldG14
  have oldG15:=prices ⟨5062281047,4530750429,-4448158303,1579597192,2014714323,-3594311115,-974329748,0,65587260,2296515264,0,200,-1067524241,10,102286362,0,73153222⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71PriceProofG25663x478gen71s0r17 (by decide)⟩
  norm_num[Line53.total,Line53.offset] at oldG15
  have oldG17:=prices ⟨31204381,15602316,-24569925,5404605,6880958,-12284962,-3327712,0,225234,16163223,0,5000000000,-3652927,20,350285,0,250204⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact Join70G128u147big (by decide)⟩
  norm_num[Line53.total,Line53.offset] at oldG17
  constructor
  ·right
   rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.n0,b.n1,b.n3,b.p9,b.p14,b.p15,b.p16,b.un,b.sn,b.ha,b.r0,b.r3,b.r4,b.r6,gate.short41b,gate.crossFour68,band.cc,mn,band.xx,fine512,oldG10,oldG13,fee]
   ·rw[max_eq_right cut] at fee
    linarith only[b.n0,b.n1,b.n3,b.p8,b.p9,b.p14,b.p15,b.un,b.r0,b.r3,b.r4,gate.short41b,gate.crossFour68,band.cc,mn,band.xx,fine512,oldG10,oldG13,fee,cut]
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.n1,b.n3,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.dn,b.tn,b.un,gate.short41b,gate.cross15,mv.core.plain53.r0,band.cc,mn,band.xx,fine512,oldG13,fee]
   ·rw[max_eq_right cut] at fee
    linarith only[b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p17,b.dn,b.tn,b.un,gate.short41b,gate.cross15,band.cc,mn,band.xx,fine512,oldG13,fee]
  ·intro eqdb eqdt eqdu eqix
   rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    cases sel with
    | psi =>
     simp only[MixFee62] at mfee
     rw[max_eq_left cut] at mfee
     have ratepsi16:=duo ⟨1771003996,1779440297,-2115392752,370174275,1010799786,-1380967041,-276342096,0,15000000020,2115422762,25124449,217959104,-538048530,15000010000,51980458,0,9375383⟩ 40959376 ⟨by decide,by decide,by decide,by exact cLocalG256At1024x65_3⟩
     norm_num[Line53.total,Line53.offset] at ratepsi16
     have ratepsi21:=duo ⟨1619647147,1213836835,-1739639154,311990426,1066839082,-1378813508,-246957287,0,30936499,5000,28004643,41451442,-570295036,100,56066504,0,26389885⟩ 18087676 ⟨by decide,by decide,by decide,by exact cashG1024x68p55a5a11f93⟩
     norm_num[Line53.total,Line53.offset] at ratepsi21
     rcases band.p1024 rfl with p1024|p1024
     ·linarith only[b.n0,b.p8,b.p10,b.p15,b.p16,b.dn,b.un,b.sn,b.ha,b.ixn,b.r0,b.r6,mn,oldG4,oldG12,ratepsi16,ratepsi21,oldG13,oldG17,fee,mfee,p1024]
     ·linarith only[b.n0,b.n1,b.n3,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.dn,b.un,mv.core.plain53.r0,band.cc,mn,band.xx,fine512,oldG10,ratepsi21,oldG17,fee,mfee,p1024]
    | aux =>
     simp only[MixFee62] at mfee
     have rateaux8:=duo ⟨11760540692,2838935792,-11999997000,3717970742,6730374691,-4174068165,-287126915,-22,1580634004,5000,279073494,412740314,-5969817464,922269342,460913825,532142872,24896271⟩ 153711540 ⟨by decide,by decide,by decide,by exact anyG70s5h256 (by decide)⟩
     norm_num[Line53.total,Line53.offset] at rateaux8
     have rateaux15:=duo ⟨1776834566,1777495741,-2758876506,555809358,823650895,-1379453233,-81183782,0,232966481,10,25096925,167529811,-735571952,132540264,51578149,45684619,6765315⟩ 22088377 ⟨by decide,by decide,by decide,by exact cLocalG256At1024x65_7⟩
     norm_num[Line53.total,Line53.offset] at rateaux15
     linarith only[b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p17,b.dn,b.un,band.cc,mn,band.xx,fine512,oldG4,rateaux8,oldG8,rateaux15,oldG13,fee,mfee]
    | skip =>
     simp only[MixFee62] at mfee
     have rateskip7:=duo ⟨12000003000,3000,-11999997000,834826163,10839899882,-11674710046,-2677505692,0,1069097722,5000,408855821,951548378,-4483330195,100,140920659,352557883,318759991⟩ 0 ⟨by decide,by decide,by decide,by exact anyG70s6h512 (by decide)⟩
     norm_num[Line53.total,Line53.offset] at rateskip7
     have rateskip14:=duo ⟨1788226195,1773696515,-1665989212,342762827,1033739784,-1376495590,-429171883,0,127783123,10,25043150,168217142,-387552968,10000,0,54315033,24957319⟩ 0 ⟨by decide,by decide,by decide,by exact cLocalG256At1024x65_8⟩
     norm_num[Line53.total,Line53.offset] at rateskip14
     linarith only[b.n0,b.n1,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.dn,b.un,mv.core.plain53.r0,band.cc,mn,band.xx,fine512,band.zn,oldG4,rateskip7,rateskip14,oldG13,oldG17,fee]
   ·rw[max_eq_right cut] at fee
    cases sel with
    | psi =>
     simp only[MixFee62] at mfee
     rw[max_eq_right cut] at mfee
     have ratepsi17:=duo ⟨1771624699,1779233286,-1671227201,370509347,1010303560,-1380805886,-274993212,0,30779057,10,25121519,167693982,-537704240,10000,51882821,0,9145429⟩ 41312016 ⟨by decide,by decide,by decide,by exact cLocalG256At1024x65_6⟩
     norm_num[Line53.total,Line53.offset] at ratepsi17
     have ratepsi18:=duo ⟨1771487005,1855349239,-1743283100,380208232,1059895330,-1440087563,-280925635,0,32641154,2219054258,26199718,39216022,-568946921,564,56066134,0,8522229⟩ 44664720 ⟨by decide,by decide,by decide,by exact cLocalG256At1024x65_9⟩
     norm_num[Line53.total,Line53.offset] at ratepsi18
     have ratepsi19:=duo ⟨5731513148,1026978682,-7119572322,862510029,4776679977,-5639174006,-777581898,0,170722704,6068054911,181754055,270170683,-2622126360,388978478,271307876,114336864,0⟩ 198981711 ⟨by decide,by decide,by decide,by exact anyG70s4h512 (by decide)⟩
     norm_num[Line53.total,Line53.offset] at ratepsi19
     have ratepsi20:=duo ⟨1641972478,1206391106,-1732595221,335564549,1037468567,-1373017116,-256374861,0,31747378,2404512491,27899254,41765130,-557198443,386,54988949,0,5257072⟩ 48322500 ⟨by decide,by decide,by decide,by exact cashG1024x68p4889f8cd69⟩
     norm_num[Line53.total,Line53.offset] at ratepsi20
     have ratepsi21:=duo ⟨1619647147,1213836835,-1739639154,311990426,1066839082,-1378813508,-246957287,0,30936499,5000,28004643,41451442,-570295036,100,56066504,0,26389885⟩ 18087676 ⟨by decide,by decide,by decide,by exact cashG1024x68p55a5a11f93⟩
     norm_num[Line53.total,Line53.offset] at ratepsi21
     rcases band.p1024 rfl with p1024|p1024
     ·linarith only[b.n0,b.n1,b.p15,b.dn,b.un,b.sn,b.ha,b.hb,b.hm,b.ixn,mn,oldG4,ratepsi18,ratepsi20,ratepsi21,oldG13,oldG17,fee,mfee,p1024]
     ·linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.dn,b.un,band.cc,mn,band.xx,fine512,oldG4,ratepsi17,ratepsi19,ratepsi21,oldG13,oldG17,fee,mfee,p1024]
    | aux =>
     simp only[MixFee62] at mfee
     have rateaux8:=duo ⟨11760540692,2838935792,-11999997000,3717970742,6730374691,-4174068165,-287126915,-22,1580634004,5000,279073494,412740314,-5969817464,922269342,460913825,532142872,24896271⟩ 153711540 ⟨by decide,by decide,by decide,by exact anyG70s5h256 (by decide)⟩
     norm_num[Line53.total,Line53.offset] at rateaux8
     have rateaux15:=duo ⟨1776834566,1777495741,-2758876506,555809358,823650895,-1379453233,-81183782,0,232966481,10,25096925,167529811,-735571952,132540264,51578149,45684619,6765315⟩ 22088377 ⟨by decide,by decide,by decide,by exact cLocalG256At1024x65_7⟩
     norm_num[Line53.total,Line53.offset] at rateaux15
     linarith only[b.n0,b.n3,b.p8,b.p9,b.p11,b.p14,b.p15,b.dn,b.un,b.sn,b.hb,b.ixn,band.cc,mn,band.xx,fine512,oldG4,rateaux8,oldG8,rateaux15,oldG13,fee,cut,mfee]
    | skip =>
     simp only[MixFee62] at mfee
     have rateskip7:=duo ⟨12000003000,3000,-11999997000,834826163,10839899882,-11674710046,-2677505692,0,1069097722,5000,408855821,951548378,-4483330195,100,140920659,352557883,318759991⟩ 0 ⟨by decide,by decide,by decide,by exact anyG70s6h512 (by decide)⟩
     norm_num[Line53.total,Line53.offset] at rateskip7
     have rateskip14:=duo ⟨1788226195,1773696515,-1665989212,342762827,1033739784,-1376495590,-429171883,0,127783123,10,25043150,168217142,-387552968,10000,0,54315033,24957319⟩ 0 ⟨by decide,by decide,by decide,by exact cLocalG256At1024x65_8⟩
     norm_num[Line53.total,Line53.offset] at rateskip14
     linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.dn,b.un,band.cc,mn,band.xx,fine512,oldG0,rateskip7,rateskip14,oldG17,fee,cut]
  intro j l g jn hn jn1 ln l1 gn gd hbad
  refine ⟨?_,?_⟩
  ·by_contra fail
   push Not at fail
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5⟩:=fail
   rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    cases sel with
    | psi =>
     simp only[MixFee62] at mfee
     rw[max_eq_left cut] at mfee
     have ratepsi18:=duo ⟨1771487005,1855349239,-1743283100,380208232,1059895330,-1440087563,-280925635,0,32641154,2219054258,26199718,39216022,-568946921,564,56066134,0,8522229⟩ 44664720 ⟨by decide,by decide,by decide,by exact cLocalG256At1024x65_9⟩
     norm_num[Line53.total,Line53.offset] at ratepsi18
     have ratepsi21:=duo ⟨1619647147,1213836835,-1739639154,311990426,1066839082,-1378813508,-246957287,0,30936499,5000,28004643,41451442,-570295036,100,56066504,0,26389885⟩ 18087676 ⟨by decide,by decide,by decide,by exact cashG1024x68p55a5a11f93⟩
     norm_num[Line53.total,Line53.offset] at ratepsi21
     cases mode with
     | e =>
      simp only[jetFee72] at jet
      have payG1024e72H:=triple _ _ _ (payG1024e72)
      norm_num[Line53.total,Line53.offset] at payG1024e72H
      rcases band.p1024 rfl with p1024|p1024
      ·linarith only[b.n0,b.n1,b.n3,b.p9,b.p15,b.p16,b.dn,b.sn,b.ha,b.r0,b.r3,b.r4,b.r6,u0,band.zn,ratepsi18,fee,mfee,jn,l1,gn,hbad,bad4,jet,payG1024e72H,p1024]
      ·linarith only[b.n0,b.n1,b.n3,b.p9,b.p15,b.p16,b.dn,b.sn,b.ha,b.r0,b.r3,b.r4,b.r6,u0,band.cc,mn,fine512,ratepsi21,fee,mfee,jn,l1,gn,hbad,bad3,jet,payG1024e72H,p1024]
     | d =>
      simp only[jetFee72] at jet
      have payG1024d72H:=triple _ _ _ (payG1024d72)
      norm_num[Line53.total,Line53.offset] at payG1024d72H
      rcases band.p1024 rfl with p1024|p1024
      ·linarith only[b.n0,b.n1,b.n3,b.p9,b.p10,b.p15,b.p16,b.dn,b.r0,b.r3,b.r4,b.r6,u0,band.zn,oldG12,fee,mfee,jn,l1,gn,hbad,bad4,payG1024d72H,p1024]
      ·linarith only[b.n0,b.n1,b.n3,b.p9,b.p15,b.p16,b.dn,b.sn,b.ha,b.r0,b.r3,b.r4,b.r6,u0,band.cc,mn,band.xx,fine512,ratepsi21,fee,mfee,jn,l1,gn,hbad,bad3,payG1024d72H,p1024]
     | z =>
      simp only[jetFee72] at jet
      have payG1024z72H:=triple _ _ _ (payG1024z72)
      norm_num[Line53.total,Line53.offset] at payG1024z72H
      linarith only[b.n0,b.n1,b.n3,b.p9,b.p10,b.p14,b.p15,b.p16,b.dn,b.r0,b.r3,b.r4,b.r6,u0,band.cc,mn,band.xx,fine512,oldG10,oldG17,fee,mfee,jn,l1,hbad,bad4,payG1024z72H]
    | aux =>
     simp only[MixFee62] at mfee
     have rateaux15:=duo ⟨1776834566,1777495741,-2758876506,555809358,823650895,-1379453233,-81183782,0,232966481,10,25096925,167529811,-735571952,132540264,51578149,45684619,6765315⟩ 22088377 ⟨by decide,by decide,by decide,by exact cLocalG256At1024x65_7⟩
     norm_num[Line53.total,Line53.offset] at rateaux15
     have rateaux18:=duo ⟨30000003000,3000,30000003000,8163169160,30000008000,-30000000000,309,0,4457474023,5000,1761725639,2642593709,-23536517334,3304648615,1781785486,3072142914,0⟩ 479762867 ⟨by decide,by decide,by decide,by exact pay71PriceProofG25663x312⟩
     norm_num[Line53.total,Line53.offset] at rateaux18
     linarith only[b.n0,b.n1,b.n3,b.p8,b.p11,b.p14,b.p15,b.p16,b.dn,b.sn,b.ha,b.hb,b.ixn,b.r6,u0,band.cc,mn,band.xx,fine512,rateaux15,rateaux18,fee,mfee,jn,l1,gd,hbad,bad4]
    | skip =>
     simp only[MixFee62] at mfee
     have rateskip7:=duo ⟨12000003000,3000,-11999997000,834826163,10839899882,-11674710046,-2677505692,0,1069097722,5000,408855821,951548378,-4483330195,100,140920659,352557883,318759991⟩ 0 ⟨by decide,by decide,by decide,by exact anyG70s6h512 (by decide)⟩
     norm_num[Line53.total,Line53.offset] at rateskip7
     have rateskip14:=duo ⟨1788226195,1773696515,-1665989212,342762827,1033739784,-1376495590,-429171883,0,127783123,10,25043150,168217142,-387552968,10000,0,54315033,24957319⟩ 0 ⟨by decide,by decide,by decide,by exact cLocalG256At1024x65_8⟩
     norm_num[Line53.total,Line53.offset] at rateskip14
     linarith only[b.n0,b.n1,b.p9,b.p10,b.p14,b.p15,b.p16,b.dn,b.r0,b.r3,b.r4,b.r6,u0,fit65.gap,band.cc,mn,band.xx,fine512,rateskip7,rateskip14,oldG13,fee,jn,l1,gd,hbad,bad4]
   ·rw[max_eq_right cut] at fee
    cases sel with
    | psi =>
     simp only[MixFee62] at mfee
     rw[max_eq_right cut] at mfee
     have ratepsi17:=duo ⟨1771624699,1779233286,-1671227201,370509347,1010303560,-1380805886,-274993212,0,30779057,10,25121519,167693982,-537704240,10000,51882821,0,9145429⟩ 41312016 ⟨by decide,by decide,by decide,by exact cLocalG256At1024x65_6⟩
     norm_num[Line53.total,Line53.offset] at ratepsi17
     have ratepsi21:=duo ⟨1619647147,1213836835,-1739639154,311990426,1066839082,-1378813508,-246957287,0,30936499,5000,28004643,41451442,-570295036,100,56066504,0,26389885⟩ 18087676 ⟨by decide,by decide,by decide,by exact cashG1024x68p55a5a11f93⟩
     norm_num[Line53.total,Line53.offset] at ratepsi21
     cases mode with
     | e =>
      simp only[jetFee72] at jet
      have payG1024e72H:=triple _ _ _ (payG1024e72)
      norm_num[Line53.total,Line53.offset] at payG1024e72H
      rcases band.p1024 rfl with p1024|p1024
      ·linarith only[b.n0,b.n1,b.n3,b.p8,b.p9,b.p11,b.p15,b.dn,b.tn,b.sn,b.hb,b.hm,u0,mn,oldG15,fee,cut,mfee,jn,l1,hbad,bad4,jet,payG1024e72H,p1024]
      ·linarith only[b.n0,b.n1,b.n3,b.p8,b.p9,b.p11,b.p15,b.dn,b.sn,b.hb,b.hm,u0,band.cc,mn,fine512,ratepsi17,ratepsi21,fee,mfee,jn,l1,gn,hbad,bad4,jet,payG1024e72H,p1024]
     | d =>
      simp only[jetFee72] at jet
      have payG1024d72H:=triple _ _ _ (payG1024d72)
      norm_num[Line53.total,Line53.offset] at payG1024d72H
      have payG1024dHigh72H:=triple _ _ _ (payG1024dHigh72)
      norm_num[Line53.total,Line53.offset] at payG1024dHigh72H
      rcases band.p1024 rfl with p1024|p1024
      ·linarith only[b.n0,b.n1,b.n3,b.p8,b.p14,b.p15,b.dn,b.sn,b.ha,b.hb,b.ixn,b.r0,ri,u0,oldG15,fee,mfee,jn,l1,gn,hbad,bad4,payG1024d72H,p1024]
      ·linarith only[b.n0,b.n1,b.p8,b.p9,b.p11,b.p15,b.dn,b.sn,b.ha,b.hb,ri,u0,band.cc,mn,band.xx,fine512,fee,mfee,jn,l1,gn,hbad,bad3,bad4,payG1024d72H,payG1024dHigh72H,p1024]
     | z =>
      simp only[jetFee72] at jet
      have payG1024z72H:=triple _ _ _ (payG1024z72)
      norm_num[Line53.total,Line53.offset] at payG1024z72H
      linarith only[b.n0,b.n1,b.n3,b.p8,b.p9,b.p14,b.p15,b.dn,b.r0,b.r3,b.r4,ri,u0,band.cc,mn,band.xx,fine512,oldG10,oldG17,fee,mfee,jn,l1,hbad,bad4,payG1024z72H]
    | aux =>
     simp only[MixFee62] at mfee
     have rateaux15:=duo ⟨1776834566,1777495741,-2758876506,555809358,823650895,-1379453233,-81183782,0,232966481,10,25096925,167529811,-735571952,132540264,51578149,45684619,6765315⟩ 22088377 ⟨by decide,by decide,by decide,by exact cLocalG256At1024x65_7⟩
     norm_num[Line53.total,Line53.offset] at rateaux15
     have rateaux18:=duo ⟨30000003000,3000,30000003000,8163169160,30000008000,-30000000000,309,0,4457474023,5000,1761725639,2642593709,-23536517334,3304648615,1781785486,3072142914,0⟩ 479762867 ⟨by decide,by decide,by decide,by exact pay71PriceProofG25663x312⟩
     norm_num[Line53.total,Line53.offset] at rateaux18
     linarith only[b.n0,b.n1,b.n3,b.p14,b.p15,b.dn,b.sn,b.ha,b.hb,b.ixn,b.r4,ri,u0,band.cc,mn,band.xx,fine512,rateaux15,rateaux18,fee,mfee,jn,l1,gd,hbad,bad4]
    | skip =>
     simp only[MixFee62] at mfee
     have rateskip7:=duo ⟨12000003000,3000,-11999997000,834826163,10839899882,-11674710046,-2677505692,0,1069097722,5000,408855821,951548378,-4483330195,100,140920659,352557883,318759991⟩ 0 ⟨by decide,by decide,by decide,by exact anyG70s6h512 (by decide)⟩
     norm_num[Line53.total,Line53.offset] at rateskip7
     have rateskip14:=duo ⟨1788226195,1773696515,-1665989212,342762827,1033739784,-1376495590,-429171883,0,127783123,10,25043150,168217142,-387552968,10000,0,54315033,24957319⟩ 0 ⟨by decide,by decide,by decide,by exact cLocalG256At1024x65_8⟩
     norm_num[Line53.total,Line53.offset] at rateskip14
     linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p14,b.p15,b.dn,b.r0,b.r3,u0,band.cc,mn,band.xx,fine512,fan72,rateskip7,rateskip14,oldG13,fee,jn,l1,gd,hbad,bad3,bad4]
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.n0,b.p14,b.p15,b.p16,b.dn,b.un,b.sn,b.ha,b.r0,b.r3,b.r4,b.r6,fit65.low,fit65.width,fit65.range,band.cc,mn,band.xx,fine512,oldG0,oldG13,oldG14,fee,hn,l1,gn,hbad]
   ·rw[max_eq_right cut] at fee
    linarith only[b.n0,b.p14,b.p15,b.dn,b.un,b.sn,b.ha,b.r3,b.r4,fit65.low,fit65.width,fit65.range,band.cc,mn,band.xx,fine512,oldG0,oldG13,oldG14,fee,cut,hn,l1,gn,hbad]

set_option maxHeartbeats 45000000 in
private theorem jetPrice2048x72 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard72 x z) (fit65:Fits72 x z) (src:SourceBounds72 x z)
 (fan72:10000000*x 1+22114247*x 4+11055568*x 5-11050377*x 6-1111269*z <2805127363175)
 (low:x 4+x 5≤19000) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<281065840378) (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowI x) (le:lossE x)
 (w:TriWitness72 2048 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):
 Price71 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
  have b:=mv.base53
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨mode,sel,joint,cr,xr,sr,w2,v2,band,fee,prices,mfee,duo,jet,large,triple⟩:=w
  have mn:=band.mn
  norm_num at mn
  simp only[Fee53] at fee
  have piv2048:((x 18-x 19)/2=0∧cr≤0∧xr≤0)∨(8192≤x 15-2*x 19∧cr≤0)∨10240≤x 15-2*x 19:=by
   rcases large rfl with s|s
   ·exact .inl s
   right
   rcases band.mass2048x69 rfl with u|u
   ·exact .inl ⟨s,u⟩
   exact .inr u
  have fine2048:=band.fine2048 (by decide)
  have oldG0:=prices ⟨251506889,109817879,-415363707,91490545,116191358,-188305586,-57079708,0,3264103,113197927,0,5000000000,-59936693,20,5566440,0,4250860⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteG128x0x60 (by decide)⟩
  norm_num[Line53.total,Line53.offset] at oldG0
  have oldG4:=prices ⟨73296875,31644963,-40885418,9973636,23064221,-11448876,-11202962,-5930454,705127,50,0,5000000000,-7159767,20,899566,0,395728⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact planG128gapx66 (by decide)⟩
  norm_num[Line53.total,Line53.offset] at oldG4
  have oldG7:=prices ⟨1754427460,1784968743,-1676653154,395895491,989382385,-1385270856,-277695790,0,43507908,10,25202700,191940585,-534878196,10000,53532710,37494505,23141316⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact cLocalG256At2048x65_0 (by decide)⟩
  norm_num[Line53.total,Line53.offset] at oldG7
  have oldG11:=prices ⟨1003615034,401807687,-564456898,206027533,260852255,-466879188,-124362507,0,7269733,50,0,150000500,-139195225,0,13512666,228177,9384453⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact stableG128_0_63 (by decide)⟩
  norm_num[Line53.total,Line53.offset] at oldG11
  have oldG12:=prices ⟨8044652534,5578096649,-15689365966,3440637817,4404050526,-7844684103,-2137440352,1000,132991214,4998697468,0,960,-2303086640,2120,216744797,303386,160701839⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rG256y60p1 (by decide)⟩
  norm_num[Line53.total,Line53.offset] at oldG12
  have oldG13:=prices ⟨612222,321897,-615705,150000,358553,-363201,-103513,2,22446,7,9255,64581,-193674,17,19421,12756,8647⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rG256a62p0 (by decide)⟩
  norm_num[Line53.total,Line53.offset] at oldG13
  have oldG16:=prices ⟨31204381,15602316,-24569925,5404605,6880958,-12284962,-3327712,0,225234,16163223,0,5000000000,-3652927,20,350285,0,250204⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact Join70G128u147big (by decide)⟩
  norm_num[Line53.total,Line53.offset] at oldG16
  constructor
  ·right
   rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.n0,b.n1,b.n3,b.p9,b.p14,b.p15,b.p16,b.un,b.sn,b.ha,b.r0,b.r3,b.r4,b.r6,gate.short41b,gate.crossFour68,band.cc,mn,band.xx,fine2048,oldG11,oldG12,fee]
   ·rw[max_eq_right cut] at fee
    linarith only[b.n0,b.n1,b.n3,b.p8,b.p9,b.p14,b.p15,b.un,b.r0,b.r3,b.r4,gate.short41b,gate.crossFour68,band.cc,mn,band.xx,fine2048,oldG11,oldG12,fee,cut]
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.n1,b.n3,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.dn,b.tn,b.un,gate.short41b,gate.cross15,mv.core.plain53.r0,band.cc,mn,band.xx,fine2048,oldG12,fee]
   ·rw[max_eq_right cut] at fee
    linarith only[b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.dn,b.tn,b.un,gate.short41b,gate.cross15,band.cc,mn,band.xx,fine2048,oldG12,fee,cut]
  ·intro eqdb eqdt eqdu eqix
   rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    cases sel with
    | psi =>
     simp only[MixFee62] at mfee
     rw[max_eq_left cut] at mfee
     have ratepsi8:=duo ⟨1771353450,1855393781,-1743325238,381148608,1058989629,-1440122238,-279789945,0,30901059,1144552644,26200349,39213121,-568803875,3449999826,56109577,0,8312594⟩ 45009703 ⟨by decide,by decide,by decide,by exact cLocalG256At2048x65_1⟩
     norm_num[Line53.total,Line53.offset] at ratepsi8
     have ratepsi13:=duo ⟨5731513148,1026978682,-7119572322,862510029,4776679977,-5639174006,-777581898,0,170722704,6068054911,181754055,270170683,-2622126360,388978478,271307876,114336864,0⟩ 198981711 ⟨by decide,by decide,by decide,by exact anyG70s4h512 (by decide)⟩
     norm_num[Line53.total,Line53.offset] at ratepsi13
     linarith only[b.n0,b.n1,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.dn,b.un,mv.core.plain53.r0,band.cc,mn,band.xx,fine2048,oldG4,ratepsi8,ratepsi13,oldG12,oldG16,fee,mfee]
    | aux =>
     simp only[MixFee62] at mfee
     have rateaux7:=duo ⟨11760540692,2838935792,-11999997000,3717970742,6730374691,-4174068165,-287126915,-22,1580634004,5000,279073494,412740314,-5969817464,922269342,460913825,532142872,24896271⟩ 153711540 ⟨by decide,by decide,by decide,by exact anyG70s5h256 (by decide)⟩
     norm_num[Line53.total,Line53.offset] at rateaux7
     have rateaux9:=duo ⟨1747274793,1863424263,-1750922369,562530500,883859351,-1446373851,-61775602,0,284356019,1161911176,26314014,39399667,-795637039,3488433626,56366419,45718266,5147967⟩ 25812724 ⟨by decide,by decide,by decide,by exact cLocalG256At2048x65_3⟩
     norm_num[Line53.total,Line53.offset] at rateaux9
     linarith only[b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.bn,b.dn,b.un,gate.crossFour68,band.cc,mn,band.xx,fine2048,band.zn,rateaux7,rateaux9,oldG12,oldG16,fee,mfee]
    | skip =>
     simp only[MixFee62] at mfee
     have rateskip7:=duo ⟨12000003000,3000,-11999997000,834826163,10839899882,-11674710046,-2677505692,0,1069097722,5000,408855821,951548378,-4483330195,100,140920659,352557883,318759991⟩ 0 ⟨by decide,by decide,by decide,by exact anyG70s6h512 (by decide)⟩
     norm_num[Line53.total,Line53.offset] at rateskip7
     have rateskip9:=duo ⟨1860595789,1825630537,-1715168114,354225594,1062742390,-1416951984,-442254398,0,132817855,1073355697,25779071,38636137,-398696460,2862076534,114586,55022373,25964111⟩ 0 ⟨by decide,by decide,by decide,by exact cLocalG256At2048x65_2⟩
     norm_num[Line53.total,Line53.offset] at rateskip9
     linarith only[b.n1,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.dn,b.tn,b.un,mv.core.plain53.r0,band.cc,mn,band.xx,fine2048,oldG4,rateskip7,rateskip9,oldG12,oldG16,fee]
   ·rw[max_eq_right cut] at fee
    cases sel with
    | psi =>
     simp only[MixFee62] at mfee
     rw[max_eq_right cut] at mfee
     have ratepsi8:=duo ⟨1771353450,1855393781,-1743325238,381148608,1058989629,-1440122238,-279789945,0,30901059,1144552644,26200349,39213121,-568803875,3449999826,56109577,0,8312594⟩ 45009703 ⟨by decide,by decide,by decide,by exact cLocalG256At2048x65_1⟩
     norm_num[Line53.total,Line53.offset] at ratepsi8
     have ratepsi13:=duo ⟨5731513148,1026978682,-7119572322,862510029,4776679977,-5639174006,-777581898,0,170722704,6068054911,181754055,270170683,-2622126360,388978478,271307876,114336864,0⟩ 198981711 ⟨by decide,by decide,by decide,by exact anyG70s4h512 (by decide)⟩
     norm_num[Line53.total,Line53.offset] at ratepsi13
     linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.dn,b.un,band.cc,mn,band.xx,fine2048,oldG4,ratepsi8,ratepsi13,oldG12,oldG16,fee,cut,mfee]
    | aux =>
     simp only[MixFee62] at mfee
     have rateaux7:=duo ⟨11760540692,2838935792,-11999997000,3717970742,6730374691,-4174068165,-287126915,-22,1580634004,5000,279073494,412740314,-5969817464,922269342,460913825,532142872,24896271⟩ 153711540 ⟨by decide,by decide,by decide,by exact anyG70s5h256 (by decide)⟩
     norm_num[Line53.total,Line53.offset] at rateaux7
     have rateaux9:=duo ⟨1747274793,1863424263,-1750922369,562530500,883859351,-1446373851,-61775602,0,284356019,1161911176,26314014,39399667,-795637039,3488433626,56366419,45718266,5147967⟩ 25812724 ⟨by decide,by decide,by decide,by exact cLocalG256At2048x65_3⟩
     norm_num[Line53.total,Line53.offset] at rateaux9
     linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.dn,b.un,gate.crossFour68,band.cc,mn,band.xx,fine2048,band.zn,rateaux7,rateaux9,oldG12,oldG16,fee,cut,mfee]
    | skip =>
     simp only[MixFee62] at mfee
     have rateskip7:=duo ⟨12000003000,3000,-11999997000,834826163,10839899882,-11674710046,-2677505692,0,1069097722,5000,408855821,951548378,-4483330195,100,140920659,352557883,318759991⟩ 0 ⟨by decide,by decide,by decide,by exact anyG70s6h512 (by decide)⟩
     norm_num[Line53.total,Line53.offset] at rateskip7
     have rateskip9:=duo ⟨1860595789,1825630537,-1715168114,354225594,1062742390,-1416951984,-442254398,0,132817855,1073355697,25779071,38636137,-398696460,2862076534,114586,55022373,25964111⟩ 0 ⟨by decide,by decide,by decide,by exact cLocalG256At2048x65_2⟩
     norm_num[Line53.total,Line53.offset] at rateskip9
     linarith only[b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.dn,b.un,band.cc,mn,band.xx,fine2048,oldG4,rateskip7,rateskip9,oldG12,oldG16,fee,cut,eqdt]
  intro j l g jn hn jn1 ln l1 gn gd hbad
  refine ⟨?_,?_⟩
  ·by_contra fail
   push Not at fail
   obtain ⟨bad0,bad1,bad2,bad3,bad4,bad5⟩:=fail
   rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    cases sel with
    | psi =>
     simp only[MixFee62] at mfee
     rw[max_eq_left cut] at mfee
     have ratepsi8:=duo ⟨1771353450,1855393781,-1743325238,381148608,1058989629,-1440122238,-279789945,0,30901059,1144552644,26200349,39213121,-568803875,3449999826,56109577,0,8312594⟩ 45009703 ⟨by decide,by decide,by decide,by exact cLocalG256At2048x65_1⟩
     norm_num[Line53.total,Line53.offset] at ratepsi8
     cases mode with
     | e =>
      simp only[jetFee72] at jet
      have payG2048e72H:=triple _ _ _ (payG2048e72)
      norm_num[Line53.total,Line53.offset] at payG2048e72H
      linarith only[b.n0,b.n1,b.p8,b.p11,b.p14,b.p15,b.p16,b.dn,b.sn,b.ha,b.hb,b.ixn,b.r6,u0,band.cc,mn,band.xx,fine2048,oldG4,ratepsi8,oldG12,oldG16,fee,mfee,jn,l1,hbad,bad4,jet,payG2048e72H]
     | d =>
      simp only[jetFee72] at jet
      have payG2048d72H:=triple _ _ _ (payG2048d72)
      norm_num[Line53.total,Line53.offset] at payG2048d72H
      linarith only[b.n0,b.n1,b.p8,b.p9,b.p14,b.p15,b.p16,b.dn,b.r0,b.r3,b.r4,b.r6,u0,fit65.den,band.cc,mn,band.xx,fine2048,ratepsi8,oldG12,fee,mfee,jn,l1,gn,hbad,bad4,jet,payG2048d72H]
     | z =>
      simp only[jetFee72] at jet
      have payG2048z72H:=triple _ _ _ (payG2048z72)
      norm_num[Line53.total,Line53.offset] at payG2048z72H
      linarith only[b.n0,b.n1,b.n3,b.p9,b.p10,b.p14,b.p15,b.p16,b.dn,b.un,b.r0,b.r3,b.r4,b.r6,gate.short41b,band.cc,mn,band.xx,fine2048,fee,mfee,jn,l1,gn,hbad,bad5,jet,payG2048z72H]
    | aux =>
     simp only[MixFee62] at mfee
     have rateaux7:=duo ⟨11760540692,2838935792,-11999997000,3717970742,6730374691,-4174068165,-287126915,-22,1580634004,5000,279073494,412740314,-5969817464,922269342,460913825,532142872,24896271⟩ 153711540 ⟨by decide,by decide,by decide,by exact anyG70s5h256 (by decide)⟩
     norm_num[Line53.total,Line53.offset] at rateaux7
     have rateaux9:=duo ⟨1747274793,1863424263,-1750922369,562530500,883859351,-1446373851,-61775602,0,284356019,1161911176,26314014,39399667,-795637039,3488433626,56366419,45718266,5147967⟩ 25812724 ⟨by decide,by decide,by decide,by exact cLocalG256At2048x65_3⟩
     norm_num[Line53.total,Line53.offset] at rateaux9
     rcases piv2048 with piv2048|piv2048|piv2048
     ·linarith only[b.p11,b.p14,b.p15,b.p16,b.bn,b.dn,b.sn,b.ha,b.hb,b.hm,b.ixn,b.r6,gate.cross15,u0,mn,fine2048,rateaux7,rateaux9,oldG12,oldG16,fee,mfee,jn,l1,gn,hbad,bad5,piv2048]
     ·linarith only[b.n0,b.n1,b.p15,b.p16,b.dn,b.sn,b.ha,b.hb,b.ixn,b.r0,b.r4,b.r6,gate.crossFour68,u0,mn,band.xx,fine2048,rateaux7,rateaux9,oldG12,fee,mfee,jn,l1,gn,hbad,bad5,piv2048]
     ·linarith only[b.n0,b.p8,b.p9,b.p10,b.p15,b.p16,b.dn,b.un,b.r0,b.r3,b.r6,gate.short41b,gate.cross15,band.cc,mn,band.xx,fine2048,rateaux7,oldG7,oldG12,fee,mfee,jn,l1,gd,hbad,bad5,piv2048]
    | skip =>
     simp only[MixFee62] at mfee
     have rateskip7:=duo ⟨12000003000,3000,-11999997000,834826163,10839899882,-11674710046,-2677505692,0,1069097722,5000,408855821,951548378,-4483330195,100,140920659,352557883,318759991⟩ 0 ⟨by decide,by decide,by decide,by exact anyG70s6h512 (by decide)⟩
     norm_num[Line53.total,Line53.offset] at rateskip7
     have rateskip9:=duo ⟨1860595789,1825630537,-1715168114,354225594,1062742390,-1416951984,-442254398,0,132817855,1073355697,25779071,38636137,-398696460,2862076534,114586,55022373,25964111⟩ 0 ⟨by decide,by decide,by decide,by exact cLocalG256At2048x65_2⟩
     norm_num[Line53.total,Line53.offset] at rateskip9
     linarith only[b.n0,b.n1,b.p9,b.p14,b.p15,b.p16,b.dn,b.sn,b.ha,b.r0,b.r3,b.r4,b.r6,u0,fit65.gap,band.cc,mn,band.xx,fine2048,rateskip7,rateskip9,oldG12,fee,jn,l1,gn,hbad,bad4]
   ·rw[max_eq_right cut] at fee
    cases sel with
    | psi =>
     simp only[MixFee62] at mfee
     rw[max_eq_right cut] at mfee
     have ratepsi8:=duo ⟨1771353450,1855393781,-1743325238,381148608,1058989629,-1440122238,-279789945,0,30901059,1144552644,26200349,39213121,-568803875,3449999826,56109577,0,8312594⟩ 45009703 ⟨by decide,by decide,by decide,by exact cLocalG256At2048x65_1⟩
     norm_num[Line53.total,Line53.offset] at ratepsi8
     cases mode with
     | e =>
      simp only[jetFee72] at jet
      have payG2048e72H:=triple _ _ _ (payG2048e72)
      norm_num[Line53.total,Line53.offset] at payG2048e72H
      linarith only[b.n0,b.n1,b.p9,b.p10,b.p14,b.p15,b.dn,b.r3,b.r4,u0,fit65.den,band.cc,mn,band.xx,fine2048,ratepsi8,oldG12,fee,cut,mfee,jn,l1,gn,hbad,bad4,jet,payG2048e72H]
     | d =>
      simp only[jetFee72] at jet
      have payG2048d72H:=triple _ _ _ (payG2048d72)
      norm_num[Line53.total,Line53.offset] at payG2048d72H
      linarith only[b.n0,b.n1,b.p9,b.p10,b.p14,b.p15,b.dn,b.r3,b.r4,ri,u0,fit65.gap,band.cc,mn,band.xx,fine2048,ratepsi8,oldG12,fee,mfee,jn,l1,gn,hbad,bad4,jet,payG2048d72H]
     | z =>
      simp only[jetFee72] at jet
      have payG2048z72H:=triple _ _ _ (payG2048z72)
      norm_num[Line53.total,Line53.offset] at payG2048z72H
      linarith only[b.n0,b.n1,b.n3,b.p8,b.p9,b.p14,b.p15,b.bn,b.dn,b.r0,b.r3,b.r4,gate.short41b,le,band.cc,mn,band.xx,fine2048,fee,mfee,jn,l1,gn,hbad,bad5,jet,payG2048z72H]
    | aux =>
     simp only[MixFee62] at mfee
     have rateaux7:=duo ⟨11760540692,2838935792,-11999997000,3717970742,6730374691,-4174068165,-287126915,-22,1580634004,5000,279073494,412740314,-5969817464,922269342,460913825,532142872,24896271⟩ 153711540 ⟨by decide,by decide,by decide,by exact anyG70s5h256 (by decide)⟩
     norm_num[Line53.total,Line53.offset] at rateaux7
     have rateaux9:=duo ⟨1747274793,1863424263,-1750922369,562530500,883859351,-1446373851,-61775602,0,284356019,1161911176,26314014,39399667,-795637039,3488433626,56366419,45718266,5147967⟩ 25812724 ⟨by decide,by decide,by decide,by exact cLocalG256At2048x65_3⟩
     norm_num[Line53.total,Line53.offset] at rateaux9
     rcases piv2048 with piv2048|piv2048|piv2048
     ·linarith only[b.p14,b.p15,b.bn,b.dn,b.sn,b.ha,b.hb,b.ixn,b.r4,gate.cross15,u0,mn,fine2048,rateaux7,rateaux9,oldG12,oldG16,fee,cut,mfee,jn,l1,gn,hbad,bad5,piv2048]
     ·linarith only[b.p8,b.p9,b.p15,b.bn,b.dn,b.r0,b.r3,b.r4,gate.cross15,u0,mn,band.xx,fine2048,rateaux7,rateaux9,oldG12,oldG16,fee,cut,mfee,jn,l1,gn,hbad,bad5,piv2048]
     ·linarith only[b.n0,b.p8,b.p9,b.p10,b.p15,b.dn,b.un,b.r0,b.r3,gate.short41b,gate.cross15,band.cc,mn,band.xx,fine2048,rateaux7,oldG7,oldG12,fee,cut,mfee,jn,l1,gd,hbad,bad5,piv2048]
    | skip =>
     simp only[MixFee62] at mfee
     have rateskip7:=duo ⟨12000003000,3000,-11999997000,834826163,10839899882,-11674710046,-2677505692,0,1069097722,5000,408855821,951548378,-4483330195,100,140920659,352557883,318759991⟩ 0 ⟨by decide,by decide,by decide,by exact anyG70s6h512 (by decide)⟩
     norm_num[Line53.total,Line53.offset] at rateskip7
     have rateskip9:=duo ⟨1860595789,1825630537,-1715168114,354225594,1062742390,-1416951984,-442254398,0,132817855,1073355697,25779071,38636137,-398696460,2862076534,114586,55022373,25964111⟩ 0 ⟨by decide,by decide,by decide,by exact cLocalG256At2048x65_2⟩
     norm_num[Line53.total,Line53.offset] at rateskip9
     linarith only[b.n0,b.n1,b.p9,b.p10,b.p14,b.p15,b.dn,b.r3,b.r4,u0,band.cc,mn,band.xx,fine2048,fan72,rateskip7,rateskip9,oldG12,fee,jn,l1,gd,hbad,bad3,bad4]
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.n0,b.p14,b.p15,b.p16,b.dn,b.un,b.sn,b.ha,b.r0,b.r3,b.r4,b.r6,gate.crossFour68,fit65.low,fit65.range,band.cc,mn,band.xx,fine2048,oldG0,oldG12,oldG13,fee,hn,l1,gn,hbad]
   ·rw[max_eq_right cut] at fee
    linarith only[b.n0,b.p14,b.p15,b.dn,b.un,b.sn,b.ha,b.r3,b.r4,gate.crossFour68,fit65.low,fit65.range,band.cc,mn,band.xx,fine2048,oldG0,oldG12,oldG13,fee,cut,hn,l1,gn,hbad]

theorem activeG256y60 {P:ℤ} (hp:256≤P) (lev:Levels53 P) {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard72 x z) (fit65:Fits72 x z) (src:SourceBounds72 x z)
 (fan72:10000000*x 1+22114247*x 4+11055568*x 5-11050377*x 6-1111269*z <2805127363175)
 (low:x 4+x 5≤19000) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<281065840378) (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowI x) (le:lossE x)
 (w:TriWitness72 P db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):
 Price71 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
  have split:P=256∨P=512∨P=1024∨P=2048:=by unfold Levels53 at lev;omega
  rcases split with rfl|rfl|rfl|rfl
  ·exact jetPrice256x72 gate fit65 src fan72 low crs3 mv u0 ri le w
  ·exact jetPrice512x72 gate fit65 src fan72 low crs3 mv u0 ri le w
  ·exact jetPrice1024x72 gate fit65 src fan72 low crs3 mv u0 ri le w
  ·exact jetPrice2048x72 gate fit65 src fan72 low crs3 mv u0 ri le w

end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
