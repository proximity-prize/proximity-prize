import ProximityPrize.SubmissionBinaryLower.Bare69
import ProximityPrize.SubmissionBinaryLower.FlexRebate60
import ProximityPrize.SubmissionBinaryLower.FourthEnvelopeJet72
import ProximityPrize.SubmissionBinaryLower.WallMass6469
import ProximityPrize.SubmissionBinaryLower.FourthLowJet72
import ProximityPrize.SubmissionBinaryLower.FourthUpperJet72
import ProximityPrize.SubmissionBinaryLower.Price72
import ProximityPrize.SubmissionBinaryLower.LocalwideB128d
import ProximityPrize.SubmissionBinaryLower.ScoreCaseF128x60
import ProximityPrize.SubmissionBinaryLower.ReceiptF69N1
import ProximityPrize.SubmissionBinaryLower.LocalPay72PriceProofG25663x259
import ProximityPrize.SubmissionBinaryLower.LocalPay72PriceProofF12863x330
import ProximityPrize.SubmissionBinaryLower.LocalPay72PriceProofF12863x361
import ProximityPrize.SubmissionBinaryLower.LocalPay71PriceProofG25663x70
import ProximityPrize.SubmissionBinaryLower.LocalPay71PriceProofG12863x217
import ProximityPrize.SubmissionBinaryLower.LocalPay71PriceProofF12863x239
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.Pay69PriceProofF12863N1
import ProximityPrize.SubmissionBinaryLower.Pay69PriceProofA6463N0
import ProximityPrize.SubmissionBinaryLower.AffineLocal5x68
import ProximityPrize.SubmissionBinaryLower.AffineLocal6x68
import ProximityPrize.SubmissionBinaryLower.AffineLocal7x68
import ProximityPrize.SubmissionBinaryLower.FreshF12864
import ProximityPrize.SubmissionBinaryLower.LocalF128At1024x65
import ProximityPrize.SubmissionBinaryLower.LocalF128At512x65
import ProximityPrize.SubmissionBinaryLower.PriceSiteExtra61
import ProximityPrize.SubmissionBinaryLower.Price71
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 27000000
set_option maxRecDepth 7200
theorem activeF128y60 {P:ℤ} (hp:128≤P) (lev:Levels53 P) {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ}
 (short67:1000*x 1+1266*(2*x 4+x 5)≤315435000+1186*x 6) (gate:StableGuard63 x z) (fit65:FitsBare69 x z) (low:x 4+x 5≤19000) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<281528000000) (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowI x) (le:lossE x)
 (boost0:0≤boost) (boostT:boost≤50*dt) (w:WitnessB72 .f P db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost):
 Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
  have b:=mv.base53
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨joint,cr,xr,sr,band,fee,tight73,pricesB,prices⟩:=w
  have ffee (_:Mode53.f=Mode53.f) : 4*sr+48*↑P≤24*(8*((x 18-x 19)/2)+(x 15-2*x 19-4*((x 18-x 19)/2)))+8*max 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14):=by
   exact le_trans (tight73 rfl) (le_add_of_nonneg_right (mul_nonneg (by norm_num) (le_max_left _ _)))
  have pp:128≤(P:ℚ):=by exact_mod_cast hp
  have mn:4*((x 18-x 19)/2)+2*128≤x 15-2*x 19:=by linarith only[pp,band.mn]
  simp only[Fee53] at fee
  have p1:=prices ⟨6303629368,4733421882,-15039093880,3383300220,4147641493,-5840605311,-1327324355,0,1289531002,3312955932,0,2960,-2927359912,2120,191274374,0,72727795⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rF128y60p1 hp⟩
  dsimp only [Line53.total,Line53.offset] at p1;rw[if_neg (by decide)] at p1;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at p1
  have fresh0:=prices ⟨186878661,174679378,-164059230,38677442,96880393,-69617485,-9998628,0,31514509,32775786,2466274,37147963,-70269260,4741,4436303,0,1750803⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact freshF128_0_64 hp⟩
  dsimp only [Line53.total,Line53.offset] at fresh0;rw[if_neg (by decide)] at fresh0;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at fresh0
  have fresh1:=prices ⟨183910287,175669361,-164995791,40731832,95596691,-136327923,-12792565,0,28379758,99453849,2480286,32488805,-67651025,66033,4314398,807123,1599071⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact freshF128_1_64 hp⟩
  dsimp only [Line53.total,Line53.offset] at fresh1;rw[if_neg (by decide)] at fresh1;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at fresh1
  have fresh2:=prices ⟨183951573,175655592,-164982765,40908008,95409795,-136317204,-12548954,0,27762189,50,2480091,32553608,-67308317,20,4352937,946013,1568619⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact freshF128_2_64 hp⟩
  dsimp only [Line53.total,Line53.offset] at fresh2;rw[if_neg (by decide)] at fresh2;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at fresh2
  constructor
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    have qfine128:=band.fine (by omega)
    have extra71x0:=prices ⟨5377524355,4688302098,-4494790355,1685645624,2000109753,-1225241017,-628599599,0,642997997,120,0,200,-1471312558,10,99912358,0,35722111⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71PriceProofF12863x51gen71s0r0 (by omega)⟩
    dsimp only [Line53.total,Line53.offset] at extra71x0;rw[if_neg (by decide)] at extra71x0;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at extra71x0
    have qfine128:=band.fine (by omega)
    have pmin72:128≤(P:ℚ):=by exact_mod_cast (show (128:ℤ)≤P by omega)
    linarith only[gate.short41b,gate.crossFour68,b.n0,b.n1,b.n3,b.p9,b.p15,b.p16,b.un,b.sn,b.ht,b.ha,b.r0,b.r3,b.r4,b.r6,band.cc,fee,mn,qfine128,extra71x0,pmin72,b.s]
   ·rw[max_eq_right cut] at fee
    have qfine128:=band.fine (by omega)
    have extra71x0:=prices ⟨5377524355,4688302098,-4494790355,1685645624,2000109753,-1225241017,-628599599,0,642997997,120,0,200,-1471312558,10,99912358,0,35722111⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71PriceProofF12863x51gen71s0r0 (by omega)⟩
    dsimp only [Line53.total,Line53.offset] at extra71x0;rw[if_neg (by decide)] at extra71x0;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at extra71x0
    have qfine128:=band.fine (by omega)
    have pmin72:128≤(P:ℚ):=by exact_mod_cast (show (128:ℤ)≤P by omega)
    linarith only[gate.short41b,gate.crossFour68,b.n0,b.n1,b.n3,b.p9,b.p15,b.p16,b.un,b.ht,b.r0,b.r3,b.r4,b.r6,band.cc,fee,mn,p1,qfine128,extra71x0,pmin72,mv.sn,mv.ha]
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.hz,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.op1,b.dn,b.tn,b.un,b.ixn,b.r6,pp,mn,band.cap,band.cc,p1,fee]
   ·rw[max_eq_right cut] at fee
    linarith only[b.hz,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.op1,b.dn,b.tn,b.un,pp,mn,band.cap,band.cc,p1,fee,cut]
  ·intro db0 dt0 du0 ix0
   rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    have levels:P=128∨P=256∨P=512∨P=1024∨P=2048:=by unfold Levels53 at lev;omega
    rcases levels with heq|heq|heq|heq|heq
    ·have hpp:(P:ℚ)=128:=by exact_mod_cast heq
     have fine:=band.fine (by omega)
     have cost70:=prices ⟨1540456579,1240277274,-1705043105,355239404,1044157880,-1399381284,-64500909,0,332500826,1227906356,28378375,51426119,-770169813,334927078,53668724,348527,18481774⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF128x68p836a443d35⟩
     dsimp only [Line53.total,Line53.offset] at cost70;rw[if_neg (by decide)] at cost70;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at cost70
     have qfine128:=band.fine (by omega)
     have extra71x2:=prices ⟨4233361094,8692877693,-13484026484,3083557330,3658457812,-6742014742,-1149800964,0,1175932804,9093880470,0,418109641,-2691579329,10,182922881,0,65329600⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71ScoreCaseF128x60x445gen71s0r1 (by omega)⟩
     dsimp only [Line53.total,Line53.offset] at extra71x2;rw[if_neg (by decide)] at extra71x2;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at extra71x2
     left
     rcases band.middle128 heq with extra73_0a0|extra73_0a1|⟨extra73_0a2c0,extra73_0a2c1⟩;rcases band.p128 heq with ⟨extra73_1a0c0,extra73_1a0c1,extra73_1a0c2,extra73_1a0c3,extra73_1a0c4⟩|⟨extra73_1a1c0,extra73_1a1c1,extra73_1a1c2,extra73_1a1c3⟩|⟨extra73_1a2c0,extra73_1a2c1⟩|⟨extra73_1a3c0,extra73_1a3c1,extra73_1a3c2⟩|⟨extra73_1a4c0,extra73_1a4c1,extra73_1a4c2,extra73_1a4c3⟩|extra73_1a5;linarith only[b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.dn,b.tn,b.un,band.cap,band.cc,band.xx,fee,pp,mn,cost70,extra71x2,b.n0,b.n1,b.n3,extra73_1a0c1];linarith only[b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.dn,b.tn,b.un,band.cc,band.xx,fee,pp,mn,cost70,extra71x2,b.n0,b.n1,b.n3,extra73_1a1c0,extra73_1a1c1];linarith only[b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.dn,b.tn,b.un,band.cc,band.xx,fee,pp,mn,cost70,extra71x2,b.n0,b.n1,b.n3,extra73_1a2c0,extra73_1a2c1];linarith only[b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.dn,b.tn,b.un,band.cc,band.xx,fee,pp,mn,cost70,extra71x2,b.n0,b.n1,b.n3,extra73_1a3c1,extra73_1a3c2];linarith only[b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.dn,b.tn,b.un,band.cap,band.cc,band.xx,fee,pp,cost70,extra71x2,b.n0,b.n1,b.n3,b.p14,extra73_1a4c2];linarith only[extra73_0a0,extra73_1a5];linarith only[b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.dn,b.tn,b.un,band.cc,band.xx,fee,pp,mn,cost70,qfine128,extra71x2,b.n1,b.n3,fresh2,extra73_0a1];linarith only[b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.dn,b.tn,b.un,band.cc,band.xx,fee,pp,mn,p1,cost70,extra71x2,b.n0,b.n1,b.n3,extra73_0a2c1]
    ·have hpp:(P:ℚ)=256:=by exact_mod_cast heq
     have fine2:=band.fine256 (by omega)
     have qfine256:=band.fine256 (by omega)
     have extra71x0:=prices ⟨18391577157,30000003000,-29999997000,1577786022,21806890262,-6615339716,1577778022,0,7130016196,30000005000,884600347,1828299164,-16157646671,100,1068573086,0,396112011⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay71PriceProofF12863x181⟩
     dsimp only [Line53.total,Line53.offset] at extra71x0;rw[if_neg (by decide)] at extra71x0;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at extra71x0
     have extra71x1:=prices ⟨5377524355,4688302098,-4494790355,1685645624,2000109753,-1225241017,-628599599,0,642997997,120,0,200,-1471312558,10,99912358,0,35722111⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71PriceProofF12863x49gen71s0r13 (by omega)⟩
     dsimp only [Line53.total,Line53.offset] at extra71x1;rw[if_neg (by decide)] at extra71x1;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at extra71x1
     have extra72a89x0:=prices ⟨1874115078,1745051683,-1638890146,379739633,974463391,-1354196004,-98362578,0,313928098,10,24637703,379802191,-703100030,10000,44973642,0,17440449⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact cLocalF128At256x65_1⟩
     dsimp only [Line53.total,Line53.offset] at extra72a89x0;rw[if_neg (by decide)] at extra72a89x0;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at extra72a89x0
     left
     rcases band.p256 heq with ⟨extra73_0a0c0,extra73_0a0c1,extra73_0a0c2,extra73_0a0c3,extra73_0a0c4⟩|⟨extra73_0a1c0,extra73_0a1c1,extra73_0a1c2,extra73_0a1c3⟩|⟨extra73_0a2c0,extra73_0a2c1⟩|⟨extra73_0a3c0,extra73_0a3c1,extra73_0a3c2⟩|⟨extra73_0a4c0,extra73_0a4c1,extra73_0a4c2⟩|⟨extra73_0a5c0,extra73_0a5c1,extra73_0a5c2⟩|extra73_0a6;linarith only[b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.tn,b.un,band.cap,band.cc,fee,p1,db0,hpp,extra71x0,extra71x1,cut,extra73_0a0c0];linarith only[b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.tn,b.un,band.cap,band.cc,fee,p1,db0,hpp,extra71x0,extra71x1,cut,extra73_0a1c0];linarith only[b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.tn,b.un,band.cc,fee,p1,db0,hpp,extra71x0,extra71x1,cut,extra73_0a2c0,extra73_0a2c1];linarith only[b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.tn,b.un,band.cc,fee,p1,db0,hpp,extra71x0,band.mn,extra72a89x0,b.n1,extra73_0a3c0,extra73_0a3c2];linarith only[b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.tn,b.un,band.cap,band.cc,fee,p1,db0,hpp,extra71x0,band.mn,extra72a89x0,b.n1,extra73_0a4c0];linarith only[b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.tn,b.un,band.cap,band.cc,fee,p1,db0,hpp,extra71x0,band.mn,extra72a89x0,b.n1,extra73_0a5c0];linarith only[b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.tn,b.un,band.cap,band.cc,fee,p1,db0,hpp,extra71x0,band.mn,extra72a89x0,b.n1,extra73_0a6]
    ·have hpp:(P:ℚ)=512:=by exact_mod_cast heq
     have fine2:=band.fine256 (by omega)
     have cost70:=prices ⟨319518695,263774152,-361793545,71718665,225238262,-296940927,-11998662,0,71959204,593886855,6019011,9007522,-166015759,70076254,11522438,0,3997734⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF512x68p9ed7eb5a8b⟩
     dsimp only [Line53.total,Line53.offset] at cost70;rw[if_neg (by decide)] at cost70;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at cost70
     have qfine512:=band.fine512 (by omega)
     left
     rcases band.p512 heq with ⟨extra73_0a0c0,extra73_0a0c1,extra73_0a0c2,extra73_0a0c3,extra73_0a0c4⟩|⟨extra73_0a1c0,extra73_0a1c1,extra73_0a1c2,extra73_0a1c3⟩|⟨extra73_0a2c0,extra73_0a2c1⟩|⟨extra73_0a3c0,extra73_0a3c1,extra73_0a3c2⟩|extra73_0a4;linarith only[b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.tn,b.un,band.cap,band.cc,fee,p1,db0,hpp,cost70,band.mn,extra73_0a0c1];linarith only[b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.tn,b.un,band.cc,fee,p1,db0,hpp,cost70,band.mn,qfine512,extra73_0a1c0];linarith only[b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.tn,b.un,band.cc,fee,p1,db0,hpp,cost70,band.mn,qfine512,extra73_0a2c0];linarith only[b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.tn,b.un,band.cc,fee,p1,db0,hpp,cost70,band.mn,qfine512,extra73_0a3c0];linarith only[b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.tn,b.un,band.cc,fee,p1,db0,hpp,cost70,band.mn,qfine512,extra73_0a4]
    ·have hpp:(P:ℚ)=1024:=by exact_mod_cast heq
     have fine2:=band.fine256 (by omega)
     have cost70:=prices ⟨1507417512,1251296145,-1715467362,342288099,1065687217,-718932668,-45326947,0,338442508,300850424,28534339,42612462,-795262416,4394152,57799392,0,18802362⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF1024x68p90f6fabd81⟩
     dsimp only [Line53.total,Line53.offset] at cost70;rw[if_neg (by decide)] at cost70;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at cost70
     left
     have extra73_0:=band.fine512 (by omega)
     rcases band.p1024 heq with ⟨extra73_1a0c0,extra73_1a0c1,extra73_1a0c2,extra73_1a0c3,extra73_1a0c4⟩|extra73_1a1;linarith only[b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.dn,b.tn,b.un,band.cc,fee,p1,band.mn,cost70,hpp,b.p14,extra73_1a0c1];linarith only[b.n0,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.dn,b.tn,b.un,band.cc,fee,p1,band.mn,cost70,hpp,extra73_0,extra73_1a1]
    ·have hpp:(P:ℚ)=2048:=by exact_mod_cast heq
     have fine3:=band.fine2048 (by omega)
     left
     rcases band.mass2048x69 heq with extra73_0a0|extra73_0a1;linarith only[b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.dn,b.tn,b.un,gate.short41b,band.xx,fee,p1,fresh1,band.mn,hpp,fine3,b.p17,extra73_0a0];linarith only[b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.dn,b.tn,b.un,gate.short41b,band.cc,band.xx,fee,p1,fresh1,band.mn,hpp,fine3,b.p17,extra73_0a1]
   ·rw[max_eq_right cut] at fee
    rcases band.over128 lev hp with smallJ|bigY
    ·have levels:P=128∨P=256∨P=512∨P=1024∨P=2048:=by unfold Levels53 at lev;omega
     rcases levels with heq|heq|heq|heq|heq
     ·have hpp:(P:ℚ)=128:=by exact_mod_cast heq
      have cost70:=prices ⟨1722512972,1757751156,-1650904316,411851349,952238031,-1364082360,-128445027,0,284969973,1650934326,24817455,320034677,-681220278,10000,43842819,8062717,16055628⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cLocalF128At128x65_1⟩
      dsimp only [Line53.total,Line53.offset] at cost70;rw[if_neg (by decide)] at cost70;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at cost70
      have extra72a111x0:=prices ⟨10000003000,9790651988,-9398112841,2211363646,5464840522,-7676203768,-649673666,0,1414141247,120,139567346,10083787296,-3851666190,10,282410783,95249003,81209208⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay72PriceProofF12863x136gen71br11 (by omega)⟩
      dsimp only [Line53.total,Line53.offset] at extra72a111x0;rw[if_neg (by decide)] at extra72a111x0;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at extra72a111x0
      have extra72a111x1:=prices ⟨30000003000,30000003000,-29999997000,954453284,21684791066,-22639228350,954445284,0,6923144721,5000,1120851987,10651896764,-14954546748,100,760334483,97732247,387333936⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay72PriceProofF12863x182⟩
      dsimp only [Line53.total,Line53.offset] at extra72a111x1;rw[if_neg (by decide)] at extra72a111x1;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at extra72a111x1
      have extra72a111x2:=prices ⟨27816122853,25134607682,-39999997000,8813678525,18666627913,-27480306037,-2552620654,0,5692320613,40000000120,391307413,1533139424,-13688785103,10,952501088,102151287,319077570⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay72PriceProofF12863x215tr0⟩
      dsimp only [Line53.total,Line53.offset] at extra72a111x2;rw[if_neg (by decide)] at extra72a111x2;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at extra72a111x2
      left
      have freshOffer73x1:=prices ⟨1540456579,1240277274,-1705043105,355239404,1044157880,-1399381284,-64500909,0,332500826,1227906356,28378375,51426119,-770169813,334927078,53668724,348527,18481774⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF128x68p836a443d35⟩
      dsimp only [Line53.total,Line53.offset] at freshOffer73x1;rw[if_neg (by decide)] at freshOffer73x1;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at freshOffer73x1
      have freshOffer73x19:=prices ⟨30000003000,30000003000,-29999997000,1095310805,18107656758,-19202967163,-934465247,0,1543552109,30000000120,861795946,1544960143,-10882390586,10,1006043660,1117990251,116808180⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay71PriceProofF12863x162y0r3⟩
      dsimp only [Line53.total,Line53.offset] at freshOffer73x19;rw[if_neg (by decide)] at freshOffer73x19;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at freshOffer73x19
      rcases band.price128 heq with extra73_0a0|⟨extra73_0a1c0,extra73_0a1c1,extra73_0a1c2⟩|⟨extra73_0a2c0,extra73_0a2c1,extra73_0a2c2⟩|⟨extra73_0a3c0,extra73_0a3c1,extra73_0a3c2⟩|⟨extra73_0a4c0,extra73_0a4c1,extra73_0a4c2⟩|⟨extra73_0a5c0,extra73_0a5c1,extra73_0a5c2⟩|⟨extra73_0a6c0,extra73_0a6c1,extra73_0a6c2,extra73_0a6c3⟩|⟨extra73_0a7c0,extra73_0a7c1,extra73_0a7c2⟩|extra73_0a8;linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.tn,b.un,band.cc,band.xx,fee,mn,db0,smallJ,hpp,extra72a111x1,extra72a111x2,b.n3,freshOffer73x19,extra73_0a0];linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.tn,b.un,band.cc,band.xx,fee,mn,db0,hpp,extra72a111x1,extra72a111x2,b.n3,freshOffer73x19,extra73_0a1c0,extra73_0a1c2];linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.tn,b.un,band.cc,band.xx,fee,db0,hpp,extra72a111x1,extra72a111x2,b.n3,freshOffer73x19,extra73_0a2c0,extra73_0a2c1,extra73_0a2c2];linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.tn,b.un,band.cc,band.xx,fee,mn,db0,hpp,extra72a111x1,extra72a111x2,b.n3,freshOffer73x19,extra73_0a3c0,extra73_0a3c2];linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.tn,b.un,band.cc,band.xx,fee,db0,hpp,extra72a111x1,extra72a111x2,b.n3,freshOffer73x19,extra73_0a4c0,extra73_0a4c1,extra73_0a4c2];linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.tn,b.un,band.cc,band.xx,fee,mn,db0,hpp,extra72a111x1,extra72a111x2,b.n3,freshOffer73x19,extra73_0a5c0,extra73_0a5c2];linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.tn,b.un,band.cc,band.xx,fee,mn,db0,hpp,cost70,extra72a111x2,freshOffer73x1,freshOffer73x19,extra73_0a6c0,extra73_0a6c2];linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.tn,b.un,band.cc,band.xx,fee,mn,db0,hpp,cost70,extra72a111x0,extra72a111x2,freshOffer73x1,freshOffer73x19,extra73_0a7c1];linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.tn,b.un,band.cc,band.xx,fee,mn,db0,smallJ,hpp,extra72a111x0,extra72a111x1,extra72a111x2,freshOffer73x19,extra73_0a8]
     ·have hpp:(P:ℚ)=256:=by exact_mod_cast heq
      have extra72a117x0:=prices ⟨1000003000,979067899,-939808584,216165589,551470788,-767620377,-65547698,0,142798091,692101826,13957234,45806162,-389906026,100,29000696,9368458,8193462⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay72PriceProofF12863x117⟩
      dsimp only [Line53.total,Line53.offset] at extra72a117x0;rw[if_neg (by decide)] at extra72a117x0;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at extra72a117x0
      have extra72a117x1:=prices ⟨26843054027,26843054027,-29999997000,5998810647,18477094675,-24475889322,-1937512249,0,4117724255,22108732617,545359751,1544891592,-12669651181,100,988479103,483356612,242189031⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay72PriceProofF12863x330⟩
      dsimp only [Line53.total,Line53.offset] at extra72a117x1;rw[if_neg (by decide)] at extra72a117x1;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at extra72a117x1
      left
      rcases band.p256 heq with ⟨extra73_0a0c0,extra73_0a0c1,extra73_0a0c2,extra73_0a0c3,extra73_0a0c4⟩|⟨extra73_0a1c0,extra73_0a1c1,extra73_0a1c2,extra73_0a1c3⟩|⟨extra73_0a2c0,extra73_0a2c1⟩|⟨extra73_0a3c0,extra73_0a3c1,extra73_0a3c2⟩|⟨extra73_0a4c0,extra73_0a4c1,extra73_0a4c2⟩|⟨extra73_0a5c0,extra73_0a5c1,extra73_0a5c2⟩|extra73_0a6;linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,band.cc,band.xx,fee,p1,db0,dt0,du0,cut,hpp,band.mn,extra72a117x0,extra72a117x1,extra73_0a0c1];linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,band.cc,band.xx,fee,p1,db0,dt0,du0,cut,hpp,band.mn,extra72a117x0,extra72a117x1,extra73_0a1c1];linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,band.cc,band.xx,fee,p1,db0,dt0,du0,cut,hpp,band.mn,extra72a117x0,extra72a117x1,extra73_0a2c1];linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,band.cc,band.xx,fee,p1,db0,dt0,du0,cut,hpp,band.mn,extra72a117x0,extra72a117x1,extra73_0a3c0,extra73_0a3c2];linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,band.cc,band.xx,fee,p1,db0,dt0,du0,cut,smallJ,hpp,band.mn,extra72a117x0,extra72a117x1,extra73_0a4c0];linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,band.cc,band.xx,fee,p1,db0,dt0,du0,cut,smallJ,hpp,band.mn,extra72a117x0,extra72a117x1,extra73_0a5c0];linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,band.cc,band.xx,fee,p1,db0,dt0,du0,cut,smallJ,hpp,band.mn,extra72a117x0,extra72a117x1,extra73_0a6]
     ·have hpp:(P:ℚ)=512:=by exact_mod_cast heq
      have qfine512:=band.fine512 (by omega)
      have extra71x0:=prices ⟨1000003000,979067899,-939808584,214083219,553553158,-767620377,-65023847,0,141292295,857634504,13957234,1011887032,-389633812,100,28933054,10022723,8127981⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay71PriceProofF12863x100⟩
      dsimp only [Line53.total,Line53.offset] at extra71x0;rw[if_neg (by decide)] at extra71x0;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at extra71x0
      have extra71x1:=prices ⟨13781938580,30000003000,-29999997000,-895016211,22850858073,-21955825862,-895024211,0,1454412008,5000,1323620457,1970308850,-12806621996,100,1090883315,1695586444,111877847⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay71PriceProofF12863x223⟩
      dsimp only [Line53.total,Line53.offset] at extra71x1;rw[if_neg (by decide)] at extra71x1;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at extra71x1
      have extra71x2:=prices ⟨4233361094,8692877693,-13484026484,3083557330,3658457812,-6742014742,-1149800964,0,1175932804,9093880470,0,418109641,-2691579329,10,182922881,0,65329600⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71ScoreCaseF128x60x445gen71s0r1 (by omega)⟩
      dsimp only [Line53.total,Line53.offset] at extra71x2;rw[if_neg (by decide)] at extra71x2;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at extra71x2
      have taxU72x0:=prices ⟨11629806560,11629806560,-19752314912,323056670,14676959330,-15000000000,-610302487,0,991740508,30000005000,703332942,1266004396,-8658017862,100,849713096,990179846,76287731⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay72PriceProofF12863x361⟩
      dsimp only [Line53.total,Line53.offset] at taxU72x0;rw[if_neg (by decide)] at taxU72x0;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at taxU72x0
      have taxU72x1:=prices ⟨26893981675,26893981675,-29999997000,5907655557,18570138087,-24477777644,-1902237604,0,4024781671,5000,544476655,871413285,-12635047128,100,992536122,510505875,237779700⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay72PriceProofF12863x370⟩
      dsimp only [Line53.total,Line53.offset] at taxU72x1;rw[if_neg (by decide)] at taxU72x1;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at taxU72x1
      have taxU72x2:=prices ⟨319518695,263774152,-361793545,71718665,225238262,-296940927,-11998662,0,71959204,593886855,6019011,9007522,-166015759,70076254,11522438,0,3997734⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact cashF512x68p9ed7eb5a8b⟩
      dsimp only [Line53.total,Line53.offset] at taxU72x2;rw[if_neg (by decide)] at taxU72x2;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at taxU72x2
      by_cases unitFail72:342316128000 - 1100000*x 1 - 20000*back - 1433000*x 4 - 1403000*x 5+1346750*x 6≤0
      ·exact .inl unitFail72
      right
      refine ⟨?_,?_,?_⟩
      ·linarith only[b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.dn,b.tn,band.cc,band.xx,fee,p1,du0,cut,smallJ,hpp,qfine512,extra71x1,extra71x2,taxU72x0,unitFail72]
      ·rcases band.p512 heq with ⟨extra73_0a0c0,extra73_0a0c1,extra73_0a0c2,extra73_0a0c3,extra73_0a0c4⟩|⟨extra73_0a1c0,extra73_0a1c1,extra73_0a1c2,extra73_0a1c3⟩|⟨extra73_0a2c0,extra73_0a2c1⟩|⟨extra73_0a3c0,extra73_0a3c1,extra73_0a3c2⟩|extra73_0a4;linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.dn,b.tn,band.cc,band.xx,fee,du0,hpp,band.mn,taxU72x0,taxU72x2,ri,b.n3,b.p14,extra73_0a0c1];linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.dn,b.tn,band.cc,band.xx,fee,du0,hpp,extra71x0,extra71x2,band.mn,taxU72x1,taxU72x2,extra73_0a1c0,extra73_0a1c1];linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.dn,b.tn,band.cc,band.xx,fee,du0,hpp,extra71x0,extra71x2,band.mn,taxU72x1,taxU72x2,qfine512,extra73_0a2c0];linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.dn,b.tn,band.cc,band.xx,fee,du0,hpp,extra71x2,band.mn,taxU72x1,b.n3,cut,qfine512,extra73_0a3c0];linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.dn,b.tn,band.cc,band.xx,fee,du0,smallJ,hpp,extra71x2,band.mn,taxU72x1,taxU72x2,b.n3,extra73_0a4]
      ·rcases band.p512 heq with ⟨extra73_0a0c0,extra73_0a0c1,extra73_0a0c2,extra73_0a0c3,extra73_0a0c4⟩|⟨extra73_0a1c0,extra73_0a1c1,extra73_0a1c2,extra73_0a1c3⟩|⟨extra73_0a2c0,extra73_0a2c1⟩|⟨extra73_0a3c0,extra73_0a3c1,extra73_0a3c2⟩|extra73_0a4;linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.dn,b.tn,band.cc,band.xx,fee,du0,hpp,band.mn,taxU72x0,taxU72x2,ri,b.n3,b.p14,extra73_0a0c1];linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.dn,b.tn,band.cc,band.xx,fee,du0,hpp,extra71x0,extra71x2,band.mn,taxU72x1,taxU72x2,extra73_0a1c0,extra73_0a1c1];linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.dn,b.tn,band.cc,band.xx,fee,du0,hpp,extra71x0,extra71x2,band.mn,taxU72x1,taxU72x2,qfine512,extra73_0a2c0];linarith only[b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.dn,b.tn,band.cc,band.xx,fee,du0,hpp,extra71x0,extra71x2,band.mn,taxU72x1,b.n3,cut,qfine512,extra73_0a3c0];linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.dn,b.tn,band.cc,band.xx,fee,du0,smallJ,hpp,extra71x2,band.mn,taxU72x1,taxU72x2,b.n3,extra73_0a4]
     ·have hpp:(P:ℚ)=1024:=by exact_mod_cast heq
      have qfine512:=band.fine512 (by omega)
      have extra72a132x1:=prices ⟨1507417512,1251296145,-1715467362,342288099,1065687217,-718932668,-45326947,0,338442508,300850424,28534339,42612462,-795262416,4394152,57799392,0,18802362⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact cashF1024x68p90f6fabd81⟩
      dsimp only [Line53.total,Line53.offset] at extra72a132x1;rw[if_neg (by decide)] at extra72a132x1;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at extra72a132x1
      have extra72a132x2:=prices ⟨4233361094,8692877693,-13484026484,3083557330,3658457812,-6742014742,-1149800964,0,1175932804,9093880470,0,418109641,-2691579329,10,182922881,0,65329600⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71ScoreCaseF128x60x445gen71s0r1 (by omega)⟩
      dsimp only [Line53.total,Line53.offset] at extra72a132x2;rw[if_neg (by decide)] at extra72a132x2;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at extra72a132x2
      left
      have freshOffer73x9:=prices ⟨19521337131,19580484245,-21861169270,4277161411,13560663989,-17837809400,-1398465390,0,2960301495,30000005000,396521403,593631317,-9229656991,30000000100,716985997,372491264,174808174⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay72PriceProofF12863x398⟩
      dsimp only [Line53.total,Line53.offset] at freshOffer73x9;rw[if_neg (by decide)] at freshOffer73x9;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at freshOffer73x9
      have freshOffer73x10:=prices ⟨1481846933,987160488,-1382869081,308431379,826438033,-1134862392,-98321879,0,213407881,10,23112251,153464397,-573901893,10000,39576161,15632734,12290235⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF1024L70x1521x1⟩
      dsimp only [Line53.total,Line53.offset] at freshOffer73x10;rw[if_neg (by decide)] at freshOffer73x10;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at freshOffer73x10
      rcases band.p1024 heq with ⟨extra73_0a0c0,extra73_0a0c1,extra73_0a0c2,extra73_0a0c3,extra73_0a0c4⟩|extra73_0a1;linarith only[b.tn,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.dn,b.un,band.cc,band.xx,fee,hpp,band.mn,extra72a132x1,extra72a132x2,b.n0,freshOffer73x9,extra73_0a0c1];linarith only[b.tn,b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.dn,b.un,band.cc,band.xx,fee,hpp,band.mn,qfine512,extra72a132x1,extra72a132x2,b.n0,freshOffer73x10,extra73_0a1]
     ·have hpp:(P:ℚ)=2048:=by exact_mod_cast heq
      have fine3:=band.fine2048 (by omega)
      left
      rcases band.mass2048x69 heq with extra73_0a0|extra73_0a1;linarith only[b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.dn,b.tn,b.un,gate.short41b,band.xx,fee,p1,fresh1,cut,band.mn,hpp,fine3,extra73_0a0];linarith only[b.n1,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.dn,b.tn,b.un,gate.short41b,band.cc,band.xx,fee,p1,fresh1,cut,band.mn,hpp,fine3,extra73_0a1]
    ·have qfine128:=band.fine (by omega)
     have extra72a136x0:=prices ⟨10000003000,9790651988,-9398112841,2211363646,5464840522,-7676203768,-649673666,0,1414141247,120,139567346,10083787296,-3851666190,10,282410783,95249003,81209208⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay72PriceProofF12863x136gen71br11 (by omega)⟩
     dsimp only [Line53.total,Line53.offset] at extra72a136x0;rw[if_neg (by decide)] at extra72a136x0;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at extra72a136x0
     left
     have levels73:P=128∨P=256∨P=512∨P=1024∨P=2048:=by unfold Levels53 at lev;omega
     rcases levels73 with heq|heq|heq|heq|heq
     ·have hpp:(P:ℚ)=128:=by exact_mod_cast heq
      have freshOffer73x1:=prices ⟨1540456579,1240277274,-1705043105,355239404,1044157880,-1399381284,-64500909,0,332500826,1227906356,28378375,51426119,-770169813,334927078,53668724,348527,18481774⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF128x68p836a443d35⟩
      dsimp only [Line53.total,Line53.offset] at freshOffer73x1;rw[if_neg (by decide)] at freshOffer73x1;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at freshOffer73x1
      have freshOffer73x4:=prices ⟨4233361094,8692877693,-13484026484,3083557330,3658457812,-6742014742,-1149800964,0,1175932804,9093880470,0,418109641,-2691579329,10,182922881,0,65329600⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71ScoreCaseF128x60x445gen71s0r1 (by omega)⟩
      dsimp only [Line53.total,Line53.offset] at freshOffer73x4;rw[if_neg (by decide)] at freshOffer73x4;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at freshOffer73x4
      have freshOffer73x9:=prices ⟨1722512972,1757751156,-1650904316,411851349,952238031,-1364082360,-128445027,0,284969973,1650934326,24817455,320034677,-681220278,10000,43842819,8062717,16055628⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cLocalF128At128x65_1⟩
      dsimp only [Line53.total,Line53.offset] at freshOffer73x9;rw[if_neg (by decide)] at freshOffer73x9;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at freshOffer73x9
      have freshOffer73x22:=prices ⟨40000003000,39961953943,-39999997000,7905604306,26821374522,-34726978427,-2640439040,0,5534909292,34610869473,872379563,2243617817,-18139819388,10,1450425309,812157269,330054885⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay72PriceProofF12863x294tsvr0⟩
      dsimp only [Line53.total,Line53.offset] at freshOffer73x22;rw[if_neg (by decide)] at freshOffer73x22;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at freshOffer73x22
      rcases (band.envelope128 heq).2.2 with extra73_0a0|extra73_0a1|extra73_0a2;linarith only[bigY,extra73_0a0];linarith only[b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.dn,b.tn,band.cc,band.xx,fee,pp,mn,du0,bigY,b.n0,freshOffer73x1,freshOffer73x4,freshOffer73x9,freshOffer73x22,extra73_0a1];linarith only[gate.wr72,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.bn,b.dn,b.tn,band.cc,band.xx,fee,pp,mn,p1,du0,qfine128,extra72a136x0,extra73_0a2]
     ·have hpp:(P:ℚ)=256:=by exact_mod_cast heq
      have freshOffer73x3:=prices ⟨1874115078,1745051683,-1638890146,379739633,974463391,-1354196004,-98362578,0,313928098,10,24637703,379802191,-703100030,10000,44973642,0,17440449⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact cLocalF128At256x65_1⟩
      dsimp only [Line53.total,Line53.offset] at freshOffer73x3;rw[if_neg (by decide)] at freshOffer73x3;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at freshOffer73x3
      linarith only[gate.wr72,b.p8,b.p9,b.p10,b.p11,b.p15,b.bn,b.dn,b.tn,band.cc,fee,p1,du0,bigY,qfine128,ri,b.n3,band.mn,hpp,freshOffer73x3]
     ·have hpp:(P:ℚ)=512:=by exact_mod_cast heq
      have extra73_0:=band.fine512 (by omega)
      linarith only[gate.wr72,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.dn,b.tn,band.cc,band.xx,fee,p1,du0,bigY,b.n3,band.mn,fresh1,hpp,extra73_0]
     ·have hpp:(P:ℚ)=1024:=by exact_mod_cast heq
      have extra73_0:=band.fine512 (by omega)
      linarith only[gate.wr72,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.dn,b.tn,band.cc,band.xx,fee,p1,du0,bigY,b.n3,band.mn,fresh1,hpp,extra73_0]
     ·have hpp:(P:ℚ)=2048:=by exact_mod_cast heq
      have extra73_0:=band.fine2048 (by omega)
      linarith only[b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.dn,b.tn,band.cc,band.xx,fee,p1,du0,bigY,gate.cross13,fit65.low,mv.ht,band.mn,fresh1,cut,hpp,extra73_0]
  intro j l g jn jt jo ln lm gn gm failureB
  have failure:-341516128000+1100000*x 1+20000*back+3863250*x 4+1413000*x 5-1336750*x 6-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j-8100000*l+12000000*g≤0:=by linarith only[failureB,boost0]
  refine ⟨?_,?_⟩
  ·refine Classical.byContradiction ?_
   intro avoidF128x73
   have blocks73:=avoidF128x73
   push Not at blocks73
   obtain ⟨deny73_0,deny73_1,deny73_2,deny73_3,deny73_4,deny73_5,deny73_6,deny73_7⟩:=blocks73
   apply avoidF128x73
   have levels:P=128∨P=256∨P=512∨P=1024∨P=2048:=by unfold Levels53 at lev;omega
   rcases levels with heq|heq|heq|heq|heq
   ·have hpp:(P:ℚ)=128:=by exact_mod_cast heq
    have fine:=band.fine hp
    have paid70x1:=prices ⟨20314805,30000,-71014182,2570308,50143562,-52706849,-3378860,0,6101705,161207508,2921775,19141498,-29212719,10000,1886313,3001562,422359⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF128L70x1389x0⟩
    dsimp only [Line53.total,Line53.offset] at paid70x1;rw[if_neg (by decide)] at paid70x1;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at paid70x1
    have paid70x3:=prices ⟨1626599904,1211547583,-1677863760,374482787,1002548850,-1377015637,-110623549,0,237842541,5000,27971726,83603485,-698319815,100,54277718,22125057,13827944⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF128x68p76ca51c093⟩
    dsimp only [Line53.total,Line53.offset] at paid70x3;rw[if_neg (by decide)] at paid70x3;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at paid70x3
    have paid70x4:=prices ⟨1540456579,1240277274,-1705043105,355239404,1044157880,-1399381284,-64500909,0,332500826,1227906356,28378375,51426119,-770169813,334927078,53668724,348527,18481774⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF128x68p836a443d35⟩
    dsimp only [Line53.total,Line53.offset] at paid70x4;rw[if_neg (by decide)] at paid70x4;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at paid70x4
    have lowF:x 15-2*x 19≤512 → ((x 15-2*x 19=256∧joint≤1∧(x 18-x 19)/2=0∧cr≤0∧xr≤0)∨(x 15-2*x 19=512∧joint≤128∧(x 18-x 19)/2=0∧cr≤0)):=by
     intro hy
     rcases band.p128 heq with a|⟨e,t,cz,cc⟩|⟨e,_⟩|⟨e,_⟩|⟨e,_⟩|e
     ·exact .inl a
     ·exact .inr ⟨e,le_trans ((band.envelope128 heq).1 e) (by norm_num),cz,cc⟩
     ·linarith only[hy,e]
     ·linarith only[hy,e]
     ·linarith only[hy,e]
     ·linarith only[hy,e]
    rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    ·rw[max_eq_left cut] at fee
     rcases band.price128 heq with hy|⟨e0,e1,e2⟩|⟨e0,e1,e2⟩|⟨e0,e1,e2⟩|⟨e0,e1,e2⟩|⟨e0,e1,e2⟩|⟨e0,e1,e2,e3⟩|⟨e0,e2,bnd⟩|e0
     ·rcases lowF hy with ⟨e0,e1,e2,e3,e4⟩|⟨e0,e1,e2,e3⟩
      ·exfalso
       have line73x0:=pricesB ⟨38475149855408861130834802772356391985664,0x71117c52773b0becdffbe0a51cd0476200,-0xa969eeabf869d77df82e381a6b3e55e200,0x64e25c2aaecbdb312489902963a3c41ac,0x578521cb843009d8d2945f7b08f1999a54,-0x5dd3478e2f1cc78be4dcf87d9f2bd5dc00,0x64e25c2aaecbdb312489902963a3c41ac,0,0x60315610dccdeaa9c0fb101e10d40b1b4c,0xa969eeabf869d77df82e381a6b3e55e200,0x3a5b9b0145cbe51f6b58b602a38445e00,0,-0x40cedb0185f1b359adbe6274878f4bbea6,0,0x445d502b867d193426d2822f6f9fbf3c6,0,541240691292782726949551906525930804425⟩ ⟨by decide,by decide,by decide,by rw[heq];exact F128Mass73x243m0⟩
       norm_num[Line53.total,Line53.offset] at line73x0
       linarith only[jo,b.n3,b.p8,b.p9,b.p10,b.p14,b.p15,b.p16,b.sn,b.ha,b.r0,b.r6,u0,fee,jn,lm,gn,gm,paid70x4,paid70x1,e0,e1,e3,e4,hpp,mv.tn,failureB,deny73_4,line73x0]
      ·exfalso
       have line73x0:=pricesB ⟨38475149855408861130834802772356391985664,0x71117c52773b0becdffbe0a51cd0476200,-0xa969eeabf869d77df82e381a6b3e55e200,0x64e25c2aaecbdb312489902963a3c41ac,0x578521cb843009d8d2945f7b08f1999a54,-0x5dd3478e2f1cc78be4dcf87d9f2bd5dc00,0x64e25c2aaecbdb312489902963a3c41ac,0,0x60315610dccdeaa9c0fb101e10d40b1b4c,0xa969eeabf869d77df82e381a6b3e55e200,0x3a5b9b0145cbe51f6b58b602a38445e00,0,-0x40cedb0185f1b359adbe6274878f4bbea6,0,0x445d502b867d193426d2822f6f9fbf3c6,0,541240691292782726949551906525930804425⟩ ⟨by decide,by decide,by decide,by rw[heq];exact F128Mass73x243m0⟩
       norm_num[Line53.total,Line53.offset] at line73x0
       linarith only[jo,b.n3,b.p8,b.p9,b.p10,b.p14,b.p15,b.p16,b.sn,b.ha,b.r0,b.r6,band.xx,u0,fee,jn,lm,gn,gm,paid70x4,paid70x1,e0,e1,e3,hpp,mv.tn,failureB,deny73_4,line73x0]
     ·exfalso
      have line73x0:=pricesB ⟨38475149855408861130834802772356391985664,0x71117c52773b0becdffbe0a51cd0476200,-0xa969eeabf869d77df82e381a6b3e55e200,0x64e25c2aaecbdb312489902963a3c41ac,0x578521cb843009d8d2945f7b08f1999a54,-0x5dd3478e2f1cc78be4dcf87d9f2bd5dc00,0x64e25c2aaecbdb312489902963a3c41ac,0,0x60315610dccdeaa9c0fb101e10d40b1b4c,0xa969eeabf869d77df82e381a6b3e55e200,0x3a5b9b0145cbe51f6b58b602a38445e00,0,-0x40cedb0185f1b359adbe6274878f4bbea6,0,0x445d502b867d193426d2822f6f9fbf3c6,0,541240691292782726949551906525930804425⟩ ⟨by decide,by decide,by decide,by rw[heq];exact F128Mass73x243m0⟩
      norm_num[Line53.total,Line53.offset] at line73x0
      linarith only[jo,b.n3,b.p8,b.p9,b.p10,b.p15,b.p16,b.sn,b.ha,b.r0,b.r6,band.cc,band.xx,u0,fee,jn,lm,gn,gm,paid70x4,paid70x1,e0,e1,e2,hpp,mv.tn,failureB,deny73_4,line73x0]
     ·exfalso
      have line73x0:=pricesB ⟨38475149855408861130834802772356391985664,0x71117c52773b0becdffbe0a51cd0476200,-0xa969eeabf869d77df82e381a6b3e55e200,0x64e25c2aaecbdb312489902963a3c41ac,0x578521cb843009d8d2945f7b08f1999a54,-0x5dd3478e2f1cc78be4dcf87d9f2bd5dc00,0x64e25c2aaecbdb312489902963a3c41ac,0,0x60315610dccdeaa9c0fb101e10d40b1b4c,0xa969eeabf869d77df82e381a6b3e55e200,0x3a5b9b0145cbe51f6b58b602a38445e00,0,-0x40cedb0185f1b359adbe6274878f4bbea6,0,0x445d502b867d193426d2822f6f9fbf3c6,0,541240691292782726949551906525930804425⟩ ⟨by decide,by decide,by decide,by rw[heq];exact F128Mass73x243m0⟩
      norm_num[Line53.total,Line53.offset] at line73x0
      linarith only[jo,b.n3,b.p8,b.p9,b.p10,b.p15,b.p16,b.sn,b.ha,b.r0,b.r6,band.cc,band.xx,u0,fee,jn,lm,gn,gm,paid70x4,paid70x1,e0,e1,e2,hpp,mv.tn,failureB,deny73_4,line73x0]
     ·exfalso
      have line73x0:=pricesB ⟨38475149855408861130834802772356391985664,0x71117c52773b0becdffbe0a51cd0476200,-0xa969eeabf869d77df82e381a6b3e55e200,0x64e25c2aaecbdb312489902963a3c41ac,0x578521cb843009d8d2945f7b08f1999a54,-0x5dd3478e2f1cc78be4dcf87d9f2bd5dc00,0x64e25c2aaecbdb312489902963a3c41ac,0,0x60315610dccdeaa9c0fb101e10d40b1b4c,0xa969eeabf869d77df82e381a6b3e55e200,0x3a5b9b0145cbe51f6b58b602a38445e00,0,-0x40cedb0185f1b359adbe6274878f4bbea6,0,0x445d502b867d193426d2822f6f9fbf3c6,0,541240691292782726949551906525930804425⟩ ⟨by decide,by decide,by decide,by rw[heq];exact F128Mass73x243m0⟩
      norm_num[Line53.total,Line53.offset] at line73x0
      linarith only[b.n1,b.n3,b.p8,b.p9,b.p10,b.p15,b.p16,b.sn,b.ha,b.r0,b.r6,band.cc,band.xx,u0,fee,jn,lm,gn,gm,paid70x4,paid70x1,e0,e1,e2,hpp,mv.tn,failureB,deny73_4,line73x0]
     ·exfalso
      have line73x0:=pricesB ⟨38475149855408861130834802772356391985664,0x71117c52773b0becdffbe0a51cd0476200,-0xa969eeabf869d77df82e381a6b3e55e200,0x64e25c2aaecbdb312489902963a3c41ac,0x578521cb843009d8d2945f7b08f1999a54,-0x5dd3478e2f1cc78be4dcf87d9f2bd5dc00,0x64e25c2aaecbdb312489902963a3c41ac,0,0x60315610dccdeaa9c0fb101e10d40b1b4c,0xa969eeabf869d77df82e381a6b3e55e200,0x3a5b9b0145cbe51f6b58b602a38445e00,0,-0x40cedb0185f1b359adbe6274878f4bbea6,0,0x445d502b867d193426d2822f6f9fbf3c6,0,541240691292782726949551906525930804425⟩ ⟨by decide,by decide,by decide,by rw[heq];exact F128Mass73x243m0⟩
      norm_num[Line53.total,Line53.offset] at line73x0
      linarith only[b.n1,b.n3,b.p8,b.p9,b.p10,b.p15,b.p16,b.sn,b.ha,b.r0,b.r6,band.cc,band.xx,u0,fee,jn,lm,gn,gm,paid70x4,paid70x1,e0,e1,e2,hpp,mv.tn,failureB,deny73_4,line73x0]
     ·exfalso
      have cc73:2*cr+256≤x 15-2*x 19:=by linarith only[band.cutAll73 (by omega),hpp]
      have freshOffer73x11:=prices ⟨30000003000,30000003000,-29999997000,954453284,21684791066,-22639228350,954445284,0,6923144721,5000,1120851987,10651896764,-14954546748,100,760334483,97732247,387333936⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay72PriceProofF12863x182⟩
      dsimp only [Line53.total,Line53.offset] at freshOffer73x11;rw[if_neg (by decide)] at freshOffer73x11;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at freshOffer73x11
      have freshOffer73x19:=prices ⟨30000003000,30000003000,-29999997000,1095310805,18107656758,-19202967163,-934465247,0,1543552109,30000000120,861795946,1544960143,-10882390586,10,1006043660,1117990251,116808180⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay71PriceProofF12863x162y0r3⟩
      dsimp only [Line53.total,Line53.offset] at freshOffer73x19;rw[if_neg (by decide)] at freshOffer73x19;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at freshOffer73x19
      linarith only[jo,b.p8,b.p9,b.p10,b.p15,b.p16,b.sn,b.ha,b.r0,b.r6,band.xx,u0,fee,jn,lm,gn,gm,failure,paid70x4,e0,e1,e2,hpp,mv.tn,boost0,freshOffer73x11,freshOffer73x19,cc73,deny73_6]
     ·exfalso
      have freshOffer73x11:=prices ⟨30000003000,30000003000,-29999997000,954453284,21684791066,-22639228350,954445284,0,6923144721,5000,1120851987,10651896764,-14954546748,100,760334483,97732247,387333936⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay72PriceProofF12863x182⟩
      dsimp only [Line53.total,Line53.offset] at freshOffer73x11;rw[if_neg (by decide)] at freshOffer73x11;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at freshOffer73x11
      have freshOffer73x19:=prices ⟨30000003000,30000003000,-29999997000,1095310805,18107656758,-19202967163,-934465247,0,1543552109,30000000120,861795946,1544960143,-10882390586,10,1006043660,1117990251,116808180⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay71PriceProofF12863x162y0r3⟩
      dsimp only [Line53.total,Line53.offset] at freshOffer73x19;rw[if_neg (by decide)] at freshOffer73x19;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at freshOffer73x19
      linarith only[b.tn,jo,b.n3,b.p8,b.p10,b.p15,b.p17,b.dn,b.sn,b.ha,b.ixn,b.r0,band.cc,band.xx,u0,fee,jn,lm,gn,failure,paid70x4,e0,e3,hpp,freshOffer73x11,freshOffer73x19,deny73_3]
     ·rcases le_or_gt (x 15-2*x 19) 3840 with e1|e0b
      ·exfalso
       have freshOffer73x4:=prices ⟨4233361094,8692877693,-13484026484,3083557330,3658457812,-6742014742,-1149800964,0,1175932804,9093880470,0,418109641,-2691579329,10,182922881,0,65329600⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71ScoreCaseF128x60x445gen71s0r1 (by omega)⟩
       dsimp only [Line53.total,Line53.offset] at freshOffer73x4;rw[if_neg (by decide)] at freshOffer73x4;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at freshOffer73x4
       have freshOffer73x11:=prices ⟨30000003000,30000003000,-29999997000,954453284,21684791066,-22639228350,954445284,0,6923144721,5000,1120851987,10651896764,-14954546748,100,760334483,97732247,387333936⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay72PriceProofF12863x182⟩
       dsimp only [Line53.total,Line53.offset] at freshOffer73x11;rw[if_neg (by decide)] at freshOffer73x11;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at freshOffer73x11
       linarith only[jo,b.n0,b.p9,b.p10,b.p15,b.sn,b.ha,band.cc,band.xx,u0,fee,mn,jn,lm,gn,gm,failure,paid70x4,e2,hpp,b.p17,b.r4,e0,freshOffer73x4,freshOffer73x11,deny73_4]
      ·have bHigh:2*joint+1460≤x 15-2*x 19:=bnd.resolve_left (not_le.mpr e0b)
       exfalso
       have freshOffer73x4:=prices ⟨4233361094,8692877693,-13484026484,3083557330,3658457812,-6742014742,-1149800964,0,1175932804,9093880470,0,418109641,-2691579329,10,182922881,0,65329600⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71ScoreCaseF128x60x445gen71s0r1 (by omega)⟩
       dsimp only [Line53.total,Line53.offset] at freshOffer73x4;rw[if_neg (by decide)] at freshOffer73x4;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at freshOffer73x4
       have freshOffer73x11:=prices ⟨30000003000,30000003000,-29999997000,954453284,21684791066,-22639228350,954445284,0,6923144721,5000,1120851987,10651896764,-14954546748,100,760334483,97732247,387333936⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay72PriceProofF12863x182⟩
       dsimp only [Line53.total,Line53.offset] at freshOffer73x11;rw[if_neg (by decide)] at freshOffer73x11;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at freshOffer73x11
       linarith only[b.n0,b.n1,b.p9,b.p10,b.p15,b.p16,b.sn,b.ha,b.hm,b.r0,b.r6,band.cc,band.xx,pp,u0,fee,mn,jn,gn,gm,failure,paid70x4,bHigh,mv.tn,e0b,freshOffer73x4,freshOffer73x11,deny73_4]
     ·have extra72a182x0:=prices ⟨30000003000,30000003000,-29999997000,954453284,21684791066,-22639228350,954445284,0,6923144721,5000,1120851987,10651896764,-14954546748,100,760334483,97732247,387333936⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay72PriceProofF12863x182⟩
      dsimp only [Line53.total,Line53.offset] at extra72a182x0;rw[if_neg (by decide)] at extra72a182x0;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at extra72a182x0
      have extra72a182x1:=prices ⟨27816122853,25134607682,-39999997000,8813678525,18666627913,-27480306037,-2552620654,0,5692320613,40000000120,391307413,1533139424,-13688785103,10,952501088,102151287,319077570⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay72PriceProofF12863x215tr0⟩
      dsimp only [Line53.total,Line53.offset] at extra72a182x1;rw[if_neg (by decide)] at extra72a182x1;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at extra72a182x1
      right;right;right;left
      exfalso
      have newFee73:=tight73 rfl
      rw[hpp] at newFee73
      have cc73:2*cr+256≤x 15-2*x 19:=by linarith only[band.cutAll73 (by omega),hpp]
      have line73x0:=pricesB ⟨149225245565713710332311450999124480,0x19dd197fb1b46833dcd484f2e74c00,-0x15d079042fc8febc97b398d89e2e00,0x1275889d5332e7b0f74157534d834,0xfb29a4416893ff6689537cd8587cc,-0x10d9f2cdebbc6e7178094d42ba6000,0x1275889d5332e7b0f74157534d834,0,0x4ec0be4daf5b858663d0b7bae9ac2,0,0xa829f71b9b5cbcf30b8c8f334000,0,-0xb83d43101700ac670985f586e54c2,0,0xc7eaac90b142f85012bf22827d86,0xc8b37ff0faf8fc9e362b2274fd8,1426888217644817246929477494353503⟩ ⟨by decide,by decide,by decide,by rw[heq];exact F128Mass73x260m0⟩
      norm_num[Line53.total,Line53.offset] at line73x0
      linarith only[b.tn,u0,b.n0,b.p9,b.p15,b.dn,b.r0,b.r3,band.cc,band.xx,pp,jn,lm,failure,fine,paid70x4,e0,extra72a182x0,extra72a182x1,boost0,b.p8,b.p17,gm,cc73,deny73_6,newFee73,line73x0]
    ·rw[max_eq_right cut] at fee
     have priceFee:=ffee rfl
     rw[max_eq_right cut,hpp] at priceFee
     have priceLocal0:=pricesB ⟨163546626821493293216352,0x1f371f79043cc82f9700,-0x24ceb573a4636c1a71a0,0x7244f4b6873bda600b8,0x16be3e89a4278388d948,-0x1de28dd50c9b412eda00,-0x262a7dc8c02602a7948,0,0x5121ef1535a098f4a11,0x2ed335bb4d93fb202900,0xb3e4acb36864f59e00,-0x382fb297ca78d710a00,-0xf7f23e22085906eb520,0,0x131837b695e33bb715b,0x97b57dcf569da08da2,1408076197700483501865⟩ ⟨by decide,by decide,by decide,by rw[heq];exact F238r6144n369⟩
     norm_num[Line53.total,Line53.offset] at priceLocal0
     rcases band.price128 heq with hy|⟨e0,e1,e2⟩|⟨e0,e1,e2⟩|⟨e0,e1,e2⟩|⟨e0,e1,e2⟩|⟨e0,e1,e2⟩|⟨e0,e1,e2,e3⟩|⟨e0,e2,bnd⟩|e0
     ·rcases lowF hy with ⟨e0,e1,e2,e3,e4⟩|⟨e0,e1,e2,e3⟩
      ·right;right;right;right;right;right
       by_contra! miss
       obtain ⟨noSeven,cross⟩:=miss
       exfalso
       have newFee73:=tight73 rfl
       rw[hpp] at newFee73
       have freshOffer73x12:=prices ⟨27816122853,25134607682,-39999997000,8813678525,18666627913,-27480306037,-2552620654,0,5692320613,40000000120,391307413,1533139424,-13688785103,10,952501088,102151287,319077570⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay72PriceProofF12863x215tr0⟩
       dsimp only [Line53.total,Line53.offset] at freshOffer73x12;rw[if_neg (by decide)] at freshOffer73x12;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at freshOffer73x12
       have line73x0:=pricesB ⟨38475149855408861130834802772356391985664,0x71117c52773b0becdffbe0a51cd0476200,-0xa969eeabf869d77df82e381a6b3e55e200,0x64e25c2aaecbdb312489902963a3c41ac,0x578521cb843009d8d2945f7b08f1999a54,-0x5dd3478e2f1cc78be4dcf87d9f2bd5dc00,0x64e25c2aaecbdb312489902963a3c41ac,0,0x60315610dccdeaa9c0fb101e10d40b1b4c,0xa969eeabf869d77df82e381a6b3e55e200,0x3a5b9b0145cbe51f6b58b602a38445e00,0,-0x40cedb0185f1b359adbe6274878f4bbea6,0,0x445d502b867d193426d2822f6f9fbf3c6,0,541240691292782726949551906525930804425⟩ ⟨by decide,by decide,by decide,by rw[heq];exact F128Mass73x243m0⟩
       norm_num[Line53.total,Line53.offset] at line73x0
       linarith only[hpp,noSeven,b.p9,b.p14,b.p15,b.r3,b.r4,b.sn,b.ha,u0,priceFee,jn,lm,failureB,e1,e3,e4,cross,fit65.low,mv.dn,boost0,b.n3,band.mn,gn,freshOffer73x12,newFee73,line73x0]
      ·right;right;right;right;right;right
       by_contra! miss
       obtain ⟨noSeven,cross⟩:=miss
       exfalso
       have newFee73:=tight73 rfl
       rw[hpp] at newFee73
       have line73x0:=pricesB ⟨38475149855408861130834802772356391985664,0x71117c52773b0becdffbe0a51cd0476200,-0xa969eeabf869d77df82e381a6b3e55e200,0x64e25c2aaecbdb312489902963a3c41ac,0x578521cb843009d8d2945f7b08f1999a54,-0x5dd3478e2f1cc78be4dcf87d9f2bd5dc00,0x64e25c2aaecbdb312489902963a3c41ac,0,0x60315610dccdeaa9c0fb101e10d40b1b4c,0xa969eeabf869d77df82e381a6b3e55e200,0x3a5b9b0145cbe51f6b58b602a38445e00,0,-0x40cedb0185f1b359adbe6274878f4bbea6,0,0x445d502b867d193426d2822f6f9fbf3c6,0,541240691292782726949551906525930804425⟩ ⟨by decide,by decide,by decide,by rw[heq];exact F128Mass73x243m0⟩
       norm_num[Line53.total,Line53.offset] at line73x0
       linarith only[hpp,noSeven,b.p9,b.p14,b.p15,b.r3,b.r4,b.sn,u0,band.xx,priceFee,jn,lm,failureB,e0,e1,e3,mv.dn,mv.tn,mv.si,boost0,b.n0,b.n1,b.n3,paid70x4,newFee73,line73x0]
     ·right;right;right;right;right;right
      by_contra! miss
      obtain ⟨noSeven,cross⟩:=miss
      exfalso
      have newFee73:=tight73 rfl
      rw[hpp] at newFee73
      have cc73:2*cr+256≤x 15-2*x 19:=by linarith only[band.cutAll73 (by omega),hpp]
      have line73x0:=pricesB ⟨38475149855408861130834802772356391985664,0x71117c52773b0becdffbe0a51cd0476200,-0xa969eeabf869d77df82e381a6b3e55e200,0x64e25c2aaecbdb312489902963a3c41ac,0x578521cb843009d8d2945f7b08f1999a54,-0x5dd3478e2f1cc78be4dcf87d9f2bd5dc00,0x64e25c2aaecbdb312489902963a3c41ac,0,0x60315610dccdeaa9c0fb101e10d40b1b4c,0xa969eeabf869d77df82e381a6b3e55e200,0x3a5b9b0145cbe51f6b58b602a38445e00,0,-0x40cedb0185f1b359adbe6274878f4bbea6,0,0x445d502b867d193426d2822f6f9fbf3c6,0,541240691292782726949551906525930804425⟩ ⟨by decide,by decide,by decide,by rw[heq];exact F128Mass73x243m0⟩
      norm_num[Line53.total,Line53.offset] at line73x0
      linarith only[hpp,noSeven,b.p9,b.p15,b.r3,b.r4,b.sn,u0,band.xx,priceFee,mn,jn,lm,failureB,e2,priceLocal0,mv.dn,mv.tn,mv.si,boost0,b.n3,gn,paid70x4,e1,cc73,newFee73,line73x0]
     ·right;right;right;right;right;right
      by_contra! miss
      obtain ⟨noSeven,cross⟩:=miss
      exfalso
      have newFee73:=tight73 rfl
      rw[hpp] at newFee73
      have line73x0:=pricesB ⟨38475149855408861130834802772356391985664,0x71117c52773b0becdffbe0a51cd0476200,-0xa969eeabf869d77df82e381a6b3e55e200,0x64e25c2aaecbdb312489902963a3c41ac,0x578521cb843009d8d2945f7b08f1999a54,-0x5dd3478e2f1cc78be4dcf87d9f2bd5dc00,0x64e25c2aaecbdb312489902963a3c41ac,0,0x60315610dccdeaa9c0fb101e10d40b1b4c,0xa969eeabf869d77df82e381a6b3e55e200,0x3a5b9b0145cbe51f6b58b602a38445e00,0,-0x40cedb0185f1b359adbe6274878f4bbea6,0,0x445d502b867d193426d2822f6f9fbf3c6,0,541240691292782726949551906525930804425⟩ ⟨by decide,by decide,by decide,by rw[heq];exact F128Mass73x243m0⟩
      norm_num[Line53.total,Line53.offset] at line73x0
      linarith only[hpp,noSeven,b.p9,b.p15,b.r3,b.r4,b.sn,u0,band.cc,band.xx,priceFee,jn,lm,failureB,e0,e1,e2,priceLocal0,mv.dn,mv.tn,mv.si,boost0,b.n0,b.n3,paid70x4,newFee73,line73x0]
     ·have extra71x1:=prices ⟨30000003000,30000003000,-29999997000,1095310805,18107656758,-19202967163,-934465247,0,1543552109,30000000120,861795946,1544960143,-10882390586,10,1006043660,1117990251,116808180⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay71PriceProofF12863x162y0r3⟩
      dsimp only [Line53.total,Line53.offset] at extra71x1;rw[if_neg (by decide)] at extra71x1;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at extra71x1
      right;right;right;left
      exfalso
      have newFee73:=tight73 rfl
      rw[hpp] at newFee73
      have cc73:2*cr+256≤x 15-2*x 19:=by linarith only[band.cutAll73 (by omega),hpp]
      have line73x0:=pricesB ⟨149225245565713710332311450999124480,0x19dd197fb1b46833dcd484f2e74c00,-0x15d079042fc8febc97b398d89e2e00,0x1275889d5332e7b0f74157534d834,0xfb29a4416893ff6689537cd8587cc,-0x10d9f2cdebbc6e7178094d42ba6000,0x1275889d5332e7b0f74157534d834,0,0x4ec0be4daf5b858663d0b7bae9ac2,0,0xa829f71b9b5cbcf30b8c8f334000,0,-0xb83d43101700ac670985f586e54c2,0,0xc7eaac90b142f85012bf22827d86,0xc8b37ff0faf8fc9e362b2274fd8,1426888217644817246929477494353503⟩ ⟨by decide,by decide,by decide,by rw[heq];exact F128Mass73x260m0⟩
      norm_num[Line53.total,Line53.offset] at line73x0
      linarith only[u0,b.n1,b.n3,b.p8,b.p9,b.p15,b.dn,b.tn,b.r0,b.r3,b.r4,band.xx,pp,mn,jn,lm,gn,failure,e0,e2,failureB,paid70x4,priceFee,cc73,deny73_3,newFee73,line73x0]
     ·have extra71x0:=prices ⟨30000003000,30000003000,-29999997000,1095310805,18107656758,-19202967163,-934465247,0,1543552109,30000000120,861795946,1544960143,-10882390586,10,1006043660,1117990251,116808180⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay71PriceProofF12863x162y0r3⟩
      dsimp only [Line53.total,Line53.offset] at extra71x0;rw[if_neg (by decide)] at extra71x0;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at extra71x0
      right;right;right;left
      exfalso
      have newFee73:=tight73 rfl
      rw[hpp] at newFee73
      linarith only[u0,b.n1,b.n3,b.p8,b.p9,b.p15,b.r0,b.r3,band.cc,band.xx,jn,lm,failure,hpp,e0,e1,e2,extra71x0,mv.sn,mv.ha,boost0,b.n0,gm,paid70x4,priceFee,deny73_6,deny73_7,newFee73]
     ·have extra71x0:=prices ⟨30000003000,30000003000,-29999997000,1095310805,18107656758,-19202967163,-934465247,0,1543552109,30000000120,861795946,1544960143,-10882390586,10,1006043660,1117990251,116808180⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay71PriceProofF12863x162y0r3⟩
      dsimp only [Line53.total,Line53.offset] at extra71x0;rw[if_neg (by decide)] at extra71x0;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at extra71x0
      right;right;right;left
      exfalso
      have newFee73:=tight73 rfl
      rw[hpp] at newFee73
      have cc73:2*cr+256≤x 15-2*x 19:=by linarith only[band.cutAll73 (by omega),hpp]
      linarith only[u0,b.n1,b.n3,b.p8,b.p9,b.p15,b.tn,b.r0,b.r3,b.r4,band.xx,pp,mn,jn,lm,gn,failure,e0,e2,extra71x0,mv.un,boost0,paid70x4,priceFee,cc73,deny73_6,newFee73]
     ·have extra71x1:=prices ⟨30000003000,30000003000,-29999997000,1095310805,18107656758,-19202967163,-934465247,0,1543552109,30000000120,861795946,1544960143,-10882390586,10,1006043660,1117990251,116808180⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay71PriceProofF12863x162y0r3⟩
      dsimp only [Line53.total,Line53.offset] at extra71x1;rw[if_neg (by decide)] at extra71x1;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at extra71x1
      right;right;right;left
      exfalso
      have newFee73:=tight73 rfl
      rw[hpp] at newFee73
      linarith only[u0,b.n1,b.n3,b.p9,b.p15,b.tn,b.r3,b.r4,band.cc,band.xx,fee,jn,lm,gn,failure,hpp,e0,e3,extra71x1,mv.un,boost0,paid70x4,e1,deny73_3,deny73_7,newFee73]
     ·rcases le_or_gt (x 15-2*x 19) 3840 with e1|e0b
      ·have extra71x0:=prices ⟨30000003000,30000003000,-29999997000,1095310805,18107656758,-19202967163,-934465247,0,1543552109,30000000120,861795946,1544960143,-10882390586,10,1006043660,1117990251,116808180⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay71PriceProofF12863x162y0r3⟩
       dsimp only [Line53.total,Line53.offset] at extra71x0;rw[if_neg (by decide)] at extra71x0;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at extra71x0
       right;right;right;left
       exfalso
       have newFee73:=tight73 rfl
       rw[hpp] at newFee73
       linarith only[u0,b.n1,b.n3,b.p8,b.p9,b.p15,b.dn,b.tn,b.r0,b.r3,b.r4,band.cc,band.xx,mn,jn,lm,failure,hpp,e2,e1,extra71x0,b.n0,paid70x4,priceFee,deny73_3,newFee73]
      ·have bHigh:2*joint+1460≤x 15-2*x 19:=bnd.resolve_left (not_le.mpr e0b)
       have extra71x0:=prices ⟨30000003000,30000003000,-29999997000,1095310805,18107656758,-19202967163,-934465247,0,1543552109,30000000120,861795946,1544960143,-10882390586,10,1006043660,1117990251,116808180⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay71PriceProofF12863x162y0r3⟩
       dsimp only [Line53.total,Line53.offset] at extra71x0;rw[if_neg (by decide)] at extra71x0;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at extra71x0
       have extra71x1:=prices ⟨30000003000,9097172272,-1974667859,1283476533,13716523867,-15000000000,-691194526,0,1151289443,1974670979,651266462,2300149107,-8467968254,10,863153017,807793213,86399225⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay71PriceProofF12863x169y0r1⟩
       dsimp only [Line53.total,Line53.offset] at extra71x1;rw[if_neg (by decide)] at extra71x1;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at extra71x1
       right;right;right;left
       exfalso
       have newFee73:=tight73 rfl
       rw[hpp] at newFee73
       have cc73:2*cr+256≤x 15-2*x 19:=by linarith only[band.cutAll73 (by omega),hpp]
       linarith only[u0,b.n1,b.p9,b.p10,b.p15,b.sn,b.r4,band.xx,pp,mn,jn,lm,gn,gm,failure,paid70x3,paid70x4,bHigh,extra71x1,mv.tn,mv.hb,priceFee,extra71x0,cc73,deny73_3,newFee73]
     ·rcases (band.envelope128 heq).2.2 with tailSmall|env|env
      ·linarith only[e0,tailSmall]
      ·right;right;right;right;right;right
       by_contra! miss
       obtain ⟨noSeven,cross⟩:=miss
       exfalso
       have newFee73:=tight73 rfl
       rw[hpp] at newFee73
       have freshOffer73x11:=prices ⟨30000003000,30000003000,-29999997000,954453284,21684791066,-22639228350,954445284,0,6923144721,5000,1120851987,10651896764,-14954546748,100,760334483,97732247,387333936⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay72PriceProofF12863x182⟩
       dsimp only [Line53.total,Line53.offset] at freshOffer73x11;rw[if_neg (by decide)] at freshOffer73x11;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at freshOffer73x11
       linarith only[hpp,noSeven,b.p9,b.p15,b.r3,b.r4,b.sn,u0,band.cc,band.xx,priceFee,mn,jn,lm,failureB,e0,env,fit65.high,mv.dn,mv.tn,mv.si,boost0,b.n0,b.n1,paid70x4,freshOffer73x11,newFee73]
      ·have priceLocal2:=pricesB ⟨654157775120768813797632,0x7ccc49c0e9acd59bea80,-0x932fbb32f3f0dc907a00,0x1ccb8fdaa38ad5b4a9e0,0x5ab53ae3129738476620,-0x7780cabdb6220dfc1000,-0x90f0bc06f10a7f02ca0,0,0x1315bb38f4f5eebd790d,0,0x2cf7de1d8b5bf61b000,-0xdc539309596da80f340,-0x3d749ed5f6aa1c5ae87a,0,0x4ecdddd0e2398f72f40,0x2983e7009df163dd6b6,5347355788222465443220⟩ ⟨by decide,by decide,by decide,by rw[heq];exact F301e1r6144g6⟩
       norm_num[Line53.total,Line53.offset] at priceLocal2
       right;right;right;right;right;right
       by_contra! miss
       obtain ⟨noSeven,cross⟩:=miss
       exfalso
       have newFee73:=tight73 rfl
       rw[hpp] at newFee73
       have line73x0:=pricesB ⟨149225245565713710332311450999124480,0x19dd197fb1b46833dcd484f2e74c00,-0x15d079042fc8febc97b398d89e2e00,0x1275889d5332e7b0f74157534d834,0xfb29a4416893ff6689537cd8587cc,-0x10d9f2cdebbc6e7178094d42ba6000,0x1275889d5332e7b0f74157534d834,0,0x4ec0be4daf5b858663d0b7bae9ac2,0,0xa829f71b9b5cbcf30b8c8f334000,0,-0xb83d43101700ac670985f586e54c2,0,0xc7eaac90b142f85012bf22827d86,0xc8b37ff0faf8fc9e362b2274fd8,1426888217644817246929477494353503⟩ ⟨by decide,by decide,by decide,by rw[heq];exact F128Mass73x260m0⟩
       norm_num[Line53.total,Line53.offset] at line73x0
       linarith only[hpp,noSeven,b.p9,b.p14,b.p15,b.r3,b.r4,u0,band.cc,band.xx,priceFee,jn,lm,failureB,env,priceLocal2,cross,mv.dn,mv.tn,boost0,b.n3,band.cap,gm,paid70x3,newFee73,line73x0]
   ·have hpp:(P:ℚ)=256:=by exact_mod_cast heq
    have fine:=band.fine hp
    have fine256:=band.fine256 (by omega)
    have paid70x0:=prices ⟨2000030000,1643999641,-1999970000,461743088,1182929814,-1644665883,-146475438,0,320855956,10,32387089,208888559,-825161208,10000,55900878,17427601,18309430⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF256L70x1480x1⟩
    dsimp only [Line53.total,Line53.offset] at paid70x0;rw[if_neg (by decide)] at paid70x0;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at paid70x0
    have paid70x1:=prices ⟨1566444763,1231609945,-1696843493,363079448,1029570447,-1392633895,-115391810,0,248892663,2245028980,28255695,41628075,-713334192,100,54046862,21477819,14423976⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF256x68p3adbdd4aa1⟩
    dsimp only [Line53.total,Line53.offset] at paid70x1;rw[if_neg (by decide)] at paid70x1;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at paid70x1
    rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    ·rw[max_eq_left cut] at fee
     rcases band.p256 heq with ⟨e0,e1,e2,e3,e4⟩|⟨e0,e1,e2,e3⟩|⟨e0,e1⟩|⟨e0,e1,e2⟩|⟨e0,e1,e2⟩|⟨e0,e1,e2⟩|e0
     ·have extra71x0:=prices ⟨18391577157,30000003000,-29999997000,1577786022,21806890262,-6615339716,1577778022,0,7130016196,30000005000,884600347,1828299164,-16157646671,100,1068573086,0,396112011⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay71PriceProofF12863x181⟩
      dsimp only [Line53.total,Line53.offset] at extra71x0;rw[if_neg (by decide)] at extra71x0;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at extra71x0
      have extra71x1:=prices ⟨5377524355,4688302098,-4494790355,1685645624,2000109753,-1225241017,-628599599,0,642997997,120,0,200,-1471312558,10,99912358,0,35722111⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71PriceProofF12863x49gen71s0r13 (by omega)⟩
      dsimp only [Line53.total,Line53.offset] at extra71x1;rw[if_neg (by decide)] at extra71x1;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at extra71x1
      right;right;right;left
      linarith only[b.tn,u0,b.n0,b.n3,b.p9,b.p14,b.p15,b.p16,b.dn,b.sn,b.ha,b.r0,b.r3,b.r4,b.r6,fee,jn,lm,gn,failure,hpp,paid70x1,e0,e1,e3,e4,extra71x0,extra71x1]
     ·have extra71x0:=prices ⟨18391577157,30000003000,-29999997000,1577786022,21806890262,-6615339716,1577778022,0,7130016196,30000005000,884600347,1828299164,-16157646671,100,1068573086,0,396112011⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay71PriceProofF12863x181⟩
      dsimp only [Line53.total,Line53.offset] at extra71x0;rw[if_neg (by decide)] at extra71x0;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at extra71x0
      have extra71x1:=prices ⟨4233361094,8692877693,-13484026484,3083557330,3658457812,-6742014742,-1149800964,0,1175932804,9093880470,0,418109641,-2691579329,10,182922881,0,65329600⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71ScoreCaseF128x60x445gen71s0r1 (by omega)⟩
      dsimp only [Line53.total,Line53.offset] at extra71x1;rw[if_neg (by decide)] at extra71x1;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at extra71x1
      right;right;right;left
      linarith only[b.tn,u0,b.n0,b.n3,b.p9,b.p14,b.p15,b.p16,b.dn,b.sn,b.ha,b.r0,b.r3,b.r4,b.r6,band.xx,fee,jn,lm,gn,failure,hpp,paid70x1,e0,e1,e3,extra71x0,extra71x1]
     ·have extra72a274x0:=prices ⟨21586897184,20617964392,-23059128424,4599657606,14213837595,-18813479202,-1514446775,0,3223371620,30000005000,419065113,1186131360,-9722205507,100,734558591,368267246,189305847⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay72PriceProofF12863x312⟩
      dsimp only [Line53.total,Line53.offset] at extra72a274x0;rw[if_neg (by decide)] at extra72a274x0;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at extra72a274x0
      right;right;right;left
      exfalso
      have freshOffer73x1:=prices ⟨18391577157,30000003000,-29999997000,1577786022,21806890262,-6615339716,1577778022,0,7130016196,30000005000,884600347,1828299164,-16157646671,100,1068573086,0,396112011⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay71PriceProofF12863x181⟩
      dsimp only [Line53.total,Line53.offset] at freshOffer73x1;rw[if_neg (by decide)] at freshOffer73x1;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at freshOffer73x1
      linarith only[u0,b.n1,b.p9,b.p15,b.p16,b.sn,b.ha,b.r3,b.r6,band.cc,band.xx,fee,jn,lm,gn,failure,hpp,e1,extra72a274x0,mv.un,b.n0,b.n3,b.r0,b.r4,p1,cut,freshOffer73x1,deny73_3]
     ·right;right;right;left
      exfalso
      have freshOffer73x1:=prices ⟨18391577157,30000003000,-29999997000,1577786022,21806890262,-6615339716,1577778022,0,7130016196,30000005000,884600347,1828299164,-16157646671,100,1068573086,0,396112011⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay71PriceProofF12863x181⟩
      dsimp only [Line53.total,Line53.offset] at freshOffer73x1;rw[if_neg (by decide)] at freshOffer73x1;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at freshOffer73x1
      linarith only[b.tn,gate.wr72,u0,b.n1,b.p8,b.p9,b.p11,b.p15,b.p16,b.sn,b.ha,b.r6,band.cc,band.xx,band.zn,fee,jn,lm,failure,hpp,e0,e2,mv.un,mv.hb,b.n0,paid70x1,freshOffer73x1,deny73_3]
     ·have extra71x0:=prices ⟨18391577157,30000003000,-29999997000,1577786022,21806890262,-6615339716,1577778022,0,7130016196,30000005000,884600347,1828299164,-16157646671,100,1068573086,0,396112011⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay71PriceProofF12863x181⟩
      dsimp only [Line53.total,Line53.offset] at extra71x0;rw[if_neg (by decide)] at extra71x0;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at extra71x0
      have extra71x1:=prices ⟨4233361094,8692877693,-13484026484,3083557330,3658457812,-6742014742,-1149800964,0,1175932804,9093880470,0,418109641,-2691579329,10,182922881,0,65329600⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71ScoreCaseF128x60x445gen71s0r1 (by omega)⟩
      dsimp only [Line53.total,Line53.offset] at extra71x1;rw[if_neg (by decide)] at extra71x1;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at extra71x1
      right;right;right;left
      linarith only[b.tn,u0,b.n0,b.n3,b.p9,b.p14,b.p15,b.p16,b.dn,b.sn,b.ha,b.r0,b.r3,b.r4,b.r6,band.cc,band.xx,fee,jn,lm,gn,failure,hpp,paid70x1,e0,e2,extra71x0,extra71x1]
     ·have extra71x0:=prices ⟨18391577157,30000003000,-29999997000,1577786022,21806890262,-6615339716,1577778022,0,7130016196,30000005000,884600347,1828299164,-16157646671,100,1068573086,0,396112011⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay71PriceProofF12863x181⟩
      dsimp only [Line53.total,Line53.offset] at extra71x0;rw[if_neg (by decide)] at extra71x0;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at extra71x0
      right;right;right;left
      exfalso
      have freshOffer73x3:=prices ⟨1874115078,1745051683,-1638890146,379739633,974463391,-1354196004,-98362578,0,313928098,10,24637703,379802191,-703100030,10000,44973642,0,17440449⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact cLocalF128At256x65_1⟩
      dsimp only [Line53.total,Line53.offset] at freshOffer73x3;rw[if_neg (by decide)] at freshOffer73x3;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at freshOffer73x3
      linarith only[b.tn,u0,b.n0,b.p9,b.p10,b.p14,b.p15,b.p16,b.r0,b.r3,b.r4,b.r6,band.cc,band.xx,fee,jn,lm,failure,hpp,e0,e2,extra71x0,mv.un,gm,paid70x1,freshOffer73x3,deny73_3]
     ·by_contra! badF70
      obtain ⟨no0,no1,no2,no3,_⟩:=badF70
      have extra71x0:=prices ⟨18391577157,30000003000,-29999997000,1577786022,21806890262,-6615339716,1577778022,0,7130016196,30000005000,884600347,1828299164,-16157646671,100,1068573086,0,396112011⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay71PriceProofF12863x181⟩
      dsimp only [Line53.total,Line53.offset] at extra71x0;rw[if_neg (by decide)] at extra71x0;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at extra71x0
      exfalso
      have freshOffer73x3:=prices ⟨1874115078,1745051683,-1638890146,379739633,974463391,-1354196004,-98362578,0,313928098,10,24637703,379802191,-703100030,10000,44973642,0,17440449⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact cLocalF128At256x65_1⟩
      dsimp only [Line53.total,Line53.offset] at freshOffer73x3;rw[if_neg (by decide)] at freshOffer73x3;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at freshOffer73x3
      linarith only[b.tn,u0,b.n0,b.p9,b.p14,b.p15,b.dn,b.r3,b.r4,band.cc,band.xx,fee,jn,lm,gm,failure,hpp,fine256,paid70x0,e0,extra71x0,deny73_3,b.n3,b.p17,freshOffer73x3]
    ·rw[max_eq_right cut] at fee
     rcases band.p256 heq with ⟨e0,e1,e2,e3,e4⟩|⟨e0,e1,e2,e3⟩|⟨e0,e1⟩|⟨e0,e1,e2⟩|⟨e0,e1,e2⟩|⟨e0,e1,e2⟩|e0
     ·have extra71x0:=prices ⟨18391577157,30000003000,-29999997000,1577786022,21806890262,-6615339716,1577778022,0,7130016196,30000005000,884600347,1828299164,-16157646671,100,1068573086,0,396112011⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay71PriceProofF12863x181⟩
      dsimp only [Line53.total,Line53.offset] at extra71x0;rw[if_neg (by decide)] at extra71x0;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at extra71x0
      have extra71x2:=prices ⟨4233361094,8692877693,-13484026484,3083557330,3658457812,-6742014742,-1149800964,0,1175932804,9093880470,0,418109641,-2691579329,10,182922881,0,65329600⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71ScoreCaseF128x60x445gen71s0r1 (by omega)⟩
      dsimp only [Line53.total,Line53.offset] at extra71x2;rw[if_neg (by decide)] at extra71x2;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at extra71x2
      right;right;right;right;left
      exfalso
      have newFee73:=tight73 rfl
      rw[hpp] at newFee73
      linarith only[u0,b.p9,b.p10,b.p14,b.p15,b.sn,b.r4,fee,jn,jt,lm,gn,failure,hpp,paid70x1,e0,e1,e3,e4,extra71x0,extra71x2,mv.un,mv.hb,b.n0,deny73_4,newFee73]
     ·have extra71x0:=prices ⟨18391577157,30000003000,-29999997000,1577786022,21806890262,-6615339716,1577778022,0,7130016196,30000005000,884600347,1828299164,-16157646671,100,1068573086,0,396112011⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay71PriceProofF12863x181⟩
      dsimp only [Line53.total,Line53.offset] at extra71x0;rw[if_neg (by decide)] at extra71x0;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at extra71x0
      right;right;right;left
      exfalso
      have newFee73:=tight73 rfl
      rw[hpp] at newFee73
      have freshOffer73x14:=prices ⟨10068064862,1407499202,-16184286548,631282750,11575313039,-12206595389,-611244823,0,1015828800,40000000120,548203406,986766321,-6910913823,10,615478432,718944077,76405602⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay72PriceProofF12863x359textrar2⟩
      dsimp only [Line53.total,Line53.offset] at freshOffer73x14;rw[if_neg (by decide)] at freshOffer73x14;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at freshOffer73x14
      linarith only[u0,b.n1,b.p8,b.p9,b.p14,b.p15,b.dn,b.tn,b.r0,b.r3,band.xx,fee,jn,failure,hpp,e0,e1,e3,extra71x0,boost0,b.n0,gm,paid70x1,freshOffer73x14,deny73_6,deny73_7,newFee73]
     ·right;right;right;left
      exfalso
      have newFee73:=tight73 rfl
      rw[hpp] at newFee73
      have freshOffer73x1:=prices ⟨18391577157,30000003000,-29999997000,1577786022,21806890262,-6615339716,1577778022,0,7130016196,30000005000,884600347,1828299164,-16157646671,100,1068573086,0,396112011⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay71PriceProofF12863x181⟩
      dsimp only [Line53.total,Line53.offset] at freshOffer73x1;rw[if_neg (by decide)] at freshOffer73x1;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at freshOffer73x1
      have freshOffer73x9:=prices ⟨1000003000,979067899,-939808584,216165589,551470788,-767620377,-65547698,0,142798091,692101826,13957234,45806162,-389906026,100,29000696,9368458,8193462⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay72PriceProofF12863x117⟩
      dsimp only [Line53.total,Line53.offset] at freshOffer73x9;rw[if_neg (by decide)] at freshOffer73x9;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at freshOffer73x9
      have freshOffer73x13:=prices ⟨4233361094,8692877693,-13484026484,3083557330,3658457812,-6742014742,-1149800964,0,1175932804,9093880470,0,418109641,-2691579329,10,182922881,0,65329600⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71ScoreCaseF128x60x445gen71s0r1 (by omega)⟩
      dsimp only [Line53.total,Line53.offset] at freshOffer73x13;rw[if_neg (by decide)] at freshOffer73x13;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at freshOffer73x13
      linarith only[u0,b.p8,b.p9,b.p11,b.p15,b.tn,b.sn,b.ha,band.cc,band.xx,fee,jn,failure,hpp,e0,e1,band.mn,mv.un,mv.hb,boost0,b.n0,gm,paid70x1,freshOffer73x1,freshOffer73x9,freshOffer73x13,deny73_6,newFee73]
     ·right;right;right;left
      exfalso
      have newFee73:=tight73 rfl
      rw[hpp] at newFee73
      have freshOffer73x1:=prices ⟨18391577157,30000003000,-29999997000,1577786022,21806890262,-6615339716,1577778022,0,7130016196,30000005000,884600347,1828299164,-16157646671,100,1068573086,0,396112011⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay71PriceProofF12863x181⟩
      dsimp only [Line53.total,Line53.offset] at freshOffer73x1;rw[if_neg (by decide)] at freshOffer73x1;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at freshOffer73x1
      linarith only[b.tn,u0,b.n1,b.p8,b.p9,b.p11,b.p15,b.sn,b.ha,band.cc,band.xx,p1,jn,failure,hpp,cut,e0,e2,band.mn,mv.un,mv.hb,boost0,b.n0,gm,paid70x1,freshOffer73x1,deny73_6,newFee73]
     ·have extra71x0:=prices ⟨18391577157,30000003000,-29999997000,1577786022,21806890262,-6615339716,1577778022,0,7130016196,30000005000,884600347,1828299164,-16157646671,100,1068573086,0,396112011⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay71PriceProofF12863x181⟩
      dsimp only [Line53.total,Line53.offset] at extra71x0;rw[if_neg (by decide)] at extra71x0;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at extra71x0
      have extra71x2:=prices ⟨4233361094,8692877693,-13484026484,3083557330,3658457812,-6742014742,-1149800964,0,1175932804,9093880470,0,418109641,-2691579329,10,182922881,0,65329600⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71ScoreCaseF128x60x445gen71s0r1 (by omega)⟩
      dsimp only [Line53.total,Line53.offset] at extra71x2;rw[if_neg (by decide)] at extra71x2;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at extra71x2
      right;right;right;left
      exfalso
      have newFee73:=tight73 rfl
      rw[hpp] at newFee73
      linarith only[b.tn,u0,b.n0,b.n1,b.p8,b.p9,b.p15,b.dn,b.r0,b.r3,b.r4,band.cc,band.xx,fee,jn,lm,failure,hpp,e0,e2,extra71x0,extra71x2,band.mn,boost0,paid70x1,deny73_6,newFee73]
     ·have extra71x0:=prices ⟨18391577157,30000003000,-29999997000,1577786022,21806890262,-6615339716,1577778022,0,7130016196,30000005000,884600347,1828299164,-16157646671,100,1068573086,0,396112011⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay71PriceProofF12863x181⟩
      dsimp only [Line53.total,Line53.offset] at extra71x0;rw[if_neg (by decide)] at extra71x0;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at extra71x0
      have extra71x1:=prices ⟨30000003000,30000003000,-29999997000,-1020726699,22758278975,-21737536276,-1020734699,0,1658694955,30000005000,1403150163,2050163564,-12663028338,100,962476723,1661789953,127591920⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay71PriceProofF12863x192⟩
      dsimp only [Line53.total,Line53.offset] at extra71x1;rw[if_neg (by decide)] at extra71x1;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at extra71x1
      have extra71x2:=prices ⟨4233361094,8692877693,-13484026484,3083557330,3658457812,-6742014742,-1149800964,0,1175932804,9093880470,0,418109641,-2691579329,10,182922881,0,65329600⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71ScoreCaseF128x60x445gen71s0r1 (by omega)⟩
      dsimp only [Line53.total,Line53.offset] at extra71x2;rw[if_neg (by decide)] at extra71x2;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at extra71x2
      have extra72a330x0:=prices ⟨26843054027,26843054027,-29999997000,5998810647,18477094675,-24475889322,-1937512249,0,4117724255,22108732617,545359751,1544891592,-12669651181,100,988479103,483356612,242189031⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay72PriceProofF12863x330⟩
      dsimp only [Line53.total,Line53.offset] at extra72a330x0;rw[if_neg (by decide)] at extra72a330x0;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at extra72a330x0
      right;right;right;left
      linarith only[b.tn,u0,b.n0,b.n1,b.p8,b.p9,b.p15,b.dn,b.r0,b.r3,b.r4,band.cc,band.xx,fee,jn,lm,gn,failure,hpp,e0,e2,extra71x0,extra71x1,extra71x2,band.mn,extra72a330x0]
     ·by_contra! badF70
      obtain ⟨no0,no1,no2,no3,_⟩:=badF70
      have extra71x0:=prices ⟨18391577157,30000003000,-29999997000,1577786022,21806890262,-6615339716,1577778022,0,7130016196,30000005000,884600347,1828299164,-16157646671,100,1068573086,0,396112011⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay71PriceProofF12863x181⟩
      dsimp only [Line53.total,Line53.offset] at extra71x0;rw[if_neg (by decide)] at extra71x0;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at extra71x0
      have extra71x2:=prices ⟨4233361094,8692877693,-13484026484,3083557330,3658457812,-6742014742,-1149800964,0,1175932804,9093880470,0,418109641,-2691579329,10,182922881,0,65329600⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71ScoreCaseF128x60x445gen71s0r1 (by omega)⟩
      dsimp only [Line53.total,Line53.offset] at extra71x2;rw[if_neg (by decide)] at extra71x2;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at extra71x2
      have qfine256:=band.fine256 (by omega)
      exfalso
      have newFee73:=tight73 rfl
      rw[hpp] at newFee73
      linarith only[b.tn,u0,b.n0,b.p8,b.p9,b.p15,b.r0,b.r3,b.r4,band.cc,band.xx,fee,jn,lm,failure,hpp,e0,extra71x0,extra71x2,band.mn,qfine256,deny73_3,mv.un,boost0,paid70x0,newFee73,deny73_6]
   ·have hpp:(P:ℚ)=512:=by exact_mod_cast heq
    have fine:=band.fine hp
    have fine256:=band.fine256 (by omega)
    have paid70x0:=prices ⟨330308591,260175610,-358389192,76160308,217995206,-294139514,-23957575,0,51482554,588284029,5968076,8931342,-151110234,45598077,11685848,4843979,2994697⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF512x68p04c170f886⟩
    dsimp only [Line53.total,Line53.offset] at paid70x0;rw[if_neg (by decide)] at paid70x0;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at paid70x0
    have paid70x2:=prices ⟨319518695,263774152,-361793545,71718665,225238262,-296940927,-11998662,0,71959204,593886855,6019011,9007522,-166015759,70076254,11522438,0,3997734⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF512x68p9ed7eb5a8b⟩
    dsimp only [Line53.total,Line53.offset] at paid70x2;rw[if_neg (by decide)] at paid70x2;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at paid70x2
    rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    ·rw[max_eq_left cut] at fee
     rcases band.p512 heq with ⟨e0,e1,e2,e3,e4⟩|⟨e0,e1,e2,e3⟩|⟨e0,e1⟩|⟨e0,e1,e2⟩|e0
     ·right;right;right;left;linarith only[jo,b.n3,b.p8,b.p10,b.p15,b.p16,b.bn,b.dn,b.tn,b.un,b.sn,b.ha,b.ixn,b.r0,b.r6,fit65.range,fee,jn,lm,gn,failure,paid70x2,e0,e1,e2,e3,band.cc,band.xx,band.mn,hpp,b.n0,b.p14,gm]
     ·right;right;right;left;linarith only[jo,b.n3,b.p8,b.p10,b.p15,b.p16,b.bn,b.dn,b.tn,b.un,b.sn,b.ha,b.ixn,b.r0,b.r6,fit65.range,fee,jn,lm,gn,failure,paid70x2,e0,e1,e2,e3,band.cc,band.xx,band.mn,hpp,b.n0,b.p14,gm]
     ·exfalso
      have cc73:2*cr+1024≤x 15-2*x 19:=by linarith only[band.cutAll73 (by omega),hpp]
      have freshOffer73x7:=prices ⟨4233361094,8692877693,-13484026484,3083557330,3658457812,-6742014742,-1149800964,0,1175932804,9093880470,0,418109641,-2691579329,10,182922881,0,65329600⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71ScoreCaseF128x60x445gen71s0r1 (by omega)⟩
      dsimp only [Line53.total,Line53.offset] at freshOffer73x7;rw[if_neg (by decide)] at freshOffer73x7;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at freshOffer73x7
      linarith only[b.n0,b.n1,b.n3,b.p9,b.p10,b.p15,b.p16,b.sn,b.ha,b.hm,b.r0,b.r6,band.cc,u0,fee,jn,lm,gn,gm,failure,hpp,paid70x2,e0,e1,freshOffer73x7,cc73,deny73_0]
     ·exfalso
      have freshOffer73x6:=prices ⟨13781938580,30000003000,-29999997000,-895016211,22850858073,-21955825862,-895024211,0,1454412008,5000,1323620457,1970308850,-12806621996,100,1090883315,1695586444,111877847⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay71PriceProofF12863x223⟩
      dsimp only [Line53.total,Line53.offset] at freshOffer73x6;rw[if_neg (by decide)] at freshOffer73x6;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at freshOffer73x6
      linarith only[jo,b.n3,b.p9,b.p10,b.p14,b.p15,b.tn,b.sn,b.ha,b.hm,fit65.range,band.cc,fee,jn,lm,gn,gm,failure,paid70x2,e0,e1,band.xx,hpp,b.p17,freshOffer73x6,deny73_4]
     ·have qfine512:=band.fine512 (by omega)
      right;left
      linarith only[b.tn,fit65.high,u0,b.n0,b.n1,b.p9,b.p13,b.p15,b.p16,b.dn,b.sn,b.ha,b.r0,b.r3,b.r4,b.r6,band.cc,fee,p1,jn,lm,gn,failure,hpp,paid70x2,e0,band.mn,qfine512]
    ·rw[max_eq_right cut] at fee
     rcases band.p512 heq with ⟨e0,e1,e2,e3,e4⟩|⟨e0,e1,e2,e3⟩|⟨e0,e1⟩|⟨e0,e1,e2⟩|e0
     ·have extra72a361x0:=prices ⟨11629806560,11629806560,-19752314912,323056670,14676959330,-15000000000,-610302487,0,991740508,30000005000,703332942,1266004396,-8658017862,100,849713096,990179846,76287731⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay72PriceProofF12863x361⟩
      dsimp only [Line53.total,Line53.offset] at extra72a361x0;rw[if_neg (by decide)] at extra72a361x0;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at extra72a361x0
      right;right;right;left
      exfalso
      have newFee73:=tight73 rfl
      rw[hpp] at newFee73
      linarith only[b.tn,u0,b.n0,b.n1,b.p8,b.p9,b.p14,b.p15,b.r0,b.r3,b.r4,fee,jn,lm,failure,hpp,paid70x2,e0,e1,e3,e4,extra72a361x0,fit65.high,mv.un,boost0,deny73_6,newFee73]
     ·have extra72a362x0:=prices ⟨11629806560,11629806560,-19752314912,323056670,14676959330,-15000000000,-610302487,0,991740508,30000005000,703332942,1266004396,-8658017862,100,849713096,990179846,76287731⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay72PriceProofF12863x361⟩
      dsimp only [Line53.total,Line53.offset] at extra72a362x0;rw[if_neg (by decide)] at extra72a362x0;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at extra72a362x0
      right;right;right;left
      exfalso
      have freshOffer73x7:=prices ⟨4233361094,8692877693,-13484026484,3083557330,3658457812,-6742014742,-1149800964,0,1175932804,9093880470,0,418109641,-2691579329,10,182922881,0,65329600⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71ScoreCaseF128x60x445gen71s0r1 (by omega)⟩
      dsimp only [Line53.total,Line53.offset] at freshOffer73x7;rw[if_neg (by decide)] at freshOffer73x7;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at freshOffer73x7
      linarith only[u0,b.n0,b.n1,b.p8,b.p9,b.p14,b.p15,b.r0,b.r3,b.r4,band.xx,fee,jn,lm,gn,failure,hpp,paid70x0,paid70x2,e0,e1,e3,extra72a362x0,mv.un,boost0,freshOffer73x7,deny73_6]
     ·exfalso
      have freshOffer73x8:=prices ⟨11629806560,11629806560,-19752314912,323056670,14676959330,-15000000000,-610302487,0,991740508,30000005000,703332942,1266004396,-8658017862,100,849713096,990179846,76287731⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay72PriceProofF12863x361⟩
      dsimp only [Line53.total,Line53.offset] at freshOffer73x8;rw[if_neg (by decide)] at freshOffer73x8;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at freshOffer73x8
      linarith only[b.n0,b.n1,b.p9,b.p10,b.p15,b.bn,b.sn,band.cc,band.xx,u0,fee,jn,lm,gn,gm,failure,band.mn,hpp,paid70x2,paid70x0,e0,e1,mv.hb,b.r4,freshOffer73x8,deny73_3]
     ·have qfine512:=band.fine512 (by omega)
      have qfine512:=band.fine512 (by omega)
      have extra72a370x0:=prices ⟨11629806560,11629806560,-19752314912,323056670,14676959330,-15000000000,-610302487,0,991740508,30000005000,703332942,1266004396,-8658017862,100,849713096,990179846,76287731⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay72PriceProofF12863x361⟩
      dsimp only [Line53.total,Line53.offset] at extra72a370x0;rw[if_neg (by decide)] at extra72a370x0;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at extra72a370x0
      right;right;right;left
      exfalso
      have newFee73:=tight73 rfl
      rw[hpp] at newFee73
      linarith only[b.tn,u0,b.n0,b.n1,b.n3,b.p8,b.p9,b.p15,b.dn,b.r0,b.r3,b.r4,band.cc,band.xx,fee,jn,lm,failure,hpp,paid70x2,e0,e1,qfine512,extra72a370x0,deny73_3,newFee73]
     ·have qfine512:=band.fine512 (by omega)
      have qfine512:=band.fine512 (by omega)
      have extra72a373x0:=prices ⟨11629806560,11629806560,-19752314912,323056670,14676959330,-15000000000,-610302487,0,991740508,30000005000,703332942,1266004396,-8658017862,100,849713096,990179846,76287731⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay72PriceProofF12863x361⟩
      dsimp only [Line53.total,Line53.offset] at extra72a373x0;rw[if_neg (by decide)] at extra72a373x0;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at extra72a373x0
      have extra72a373x1:=prices ⟨26893981675,26893981675,-29999997000,5907655557,18570138087,-24477777644,-1902237604,0,4024781671,5000,544476655,871413285,-12635047128,100,992536122,510505875,237779700⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay72PriceProofF12863x370⟩
      dsimp only [Line53.total,Line53.offset] at extra72a373x1;rw[if_neg (by decide)] at extra72a373x1;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at extra72a373x1
      right;right;right;left
      linarith only[b.tn,u0,b.n0,b.n1,b.n3,b.p9,b.p10,b.p15,b.dn,b.r3,b.r4,band.cc,band.xx,fee,jn,lm,gn,failure,hpp,paid70x2,e0,qfine512,band.mn,extra72a373x0,extra72a373x1]
   ·have hpp:(P:ℚ)=1024:=by exact_mod_cast heq
    have fine:=band.fine hp
    have fine256:=band.fine256 (by omega)
    rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    ·rw[max_eq_left cut] at fee
     rcases band.p1024 heq with ⟨e0,e1,e2,e3,e4⟩|e0
     ·have extra71x1:=prices ⟨4233361094,8692877693,-13484026484,3083557330,3658457812,-6742014742,-1149800964,0,1175932804,9093880470,0,418109641,-2691579329,10,182922881,0,65329600⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71ScoreCaseF128x60x445gen71s0r1 (by omega)⟩
      dsimp only [Line53.total,Line53.offset] at extra71x1;rw[if_neg (by decide)] at extra71x1;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at extra71x1
      have extra72a389x1:=prices ⟨16759677834,30000003000,-29999997000,238605217,22511346043,-22749935260,-878311790,0,1427256256,5000,1081651813,1615117639,-13137075376,100,1287216050,1564849632,109788943⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay72PriceProofF12863x399⟩
      dsimp only [Line53.total,Line53.offset] at extra72a389x1;rw[if_neg (by decide)] at extra72a389x1;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at extra72a389x1
      right;right;right;left
      exfalso
      have freshOffer73x1:=prices ⟨1507417512,1251296145,-1715467362,342288099,1065687217,-718932668,-45326947,0,338442508,300850424,28534339,42612462,-795262416,4394152,57799392,0,18802362⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF1024x68p90f6fabd81⟩
      dsimp only [Line53.total,Line53.offset] at freshOffer73x1;rw[if_neg (by decide)] at freshOffer73x1;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at freshOffer73x1
      linarith only[u0,b.n0,b.n1,b.p9,b.p15,b.sn,b.ha,b.r4,fee,jn,lm,gn,failure,hpp,e0,e1,e3,e4,extra71x1,extra72a389x1,mv.un,mv.hb,boost0,b.p14,b.p17,freshOffer73x1,deny73_6]
     ·have qfine512:=band.fine512 (by omega)
      have extra72a390x0:=prices ⟨16759677834,30000003000,-29999997000,238605217,22511346043,-22749935260,-878311790,0,1427256256,5000,1081651813,1615117639,-13137075376,100,1287216050,1564849632,109788943⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay72PriceProofF12863x399⟩
      dsimp only [Line53.total,Line53.offset] at extra72a390x0;rw[if_neg (by decide)] at extra72a390x0;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at extra72a390x0
      right;right;right;left
      exfalso
      have freshOffer73x1:=prices ⟨1507417512,1251296145,-1715467362,342288099,1065687217,-718932668,-45326947,0,338442508,300850424,28534339,42612462,-795262416,4394152,57799392,0,18802362⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF1024x68p90f6fabd81⟩
      dsimp only [Line53.total,Line53.offset] at freshOffer73x1;rw[if_neg (by decide)] at freshOffer73x1;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at freshOffer73x1
      have line73x0:=pricesB ⟨272218058917230982862514739116315907676160,0x31ffa1b1b6f41c5ee3a8bd955948ce75800,-0x3c10decae5b8552b7b8ef6e91bd072a2940,0xb3d4e7bc78b0da55e7b9f10f9a17468f90,0x258de87654921ac083abed0cb910c4e1470,-0x30cb36f21c1d2865e2278c1db2b2394a400,-0x3b69695c887bb4a427ea729d571e280870,0,0x7c8889baf4f39b8b3154dba69e3b1a4489,0,0x123c3ea14e1a277cc1e09999b83ae50800,0,-0x19577ad6b1875de57b563bc2ad1c9794f2e,0,0x1ff4238818f287619b08de660219fdb6b6,0x124946b7128b3c95e7664db153e97ac8e6,2527096964073761693145532770948690359310⟩ ⟨by decide,by decide,by decide,by rw[heq];exact F1024Mass73x564m0⟩
      norm_num[Line53.total,Line53.offset] at line73x0
      linarith only[b.tn,u0,b.n1,b.p9,b.p14,b.p15,b.p16,b.r0,b.r3,b.r4,b.r6,band.cc,band.xx,fee,p1,jn,lm,failure,hpp,e0,qfine512,extra72a390x0,mv.un,mv.sn,mv.ha,gn,freshOffer73x1,deny73_6,line73x0]
    ·rw[max_eq_right cut] at fee
     rcases band.p1024 heq with ⟨e0,e1,e2,e3,e4⟩|e0
     ·have extra71x1:=prices ⟨4233361094,8692877693,-13484026484,3083557330,3658457812,-6742014742,-1149800964,0,1175932804,9093880470,0,418109641,-2691579329,10,182922881,0,65329600⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71ScoreCaseF128x60x445gen71s0r1 (by omega)⟩
      dsimp only [Line53.total,Line53.offset] at extra71x1;rw[if_neg (by decide)] at extra71x1;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at extra71x1
      have extra72a398x1:=prices ⟨16759677834,30000003000,-29999997000,238605217,22511346043,-22749935260,-878311790,0,1427256256,5000,1081651813,1615117639,-13137075376,100,1287216050,1564849632,109788943⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay72PriceProofF12863x399⟩
      dsimp only [Line53.total,Line53.offset] at extra72a398x1;rw[if_neg (by decide)] at extra72a398x1;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at extra72a398x1
      right;right;right;left
      exfalso
      have newFee73:=tight73 rfl
      rw[hpp] at newFee73
      have freshOffer73x1:=prices ⟨1507417512,1251296145,-1715467362,342288099,1065687217,-718932668,-45326947,0,338442508,300850424,28534339,42612462,-795262416,4394152,57799392,0,18802362⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF1024x68p90f6fabd81⟩
      dsimp only [Line53.total,Line53.offset] at freshOffer73x1;rw[if_neg (by decide)] at freshOffer73x1;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at freshOffer73x1
      linarith only[b.tn,u0,b.n0,b.n1,b.p9,b.p15,b.dn,b.r3,b.r4,jn,lm,gn,failure,hpp,cut,e0,e1,e3,e4,extra72a398x1,short67,b.p14,freshOffer73x1,deny73_3,newFee73]
     ·have qfine512:=band.fine512 (by omega)
      have extra72a399x0:=prices ⟨16759677834,30000003000,-29999997000,238605217,22511346043,-22749935260,-878311790,0,1427256256,5000,1081651813,1615117639,-13137075376,100,1287216050,1564849632,109788943⟩ ⟨by decide,by decide,by decide,by rw[heq];rw[ite_eq_right (by decide)];exact pay72PriceProofF12863x399⟩
      dsimp only [Line53.total,Line53.offset] at extra72a399x0;rw[if_neg (by decide)] at extra72a399x0;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at extra72a399x0
      right;right;right;left
      exfalso
      have newFee73:=tight73 rfl
      rw[hpp] at newFee73
      have freshOffer73x1:=prices ⟨1507417512,1251296145,-1715467362,342288099,1065687217,-718932668,-45326947,0,338442508,300850424,28534339,42612462,-795262416,4394152,57799392,0,18802362⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF1024x68p90f6fabd81⟩
      dsimp only [Line53.total,Line53.offset] at freshOffer73x1;rw[if_neg (by decide)] at freshOffer73x1;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at freshOffer73x1
      have freshOffer73x8:=prices ⟨4233361094,8692877693,-13484026484,3083557330,3658457812,-6742014742,-1149800964,0,1175932804,9093880470,0,418109641,-2691579329,10,182922881,0,65329600⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71ScoreCaseF128x60x445gen71s0r1 (by omega)⟩
      dsimp only [Line53.total,Line53.offset] at freshOffer73x8;rw[if_neg (by decide)] at freshOffer73x8;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at freshOffer73x8
      linarith only[u0,b.n0,b.n1,b.p9,b.p15,b.r3,b.r4,band.cc,band.xx,jn,lm,failure,hpp,cut,e0,qfine512,extra72a399x0,mv.un,mv.sn,mv.ha,boost0,b.p14,gn,freshOffer73x1,freshOffer73x8,deny73_6,newFee73]
   ·have hpp:(P:ℚ)=2048:=by exact_mod_cast heq
    have fine:=band.fine hp
    have fine256:=band.fine256 (by omega)
    have fine2048:=band.fine2048 (by omega)
    have paid70x0:=prices ⟨2400030000,2069770608,-2399970000,547530629,1427598617,-1975122225,-171906574,0,2400000020,10,38399087,259148029,-997262084,9990,69299856,25140336,21488322⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];rw[heq];exact cashF2048L70x1529x1⟩
    dsimp only [Line53.total,Line53.offset] at paid70x0;rw[if_neg (by decide)] at paid70x0;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at paid70x0
    rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
    ·rw[max_eq_left cut] at fee
     rcases band.mass2048x69 heq with e0|e0
     ·by_contra! badF70
      obtain ⟨no0,no1,no2,no3,_⟩:=badF70
      have extra72a411x0:=prices ⟨38232596897,40000003000,-39999997000,2093377763,29229907099,-31323284462,2093377563,0,12000000000,120,1131735298,1694568883,-21502191878,40000000010,1461993951,0,521807209⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay72PriceProofF12863x411tr11 (by omega)⟩
      dsimp only [Line53.total,Line53.offset] at extra72a411x0;rw[if_neg (by decide)] at extra72a411x0;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at extra72a411x0
      linarith only[u0,b.n1,b.n3,b.p9,b.p14,b.p15,b.p16,b.dn,b.tn,b.sn,b.ha,b.r0,b.r3,b.r4,b.r6,fee,p1,jn,lm,gn,failure,hpp,fine2048,e0,band.mn,extra72a411x0,no3]
     ·left;linarith only[b.n0,b.n3,b.p9,b.p15,b.p17,b.sn,b.hb,b.ixn,b.r4,band.cc,band.xx,u0,fee,p1,fresh1,jn,ln,gn,gm,failure,band.mn,hpp,fine2048,paid70x0,e0,b.p14,lm]
    ·rw[max_eq_right cut] at fee
     rcases band.mass2048x69 heq with e0|e0
     ·by_contra! badF70
      obtain ⟨no0,no1,no2,no3,_⟩:=badF70
      have extra72a417x0:=prices ⟨38232596897,40000003000,-39999997000,2093377763,29229907099,-31323284462,2093377563,0,12000000000,120,1131735298,1694568883,-21502191878,40000000010,1461993951,0,521807209⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay72PriceProofF12863x411tr11 (by omega)⟩
      dsimp only [Line53.total,Line53.offset] at extra72a417x0;rw[if_neg (by decide)] at extra72a417x0;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at extra72a417x0
      have extra72a417x1:=prices ⟨40000003000,40000003000,-39999997000,-5380379045,40000000200,-34619620755,-5380379245,0,40000000000,120,2671229928,3999714577,-16267958749,10,1226883065,3786808896,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay72PriceProofF12863x417tr4 (by omega)⟩
      dsimp only [Line53.total,Line53.offset] at extra72a417x1;rw[if_neg (by decide)] at extra72a417x1;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at extra72a417x1
      exfalso
      have newFee73:=tight73 rfl
      rw[hpp] at newFee73
      linarith only[b.tn,u0,b.n0,b.n1,b.p9,b.p10,b.p14,b.p15,b.r3,b.r4,band.xx,fee,jn,lm,failure,hpp,fine2048,paid70x0,e0,band.mn,extra72a417x0,extra72a417x1,deny73_3,mv.un,newFee73]
     ·left;linarith only[b.n0,b.n3,b.p9,b.p10,b.p15,b.sn,b.hb,b.hm,band.cc,band.xx,u0,fee,p1,fresh1,jn,ln,gn,gm,failure,cut,band.mn,hpp,fine2048,paid70x0,e0,b.p14,lm]
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.tn,b.n3,b.p15,b.p16,b.dn,b.un,b.sn,b.ha,b.hb,b.r0,b.r4,b.r6,fit65.low,fit65.range,pp,mn,band.cap,band.cc,band.xx,p1,fresh0,fresh2,jt,ln,lm,gn,failure,fee]
   ·rw[max_eq_right cut] at fee
    linarith only[b.tn,b.n3,b.p15,b.dn,b.un,b.sn,b.ha,b.hb,b.r4,fit65.low,fit65.range,pp,mn,band.cap,band.cc,band.xx,p1,fresh0,fresh2,jt,ln,lm,gn,failure,fee,cut]
