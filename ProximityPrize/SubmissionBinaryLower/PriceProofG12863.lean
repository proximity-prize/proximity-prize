import ProximityPrize.SubmissionBinaryLower.TLongLow69
import ProximityPrize.SubmissionBinaryLower.TEdgeCost7x70
import ProximityPrize.SubmissionBinaryLower.LocalPay71PriceProofG12863x149
import ProximityPrize.SubmissionBinaryLower.Ledger65_s4_range_01
import ProximityPrize.SubmissionBinaryLower.BranchP32variationi0b268
import ProximityPrize.SubmissionBinaryLower.Ledger65_s4_high_01
import ProximityPrize.SubmissionBinaryLower.LocalhighB128e
import ProximityPrize.SubmissionBinaryLower.BranchF32Cert0x66
import ProximityPrize.SubmissionBinaryLower.BoostArithmeticI62
import ProximityPrize.SubmissionBinaryLower.LocalwideB128e
import ProximityPrize.SubmissionBinaryLower.Pay69PriceProofG12863N1
import ProximityPrize.SubmissionBinaryLower.Price72
import ProximityPrize.SubmissionBinaryLower.LocalwideB128z
import ProximityPrize.SubmissionBinaryLower.LocalPay72PriceProofG12863x359
import ProximityPrize.SubmissionBinaryLower.LocalPay72PriceProofG12863x363
import ProximityPrize.SubmissionBinaryLower.LocalPay72PriceProofG12863x348
import ProximityPrize.SubmissionBinaryLower.Price71
import ProximityPrize.SubmissionBinaryLower.LocalPay71PriceProofG12863x201
import ProximityPrize.SubmissionBinaryLower.PriceH70Other128
import ProximityPrize.SubmissionBinaryLower.Pay69PriceCaseG64y60N0
import ProximityPrize.SubmissionBinaryLower.AffineLocal1x68
import ProximityPrize.SubmissionBinaryLower.AffineLocal3x68
import ProximityPrize.SubmissionBinaryLower.LocalG128At128x65
import ProximityPrize.SubmissionBinaryLower.PointG12863
import ProximityPrize.SubmissionBinaryLower.PointG128Aux63
import ProximityPrize.SubmissionBinaryLower.LocalF128At1024x65
import ProximityPrize.SubmissionBinaryLower.PriceSiteExtra61
import ProximityPrize.SubmissionBinaryLower.PriceSiteG128y60
import ProximityPrize.SubmissionBinaryLower.Price60
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 12000000
set_option maxRecDepth 7200
theorem activeG128y60 {x:ℕ→ℚ} {z ee db dt du ix sl back boost:ℚ}
 (gate:StableGuard63 x z) (fit65:Fits60 x z) (low:x 4+x 5≤19000) (crs3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<281528000000) (mv:Move48 x z ee db dt du ix sl back) (u0:du≤db) (ri:wall1RowI x) (le:lossE x)
 (boost0:0≤boost) (boostT:boost≤50*dt)
 (w:MixWitness62 128 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost):
 Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back boost:=by
  have b:=mv.base53
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨sel,joint,cr,xr,sr,w2,band,fee,prices,mfee,gain73,jB72,j72,duo⟩:=w
  have mn:=band.mn
  norm_num at mn
  simp only[Fee53] at fee
  have fine:=band.fine (by decide)
  have p1:=prices ⟨10427575525,10087392561,-9405006453,3485367945,4345259858,-4117635542,-2119341383,0,144008652,1322255451,0,51463855,-2329001262,2120,219669277,10624086,157606003⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rG128y60p1⟩
  dsimp only [Line53.total,Line53.offset] at p1;rw[if_neg (by decide)] at p1;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at p1
  have p2:=prices ⟨11330132400,7226699137,-23114238005,4720146739,6836977623,-10560988862,-2934514811,160831897,185315252,6096469778,47919821,960,-3640871207,2120,333102028,34905702,244860902⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rG128y60p2⟩
  dsimp only [Line53.total,Line53.offset] at p2;rw[if_neg (by decide)] at p2;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at p2
  have q0:=prices ⟨583451,536198,-597316,150000,343485,-35677,-101071,0,16162,3126,9013,62088,-188624,0,18737,12488,8468⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rG128a62p0⟩
  dsimp only [Line53.total,Line53.offset] at q0;rw[if_neg (by decide)] at q0;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at q0
  have new0:=prices ⟨17624901,17822898,-16741340,3764717,10067647,-5465819,-2839902,0,150000050,8375545,251652,2045821,-5357954,150000000,508031,100735,335964⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pointG128_0_63⟩
  dsimp only [Line53.total,Line53.offset] at new0;rw[if_neg (by decide)] at new0;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at new0
  constructor
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[fit65.high,b.n0,b.n1,b.p15,b.p16,b.op1,b.un,b.sn,b.ht,b.ha,b.r0,b.r3,b.r4,b.r6,band.cap,band.cc,band.xx,fee,p1,band.mn,fit65.width,b.p17,b.cor]
   ·rw[max_eq_right cut] at fee
    linarith only[b.tn,fit65.high,b.n0,b.n1,b.p9,b.p15,b.p16,b.op1,b.dn,b.un,b.ht,b.r0,b.r3,b.r4,b.r6,band.cap,band.cc,band.xx,fee,fine,p1,band.mn]
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.hz,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.op1,b.dn,b.tn,b.un,b.ixn,b.r6,fit65.area,mn,band.cap,band.cc,band.xx,p1,fine,fee]
   ·rw[max_eq_right cut] at fee
    linarith only[b.hz,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.op1,b.dn,b.tn,b.un,fit65.area,mn,band.cap,band.cc,band.xx,p1,fine,fee,cut]
  ·intro db0 dt0 du0 ix0
   rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    rcases band.p128 rfl with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2,i3⟩|i0
    ·have extra72a66x0:=prices ⟨9583045568,9790651988,-9398112841,2049180654,5627023514,-7676203768,-1518308598,0,221065909,9398115961,139567346,40000000200,-3035199143,10,297019635,67925553,182593794⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay72PriceProofG12863x71tr0⟩
     dsimp only [Line53.total,Line53.offset] at extra72a66x0;rw[if_neg (by decide)] at extra72a66x0;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at extra72a66x0
     have f73:=gain73.1.1
     rw[max_eq_left cut] at f73
     norm_num at f73
     have payG128Solo73x398a0n0:=prices ⟨303488856887373598110081999797379607785566208,303488856887373598110081999797379607785566208,-332994717973646031259673305333235958542496256,-14019345778968587444217415865550108300478104,180516704765791603074054068532168087571726232,-166497358986823015629836652666617979271248128,-14019345778968587444217415865550108300478104,0,33414598861862890066504135867614514935827532,349855210022944564488011194210868158975027712,8430246024649266614168944438816100216265728,12501671661553741967602809650744330434348608,-90455414318574207991056233351179523253837222,0,9088858995324990568400893223098608045661488,4021596139060876812319702542412646060424607,4670576657787957253388172536838572543324161⟩ ⟨by decide,by decide,by decide,G128Solo73x398a0n0⟩
     dsimp only [Line53.total,Line53.offset] at payG128Solo73x398a0n0;rw[if_neg (by decide)] at payG128Solo73x398a0n0;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at payG128Solo73x398a0n0
     by_cases miss73:342316128000-1100000*x 1-20000*back-1433000*x 4-1403000*x 5+1346750*x 6≤0
     ·exact .inl miss73
     right
     refine ⟨?_,?_,?_⟩
     ·linarith only[crs3,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.dn,b.ixn,b.r6,mn,p2,dt0,du0,i0,i1,i3,i4,extra72a66x0,b.n3,f73,miss73,payG128Solo73x398a0n0]
     ·linarith only[crs3,b.n0,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.bn,b.dn,b.ixn,b.r6,fee,mn,p2,dt0,du0,i0,i1,i3,i4,extra72a66x0,fit65.low]
     ·linarith only[crs3,b.n0,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.bn,b.dn,b.ixn,b.r6,fee,mn,p2,dt0,du0,i0,i1,i3,i4,extra72a66x0,fit65.low]
    ·have extra72a67x0:=prices ⟨9583045568,9790651988,-9398112841,2049180654,5627023514,-7676203768,-1518308598,0,221065909,9398115961,139567346,40000000200,-3035199143,10,297019635,67925553,182593794⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay72PriceProofG12863x71tr0⟩
     dsimp only [Line53.total,Line53.offset] at extra72a67x0;rw[if_neg (by decide)] at extra72a67x0;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at extra72a67x0
     have f73:=gain73.1.1
     rw[max_eq_left cut] at f73
     norm_num at f73
     have en73:=(band.envelope128 rfl).1 i0
     have payG128Solo73x398a0n0:=prices ⟨303488856887373598110081999797379607785566208,303488856887373598110081999797379607785566208,-332994717973646031259673305333235958542496256,-14019345778968587444217415865550108300478104,180516704765791603074054068532168087571726232,-166497358986823015629836652666617979271248128,-14019345778968587444217415865550108300478104,0,33414598861862890066504135867614514935827532,349855210022944564488011194210868158975027712,8430246024649266614168944438816100216265728,12501671661553741967602809650744330434348608,-90455414318574207991056233351179523253837222,0,9088858995324990568400893223098608045661488,4021596139060876812319702542412646060424607,4670576657787957253388172536838572543324161⟩ ⟨by decide,by decide,by decide,G128Solo73x398a0n0⟩
     dsimp only [Line53.total,Line53.offset] at payG128Solo73x398a0n0;rw[if_neg (by decide)] at payG128Solo73x398a0n0;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at payG128Solo73x398a0n0
     by_cases miss73:342316128000-1100000*x 1-20000*back-1433000*x 4-1403000*x 5+1346750*x 6≤0
     ·exact .inl miss73
     right
     refine ⟨?_,?_,?_⟩
     ·linarith only[crs3,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.dn,b.un,b.r6,band.xx,p2,dt0,ix0,i0,i2,i3,extra72a67x0,b.n3,f73,miss73,en73,payG128Solo73x398a0n0]
     ·linarith only[crs3,b.n0,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.bn,b.dn,b.un,b.r6,band.xx,p2,dt0,ix0,i0,i2,i3,extra72a67x0,b.n3,f73,en73]
     ·linarith only[crs3,b.n0,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.bn,b.dn,b.un,b.r6,band.xx,p2,dt0,ix0,i0,i2,i3,extra72a67x0,b.n3,f73,en73]
    ·have extra72a68x0:=prices ⟨9583045568,9790651988,-9398112841,2049180654,5627023514,-7676203768,-1518308598,0,221065909,9398115961,139567346,40000000200,-3035199143,10,297019635,67925553,182593794⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay72PriceProofG12863x71tr0⟩
     dsimp only [Line53.total,Line53.offset] at extra72a68x0;rw[if_neg (by decide)] at extra72a68x0;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at extra72a68x0
     have f73:=gain73.1.1
     rw[max_eq_left cut] at f73
     norm_num at f73
     have cc73:=band.cutAll73 (by decide)
     norm_num at cc73
     left
     rcases band.price128 rfl with extra73_0a0|⟨extra73_0a1c0,extra73_0a1c1,extra73_0a1c2⟩|⟨extra73_0a2c0,extra73_0a2c1,extra73_0a2c2⟩|⟨extra73_0a3c0,extra73_0a3c1,extra73_0a3c2⟩|⟨extra73_0a4c0,extra73_0a4c1,extra73_0a4c2⟩|⟨extra73_0a5c0,extra73_0a5c1,extra73_0a5c2⟩|⟨extra73_0a6c0,extra73_0a6c1,extra73_0a6c2,extra73_0a6c3⟩|⟨extra73_0a7c0,extra73_0a7c1,extra73_0a7c2⟩|extra73_0a8;linarith only[i0,extra73_0a0];linarith only[crs3,b.n0,b.n1,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.bn,b.r6,band.xx,mn,p2,db0,dt0,du0,ix0,i0,extra72a68x0,cc73,f73,extra73_0a1c2];linarith only[i0,extra73_0a2c0];linarith only[i0,extra73_0a3c0];linarith only[i0,extra73_0a4c0];linarith only[i0,extra73_0a5c0];linarith only[i0,extra73_0a6c0];linarith only[i0,extra73_0a7c0];linarith only[i0,extra73_0a8]
    ·have extra72a71x0:=prices ⟨9583045568,9790651988,-9398112841,2049180654,5627023514,-7676203768,-1518308598,0,221065909,9398115961,139567346,40000000200,-3035199143,10,297019635,67925553,182593794⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay72PriceProofG12863x71tr0⟩
     dsimp only [Line53.total,Line53.offset] at extra72a71x0;rw[if_neg (by decide)] at extra72a71x0;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at extra72a71x0
     have f73:=gain73.1.1
     rw[max_eq_left cut] at f73
     norm_num at f73
     have cc73:=band.cutAll73 (by decide)
     norm_num at cc73
     left
     rcases band.price128 rfl with extra73_0a0|⟨extra73_0a1c0,extra73_0a1c1,extra73_0a1c2⟩|⟨extra73_0a2c0,extra73_0a2c1,extra73_0a2c2⟩|⟨extra73_0a3c0,extra73_0a3c1,extra73_0a3c2⟩|⟨extra73_0a4c0,extra73_0a4c1,extra73_0a4c2⟩|⟨extra73_0a5c0,extra73_0a5c1,extra73_0a5c2⟩|⟨extra73_0a6c0,extra73_0a6c1,extra73_0a6c2,extra73_0a6c3⟩|⟨extra73_0a7c0,extra73_0a7c1,extra73_0a7c2⟩|extra73_0a8;linarith only[i0,extra73_0a0];linarith only[i0,extra73_0a1c0];linarith only[crs3,b.n0,b.n1,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.bn,b.dn,b.r6,band.cc,band.xx,p2,dt0,du0,ix0,band.mn,extra72a71x0,i0,f73,extra73_0a2c2];linarith only[crs3,b.n0,b.n1,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.bn,b.dn,b.r6,band.xx,p2,dt0,du0,ix0,band.mn,extra72a71x0,cc73,f73,extra73_0a3c0,extra73_0a3c2];linarith only[crs3,b.n0,b.n1,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.bn,b.dn,b.r6,band.cc,band.xx,p2,dt0,du0,ix0,band.mn,extra72a71x0,f73,extra73_0a4c0,extra73_0a4c2];linarith only[crs3,b.n0,b.n1,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.bn,b.dn,b.r6,band.xx,p2,dt0,du0,ix0,band.mn,extra72a71x0,cc73,f73,extra73_0a5c0,extra73_0a5c2];linarith only[crs3,b.n0,b.n1,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.bn,b.dn,b.r6,band.cc,band.xx,p2,dt0,du0,ix0,band.mn,extra72a71x0,f73,extra73_0a6c0,extra73_0a6c2];linarith only[crs3,b.n0,b.n1,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.bn,b.dn,b.r6,band.cc,band.xx,p2,dt0,du0,ix0,i1,band.mn,extra72a71x0,f73,extra73_0a7c1];linarith only[i1,extra73_0a8]
    ·have extra72a74x0:=prices ⟨10000003000,9790651988,-9398112841,1964030348,5712173820,-7676203768,-1489865254,0,222417408,8095409536,139567346,9787358152,-3068930220,2527148601,293990046,9972283,207005932⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay72PriceProofG12863x74tnegr0⟩
     dsimp only [Line53.total,Line53.offset] at extra72a74x0;rw[if_neg (by decide)] at extra72a74x0;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at extra72a74x0
     left;linarith only[b.n1,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.short39,b.bn,b.en,b.tail,b.dn,b.tn,b.ixn,b.r6,band.cc,band.xx,fee,p2,du0,i0,i2,extra72a74x0]
    ·cases sel with
     | psi =>
       simp only[MixFee62] at mfee
       rw[max_eq_left cut] at mfee
       have ct70a0:=duo ⟨1834375331,1834375331,-1723441011,374817038,1048958641,-1423759679,-269648316,0,28788253,5000,25902847,94901139,-565719207,100,54622078,0,27456196⟩ 16688521 ⟨by decide,by decide,by decide,by exact cLocalG128At128x65_9⟩
       dsimp only [Line53.total,Line53.offset] at ct70a0;rw[if_neg (by decide)] at ct70a0;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at ct70a0
       have ct70a2:=duo ⟨1634494341,1208885142,-1734954671,336017154,1038957533,-1374958687,-246754605,0,27748842,5000,27934555,40718399,-561942521,100,55504641,0,26109764⟩ 17490347 ⟨by decide,by decide,by decide,by exact cashG128x68pba7eeb91ab⟩
       dsimp only [Line53.total,Line53.offset] at ct70a2;rw[if_neg (by decide)] at ct70a2;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at ct70a2
       have f73:=gain73.1.1
       rw[max_eq_left cut] at f73
       norm_num at f73
       have w73:=gain73.1.2
       change 2*w2+10*↑(128:ℤ)≤28*((x 18-x 19)/2)+5*(x 15-2*x 19-4*((x 18-x 19)/2))+2*max 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) at w73
       rw[max_eq_left cut] at w73
       norm_num at w73
       have cc73:=band.cutAll73 (by decide)
       norm_num at cc73
       have freshOffer73x25:=duo ⟨1547043801,1011242464,-1607962113,298077543,1013650407,-1311711949,-233512471,0,36738612,1607970113,29294073,56496521,-550744685,711601379,54738284,0,25679665⟩ 16780094 ⟨by decide,by decide,by decide,by exact exPayG128at118⟩
       dsimp only [Line53.total,Line53.offset] at freshOffer73x25;rw[if_neg (by decide)] at freshOffer73x25;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at freshOffer73x25
       have freshOffer73x26:=duo ⟨1789390868,1849378115,-1737634197,376005476,1059449653,-1435439129,-280149330,0,40367016,1552814539,26115201,38066788,-571470244,100,55429383,0,29017543⟩ 14766804 ⟨by decide,by decide,by decide,cLocalG128At128x65_6⟩
       dsimp only [Line53.total,Line53.offset] at freshOffer73x26;rw[if_neg (by decide)] at freshOffer73x26;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at freshOffer73x26
       left
       rcases (band.envelope128 rfl).2.2 with extra73_0a0|extra73_0a1|extra73_0a2;linarith only[i0,extra73_0a0];linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.dn,b.tn,b.un,b.ixn,b.r6,fit65.gap,band.xx,mn,p2,i0,cc73,f73,w73,freshOffer73x25,freshOffer73x26,extra73_0a1];linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.dn,b.tn,b.un,b.ixn,b.r6,fit65.gap,band.xx,mn,fine,p2,mfee,ct70a0,ct70a2,cc73,f73,extra73_0a2]
     | aux =>
       simp only[MixFee62] at mfee
       have ct70a0:=duo ⟨1597285302,994486403,-1592110262,514538408,784145191,-1298667599,-75606255,0,152005347,5000,29056903,65047813,-691298932,95941143,55231517,57940522,6300521⟩ 15990174 ⟨by decide,by decide,by decide,by exact exPayG128at219⟩
       dsimp only [Line53.total,Line53.offset] at ct70a0;rw[if_neg (by decide)] at ct70a0;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at ct70a0
       have f73:=gain73.1.1
       rw[max_eq_left cut] at f73
       norm_num at f73
       have freshOffer73x34:=duo ⟨17622263,17622163,-16742173,5740345,8092704,-13832449,-868583,0,2541255,50,251664,2041680,-7252480,1416800,474874,386549,72382⟩ 236130 ⟨by decide,by decide,by decide,mixG128_aux_0_63⟩
       dsimp only [Line53.total,Line53.offset] at freshOffer73x34;rw[if_neg (by decide)] at freshOffer73x34;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at freshOffer73x34
       left
       linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.dn,b.tn,b.un,fit65.gap,band.cc,band.xx,fine,p2,i0,mfee,ct70a0,b.p17,b.odd,f73,freshOffer73x34]
     | skip =>
       simp only[MixFee62] at mfee
       have ct70a0:=duo ⟨10000003000,3000,-9999997000,1196261098,7112256204,-8308501302,-2186744297,0,731049730,3280605709,246275695,599480154,-2827338280,100,70067017,238762956,203509702⟩ 0 ⟨by decide,by decide,by decide,by exact exPayG128Skip⟩
       dsimp only [Line53.total,Line53.offset] at ct70a0;rw[if_neg (by decide)] at ct70a0;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at ct70a0
       have qfine128:=band.fine (by omega)
       have f73:=gain73.1.1
       rw[max_eq_left cut] at f73
       norm_num at f73
       have freshOffer73x23:=duo ⟨18490982,17534051,-16468080,3636100,9971401,-13606901,-4108910,0,1096271,50,247563,2127729,-3905088,20,34415,366767,296353⟩ 0 ⟨by decide,by decide,by decide,mixG128_skip_0_63⟩
       dsimp only [Line53.total,Line53.offset] at freshOffer73x23;rw[if_neg (by decide)] at freshOffer73x23;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at freshOffer73x23
       left
       linarith only[b.tn,b.n1,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.dn,b.r6,band.cc,band.xx,p2,du0,ix0,i0,ct70a0,band.mn,qfine128,crs3,b.n3,f73,freshOffer73x23]
   ·rw[max_eq_right cut] at fee
    cases sel with
    | psi =>
      simp only[MixFee62] at mfee
      rw[max_eq_right cut] at mfee
      have qp0:=duo ⟨1657952138,1201061724,-1727553429,359060891,1009823378,-1368868269,-259358070,0,34320828,1675659434,27823820,40557009,-553023672,100,55864744,0,6607379⟩ 45017381 ⟨by decide,by decide,by decide,cashG128x68p242da2a7b7⟩
      dsimp only [Line53.total,Line53.offset] at qp0;rw[if_neg (by decide)] at qp0;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at qp0
      have qp2:=duo ⟨1809478829,1842678572,-1731296182,395033048,1035206584,-1430223632,-285302699,0,39025186,1731304182,26020374,38592290,-561443253,100,55658002,0,9904089⟩ 41613407 ⟨by decide,by decide,by decide,cLocalG128At128x65_10⟩
      dsimp only [Line53.total,Line53.offset] at qp2;rw[if_neg (by decide)] at qp2;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at qp2
      have qp3:=duo ⟨1652568929,1202857080,-1729251902,359443572,1010838356,-1370265928,-250794897,0,23862469,5000,27849232,40594046,-552072147,100,55782106,0,5249180⟩ 46951184 ⟨by decide,by decide,by decide,cashG128x68p30fd66c929⟩
      dsimp only [Line53.total,Line53.offset] at qp3;rw[if_neg (by decide)] at qp3;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at qp3
      have qp4:=duo ⟨1834375331,1834375331,-1723441011,397118013,1026657666,-1423759679,-273962957,0,25136404,5000,25902847,81593331,-558558463,100,55141914,0,8105292⟩ 44174863 ⟨by decide,by decide,by decide,cLocalG128At128x65_8⟩
      dsimp only [Line53.total,Line53.offset] at qp4;rw[if_neg (by decide)] at qp4;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at qp4
      rcases band.p128 rfl with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2,i3⟩|i0
      ·by_cases unitFail72:342316128000 - 1100000*x 1 - 20000*back - 1433000*x 4 - 1403000*x 5+1346750*x 6≤0
       ·exact .inl unitFail72
       right
       refine ⟨?_,?_,?_⟩
       ·linarith only[crs3,ri,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.op1,fee,mn,p2,db0,dt0,du0,mfee,qp0,i0,i1,i3,i4,unitFail72]
       ·obtain ⟨mj73,amount73,⟨cap73,_⟩,pay73⟩:=j72
        cases mj73 <;> simp only[JFee72] at cap73
        ·have have73:=pay73 ⟨584837178112,584837178112,-1121950720000,159541841888,401433518112,-560975360000,-107686386720,0,450865516222,1121950720000,10245449984,15193536624,-225432758111,2582584192430,21868735273,0,6353528489⟩ 7861011213 8402498335 ⟨by decide,by decide,by decide,G128Jet73psiex149a0n0L⟩
         norm_num[Line53.total,Line53.offset] at have73
         linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,fee,mn,db0,dt0,du0,mfee,i0,i1,i3,b.n3,have73,cap73]
        ·have have73:=pay73 ⟨3732513382400,3638550874112,-3604389324800,935352436832,1991260043168,-2926612480000,-548325310368,0,79346872462,3604389324800,53450586112,79264789632,-1186982070296,0,115838297344,0,13727947002⟩ 95897486586 12346219193 ⟨by decide,by decide,by decide,G128Jet73psidx165a0n0P1⟩
         norm_num[Line53.total,Line53.offset] at have73
         linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,fee,mn,db0,dt0,du0,mfee,i0,i1,i3,have73,cap73]
        ·have have73:=pay73 ⟨40109760000,37345379200,-38132419200,8121678212,22840241788,-30961920000,-5072569980,0,27449541882,38132419200,565477248,7321790400,-13724770941,0,1086136200,0,44544581⟩ 1134508752 0 ⟨by decide,by decide,by decide,G128Jet73psizx149a0n0L⟩
         norm_num[Line53.total,Line53.offset] at have73
         linarith only[fit65.gap,ri,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,fee,mn,p2,db0,dt0,du0,mfee,i1,i3,i4,b.n3,b.p14,unitFail72,have73,cap73]
       ·obtain ⟨mj73,amount73,⟨cap73,_⟩,pay73⟩:=j72
        cases mj73 <;> simp only[JFee72] at cap73
        ·have have73:=pay73 ⟨584837178112,584837178112,-1121950720000,159541841888,401433518112,-560975360000,-107686386720,0,450865516222,1121950720000,10245449984,15193536624,-225432758111,2582584192430,21868735273,0,6353528489⟩ 7861011213 8402498335 ⟨by decide,by decide,by decide,G128Jet73psiex149a0n0L⟩
         norm_num[Line53.total,Line53.offset] at have73
         linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,fee,mn,db0,dt0,du0,mfee,i0,i1,i3,i4,b.n3,p1,new0,unitFail72,have73,cap73]
        ·have have73:=pay73 ⟨3732513382400,3638550874112,-3604389324800,935352436832,1991260043168,-2926612480000,-548325310368,0,79346872462,3604389324800,53450586112,79264789632,-1186982070296,0,115838297344,0,13727947002⟩ 95897486586 12346219193 ⟨by decide,by decide,by decide,G128Jet73psidx165a0n0P1⟩
         norm_num[Line53.total,Line53.offset] at have73
         linarith only[ri,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,fee,mn,p2,db0,dt0,du0,mfee,i0,i1,i3,i4,fit65.den,b.n3,have73,cap73]
        ·have have73:=pay73 ⟨40109760000,37345379200,-38132419200,8121678212,22840241788,-30961920000,-5072569980,0,27449541882,38132419200,565477248,7321790400,-13724770941,0,1086136200,0,44544581⟩ 1134508752 0 ⟨by decide,by decide,by decide,G128Jet73psizx149a0n0L⟩
         norm_num[Line53.total,Line53.offset] at have73
         linarith only[ri,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,fee,mn,db0,dt0,du0,mfee,i1,i3,b.n3,b.p14,cut,unitFail72,have73,cap73]
      ·by_cases unitFail72:342316128000 - 1100000*x 1 - 20000*back - 1433000*x 4 - 1403000*x 5+1346750*x 6≤0
       ·exact .inl unitFail72
       right
       refine ⟨?_,?_,?_⟩
       ·linarith only[crs3,ri,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.op1,b.dn,b.tn,band.xx,fee,mn,p2,du0,mfee,qp0,i0,i1,i3,unitFail72]
       ·have f73:=gain73.1.1
        rw[max_eq_right cut] at f73
        norm_num at f73
        have w73:=gain73.1.2
        change 2*w2+10*↑(128:ℤ)≤28*((x 18-x 19)/2)+5*(x 15-2*x 19-4*((x 18-x 19)/2))+2*max 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) at w73
        rw[max_eq_right cut] at w73
        norm_num at w73
        have en73:=(band.envelope128 rfl).1 i0
        obtain ⟨mj73,amount73,⟨cap73,_⟩,pay73⟩:=j72
        cases mj73 <;> simp only[JFee72] at cap73
        ·have have73:=pay73 ⟨584837178112,584837178112,-1121950720000,159541841888,401433518112,-560975360000,-107686386720,0,450865516222,1121950720000,10245449984,15193536624,-225432758111,2582584192430,21868735273,0,6353528489⟩ 7861011213 8402498335 ⟨by decide,by decide,by decide,G128Jet73psiex149a0n0L⟩
         norm_num[Line53.total,Line53.offset] at have73
         linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,db0,dt0,du0,i0,i1,i2,i3,b.n3,f73,w73,have73,cap73]
        ·have have73:=pay73 ⟨3732513382400,3638550874112,-3604389324800,935352436832,1991260043168,-2926612480000,-548325310368,0,79346872462,3604389324800,53450586112,79264789632,-1186982070296,0,115838297344,0,13727947002⟩ 95897486586 12346219193 ⟨by decide,by decide,by decide,G128Jet73psidx165a0n0P1⟩
         norm_num[Line53.total,Line53.offset] at have73
         linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,fee,db0,dt0,du0,i0,i2,i3,w73,en73,have73,cap73]
        ·have have73:=pay73 ⟨40109760000,37345379200,-38132419200,8121678212,22840241788,-30961920000,-5072569980,0,27449541882,38132419200,565477248,7321790400,-13724770941,0,1086136200,0,44544581⟩ 1134508752 0 ⟨by decide,by decide,by decide,G128Jet73psizx149a0n0L⟩
         norm_num[Line53.total,Line53.offset] at have73
         linarith only[ri,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,fee,db0,dt0,du0,mfee,qp2,i0,i1,i2,i3,fit65.volume,unitFail72,have73,cap73]
       ·have f73:=gain73.1.1
        rw[max_eq_right cut] at f73
        norm_num at f73
        have w73:=gain73.1.2
        change 2*w2+10*↑(128:ℤ)≤28*((x 18-x 19)/2)+5*(x 15-2*x 19-4*((x 18-x 19)/2))+2*max 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) at w73
        rw[max_eq_right cut] at w73
        norm_num at w73
        have en73:=(band.envelope128 rfl).1 i0
        have freshOffer73x27:=duo ⟨24503415733,24503415733,-25898690696,4659179849,16470337116,-21129500965,-3799717669,0,652691346,30000005000,470939377,698386948,-8852753512,100,857763321,0,414670233⟩ 281612355 ⟨by decide,by decide,by decide,by exact pay72PriceProofG12863x158⟩
        dsimp only [Line53.total,Line53.offset] at freshOffer73x27;rw[if_neg (by decide)] at freshOffer73x27;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at freshOffer73x27
        have freshOffer73x29:=duo ⟨350131330,253564521,-352134858,70591221,218417656,-288992878,-53697212,0,8081208,352142858,5874501,11771313,-118499842,100,11745114,0,5755792⟩ 3287209 ⟨by decide,by decide,by decide,by exact cashG128x68pbb416f52ec⟩
        dsimp only [Line53.total,Line53.offset] at freshOffer73x29;rw[if_neg (by decide)] at freshOffer73x29;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at freshOffer73x29
        obtain ⟨mj73,amount73,⟨cap73,_⟩,pay73⟩:=j72
        cases mj73 <;> simp only[JFee72] at cap73
        ·have have73:=pay73 ⟨584837178112,584837178112,-1121950720000,159541841888,401433518112,-560975360000,-107686386720,0,450865516222,1121950720000,10245449984,15193536624,-225432758111,2582584192430,21868735273,0,6353528489⟩ 7861011213 8402498335 ⟨by decide,by decide,by decide,G128Jet73psiex149a0n0L⟩
         norm_num[Line53.total,Line53.offset] at have73
         linarith only[ri,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,db0,dt0,du0,i0,i1,i2,i3,b.n3,f73,w73,freshOffer73x27,have73,cap73]
        ·have have73:=pay73 ⟨3732513382400,3638550874112,-3604389324800,935352436832,1991260043168,-2926612480000,-548325310368,0,79346872462,3604389324800,53450586112,79264789632,-1186982070296,0,115838297344,0,13727947002⟩ 95897486586 12346219193 ⟨by decide,by decide,by decide,G128Jet73psidx165a0n0P1⟩
         norm_num[Line53.total,Line53.offset] at have73
         linarith only[ri,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,fee,db0,dt0,du0,i0,i2,i3,fit65.den,mv.ht,w73,freshOffer73x29,en73,have73,cap73]
        ·have have73:=pay73 ⟨40109760000,37345379200,-38132419200,8121678212,22840241788,-30961920000,-5072569980,0,27449541882,38132419200,565477248,7321790400,-13724770941,0,1086136200,0,44544581⟩ 1134508752 0 ⟨by decide,by decide,by decide,G128Jet73psizx149a0n0L⟩
         norm_num[Line53.total,Line53.offset] at have73
         linarith only[ri,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,fee,db0,dt0,du0,mfee,qp0,i0,i1,i2,i3,fit65.den,mv.ht,unitFail72,have73,cap73]
      ·by_cases unitFail72:342316128000 - 1100000*x 1 - 20000*back - 1433000*x 4 - 1403000*x 5+1346750*x 6≤0
       ·exact .inl unitFail72
       right
       refine ⟨?_,?_,?_⟩
       ·linarith only[crs3,ri,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.op1,b.dn,band.cc,band.xx,fee,mn,p2,dt0,du0,mfee,qp0,i0,i1,unitFail72]
       ·have f73:=gain73.1.1
        rw[max_eq_right cut] at f73
        norm_num at f73
        have w73:=gain73.1.2
        change 2*w2+10*↑(128:ℤ)≤28*((x 18-x 19)/2)+5*(x 15-2*x 19-4*((x 18-x 19)/2))+2*max 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) at w73
        rw[max_eq_right cut] at w73
        norm_num at w73
        have cc73:=band.cutAll73 (by decide)
        norm_num at cc73
        obtain ⟨zu73,ju73⟩ : ((x 18-x 19)/2)=128∧joint≤161:=by
         rcases band.price128 rfl with hy|⟨yu,zu,ju⟩|⟨yu,_⟩|⟨yu,_⟩|⟨yu,_⟩|⟨yu,_⟩|⟨yu,_⟩|⟨yu,_⟩|yu
         all_goals first | exact ⟨zu,ju⟩ | linarith only[hy,i0] | linarith only[yu,i0]
        obtain ⟨mj73,amount73,⟨cap73,_⟩,pay73⟩:=j72
        cases mj73 <;> simp only[JFee72] at cap73
        ·have have73:=pay73 ⟨256007009280000,245693070751744,-243386312857600,55112996127376,142506449632624,-197619445760000,-38829730872944,0,5794120758855,243386312857600,3609249695744,5352353241984,-78310390724027,65793279985422,7700053156653,0,1686254028921⟩ 4648670631473 1110467012072 ⟨by decide,by decide,by decide,G128Jet73psiex165a0n0C1⟩
         norm_num[Line53.total,Line53.offset] at have73
         linarith only[b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.dn,mn,dt0,du0,i0,cc73,f73,w73,ju73,have73,cap73]
        ·have have73:=pay73 ⟨3732513382400,3638550874112,-3604389324800,935352436832,1991260043168,-2926612480000,-548325310368,0,79346872462,3604389324800,53450586112,79264789632,-1186982070296,0,115838297344,0,13727947002⟩ 95897486586 12346219193 ⟨by decide,by decide,by decide,G128Jet73psidx165a0n0P1⟩
         norm_num[Line53.total,Line53.offset] at have73
         linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.dn,band.cc,fee,mn,dt0,du0,mfee,i0,i1,have73,cap73]
        ·have have73:=pay73 ⟨40109760000,37345379200,-38132419200,8121678212,22840241788,-30961920000,-5072569980,0,27449541882,38132419200,565477248,7321790400,-13724770941,0,1086136200,0,44544581⟩ 1134508752 0 ⟨by decide,by decide,by decide,G128Jet73psizx149a0n0L⟩
         norm_num[Line53.total,Line53.offset] at have73
         linarith only[fit65.gap,ri,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.dn,band.cc,band.xx,fee,mn,p2,dt0,du0,mfee,i0,i1,b.n3,unitFail72,have73,cap73]
       ·have f73:=gain73.1.1
        rw[max_eq_right cut] at f73
        norm_num at f73
        have w73:=gain73.1.2
        change 2*w2+10*↑(128:ℤ)≤28*((x 18-x 19)/2)+5*(x 15-2*x 19-4*((x 18-x 19)/2))+2*max 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) at w73
        rw[max_eq_right cut] at w73
        norm_num at w73
        have cc73:=band.cutAll73 (by decide)
        norm_num at cc73
        obtain ⟨zu73,ju73⟩ : ((x 18-x 19)/2)=128∧joint≤161:=by
         rcases band.price128 rfl with hy|⟨yu,zu,ju⟩|⟨yu,_⟩|⟨yu,_⟩|⟨yu,_⟩|⟨yu,_⟩|⟨yu,_⟩|⟨yu,_⟩|yu
         all_goals first | exact ⟨zu,ju⟩ | linarith only[hy,i0] | linarith only[yu,i0]
        obtain ⟨mj73,amount73,⟨cap73,_⟩,pay73⟩:=j72
        cases mj73 <;> simp only[JFee72] at cap73
        ·have have73:=pay73 ⟨256007009280000,245693070751744,-243386312857600,55112996127376,142506449632624,-197619445760000,-38829730872944,0,5794120758855,243386312857600,3609249695744,5352353241984,-78310390724027,65793279985422,7700053156653,0,1686254028921⟩ 4648670631473 1110467012072 ⟨by decide,by decide,by decide,G128Jet73psiex165a0n0C1⟩
         norm_num[Line53.total,Line53.offset] at have73
         linarith only[fit65.gap,ri,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.dn,band.xx,mn,p2,dt0,du0,i0,b.n3,cc73,f73,w73,ju73,have73,cap73]
        ·have have73:=pay73 ⟨3732513382400,3638550874112,-3604389324800,935352436832,1991260043168,-2926612480000,-548325310368,0,79346872462,3604389324800,53450586112,79264789632,-1186982070296,0,115838297344,0,13727947002⟩ 95897486586 12346219193 ⟨by decide,by decide,by decide,G128Jet73psidx165a0n0P1⟩
         norm_num[Line53.total,Line53.offset] at have73
         linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.dn,band.cc,band.xx,fee,mn,p2,dt0,du0,mfee,i0,i1,fit65.spread,b.n3,p1,have73,cap73]
        ·have have73:=pay73 ⟨40109760000,37345379200,-38132419200,8121678212,22840241788,-30961920000,-5072569980,0,27449541882,38132419200,565477248,7321790400,-13724770941,0,1086136200,0,44544581⟩ 1134508752 0 ⟨by decide,by decide,by decide,G128Jet73psizx149a0n0L⟩
         norm_num[Line53.total,Line53.offset] at have73
         linarith only[fit65.gap,ri,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.dn,band.cc,band.xx,fee,mn,p2,dt0,du0,mfee,i0,i1,b.n3,unitFail72,have73,cap73]
      ·have gainU72x0:=duo ⟨9604580669,9789476684,-9507014544,2132809977,5586488669,-7719298246,-1540188945,0,210620035,9507017664,140350882,50000000200,-3029866705,10,300356677,0,53538136⟩ 224432829 ⟨by decide,by decide,by decide,by exact unitG128x130p2⟩
       dsimp only [Line53.total,Line53.offset] at gainU72x0;rw[if_neg (by decide)] at gainU72x0;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at gainU72x0
       by_cases unitFail72:342316128000 - 1100000*x 1 - 20000*back - 1433000*x 4 - 1403000*x 5+1346750*x 6≤0
       ·exact .inl unitFail72
       right
       refine ⟨?_,?_,?_⟩
       ·linarith only[crs3,ri,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.op1,b.dn,band.cc,band.xx,fee,mn,p2,dt0,du0,mfee,qp0,i0,i2,unitFail72]
       ·have f73:=gain73.1.1
        rw[max_eq_right cut] at f73
        norm_num at f73
        have w73:=gain73.1.2
        change 2*w2+10*↑(128:ℤ)≤28*((x 18-x 19)/2)+5*(x 15-2*x 19-4*((x 18-x 19)/2))+2*max 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) at w73
        rw[max_eq_right cut] at w73
        norm_num at w73
        have cc73:=band.cutAll73 (by decide)
        norm_num at cc73
        have freshOffer73x27:=duo ⟨24503415733,24503415733,-25898690696,4659179849,16470337116,-21129500965,-3799717669,0,652691346,30000005000,470939377,698386948,-8852753512,100,857763321,0,414670233⟩ 281612355 ⟨by decide,by decide,by decide,by exact pay72PriceProofG12863x158⟩
        dsimp only [Line53.total,Line53.offset] at freshOffer73x27;rw[if_neg (by decide)] at freshOffer73x27;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at freshOffer73x27
        have freshOffer73x30:=duo ⟨30000003000,30000003000,-29999997000,-256604532,23057878263,-22801257731,-1749606118,0,764114086,30000005000,1065413707,9523362100,-12535531712,100,1239604908,0,316964135⟩ 787406811 ⟨by decide,by decide,by decide,by exact pay71PriceProofG12863x149⟩
        dsimp only [Line53.total,Line53.offset] at freshOffer73x30;rw[if_neg (by decide)] at freshOffer73x30;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at freshOffer73x30
        rcases band.price128 rfl with hy|⟨yu73,_⟩|⟨yu73,zu73,ju73⟩|⟨yu73,zu73,ju73⟩|⟨yu73,zu73,ju73⟩|⟨yu73,zu73,ju73⟩|⟨yu73,zu73,ju73,xu73⟩|⟨yu73,ju73,_⟩|yu73
        ·linarith only[hy,i0]
        ·linarith only[yu73,i0]
        ·obtain ⟨mj73,amount73,⟨cap73,_⟩,pay73⟩:=j72
         cases mj73 <;> simp only[JFee72] at cap73
         ·have have73:=pay73 ⟨256007009280000,245693070751744,-243386312857600,55112996127376,142506449632624,-197619445760000,-38829730872944,0,5794120758855,243386312857600,3609249695744,5352353241984,-78310390724027,65793279985422,7700053156653,0,1686254028921⟩ 4648670631473 1110467012072 ⟨by decide,by decide,by decide,G128Jet73psiex165a0n0C1⟩
          norm_num[Line53.total,Line53.offset] at have73
          linarith only[b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.dn,b.un,dt0,i0,cc73,f73,w73,zu73,ju73,have73,cap73]
         ·have have73:=pay73 ⟨3732513382400,3638550874112,-3604389324800,935352436832,1991260043168,-2926612480000,-548325310368,0,79346872462,3604389324800,53450586112,79264789632,-1186982070296,0,115838297344,0,13727947002⟩ 95897486586 12346219193 ⟨by decide,by decide,by decide,G128Jet73psidx165a0n0P1⟩
          norm_num[Line53.total,Line53.offset] at have73
          linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.dn,b.un,mn,dt0,i2,b.p14,cc73,f73,w73,have73,cap73]
         ·have have73:=pay73 ⟨40109760000,37345379200,-38132419200,8121678212,22840241788,-30961920000,-5072569980,0,27449541882,38132419200,565477248,7321790400,-13724770941,0,1086136200,0,44544581⟩ 1134508752 0 ⟨by decide,by decide,by decide,G128Jet73psizx149a0n0L⟩
          norm_num[Line53.total,Line53.offset] at have73
          linarith only[ri,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.dn,b.un,band.cc,fee,mn,dt0,mfee,qp2,i1,i2,fit65.volume,unitFail72,have73,cap73]
        ·obtain ⟨mj73,amount73,⟨cap73,_⟩,pay73⟩:=j72
         cases mj73 <;> simp only[JFee72] at cap73
         ·have have73:=pay73 ⟨256007009280000,245693070751744,-243386312857600,55112996127376,142506449632624,-197619445760000,-38829730872944,0,5794120758855,243386312857600,3609249695744,5352353241984,-78310390724027,65793279985422,7700053156653,0,1686254028921⟩ 4648670631473 1110467012072 ⟨by decide,by decide,by decide,G128Jet73psiex165a0n0C1⟩
          norm_num[Line53.total,Line53.offset] at have73
          linarith only[ri,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.dn,b.un,mn,gainU72x0,b.n3,cc73,f73,w73,freshOffer73x30,zu73,ju73,have73,cap73]
         ·have have73:=pay73 ⟨3732513382400,3638550874112,-3604389324800,935352436832,1991260043168,-2926612480000,-548325310368,0,79346872462,3604389324800,53450586112,79264789632,-1186982070296,0,115838297344,0,13727947002⟩ 95897486586 12346219193 ⟨by decide,by decide,by decide,G128Jet73psidx165a0n0P1⟩
          norm_num[Line53.total,Line53.offset] at have73
          linarith only[ri,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.dn,b.un,mn,gainU72x0,b.n3,cc73,f73,w73,freshOffer73x30,zu73,ju73,have73,cap73]
         ·have have73:=pay73 ⟨40109760000,37345379200,-38132419200,8121678212,22840241788,-30961920000,-5072569980,0,27449541882,38132419200,565477248,7321790400,-13724770941,0,1086136200,0,44544581⟩ 1134508752 0 ⟨by decide,by decide,by decide,G128Jet73psizx149a0n0L⟩
          norm_num[Line53.total,Line53.offset] at have73
          linarith only[ri,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.dn,b.un,band.cc,fee,mn,dt0,mfee,qp2,i1,i2,fit65.volume,unitFail72,have73,cap73]
        ·linarith only[ri,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.dn,b.un,dt0,qp0,qp2,gainU72x0,cc73,f73,w73,yu73,zu73,ju73]
        ·linarith only[ri,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.dn,b.un,mn,dt0,qp0,qp2,gainU72x0,cc73,f73,w73,yu73,ju73]
        ·linarith only[ri,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.dn,b.un,band.cc,dt0,qp0,qp2,gainU72x0,f73,w73,yu73,ju73,xu73]
        ·linarith only[ri,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.dn,b.un,band.cc,mn,dt0,qp2,i1,gainU72x0,unitFail72,f73,w73,freshOffer73x27,ju73]
        ·linarith only[yu73,i1]
       ·have f73:=gain73.1.1
        rw[max_eq_right cut] at f73
        norm_num at f73
        have w73:=gain73.1.2
        change 2*w2+10*↑(128:ℤ)≤28*((x 18-x 19)/2)+5*(x 15-2*x 19-4*((x 18-x 19)/2))+2*max 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) at w73
        rw[max_eq_right cut] at w73
        norm_num at w73
        have cc73:=band.cutAll73 (by decide)
        norm_num at cc73
        have freshOffer73x27:=duo ⟨24503415733,24503415733,-25898690696,4659179849,16470337116,-21129500965,-3799717669,0,652691346,30000005000,470939377,698386948,-8852753512,100,857763321,0,414670233⟩ 281612355 ⟨by decide,by decide,by decide,by exact pay72PriceProofG12863x158⟩
        dsimp only [Line53.total,Line53.offset] at freshOffer73x27;rw[if_neg (by decide)] at freshOffer73x27;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at freshOffer73x27
        rcases band.price128 rfl with hy|⟨yu73,_⟩|⟨yu73,zu73,ju73⟩|⟨yu73,zu73,ju73⟩|⟨yu73,zu73,ju73⟩|⟨yu73,zu73,ju73⟩|⟨yu73,zu73,ju73,xu73⟩|⟨yu73,ju73,_⟩|yu73
        ·linarith only[hy,i0]
        ·linarith only[yu73,i0]
        ·obtain ⟨mj73,amount73,⟨cap73,_⟩,pay73⟩:=j72
         cases mj73 <;> simp only[JFee72] at cap73
         ·have have73:=pay73 ⟨256007009280000,245693070751744,-243386312857600,55112996127376,142506449632624,-197619445760000,-38829730872944,0,5794120758855,243386312857600,3609249695744,5352353241984,-78310390724027,65793279985422,7700053156653,0,1686254028921⟩ 4648670631473 1110467012072 ⟨by decide,by decide,by decide,G128Jet73psiex165a0n0C1⟩
          norm_num[Line53.total,Line53.offset] at have73
          linarith only[ri,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.dn,b.un,dt0,b.n3,i0,cc73,f73,w73,freshOffer73x27,zu73,ju73,have73,cap73]
         ·have have73:=pay73 ⟨3732513382400,3638550874112,-3604389324800,935352436832,1991260043168,-2926612480000,-548325310368,0,79346872462,3604389324800,53450586112,79264789632,-1186982070296,0,115838297344,0,13727947002⟩ 95897486586 12346219193 ⟨by decide,by decide,by decide,G128Jet73psidx165a0n0P1⟩
          norm_num[Line53.total,Line53.offset] at have73
          linarith only[fit65.gap,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.dn,b.un,band.xx,mn,p2,dt0,i2,p1,cut,i0,cc73,f73,w73,have73,cap73]
         ·have have73:=pay73 ⟨40109760000,37345379200,-38132419200,8121678212,22840241788,-30961920000,-5072569980,0,27449541882,38132419200,565477248,7321790400,-13724770941,0,1086136200,0,44544581⟩ 1134508752 0 ⟨by decide,by decide,by decide,G128Jet73psizx149a0n0L⟩
          norm_num[Line53.total,Line53.offset] at have73
          linarith only[ri,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.dn,b.un,band.cc,fee,mn,dt0,mfee,qp0,i1,i2,fit65.den,mv.ht,unitFail72,have73,cap73]
        ·obtain ⟨mj73,amount73,⟨cap73,_⟩,pay73⟩:=j72
         cases mj73 <;> simp only[JFee72] at cap73
         ·have have73:=pay73 ⟨256007009280000,245693070751744,-243386312857600,55112996127376,142506449632624,-197619445760000,-38829730872944,0,5794120758855,243386312857600,3609249695744,5352353241984,-78310390724027,65793279985422,7700053156653,0,1686254028921⟩ 4648670631473 1110467012072 ⟨by decide,by decide,by decide,G128Jet73psiex165a0n0C1⟩
          norm_num[Line53.total,Line53.offset] at have73
          linarith only[ri,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.dn,b.un,mn,dt0,fit65.den,mv.ht,cc73,f73,w73,freshOffer73x27,yu73,ju73,have73,cap73]
         ·have have73:=pay73 ⟨3732513382400,3638550874112,-3604389324800,935352436832,1991260043168,-2926612480000,-548325310368,0,79346872462,3604389324800,53450586112,79264789632,-1186982070296,0,115838297344,0,13727947002⟩ 95897486586 12346219193 ⟨by decide,by decide,by decide,G128Jet73psidx165a0n0P1⟩
          norm_num[Line53.total,Line53.offset] at have73
          linarith only[fit65.gap,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.dn,b.un,band.xx,mn,p2,dt0,i2,p1,cut,i0,cc73,f73,w73,have73,cap73]
         ·have have73:=pay73 ⟨40109760000,37345379200,-38132419200,8121678212,22840241788,-30961920000,-5072569980,0,27449541882,38132419200,565477248,7321790400,-13724770941,0,1086136200,0,44544581⟩ 1134508752 0 ⟨by decide,by decide,by decide,G128Jet73psizx149a0n0L⟩
          norm_num[Line53.total,Line53.offset] at have73
          linarith only[ri,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.dn,b.un,band.cc,fee,mn,dt0,mfee,qp0,i1,i2,fit65.den,mv.ht,unitFail72,have73,cap73]
        ·linarith only[fit65.gap,ri,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.dn,b.un,band.cc,band.xx,fee,mn,p2,dt0,qp0,gainU72x0,w73,yu73,ju73]
        ·linarith only[fit65.gap,ri,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.dn,b.un,band.xx,mn,p2,dt0,qp0,gainU72x0,cc73,f73,w73,yu73,ju73]
        ·linarith only[fit65.gap,ri,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.dn,b.un,band.cc,band.xx,p2,dt0,qp0,gainU72x0,f73,w73,yu73,ju73,xu73]
        ·linarith only[ri,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.dn,b.un,band.cc,mn,dt0,qp0,i1,gainU72x0,b.n3,unitFail72,f73,w73,ju73]
        ·linarith only[yu73,i1]
      ·have gainU72x1:=duo ⟨9604580669,9789476684,-9507014544,2132809977,5586488669,-7719298246,-1540188945,0,210620035,9507017664,140350882,50000000200,-3029866705,10,300356677,0,53538136⟩ 224432829 ⟨by decide,by decide,by decide,by exact unitG128x130p2⟩
       dsimp only [Line53.total,Line53.offset] at gainU72x1;rw[if_neg (by decide)] at gainU72x1;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at gainU72x1
       by_cases unitFail72:342316128000 - 1100000*x 1 - 20000*back - 1433000*x 4 - 1403000*x 5+1346750*x 6≤0
       ·exact .inl unitFail72
       right
       refine ⟨?_,?_,?_⟩
       ·linarith only[crs3,ri,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.op1,b.dn,b.un,band.cc,band.xx,fee,p2,dt0,mfee,qp0,i0,i2,unitFail72]
       ·have w73:=gain73.1.2
        change 2*w2+10*↑(128:ℤ)≤28*((x 18-x 19)/2)+5*(x 15-2*x 19-4*((x 18-x 19)/2))+2*max 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) at w73
        rw[max_eq_right cut] at w73
        norm_num at w73
        have freshOffer73x26:=duo ⟨1789390868,1849378115,-1737634197,376005476,1059449653,-1435439129,-280149330,0,40367016,1552814539,26115201,38066788,-571470244,100,55429383,0,29017543⟩ 14766804 ⟨by decide,by decide,by decide,cLocalG128At128x65_6⟩
        dsimp only [Line53.total,Line53.offset] at freshOffer73x26;rw[if_neg (by decide)] at freshOffer73x26;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at freshOffer73x26
        have freshOffer73x30:=duo ⟨30000003000,30000003000,-29999997000,-256604532,23057878263,-22801257731,-1749606118,0,764114086,30000005000,1065413707,9523362100,-12535531712,100,1239604908,0,316964135⟩ 787406811 ⟨by decide,by decide,by decide,by exact pay71PriceProofG12863x149⟩
        dsimp only [Line53.total,Line53.offset] at freshOffer73x30;rw[if_neg (by decide)] at freshOffer73x30;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at freshOffer73x30
        rcases band.price128 rfl with extra73_0a0|⟨extra73_0a1c0,extra73_0a1c1,extra73_0a1c2⟩|⟨extra73_0a2c0,extra73_0a2c1,extra73_0a2c2⟩|⟨extra73_0a3c0,extra73_0a3c1,extra73_0a3c2⟩|⟨extra73_0a4c0,extra73_0a4c1,extra73_0a4c2⟩|⟨extra73_0a5c0,extra73_0a5c1,extra73_0a5c2⟩|⟨extra73_0a6c0,extra73_0a6c1,extra73_0a6c2,extra73_0a6c3⟩|⟨extra73_0a7c0,extra73_0a7c1,extra73_0a7c2⟩|extra73_0a8;linarith only[i0,extra73_0a0];linarith only[i0,extra73_0a1c0];linarith only[i0,extra73_0a2c0];linarith only[i0,extra73_0a3c0];linarith only[i0,extra73_0a4c0];linarith only[i0,extra73_0a5c0];linarith only[i0,extra73_0a6c0];linarith only[fit65.gap,ri,b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.dn,band.cc,fee,du0,i2,mv.ht,b.n3,band.mn,dt0,gainU72x1,w73,freshOffer73x30,extra73_0a7c1];linarith only[ri,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.dn,b.tn,band.cc,fee,du0,i2,qp2,qp3,qp4,w73,freshOffer73x26,extra73_0a8]
       ·have w73:=gain73.1.2
        change 2*w2+10*↑(128:ℤ)≤28*((x 18-x 19)/2)+5*(x 15-2*x 19-4*((x 18-x 19)/2))+2*max 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) at w73
        rw[max_eq_right cut] at w73
        norm_num at w73
        have freshOffer73x29:=duo ⟨350131330,253564521,-352134858,70591221,218417656,-288992878,-53697212,0,8081208,352142858,5874501,11771313,-118499842,100,11745114,0,5755792⟩ 3287209 ⟨by decide,by decide,by decide,by exact cashG128x68pbb416f52ec⟩
        dsimp only [Line53.total,Line53.offset] at freshOffer73x29;rw[if_neg (by decide)] at freshOffer73x29;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at freshOffer73x29
        have freshOffer73x30:=duo ⟨30000003000,30000003000,-29999997000,-256604532,23057878263,-22801257731,-1749606118,0,764114086,30000005000,1065413707,9523362100,-12535531712,100,1239604908,0,316964135⟩ 787406811 ⟨by decide,by decide,by decide,by exact pay71PriceProofG12863x149⟩
        dsimp only [Line53.total,Line53.offset] at freshOffer73x30;rw[if_neg (by decide)] at freshOffer73x30;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at freshOffer73x30
        rcases band.price128 rfl with extra73_0a0|⟨extra73_0a1c0,extra73_0a1c1,extra73_0a1c2⟩|⟨extra73_0a2c0,extra73_0a2c1,extra73_0a2c2⟩|⟨extra73_0a3c0,extra73_0a3c1,extra73_0a3c2⟩|⟨extra73_0a4c0,extra73_0a4c1,extra73_0a4c2⟩|⟨extra73_0a5c0,extra73_0a5c1,extra73_0a5c2⟩|⟨extra73_0a6c0,extra73_0a6c1,extra73_0a6c2,extra73_0a6c3⟩|⟨extra73_0a7c0,extra73_0a7c1,extra73_0a7c2⟩|extra73_0a8;linarith only[i0,extra73_0a0];linarith only[i0,extra73_0a1c0];linarith only[i0,extra73_0a2c0];linarith only[i0,extra73_0a3c0];linarith only[i0,extra73_0a4c0];linarith only[i0,extra73_0a5c0];linarith only[i0,extra73_0a6c0];linarith only[fit65.gap,ri,b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.dn,band.cc,band.xx,fee,p2,dt0,du0,i0,i2,gainU72x1,w73,freshOffer73x29,freshOffer73x30,extra73_0a7c1];linarith only[fit65.gap,ri,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.dn,band.cc,band.xx,fee,p2,dt0,du0,i2,qp2,qp3,qp4,w73,extra73_0a8]
      ·have gainU72x0:=duo ⟨9789476684,9789476684,-9507014544,2167802950,5551495696,-7719298246,-1479741330,0,134337364,120,140350882,50000000200,-3033658513,10,299044001,0,42458810⟩ 242558904 ⟨by decide,by decide,by decide,by exact unitG128x132p2⟩
       dsimp only [Line53.total,Line53.offset] at gainU72x0;rw[if_neg (by decide)] at gainU72x0;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at gainU72x0
       by_cases unitFail72:342316128000 - 1100000*x 1 - 20000*back - 1433000*x 4 - 1403000*x 5+1346750*x 6≤0
       ·exact .inl unitFail72
       right
       refine ⟨?_,?_,?_⟩
       ·linarith only[crs3,ri,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,band.cc,band.xx,fee,mn,fine,p2,db0,dt0,du0,mfee,qp3,i0,unitFail72]
       ·have f73:=gain73.1.1
        rw[max_eq_right cut] at f73
        norm_num at f73
        have w73:=gain73.1.2
        change 2*w2+10*↑(128:ℤ)≤28*((x 18-x 19)/2)+5*(x 15-2*x 19-4*((x 18-x 19)/2))+2*max 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) at w73
        rw[max_eq_right cut] at w73
        norm_num at w73
        have cc73:=band.cutAll73 (by decide)
        norm_num at cc73
        have freshOffer73x20:=duo ⟨9604580669,9789476684,-9507014544,2132809977,5586488669,-7719298246,-1540188945,0,210620035,9507017664,140350882,50000000200,-3029866705,10,300356677,0,53538136⟩ 224432829 ⟨by decide,by decide,by decide,by exact unitG128x130p2⟩
        dsimp only [Line53.total,Line53.offset] at freshOffer73x20;rw[if_neg (by decide)] at freshOffer73x20;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at freshOffer73x20
        have freshOffer73x26:=duo ⟨1789390868,1849378115,-1737634197,376005476,1059449653,-1435439129,-280149330,0,40367016,1552814539,26115201,38066788,-571470244,100,55429383,0,29017543⟩ 14766804 ⟨by decide,by decide,by decide,cLocalG128At128x65_6⟩
        dsimp only [Line53.total,Line53.offset] at freshOffer73x26;rw[if_neg (by decide)] at freshOffer73x26;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at freshOffer73x26
        rcases (band.envelope128 rfl).2.2 with extra73_0a0|extra73_0a1|extra73_0a2;linarith only[i0,extra73_0a0];linarith only[ri,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.dn,mn,dt0,du0,i0,qp0,qp2,cc73,f73,w73,freshOffer73x20,extra73_0a1];linarith only[ri,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.dn,mn,fine,dt0,du0,qp3,qp4,cc73,f73,w73,freshOffer73x26,extra73_0a2]
       ·have f73:=gain73.1.1
        rw[max_eq_right cut] at f73
        norm_num at f73
        have w73:=gain73.1.2
        change 2*w2+10*↑(128:ℤ)≤28*((x 18-x 19)/2)+5*(x 15-2*x 19-4*((x 18-x 19)/2))+2*max 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) at w73
        rw[max_eq_right cut] at w73
        norm_num at w73
        have freshOffer73x20:=duo ⟨9604580669,9789476684,-9507014544,2132809977,5586488669,-7719298246,-1540188945,0,210620035,9507017664,140350882,50000000200,-3029866705,10,300356677,0,53538136⟩ 224432829 ⟨by decide,by decide,by decide,by exact unitG128x130p2⟩
        dsimp only [Line53.total,Line53.offset] at freshOffer73x20;rw[if_neg (by decide)] at freshOffer73x20;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at freshOffer73x20
        rcases (band.envelope128 rfl).2.2 with extra73_0a0|extra73_0a1|extra73_0a2;linarith only[i0,extra73_0a0];linarith only[fit65.gap,ri,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.dn,band.cc,band.xx,mn,p2,dt0,du0,i0,qp0,f73,w73,freshOffer73x20,extra73_0a1];linarith only[fit65.gap,ri,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.dn,band.cc,band.xx,mn,fine,p2,dt0,du0,qp3,gainU72x0,f73,w73,extra73_0a2]
    | aux =>
      simp only[MixFee62] at mfee
      have qp0:=duo ⟨357945516,250958409,-349669381,113748945,173231113,-286964057,-16909369,0,43125070,349677381,5837613,14469952,-154311517,25242349,11779058,10471212,1409114⟩ 4207041 ⟨by decide,by decide,by decide,cashG128x68p4d70966041⟩
      dsimp only [Line53.total,Line53.offset] at qp0;rw[if_neg (by decide)] at qp0;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at qp0
      have qp1:=duo ⟨17622263,17622163,-16742173,5740345,8092704,-13832449,-868583,0,2541255,50,251664,2041680,-7252480,1416800,474874,386549,72382⟩ 236130 ⟨by decide,by decide,by decide,mixG128_aux_0_63⟩
      dsimp only [Line53.total,Line53.offset] at qp1;rw[if_neg (by decide)] at qp1;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at qp1
      have qp2:=duo ⟨17811183,17760771,-16682566,5538097,8245902,-13783400,-762262,0,3049343,16682716,250772,2338209,-7434229,1629202,466001,308541,63522⟩ 271530 ⟨by decide,by decide,by decide,mixG128_aux_1_63⟩
      dsimp only [Line53.total,Line53.offset] at qp2;rw[if_neg (by decide)] at qp2;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at qp2
      left
      rcases band.p128 rfl with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2,i3⟩|i0;linarith only[fit65.gap,ri,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.dn,b.tn,band.cc,fee,p2,du0,mfee,qp0,qp2,i0,i1,i3,i4];linarith only[fit65.gap,ri,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.dn,b.un,band.xx,fee,p2,dt0,mfee,qp0,qp2,i0,i1,i3];linarith only[fit65.gap,ri,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,band.cc,band.xx,fee,mn,p2,db0,dt0,du0,mfee,qp0,qp2,i0,i1];linarith only[fit65.gap,ri,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,band.cc,band.xx,fee,mn,p2,db0,dt0,du0,mfee,qp0,qp2,i1,i2];linarith only[fit65.gap,ri,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.dn,band.cc,band.xx,fee,p2,dt0,du0,mfee,qp0,qp1,qp2,i2];linarith only[crs3,ri,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.un,band.cc,band.xx,fee,mn,fine,p2,db0,dt0,mfee,qp0,qp1,i0]
    | skip =>
      simp only[MixFee62] at mfee
      have qp0:=duo ⟨18490982,17534051,-16468080,3636100,9971401,-13606901,-4108910,0,1096271,50,247563,2127729,-3905088,20,34415,366767,296353⟩ 0 ⟨by decide,by decide,by decide,mixG128_skip_0_63⟩
      dsimp only [Line53.total,Line53.offset] at qp0;rw[if_neg (by decide)] at qp0;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at qp0
      have qp1:=duo ⟨1802593089,1768905007,-1743951436,363839649,1008932842,-1372765471,-437178894,0,136399384,1743981446,24975330,164492572,-380967774,10000,228835,40767809,28639667⟩ 0 ⟨by decide,by decide,by decide,cLocalG128At128x65_2⟩
      dsimp only [Line53.total,Line53.offset] at qp1;rw[if_neg (by decide)] at qp1;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at qp1
      have qp2:=duo ⟨10000003000,3000,-9999997000,1196261098,7112256204,-8308501302,-2186744297,0,731049730,3280605709,246275695,599480154,-2827338280,100,70067017,238762956,203509702⟩ 0 ⟨by decide,by decide,by decide,exPayG128Skip⟩
      dsimp only [Line53.total,Line53.offset] at qp2;rw[if_neg (by decide)] at qp2;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at qp2
      have f73:=gain73.1.1
      rw[max_eq_right cut] at f73
      norm_num at f73
      have cc73:=band.cutAll73 (by decide)
      norm_num at cc73
      left
      rcases band.p128 rfl with ⟨extra73_0a0c0,extra73_0a0c1,extra73_0a0c2,extra73_0a0c3,extra73_0a0c4⟩|⟨extra73_0a1c0,extra73_0a1c1,extra73_0a1c2,extra73_0a1c3⟩|⟨extra73_0a2c0,extra73_0a2c1⟩|⟨extra73_0a3c0,extra73_0a3c1,extra73_0a3c2⟩|⟨extra73_0a4c0,extra73_0a4c1,extra73_0a4c2,extra73_0a4c3⟩|extra73_0a5;linarith only[b.tn,fit65.gap,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.dn,band.cap,band.xx,mn,p2,du0,qp2,b.n3,qp1,cc73,f73,extra73_0a0c0];linarith only[b.tn,fit65.gap,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.dn,band.cap,band.xx,mn,p2,du0,qp2,b.n3,qp1,cc73,f73,extra73_0a1c0];linarith only[b.tn,fit65.gap,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.dn,band.cap,band.xx,mn,p2,du0,qp2,b.n3,qp1,cc73,f73,extra73_0a2c0];linarith only[b.tn,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.dn,band.xx,mn,p2,du0,qp2,crs3,b.n3,qp1,cc73,f73,extra73_0a3c1,extra73_0a3c2];linarith only[b.tn,fit65.gap,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.dn,band.cap,band.cc,band.xx,p2,du0,qp2,b.n3,qp1,f73,extra73_0a4c2];linarith only[b.tn,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,b.dn,band.xx,mn,fine,p2,du0,qp2,crs3,b.n3,qp0,cc73,f73,extra73_0a5]
  intro j l g jn jt jo ln lm gn gm failureB
  have failure:-341516128000+1100000*x 1+20000*back+3863250*x 4+1413000*x 5-1336750*x 6-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j-8100000*l+12000000*g≤0:=by linarith only[failureB,boost0]
  refine ⟨?_,?_⟩
  ·refine Classical.byContradiction ?_
   intro avoidG128x73
   have blocks73:=avoidG128x73
   push Not at blocks73
   obtain ⟨deny73_0,deny73_1,deny73_2,deny73_3,deny73_4,deny73_5,deny73_6,deny73_7⟩:=blocks73
   apply avoidG128x73
   cases sel with
   | psi =>
     simp only[MixFee62] at mfee
     rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
     ·rw[max_eq_left cut] at fee mfee
      have mixploc6:=duo ⟨1789390868,1849378115,-1737634197,376005476,1059449653,-1435439129,-280149330,0,40367016,1552814539,26115201,38066788,-571470244,100,55429383,0,29017543⟩ 14766804 ⟨by decide,by decide,by decide,cLocalG128At128x65_6⟩
      dsimp only [Line53.total,Line53.offset] at mixploc6;rw[if_neg (by decide)] at mixploc6;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at mixploc6
      have mixploc9:=duo ⟨1834375331,1834375331,-1723441011,374817038,1048958641,-1423759679,-269648316,0,28788253,5000,25902847,94901139,-565719207,100,54622078,0,27456196⟩ 16688521 ⟨by decide,by decide,by decide,cLocalG128At128x65_9⟩
      dsimp only [Line53.total,Line53.offset] at mixploc9;rw[if_neg (by decide)] at mixploc9;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at mixploc9
      rcases band.p128 rfl with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2,i3⟩|i0
      ·have ct125a0:=duo ⟨1547043801,1011242464,-1607962113,298077543,1013650407,-1311711949,-233512471,0,36738612,1607970113,29294073,56496521,-550744685,711601379,54738284,0,25679665⟩ 16780094 ⟨by decide,by decide,by decide,by exact exPayG128at118⟩
       dsimp only [Line53.total,Line53.offset] at ct125a0;rw[if_neg (by decide)] at ct125a0;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at ct125a0
       exfalso
       have freshOffer73x30:=duo ⟨30000003000,30000003000,-29999997000,-256604532,23057878263,-22801257731,-1749606118,0,764114086,30000005000,1065413707,9523362100,-12535531712,100,1239604908,0,316964135⟩ 787406811 ⟨by decide,by decide,by decide,by exact pay71PriceProofG12863x149⟩
       dsimp only [Line53.total,Line53.offset] at freshOffer73x30;rw[if_neg (by decide)] at freshOffer73x30;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at freshOffer73x30
       linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p15,b.p16,b.op1,b.sn,b.ha,b.r0,mv.core.plain53.r0,u0,fee,p2,jn,lm,gn,gm,failure,mfee,i0,i1,i2,i3,i4,ct125a0,freshOffer73x30,deny73_4]
      ·have ct128a0:=duo ⟨1547043801,1011242464,-1607962113,298077543,1013650407,-1311711949,-233512471,0,36738612,1607970113,29294073,56496521,-550744685,711601379,54738284,0,25679665⟩ 16780094 ⟨by decide,by decide,by decide,by exact exPayG128at118⟩
       dsimp only [Line53.total,Line53.offset] at ct128a0;rw[if_neg (by decide)] at ct128a0;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at ct128a0
       have extra72a158x0:=duo ⟨24503415733,24503415733,-25898690696,4659179849,16470337116,-21129500965,-3799717669,0,652691346,30000005000,470939377,698386948,-8852753512,100,857763321,0,414670233⟩ 281612355 ⟨by decide,by decide,by decide,by exact pay72PriceProofG12863x158⟩
       dsimp only [Line53.total,Line53.offset] at extra72a158x0;rw[if_neg (by decide)] at extra72a158x0;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at extra72a158x0
       right;right;right;left
       exfalso
       have freshOffer73x30:=duo ⟨30000003000,30000003000,-29999997000,-256604532,23057878263,-22801257731,-1749606118,0,764114086,30000005000,1065413707,9523362100,-12535531712,100,1239604908,0,316964135⟩ 787406811 ⟨by decide,by decide,by decide,by exact pay71PriceProofG12863x149⟩
       dsimp only [Line53.total,Line53.offset] at freshOffer73x30;rw[if_neg (by decide)] at freshOffer73x30;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at freshOffer73x30
       linarith only[u0,b.p9,b.p15,b.p16,b.dn,b.sn,b.r0,b.r3,b.r4,b.r6,fee,jn,lm,gn,failure,mfee,i0,i1,i2,i3,ct128a0,extra72a158x0,fit65.gap,mv.si,b.n0,band.xx,p2,freshOffer73x30,deny73_4]
      ·have ct131a0:=duo ⟨1547043801,1011242464,-1607962113,298077543,1013650407,-1311711949,-233512471,0,36738612,1607970113,29294073,56496521,-550744685,711601379,54738284,0,25679665⟩ 16780094 ⟨by decide,by decide,by decide,by exact exPayG128at118⟩
       dsimp only [Line53.total,Line53.offset] at ct131a0;rw[if_neg (by decide)] at ct131a0;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at ct131a0
       have extra72a161x0:=duo ⟨24503415733,24503415733,-25898690696,4659179849,16470337116,-21129500965,-3799717669,0,652691346,30000005000,470939377,698386948,-8852753512,100,857763321,0,414670233⟩ 281612355 ⟨by decide,by decide,by decide,by exact pay72PriceProofG12863x158⟩
       dsimp only [Line53.total,Line53.offset] at extra72a161x0;rw[if_neg (by decide)] at extra72a161x0;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at extra72a161x0
       have extra72a161x1:=duo ⟨25037099071,3000,-29999997000,4483480467,17221138210,-21704602677,-3651019766,0,544725284,30000005000,599030425,873060253,-9348075716,8197469427,967888010,0,0⟩ 912754946 ⟨by decide,by decide,by decide,by exact pay72PriceProofG12863x311⟩
       dsimp only [Line53.total,Line53.offset] at extra72a161x1;rw[if_neg (by decide)] at extra72a161x1;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at extra72a161x1
       right;right;right;left
       exfalso
       have freshOffer73x30:=duo ⟨30000003000,30000003000,-29999997000,-256604532,23057878263,-22801257731,-1749606118,0,764114086,30000005000,1065413707,9523362100,-12535531712,100,1239604908,0,316964135⟩ 787406811 ⟨by decide,by decide,by decide,by exact pay71PriceProofG12863x149⟩
       dsimp only [Line53.total,Line53.offset] at freshOffer73x30;rw[if_neg (by decide)] at freshOffer73x30;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at freshOffer73x30
       linarith only[u0,b.n3,b.p9,b.p15,b.p16,b.dn,b.tn,b.r0,b.r3,b.r4,b.r6,band.cc,fee,jn,lm,gn,failure,mfee,i0,i1,ct131a0,band.mn,extra72a161x0,extra72a161x1,freshOffer73x30,deny73_4]
      ·have sale690:=duo ⟨350131330,253564521,-352134858,70591221,218417656,-288992878,-53697212,0,8081208,352142858,5874501,11771313,-118499842,100,11745114,0,5755792⟩ 3287209 ⟨by decide,by decide,by decide,by exact cashG128x68pbb416f52ec⟩
       dsimp only [Line53.total,Line53.offset] at sale690;rw[if_neg (by decide)] at sale690;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at sale690
       have extra71x0:=duo ⟨30000003000,30000003000,-29999997000,-256604532,23057878263,-22801257731,-1749606118,0,764114086,30000005000,1065413707,9523362100,-12535531712,100,1239604908,0,316964135⟩ 787406811 ⟨by decide,by decide,by decide,by exact pay71PriceProofG12863x149⟩
       dsimp only [Line53.total,Line53.offset] at extra71x0;rw[if_neg (by decide)] at extra71x0;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at extra71x0
       right;right;right;right;left
       exfalso
       have f73:=gain73.1.1
       rw[max_eq_left cut] at f73
       norm_num at f73
       have w73:=gain73.1.2
       change 2*w2+10*↑(128:ℤ)≤28*((x 18-x 19)/2)+5*(x 15-2*x 19-4*((x 18-x 19)/2))+2*max 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) at w73
       rw[max_eq_left cut] at w73
       norm_num at w73
       have cc73:=band.cutAll73 (by decide)
       norm_num at cc73
       have payG128Solo73x398a0n0:=prices ⟨303488856887373598110081999797379607785566208,303488856887373598110081999797379607785566208,-332994717973646031259673305333235958542496256,-14019345778968587444217415865550108300478104,180516704765791603074054068532168087571726232,-166497358986823015629836652666617979271248128,-14019345778968587444217415865550108300478104,0,33414598861862890066504135867614514935827532,349855210022944564488011194210868158975027712,8430246024649266614168944438816100216265728,12501671661553741967602809650744330434348608,-90455414318574207991056233351179523253837222,0,9088858995324990568400893223098608045661488,4021596139060876812319702542412646060424607,4670576657787957253388172536838572543324161⟩ ⟨by decide,by decide,by decide,G128Solo73x398a0n0⟩
       dsimp only [Line53.total,Line53.offset] at payG128Solo73x398a0n0;rw[if_neg (by decide)] at payG128Solo73x398a0n0;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at payG128Solo73x398a0n0
       have freshOffer73x25:=duo ⟨1547043801,1011242464,-1607962113,298077543,1013650407,-1311711949,-233512471,0,36738612,1607970113,29294073,56496521,-550744685,711601379,54738284,0,25679665⟩ 16780094 ⟨by decide,by decide,by decide,by exact exPayG128at118⟩
       dsimp only [Line53.total,Line53.offset] at freshOffer73x25;rw[if_neg (by decide)] at freshOffer73x25;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at freshOffer73x25
       have freshOffer73x27:=duo ⟨24503415733,24503415733,-25898690696,4659179849,16470337116,-21129500965,-3799717669,0,652691346,30000005000,470939377,698386948,-8852753512,100,857763321,0,414670233⟩ 281612355 ⟨by decide,by decide,by decide,by exact pay72PriceProofG12863x158⟩
       dsimp only [Line53.total,Line53.offset] at freshOffer73x27;rw[if_neg (by decide)] at freshOffer73x27;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at freshOffer73x27
       rcases (band.envelope128 rfl).2.1 with extra73_0a0|extra73_0a1|extra73_0a2|⟨extra73_0a3c0,extra73_0a3c1⟩;linarith only[b.tn,fit65.gap,u0,b.n0,b.p9,b.p10,b.p15,b.p16,b.r0,b.r3,b.r4,b.r6,band.xx,mn,p2,jn,gm,failure,mixploc6,i2,sale690,extra71x0,mv.un,cc73,f73,w73,deny73_4,extra73_0a0];linarith only[i1,extra73_0a1];linarith only[b.tn,fit65.gap,u0,b.n0,b.p9,b.p10,b.p15,b.p16,b.r0,b.r3,b.r4,b.r6,band.xx,mn,p2,jn,gm,failure,mixploc6,i2,sale690,extra71x0,mv.un,cc73,f73,w73,deny73_4,extra73_0a2];rcases extra73_0a3c1 with ⟨extra73_1a0c0,extra73_1a0c1⟩|⟨extra73_1a1c0,extra73_1a1c1⟩|⟨extra73_1a2c0,extra73_1a2c1⟩|⟨extra73_1a3c0,extra73_1a3c1⟩|⟨extra73_1a4c0,extra73_1a4c1⟩;linarith only[fit65.gap,u0,b.n0,b.p9,b.p10,b.p15,b.p16,b.r0,b.r3,b.r4,b.r6,band.cc,band.xx,p2,jn,lm,failure,i2,sale690,extra71x0,mv.un,f73,w73,freshOffer73x25,freshOffer73x27,deny73_4,extra73_0a3c0,extra73_1a0c0];linarith only[b.tn,u0,b.n0,b.p9,b.p10,b.p15,b.p16,b.r0,b.r3,b.r4,b.r6,band.cc,band.xx,jn,gm,failure,mixploc6,sale690,extra71x0,mv.un,f73,w73,deny73_4,payG128Solo73x398a0n0,extra73_0a3c0,extra73_1a1c0,extra73_1a1c1];linarith only[fit65.gap,u0,b.n0,b.p9,b.p10,b.p15,b.p16,b.r0,b.r3,b.r4,b.r6,band.cc,band.xx,p2,jn,lm,gm,failure,mixploc6,i2,sale690,extra71x0,mv.un,f73,w73,deny73_4,extra73_0a3c0,extra73_1a2c1];linarith only[b.tn,u0,b.n0,b.p9,b.p10,b.p15,b.p16,b.r0,b.r3,b.r4,b.r6,band.cc,band.xx,jn,gm,failure,mixploc6,sale690,extra71x0,mv.un,f73,w73,deny73_4,payG128Solo73x398a0n0,extra73_0a3c0,extra73_1a3c0,extra73_1a3c1];linarith only[fit65.gap,u0,b.n0,b.p9,b.p10,b.p15,b.p16,b.r0,b.r3,b.r4,b.r6,band.cc,band.xx,p2,jn,lm,gm,failure,i2,sale690,extra71x0,mv.un,f73,w73,freshOffer73x27,deny73_4,extra73_0a3c0,extra73_1a4c1]
      ·right;right;right;right;right;right
       have cg:=highBands128 band (by linarith only[i0]) (by linarith only[i1])
       exfalso
       have f73:=gain73.1.1
       rw[max_eq_left cut] at f73
       norm_num at f73
       have w73:=gain73.1.2
       change 2*w2+10*↑(128:ℤ)≤28*((x 18-x 19)/2)+5*(x 15-2*x 19-4*((x 18-x 19)/2))+2*max 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) at w73
       rw[max_eq_left cut] at w73
       norm_num at w73
       have cc73:=band.cutAll73 (by decide)
       norm_num at cc73
       have freshOffer73x26:=duo ⟨1789390868,1849378115,-1737634197,376005476,1059449653,-1435439129,-280149330,0,40367016,1552814539,26115201,38066788,-571470244,100,55429383,0,29017543⟩ 14766804 ⟨by decide,by decide,by decide,cLocalG128At128x65_6⟩
       dsimp only [Line53.total,Line53.offset] at freshOffer73x26;rw[if_neg (by decide)] at freshOffer73x26;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at freshOffer73x26
       have freshOffer73x29:=duo ⟨350131330,253564521,-352134858,70591221,218417656,-288992878,-53697212,0,8081208,352142858,5874501,11771313,-118499842,100,11745114,0,5755792⟩ 3287209 ⟨by decide,by decide,by decide,by exact cashG128x68pbb416f52ec⟩
       dsimp only [Line53.total,Line53.offset] at freshOffer73x29;rw[if_neg (by decide)] at freshOffer73x29;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at freshOffer73x29
       have freshOffer73x30:=duo ⟨30000003000,30000003000,-29999997000,-256604532,23057878263,-22801257731,-1749606118,0,764114086,30000005000,1065413707,9523362100,-12535531712,100,1239604908,0,316964135⟩ 787406811 ⟨by decide,by decide,by decide,by exact pay71PriceProofG12863x149⟩
       dsimp only [Line53.total,Line53.offset] at freshOffer73x30;rw[if_neg (by decide)] at freshOffer73x30;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at freshOffer73x30
       linarith only[b.tn,crs3,u0,b.n0,b.p8,b.p9,b.p15,b.r0,b.r3,band.xx,p2,jn,failure,deny73_4,mv.un,mv.sn,mv.si,b.p16,b.r6,band.mn,gm,cc73,freshOffer73x26,freshOffer73x29,freshOffer73x30,f73,w73,cg,i1]
      ·have aff68_0:=duo ⟨1634494341,1208885142,-1734954671,336017154,1038957533,-1374958687,-246754605,0,27748842,5000,27934555,40718399,-561942521,100,55504641,0,26109764⟩ 17490347 ⟨by decide,by decide,by decide,cashG128x68pba7eeb91ab⟩
       dsimp only [Line53.total,Line53.offset] at aff68_0;rw[if_neg (by decide)] at aff68_0;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at aff68_0
       have qp0:=duo ⟨350131330,253564521,-352134858,70591221,218417656,-288992878,-53697212,0,8081208,352142858,5874501,11771313,-118499842,100,11745114,0,5755792⟩ 3287209 ⟨by decide,by decide,by decide,cashG128x68pbb416f52ec⟩
       dsimp only [Line53.total,Line53.offset] at qp0;rw[if_neg (by decide)] at qp0;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at qp0
       have top70: x 15-2*x 19≤3840∨2*joint+1460≤x 15-2*x 19∨7936≤x 15-2*x 19:=by
        rcases band.strong128 rfl with h|⟨h,_,_⟩|⟨h,_,_⟩|⟨h,_,_⟩|⟨h,_,_⟩|⟨h,_,_⟩|⟨h,_,_⟩|⟨_,_,h|h⟩|h
        all_goals first | exact Or.inr (Or.inr h) | exact Or.inr (Or.inl h) | left;linarith only[h]
       rcases top70 with lo|v1|v0
       ·linarith only[lo,i0]
       ·have extra71x0:=duo ⟨30000003000,30000003000,-29999997000,-256604532,23057878263,-22801257731,-1749606118,0,764114086,30000005000,1065413707,9523362100,-12535531712,100,1239604908,0,316964135⟩ 787406811 ⟨by decide,by decide,by decide,by exact pay71PriceProofG12863x149⟩
        dsimp only [Line53.total,Line53.offset] at extra71x0;rw[if_neg (by decide)] at extra71x0;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at extra71x0
        right;right;right;right;left
        exfalso
        have f73:=gain73.1.1
        rw[max_eq_left cut] at f73
        norm_num at f73
        have w73:=gain73.1.2
        change 2*w2+10*↑(128:ℤ)≤28*((x 18-x 19)/2)+5*(x 15-2*x 19-4*((x 18-x 19)/2))+2*max 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) at w73
        rw[max_eq_left cut] at w73
        norm_num at w73
        have cc73:=band.cutAll73 (by decide)
        norm_num at cc73
        rcases band.middle128 rfl with extra73_0a0|extra73_0a1|⟨extra73_0a2c0,extra73_0a2c1⟩;linarith only[b.tn,u0,b.n0,b.p9,b.p10,b.p15,b.p16,b.dn,b.r0,b.r3,b.r4,b.r6,mn,jn,gm,failure,mixploc9,aff68_0,qp0,v1,extra71x0,cc73,f73,w73,deny73_4,extra73_0a0];linarith only[u0,b.n0,b.n3,b.p9,b.p10,b.p15,b.p16,b.r0,b.r3,b.r4,b.r6,mn,jn,lm,gm,failure,mixploc9,aff68_0,v1,extra71x0,mv.un,boost0,cc73,f73,w73,deny73_6,extra73_0a1];linarith only[b.tn,u0,b.n0,b.n3,b.p9,b.p10,b.p15,b.p16,b.r0,b.r3,b.r4,b.r6,mn,jn,gm,failure,mixploc9,aff68_0,qp0,extra71x0,mv.un,boost0,cc73,f73,w73,deny73_6,extra73_0a2c1]
       rcases (band.envelope128 rfl).2.2 with lo|newA|newA
       ·linarith only[lo,i0]
       ·have extra71x0:=duo ⟨30000003000,30000003000,-29999997000,-256604532,23057878263,-22801257731,-1749606118,0,764114086,30000005000,1065413707,9523362100,-12535531712,100,1239604908,0,316964135⟩ 787406811 ⟨by decide,by decide,by decide,by exact pay71PriceProofG12863x149⟩
        dsimp only [Line53.total,Line53.offset] at extra71x0;rw[if_neg (by decide)] at extra71x0;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at extra71x0
        right;right;right;right;left
        exfalso
        have f73:=gain73.1.1
        rw[max_eq_left cut] at f73
        norm_num at f73
        have w73:=gain73.1.2
        change 2*w2+10*↑(128:ℤ)≤28*((x 18-x 19)/2)+5*(x 15-2*x 19-4*((x 18-x 19)/2))+2*max 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) at w73
        rw[max_eq_left cut] at w73
        norm_num at w73
        have cc73:=band.cutAll73 (by decide)
        norm_num at cc73
        rcases band.middle128 rfl with extra73_0a0|extra73_0a1|⟨extra73_0a2c0,extra73_0a2c1⟩;linarith only[v0,extra73_0a0];linarith only[u0,b.n0,b.n3,b.p8,b.p9,b.p15,b.p16,b.r0,b.r3,b.r4,b.r6,mn,jn,lm,gm,failure,mixploc9,aff68_0,newA,extra71x0,mv.un,boost0,cc73,f73,w73,deny73_6,extra73_0a1];linarith only[u0,b.n0,b.n3,b.p8,b.p9,b.p15,b.p16,b.r0,b.r3,b.r4,b.r6,mn,jn,lm,gm,failure,mixploc9,aff68_0,v0,extra71x0,mv.un,boost0,cc73,f73,w73,deny73_6,extra73_0a2c1]
       ·have qfine128:=band.fine (by omega)
        right;right;right;left
        exfalso
        have f73:=gain73.1.1
        rw[max_eq_left cut] at f73
        norm_num at f73
        have w73:=gain73.1.2
        change 2*w2+10*↑(128:ℤ)≤28*((x 18-x 19)/2)+5*(x 15-2*x 19-4*((x 18-x 19)/2))+2*max 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) at w73
        rw[max_eq_left cut] at w73
        norm_num at w73
        have cc73:=band.cutAll73 (by decide)
        norm_num at cc73
        have freshOffer73x30:=duo ⟨30000003000,30000003000,-29999997000,-256604532,23057878263,-22801257731,-1749606118,0,764114086,30000005000,1065413707,9523362100,-12535531712,100,1239604908,0,316964135⟩ 787406811 ⟨by decide,by decide,by decide,by exact pay71PriceProofG12863x149⟩
        dsimp only [Line53.total,Line53.offset] at freshOffer73x30;rw[if_neg (by decide)] at freshOffer73x30;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at freshOffer73x30
        linarith only[u0,b.n0,b.p9,b.p15,b.p16,b.r0,b.r3,b.r4,b.r6,jn,lm,failure,mixploc9,aff68_0,newA,qfine128,mv.un,boost0,b.n3,b.p17,band.mn,gm,cc73,f73,w73,freshOffer73x30,deny73_6]
     ·rw[max_eq_right cut] at fee mfee
      have f73:=gain73.1.1
      rw[max_eq_right cut] at f73
      norm_num at f73
      have w73:=gain73.1.2
      change 2*w2+10*↑(128:ℤ)≤28*((x 18-x 19)/2)+5*(x 15-2*x 19-4*((x 18-x 19)/2))+2*max 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) at w73
      rw[max_eq_right cut] at w73
      norm_num at w73
      have cc73:=band.cutAll73 (by decide)
      norm_num at cc73
      exfalso
      obtain ⟨mj73,amount73,⟨cap73,_⟩,pay73⟩:=jB72
      cases mj73 <;> simp only[JFee72] at cap73
      ·by_cases young : x 15-2*x 19<2304
       ·rcases band.price128 rfl with lo73|⟨yu73,zu73,ju73⟩|⟨yu73,zu73,ju73⟩|⟨yu73,zu73,ju73⟩|⟨yu73,zu73,ju73⟩|⟨yu73,zu73,ju73⟩|⟨yu73,zu73,ju73,xu73⟩|⟨yu73,_⟩|yu73
        ·rcases band.p128 rfl with ⟨yu73,ju73,zu73,cu73,xu73⟩|⟨yu73,_,zu73,cu73⟩|⟨yu73,_⟩|⟨yu73,_⟩|⟨yu73,_⟩|yu73
         ·have apply73:=pay73 ⟨4745463180837683751070041816405760,4745463180837683751070041816405760,-9122924469753917789858383135416320,1089332683663153139037841445112736,3472129551213805755891350122595424,-4561462234876958894929191567708160,-784540449583377459161286176835680,0,3899710055687003787020698724944994,9122924469753917789858383135416320,107675235126176629608557944389632,-1343794550815214148365031972879872,-1949855027843501893510349362472497,0,188909740954206883744546630248871,0,30247748962775220388043024434183⟩ 105391865507518703626192470906371 72408782579146288320655199032785 ⟨by decide,by decide,by decide,G128Boost73psiex301a0n0LowY0J1⟩
          norm_num[Line53.total,Line53.offset] at apply73
          linarith only[b.tn,u0,b.n0,b.p9,b.p14,b.p15,b.dn,b.r3,b.r4,jn,lm,deny73_3,boostT,b.n1,b.n3,band.mn,failureB,deny73_6,deny73_7,cc73,f73,w73,ju73,apply73,cap73]
         ·have ju73:=(band.envelope128 rfl).1 yu73
          have apply73:=pay73 ⟨9490926361675367502140083632811520,9490926361675367502140083632811520,-18245848939507835579716766270832640,2178665367326306278075682890225472,6944259102427611511782700245190848,-9122924469753917789858383135416320,-1569080899166754918322572353671360,0,422560847888099814790037975212559,18245848939507835579716766270832640,215350470252353259217115888779264,-2687589101630428296730063945759744,-3899710055687003787020698724944994,0,377819481908413767489093260497742,0,60495497925550440776086048868366⟩ 210783731015037407252384941812742 144817565158292576641310398065570 ⟨by decide,by decide,by decide,G128Boost73psiex301a0n0LowY1J64⟩
          norm_num[Line53.total,Line53.offset] at apply73
          linarith only[b.tn,crs3,u0,b.n0,b.p9,b.p15,b.r3,b.r4,jn,lm,mv.un,mv.ht,b.n3,gm,failureB,deny73_6,deny73_7,cc73,f73,w73,yu73,zu73,ju73,apply73,cap73]
         all_goals linarith only[yu73,lo73]
        ·have apply73:=pay73 ⟨2043881110420335100783702201856,2043881110420335100783702201856,-3088720442715767921047566219776,467846895809766833321618557072,1496026356308900995096964677488,-1963873252118667828418583234560,-338880354599664975442304950896,0,78788799615716657570523714178,3088720442715767921047566219776,46340578803798744807465459712,-562423595298550046314491492608,-838109084775745742113622345134,0,81323512507669239404503888610,0,12383588996758333314973587958⟩ 47569321659641243915655473850 28986700954099080291727913993 ⟨by decide,by decide,by decide,G128Boost73psiex301a0n0Y4⟩
         norm_num[Line53.total,Line53.offset] at apply73
         linarith only[u0,b.p9,b.p15,b.r3,b.r4,jn,lm,gn,deny73_4,mv.sn,mv.ha,boostT,b.n3,band.mn,failureB,deny73_6,deny73_7,cc73,f73,w73,yu73,ju73,apply73,cap73]
        ·have apply73:=pay73 ⟨2043881110420335100783702201856,2043881110420335100783702201856,-3088720442715767921047566219776,467846895809766833321618557072,1496026356308900995096964677488,-1963873252118667828418583234560,-338880354599664975442304950896,0,78788799615716657570523714178,3088720442715767921047566219776,46340578803798744807465459712,-562423595298550046314491492608,-838109084775745742113622345134,0,81323512507669239404503888610,0,12383588996758333314973587958⟩ 47569321659641243915655473850 28986700954099080291727913993 ⟨by decide,by decide,by decide,G128Boost73psiex301a0n0Y4⟩
         norm_num[Line53.total,Line53.offset] at apply73
         linarith only[b.tn,crs3,u0,b.n0,b.p9,b.p15,b.dn,b.r3,b.r4,jn,lm,mv.ht,b.n3,gm,failureB,deny73_6,deny73_7,cc73,f73,w73,yu73,zu73,ju73,apply73,cap73]
        ·have apply73:=pay73 ⟨2043881110420335100783702201856,2043881110420335100783702201856,-3088720442715767921047566219776,467846895809766833321618557072,1496026356308900995096964677488,-1963873252118667828418583234560,-338880354599664975442304950896,0,78788799615716657570523714178,3088720442715767921047566219776,46340578803798744807465459712,-562423595298550046314491492608,-838109084775745742113622345134,0,81323512507669239404503888610,0,12383588996758333314973587958⟩ 47569321659641243915655473850 28986700954099080291727913993 ⟨by decide,by decide,by decide,G128Boost73psiex301a0n0Y4⟩
         norm_num[Line53.total,Line53.offset] at apply73
         linarith only[b.tn,u0,b.n0,b.p8,b.p9,b.p15,b.r0,b.r3,b.r4,jn,lm,gn,deny73_3,mv.un,boostT,b.n3,band.mn,failureB,deny73_6,cc73,f73,w73,yu73,ju73,apply73,cap73]
        ·have apply73:=pay73 ⟨1290173027207943075722403840,1137892997610632250613064448,-1351794467453592209361897472,262599141181832026422463880,834449426992476306986611320,-1097048568174308333409075200,-185271217131086591843687032,0,41687208808440216347763773,1351794467453592209361897472,25972057219664760528957440,-127372949639641937976411136,-471870684096301566088839410,0,46908645941482680803581976,0,6281836846983189837055634⟩ 27472293741822078449754856 15716451564147415910620416 ⟨by decide,by decide,by decide,G128Boost73psiex301a0n0M1⟩
         norm_num[Line53.total,Line53.offset] at apply73
         linarith only[u0,b.n0,b.p8,b.p9,b.p15,b.r0,b.r3,b.r4,jn,failure,mv.un,boostT,b.n1,b.n3,gm,failureB,deny73_6,deny73_7,cc73,f73,w73,yu73,zu73,ju73,apply73,cap73]
        ·have apply73:=pay73 ⟨1290173027207943075722403840,1137892997610632250613064448,-1351794467453592209361897472,262599141181832026422463880,834449426992476306986611320,-1097048568174308333409075200,-185271217131086591843687032,0,41687208808440216347763773,1351794467453592209361897472,25972057219664760528957440,-127372949639641937976411136,-471870684096301566088839410,0,46908645941482680803581976,0,6281836846983189837055634⟩ 27472293741822078449754856 15716451564147415910620416 ⟨by decide,by decide,by decide,G128Boost73psiex301a0n0M1⟩
         norm_num[Line53.total,Line53.offset] at apply73
         linarith only[u0,b.n0,b.p8,b.p9,b.p15,b.r0,b.r3,b.r4,jn,lm,gn,failure,deny73_3,mv.un,boostT,b.n3,band.mn,failureB,deny73_6,cc73,f73,w73,yu73,ju73,apply73,cap73]
        ·have apply73:=pay73 ⟨1290173027207943075722403840,1137892997610632250613064448,-1351794467453592209361897472,262599141181832026422463880,834449426992476306986611320,-1097048568174308333409075200,-185271217131086591843687032,0,41687208808440216347763773,1351794467453592209361897472,25972057219664760528957440,-127372949639641937976411136,-471870684096301566088839410,0,46908645941482680803581976,0,6281836846983189837055634⟩ 27472293741822078449754856 15716451564147415910620416 ⟨by decide,by decide,by decide,G128Boost73psiex301a0n0M1⟩
         norm_num[Line53.total,Line53.offset] at apply73
         linarith only[u0,b.n0,b.p8,b.p9,b.p15,b.r0,b.r3,b.r4,band.cc,jn,failure,boostT,b.n1,b.n3,ln,gm,failureB,deny73_6,deny73_7,f73,w73,yu73,ju73,xu73,apply73,cap73]
        ·linarith only[yu73,young]
        ·linarith only[yu73,young]
       by_cases newA : 8448≤x 15-2*x 19
       ·have apply73:=pay73 ⟨460243698796677891797356032,401659211230596238787586048,-488169554507109085612280320,93889029897730847827130032,301719619306241613754181968,-395608649203972461581312000,-63306924998111206419882320,0,14419069405871779357761473,0,9557110079854927063654400,3025281013311888603137024,-170857105445011305902343058,0,16989184748563437097989398,0,1593790350071462440159182⟩ 11045360199313414284493034 5571023026058477460498656 ⟨by decide,by decide,by decide,G128Boost73psiex301a0n0A⟩
        norm_num[Line53.total,Line53.offset] at apply73
        linarith only[crs3,u0,ri,b.n0,b.p8,b.p9,b.p15,b.r0,b.r3,band.cc,band.xx,fine,p2,jn,failure,mfee,deny73_3,mv.un,mv.sn,mv.si,mv.ht,boostT,b.n3,band.mn,gm,deny73_6,f73,newA,apply73,cap73]
       rcases band.middle128 rfl with max73|low73|⟨low73,top73⟩
       ·have cg:=highBands128 band (le_of_not_gt young) (lt_of_not_ge newA)
        have apply73:=pay73 ⟨1290173027207943075722403840,1137892997610632250613064448,-1351794467453592209361897472,262599141181832026422463880,834449426992476306986611320,-1097048568174308333409075200,-185271217131086591843687032,0,41687208808440216347763773,1351794467453592209361897472,25972057219664760528957440,-127372949639641937976411136,-471870684096301566088839410,0,46908645941482680803581976,0,6281836846983189837055634⟩ 27472293741822078449754856 15716451564147415910620416 ⟨by decide,by decide,by decide,G128Boost73psiex301a0n0M1⟩
        norm_num[Line53.total,Line53.offset] at apply73
        linarith only[u0,b.p8,b.p9,b.p15,b.r0,b.r3,b.r4,jn,lm,mfee,mv.un,band.mn,gm,failureB,deny73_6,deny73_7,cc73,f73,cg,max73,apply73,cap73]
       ·have top73:5*joint≤2*(x 15-2*x 19)+400:=by
         rcases (band.envelope128 rfl).2.2 with a|a|a
         all_goals first | exact a | linarith only[a,low73] | linarith only[a,newA]
        have apply73:=pay73 ⟨460243698796677891797356032,401659211230596238787586048,-488169554507109085612280320,93889029897730847827130032,301719619306241613754181968,-395608649203972461581312000,-63306924998111206419882320,0,14419069405871779357761473,0,9557110079854927063654400,3025281013311888603137024,-170857105445011305902343058,0,16989184748563437097989398,0,1593790350071462440159182⟩ 11045360199313414284493034 5571023026058477460498656 ⟨by decide,by decide,by decide,G128Boost73psiex301a0n0A⟩
        norm_num[Line53.total,Line53.offset] at apply73
        linarith only[b.tn,crs3,u0,b.p8,b.p9,b.p15,b.dn,b.r0,b.r3,b.r4,band.cc,fee,jn,lm,gn,mfee,deny73_3,fit65.low,mv.ht,boostT,band.mn,failureB,deny73_6,low73,apply73,cap73]
       ·have apply73:=pay73 ⟨1290173027207943075722403840,1137892997610632250613064448,-1351794467453592209361897472,262599141181832026422463880,834449426992476306986611320,-1097048568174308333409075200,-185271217131086591843687032,0,41687208808440216347763773,1351794467453592209361897472,25972057219664760528957440,-127372949639641937976411136,-471870684096301566088839410,0,46908645941482680803581976,0,6281836846983189837055634⟩ 27472293741822078449754856 15716451564147415910620416 ⟨by decide,by decide,by decide,G128Boost73psiex301a0n0M1⟩
        norm_num[Line53.total,Line53.offset] at apply73
        linarith only[crs3,u0,ri,b.p8,b.p9,b.p15,b.r0,b.r3,b.r4,band.cc,band.xx,fee,fine,p2,jn,lm,gn,failure,deny73_3,mv.un,boostT,b.n3,band.mn,failureB,deny73_6,w73,top73,apply73,cap73]
      ·by_cases lo73 : x 15-2*x 19≤3840
       ·have w73:=gain73.1.2
        change 2*w2+10*↑(128:ℤ)≤28*((x 18-x 19)/2)+5*(x 15-2*x 19-4*((x 18-x 19)/2))+2*max 0 (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) at w73
        rw[max_eq_right cut] at w73
        norm_num at w73
        have cc73:=band.cutAll73 (by decide)
        norm_num at cc73
        have payG128Solo73x398a0n0:=prices ⟨303488856887373598110081999797379607785566208,303488856887373598110081999797379607785566208,-332994717973646031259673305333235958542496256,-14019345778968587444217415865550108300478104,180516704765791603074054068532168087571726232,-166497358986823015629836652666617979271248128,-14019345778968587444217415865550108300478104,0,33414598861862890066504135867614514935827532,349855210022944564488011194210868158975027712,8430246024649266614168944438816100216265728,12501671661553741967602809650744330434348608,-90455414318574207991056233351179523253837222,0,9088858995324990568400893223098608045661488,4021596139060876812319702542412646060424607,4670576657787957253388172536838572543324161⟩ ⟨by decide,by decide,by decide,G128Solo73x398a0n0⟩
        dsimp only [Line53.total,Line53.offset] at payG128Solo73x398a0n0;rw[if_neg (by decide)] at payG128Solo73x398a0n0;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at payG128Solo73x398a0n0
        have freshOffer73x28:=duo ⟨25037099071,3000,-29999997000,4483480467,17221138210,-21704602677,-3651019766,0,544725284,30000005000,599030425,873060253,-9348075716,8197469427,967888010,0,0⟩ 912754946 ⟨by decide,by decide,by decide,by exact pay72PriceProofG12863x311⟩
        dsimp only [Line53.total,Line53.offset] at freshOffer73x28;rw[if_neg (by decide)] at freshOffer73x28;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at freshOffer73x28
        have freshOffer73x30:=duo ⟨30000003000,30000003000,-29999997000,-256604532,23057878263,-22801257731,-1749606118,0,764114086,30000005000,1065413707,9523362100,-12535531712,100,1239604908,0,316964135⟩ 787406811 ⟨by decide,by decide,by decide,by exact pay71PriceProofG12863x149⟩
        dsimp only [Line53.total,Line53.offset] at freshOffer73x30;rw[if_neg (by decide)] at freshOffer73x30;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at freshOffer73x30
        have apply73:=pay73 ⟨257319011253087488,257319011253087488,-377127034153337600,68575634832811364,175014684848645276,-243590319681456640,-40306468573463580,0,6236055000412442,377127034153337600,5664054078596608,-67354108137590848,-105602190146982420,6825355986729767,10185319065043167,1467070342204794,0⟩ 10076617143365895 0 ⟨by decide,by decide,by decide,G128Psi73psidx301a0n0Y1⟩
        norm_num[Line53.total,Line53.offset] at apply73
        by_cases young : x 15-2*x 19<2304
        ·rcases band.price128 rfl with lowD73|⟨yu73,zu73,ju73⟩|⟨yu73,zu73,ju73⟩|⟨yu73,zu73,ju73⟩|⟨yu73,zu73,ju73⟩|⟨yu73,zu73,ju73⟩|⟨yu73,zu73,ju73,xu73⟩|⟨yu73,_⟩|yu73
         ·rcases band.p128 rfl with ⟨yu73,ju73,zu73,cu73,xu73⟩|⟨yu73,_,zu73,cu73⟩|⟨yu73,_⟩|⟨yu73,_⟩|⟨yu73,_⟩|yu73
          ·linarith only[b.tn,u0,b.n0,b.p9,b.p14,b.p15,b.r3,b.r4,band.cc,band.xx,jn,lm,gn,mv.sn,mv.ha,b.n3,band.mn,failureB,deny73_7,w73,ju73,apply73,cap73]
          ·have ju73:=(band.envelope128 rfl).1 yu73
           linarith only[b.tn,u0,b.n0,b.p9,b.p14,b.p15,b.dn,b.r3,b.r4,band.xx,jn,deny73_3,deny73_4,boostT,b.n1,b.n3,gm,failureB,deny73_7,cc73,w73,yu73,ju73,apply73,cap73]
          all_goals linarith only[yu73,lowD73]
         ·linarith only[b.tn,u0,ri,b.n0,b.p9,b.p15,b.dn,b.r3,b.r4,band.xx,fee,jn,deny73_3,deny73_4,boostT,b.n3,band.mn,gm,failureB,deny73_7,cc73,w73,payG128Solo73x398a0n0,zu73,ju73,apply73,cap73]
         ·linarith only[b.tn,u0,ri,b.p8,b.p9,b.p14,b.p15,b.dn,b.r0,b.r3,b.r4,band.cc,band.xx,jn,lm,gn,deny73_3,boostT,b.n3,failureB,deny73_6,w73,freshOffer73x28,yu73,ju73,apply73,cap73]
         ·linarith only[b.tn,u0,ri,b.n0,b.p8,b.p9,b.p14,b.p15,b.dn,b.r0,b.r3,b.r4,band.cc,band.xx,fee,jn,lm,deny73_3,boostT,b.n3,failureB,deny73_6,w73,freshOffer73x30,yu73,ju73,apply73,cap73]
         ·linarith only[b.tn,crs3,u0,ri,b.n0,b.p9,b.p14,b.p15,b.r3,b.r4,band.cc,band.xx,fee,p2,jn,failure,mv.ht,b.n3,ln,gm,failureB,deny73_6,deny73_7,w73,yu73,ju73,apply73,cap73]
         ·linarith only[b.tn,u0,ri,b.n0,b.p9,b.p14,b.p15,b.r3,b.r4,band.cc,band.xx,fee,jn,lm,failure,b.n3,gm,failureB,deny73_6,deny73_7,w73,freshOffer73x28,payG128Solo73x398a0n0,yu73,ju73,apply73,cap73]
         ·linarith only[b.tn,crs3,u0,b.n0,b.p9,b.p14,b.p15,b.r3,b.r4,band.cc,band.xx,jn,fit65.range,mv.sn,mv.ht,mv.ha,b.n3,gm,failureB,deny73_6,deny73_7,w73,yu73,ju73,apply73,cap73]
         ·linarith only[yu73,young]
         ·linarith only[yu73,young]
        have yml:2304≤x 15-2*x 19:=le_of_not_gt young
        have ym:x 15-2*x 19≤8448:=by linarith only[lo73]
        have ml73:=lo73
        have jl73:=highBands128 band yml (by linarith only[lo73])
        have cg:=jl73
        linarith only[b.tn,crs3,u0,b.n0,b.p8,b.p9,b.p14,b.p15,b.dn,b.r0,b.r3,b.r4,band.cc,band.xx,jn,lm,deny73_3,mv.ht,boostT,b.n3,failureB,deny73_6,w73,cg,ml73,apply73,cap73]
       by_cases newA : 8448≤x 15-2*x 19
       ·have apply73:=pay73 ⟨4380759006037805925190656,3725538405855895378951936,-4393844880418191679968768,1092831966709782497502136,2474708590331172504558664,-3567540557040955002060800,-546690805664305103535688,0,72733034972305213339531,0,83906193137450379509760,-586903131407931525861632,-1558885940592790902596528,108482316327304346280286,154997963412946725009458,23346259512036255381180,0⟩ 136672701416076275883922 24409549954218790555812 ⟨by decide,by decide,by decide,G128Boost73psidx301a0n0Floor⟩
        norm_num[Line53.total,Line53.offset] at apply73
        linarith only[b.tn,crs3,u0,ri,b.p8,b.p9,b.p14,b.p15,b.dn,b.r0,b.r3,band.cc,band.xx,fee,fine,p2,jn,lm,deny73_3,mv.sn,mv.si,boostT,b.n3,gm,failureB,deny73_6,w73,newA,apply73,cap73]
       rcases band.middle128 rfl with max73|low73|⟨low73,top73⟩
       ·have top73 : 2*joint+1460≤x 15-2*x 19:=by
         rcases band.price128 rfl with a|⟨a,_⟩|⟨a,_⟩|⟨a,_⟩|⟨a,_⟩|⟨a,_⟩|⟨a,_⟩|⟨_,_,a|a⟩|a
         all_goals first | exact a | linarith only[a,lo73] | linarith only[a,max73]
        have apply73:=pay73 ⟨290631746584563062160654508032,249465784567798023151261992192,-293972794298503648383920979968,68187208048181997219282672888,170512708890880909559808271112,-238699916939062906779090944000,-39017498956758899767110927112,0,6072325790927405406766949256,291440917090134506959959022592,5609758061115358066505011200,-39899836561663779142719078400,-103690414301963516090121347246,13794096100168256850427398226,10328590168319477066426411072,477653972436115512198369760,0⟩ 9754374739189724941777731778 1208421638119455818577101505 ⟨by decide,by decide,by decide,highB128d⟩
        norm_num[Line53.total,Line53.offset] at apply73
        linarith only[b.tn,crs3,u0,b.n0,b.p8,b.p9,b.p15,b.r0,b.r3,b.r4,band.cc,band.xx,jn,mv.un,mv.ht,b.n3,gm,failureB,deny73_6,deny73_7,w73,top73,apply73,cap73]
       ·have top73:5*joint≤2*(x 15-2*x 19)+400:=by
         rcases (band.envelope128 rfl).2.2 with a|a|a
         all_goals first | exact a | linarith only[a,low73] | linarith only[a,newA]
        have apply73:=pay73 ⟨290631746584563062160654508032,249465784567798023151261992192,-293972794298503648383920979968,68187208048181997219282672888,170512708890880909559808271112,-238699916939062906779090944000,-39017498956758899767110927112,0,6072325790927405406766949256,291440917090134506959959022592,5609758061115358066505011200,-39899836561663779142719078400,-103690414301963516090121347246,13794096100168256850427398226,10328590168319477066426411072,477653972436115512198369760,0⟩ 9754374739189724941777731778 1208421638119455818577101505 ⟨by decide,by decide,by decide,highB128d⟩
        norm_num[Line53.total,Line53.offset] at apply73
        linarith only[u0,b.p9,b.p15,b.r3,b.r4,band.cc,band.xx,jn,lm,mv.un,gm,failureB,deny73_6,deny73_7,w73,low73,top73,apply73,cap73]
       ·have apply73:=pay73 ⟨290631746584563062160654508032,249465784567798023151261992192,-293972794298503648383920979968,68187208048181997219282672888,170512708890880909559808271112,-238699916939062906779090944000,-39017498956758899767110927112,0,6072325790927405406766949256,291440917090134506959959022592,5609758061115358066505011200,-39899836561663779142719078400,-103690414301963516090121347246,13794096100168256850427398226,10328590168319477066426411072,477653972436115512198369760,0⟩ 9754374739189724941777731778 1208421638119455818577101505 ⟨by decide,by decide,by decide,highB128d⟩
        norm_num[Line53.total,Line53.offset] at apply73
        linarith only[u0,b.n0,b.p8,b.p9,b.p15,b.r0,b.r3,band.cc,band.xx,jn,failure,deny73_3,mv.un,mv.sn,mv.si,mv.ht,boostT,b.n3,b.op1,ln,gm,deny73_6,w73,top73,apply73,cap73]
      ·have apply73:=pay73 ⟨65139127259904,60180629249280,-70167762608896,12036975405080,44974684268520,-57011659673600,-12314768872680,0,3794333761590,84220738755840,1326638673920,-13604539541120,-22397936172735,0,1153437931395,834090361810,610790645565⟩ 1246320281475 0 ⟨by decide,by decide,by decide,wideB128z⟩
       norm_num[Line53.total,Line53.offset] at apply73
       linarith only[crs3,u0,b.n0,b.p8,b.p9,b.p15,b.dn,b.r0,b.r3,band.cc,band.xx,fine,jn,failure,mfee,deny73_3,deny73_4,fit65.low,mv.sn,mv.si,mv.ht,boostT,band.mn,band.cap,ln,gm,f73,apply73,cap73]
   | aux =>
     simp only[MixFee62] at mfee
     have mixp0:=duo ⟨17622263,17622163,-16742173,5740345,8092704,-13832449,-868583,0,2541255,50,251664,2041680,-7252480,1416800,474874,386549,72382⟩ 236130 ⟨by decide,by decide,by decide,mixG128_aux_0_63⟩
     dsimp only [Line53.total,Line53.offset] at mixp0;rw[if_neg (by decide)] at mixp0;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at mixp0
     have mixp1:=duo ⟨17811183,17760771,-16682566,5538097,8245902,-13783400,-762262,0,3049343,16682716,250772,2338209,-7434229,1629202,466001,308541,63522⟩ 271530 ⟨by decide,by decide,by decide,mixG128_aux_1_63⟩
     dsimp only [Line53.total,Line53.offset] at mixp1;rw[if_neg (by decide)] at mixp1;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at mixp1
     have qp1:=duo ⟨357945516,250958409,-349669381,113748945,173231113,-286964057,-16909369,0,43125070,349677381,5837613,14469952,-154311517,25242349,11779058,10471212,1409114⟩ 4207041 ⟨by decide,by decide,by decide,cashG128x68p4d70966041⟩
     dsimp only [Line53.total,Line53.offset] at qp1;rw[if_neg (by decide)] at qp1;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at qp1
     have qp2:=duo ⟨1597285302,994486403,-1592110262,514538408,784145191,-1298667599,-75606255,0,152005347,5000,29056903,65047813,-691298932,95941143,55231517,57940522,6300521⟩ 15990174 ⟨by decide,by decide,by decide,exPayG128at219⟩
     dsimp only [Line53.total,Line53.offset] at qp2;rw[if_neg (by decide)] at qp2;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at qp2
     rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
     ·rw[max_eq_left cut] at fee
      rcases band.p128 rfl with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2,i3⟩|i0
      ·have extra72a348x0:=duo ⟨30000003000,30000003000,-29999997000,2840075964,19753986191,-8033693843,2840067964,0,30000000000,30000005000,1129702808,10709880527,-17198993390,30000000100,1202760811,916439842,208656744⟩ 517381728 ⟨by decide,by decide,by decide,by exact pay72PriceProofG12863x348⟩
       dsimp only [Line53.total,Line53.offset] at extra72a348x0;rw[if_neg (by decide)] at extra72a348x0;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at extra72a348x0
       right;right;right;right;left
       linarith only[b.tn,fit65.gap,u0,b.n0,b.p9,b.p10,b.p15,b.p16,b.dn,b.r0,b.r3,b.r4,b.r6,band.cc,fee,p2,jn,lm,gm,failure,mfee,mixp1,qp1,i0,i1,i3,i4,extra72a348x0]
      ·have extra72a349x0:=duo ⟨30000003000,30000003000,-29999997000,2840075964,19753986191,-8033693843,2840067964,0,30000000000,30000005000,1129702808,10709880527,-17198993390,30000000100,1202760811,916439842,208656744⟩ 517381728 ⟨by decide,by decide,by decide,by exact pay72PriceProofG12863x348⟩
       dsimp only [Line53.total,Line53.offset] at extra72a349x0;rw[if_neg (by decide)] at extra72a349x0;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at extra72a349x0
       right;right;right;right;left
       linarith only[b.tn,fit65.gap,u0,b.n0,b.p8,b.p9,b.p10,b.p13,b.p15,b.p16,b.dn,b.r0,b.r3,b.r6,band.xx,fee,p2,jn,lm,gm,failure,mfee,mixp1,qp1,i0,i1,i3,band.mn,extra72a349x0]
      ·have extra72a350x0:=duo ⟨30000003000,30000003000,-29999997000,2840075964,19753986191,-8033693843,2840067964,0,30000000000,30000005000,1129702808,10709880527,-17198993390,30000000100,1202760811,916439842,208656744⟩ 517381728 ⟨by decide,by decide,by decide,by exact pay72PriceProofG12863x348⟩
       dsimp only [Line53.total,Line53.offset] at extra72a350x0;rw[if_neg (by decide)] at extra72a350x0;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at extra72a350x0
       right;right;right;right;left
       linarith only[b.tn,fit65.gap,u0,b.n0,b.p8,b.p9,b.p10,b.p15,b.p16,b.dn,b.r0,b.r3,b.r6,band.cc,band.xx,fee,mn,p2,jn,lm,gm,failure,mfee,mixp1,qp1,i0,i1,extra72a350x0]
      ·have extra72a352x0:=duo ⟨30000003000,30000003000,-29999997000,2840075964,19753986191,-8033693843,2840067964,0,30000000000,30000005000,1129702808,10709880527,-17198993390,30000000100,1202760811,916439842,208656744⟩ 517381728 ⟨by decide,by decide,by decide,by exact pay72PriceProofG12863x348⟩
       dsimp only [Line53.total,Line53.offset] at extra72a352x0;rw[if_neg (by decide)] at extra72a352x0;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at extra72a352x0
       have extra72a352x1:=duo ⟨30000003000,30000003000,-29999997000,3190796784,19386661036,-22577441820,3190788784,0,5398527700,5000,1128872591,2031975764,-17341589694,3085961213,1258625361,1000345077,176795138⟩ 514326852 ⟨by decide,by decide,by decide,by exact pay72PriceProofG12863x355⟩
       dsimp only [Line53.total,Line53.offset] at extra72a352x1;rw[if_neg (by decide)] at extra72a352x1;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at extra72a352x1
       right;right;right;right;left
       linarith only[fit65.gap,u0,b.p8,b.p9,b.p10,b.p15,b.p16,b.dn,b.tn,b.r0,b.r3,b.r6,band.cc,band.xx,fee,mn,p2,jn,lm,gm,failure,mfee,mixp1,qp1,i2,extra72a352x0,extra72a352x1]
      ·have extra72a354x0:=duo ⟨30000003000,30000003000,-29999997000,3190796784,19386661036,-22577441820,3190788784,0,5398527700,5000,1128872591,2031975764,-17341589694,3085961213,1258625361,1000345077,176795138⟩ 514326852 ⟨by decide,by decide,by decide,by exact pay72PriceProofG12863x355⟩
       dsimp only [Line53.total,Line53.offset] at extra72a354x0;rw[if_neg (by decide)] at extra72a354x0;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at extra72a354x0
       right;right;right;right;left
       linarith only[fit65.gap,u0,b.p8,b.p9,b.p10,b.p14,b.p15,b.p16,b.dn,b.tn,b.r0,b.r3,b.r6,band.cc,band.xx,fee,p2,jn,lm,gm,failure,mfee,mixp1,qp1,i0,i2,extra72a354x0]
      ·have qfine128:=band.fine (by omega)
       have extra72a355x0:=duo ⟨30000003000,30000003000,-29999997000,3190796784,19386661036,-22577441820,3190788784,0,5398527700,5000,1128872591,2031975764,-17341589694,3085961213,1258625361,1000345077,176795138⟩ 514326852 ⟨by decide,by decide,by decide,by exact pay72PriceProofG12863x355⟩
       dsimp only [Line53.total,Line53.offset] at extra72a355x0;rw[if_neg (by decide)] at extra72a355x0;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at extra72a355x0
       right;right;right;right;left
       linarith only[fit65.gap,u0,b.p9,b.p10,b.p14,b.p15,b.p16,b.dn,b.tn,b.r0,b.r3,b.r4,b.r6,band.cc,band.xx,fee,p2,jn,lm,gm,failure,mfee,mixp0,qp2,i0,qfine128,extra72a355x0]
     ·rw[max_eq_right cut] at fee
      rcases band.p128 rfl with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2,i3⟩|i0
      ·have extra72a358x0:=duo ⟨30000003000,30000003000,-29999997000,7532062924,16136714729,-15628380925,-211431789,0,30000000000,30000005000,796264247,4555926983,-14225039205,30000000100,1124331154,1526075462,17619354⟩ 332728001 ⟨by decide,by decide,by decide,by exact pay72PriceProofG12863x359⟩
       dsimp only [Line53.total,Line53.offset] at extra72a358x0;rw[if_neg (by decide)] at extra72a358x0;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at extra72a358x0
       by_contra! nope72
       obtain ⟨no0,no1,no2,no3,no4,no5,no6,no7⟩:=nope72
       linarith only[b.tn,crs3,u0,ri,b.n0,b.p9,b.p10,b.p15,b.dn,b.r3,b.r4,fee,mn,p2,jn,lm,gm,failure,mfee,qp1,i0,i1,i3,i4,extra72a358x0,no3,no4]
      ·have extra72a359x0:=duo ⟨30000003000,30000003000,-29999997000,7532062924,16136714729,-15628380925,-211431789,0,30000000000,30000005000,796264247,4555926983,-14225039205,30000000100,1124331154,1526075462,17619354⟩ 332728001 ⟨by decide,by decide,by decide,by exact pay72PriceProofG12863x359⟩
       dsimp only [Line53.total,Line53.offset] at extra72a359x0;rw[if_neg (by decide)] at extra72a359x0;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at extra72a359x0
       by_contra! nope72
       obtain ⟨no0,no1,no2,no3,no4,no5,no6,no7⟩:=nope72
       have f73:=gain73.1.1
       rw[max_eq_right cut] at f73
       norm_num at f73
       have w73:=gain73.1.2
       norm_num at w73
       have en73:=(band.envelope128 rfl).1 i0
       linarith only[crs3,u0,ri,b.n0,b.p8,b.p9,b.p10,b.p15,b.r0,b.r3,band.xx,p2,jn,lm,gm,failure,qp1,i0,i2,i3,extra72a359x0,deny73_3,deny73_4,mv.un,f73,w73,en73]
      ·have extra72a360x1:=duo ⟨30000003000,30000003000,-29999997000,7508089148,16151988220,-23660061368,-172718703,0,3273111490,30000005000,798963576,4605745889,-14250298934,2185075521,1156579993,1531915571,14393263⟩ 326579925 ⟨by decide,by decide,by decide,by exact pay72PriceProofG12863x363⟩
       dsimp only [Line53.total,Line53.offset] at extra72a360x1;rw[if_neg (by decide)] at extra72a360x1;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at extra72a360x1
       right;right;right;left
       exfalso
       have f73:=gain73.1.1
       rw[max_eq_right cut] at f73
       norm_num at f73
       have w73:=gain73.1.2
       norm_num at w73
       linarith only[u0,b.p9,b.p15,b.sn,b.hm,b.ixn,b.r3,band.cc,band.xx,mn,jn,lm,gm,failure,qp1,i0,i1,extra72a360x1,fit65.range,fit65.variation,mv.un,ri,f73,w73,deny73_3,deny73_4]
      ·have sale690:=duo ⟨357945516,250958409,-349669381,113748945,173231113,-286964057,-16909369,0,43125070,349677381,5837613,14469952,-154311517,25242349,11779058,10471212,1409114⟩ 4207041 ⟨by decide,by decide,by decide,by exact cashG128x68p4d70966041⟩
       dsimp only [Line53.total,Line53.offset] at sale690;rw[if_neg (by decide)] at sale690;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at sale690
       have extra72a363x1:=duo ⟨30000003000,30000003000,-29999997000,7508089148,16151988220,-23660061368,-172718703,0,3273111490,30000005000,798963576,4605745889,-14250298934,2185075521,1156579993,1531915571,14393263⟩ 326579925 ⟨by decide,by decide,by decide,by exact pay72PriceProofG12863x363⟩
       dsimp only [Line53.total,Line53.offset] at extra72a363x1;rw[if_neg (by decide)] at extra72a363x1;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at extra72a363x1
       right;right;right;left
       exfalso
       have f73:=gain73.1.1
       rw[max_eq_right cut] at f73
       norm_num at f73
       have w73:=gain73.1.2
       norm_num at w73
       linarith only[u0,b.n1,b.p9,b.p15,b.sn,b.hm,b.ixn,b.r3,band.cc,band.xx,mn,p2,jn,lm,gn,gm,failure,i1,i2,sale690,extra72a363x1,fit65.size,fit65.variation,le,boost0,f73,w73,deny73_6]
      ·have extra72a366x1:=duo ⟨30000003000,30000003000,-29999997000,7508089148,16151988220,-23660061368,-172718703,0,3273111490,30000005000,798963576,4605745889,-14250298934,2185075521,1156579993,1531915571,14393263⟩ 326579925 ⟨by decide,by decide,by decide,by exact pay72PriceProofG12863x363⟩
       dsimp only [Line53.total,Line53.offset] at extra72a366x1;rw[if_neg (by decide)] at extra72a366x1;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at extra72a366x1
       right;right;right;left
       exfalso
       have f73:=gain73.1.1
       rw[max_eq_right cut] at f73
       norm_num at f73
       have w73:=gain73.1.2
       norm_num at w73
       rcases band.price128 rfl with extra73_0a0|⟨extra73_0a1c0,extra73_0a1c1,extra73_0a1c2⟩|⟨extra73_0a2c0,extra73_0a2c1,extra73_0a2c2⟩|⟨extra73_0a3c0,extra73_0a3c1,extra73_0a3c2⟩|⟨extra73_0a4c0,extra73_0a4c1,extra73_0a4c2⟩|⟨extra73_0a5c0,extra73_0a5c1,extra73_0a5c2⟩|⟨extra73_0a6c0,extra73_0a6c1,extra73_0a6c2,extra73_0a6c3⟩|⟨extra73_0a7c0,extra73_0a7c1,extra73_0a7c2⟩|extra73_0a8;linarith only[i0,extra73_0a0];linarith only[i0,extra73_0a1c0];linarith only[i0,extra73_0a2c0];linarith only[i0,extra73_0a3c0];linarith only[i0,extra73_0a4c0];linarith only[i0,extra73_0a5c0];linarith only[i0,extra73_0a6c0];linarith only[u0,b.n1,b.p9,b.p10,b.p15,b.sn,b.hm,band.cc,band.xx,p2,jn,lm,gm,failure,qp1,i1,i2,extra72a366x1,crs3,mv.un,mv.ht,mv.hb,ri,boost0,f73,w73,deny73_6,extra73_0a7c1];linarith only[i1,extra73_0a8]
      ·right;right;right;left
       exfalso
       have f73:=gain73.1.1
       rw[max_eq_right cut] at f73
       norm_num at f73
       have w73:=gain73.1.2
       norm_num at w73
       have freshOffer73x37:=duo ⟨30000003000,30000003000,-29999997000,7508089148,16151988220,-23660061368,-172718703,0,3273111490,30000005000,798963576,4605745889,-14250298934,2185075521,1156579993,1531915571,14393263⟩ 326579925 ⟨by decide,by decide,by decide,by exact pay72PriceProofG12863x363⟩
       dsimp only [Line53.total,Line53.offset] at freshOffer73x37;rw[if_neg (by decide)] at freshOffer73x37;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at freshOffer73x37
       rcases (band.envelope128 rfl).2.2 with extra73_0a0|extra73_0a1|extra73_0a2;linarith only[i0,extra73_0a0];linarith only[b.tn,u0,ri,b.n0,b.p8,b.p9,b.p11,b.p15,b.op1,b.r3,b.r4,band.cc,band.xx,mn,p2,jn,gm,failure,i0,mv.un,boost0,qp1,f73,w73,freshOffer73x37,deny73_6,deny73_7,extra73_0a1];linarith only[u0,ri,b.n0,b.n1,b.p8,b.p9,b.p11,b.p15,b.op1,b.ht,b.r3,b.r4,band.cc,band.xx,mn,fine,p2,jn,gm,failure,qp2,mv.un,boost0,f73,w73,deny73_6,deny73_7,extra73_0a2]
   | skip =>
     simp only[MixFee62] at mfee
     have mixp0:=duo ⟨18490982,17534051,-16468080,3636100,9971401,-13606901,-4108910,0,1096271,50,247563,2127729,-3905088,20,34415,366767,296353⟩ 0 ⟨by decide,by decide,by decide,mixG128_skip_0_63⟩
     dsimp only [Line53.total,Line53.offset] at mixp0;rw[if_neg (by decide)] at mixp0;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at mixp0
     have qp0:=duo ⟨10000003000,3000,-9999997000,1196261098,7112256204,-8308501302,-2186744297,0,731049730,3280605709,246275695,599480154,-2827338280,100,70067017,238762956,203509702⟩ 0 ⟨by decide,by decide,by decide,exPayG128Skip⟩
     dsimp only [Line53.total,Line53.offset] at qp0;rw[if_neg (by decide)] at qp0;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at qp0
     rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
     ·rw[max_eq_left cut] at fee
      have mixploc2:=duo ⟨1802593089,1768905007,-1743951436,363839649,1008932842,-1372765471,-437178894,0,136399384,1743981446,24975330,164492572,-380967774,10000,228835,40767809,28639667⟩ 0 ⟨by decide,by decide,by decide,cLocalG128At128x65_2⟩
      dsimp only [Line53.total,Line53.offset] at mixploc2;rw[if_neg (by decide)] at mixploc2;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at mixploc2
      rcases band.p128 rfl with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2,i3⟩|i0
      ·right;right;right;left
       exfalso
       have f73:=gain73.1.1
       rw[max_eq_left cut] at f73
       norm_num at f73
       have payG128Solo73x398a0n0:=prices ⟨303488856887373598110081999797379607785566208,303488856887373598110081999797379607785566208,-332994717973646031259673305333235958542496256,-14019345778968587444217415865550108300478104,180516704765791603074054068532168087571726232,-166497358986823015629836652666617979271248128,-14019345778968587444217415865550108300478104,0,33414598861862890066504135867614514935827532,349855210022944564488011194210868158975027712,8430246024649266614168944438816100216265728,12501671661553741967602809650744330434348608,-90455414318574207991056233351179523253837222,0,9088858995324990568400893223098608045661488,4021596139060876812319702542412646060424607,4670576657787957253388172536838572543324161⟩ ⟨by decide,by decide,by decide,G128Solo73x398a0n0⟩
       dsimp only [Line53.total,Line53.offset] at payG128Solo73x398a0n0;rw[if_neg (by decide)] at payG128Solo73x398a0n0;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at payG128Solo73x398a0n0
       linarith only[b.tn,u0,b.n0,b.n3,b.p9,b.p15,b.p16,b.dn,b.r0,b.r3,b.r6,jn,lm,gm,failure,qp0,mixploc2,i0,i1,i3,i4,band.mn,b.p17,f73,deny73_3,payG128Solo73x398a0n0]
      ·right;right;right;left
       exfalso
       have f73:=gain73.1.1
       rw[max_eq_left cut] at f73
       norm_num at f73
       have en73:=(band.envelope128 rfl).1 i0
       have payG128Solo73x398a0n0:=prices ⟨303488856887373598110081999797379607785566208,303488856887373598110081999797379607785566208,-332994717973646031259673305333235958542496256,-14019345778968587444217415865550108300478104,180516704765791603074054068532168087571726232,-166497358986823015629836652666617979271248128,-14019345778968587444217415865550108300478104,0,33414598861862890066504135867614514935827532,349855210022944564488011194210868158975027712,8430246024649266614168944438816100216265728,12501671661553741967602809650744330434348608,-90455414318574207991056233351179523253837222,0,9088858995324990568400893223098608045661488,4021596139060876812319702542412646060424607,4670576657787957253388172536838572543324161⟩ ⟨by decide,by decide,by decide,G128Solo73x398a0n0⟩
       dsimp only [Line53.total,Line53.offset] at payG128Solo73x398a0n0;rw[if_neg (by decide)] at payG128Solo73x398a0n0;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at payG128Solo73x398a0n0
       linarith only[b.tn,u0,b.n0,b.n3,b.p8,b.p9,b.p10,b.p15,b.p16,b.dn,b.r0,b.r3,b.r6,band.xx,jn,gm,failure,qp0,mixploc2,i0,i2,i3,f73,deny73_3,en73,payG128Solo73x398a0n0]
      ·right;right;right;left
       exfalso
       have f73:=gain73.1.1
       rw[max_eq_left cut] at f73
       norm_num at f73
       have cc73:=band.cutAll73 (by decide)
       norm_num at cc73
       have payG128Solo73x398a0n0:=prices ⟨303488856887373598110081999797379607785566208,303488856887373598110081999797379607785566208,-332994717973646031259673305333235958542496256,-14019345778968587444217415865550108300478104,180516704765791603074054068532168087571726232,-166497358986823015629836652666617979271248128,-14019345778968587444217415865550108300478104,0,33414598861862890066504135867614514935827532,349855210022944564488011194210868158975027712,8430246024649266614168944438816100216265728,12501671661553741967602809650744330434348608,-90455414318574207991056233351179523253837222,0,9088858995324990568400893223098608045661488,4021596139060876812319702542412646060424607,4670576657787957253388172536838572543324161⟩ ⟨by decide,by decide,by decide,G128Solo73x398a0n0⟩
       dsimp only [Line53.total,Line53.offset] at payG128Solo73x398a0n0;rw[if_neg (by decide)] at payG128Solo73x398a0n0;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at payG128Solo73x398a0n0
       linarith only[b.tn,u0,b.n0,b.n3,b.p8,b.p9,b.p10,b.p15,b.p16,b.dn,b.r0,b.r3,b.r6,band.xx,jn,gm,failure,qp0,mixploc2,i0,i1,band.mn,cc73,f73,deny73_3,payG128Solo73x398a0n0]
      ·right;right;right;left
       exfalso
       have f73:=gain73.1.1
       rw[max_eq_left cut] at f73
       norm_num at f73
       have cc73:=band.cutAll73 (by decide)
       norm_num at cc73
       have payG128Solo73x398a0n0:=prices ⟨303488856887373598110081999797379607785566208,303488856887373598110081999797379607785566208,-332994717973646031259673305333235958542496256,-14019345778968587444217415865550108300478104,180516704765791603074054068532168087571726232,-166497358986823015629836652666617979271248128,-14019345778968587444217415865550108300478104,0,33414598861862890066504135867614514935827532,349855210022944564488011194210868158975027712,8430246024649266614168944438816100216265728,12501671661553741967602809650744330434348608,-90455414318574207991056233351179523253837222,0,9088858995324990568400893223098608045661488,4021596139060876812319702542412646060424607,4670576657787957253388172536838572543324161⟩ ⟨by decide,by decide,by decide,G128Solo73x398a0n0⟩
       dsimp only [Line53.total,Line53.offset] at payG128Solo73x398a0n0;rw[if_neg (by decide)] at payG128Solo73x398a0n0;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at payG128Solo73x398a0n0
       rcases (band.envelope128 rfl).2.1 with extra73_0a0|extra73_0a1|extra73_0a2|⟨extra73_0a3c0,extra73_0a3c1⟩;linarith only[u0,b.n3,b.p9,b.p11,b.p15,b.p16,b.sn,b.ha,b.r3,b.r4,b.r6,band.xx,mn,jn,gm,failure,qp0,mixploc2,i2,mv.un,boost0,ln,cc73,f73,deny73_6,deny73_7,payG128Solo73x398a0n0,extra73_0a0];linarith only[i1,extra73_0a1];linarith only[u0,b.n3,b.p9,b.p11,b.p15,b.p16,b.sn,b.ha,b.r3,b.r4,b.r6,band.xx,mn,jn,gm,failure,qp0,mixploc2,i2,mv.un,boost0,ln,cc73,f73,deny73_6,deny73_7,payG128Solo73x398a0n0,extra73_0a2];linarith only[b.tn,u0,b.n3,b.p9,b.p11,b.p15,b.p16,b.r3,b.r4,b.r6,band.xx,jn,jo,gm,failure,qp0,mixploc2,i2,mv.un,boost0,ln,cc73,f73,deny73_6,deny73_7,payG128Solo73x398a0n0,extra73_0a3c0]
      ·right;right;right;left
       exfalso
       linarith only[u0,b.n0,b.p9,b.p11,b.p15,b.p16,b.dn,b.sn,b.ha,b.r3,b.r4,b.r6,band.cc,band.xx,band.zn,fee,jn,jo,lm,gm,failure,qp0,mixploc2,i0,i2,fit65.high,deny73_4]
      ·have qfine128:=band.fine (by omega)
       right;right;right;right;left
       exfalso
       have f73:=gain73.1.1
       rw[max_eq_left cut] at f73
       norm_num at f73
       have cc73:=band.cutAll73 (by decide)
       norm_num at cc73
       rcases (band.envelope128 rfl).2.2 with extra73_0a0|extra73_0a1|extra73_0a2;linarith only[i0,extra73_0a0];linarith only[b.tn,u0,b.n0,b.n1,b.p9,b.p15,b.p16,b.r0,b.r3,b.r6,band.xx,mn,p2,jn,lm,gm,failure,mixp0,qp0,i0,fit65.gap,mv.un,boost0,b.p17,cc73,f73,deny73_6,extra73_0a1];linarith only[b.tn,crs3,u0,b.n0,b.n1,b.p9,b.p15,b.p16,b.r0,b.r3,b.r6,band.xx,mn,p2,jn,lm,gm,failure,mixp0,qp0,qfine128,mv.un,boost0,b.p17,cc73,f73,deny73_6,extra73_0a2]
     ·rw[max_eq_right cut] at fee
      have mixploc2:=duo ⟨1802593089,1768905007,-1743951436,363839649,1008932842,-1372765471,-437178894,0,136399384,1743981446,24975330,164492572,-380967774,10000,228835,40767809,28639667⟩ 0 ⟨by decide,by decide,by decide,cLocalG128At128x65_2⟩
      dsimp only [Line53.total,Line53.offset] at mixploc2;rw[if_neg (by decide)] at mixploc2;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at mixploc2
      rcases band.p128 rfl with ⟨i0,i1,i2,i3,i4⟩|⟨i0,i1,i2,i3⟩|⟨i0,i1⟩|⟨i0,i1,i2⟩|⟨i0,i1,i2,i3⟩|i0
      ·right;right;right;left
       exfalso
       have f73:=gain73.1.1
       rw[max_eq_right cut] at f73
       norm_num at f73
       have payG128Solo73x398a0n0:=prices ⟨303488856887373598110081999797379607785566208,303488856887373598110081999797379607785566208,-332994717973646031259673305333235958542496256,-14019345778968587444217415865550108300478104,180516704765791603074054068532168087571726232,-166497358986823015629836652666617979271248128,-14019345778968587444217415865550108300478104,0,33414598861862890066504135867614514935827532,349855210022944564488011194210868158975027712,8430246024649266614168944438816100216265728,12501671661553741967602809650744330434348608,-90455414318574207991056233351179523253837222,0,9088858995324990568400893223098608045661488,4021596139060876812319702542412646060424607,4670576657787957253388172536838572543324161⟩ ⟨by decide,by decide,by decide,G128Solo73x398a0n0⟩
       dsimp only [Line53.total,Line53.offset] at payG128Solo73x398a0n0;rw[if_neg (by decide)] at payG128Solo73x398a0n0;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at payG128Solo73x398a0n0
       linarith only[u0,b.n0,b.n3,b.p8,b.p9,b.p10,b.p15,b.dn,b.r0,b.r4,jn,lm,gm,failure,qp0,mixploc2,i0,i1,i3,i4,band.mn,cut,f73,deny73_3,payG128Solo73x398a0n0]
      ·right;right;right;left
       exfalso
       have f73:=gain73.1.1
       rw[max_eq_right cut] at f73
       norm_num at f73
       have en73:=(band.envelope128 rfl).1 i0
       have payG128Solo73x398a0n0:=prices ⟨303488856887373598110081999797379607785566208,303488856887373598110081999797379607785566208,-332994717973646031259673305333235958542496256,-14019345778968587444217415865550108300478104,180516704765791603074054068532168087571726232,-166497358986823015629836652666617979271248128,-14019345778968587444217415865550108300478104,0,33414598861862890066504135867614514935827532,349855210022944564488011194210868158975027712,8430246024649266614168944438816100216265728,12501671661553741967602809650744330434348608,-90455414318574207991056233351179523253837222,0,9088858995324990568400893223098608045661488,4021596139060876812319702542412646060424607,4670576657787957253388172536838572543324161⟩ ⟨by decide,by decide,by decide,G128Solo73x398a0n0⟩
       dsimp only [Line53.total,Line53.offset] at payG128Solo73x398a0n0;rw[if_neg (by decide)] at payG128Solo73x398a0n0;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at payG128Solo73x398a0n0
       linarith only[b.tn,u0,b.n0,b.n3,b.p8,b.p9,b.p10,b.p15,b.r0,b.r3,band.xx,jn,gm,failure,qp0,mixploc2,i0,i2,i3,mv.un,cut,f73,deny73_3,en73,payG128Solo73x398a0n0]
      ·right;right;right;left
       exfalso
       have f73:=gain73.1.1
       rw[max_eq_right cut] at f73
       norm_num at f73
       have cc73:=band.cutAll73 (by decide)
       norm_num at cc73
       have payG128Solo73x398a0n0:=prices ⟨303488856887373598110081999797379607785566208,303488856887373598110081999797379607785566208,-332994717973646031259673305333235958542496256,-14019345778968587444217415865550108300478104,180516704765791603074054068532168087571726232,-166497358986823015629836652666617979271248128,-14019345778968587444217415865550108300478104,0,33414598861862890066504135867614514935827532,349855210022944564488011194210868158975027712,8430246024649266614168944438816100216265728,12501671661553741967602809650744330434348608,-90455414318574207991056233351179523253837222,0,9088858995324990568400893223098608045661488,4021596139060876812319702542412646060424607,4670576657787957253388172536838572543324161⟩ ⟨by decide,by decide,by decide,G128Solo73x398a0n0⟩
       dsimp only [Line53.total,Line53.offset] at payG128Solo73x398a0n0;rw[if_neg (by decide)] at payG128Solo73x398a0n0;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at payG128Solo73x398a0n0
       linarith only[b.tn,u0,b.n0,b.n3,b.p8,b.p9,b.p10,b.p15,b.dn,b.r0,b.r3,band.xx,jn,gm,failure,qp0,mixploc2,i0,i1,band.mn,cut,cc73,f73,deny73_3,payG128Solo73x398a0n0]
      ·right;right;right;left
       exfalso
       have f73:=gain73.1.1
       rw[max_eq_right cut] at f73
       norm_num at f73
       have cc73:=band.cutAll73 (by decide)
       norm_num at cc73
       have payG128Solo73x398a0n0:=prices ⟨303488856887373598110081999797379607785566208,303488856887373598110081999797379607785566208,-332994717973646031259673305333235958542496256,-14019345778968587444217415865550108300478104,180516704765791603074054068532168087571726232,-166497358986823015629836652666617979271248128,-14019345778968587444217415865550108300478104,0,33414598861862890066504135867614514935827532,349855210022944564488011194210868158975027712,8430246024649266614168944438816100216265728,12501671661553741967602809650744330434348608,-90455414318574207991056233351179523253837222,0,9088858995324990568400893223098608045661488,4021596139060876812319702542412646060424607,4670576657787957253388172536838572543324161⟩ ⟨by decide,by decide,by decide,G128Solo73x398a0n0⟩
       dsimp only [Line53.total,Line53.offset] at payG128Solo73x398a0n0;rw[if_neg (by decide)] at payG128Solo73x398a0n0;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at payG128Solo73x398a0n0
       rcases (band.envelope128 rfl).2.1 with extra73_0a0|extra73_0a1|extra73_0a2|⟨extra73_0a3c0,extra73_0a3c1⟩;linarith only[u0,b.n3,b.p8,b.p9,b.p11,b.p15,b.r3,b.r4,band.xx,mn,jn,gm,failure,qp0,cut,mixploc2,i2,mv.un,boost0,ln,cc73,f73,deny73_6,deny73_7,payG128Solo73x398a0n0,extra73_0a0];linarith only[u0,b.n0,b.p8,b.p9,b.p11,b.p15,b.r3,b.r4,band.xx,mn,jn,jo,lm,gm,failure,qp0,cut,mixploc2,i2,mv.un,boost0,cc73,f73,deny73_6,payG128Solo73x398a0n0,extra73_0a1];linarith only[u0,b.n3,b.p8,b.p9,b.p11,b.p15,b.r3,b.r4,band.xx,mn,jn,gm,failure,qp0,cut,mixploc2,i2,mv.un,boost0,ln,cc73,f73,deny73_6,deny73_7,payG128Solo73x398a0n0,extra73_0a2];linarith only[b.tn,u0,b.n3,b.p8,b.p9,b.p11,b.p15,b.r3,b.r4,band.xx,jn,gm,failure,qp0,cut,mixploc2,i2,mv.un,boost0,ln,cc73,f73,deny73_6,deny73_7,payG128Solo73x398a0n0,extra73_0a3c0]
      ·right;right;right;left
       linarith only[b.tn,u0,b.n0,b.n3,b.p8,b.p9,b.p11,b.p15,b.dn,b.r3,b.r4,band.cc,band.xx,fee,mn,jn,jo,lm,gm,failure,qp0,cut,mixploc2,i0,i2]
      ·right;right;right;left
       exfalso
       have f73:=gain73.1.1
       rw[max_eq_right cut] at f73
       norm_num at f73
       have cc73:=band.cutAll73 (by decide)
       norm_num at cc73
       have payG128Solo73x398a0n0:=prices ⟨303488856887373598110081999797379607785566208,303488856887373598110081999797379607785566208,-332994717973646031259673305333235958542496256,-14019345778968587444217415865550108300478104,180516704765791603074054068532168087571726232,-166497358986823015629836652666617979271248128,-14019345778968587444217415865550108300478104,0,33414598861862890066504135867614514935827532,349855210022944564488011194210868158975027712,8430246024649266614168944438816100216265728,12501671661553741967602809650744330434348608,-90455414318574207991056233351179523253837222,0,9088858995324990568400893223098608045661488,4021596139060876812319702542412646060424607,4670576657787957253388172536838572543324161⟩ ⟨by decide,by decide,by decide,G128Solo73x398a0n0⟩
       dsimp only [Line53.total,Line53.offset] at payG128Solo73x398a0n0;rw[if_neg (by decide)] at payG128Solo73x398a0n0;simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,zero_mul,one_mul,mul_zero,add_zero,zero_add,sub_zero] at payG128Solo73x398a0n0
       rcases (band.envelope128 rfl).2.2 with extra73_0a0|extra73_0a1|extra73_0a2;linarith only[i0,extra73_0a0];linarith only[u0,b.n0,b.p8,b.p9,b.p11,b.p15,b.sn,b.ha,b.hb,band.xx,mn,jn,jo,gm,failure,mixp0,qp0,i0,mv.un,boost0,cc73,f73,deny73_3,deny73_6,deny73_7,payG128Solo73x398a0n0,extra73_0a1];linarith only[u0,b.n0,b.p8,b.p9,b.p11,b.p15,b.sn,b.ha,b.hb,band.xx,mn,fine,jn,jo,gm,failure,mixp0,qp0,mv.un,boost0,cc73,f73,deny73_3,deny73_6,deny73_7,payG128Solo73x398a0n0,extra73_0a2]
  ·rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
   ·rw[max_eq_left cut] at fee
    linarith only[b.tn,b.n3,b.p9,b.p15,b.p16,b.op1,b.dn,b.un,b.sn,b.ha,b.hb,b.r0,b.r4,b.r6,fit65.range,mn,band.cap,band.cc,band.xx,p2,q0,fine,jt,ln,lm,gn,failure,fee]
   ·rw[max_eq_right cut] at fee
    linarith only[b.tn,b.n3,b.p15,b.op1,b.bn,b.dn,b.un,b.sn,b.ha,b.hb,b.hm,b.r4,fit65.range,ri,mn,band.cap,band.cc,band.xx,p2,q0,jt,ln,lm,gn,failure,fee]
