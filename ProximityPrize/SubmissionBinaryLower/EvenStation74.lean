import ProximityPrize.SubmissionBinaryLower.PriceRate74x40
import ProximityPrize.SubmissionBinaryLower.Rates85ZBundle00
import ProximityPrize.SubmissionBinaryLower.Rates85StationaryP64Fit65
import ProximityPrize.SubmissionBinaryLower.EvenTotal74
import ProximityPrize.SubmissionBinaryLower.BranchP64Cert0x66
import ProximityPrize.SubmissionBinaryLower.BranchE32Cert0x66
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl ube ube.ubf
set_option maxHeartbeats 38000000
set_option maxRecDepth 6400
theorem uDeG {x:ℕ->ℚ} {z back:ℚ} (b:Plain53 x z)
 (gate:StableGuard63 x z) (dr:DegreeRows x)
 (w:uAYk 32 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (uDegree x) (yDegree x)
   (x 4+x 5) (x 5) (x 6) (x 8-z) z (x 15) (x 16) (x 17) (x 19)):
 195350<=z /\ x 1+(x 4+x 5)<=108829+z /\ 2*x 1+4*(x 4+x 5)<3*z+32500:=by
 simp only[uDegree,yDegree] at w
 obtain ⟨j,c,band,⟨flat,bill⟩,prices⟩:=w.1 rfl
 have pg0:=prices ⟨224498208,107239096,-115101627,56126839,36880999,-64544320,-54025440,1456666,15043643,75076288,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,uCns⟩⟩
 have pg1:=prices ⟨164165031,107239096,-132001973,56126839,36880999,-64544320,-54025440,1456666,15043643,75076288,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,uCnt⟩⟩
 have pd0:=prices ⟨242476704,121227999,-119017821,63818651,42353644,-74781788,-61741178,1846465,17310661,91115891,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,uCnp⟩⟩
 have ps:=prices ⟨49418186956,29640489420,-29692604089,15451326300,9270795820,-4918366499,-14215220104,0,3708318289,0,0,50000000000,100,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,uDNb⟩⟩
 have costuCnq:=prices ⟨184007914,121227999,-153895556,63818651,42353644,-74781788,-61741178,1846465,17310661,91115891,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,uCnq⟩⟩
 have costuCnr:=prices ⟨242476704,121227999,-153895556,63818651,42353644,-74781788,-61741178,1846465,17310661,91115891,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,uCnr⟩⟩
 have costuBDV:=prices ⟨100000000,27366316,-100000000,50924470,33427182,100000000,-49053344,1965190,13766129,-17981386,0,100000000,22185,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,uBDV⟩⟩
 have costuCRE:=prices ⟨33329659264,10980515155,-21632463749,6114180757,4702073118,-6131975375,-6149775033,-298143942,1483303212,6102309341,0,676682936,8000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,uCRE⟩⟩
 have costuCrQ:=prices ⟨500000450,391308685,-499999900,193693297,154320520,-348013218,-195069341,20374585,36911204,50,0,5000000000,3476224,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,uCrQ⟩⟩
 norm_num[Line53.total,Line53.offset] at pg0 pg1 pd0 ps costuCnq costuCnr costuBDV costuCRE costuCrQ
 have cut:=(band.cut32x73 rfl).1
 cases flat
 .have w0:=bill ⟨-41852423,-73778485,30609576,18914689,-9897803,-22842762,6800069,0,-10492696,10590105,10590105,-13776892⟩ (by unfold EvenLine74.eligible;rw[if_neg (by decide)];exact ⟨by decide,Or.inl rfl⟩)
  have w1:=bill ⟨-54475607,-88502303,32246323,18460210,6443582,-19576194,6786479,0,-18236899,18306049,18306049,-24351248⟩ (by unfold EvenLine74.eligible;rw[if_neg (by decide)];exact ⟨by decide,Or.inr (Or.inl rfl)⟩)
  have w2:=bill ⟨-56564734,100000000,44693814,26816288,-24520084,-34081441,7161387,-1245188,-10197310,10404842,10404842,-20809684⟩ (by unfold EvenLine74.eligible;rw[if_neg (by decide)];exact ⟨by decide,Or.inr (Or.inr (Or.inl rfl))⟩)
  have w6:=bill ⟨-69018393,-44923180,12344199,10117405,-20912516,-8568324,6701436,20912519,-8519910,8519916,8519918,-10068987⟩ (by unfold EvenLine74.eligible;rw[if_neg (by decide)];exact ⟨by decide,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))⟩)
  have w7:=bill ⟨-88854999,-25572708,7840745,5078427,-12579181,-4738443,5035925,19793090,-5439642,5439648,5439650,-5779622⟩ (by unfold EvenLine74.eligible;rw[if_neg (by decide)];exact ⟨by decide,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))⟩)
  have w8:=bill ⟨0,0,0,0,0,0,0,0,0,100000000,0,0⟩ (by unfold EvenLine74.eligible;rw[if_neg (by decide)];exact ⟨by decide,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))⟩)
  norm_num[EvenLine74.total] at w1 w2 w6 w7 w8
  refine ⟨?_,?_,?_⟩
  .rcases band.price32x73 rfl with hprice32x730|hprice32x731|⟨hprice32x732a0,hprice32x732a10|hprice32x732a11⟩
   .rcases band.uAA3 rfl with huAA30|huAA31|⟨huAA32a0,huAA32a1⟩|huAA33
    .linarith only[b.n1,b.n3,b.p10,b.p12,b.p13,b.p14,b.p15,b.p16,b.p17,b.r0,b.r1,gate.crossEven73x77,band.cap,band.cc,costuCnq,w1,w6,w8,huAA30]
    .linarith only[hprice32x730,huAA31]
    .linarith only[b.n1,b.n3,b.p10,b.p12,b.p13,b.p14,b.p15,b.p16,b.p17,b.r0,b.r1,gate.crossEven73x77,band.cap,band.cc,costuCnq,w1,w6,w8,huAA32a0]
    .linarith only[b.n1,b.n3,b.p8,b.p10,b.p12,b.p13,b.p14,b.p15,b.p16,b.p17,b.r0,gate.crossEven73x77,band.cc,costuCnq,w1,w6,w8,hprice32x730,huAA33]
   .linarith only[b.n0,b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,gate.crossFour73,band.cc,band.cap,cut,costuCrQ,hprice32x731]
   .linarith only[b.n1,b.n3,b.p8,b.p10,b.p11,b.p12,b.p13,b.p14,b.p15,b.p16,b.p17,b.r0,gate.crossEven73x77,band.cc,costuCnq,w1,w6,w8,hprice32x732a0]
   .linarith only[b.n1,b.n3,b.p8,b.p9,b.p10,b.p12,b.p13,b.p14,b.p15,b.p16,b.p17,b.r0,gate.crossEven73x77,band.cc,costuCnq,w1,w6,w8,hprice32x732a11]
  .rcases band.price32x73 rfl with hprice32x730|hprice32x731|⟨hprice32x732a0,hprice32x732a10|hprice32x732a11⟩
   .rcases band.uAA3 rfl with huAA30|huAA31|⟨huAA32a0,huAA32a1⟩|huAA33
    .rcases gate.crossEven75 with hcrossEven750|hcrossEven751
     .linarith only[b.n0,b.n1,b.p10,b.p11,b.p12,b.p13,b.p14,b.p15,b.p16,b.p17,b.r0,gate.crossEven73,band.cc,band.cap,w1,costuCnq,hcrossEven750,huAA30]
     .linarith only[b.n1,b.n3,b.p10,b.p12,b.p13,b.p14,b.p15,b.p16,b.p17,b.r0,b.r1,gate.crossEven73x77,band.cap,band.cc,costuCnq,w1,w6,w8,huAA30]
    .linarith only[hprice32x730,huAA31]
    .rcases gate.crossEven75 with hcrossEven750|hcrossEven751
     .linarith only[b.n0,b.p10,b.p11,b.p12,b.p13,b.p14,b.p15,b.p16,b.p17,b.r0,gate.crossEven73,band.cc,band.cap,w1,costuCnr,costuCRE,hcrossEven750,huAA32a0]
     .linarith only[b.n1,b.n3,b.p10,b.p12,b.p13,b.p14,b.p15,b.p16,b.p17,b.r0,b.r1,gate.crossEven73x77,band.cap,band.cc,costuCnq,w1,w6,w8,huAA32a0]
    .rcases gate.crossEven75 with hcrossEven750|hcrossEven751
     .linarith only[b.n0,b.p9,b.p10,b.p11,b.p12,b.p13,b.p14,b.p15,b.p16,b.p17,b.r0,gate.crossEven73,band.cc,w1,costuCnq,hcrossEven750,hprice32x730,huAA33]
     .linarith only[b.n1,b.n3,b.p10,b.p12,b.p13,b.p14,b.p15,b.p16,b.p17,b.r0,b.r1,gate.crossEven73x77,band.cap,band.cc,costuCnq,w1,w6,w8,huAA33]
   .linarith only[b.n0,b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,gate.crossFour73,band.cc,band.cap,cut,costuCrQ,hprice32x731]
   .rcases gate.crossEven75 with hcrossEven750|hcrossEven751
    .linarith only[b.n0,b.p9,b.p10,b.p11,b.p12,b.p13,b.p14,b.p15,b.p16,b.p17,b.r0,gate.cross3,gate.crossEven73,band.cc,w1,costuCnq,hcrossEven750,hprice32x732a0]
    .linarith only[b.n1,b.n3,b.p8,b.p10,b.p12,b.p13,b.p14,b.p15,b.p16,b.p17,b.r0,b.r1,gate.crossEven73x77,band.cc,costuCnq,w1,w6,w8,hprice32x732a0]
   .rcases gate.crossEven75 with hcrossEven750|hcrossEven751
    .linarith only[b.n0,b.p9,b.p10,b.p11,b.p12,b.p13,b.p14,b.p15,b.p16,b.p17,b.r0,gate.cross3,gate.crossEven73,band.cc,w1,costuCnq,hcrossEven750,hprice32x732a11]
    .linarith only[b.n1,b.n3,b.p8,b.p10,b.p12,b.p13,b.p14,b.p15,b.p16,b.p17,b.r0,b.r1,gate.crossEven73x77,band.cc,costuCnq,w1,w6,w8,hprice32x732a0]
  .rcases band.price32x73 rfl with hprice32x730|hprice32x731|⟨hprice32x732a0,hprice32x732a10|hprice32x732a11⟩
   .rcases band.uAA3 rfl with huAA30|huAA31|⟨huAA32a0,huAA32a1⟩|huAA33
    .linarith only[b.n0,b.n3,b.p10,b.p11,b.p12,b.p13,b.p14,b.p15,b.p16,b.p17,b.r0,gate.crossEven73,band.cc,band.cap,w1,costuCnq,costuBDV,huAA30]
    .linarith only[hprice32x730,huAA31]
    .linarith only[b.n0,b.n3,b.p10,b.p11,b.p12,b.p13,b.p14,b.p15,b.p16,b.p17,b.r0,gate.crossEven73,band.cc,band.cap,w1,costuCnr,costuBDV,huAA32a0]
    .linarith only[b.n3,b.p10,b.p11,b.p12,b.p13,b.p14,b.p15,b.p16,b.p17,b.r0,gate.crossEven73x77,band.cc,costuCnq,costuBDV,w1,w7,w8,hprice32x730,huAA33]
   .linarith only[b.n0,b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r2,gate.crossFour73,band.cc,band.cap,cut,costuCrQ,hprice32x731]
   .rcases band.stair32x77 rfl with lo|⟨hi,_⟩
    .linarith only[b.n3,b.p10,b.p11,b.p12,b.p13,b.p14,b.p15,b.p16,b.p17,b.r0,gate.crossEven73x77,band.cc,costuCnq,costuBDV,w1,w7,w8,hprice32x732a0,lo]
    .linarith only[b.n3,b.p9,b.p10,b.p11,b.p12,b.p13,b.p14,b.p15,b.p16,b.p17,b.r0,gate.cross3,gate.crossEven73x77,band.cc,costuCnq,w1,w7,w8,hi]
   .linarith only[b.n3,b.p9,b.p10,b.p11,b.p12,b.p13,b.p14,b.p15,b.p16,b.p17,b.r0,gate.cross3,gate.crossEven73x77,band.cc,costuCnq,w1,w7,w8,hprice32x732a11]
 have wn:=bill ⟨-96000000,0,22000000,26000000,0,-26000000,4000000,0,0,0,-48000000,0⟩ (by unfold EvenLine74.eligible;rw[if_pos rfl])
 norm_num[EvenLine74.total] at wn
 exfalso
 linarith only[b.n0,b.n1,b.p9,b.p11,b.p13,b.p14,b.p16,b.p17,b.r0,b.r3,gate.crossEven73,band.cap,cut,ps,costuBDV,costuCRE,wn]
end ProximityPrize.SubmissionBinaryLower.T60
