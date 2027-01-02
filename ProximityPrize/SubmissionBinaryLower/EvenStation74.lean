import ProximityPrize.SubmissionBinaryLower.PriceRate74x40
import ProximityPrize.SubmissionBinaryLower.Rates85ZBundle00
import ProximityPrize.SubmissionBinaryLower.Rates85StationaryP64Fit65
import ProximityPrize.SubmissionBinaryLower.EvenTotal74
import ProximityPrize.SubmissionBinaryLower.BranchP64Cert0x66
import ProximityPrize.SubmissionBinaryLower.BranchE32Cert0x66
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl jZ jZ.jY
set_option maxHeartbeats 38000000
set_option maxRecDepth 6400
theorem mHK{x:ℕ→ℚ}{z back:ℚ}(b:apm x z)
 (gate:Xu x z)(dr:bcD x)
 (w:bEN 32 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (nJ x) (jH x)
   (x 4+x 5) (x 5) (x 6) (x 8-z) z (x 15) (x 16) (x 17) (x 19) (x 23)):
 193329<=z/\x 1+(x 4+x 5)<=108829+z/\2*x 1+4*(x 4+x 5)<3*z+32500:=by
 simp only[nJ,jH] at w
 obtain⟨j,c,band,⟨flat,OZ⟩,_,_,prices⟩:=w.1 rfl
 have pg0:=prices ⟨224498208,107239096,-115101627,56126839,36880999,-64544320,-54025440,1456666,15043643,75076288,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact⟨rfl,rfl,mbj⟩⟩
 have pg1:=prices ⟨164165031,107239096,-132001973,56126839,36880999,-64544320,-54025440,1456666,15043643,75076288,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact⟨rfl,rfl,mbk⟩⟩
 have pd0:=prices ⟨242476704,121227999,-119017821,63818651,42353644,-74781788,-61741178,1846465,17310661,91115891,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact⟨rfl,rfl,mbh⟩⟩
 have ps:=prices ⟨49418186956,29640489420,-29692604089,15451326300,9270795820,-4918366499,-14215220104,0,3708318289,0,0,50000000000,100,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact⟨rfl,rfl,moQ⟩⟩
 have costuCnq:=prices ⟨184007914,121227999,-153895556,63818651,42353644,-74781788,-61741178,1846465,17310661,91115891,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact⟨rfl,rfl,mbi⟩⟩
 have costuCnr:=prices ⟨242476704,121227999,-153895556,63818651,42353644,-74781788,-61741178,1846465,17310661,91115891,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact⟨rfl,rfl,hWe⟩⟩
 have costuBDV:=prices ⟨100000000,27366316,-100000000,50924470,33427182,100000000,-49053344,1965190,13766129,-17981386,0,100000000,22185,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact⟨rfl,rfl,leE⟩⟩
 have costuCRE:=prices ⟨33329659264,10980515155,-21632463749,6114180757,4702073118,-6131975375,-6149775033,-298143942,1483303212,6102309341,0,676682936,8000,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact⟨rfl,rfl,hVZ⟩⟩
 have costuCrQ:=prices ⟨500000450,391308685,-499999900,193693297,154320520,-348013218,-195069341,20374585,36911204,50,0,5000000000,3476224,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact⟨rfl,rfl,hWf⟩⟩
 norm_num[jA.total,jA.offset] at pg0 pg1 pd0 ps costuCnq costuCnr costuBDV costuCRE costuCrQ
 have jS:=(band.cut32x73 rfl).1
 cases flat
 ·have w9:=OZ ⟨-26291000,-103499000,31976000,24806000,-56081000,-24108000,8364000,56082000,-16925000,16927000,16927000,-17623000⟩ (by unfold T60.acF.eligible;rw[if_neg (by decide)];refine⟨by decide,?_⟩;right;right;right;right;right;right;right;right;right;rfl)
  have w1:=OZ ⟨-54475607,-88502303,32246323,18460210,6443582,-19576194,6786479,0,-18236899,18306049,18306049,-24351248⟩ (by unfold acF.eligible;rw[if_neg (by decide)];exact⟨by decide,Or.inr (Or.inl rfl)⟩)
  have w2:=OZ ⟨-56564734,100000000,44693814,26816288,-24520084,-34081441,7161387,-1245188,-10197310,10404842,10404842,-20809684⟩ (by unfold acF.eligible;rw[if_neg (by decide)];exact⟨by decide,Or.inr (Or.inr (Or.inl rfl))⟩)
  have e0:=OZ ⟨-69018393,-44923180,12344199,10117405,-20912516,-8568324,6701436,20912519,-8519910,8519916,8519918,-10068987⟩ (by unfold T60.acF.eligible;rw[if_neg (by decide)];refine⟨by decide,?_⟩;right;right;right;right;right;right;left;rfl)
  have e1:=OZ ⟨0,0,0,0,0,0,0,0,0,100000000,0,0⟩ (by unfold T60.acF.eligible;rw[if_neg (by decide)];refine⟨by decide,?_⟩;right;right;right;right;right;right;right;right;first | exact rfl | exact Or.inl rfl)
  have e2:=OZ ⟨-88854999,-25572708,7840745,5078427,-12579181,-4738443,5035925,19793090,-5439642,5439648,5439650,-5779622⟩ (by unfold T60.acF.eligible;rw[if_neg (by decide)];refine⟨by decide,?_⟩;right;right;right;right;right;right;right;left;rfl)
  have EZ0:=OZ ⟨-65205425,-50792810,13726885,11669680,-23608695,-9881894,4489085,44576268,-10121806,10121814,10121817,-11909560⟩ (by unfold acF.eligible;rw[if_neg (by decide)];exact⟨by decide,rfl⟩)
  have EZ3:=OZ ⟨-61638710,-49660227,20360844,13911419,-38361085,-18000327,5817380,46539025,-4088934,4088942,4088945,5⟩ (by unfold acF.eligible;rw[if_neg (by decide)];exact⟨by decide,rfl⟩)
  have EZ5:=OZ ⟨-66640000,-166640000,52080000,31280000,55760000,-47920000,12480000,-5760000,0,0,0,0⟩ (by unfold acF.eligible;rw[if_neg (by decide)];exact⟨by decide,rfl⟩)
  have EZ8:=OZ ⟨-21750000,-115000000,32000000,25750000,-53750000,-21750000,8500000,55500000,-22500000,22500000,22500000,-26500000⟩ (by unfold acF.eligible;rw[if_neg (by decide)];exact⟨by decide,rfl⟩)
  norm_num[acF.total] at EZ0 EZ3 EZ5 EZ8 w9 w1 w2 e0 e1 e2
  refine⟨?_,?_,?_⟩
  ·rcases band.price32x73 rfl with small|high|⟨a1I,_⟩
   ·rcases band.bNb rfl with low|HZ|⟨level,zero⟩|cap
    ·linarith only[costuBDV,b.n3,b.p8,b.kM,b.p12,b.mI,b.kU,b.kJ,b.lH,b.lG,b.r1,gate.crossEven73x77,band.cc,band.cap,w1,e1,low,EZ0,EZ8]
    ·linarith only[small,HZ]
    ·linarith only[e1,w9,w1,e0,e2,level,b.n3,b.p8,b.kM,b.p12,b.mI,b.kU,b.kJ,b.lH,b.lG,b.r1,gate.crossEven73x77,band.cc,band.cap]
    ·linarith only[costuBDV,b.n3,b.p8,b.kM,b.p12,b.mI,b.kU,b.kJ,b.lH,b.lG,b.r1,gate.aDA,band.cc,e1,small,cap,EZ0,EZ5,EZ8]
   ·linarith only[b.n0,b.n1,b.n3,b.p9,b.p11,b.mI,b.lH,b.lG,b.r0,b.r3,gate.crossFour73,band.cc,band.cap,jS,costuCrQ,high]
   ·linarith only[b.n3,b.p8,b.kM,b.p12,b.mI,b.kU,b.kJ,b.lH,b.lG,b.r1,gate.cross3,gate.aDA,band.cc,w2,e1,a1I,EZ0,EZ3,EZ8]
  ·rcases band.price32x73 rfl with small|high|⟨a1I,_⟩
   ·rcases band.bNb rfl with low|HZ|⟨level,zero⟩|cap
    ·linarith only[costuCnq,costuBDV,b.n3,b.p8,b.kM,b.p12,b.mI,b.kU,b.kJ,b.lH,b.lG,b.r1,gate.crossEven73x77,band.cc,band.cap,e1,low,EZ0,EZ8]
    ·linarith only[small,HZ]
    ·rcases band.extra32x71 rfl level zero with alt|alt
     ·linarith only[costuBDV,b.n1,b.n3,b.p8,b.kM,b.p12,b.mI,b.kU,b.kJ,b.lH,b.lG,b.r1,gate.crossEven73x77,band.cc,band.cap,e1,alt,EZ0,EZ8]
     ·linarith only[costuCnq,costuBDV,b.n3,b.p8,b.kM,b.p12,b.mI,b.kU,b.kJ,b.lH,b.lG,b.r1,gate.crossEven73x77,band.cap,e1,level,alt,EZ0,EZ8]
    ·linarith only[costuBDV,b.n3,b.p8,b.kM,b.p12,b.mI,b.kU,b.kJ,b.lH,b.lG,b.r1,gate.blH,band.cc,w9,e1,small,cap,EZ0,EZ8]
   ·linarith only[b.n0,b.n1,b.n3,b.p9,b.p11,b.mI,b.lH,b.lG,b.r0,b.r3,gate.crossFour73,band.cc,band.cap,jS,costuCrQ,high]
   ·linarith only[b.n3,b.p8,b.kM,b.p12,b.mI,b.kU,b.kJ,b.lH,b.lG,b.r0,gate.aDA,gate.blH,band.cc,e1,e2,a1I,EZ0,EZ3,EZ8]
  ·rcases band.price32x73 rfl with small|high|⟨a1I,_⟩
   ·rcases band.bNb rfl with low|HZ|⟨level,zero⟩|cap
    ·linarith only[costuBDV,b.n3,b.p8,b.kM,b.p12,b.mI,b.kU,b.kJ,b.lH,b.lG,b.r1,gate.crossEven73x77,band.cc,band.cap,w1,e1,low,EZ0,EZ8]
    ·linarith only[small,HZ]
    ·linarith only[costuBDV,b.n3,b.p8,b.kM,b.p12,b.mI,b.kU,b.kJ,b.lH,b.lG,b.r1,gate.blH,band.cc,band.cap,w1,e1,level,EZ0,EZ8]
    ·linarith only[b.n3,b.p8,b.kM,b.p12,b.mI,b.kU,b.kJ,b.lH,b.lG,b.r0,gate.cross3,band.cc,w1,e1,small,cap,EZ0,EZ5,EZ8]
   ·linarith only[b.n0,b.n1,b.n3,b.p9,b.p11,b.mI,b.lH,b.lG,b.r0,b.r2,gate.crossFour73,band.cc,band.cap,jS,costuCrQ,high]
   ·rcases band.stair32x77 rfl with alt|⟨alt,_⟩
    ·linarith only[b.n3,b.p8,b.kM,b.p12,b.mI,b.kU,b.kJ,b.lH,b.lG,b.r0,gate.cross3,band.cc,w1,e1,a1I,alt,EZ0,EZ5,EZ8]
    ·linarith only[b.p8,b.kM,b.p12,b.mI,b.kU,b.kJ,b.lH,b.lG,b.r0,gate.cross3,band.cc,w2,e1,e2,alt,EZ0,EZ3,EZ5,EZ8]
 have wn:=OZ ⟨-96000000,0,22000000,26000000,0,-26000000,4000000,0,0,0,-48000000,0⟩ (by unfold acF.eligible;rw[if_pos rfl])
 norm_num[acF.total] at wn
 exfalso
 linarith only[b.n0,b.n1,b.p9,b.p11,b.mI,b.kU,b.lH,b.lG,b.r0,b.r3,gate.crossEven73,band.cap,jS,ps,costuBDV,costuCRE,wn]
end ProximityPrize.SubmissionBinaryLower.T60
