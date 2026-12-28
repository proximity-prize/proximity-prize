import ProximityPrize.SubmissionBinaryLower.PriceRate74x49
import ProximityPrize.SubmissionBinaryLower.Rates85StationaryG64Bound64
import ProximityPrize.SubmissionBinaryLower.EvenTotal74
import ProximityPrize.SubmissionBinaryLower.BranchP64Cert0x66
import ProximityPrize.SubmissionBinaryLower.BranchE32Cert0x66
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl ube ube.ubf
set_option maxHeartbeats 4500000
set_option maxRecDepth 6400
theorem KdC {x:ℕ->ℚ} {z back:ℚ} (b:Plain53 x z)
 (gate:StableGuard63 x z)
 (crossEven:1000000*x 1+2143824*x 4+1071734*x 5-1075335*x 6-123822*z<279323275305)
 (cross3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<282447000000)
 (w:K5F 32 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x_C x) (xKB x)
   (x 4+x 5) (x 5) (x 6) (x 8-z) z (x 15) (x 16) (x 17) (x 19)):
 195350<=z/\x 1+(x 4+x 5)<=110000+z/\2*x 1+4*(x 4+x 5)<3*z+32500:=by
 simp only[x_C,xKB] at w
 obtain ⟨j,c,band,small,⟨flat,bill⟩,prices⟩:=w rfl
 have a8:=prices ⟨224498208,107239096,-115101627,56126839,36880999,-64544320,-54025440,1456666,15043643,75076288,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,K6U⟩⟩
 have a9:=prices ⟨164165031,107239096,-132001973,56126839,36880999,-64544320,-54025440,1456666,15043643,75076288,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,K6V⟩⟩
 have a7:=prices ⟨242476704,121227999,-119017821,63818651,42353644,-74781788,-61741178,1846465,17310661,91115891,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,K6O⟩⟩
 have ps:=prices ⟨49418186956,29640489420,-29692604089,15451326300,9270795820,-4918366499,-14215220104,0,3708318289,0,0,50000000000,100,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,YS9⟩⟩
 norm_num[Line53.total,Line53.offset] at a8 a9 a7 ps
 have ai:=prices ⟨100000000,82768016,-100000000,26944233,23421376,-50000000,-28684681,5171771,1413134,-100000000,0,100000000,4865780,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,rate74_72⟩⟩
 norm_num[Line53.total,Line53.offset] at ai
 have ab:=prices ⟨194682818,92332689,-100466933,50738830,30443528,-48709034,-46679539,0,12177321,37558602,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,⟨by decide,by decide,K1F⟩⟩
 norm_num[Line53.total,Line53.offset] at ab
 cases flat
 ·have w0:=bill ⟨-41852423,-73778485,30609576,18914689,-9897803,-22842762,6800069,0,-10492696,10590105,10590105,-13776892⟩ (by unfold EvenLine74.eligible;rw[if_neg (by decide)];exact ⟨by decide,Or.inl rfl⟩)
  have w1:=bill ⟨-54475607,-88502303,32246323,18460210,6443582,-19576194,6786479,0,-18236899,18306049,18306049,-24351248⟩ (by unfold EvenLine74.eligible;rw[if_neg (by decide)];exact ⟨by decide,Or.inr (Or.inl rfl)⟩)
  have w5:=bill ⟨-51768206,-64728014,29585629,17102110,-7497531,-21547848,6517487,0,-10079672,10099577,10099577,-10653042⟩ (by unfold EvenLine74.eligible;rw[if_neg (by decide)];exact ⟨by decide,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))⟩)
  norm_num[EvenLine74.total] at w0 w1 w5
  refine ⟨?_,?_,?_⟩
  ·rcases band.price32x73 rfl with za|za|⟨za,zb|zb⟩ <;> rcases band.band66 rfl with zc|zc|⟨zc,zd⟩
   ·linarith only[a7,w1,b.n0,b.n1,b.n3,b.p10,b.p11,b.p12,b.p13,b.p14,b.p15,b.p16,b.p17,b.r0,gate.extra400,band.cap,band.cc,zc]
   ·linarith only[za,zc]
   ·linarith only[a7,w1,b.n0,b.n1,b.n3,b.p10,b.p11,b.p12,b.p13,b.p14,b.p15,b.p16,b.p17,b.r0,gate.extra400,band.cap,band.cc,zd]
   ·linarith only[za,zc]
   ·linarith only[cross3,ps,w0,w1,b.n0,b.n3,b.p8,b.p11,b.p12,b.p13,b.p14,b.p16,b.p17,b.r0,band.cc,za]
   ·linarith only[cross3,ps,w0,w5,b.n0,b.n3,b.p8,b.p9,b.p11,b.p12,b.p13,b.p16,b.p17,b.r0,band.cc,za]
   ·linarith only[a8,w0,w1,b.n0,b.n1,b.n3,b.p10,b.p11,b.p12,b.p13,b.p14,b.p15,b.p16,b.p17,b.r0,gate.extra400,band.cc,za]
   ·linarith only[a8,w0,w1,b.n0,b.n1,b.n3,b.p10,b.p11,b.p12,b.p13,b.p14,b.p15,b.p16,b.p17,b.r0,gate.extra400,band.cc,za]
   ·linarith only[a8,w0,w1,b.n0,b.n1,b.n3,b.p10,b.p11,b.p12,b.p13,b.p14,b.p15,b.p16,b.p17,b.r0,gate.extra400,band.cc,za]
   ·linarith only[a8,w0,w1,b.n0,b.n1,b.n3,b.p10,b.p11,b.p12,b.p13,b.p14,b.p15,b.p16,b.p17,b.r0,gate.extra400,band.cc,za]
   ·linarith only[a8,w0,w1,b.n0,b.n1,b.n3,b.p10,b.p11,b.p12,b.p13,b.p14,b.p15,b.p16,b.p17,b.r0,gate.extra400,band.cc,za]
   ·linarith only[a8,w0,w1,b.n0,b.n1,b.n3,b.p10,b.p11,b.p12,b.p13,b.p14,b.p15,b.p16,b.p17,b.r0,gate.extra400,band.cc,za]
  ·linarith only[ps,w1,b.n0,b.n1,b.n3,b.p8,b.p11,b.p12,b.p13,b.p14,b.p16,b.p17,b.r0,gate.extra400,band.mn,band.cc]
  ·rcases band.price32x73 rfl with za|za|⟨za,zb|zb⟩
   ·linarith only[cross3,a7,w1,b.n0,b.n3,b.p10,b.p11,b.p12,b.p13,b.p14,b.p15,b.p16,b.p17,b.r0,gate.extra400,band.cap,band.cc,za]
   ·linarith only[cross3,w0,w5,b.n0,b.n3,b.p8,b.p10,b.p12,b.p13,b.p14,b.p15,b.p16,b.p17,b.r0,band.cc,ai,ab,za]
   ·linarith only[cross3,a8,w0,w1,w5,b.n0,b.n3,b.p8,b.p11,b.p12,b.p13,b.p14,b.p16,b.p17,b.r0,band.cc,za]
   ·linarith only[cross3,a8,w0,w1,w5,b.n0,b.n3,b.p8,b.p11,b.p12,b.p13,b.p14,b.p16,b.p17,b.r0,band.cc,za]
 have wf:=bill ⟨-67076932,-65015083,27532732,16636448,5830820,-22467268,7146023,-100000000,8536639,0,-38338361,23323278⟩ (by unfold EvenLine74.eligible;rw[if_pos rfl])
 norm_num[EvenLine74.total] at wf
 exfalso
 rcases band.uAA3 rfl with low|big|⟨hy,hz⟩|price
 ·rcases small low with h|h
  ·linarith only[a9,a7,wf,b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r2,gate.extra400,band.cap,band.cc,low,h]
  ·linarith only[a9,a7,wf,b.n1,b.n3,b.p8,b.p9,b.p11,b.p13,b.p14,b.p16,b.p17,b.r2,gate.extra400,band.cap,(band.cut32x73 rfl).1,h]
 ·rcases band.price32x73 rfl with h|h|⟨h,_⟩
  ·linarith only[big,h]
  ·linarith only[cross3,a8,ps,wf,b.n0,b.n1,b.n3,b.p8,b.p9,b.p11,b.p13,b.p14,b.p16,b.p17,b.r2,(band.cut32x73 rfl).1,h]
  ·linarith only[a9,a7,wf,b.n1,b.n3,b.p8,b.p9,b.p11,b.p13,b.p14,b.p16,b.p17,b.r2,gate.extra400,band.cap,(band.cut32x73 rfl).1,h]
 ·rcases band.extra32x71 rfl hy hz with h|h
  ·linarith only[a9,a7,wf,b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r2,gate.extra400,band.cc,hy,h,hz]
  ·linarith only[a9,a7,wf,b.n0,b.n1,b.n3,b.p9,b.p11,b.p13,b.p14,b.p16,b.p17,b.r0,b.r2,gate.extra400,band.cap,h]
 linarith only[a9,a7,wf,b.n1,b.n3,b.p8,b.p9,b.p11,b.p13,b.p14,b.p16,b.p17,b.r2,gate.extra400,band.cap,(band.cut32x73 rfl).1,price]
end ProximityPrize.SubmissionBinaryLower.T60
