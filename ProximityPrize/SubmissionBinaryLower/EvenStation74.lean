import ProximityPrize.SubmissionBinaryLower.EvenTotal74
import ProximityPrize.SubmissionBinaryLower.BranchP64Cert0x66
import ProximityPrize.SubmissionBinaryLower.BranchE32Cert0x66
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl ube ube.ubf
set_option maxHeartbeats 4500000
set_option maxRecDepth 6400

/-- At level 32 the even branch can use the derivative mass independently of the moving cuts. -/
theorem uDeG {x:ℕ→ℚ} {z back:ℚ} (b:Plain53 x z)
 (crossEven:1000000*x 1+2143824*x 4+1071734*x 5-1075335*x 6-123822*z<278682248951)
 (cross3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<281988000000)
 (w:uAYk 32 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (uDegree x) (yDegree x)
   (x 4+x 5) (x 5) (x 6) (x 8-z) z (x 15) (x 16) (x 17) (x 19)):
 195350≤z ∧ x 1+(x 4+x 5)≤106850+z ∧ 2*x 1+4*(x 4+x 5)<3*z+32500:=by
 simp only[uDegree,yDegree] at w
 obtain ⟨j,c,band,⟨flat,bill⟩,prices⟩:=w rfl
 have pg0:=prices ⟨224498208,107239096,-115101627,56126839,36880999,-64544320,-54025440,1456666,15043643,75076288,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,uCns⟩⟩
 have pg1:=prices ⟨164165031,107239096,-132001973,56126839,36880999,-64544320,-54025440,1456666,15043643,75076288,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,uCnt⟩⟩
 have pd0:=prices ⟨242476704,121227999,-119017821,63818651,42353644,-74781788,-61741178,1846465,17310661,91115891,0,5000000000,50,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,uCnp⟩⟩
 have ps:=prices ⟨49418186956,29640489420,-29692604089,15451326300,9270795820,-4918366499,-14215220104,0,3708318289,0,0,50000000000,100,0,0,0,0⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_left rfl];exact ⟨rfl,rfl,uDNb⟩⟩
 norm_num[Line53.total,Line53.offset] at pg0 pg1 pd0 ps
 cases flat
 ·have w0:=bill ⟨-41852423,-73778485,30609576,18914689,-9897803,-22842762,6800069,0,-10492696,10590105,10590105,-13776892⟩ (by unfold EvenLine74.eligible;rw[if_neg (by decide)];exact ⟨by decide,Or.inl rfl⟩)
  have w1:=bill ⟨-54475607,-88502303,32246323,18460210,6443582,-19576194,6786479,0,-18236899,18306049,18306049,-24351248⟩ (by unfold EvenLine74.eligible;rw[if_neg (by decide)];exact ⟨by decide,Or.inr (Or.inl rfl)⟩)
  have w5:=bill ⟨-51768206,-64728014,29585629,17102110,-7497531,-21547848,6517487,0,-10079672,10099577,10099577,-10653042⟩ (by unfold EvenLine74.eligible;rw[if_neg (by decide)];exact ⟨by decide,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))⟩)
  norm_num[EvenLine74.total] at w0 w1 w5
  refine ⟨?_,?_,?_⟩
  ·linarith only[b.n0,b.n3,b.p10,b.p11,b.p12,b.p13,b.p14,b.p15,b.p16,b.p17,b.r0,band.cap,band.cc,crossEven,pg0,ps,w1,w5]
  ·linarith only[b.n0,b.n1,b.n3,b.p10,b.p11,b.p12,b.p13,b.p14,b.p15,b.p16,b.p17,b.r0,band.cc,crossEven,ps,w0,w1]
  ·linarith only[b.n0,b.n3,b.p10,b.p11,b.p12,b.p13,b.p14,b.p15,b.p16,b.p17,b.p8,b.r0,b.r1,band.cc,cross3,crossEven,w5]
 have wf:=bill ⟨-67076932,-65015083,27532732,16636448,5830820,-22467268,7146023,-100000000,8536639,0,-38338361,23323278⟩ (by unfold EvenLine74.eligible;rw[if_pos rfl])
 norm_num[EvenLine74.total] at wf
 exfalso
 linarith only[b.n3,b.p11,b.p13,b.p16,b.p17,b.p9,b.r0,b.r3,(band.cut32x73 rfl).1,band.cap,band.cc,crossEven,pd0,pg0,pg1,ps,wf]
end ProximityPrize.SubmissionBinaryLower.T60
