import ProximityPrize.SubmissionBinaryLower.EvenTotal74
import ProximityPrize.SubmissionBinaryLower.BranchP64Cert0x66
import ProximityPrize.SubmissionBinaryLower.BranchE32Cert0x66
import ProximityPrize.SubmissionBinaryLower.SpRateF73
import ProximityPrize.SubmissionBinaryLower.BinPack29
import ProximityPrize.SubmissionBinaryLower.BinPack39
import ProximityPrize.SubmissionBinaryLower.FlatJoint71
import ProximityPrize.SubmissionBinaryLower.CubeLayer71
import ProximityPrize.SubmissionBinaryLower.HighLayer71
import ProximityPrize.SubmissionBinaryLower.EvenCuts47
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 24000000
set_option maxRecDepth 12000
section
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
end
section
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.ube
open ubf ubQ
open ubl ubY ucB
open ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ucl (uhd)
namespace ubf
theorem ulE {G H c:ℤ} (hd:H∣G) (hc:c=G-H*((G/H)%2)) (hg:H≤G) (hh:16≤H) :
 (G=0∧c=0)∨(G=H∧c=0)∨(G=2*H∧c=2*H)∨(G=3*H∧c=2*H)∨(G=4*H∧c=4*H)∨(5*H≤G∧(c=G∨c=G-H)):=by
 obtain ⟨m,rfl⟩:=hd
 rw[Int.mul_ediv_cancel_left m (by omega:H≠0)] at hc
 have mp:1≤m:=le_of_mul_le_mul_left (by simpa using hg: H*1≤H*m) (by omega:H>0)
 by_cases ml:m≤4
 ·interval_cases m <;> norm_num at hc ⊢ <;> omega
 have ge:=mul_le_mul_of_nonneg_left (by omega:5≤m) (by omega:0≤H)
 have h:m%2=0∨m%2=1:=by omega
 rcases h with hi|hi <;> rw[hi] at hc <;> simp only[mul_zero,mul_one] at hc <;> omega
theorem sep85 (x n:ℤ):(-n)+x≤0∨n+1+(-1)*x≤0:=by omega
theorem ubK (x:ℤ):x≤0∨1+(-1)*x≤0:=by omega
theorem hrA {k r e w a H G c b v i p T u z L xT:ℤ} (h:uba k r e w a H G c b v i p T u z L xT):4*v+(-3)*i+b+(-2)*k+w≤0:=by
 have h_0:=h.so;clear * - h_0;omega
theorem hrB {k r e w a H G c b v i p T u z L xT:ℤ} (h:uba k r e w a H G c b v i p T u z L xT):(-1)+i+v≤0:=by
 have h_0:=h.q.hv.2;clear * - h_0;omega
theorem hrC {k r e w a H G c b v i p T u z L xT:ℤ} (h:uba k r e w a H G c b v i p T u z L xT):(-1)*i≤0:=by
 have h_0:=h.q.hi;clear * - h_0;omega
theorem hrD {k r e w a H G c b v i p T u z L xT:ℤ} (h:uba k r e w a H G c b v i p T u z L xT):(-1)*T+2*u≤0:=by
 have ht:=h.pay.pole
 clear * - ht;omega
theorem hrE {k r e w a H G c b v i p T u z L xT:ℤ} (h:uba k r e w a H G c b v i p T u z L xT):v+(-1)*a≤0:=by
 have h_0:=h.q.hv.1;have h_1:=h.q.hv.2;have h_2:=h.q.hi;have h_3:=h.q.hv1;have h_4:=h.q.ha;have h_5:=h.q.hr;clear * - h_0 h_1 h_2 h_3 h_4 h_5;omega
theorem hrF {k r e w a H G c b v i p T u z L xT:ℤ} (h:uba k r e w a H G c b v i p T u z L xT):(-1)*v≤0:=by
 have h_0:=h.q.hv.1;clear * - h_0;omega
theorem hrG {k r e w a H G c b v i p T u z L xT:ℤ} (h:uba k r e w a H G c b v i p T u z L xT):b+(-1)*i≤0:=by
 have h_0:=h.bi;clear * - h_0;omega
theorem hrH {k r e w a H G c b v i p T u z L xT:ℤ} (h:uba k r e w a H G c b v i p T u z L xT):(-1)*T≤0:=by
 have ht:=h.pay.pole
 clear * - ht;omega
theorem hrI {k r e w a H G c b v i p T u z L xT:ℤ} (h:uba k r e w a H G c b v i p T u z L xT):(-1)+e≤0:=by
 have h_0:=h.q.he.2;clear * - h_0;omega
theorem hrJ {k r e w a H G c b v i p T u z L xT:ℤ} (h:uba k r e w a H G c b v i p T u z L xT):(-1)+u+v≤0:=by
 obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
 clear * - uv;omega
theorem hrK {k r e w a H G c b v i p T u z L xT:ℤ} (h:uba k r e w a H G c b v i p T u z L xT):(-1)*b≤0:=by
 have h_0:=h.b0;clear * - h_0;omega
theorem hrL {k r e w a H G c b v i p T u z L xT:ℤ} (h:uba k r e w a H G c b v i p T u z L xT):(-1)*H+(-1)*L≤0:=by
 have h_0:=h.q.hL;clear * - h_0;omega
theorem hrM {k r e w a H G c b v i p T u z L xT:ℤ} (h:uba k r e w a H G c b v i p T u z L xT):(-1)*u≤0:=by
 obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
 clear * - un;omega
theorem hrN {k r e w a H G c b v i p T u z L xT:ℤ} (h:uba k r e w a H G c b v i p T u z L xT):3*u+(-1)*a≤0:=by
 obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
 have h_1:=h.q.hv.1;clear * - av h_1;omega
theorem hrO {k r e w a H G c b v i p T u z L xT:ℤ} (h:uba k r e w a H G c b v i p T u z L xT):(-1)*z≤0:=by
 have h_0:=h.cz;clear * - h_0;omega
theorem hrP {k r e w a H G c b v i p T u z L xT:ℤ} (h:uba k r e w a H G c b v i p T u z L xT):(-1)*p≤0:=by
 have h_0:=h.pay.pos;clear * - h_0;omega
theorem hrQ {k r e w a H G c b v i p T u z L xT:ℤ} (h:uba k r e w a H G c b v i p T u z L xT):(-2)*H+(-1)*xT≤0:=by
 have h_0:=h.q.hX;clear * - h_0;omega
theorem hrR {k r e w a H G c b v i p T u z L xT:ℤ} (h:uba k r e w a H G c b v i p T u z L xT):(-1)*e≤0:=by
 have h_0:=h.q.he.1;clear * - h_0;omega
theorem hrS {k r e w a H G c b v i p T u z L xT:ℤ} (h:uba k r e w a H G c b v i p T u z L xT):(-1)*k+(-1)*i≤0:=by
 have h_0:=h.q.hK;clear * - h_0;omega
theorem hrT {k r e w a H G c b v i p T u z L xT:ℤ} (h:uba k r e w a H G c b v i p T u z L xT):e+(-1)*r≤0:=by
 obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
 clear * - re;omega
theorem hrU {k r e w a H G c b v i p T u z L xT:ℤ} (h:uba k r e w a H G c b v i p T u z L xT):(-1)*c≤0:=by
 have h_0:=h.q.hc;clear * - h_0;omega
theorem hrV {k r e w a H G c b v i p T u z L xT:ℤ} (h:uba k r e w a H G c b v i p T u z L xT):2*u+(-1)*r+(-1)*i≤0:=by
 obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
 clear * - ur;omega
theorem hrW {k r e w a H G c b v i p T u z L xT:ℤ} (h:uba k r e w a H G c b v i p T u z L xT):u+(-1)*k+(-1)*i≤0:=by
 obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
 clear * - um uk;omega
theorem hrX {k r e w a H G c b v i p T u z L xT:ℤ} (h:uba k r e w a H G c b v i p T u z L xT):v+(-1)*r≤0:=by
 have h_0:=h.q.hv.1;have h_1:=h.q.hv.2;have h_2:=h.q.hi;have h_3:=h.q.hv1;have h_4:=h.q.ha;have h_5:=h.q.hr;clear * - h_0 h_1 h_2 h_3 h_4 h_5;omega
theorem hrY {k r e w a H G c b v i p T u z L xT:ℤ} (h:uba k r e w a H G c b v i p T u z L xT):(-1)*a≤0:=by
 have h_0:=h.q.ha;clear * - h_0;omega
theorem hrZ {k r e w a H G c b v i p T u z L xT:ℤ} (h:uba k r e w a H G c b v i p T u z L xT):(-1)+u≤0:=by
 obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
 clear * - um uk;omega
theorem hra {k r e w a H G c b v i p T u z L xT:ℤ} (h:uba k r e w a H G c b v i p T u z L xT):2*w+(-1)*r+(-6)*i+(-4)*k≤0:=by
 have h_0:=h.q.hs;clear * - h_0;omega
theorem hrb {k r e w a H G c b v i p T u z L xT:ℤ} (h:uba k r e w a H G c b v i p T u z L xT):(-1)+a+(-2)*r+(-1)*i≤0:=by
 have h_0:=h.limit;clear * - h_0;omega
theorem hrc {k r e w a H G c b v i p T u z L xT:ℤ} (h:uba k r e w a H G c b v i p T u z L xT):(-1)*r≤0:=by
 have h_0:=h.q.hr;clear * - h_0;omega
theorem hrd {k r e w a H G c b v i p T u z L xT:ℤ} (h:uba k r e w a H G c b v i p T u z L xT):(2+(-1)*v≤0∨(v≤0∨((-1)+a≤0∧(1+(-1)*a≤0∧4+w+(-2)*k≤0)))):=by
 have h_0:=h.q.hv1;clear * - h_0;omega
theorem hre {k r e w a H G c b v i p T u z L xT:ℤ} (h:uba k r e w a H G c b v i p T u z L xT):(2+(-1)*v≤0∨(v≤0∨(((-1)+a≤0∧1+(-1)*a≤0)∧(4+w+(-2)*k≤0∧1+(-1)*r≤0)))):=by
 have h_0:=h.q.hv1;clear * - h_0;omega
theorem hrf {k r e w a H G c b v i p T u z L xT:ℤ} (h:uba k r e w a H G c b v i p T u z L xT):(T≤0∨v≤0):=by
 have ht:=h.pay.pole
 clear * - ht;omega
theorem hrg {k r e w a H G c b v i p T u z L xT:ℤ} (h:uba k r e w a H G c b v i p T u z L xT):(2+(-1)*v≤0∨(v≤0∨((-1)+a≤0∧(4+w+(-2)*k≤0∧1+(-1)*r≤0)))):=by
 have h_0:=h.q.hv1;clear * - h_0;omega
theorem hrh {k r e w a H G c b v i p T u z L xT:ℤ} (h:uba k r e w a H G c b v i p T u z L xT):(2+(-1)*v≤0∨(v≤0∨((-1)+a≤0∧4+w+(-2)*k≤0))):=by
 have h_0:=h.q.hv1;clear * - h_0;omega
theorem hri {k r e w a H G c b v i p T u z L xT:ℤ} (h:uba k r e w a H G c b v i p T u z L xT):(2+(-1)*v≤0∨(v≤0∨((-1)+a≤0∧1+(-1)*r≤0))):=by
 have h_0:=h.q.hv1;clear * - h_0;omega
theorem hrj {k r e w a H G c b v i p T u z L xT:ℤ} (h:uba k r e w a H G c b v i p T u z L xT):(2+(-1)*v≤0∨(v≤0∨((-1)+a≤0∧1+(-1)*a≤0))):=by
 have h_0:=h.q.hv1;clear * - h_0;omega
theorem hrk {k r e w a H G c b v i p T u z L xT:ℤ} (h:uba k r e w a H G c b v i p T u z L xT):(2+(-1)*v≤0∨(v≤0∨((-1)+a≤0∧(1+(-1)*a≤0∧1+(-1)*r≤0)))):=by
 have h_0:=h.q.hv1;clear * - h_0;omega
theorem hrl {k r e w a H G c b v i p T u z L xT:ℤ} (h:uba k r e w a H G c b v i p T u z L xT):(2+(-1)*v≤0∨(v≤0∨(-1)+a≤0)):=by
 have h_0:=h.q.hv1;clear * - h_0;omega
end ubf
end ProximityPrize.SubmissionBinaryLower.ube

namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem zPay0 {G H:ℤ} (hg:H≤G):H+(-1)*G≤0:=by omega
theorem zPay1 {G c:ℤ} (hg:1024≤G) (heq:(1024:ℤ)∣G) (hc:c=G-1024*((G/1024)%2)):(-1)*G+1024*(G/1024)≤0:=by omega
theorem zPay2 {G c:ℤ} (hg:1024≤G) (heq:(1024:ℤ)∣G) (hc:c=G-1024*((G/1024)%2)):(-1)*c+G+(-1024)*(G/1024)+2048*(G/1024/2)≤0:=by omega
theorem zPay3 {G c:ℤ} (hg:1024≤G) (heq:(1024:ℤ)∣G) (hc:c=G-1024*((G/1024)%2)):(-1024)+(-2)*c+G≤0:=by omega
theorem zPay4 {G c:ℤ} (hg:1024≤G) (heq:(1024:ℤ)∣G) (hc:c=G-1024*((G/1024)%2)):(-1024)+G+(-1)*c≤0:=by omega
theorem zPay5 {G c:ℤ} (hg:1024≤G) (heq:(1024:ℤ)∣G) (hc:c=G-1024*((G/1024)%2)):G+(-1024)*(G/1024)≤0:=by omega
theorem zPay6 {G c:ℤ} (hg:1024≤G) (heq:(1024:ℤ)∣G) (hc:c=G-1024*((G/1024)%2)):c+(-1)*G+1024*(G/1024)+(-2048)*(G/1024/2)≤0:=by omega
theorem zPay7 {G c:ℤ} (hg:128≤G) (heq:(128:ℤ)∣G) (hc:c=G-128*((G/128)%2)):(-1)*(G/128)+2*(G/128/2)≤0:=by omega
theorem zPay8 {G c:ℤ} (hg:128≤G) (heq:(128:ℤ)∣G) (hc:c=G-128*((G/128)%2)):(-1)*G+128*(G/128)≤0:=by omega
theorem zPay9 {G c:ℤ} (hg:128≤G) (heq:(128:ℤ)∣G) (hc:c=G-128*((G/128)%2)):(-1)*c+G+(-128)*(G/128)+256*(G/128/2)≤0:=by omega
theorem zPay10 {G c:ℤ} (hg:128≤G) (heq:(128:ℤ)∣G) (hc:c=G-128*((G/128)%2)):(-1)+(G/128)+(-2)*(G/128/2)≤0:=by omega
theorem zPay11 {G c:ℤ} (hg:128≤G) (heq:(128:ℤ)∣G) (hc:c=G-128*((G/128)%2)):(-128)+(-2)*c+G≤0:=by omega
theorem zPay12 {G c:ℤ} (hg:128≤G) (heq:(128:ℤ)∣G) (hc:c=G-128*((G/128)%2)):(-128)+G+(-1)*c≤0:=by omega
theorem zPay13 {G c:ℤ} (hg:128≤G) (heq:(128:ℤ)∣G) (hc:c=G-128*((G/128)%2)):1+(-1)*(G/128)≤0:=by omega
theorem zPay14 {G c:ℤ} (hg:128≤G) (heq:(128:ℤ)∣G) (hc:c=G-128*((G/128)%2)):G+(-128)*(G/128)≤0:=by omega
theorem zPay15 {G c:ℤ} (hg:128≤G) (heq:(128:ℤ)∣G) (hc:c=G-128*((G/128)%2)):c+(-1)*G+128*(G/128)+(-256)*(G/128/2)≤0:=by omega
theorem zPay16 {G c:ℤ} (hg:128≤G) (heq:(128:ℤ)∣G) (hc:c=G-128*((G/128)%2)):c+(-1)*G≤0:=by omega
theorem zPay17 {G c:ℤ} (hg:16≤G) (heq:(16:ℤ)∣G) (hc:c=G-16*((G/16)%2)):(-1)*(G/16/2)≤0:=by omega
theorem zPay18 {G c:ℤ} (hg:16≤G) (heq:(16:ℤ)∣G) (hc:c=G-16*((G/16)%2)):(-1)*G+16*(G/16)≤0:=by omega
theorem zPay19 {G c:ℤ} (hg:16≤G) (heq:(16:ℤ)∣G) (hc:c=G-16*((G/16)%2)):(-1)*c+G+(-16)*(G/16)+32*(G/16/2)≤0:=by omega
theorem zPay20 {G c:ℤ} (hg:16≤G) (heq:(16:ℤ)∣G) (hc:c=G-16*((G/16)%2)):(-1)+(G/16)+(-2)*(G/16/2)≤0:=by omega
theorem zPay21 {G c:ℤ} (hg:16≤G) (heq:(16:ℤ)∣G) (hc:c=G-16*((G/16)%2)):(-16)+(-2)*c+G≤0:=by omega
theorem zPay22 {G c:ℤ} (hg:16≤G) (heq:(16:ℤ)∣G) (hc:c=G-16*((G/16)%2)):(-16)+G+(-1)*c≤0:=by omega
theorem zPay23 {G c:ℤ} (hg:16≤G) (heq:(16:ℤ)∣G) (hc:c=G-16*((G/16)%2)):G+(-16)*(G/16)≤0:=by omega
theorem zPay24 {G c:ℤ} (hg:16≤G) (heq:(16:ℤ)∣G) (hc:c=G-16*((G/16)%2)):c+(-1)*G+16*(G/16)+(-32)*(G/16/2)≤0:=by omega
theorem zPay25 {G c:ℤ} (hg:16≤G) (heq:(16:ℤ)∣G) (hc:c=G-16*((G/16)%2)):c+(-1)*G≤0:=by omega
theorem zPay26 {G c:ℤ} (hg:256≤G) (heq:(256:ℤ)∣G) (hc:c=G-256*((G/256)%2)):(-1)*G+256*(G/256)≤0:=by omega
theorem zPay27 {G c:ℤ} (hg:256≤G) (heq:(256:ℤ)∣G) (hc:c=G-256*((G/256)%2)):(-1)*c+G+(-256)*(G/256)+512*(G/256/2)≤0:=by omega
theorem zPay28 {G c:ℤ} (hg:256≤G) (heq:(256:ℤ)∣G) (hc:c=G-256*((G/256)%2)):(-1)+(G/256)+(-2)*(G/256/2)≤0:=by omega
theorem zPay29 {G c:ℤ} (hg:256≤G) (heq:(256:ℤ)∣G) (hc:c=G-256*((G/256)%2)):(-256)+(-2)*c+G≤0:=by omega
theorem zPay30 {G c:ℤ} (hg:256≤G) (heq:(256:ℤ)∣G) (hc:c=G-256*((G/256)%2)):(-256)+G+(-1)*c≤0:=by omega
theorem zPay31 {G c:ℤ} (hg:256≤G) (heq:(256:ℤ)∣G) (hc:c=G-256*((G/256)%2)):G+(-256)*(G/256)≤0:=by omega
theorem zPay32 {G c:ℤ} (hg:256≤G) (heq:(256:ℤ)∣G) (hc:c=G-256*((G/256)%2)):c+(-1)*G+256*(G/256)+(-512)*(G/256/2)≤0:=by omega
theorem zPay33 {G c:ℤ} (hg:32≤G) (heq:(32:ℤ)∣G) (hc:c=G-32*((G/32)%2)):(-1)*(G/32)+2*(G/32/2)≤0:=by omega
theorem zPay34 {G c:ℤ} (hg:32≤G) (heq:(32:ℤ)∣G) (hc:c=G-32*((G/32)%2)):(-1)*(G/32/2)≤0:=by omega
theorem zPay35 {G c:ℤ} (hg:32≤G) (heq:(32:ℤ)∣G) (hc:c=G-32*((G/32)%2)):(-1)*G+32*(G/32)≤0:=by omega
theorem zPay36 {G c:ℤ} (hg:32≤G) (heq:(32:ℤ)∣G) (hc:c=G-32*((G/32)%2)):(-1)*c+G+(-32)*(G/32)+64*(G/32/2)≤0:=by omega
theorem zPay37 {G c:ℤ} (hg:32≤G) (heq:(32:ℤ)∣G) (hc:c=G-32*((G/32)%2)):(-1)+(G/32)+(-2)*(G/32/2)≤0:=by omega
theorem zPay38 {G c:ℤ} (hg:32≤G) (heq:(32:ℤ)∣G) (hc:c=G-32*((G/32)%2)):(-32)+(-2)*c+G≤0:=by omega
theorem zPay39 {G c:ℤ} (hg:32≤G) (heq:(32:ℤ)∣G) (hc:c=G-32*((G/32)%2)):(-32)+G+(-1)*c≤0:=by omega
theorem zPay40 {G c:ℤ} (hg:32≤G) (heq:(32:ℤ)∣G) (hc:c=G-32*((G/32)%2)):1+(-1)*(G/32)≤0:=by omega
theorem zPay41 {G c:ℤ} (hg:32≤G) (heq:(32:ℤ)∣G) (hc:c=G-32*((G/32)%2)):G+(-32)*(G/32)≤0:=by omega
theorem zPay42 {G c:ℤ} (hg:32≤G) (heq:(32:ℤ)∣G) (hc:c=G-32*((G/32)%2)):c+(-1)*G+32*(G/32)+(-64)*(G/32/2)≤0:=by omega
theorem zPay43 {G c:ℤ} (hg:32≤G) (heq:(32:ℤ)∣G) (hc:c=G-32*((G/32)%2)):c+(-1)*G≤0:=by omega
theorem zPay44 {G c:ℤ} (hg:512≤G) (heq:(512:ℤ)∣G) (hc:c=G-512*((G/512)%2)):(-1)*G+512*(G/512)≤0:=by omega
theorem zPay45 {G c:ℤ} (hg:512≤G) (heq:(512:ℤ)∣G) (hc:c=G-512*((G/512)%2)):(-1)*c+G+(-512)*(G/512)+1024*(G/512/2)≤0:=by omega
theorem zPay46 {G c:ℤ} (hg:512≤G) (heq:(512:ℤ)∣G) (hc:c=G-512*((G/512)%2)):(-512)+(-2)*c+G≤0:=by omega
theorem zPay47 {G c:ℤ} (hg:512≤G) (heq:(512:ℤ)∣G) (hc:c=G-512*((G/512)%2)):(-512)+G+(-1)*c≤0:=by omega
theorem zPay48 {G c:ℤ} (hg:512≤G) (heq:(512:ℤ)∣G) (hc:c=G-512*((G/512)%2)):G+(-512)*(G/512)≤0:=by omega
theorem zPay49 {G c:ℤ} (hg:512≤G) (heq:(512:ℤ)∣G) (hc:c=G-512*((G/512)%2)):c+(-1)*G+512*(G/512)+(-1024)*(G/512/2)≤0:=by omega
theorem zPay50 {G c:ℤ} (hg:64≤G) (heq:(64:ℤ)∣G) (hc:c=G-64*((G/64)%2)):(-1)*G+64*(G/64)≤0:=by omega
theorem zPay51 {G c:ℤ} (hg:64≤G) (heq:(64:ℤ)∣G) (hc:c=G-64*((G/64)%2)):(-1)*c+G+(-64)*(G/64)+128*(G/64/2)≤0:=by omega
theorem zPay52 {G c:ℤ} (hg:64≤G) (heq:(64:ℤ)∣G) (hc:c=G-64*((G/64)%2)):(-1)+(G/64)+(-2)*(G/64/2)≤0:=by omega
theorem zPay53 {G c:ℤ} (hg:64≤G) (heq:(64:ℤ)∣G) (hc:c=G-64*((G/64)%2)):(-64)+(-2)*c+G≤0:=by omega
theorem zPay54 {G c:ℤ} (hg:64≤G) (heq:(64:ℤ)∣G) (hc:c=G-64*((G/64)%2)):(-64)+G+(-1)*c≤0:=by omega
theorem zPay55 {G c:ℤ} (hg:64≤G) (heq:(64:ℤ)∣G) (hc:c=G-64*((G/64)%2)):G+(-64)*(G/64)≤0:=by omega
theorem zPay56 {G c:ℤ} (hg:64≤G) (heq:(64:ℤ)∣G) (hc:c=G-64*((G/64)%2)):c+(-1)*G+64*(G/64)+(-128)*(G/64/2)≤0:=by omega
theorem zPay57 {T u v a k i r:ℤ} (ht:0≤T∧T%2=0∧(T>0 → v=0)∧(u=0∨(u=1∧3≤a∧1≤k+i∧2≤r+i)) ∧ (u=1 → T%4=2)∧(u=0 → T%4=0)):(-1)*(T/4)≤0:=by omega
theorem zPay58 {T u v a k i r:ℤ} (ht:0≤T∧T%2=0∧(T>0 → v=0)∧(u=0∨(u=1∧3≤a∧1≤k+i∧2≤r+i)) ∧ (u=1 → T%4=2)∧(u=0 → T%4=0)):(-1)*T+4*(T/4)+2*u≤0:=by omega
theorem zPay59 {T u v a k i r:ℤ} (ht:0≤T∧T%2=0∧(T>0 → v=0)∧(u=0∨(u=1∧3≤a∧1≤k+i∧2≤r+i)) ∧ (u=1 → T%4=2)∧(u=0 → T%4=0)):T+(-4)*(T/4)+(-2)*u≤0:=by omega
theorem zPay60 {c:ℤ} (h:c=0):(-1)*c≤0:=by omega
theorem zPay61 {r e:ℤ} (hp:(r-e)%2=0):(-1)*r+e+2*((r-e)/2)≤0:=by omega
theorem zPay62 {r e:ℤ} (hp:(r-e)%2=0):r+(-1)*e+(-2)*((r-e)/2)≤0:=by omega
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
section
section UnitNativeEven53
namespace ProximityPrize.SubmissionBinaryLower.ucG
open Polynomial ubl ubY ucB ubQ ube
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
open ucw
set_option maxHeartbeats 1500000
set_option maxRecDepth 5200
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend jK
local notation "emb" => (algebraMap BF64 K)
attribute [local irreducible] Ndom
noncomputable section
section
section NewGrid
variable {F:Type} [Field F] {S:Source F} {a b p:F[X]}
private theorem mid47 (f:Frame S 256 8192 a b p)
  (lo:4096< S.U.natDegree) (hi:S.U.natDegree<4480):
  Cut S ((8192+3*S.U.natDegree)/5):=by
 have t:=f.top
 have cc:S.e.natDegree+max S.e.natDegree p.natDegree≤33:=by omega
 by_cases small:S.e.natDegree=16
 ·by_cases eq:S.U.natDegree=4224
  ·have step:S.U.natDegree=256*S.e.natDegree+128:=by omega
   obtain ⟨u,v⟩:=f.axes rfl step cc
   apply grid u v (flat S) 1 3 0 127 6 _ (by decide)
    (by rw[f.len];decide)
   ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
    dsimp only at eq
    ext<;>dsimp only<;>omega
   ·omega
   ·decide
  ·have step:S.U.natDegree=256*S.e.natDegree+256:=by omega
   obtain ⟨u,v⟩:=f.axes rfl step cc
   apply grid u v (flat S) 1 3 0 127 6 _ (by decide)
    (by rw[f.len];decide)
   ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
    dsimp only at eq
    ext<;>dsimp only<;>omega
   ·omega
   ·decide
 ·let T:=S.U.natDegree-256*S.e.natDegree
  have low:512≤ T:=by unfold T;omega
  have high:T≤4352:=by unfold T;omega
  have step:S.U.natDegree=256*S.e.natDegree+T:=by unfold T;omega
  obtain ⟨u,v⟩:=f.axes rfl step cc
  apply grid u v (flat S) 2 1 0 330 5 _ (by decide)
   (by rw[f.len];decide)
  ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
   dsimp only at eq
   have hj:j.val=0∨j.val=1:=by omega
   have hj':j'.val=0∨j'.val=1:=by omega
   rcases hj with hj|hj<;>rcases hj' with hj'|hj' <;>
    simp only[hj,hj',zero_mul,one_mul] at eq<;>ext<;>dsimp only<;>omega
  ·omega
  ·decide
end NewGrid
structure Caps47 (H z y m:ℤ):Prop extends Caps46 H z y m where
 level16_64:H=16→31000≤y∨192*m≤2097152+67*y
 level64_47:H=64→(y≤8320∧5*m≤8192+3*y)∨65536+z≤8*y
 level32_51:H=32→y≤15744→384*m≤2097152+16*z+131*y
variable {D:ubN} {s:ubh D} {p q:K[X]} {R T:E}
private theorem uAkU (j i:ℕ) (h:((2^j:ℕ):ℤ)=((2^i:ℕ):ℤ)):j=i:=by
 have x:(2:ℕ)^j=2^i:=by exact_mod_cast h
 exact Nat.pow_right_injective (by decide:2>(1:ℕ)) x
theorem caps47 (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (j:ℕ) (J e:K[X]) (jn:J≠0) (en:e≠0)
  (gd:A.secondG B=J^(2^j)) (ed:B.den=e^(2^j))
  (num:2^j*J.natDegree=524288+B.den.natDegree)
  (sites:Finset L):
  let U:=alphaY (C A.eta) B.num B.den
  Caps47 ((2^j:ℕ):ℤ) (B.den.natDegree:ℤ) (U.natDegree:ℤ)
   (Mass (A.secondG B) U sites):=by
 intro U
 refine ⟨caps46 A B j J e jn en gd ed num sites,?_,?_,?_⟩
 ·intro hh
  have h4:j=4:=uAkU _ 4 hh
  subst j
  exact uCRN A B J e jn en gd ed num sites
 ·intro hh
  have h6:j=6:=uAkU _ 6 hh
  subst j
  obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 6 J e jn en gd ed num sites low6 high6 8192
   (by decide) (udv emb low6 7 ujt.1 ujt.2) split6
  change S.U.natDegree=U.natDegree at dy
  change ∀ M:ℕ,Witness S M→Mass (A.secondG B) U sites≤(M:ℤ) at bound
  by_cases large:65536+B.den.natDegree≤8*U.natDegree
  ·exact .inr (by omega)
  have old:=(caps46 A B 6 J e jn en gd ed num sites).level64_46 (by decide)
  change ((U.natDegree:ℤ)≤8320∧3*Mass (A.secondG B) U sites≤8448+(U.natDegree:ℤ))∨65536+(B.den.natDegree:ℤ)≤8*(U.natDegree:ℤ) at old
  refine .inl ⟨by omega,?_⟩
  by_cases sm:S.U.natDegree≤4096
  ·have:=bound _ (f.witness (f.direct _ le_rfl))
   omega
  by_cases md:S.U.natDegree<4480
  ·have:=bound _ (f.witness (mid47 f (by omega) md))
   omega
  omega
 ·intro hh hy
  have h5:j=5:=uAkU _ 5 hh
  subst j
  obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 5 J e jn en gd ed num sites low5 high5 16384
   (by decide) (udv emb low5 6 unQ.1 unQ.2) split5
  change S.U.natDegree=U.natDegree at dy
  change ∀ M:ℕ,Witness S M→Mass (A.secondG B) U sites≤(M:ℤ) at bound
  have t:S.U.natDegree=max (128*S.e.natDegree+64) (128*a.natDegree):=f.top
  by_cases sm:S.U.natDegree≤8192
  ·have:=bound _ (f.witness (f.direct _ le_rfl))
   omega
  have j0:S.J.natDegree=S.e.natDegree+16384:=f.jd
  let c:=S.e.natDegree+S.U.natDegree/128
  let M:=(S.J.natDegree+S.U.natDegree+3*c)/3
  have q:=f.smallSquare c (3*c) M
   (by unfold c;omega) (by unfold c;omega) (by unfold c;omega)
   (by decide) (by unfold M;omega) (by omega)
  have:=bound _ (f.witness q)
  unfold M c at this
  omega
end
end
end ProximityPrize.SubmissionBinaryLower.ucG
namespace ProximityPrize.SubmissionBinaryLower.ucl
open Polynomial ubl ubY ucB ubQ
open ufC ube BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 4500000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend (algebraMap K L)
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
section
private theorem uCbX (data:A.TerminalData B r) (x:L) (m:ℤ) {kind:TerminalSiteKind}
 (site:TerminalSiteAt D x kind) (pr:TerminalPointRows kind (data.pointNumbers x m)):
 let n:=data.pointNumbers x m
 0<n.secondNumerator → n.finalSource=0 → 0<n.firstNumerator → n.initialSource=0:=by
 intro n hg hz ha
 have away:kind.isNode=0:=by
  have node:=pr.originY1
  change kind.isNode=1 → n.finalSource=(if 0<n.secondNumerator then 1 else 0) at node
  rw[if_pos hg,hz] at node
  have cases0:kind.isNode=0∨kind.isNode=1:=by cases kind <;> decide
  omega
 have loc:Ndom*A.layer.den^4=(C A.gamma)^4*A.Y+A.G^4:=A.layer.locator
 have cp:IsCoprime A.G A.layer.den:=by
  obtain ⟨u,v,h⟩:=A.layer.coprime
  let iv:=C A.gamma⁻¹
  have unit:iv*C A.gamma=1:=by rw[show iv=C A.gamma⁻¹ from rfl,←C_mul,inv_mul_cancel₀ A.gamma_ne,map_one]
  refine ⟨u*iv,v-u*iv*A.nu,?_⟩
  unfold NativeAlphaData.G alphaG
  calc
   _=u*(iv*C A.gamma)*A.layer.num+v*A.layer.den:=by ring
   _=_:=by rw[unit,mul_one,h]
 have mn:Ndom≠0:=by
  intro z
  have h:=ucP.udu
  rw[z,natDegree_zero] at h
  omega
 have O:ord x (ext (planeMap Ndom))=0:=site.site_values.1.trans away
 change 0<ord x (ext (planeMap A.G)) at ha
 change ord x (ext (planeMap A.Y))=0
 rw[ucj] at ha O ⊢
 have gm:(A.G.map jK).eval x=0:=by
  by_contra nx
  rw[rootMultiplicity_eq_zero nx,Nat.cast_zero] at ha
  exact lt_irrefl _ ha
 have dm:(A.layer.den.map jK).eval x≠0:=by
  intro en
  obtain ⟨u,v,h⟩:=cp.map (Polynomial.mapRingHom jK)
  have H:=congrArg (eval x) h
  change (u*A.G.map jK+v*A.layer.den.map jK).eval x=(1:L[X]).eval x at H
  simp only[eval_add,eval_mul,eval_one,gm,en,mul_zero,add_zero] at H
  exact zero_ne_one H
 have mm:(Ndom.map jK).eval x≠0:=by
  intro z
  have u:=(rootMultiplicity_pos ((Polynomial.map_ne_zero_iff (jK).injective).mpr mn)).mpr z
  omega
 have ym:(A.Y.map jK).eval x≠0:=by
  intro z
  have H:=congrArg (fun p:K[X]=> (p.map jK).eval x) loc
  simp only[Polynomial.map_mul,Polynomial.map_add,Polynomial.map_pow,eval_mul,eval_pow,eval_add,
   z,gm,mul_zero,zero_pow (by decide:(4:ℕ)≠0),add_zero] at H
  exact mul_ne_zero mm (pow_ne_zero 4 dm) H
 rw[rootMultiplicity_eq_zero ym,Nat.cast_zero]
def u9V (x:ℕ→ℚ) (z db dt back δ:ℚ):Prop:=
 ∃P:ℤ,ubf.uwV P∧
  (32≤P ∧ T60.uAYk P db dt back δ (x 14) ((x 18-x 19)/2) (x 10) (uDegree x) (yDegree x)
   (x 4+x 5) (x 5) (x 6) (x 8-z) z (x 15) (x 16) (x 17) (x 19)) ∧
  ubf.upH .even P db dt back δ (x 14) ((x 18-x 19)/2) (x 10) (uDegree x) (yDegree x)
   (x 4+x 5) (x 5) (x 6) (x 8-z)
theorem uCA6 (data:A.TerminalData B r) (input:NativeInputs A r)
  (cut pole T₀:K[X]) (cn:cut≠0) (pn:pole≠0) (tn:T₀≠0) (moved:um0 data cut pole T₀)
  (j:ℕ) (level:4≤j) (large:32≤((2^j:ℕ):ℤ))
  (J e:K[X]) (Jn:J≠0) (en:e≠0) (df:(J*e).derivative≠0)
  (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j))
  (hpower:uADC data j) (dr74:rationalDerivative (rho data)=0)
  : u9V (terminalCoordinates A B r)
   ((uby.denominator (D.gj 2)).natDegree:ℚ) cut.natDegree pole.natDegree
   (ujD D cut pole) T₀.natDegree:=by
 let H:=((2^j:ℕ):ℤ)
 let g:=ext (planeMap (A.secondG B))
 let rv:=ext R
 let k:=ext A.terminalK
 let d:=ext (A.terminalD B)
 let y:=ext (A.terminalY B)
 let lead:=planeMap (D.gj 2)
 let db:=ext (planeMap cut)
 let dt:=ext (planeMap pole)
 let ds:=ext (planeMap T₀)
 let sites:Finset L:=((
  ((((terminalSupport g ∪ terminalSupport rv) ∪ (terminalSupport k ∪ terminalSupport d)) ∪
   (terminalSupport y ∪ (uil D ∪ ui8 D))) ∪ terminalSupport (ext lead)) ∪
   ((D.gj 2).map jK).roots.toFinset) ∪ terminalSupport db) ∪ (terminalSupport dt ∪ terminalSupport ds) ∪
   (terminalSupport (ext A.layer.next) ∪ terminalSupport (T60.ur9 A))
 let joint:=ucG.Mass (A.secondG B) (alphaY (C A.eta) B.num B.den) sites
 have num43:2^j*J.natDegree=524288+B.den.natDegree:=by
  have d:=(A.uln B input.bn input.width).2
  rw[gPow,natDegree_pow] at d
  exact d
 have sds:terminalSupport ds ⊆ sites:=by intro x hx;simp only[sites,Finset.mem_union,hx,true_or,or_true]
 have dgds:spatialDegree ds=T₀.natDegree:=by rw[uec jK _ (plane_ne tn)]; exact spatialDegree_algebraMap _
 have sdb:terminalSupport db ⊆ sites:=by intro x hx;simp only[sites,Finset.mem_union,hx,true_or,or_true]
 have sdt:terminalSupport dt ⊆ sites:=by intro x hx;simp only[sites,Finset.mem_union,hx,true_or,or_true]
 have dgdb:spatialDegree db=cut.natDegree:=by rw[uec jK _ (plane_ne cn)]; exact spatialDegree_algebraMap _
 have dgdt:spatialDegree dt=pole.natDegree:=by rw[uec jK _ (plane_ne pn)]; exact spatialDegree_algebraMap _
 have sg:terminalSupport g ⊆ sites:=by intro x hx; simp only[sites,Finset.mem_union,hx,true_or,or_true]
 have sr:terminalSupport rv ⊆ sites:=by intro x hx; simp only[sites,Finset.mem_union,hx,true_or,or_true]
 have sk:terminalSupport k ⊆ sites:=by intro x hx; simp only[sites,Finset.mem_union,hx,true_or,or_true]
 have sd:terminalSupport d ⊆ sites:=by intro x hx; simp only[sites,Finset.mem_union,hx,true_or,or_true]
 have sy:terminalSupport y ⊆ sites:=by intro x hx; simp only[sites,Finset.mem_union,hx,true_or,or_true]
 have sv:uil D ⊆ sites:=by intro x hx; simp only[sites,Finset.mem_union,hx,true_or,or_true]
 have sb:ui8 D ⊆ sites:=by intro x hx; simp only[sites,Finset.mem_union,hx,true_or,or_true]
 have sa:terminalSupport (ext lead) ⊆ sites:=by intro x hx; simp only[sites,Finset.mem_union,hx,true_or,or_true]
 let odd (x:L):=ord x (ext lead)%2
 have osum:(∑ x∈sites,odd x)=((uby.denominator (D.gj 2)).natDegree:ℤ):=by
  have h:=unq jK (D.gj 2) D.ucc sites (by intro x hx;simp only[sites,Finset.mem_union,hx,true_or,or_true])
  rw[h,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  dsimp only[odd,lead]
  rw[ucj]; omega
 have asum:(∑ x∈sites,ord x (ext lead))=((D.gj 2).natDegree:ℤ):=by
  rw[ucW (ext lead) sites sa,uec jK lead (plane_ne D.ucc)]
  exact spatialDegree_algebraMap _
 have bd:(∑x∈sites,(uhB D cut pole x:ℤ))≤(ujD D cut pole:ℤ):=by exact_mod_cast usT D cut pole sites
 have low:=umP D sites
 have charge:=u09 A B j J e Jn en df gPow dPow sites
 obtain ⟨hg,hk,hy,hr,hd⟩:=utx data input.bn input.qn input.q2 input.width
 obtain ⟨mn,dz,dy,dc⟩:=uAXL A B input.bn input.width j J e gPow dPow sites
 have caps:=ucG.usJ A B j J e Jn en gPow dPow num43 sites
 have extraFlat71:=ucG.uASU
   (fun f h y=>ucG.uADG.uATX (algebraMap BF64 _) f h y)
   A B j J e Jn en df gPow dPow num43 sites
 have levels:=(ubf.uASd j H rfl large).1
 let U:=spatialDegree A.P+spatialDegree B.next+((alphaY (C A.eta) B.num B.den).natDegree:ℤ)
 have later (P:ℤ) (d':ubf.Line53) (lev:ubf.ubJ P H)
   (eligible:ubf.ub6 .even P d') (x:L) (_:x∈sites):
   0≤d'.val (ord x k-2*ord x db-ord x dt) (2*ord x d+ord x y-ord x db-ord x dt-ord x ds)
    (ord x y) (ord x g-ord x rv+ord x db-ord x ds) (ord x (ext lead)-odd x-d'.offset*ord x dt) (ord x g)
    (uf0 j J x) (uem D x) (udQ D x) (ucY D x)
    (uhB D cut pole x:ℤ) (2*ord x ds) 0 0 0 0 (if 0<ord x g then ord x y else 0):=by
  obtain ⟨kind,atSite⟩:=ujT D input.cap x
  obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
   input.Tn input.norm input.width input.cap input.primitive x atSite
  obtain ⟨_,ai,av⟩:=atSite.site_values
  let n:=data.pointNumbers x m
  change TerminalPointRows kind n at pr
  have hg:=uk9 j J Jn x
  have hz:=uk9 j e en x
  dsimp only at hg hz
  rw[← gPow] at hg
  rw[← dPow] at hz
  have hGdiv:H∣n.secondNumerator:=Int.dvd_iff_emod_eq_zero.mpr hg.2.1
  have hzdiv:H∣n.secondDenominator:=Int.dvd_iff_emod_eq_zero.mpr hz.2.1
  have hc:uf0 j J x=n.secondNumerator-H*((n.secondNumerator/H)%2):=by
   change uf0 j J x =
    ord x (ext (planeMap (A.secondG B)))-H*(ord x (ext (planeMap (A.secondG B)))/H % 2)
   have hd':((2^j:ℕ):ℤ)∣ord x (ext (planeMap (A.secondG B))):=hGdiv
   dsimp only[H]
   rw[hg.2.2.1,mul_sub,Int.mul_ediv_cancel' hd']
  have km:H∣2*(n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+
    (n.secondNumerator-n.firstDirection)):=by
   have h:=hpower x m pr
   dsimp only at h
   rw[show 2*(n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+
    (n.secondNumerator-n.firstDirection)) =
    2*(n.secondDenominator+n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+
    (n.secondNumerator-n.firstDirection))-2*n.secondDenominator by ring]
   exact dvd_sub h (dvd_mul_of_dvd_right hzdiv 2)
  rw[ai,av]
  have bcz:kind=.zero → uem D x=0:=by intro h;subst kind;exact up1 atSite
  obtain ⟨hh,h16,_,_⟩:=H_properties j level
  have one:=uAjE (D:=D) x
  rw[ai] at one
  have one0:0≤uem D x:=by unfold uem;split<;>decide
  have hs:=data.S_order_lower A B input.p0 input.bn input.qn input.p2 input.q2 input.r2
   input.Tn input.norm input.cap input.primitive x
  rw[ai,av] at hs
  have direct:=data.uso input.p0 input.bn input.qn input.p2 input.q2 input.r2 input.Tn
   input.norm input.width input.cap input.primitive x atSite cut pole pr
  have ticket:=data.utH input.p2 input.q2 input.r2 cut pole x atSite pr input.bn input.qn direct
  have valid:=eligible.2.2.2
  rw[ite_eq_left rfl] at valid
  obtain ⟨dz',_,good⟩:=valid
  have val:=(moved x m kind atSite pr).even53 pr one0 one bcz hs (Int.natCast_nonneg _) ticket
   hh h16 hGdiv hc km dz' lev good (uCbX data x m atSite pr)
  simp only[ubf.Line53.atSite,ubf.Line53.val,dz',zero_mul] at val ⊢
  exact val
 have claim:=ubf.uBTM (db:=(cut.natDegree:ℤ)) (dt:=(pole.natDegree:ℤ))
  (δ:=(T₀.natDegree:ℤ)) (R:=spatialDegree R) (U:=U) (b:=(D.n1:ℤ)) (v:=(D.n3:ℤ))
  (a:=((D.gj 2).natDegree:ℤ)-((uby.denominator (D.gj 2)).natDegree:ℤ))
  (S:=0) (x:=0) («L»:=0) caps extraFlat71 (by positivity) mn charge (by simp;positivity) dz dy dc
  (dvd_zero _) hk low bd (Or.inr rfl) (by simp[ubf.Fee53]) (by
   intro P d' lev eligible
   have valid:=eligible.2.2.2
   rw[ite_eq_left rfl] at valid
   have total:=Finset.sum_nonneg (later P d' lev eligible)
   have zero:=valid.1
   simp only[ubf.Line53.val,zero,zero_mul,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    ucW g sites sg,ucW rv sites sr,ucW k sites sk,
    ucW d sites sd,ucW y sites sy,uo9 D input.cap sites sv,
    urE D sites sb,osum,asum,ucW db sites sdb,ucW dt sites sdt,
    ucW ds sites sds,dgdb,dgdt,dgds,Finset.sum_const_zero] at total ⊢
   rw[hg,hy,hr,hd] at total
   exact total)
 unfold U at claim
 push_cast at claim
 rw[uqq (A:=A) (B:=B) (r:=r),
  umx (A:=A) (B:=B) (r:=r),
  u5t (A:=A) (B:=B) (r:=r)] at claim
 simp only[terminalCoordinates] at claim
 push_cast at claim
 refine ⟨min H 2048,levels,⟨le_min large (by decide),?_⟩,?_⟩
 ·intro hp
  have hj:j=5:=by
   have val:H=32:=by omega
   have pow:(2:ℕ)^j=2^5:=by exact_mod_cast (show ((2^j:ℕ):ℤ)=((2^5:ℕ):ℤ) from val)
   exact Nat.pow_right_injective (by decide:2>(1:ℕ)) pow
  subst j
  have sf:terminalSupport (ext A.layer.next)⊆sites:=by intro x hx;simp only[sites,Finset.mem_union,hx,true_or,or_true]
  have st:terminalSupport (T60.ur9 A)⊆sites:=by intro x hx;simp only[sites,Finset.mem_union,hx,true_or,or_true]
  have fees:=T60.fees74 data input J e Jn en gPow dPow hpower dr74 sites sg sr sk sd sy sv sb sf st asum osum
  push_cast at fees
  rw[uqq (A:=A) (B:=B) (r:=r),umx (A:=A) (B:=B) (r:=r)] at fees
  rw[u5t (A:=A) (B:=B) (r:=r)] at fees
  refine ⟨_,_,claim.1,?_,claim.2.2⟩
  simp only[terminalCoordinates] at fees ⊢
  push_cast at fees ⊢
  exact fees
 simp only[terminalCoordinates]
 push_cast
 exact ⟨_,_,_,_,claim⟩
theorem uDiY (data:A.TerminalData B r) (input:NativeInputs A r)
  (cut pole T₀:K[X]) (cn:cut≠0) (pn:pole≠0) (tn:T₀≠0) (moved:um0 data cut pole T₀)
  (j:ℕ) (level:4≤ j)
  (J e:K[X]) (Jn:J≠0) (en:e≠0) (df:(J*e).derivative≠0)
  (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j))
  (f:EL) (hf:rho data=f^(2^(j-2))) (hdr:rationalDerivative f=0):
  u9W (terminalCoordinates A B r)
   ((uby.denominator (D.gj 2)).natDegree:ℚ) ∨
  u9V (terminalCoordinates A B r)
   ((uby.denominator (D.gj 2)).natDegree:ℚ) cut.natDegree pole.natDegree
   (ujD D cut pole) T₀.natDegree:=by
 have fn:f≠0:=by
  intro z
  exact rho_ne data (by rw[hf,z,zero_pow (by positivity)])
 have he:uADC data j:=by
  have fe: ∀ x:L,ord x f % 2=0:=
   (utr f fn).2.2.2.2.2.1 hdr
  intro x m kind pr
  dsimp only
  have hr:=rho_order data x m pr
  dsimp only at hr
  have pow:(2:ℕ)^j=2^(j-2)*4:=by
   rw[← show (2:ℕ)^2=4 by decide,← pow_add,Nat.sub_add_cancel (by omega)]
  obtain ⟨v,hv⟩:=Int.dvd_iff_emod_eq_zero.mpr (fe x)
  rw[← hr,hf,ord_pow x fn,pow,hv]
  exact ⟨v,by push_cast;ring⟩
 have ge:16≤((2^j:ℕ):ℤ):=by
  have h:(2:ℕ)^4≤2^j:=Nat.pow_le_pow_right (by decide) level
  exact_mod_cast h
 by_cases sm:j=4
 ·subst j
  left
  obtain ⟨f₈,sq⟩:=(uh9 f).mp hdr
  have f8n:f₈≠0:=by intro z;apply fn;rw[sq,z];simp
  have hf8:rho data=f₈^8:=by rw[hf,sq,←pow_mul];rfl
  have pay72:=uCBD data input (Or.inr ge) J e Jn en df gPow dPow he f₈ f8n hf8
  by_cases dz:rationalDerivative f₈=0
  ·left
   exact pay72 false (by simp [dz]) 202568 113359 84205 16375 54000 25000 44250 0 18125 0 0 (by decide) (by simp)
    (by decide) (by decide) 0 0 (fun _=>by simp)
    (fun st=>by simpa only[sub_eq_add_neg,neg_mul,one_mul,zero_mul,neg_zero,add_zero,zero_add] using uCBL st)
  right
  have row:=pay72 true (by simp [dz])
  by_cases large:31600 ≤ yDegree (terminalCoordinates A B r)
  ·right;right
   refine ⟨large,?_⟩
   exact row 3205167044 1602654522 1526070290 882150250 374611750 1063414000 471285750 48337000 90631875 229600750 1836806000 (by decide) (by simp) (by decide) (by decide)
     0 0 (fun _=>by simp)
     (fun st=>by simpa only[sub_eq_add_neg,neg_mul,one_mul,zero_mul,neg_zero,add_zero] using uCBE st)
  have num:2^4*J.natDegree=524288+B.den.natDegree:=by
   have d:=(A.uln B input.bn input.width).2
   rw[gPow,natDegree_pow] at d
   exact d
  by_cases mid:15232 ≤ yDegree (terminalCoordinates A B r)
  ·right
   left
   refine ⟨mid,?_⟩
   refine row 9178672 4589904 4415204 2397478 1215826 2613304 1715826 386696 517087 465826 3726608 (by decide) (by simp) (by decide) (by decide)
     2886696 _ ?_ (fun st=>by simpa only[sub_eq_add_neg,neg_mul,zero_mul,neg_zero] using uAuW st)
   intro sites
   rw[←umx (A:=A) (B:=B) (r:=r)] at large ⊢
   rcases ucG.uA2e A B J e Jn en gPow dPow num sites with high|low
   ·exact False.elim (large (by exact_mod_cast (le_trans (by decide : (31600:ℤ)≤32767) high)))
   have qlow:=Int.cast_le (R:=ℚ).mpr low.1
   push_cast at qlow ⊢
   linarith only[qlow]
  left
  let U:=alphaY (C A.eta) B.num B.den
  let M:=ucG.cap74 U.natDegree
  have mb (sites:Finset L):ucG.Mass (A.secondG B) U sites≤(M:ℤ):=by
   rcases ucG.uCRM A B J e Jn en gPow dPow num sites with high|low
   ·rw[←umx (A:=A) (B:=B) (r:=r)] at mid
    exact False.elim (mid (by exact_mod_cast high))
   exact low
  have upper (z:ℤ) (zp:0≤z) (sites:Finset L):
    (z:ℚ)*ucG.Mass (A.secondG B) U sites≤(z:ℚ)*(M:ℚ):=by
   have q:=Int.cast_le (R:=ℚ).mpr (mb sites)
   push_cast at q
   exact mul_le_mul_of_nonneg_left q (by exact_mod_cast zp)
  refine ⟨M,?_,?_,?_⟩
  ·rw[←umx (A:=A) (B:=B) (r:=r)]
   exact ucG.uBW8 _
  ·refine row 1134137232 567139830 545532108 297614262 151079754 101104816 213329754 49305984 64522623 57704754 461638032 (by decide) (by simp) (by decide) (by decide)
     137466784 _ ?_ (fun st=>by simpa only[sub_eq_add_neg,neg_mul,zero_mul,neg_zero] using uCBF st)
   intro sites
   simpa only[Int.cast_ofNat] using upper 137466784 (by decide) sites
  ·refine row 9178672 4589904 4415204 2397478 1215826 2613304 1715826 386696 517087 465826 3726608 (by decide) (by simp) (by decide) (by decide)
     2886696 _ ?_ (fun st=>by simpa only[sub_eq_add_neg,neg_mul,zero_mul,neg_zero] using uAuW st)
   intro sites
   simpa only[Int.cast_ofNat] using upper 2886696 (by decide) sites
 have lvl:32≤((2^j:ℕ):ℤ):=by
  have hp:(32:ℕ)≤2^j:=Nat.pow_le_pow_right (by decide:0<(2:ℕ)) (show 5≤j by omega)
  exact_mod_cast hp
 have dr74:rationalDerivative (rho data)=0:=by
  have eq:(2:ℕ)^(j-2)=2^(j-3)*2:=by rw[←pow_succ,show j-3+1=j-2 by omega]
  rw[hf,eq,pow_mul,uhJ]
 exact Or.inr (uCA6 data input cut pole T₀ cn pn tn moved j level lvl J e Jn en df gPow dPow he dr74)
end
end ProximityPrize.SubmissionBinaryLower.ucl
end UnitNativeEven53

section UnitStrong53
namespace ProximityPrize.SubmissionBinaryLower.ucl
open ube
def uD2T (x:ℕ→ℚ) (z db dt back δ:ℚ) (boost:ℚ:=0):Prop:=
 ((ufj x∧lossE x∧ubf.uBRb db dt back δ (x 14) ((x 18-x 19)/2) (x 10)
  (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) boost) ∨
 (upy x∧uo1 x∧u9V x z db dt back δ)) ∨
 (ufj x∧lossE x∧(ubf.upH .f 16 db dt back δ (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) ∨
  ubf.upH .p 16 db dt back δ (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)))
end ProximityPrize.SubmissionBinaryLower.ucl
end UnitStrong53
end
