import ProximityPrize.SubmissionBinaryLower.SpRateF73
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 5000000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.ube
open ubf ubQ
open ubl ubY ucB
open ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ucl (uhd)
namespace ubf
theorem ulE {G H c:ℤ} (hd:H∣G) (hc:c=G-H*((G/H)%2)) (hg:H<=G) (hh:16<=H) :
 (G=0/\c=0)\/(G=H/\c=0)\/(G=2*H/\c=2*H)\/(G=3*H/\c=2*H)\/(G=4*H/\c=4*H)\/(5*H<=G/\(c=G\/c=G-H)):=by
 obtain ⟨m,rfl⟩:=hd
 rw[Int.mul_ediv_cancel_left m (by omega:H≠0)] at hc
 have mp:1<=m:=le_of_mul_le_mul_left (by simpa using hg: H*1<=H*m) (by omega:H>0)
 by_cases ml:m<=4
 ·interval_cases m <;> norm_num at hc ⊢ <;> omega
 have ge:=mul_le_mul_of_nonneg_left (by omega:5<=m) (by omega:0<=H)
 have h:m%2=0\/m%2=1:=by omega
 rcases h with hi|hi <;> rw[hi] at hc <;> simp only[mul_zero,mul_one] at hc <;> omega
theorem sep85 (x n:ℤ):(-n)+x<=0\/n+1+(-1)*x<=0:=by omega
theorem ubK (x:ℤ):x<=0\/1+(-1)*x<=0:=by omega
theorem hrA {k r e w a H G c b v i p T u z L xT:ℤ} (h:uba k r e w a H G c b v i p T u z L xT):4*v+(-3)*i+b+(-2)*k+w<=0:=by
 have h_0:=h.so;clear * - h_0;omega
theorem hrB {k r e w a H G c b v i p T u z L xT:ℤ} (h:uba k r e w a H G c b v i p T u z L xT):(-1)+i+v<=0:=by
 have h_0:=h.q.hv.2;clear * - h_0;omega
theorem hrC {k r e w a H G c b v i p T u z L xT:ℤ} (h:uba k r e w a H G c b v i p T u z L xT):(-1)*i<=0:=by
 have h_0:=h.q.hi;clear * - h_0;omega
theorem hrD {k r e w a H G c b v i p T u z L xT:ℤ} (h:uba k r e w a H G c b v i p T u z L xT):(-1)*T+2*u<=0:=by
 have ht:=h.pay.pole
 clear * - ht;omega
theorem hrE {k r e w a H G c b v i p T u z L xT:ℤ} (h:uba k r e w a H G c b v i p T u z L xT):v+(-1)*a<=0:=by
 have h_0:=h.q.hv.1;have h_1:=h.q.hv.2;have h_2:=h.q.hi;have h_3:=h.q.hv1;have h_4:=h.q.ha;have h_5:=h.q.hr;clear * - h_0 h_1 h_2 h_3 h_4 h_5;omega
theorem hrF {k r e w a H G c b v i p T u z L xT:ℤ} (h:uba k r e w a H G c b v i p T u z L xT):(-1)*v<=0:=by
 have h_0:=h.q.hv.1;clear * - h_0;omega
theorem hrG {k r e w a H G c b v i p T u z L xT:ℤ} (h:uba k r e w a H G c b v i p T u z L xT):b+(-1)*i<=0:=by
 have h_0:=h.bi;clear * - h_0;omega
theorem hrH {k r e w a H G c b v i p T u z L xT:ℤ} (h:uba k r e w a H G c b v i p T u z L xT):(-1)*T<=0:=by
 have ht:=h.pay.pole
 clear * - ht;omega
theorem hrI {k r e w a H G c b v i p T u z L xT:ℤ} (h:uba k r e w a H G c b v i p T u z L xT):(-1)+e<=0:=by
 have h_0:=h.q.he.2;clear * - h_0;omega
theorem hrJ {k r e w a H G c b v i p T u z L xT:ℤ} (h:uba k r e w a H G c b v i p T u z L xT):(-1)+u+v<=0:=by
 obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
 clear * - uv;omega
theorem hrK {k r e w a H G c b v i p T u z L xT:ℤ} (h:uba k r e w a H G c b v i p T u z L xT):(-1)*b<=0:=by
 have h_0:=h.b0;clear * - h_0;omega
theorem hrL {k r e w a H G c b v i p T u z L xT:ℤ} (h:uba k r e w a H G c b v i p T u z L xT):(-1)*H+(-1)*L<=0:=by
 have h_0:=h.q.hL;clear * - h_0;omega
theorem hrM {k r e w a H G c b v i p T u z L xT:ℤ} (h:uba k r e w a H G c b v i p T u z L xT):(-1)*u<=0:=by
 obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
 clear * - un;omega
theorem hrN {k r e w a H G c b v i p T u z L xT:ℤ} (h:uba k r e w a H G c b v i p T u z L xT):3*u+(-1)*a<=0:=by
 obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
 have h_1:=h.q.hv.1;clear * - av h_1;omega
theorem hrO {k r e w a H G c b v i p T u z L xT:ℤ} (h:uba k r e w a H G c b v i p T u z L xT):(-1)*z<=0:=by
 have h_0:=h.cz;clear * - h_0;omega
theorem hrP {k r e w a H G c b v i p T u z L xT:ℤ} (h:uba k r e w a H G c b v i p T u z L xT):(-1)*p<=0:=by
 have h_0:=h.pay.pos;clear * - h_0;omega
theorem hrQ {k r e w a H G c b v i p T u z L xT:ℤ} (h:uba k r e w a H G c b v i p T u z L xT):(-2)*H+(-1)*xT<=0:=by
 have h_0:=h.q.hX;clear * - h_0;omega
theorem hrR {k r e w a H G c b v i p T u z L xT:ℤ} (h:uba k r e w a H G c b v i p T u z L xT):(-1)*e<=0:=by
 have h_0:=h.q.he.1;clear * - h_0;omega
theorem hrS {k r e w a H G c b v i p T u z L xT:ℤ} (h:uba k r e w a H G c b v i p T u z L xT):(-1)*k+(-1)*i<=0:=by
 have h_0:=h.q.hK;clear * - h_0;omega
theorem hrT {k r e w a H G c b v i p T u z L xT:ℤ} (h:uba k r e w a H G c b v i p T u z L xT):e+(-1)*r<=0:=by
 obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
 clear * - re;omega
theorem hrU {k r e w a H G c b v i p T u z L xT:ℤ} (h:uba k r e w a H G c b v i p T u z L xT):(-1)*c<=0:=by
 have h_0:=h.q.hc;clear * - h_0;omega
theorem hrV {k r e w a H G c b v i p T u z L xT:ℤ} (h:uba k r e w a H G c b v i p T u z L xT):2*u+(-1)*r+(-1)*i<=0:=by
 obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
 clear * - ur;omega
theorem hrW {k r e w a H G c b v i p T u z L xT:ℤ} (h:uba k r e w a H G c b v i p T u z L xT):u+(-1)*k+(-1)*i<=0:=by
 obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
 clear * - um uk;omega
theorem hrX {k r e w a H G c b v i p T u z L xT:ℤ} (h:uba k r e w a H G c b v i p T u z L xT):v+(-1)*r<=0:=by
 have h_0:=h.q.hv.1;have h_1:=h.q.hv.2;have h_2:=h.q.hi;have h_3:=h.q.hv1;have h_4:=h.q.ha;have h_5:=h.q.hr;clear * - h_0 h_1 h_2 h_3 h_4 h_5;omega
theorem hrY {k r e w a H G c b v i p T u z L xT:ℤ} (h:uba k r e w a H G c b v i p T u z L xT):(-1)*a<=0:=by
 have h_0:=h.q.ha;clear * - h_0;omega
theorem hrZ {k r e w a H G c b v i p T u z L xT:ℤ} (h:uba k r e w a H G c b v i p T u z L xT):(-1)+u<=0:=by
 obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
 clear * - um uk;omega
theorem hra {k r e w a H G c b v i p T u z L xT:ℤ} (h:uba k r e w a H G c b v i p T u z L xT):2*w+(-1)*r+(-6)*i+(-4)*k<=0:=by
 have h_0:=h.q.hs;clear * - h_0;omega
theorem hrb {k r e w a H G c b v i p T u z L xT:ℤ} (h:uba k r e w a H G c b v i p T u z L xT):(-1)+a+(-2)*r+(-1)*i<=0:=by
 have h_0:=h.limit;clear * - h_0;omega
theorem hrc {k r e w a H G c b v i p T u z L xT:ℤ} (h:uba k r e w a H G c b v i p T u z L xT):(-1)*r<=0:=by
 have h_0:=h.q.hr;clear * - h_0;omega
theorem hrd {k r e w a H G c b v i p T u z L xT:ℤ} (h:uba k r e w a H G c b v i p T u z L xT):(2+(-1)*v<=0\/(v<=0\/((-1)+a<=0/\(1+(-1)*a<=0/\4+w+(-2)*k<=0)))):=by
 have h_0:=h.q.hv1;clear * - h_0;omega
theorem hre {k r e w a H G c b v i p T u z L xT:ℤ} (h:uba k r e w a H G c b v i p T u z L xT):(2+(-1)*v<=0\/(v<=0\/(((-1)+a<=0/\1+(-1)*a<=0)/\(4+w+(-2)*k<=0/\1+(-1)*r<=0)))):=by
 have h_0:=h.q.hv1;clear * - h_0;omega
theorem hrf {k r e w a H G c b v i p T u z L xT:ℤ} (h:uba k r e w a H G c b v i p T u z L xT):(T<=0\/v<=0):=by
 have ht:=h.pay.pole
 clear * - ht;omega
theorem hrg {k r e w a H G c b v i p T u z L xT:ℤ} (h:uba k r e w a H G c b v i p T u z L xT):(2+(-1)*v<=0\/(v<=0\/((-1)+a<=0/\(4+w+(-2)*k<=0/\1+(-1)*r<=0)))):=by
 have h_0:=h.q.hv1;clear * - h_0;omega
theorem hrh {k r e w a H G c b v i p T u z L xT:ℤ} (h:uba k r e w a H G c b v i p T u z L xT):(2+(-1)*v<=0\/(v<=0\/((-1)+a<=0/\4+w+(-2)*k<=0))):=by
 have h_0:=h.q.hv1;clear * - h_0;omega
theorem hri {k r e w a H G c b v i p T u z L xT:ℤ} (h:uba k r e w a H G c b v i p T u z L xT):(2+(-1)*v<=0\/(v<=0\/((-1)+a<=0/\1+(-1)*r<=0))):=by
 have h_0:=h.q.hv1;clear * - h_0;omega
theorem hrj {k r e w a H G c b v i p T u z L xT:ℤ} (h:uba k r e w a H G c b v i p T u z L xT):(2+(-1)*v<=0\/(v<=0\/((-1)+a<=0/\1+(-1)*a<=0))):=by
 have h_0:=h.q.hv1;clear * - h_0;omega
theorem hrk {k r e w a H G c b v i p T u z L xT:ℤ} (h:uba k r e w a H G c b v i p T u z L xT):(2+(-1)*v<=0\/(v<=0\/((-1)+a<=0/\(1+(-1)*a<=0/\1+(-1)*r<=0)))):=by
 have h_0:=h.q.hv1;clear * - h_0;omega
theorem hrl {k r e w a H G c b v i p T u z L xT:ℤ} (h:uba k r e w a H G c b v i p T u z L xT):(2+(-1)*v<=0\/(v<=0\/(-1)+a<=0)):=by
 have h_0:=h.q.hv1;clear * - h_0;omega
end ubf
end ProximityPrize.SubmissionBinaryLower.ube
