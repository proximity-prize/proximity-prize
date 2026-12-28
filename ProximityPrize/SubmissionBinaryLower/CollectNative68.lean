import ProximityPrize.SubmissionBinaryLower.Projection68
import ProximityPrize.SubmissionBinaryLower.NativeCompanionFinite6432
import ProximityPrize.SubmissionBinaryLower.BlockCrossExtraMoments501
import ProximityPrize.SubmissionBinaryLower.PackOfFourthVAB47
set_option Elab.async false
set_option linter.all false
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
section
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
end
section
open scoped Classical BigOperators
open Polynomial ubl ubY ucB ucP ucs
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 1800000
set_option maxRecDepth 6400
theorem uCMO {F:Type} (c:Tag) (set:Finset F) (k l s a d o z i b yy P R H T v w:F->ℤ):
    (∑ x∈set,ufS c (k x) (l x) (s x) (a x) (d x) (o x) (z x) (i x) (b x) (yy x) (P x) (R x) (H x) (T x) (v x) (w x))=
    ufS c (∑ x∈set,k x) (∑ x∈set,l x) (∑ x∈set,s x) (∑ x∈set,a x) (∑ x∈set,d x) (∑ x∈set,o x) (∑ x∈set,z x)
     (∑ x∈set,i x) (∑ x∈set,b x) (∑ x∈set,yy x) (∑ x∈set,P x) (∑ x∈set,R x) (∑ x∈set,H x) (∑ x∈set,T x)
     (∑ x∈set,v x) (∑ x∈set,w x):=by
  cases c<;>simp only[ufS,grade,Finset.sum_add_distrib,Finset.sum_sub_distrib,<-Finset.mul_sum]
theorem uCMN (c:Tag) (k l s a d o z i b yy P R H T v w j V₀ W₀:ℤ)
    (r:0<=ufS c k l s a d o z i b yy P R H T v w) (ij:i<=j) (vv:v<=V₀) (ww:w<=W₀):
    0<=ufS c k l s a d o z j b yy P R H T V₀ W₀:=by
  cases c<;>simp only[ufS,grade] at *<;>omega
set_option maxHeartbeats 3200000
theorem uC9R {active flat pure fine even deeper top:Bool} {tier:wdb} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ}
    (first:0<=grade .four k l s a d j z p b y P R v T
     ((Tag.route .four).cap ((B-2097152)/2+2*T) m R) (slit72 .four (Tag.limit .four B D m) (a+2*R-(k+4*v)/2) (m+R-D)))
    (snd:0<=ue7 .four k l s a d j z p b y P R v T
     ((Tag.route .four).cap ((B-2097152)/2+2*T) m R) (Tag.limit .four B D m))
    (payoff:0<=ufS .four k l s a d j z p b y P R v T
     ((Tag.route .four).cap ((B-2097152)/2+2*T) m R) (Tag.limit .four B D m))
    (bonus:0<=ufP .four true k l s a d j z p b y P R v T
     V (Tag.limit .four B D m) (cap63 .four true B D))
    (bonus64:0<=ufT .four true active k l s a d j z p b y P R v T
     V (Tag.limit .four B D m) (cap63 .four true B D) E)
    (bonus65:0<=ufK .four true active k l s a d j z p b y P R v T
     V (Tag.limit .four B D m) (cap63 .four true B D) E)
    (bonus66:0<=ufb .four true active k l s a d j z p b y P R v T
     V (Tag.limit .four B D m) (cap63 .four true B D) E)
    (bonus66b:0<=ufp .four true active k l s a d j z p b y P R v T
     V (Tag.limit .four B D m) (cap63 .four true B D) E)
    (bonus67:0<=ufH .four true flat k l s a d j z p b y P R v T
     V (Tag.limit .four B D m) (cap63 .four true B D) ((B-2097152-4*T)/4))
    (bonus68:0<=ufQ .four true flat pure k l s a d j z p b y P R v T
     V (Tag.limit .four B D m) (cap63 .four true B D) ((B-2097152-4*T)/4))
    (bonus69:0<=ufi .four true flat pure fine even k l s a d j z p b y P R v T
     V (Tag.limit .four B D m) (cap63 .four true B D) ((B-2097152-4*T)/4) E (2*u))
    (ufk:0<=ufL .four true flat pure fine even k l s a d j z p b y P R v T
     V (Tag.limit .four B D m) (cap63 .four true B D) ((B-2097152-4*T)/4) E (2*u))
    (uc2:∀ alt,0<=ufY .four true active flat pure fine even alt deeper top tier k l s a d j z p b y P R v T V (Tag.limit .four B D m) (cap63 .four true B D) ((B-2097152-4*T)/4) E (2*u))
    (wide:∀ n,wep n .four true active flat pure fine even deeper top tier->0<=ufq n k l s a d j z p b y P R v T V (Tag.limit .four B D m) (cap63 .four true B D) ((B-2097152-4*T)/4) E (u+bd))
    (bonus67b:0<=ufh .four true active k l s a d j z p b y P R v T
     V (Tag.limit .four B D m) (cap63 .four true B D) E)
    (vc:V<=(Tag.route .four).cap ((B-2097152)/2+2*T) m R)
    (strong:Tag.four=.pb->2*V<=4*T+max (k+4*v-2*o-2*R) (2*m))
    (zero:Tag.zero .four=true->m=u-y) (cap:4*(m+y)<=a+h-2*j) (tr:R=T+524288) (de:2*D=e-2*o) (loss:l=1048576+o-e) (den:fo=d+2*bd):(0<=-8388580+36*p+(-4)*o+B+(-48)*v+12*(k+4*v)+4*e/\0<=-4194276+92*p+18*R+(-4)*j+8*d+B+(-12)*v+(-14)*s+(-30)*z+(-54)*b+14*a+20*(k+4*v)/\0<=-25165740+156*p+(-12)*o+4*j+8*d+3*B+(-72)*v+(-4)*s+4*z+(-68)*b+36*(k+4*v)+12*e/\0<=-1048576+5*p+(-1)*o+(-1)*d+(-5)*v+s+(-2)*z+(-1)*b+(k+4*v)+e/\(0<=40*p+(-44)*v+(-6)*z+2*a+12*(k+4*v)+4*e+(-4)*o+1*B+ -8388580\/0<=20*p+(-22)*v+(-3)*z+1*a+6*(k+4*v)+1*e+1*B+ -4194276))\/(0<=-4194276+92*p+18*R+(-4)*j+8*d+B+(-12)*v+(-14)*s+(-30)*z+(-54)*b+14*a+20*(k+4*v)/\0<=-4194276+18*p+B+(-24)*v+6*(k+4*v)+e/\0<=-100662484+624*p+20*o+16*j+32*d+29*B+(-288)*v+(-16)*s+16*z+(-272)*b+144*(k+4*v)+14*e/\0<=-16777188+80*p+(-12)*o+(-16)*d+B+(-80)*v+16*s+(-32)*z+(-16)*b+16*(k+4*v)+14*e/\(0<=40*p+(-44)*v+(-6)*z+2*a+12*(k+4*v)+4*e+(-4)*o+1*B+ -8388580\/0<=20*p+(-22)*v+(-3)*z+1*a+6*(k+4*v)+1*e+1*B+ -4194276)):=by
 have extra0:=wide .fourth0_0 .fourth0_0
 have low:=uc2 false
 have high:=uc2 true
 have c75:=wide .c75f1 .c75f1
 clear uc2 wide
 simp only[slit72,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,cap63,
  ite_false,ite_true,Tag.zero,Tag.route,Tag.limit,ufS,ue7,grade,ufq,Route.cap,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at *
 omega
theorem uC9S {active flat pure fine even deeper top:Bool} {tier:wdb} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ}
    (first:0<=grade .four k l s a d j z p b y P R v T
     ((Tag.route .four).cap ((B-2097152)/2+2*T) m R) (slit72 .four (Tag.limit .four B D m) (a+2*R-(k+4*v)/2) (m+R-D)))
    (snd:0<=ue7 .four k l s a d j z p b y P R v T
     ((Tag.route .four).cap ((B-2097152)/2+2*T) m R) (Tag.limit .four B D m))
    (payoff:0<=ufS .four k l s a d j z p b y P R v T
     ((Tag.route .four).cap ((B-2097152)/2+2*T) m R) (Tag.limit .four B D m))
    (bonus:0<=ufP .four false k l s a d j z p b y P R v T
     V (Tag.limit .four B D m) (cap63 .four false B D))
    (bonus64:0<=ufT .four false active k l s a d j z p b y P R v T
     V (Tag.limit .four B D m) (cap63 .four false B D) E)
    (bonus65:0<=ufK .four false active k l s a d j z p b y P R v T
     V (Tag.limit .four B D m) (cap63 .four false B D) E)
    (bonus66:0<=ufb .four false active k l s a d j z p b y P R v T
     V (Tag.limit .four B D m) (cap63 .four false B D) E)
    (bonus66b:0<=ufp .four false active k l s a d j z p b y P R v T
     V (Tag.limit .four B D m) (cap63 .four false B D) E)
    (bonus67:0<=ufH .four false flat k l s a d j z p b y P R v T
     V (Tag.limit .four B D m) (cap63 .four false B D) ((B-2097152-4*T)/4))
    (bonus68:0<=ufQ .four false flat pure k l s a d j z p b y P R v T
     V (Tag.limit .four B D m) (cap63 .four false B D) ((B-2097152-4*T)/4))
    (bonus69:0<=ufi .four false flat pure fine even k l s a d j z p b y P R v T
     V (Tag.limit .four B D m) (cap63 .four false B D) ((B-2097152-4*T)/4) E (2*u))
    (ufk:0<=ufL .four false flat pure fine even k l s a d j z p b y P R v T
     V (Tag.limit .four B D m) (cap63 .four false B D) ((B-2097152-4*T)/4) E (2*u))
    (uc2:∀ alt,0<=ufY .four false active flat pure fine even alt deeper top tier k l s a d j z p b y P R v T V (Tag.limit .four B D m) (cap63 .four false B D) ((B-2097152-4*T)/4) E (2*u))
    (wide:∀ n,wep n .four false active flat pure fine even deeper top tier->0<=ufq n k l s a d j z p b y P R v T V (Tag.limit .four B D m) (cap63 .four false B D) ((B-2097152-4*T)/4) E (u+bd))
    (bonus67b:0<=ufh .four false active k l s a d j z p b y P R v T
     V (Tag.limit .four B D m) (cap63 .four false B D) E)
    (vc:V<=(Tag.route .four).cap ((B-2097152)/2+2*T) m R)
    (strong:Tag.four=.pb->2*V<=4*T+max (k+4*v-2*o-2*R) (2*m))
    (zero:Tag.zero .four=true->m=u-y) (cap:4*(m+y)<=a+h-2*j) (tr:R=T+524288) (de:2*D=e-2*o) (loss:l=1048576+o-e) (den:fo=d+2*bd):(0<=-12582828+76*p+12*R+(-8)*j+24*d+3*B+(-88)*v+(-12)*s+4*z+(-8)*b+12*a+24*(k+4*v)/\0<=-4194276+28*p+4*R+4*d+B+(-32)*v+(-4)*s+(-4)*z+4*a+8*(k+4*v)/\0<=6*p+(-2)*v+(-3)*z+(-4)*b+1*a+1*(k+4*v)+1*R+(-1)*s):=by
 have extra0:=wide .fourth2_0 .fourth2_0
 have low:=uc2 false
 have high:=uc2 true
 clear uc2 wide
 simp only[slit72,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,cap63,
  ite_false,ite_true,Tag.zero,Tag.route,Tag.limit,ufS,ue7,grade,ufq,Route.cap,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at *
 omega
theorem uC9M {flag flat pure fine even deeper top:Bool} {tier:wdb} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ}
    (first:0<=grade .eight k l s a d j z p b y P R v T
     ((Tag.route .eight).cap ((B-2097152)/2+2*T) m R) (slit72 .eight (Tag.limit .eight B D m) (a+2*R-(k+4*v)/2) (m+R-D)))
    (snd:0<=ue7 .eight k l s a d j z p b y P R v T
     ((Tag.route .eight).cap ((B-2097152)/2+2*T) m R) (Tag.limit .eight B D m))
    (payoff:0<=ufS .eight k l s a d j z p b y P R v T
     ((Tag.route .eight).cap ((B-2097152)/2+2*T) m R) (Tag.limit .eight B D m))
    (bonus:0<=ufP .eight flag k l s a d j z p b y P R v T
     V (Tag.limit .eight B D m) (cap63 .eight flag B D))
    (bonus64:0<=ufT .eight flag false k l s a d j z p b y P R v T
     V (Tag.limit .eight B D m) (cap63 .eight flag B D) E)
    (bonus65:0<=ufK .eight flag false k l s a d j z p b y P R v T
     V (Tag.limit .eight B D m) (cap63 .eight flag B D) E)
    (bonus66:0<=ufb .eight flag false k l s a d j z p b y P R v T
     V (Tag.limit .eight B D m) (cap63 .eight flag B D) E)
    (bonus66b:0<=ufp .eight flag false k l s a d j z p b y P R v T
     V (Tag.limit .eight B D m) (cap63 .eight flag B D) E)
    (bonus67:0<=ufH .eight flag flat k l s a d j z p b y P R v T
     V (Tag.limit .eight B D m) (cap63 .eight flag B D) ((B-2097152-4*T)/4))
    (bonus68:0<=ufQ .eight flag flat pure k l s a d j z p b y P R v T
     V (Tag.limit .eight B D m) (cap63 .eight flag B D) ((B-2097152-4*T)/4))
    (bonus69:0<=ufi .eight flag flat pure fine even k l s a d j z p b y P R v T
     V (Tag.limit .eight B D m) (cap63 .eight flag B D) ((B-2097152-4*T)/4) E (2*u))
    (ufk:0<=ufL .eight flag flat pure fine even k l s a d j z p b y P R v T
     V (Tag.limit .eight B D m) (cap63 .eight flag B D) ((B-2097152-4*T)/4) E (2*u))
    (uc2:∀ alt,0<=ufY .eight flag false flat pure fine even alt deeper top tier k l s a d j z p b y P R v T V (Tag.limit .eight B D m) (cap63 .eight flag B D) ((B-2097152-4*T)/4) E (2*u))
    (wide:∀ n,wep n .eight flag false flat pure fine even deeper top tier->0<=ufq n k l s a d j z p b y P R v T V (Tag.limit .eight B D m) (cap63 .eight flag B D) ((B-2097152-4*T)/4) E (u+bd))
    (bonus67b:0<=ufh .eight flag false k l s a d j z p b y P R v T
     V (Tag.limit .eight B D m) (cap63 .eight flag B D) E)
    (vc:V<=(Tag.route .eight).cap ((B-2097152)/2+2*T) m R)
    (strong:Tag.eight=.pb->2*V<=4*T+max (k+4*v-2*o-2*R) (2*m))
    (zero:Tag.zero .eight=true->m=u-y) (cap:4*(m+y)<=a+h-2*j) (tr:R=T+524288) (de:2*D=e-2*o) (loss:l=1048576+o-e) (den:fo=d+2*bd):(0<=-3145728+59*p+(-3)*o+2*R+(-5)*j+10*d+(-61)*v+(-16)*s+(-6)*z+(-16)*b+5*a+17*(k+4*v)+3*e/\0<=40*p+8*j+(-12)*d+108*v+(-12)*s+(-12)*z+2*a+9*(k+4*v)/\0<=-2097152+30*p+(-2)*o+2*R+(-3)*j+4*d+(-28)*v+(-6)*s+(-4)*z+(-16)*b+3*a+8*(k+4*v)+2*e/\0<=29*p+2*R+j+(-30)*v+(-10)*s+(-4)*z+(-15)*b+3*a+8*(k+4*v)/\ww5 k l s a d j z p b R v):=by
 have extra0:=wide .eighth520_0 .eighth520_0
 have extra1:=wide .eighth520_1 .eighth520_1
 have eighth520Parity:=wide .eighth520Parity .eighth520Parity
 have low:=uc2 false
 have high:=uc2 true
 clear uc2 wide
 simp only[slit72,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,cap63,
  ite_false,ite_true,Tag.zero,Tag.route,Tag.limit,ufS,ue7,grade,ufq,Route.cap,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at *
 unfold ww5
 exact ⟨by omega,by omega,by omega,by omega,by omega⟩
theorem uC9N {flat pure fine even deeper top:Bool} {tier:wdb} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ}
    (first:0<=grade .eight k l s a d j z p b y P R v T
     ((Tag.route .eight).cap ((B-2097152)/2+2*T) m R) (slit72 .eight (Tag.limit .eight B D m) (a+2*R-(k+4*v)/2) (m+R-D)))
    (snd:0<=ue7 .eight k l s a d j z p b y P R v T
     ((Tag.route .eight).cap ((B-2097152)/2+2*T) m R) (Tag.limit .eight B D m))
    (payoff:0<=ufS .eight k l s a d j z p b y P R v T
     ((Tag.route .eight).cap ((B-2097152)/2+2*T) m R) (Tag.limit .eight B D m))
    (bonus:0<=ufP .eight false k l s a d j z p b y P R v T
     V (Tag.limit .eight B D m) (cap63 .eight false B D))
    (bonus64:0<=ufT .eight false true k l s a d j z p b y P R v T
     V (Tag.limit .eight B D m) (cap63 .eight false B D) E)
    (bonus65:0<=ufK .eight false true k l s a d j z p b y P R v T
     V (Tag.limit .eight B D m) (cap63 .eight false B D) E)
    (bonus66:0<=ufb .eight false true k l s a d j z p b y P R v T
     V (Tag.limit .eight B D m) (cap63 .eight false B D) E)
    (bonus66b:0<=ufp .eight false true k l s a d j z p b y P R v T
     V (Tag.limit .eight B D m) (cap63 .eight false B D) E)
    (bonus67:0<=ufH .eight false flat k l s a d j z p b y P R v T
     V (Tag.limit .eight B D m) (cap63 .eight false B D) ((B-2097152-4*T)/4))
    (bonus68:0<=ufQ .eight false flat pure k l s a d j z p b y P R v T
     V (Tag.limit .eight B D m) (cap63 .eight false B D) ((B-2097152-4*T)/4))
    (bonus69:0<=ufi .eight false flat pure fine even k l s a d j z p b y P R v T
     V (Tag.limit .eight B D m) (cap63 .eight false B D) ((B-2097152-4*T)/4) E (2*u))
    (ufk:0<=ufL .eight false flat pure fine even k l s a d j z p b y P R v T
     V (Tag.limit .eight B D m) (cap63 .eight false B D) ((B-2097152-4*T)/4) E (2*u))
    (uc2:∀ alt,0<=ufY .eight false true flat pure fine even alt deeper top tier k l s a d j z p b y P R v T V (Tag.limit .eight B D m) (cap63 .eight false B D) ((B-2097152-4*T)/4) E (2*u))
    (wide:∀ n,wep n .eight false true flat pure fine even deeper top tier->0<=ufq n k l s a d j z p b y P R v T V (Tag.limit .eight B D m) (cap63 .eight false B D) ((B-2097152-4*T)/4) E (u+bd))
    (bonus67b:0<=ufh .eight false true k l s a d j z p b y P R v T
     V (Tag.limit .eight B D m) (cap63 .eight false B D) E)
    (vc:V<=(Tag.route .eight).cap ((B-2097152)/2+2*T) m R)
    (strong:Tag.eight=.pb->2*V<=4*T+max (k+4*v-2*o-2*R) (2*m))
    (zero:Tag.zero .eight=true->m=u-y) (cap:4*(m+y)<=a+h-2*j) (tr:R=T+524288) (de:2*D=e-2*o) (loss:l=1048576+o-e) (den:fo=d+2*bd):(0<=-3145728+59*p+(-3)*o+2*R+(-5)*j+10*d+(-61)*v+(-16)*s+(-6)*z+(-16)*b+5*a+17*(k+4*v)+3*e/\0<=-1048576+31*p+(-1)*o+2*R+(-4)*j+9*d+(-8)*v+(-8)*s+(-5)*z+(-17)*b+3*a+8*(k+4*v)+e/\0<=-1048562+4*p+(-1)*o+(-1)*R+2*j+2*y+2*u+(-2)*d+(-4)*v+(-1)*z+(-2)*b+(k+4*v)+e/\0<=2*k-2*l+s-a+d-z+8*p+y+u-R+7):=by
 have extra0:=wide .eighth521_0 .eighth521_0
 have low:=uc2 false
 have high:=uc2 true
 clear uc2 wide
 simp only[slit72,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,cap63,
  ite_false,ite_true,Tag.zero,Tag.route,Tag.limit,ufS,ue7,grade,ufq,Route.cap,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at *
 exact ⟨by omega,by omega,by omega,by omega⟩
theorem uC9O {flat pure fine even deeper top:Bool} {tier:wdb} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ}
    (first:0<=grade .eight k l s a d j z p b y P R v T
     ((Tag.route .eight).cap ((B-2097152)/2+2*T) m R) (slit72 .eight (Tag.limit .eight B D m) (a+2*R-(k+4*v)/2) (m+R-D)))
    (snd:0<=ue7 .eight k l s a d j z p b y P R v T
     ((Tag.route .eight).cap ((B-2097152)/2+2*T) m R) (Tag.limit .eight B D m))
    (payoff:0<=ufS .eight k l s a d j z p b y P R v T
     ((Tag.route .eight).cap ((B-2097152)/2+2*T) m R) (Tag.limit .eight B D m))
    (bonus:0<=ufP .eight true k l s a d j z p b y P R v T
     V (Tag.limit .eight B D m) (cap63 .eight true B D))
    (bonus64:0<=ufT .eight true true k l s a d j z p b y P R v T
     V (Tag.limit .eight B D m) (cap63 .eight true B D) E)
    (bonus65:0<=ufK .eight true true k l s a d j z p b y P R v T
     V (Tag.limit .eight B D m) (cap63 .eight true B D) E)
    (bonus66:0<=ufb .eight true true k l s a d j z p b y P R v T
     V (Tag.limit .eight B D m) (cap63 .eight true B D) E)
    (bonus66b:0<=ufp .eight true true k l s a d j z p b y P R v T
     V (Tag.limit .eight B D m) (cap63 .eight true B D) E)
    (bonus67:0<=ufH .eight true flat k l s a d j z p b y P R v T
     V (Tag.limit .eight B D m) (cap63 .eight true B D) ((B-2097152-4*T)/4))
    (bonus68:0<=ufQ .eight true flat pure k l s a d j z p b y P R v T
     V (Tag.limit .eight B D m) (cap63 .eight true B D) ((B-2097152-4*T)/4))
    (bonus69:0<=ufi .eight true flat pure fine even k l s a d j z p b y P R v T
     V (Tag.limit .eight B D m) (cap63 .eight true B D) ((B-2097152-4*T)/4) E (2*u))
    (ufk:0<=ufL .eight true flat pure fine even k l s a d j z p b y P R v T
     V (Tag.limit .eight B D m) (cap63 .eight true B D) ((B-2097152-4*T)/4) E (2*u))
    (uc2:∀ alt,0<=ufY .eight true true flat pure fine even alt deeper top tier k l s a d j z p b y P R v T V (Tag.limit .eight B D m) (cap63 .eight true B D) ((B-2097152-4*T)/4) E (2*u))
    (wide:∀ n,wep n .eight true true flat pure fine even deeper top tier->0<=ufq n k l s a d j z p b y P R v T V (Tag.limit .eight B D m) (cap63 .eight true B D) ((B-2097152-4*T)/4) E (u+bd))
    (bonus67b:0<=ufh .eight true true k l s a d j z p b y P R v T
     V (Tag.limit .eight B D m) (cap63 .eight true B D) E)
    (vc:V<=(Tag.route .eight).cap ((B-2097152)/2+2*T) m R)
    (strong:Tag.eight=.pb->2*V<=4*T+max (k+4*v-2*o-2*R) (2*m))
    (zero:Tag.zero .eight=true->m=u-y) (cap:4*(m+y)<=a+h-2*j) (tr:R=T+524288) (de:2*D=e-2*o) (loss:l=1048576+o-e) (den:fo=d+2*bd):(0<=-1048576+31*p+(-1)*o+2*R+(-4)*j+9*d+(-8)*v+(-8)*s+(-5)*z+(-17)*b+3*a+8*(k+4*v)+e/\0<=-1048576+23*p+(-1)*o+R+(-1)*j+3*d+(-27)*v+(-7)*s+(-1)*z+(-8)*b+2*a+7*(k+4*v)+e/\0<=-2097152+17*p+(-2)*o+R+(-3)*d+(-15)*v+(-1)*s+(-5)*z+(-8)*b+2*a+4*(k+4*v)+2*e/\0<=-1048569+5*p+(-1)*o+(-1)*R+2*j+y+u+(-4)*d+(-8)*v+(-1)*s+z+2*(k+4*v)+e/\0<=7*k-5*l+s+2*a+3*d-5*j-4*z+26*p-8*b+R+4*v):=by
 have extra0:=wide .eighth522_0 .eighth522_0
 have low:=uc2 false
 have high:=uc2 true
 clear uc2 wide
 simp only[slit72,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,cap63,
  ite_false,ite_true,Tag.zero,Tag.route,Tag.limit,ufS,ue7,grade,ufq,Route.cap,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at *
 exact ⟨by omega,by omega,by omega,by omega,by omega⟩
theorem uC9y {active flat pure fine even deeper top:Bool} {tier:wdb} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ}
    (first:0<=grade .ha k l s a d j z p b y P R v T
     ((Tag.route .ha).cap ((B-2097152)/2+2*T) m R) (slit72 .ha (Tag.limit .ha B D m) (a+2*R-(k+4*v)/2) (m+R-D)))
    (snd:0<=ue7 .ha k l s a d j z p b y P R v T
     ((Tag.route .ha).cap ((B-2097152)/2+2*T) m R) (Tag.limit .ha B D m))
    (payoff:0<=ufS .ha k l s a d j z p b y P R v T
     ((Tag.route .ha).cap ((B-2097152)/2+2*T) m R) (Tag.limit .ha B D m))
    (bonus:0<=ufP .ha true k l s a d j z p b y P R v T
     V (Tag.limit .ha B D m) (cap63 .ha true B D))
    (bonus64:0<=ufT .ha true active k l s a d j z p b y P R v T
     V (Tag.limit .ha B D m) (cap63 .ha true B D) E)
    (bonus65:0<=ufK .ha true active k l s a d j z p b y P R v T
     V (Tag.limit .ha B D m) (cap63 .ha true B D) E)
    (bonus66:0<=ufb .ha true active k l s a d j z p b y P R v T
     V (Tag.limit .ha B D m) (cap63 .ha true B D) E)
    (bonus66b:0<=ufp .ha true active k l s a d j z p b y P R v T
     V (Tag.limit .ha B D m) (cap63 .ha true B D) E)
    (bonus67:0<=ufH .ha true flat k l s a d j z p b y P R v T
     V (Tag.limit .ha B D m) (cap63 .ha true B D) ((B-2097152-4*T)/4))
    (bonus68:0<=ufQ .ha true flat pure k l s a d j z p b y P R v T
     V (Tag.limit .ha B D m) (cap63 .ha true B D) ((B-2097152-4*T)/4))
    (bonus69:0<=ufi .ha true flat pure fine even k l s a d j z p b y P R v T
     V (Tag.limit .ha B D m) (cap63 .ha true B D) ((B-2097152-4*T)/4) E (2*u))
    (ufk:0<=ufL .ha true flat pure fine even k l s a d j z p b y P R v T
     V (Tag.limit .ha B D m) (cap63 .ha true B D) ((B-2097152-4*T)/4) E (2*u))
    (uc2:∀ alt,0<=ufY .ha true active flat pure fine even alt deeper top tier k l s a d j z p b y P R v T V (Tag.limit .ha B D m) (cap63 .ha true B D) ((B-2097152-4*T)/4) E (2*u))
    (wide:∀ n,wep n .ha true active flat pure fine even deeper top tier->0<=ufq n k l s a d j z p b y P R v T V (Tag.limit .ha B D m) (cap63 .ha true B D) ((B-2097152-4*T)/4) E (u+bd))
    (bonus67b:0<=ufh .ha true active k l s a d j z p b y P R v T
     V (Tag.limit .ha B D m) (cap63 .ha true B D) E)
    (vc:V<=(Tag.route .ha).cap ((B-2097152)/2+2*T) m R)
    (strong:Tag.ha=.pb->2*V<=4*T+max (k+4*v-2*o-2*R) (2*m))
    (zero:Tag.zero .ha=true->m=u-y) (cap:4*(m+y)<=a+h-2*j) (tr:R=T+524288) (de:2*D=e-2*o) (loss:l=1048576+o-e) (den:fo=d+2*bd):(0<=-29360017+148*p+(-28)*o+(-8)*R+(-20)*j+37*y+37*u+40*d+(-168)*v+(-20)*s+(-8)*z+20*a+46*(k+4*v)+28*e/\0<=-2097152+10*p+(-2)*o+(-8)*v+(-1)*z+(-1)*b+a+2*(k+4*v)+2*e/\0<=-1048573+5*p+(-1)*o+(-1)*j+y+u+2*d+(-4)*v+(-1)*z+(-1)*b+a+(k+4*v)+e/\0<=3*k-2*l+7*d-4*j+5*z+13*p-8*b+2*y-R+2*v+(u-y+3)):=by
 have extra0:=wide .root410_0 .root410_0
 have haRoot:=wide .rootHa76 .rootHa76
 have low:=uc2 false
 have high:=uc2 true
 clear uc2 wide
 simp only[slit72,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,cap63,
  ite_false,ite_true,Tag.zero,Tag.route,Tag.limit,ufS,ue7,grade,ufq,Route.cap,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at *
 omega
theorem uC9z {active flat pure fine even deeper top:Bool} {tier:wdb} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ}
    (first:0<=grade .ha k l s a d j z p b y P R v T
     ((Tag.route .ha).cap ((B-2097152)/2+2*T) m R) (slit72 .ha (Tag.limit .ha B D m) (a+2*R-(k+4*v)/2) (m+R-D)))
    (snd:0<=ue7 .ha k l s a d j z p b y P R v T
     ((Tag.route .ha).cap ((B-2097152)/2+2*T) m R) (Tag.limit .ha B D m))
    (payoff:0<=ufS .ha k l s a d j z p b y P R v T
     ((Tag.route .ha).cap ((B-2097152)/2+2*T) m R) (Tag.limit .ha B D m))
    (bonus:0<=ufP .ha false k l s a d j z p b y P R v T
     V (Tag.limit .ha B D m) (cap63 .ha false B D))
    (bonus64:0<=ufT .ha false active k l s a d j z p b y P R v T
     V (Tag.limit .ha B D m) (cap63 .ha false B D) E)
    (bonus65:0<=ufK .ha false active k l s a d j z p b y P R v T
     V (Tag.limit .ha B D m) (cap63 .ha false B D) E)
    (bonus66:0<=ufb .ha false active k l s a d j z p b y P R v T
     V (Tag.limit .ha B D m) (cap63 .ha false B D) E)
    (bonus66b:0<=ufp .ha false active k l s a d j z p b y P R v T
     V (Tag.limit .ha B D m) (cap63 .ha false B D) E)
    (bonus67:0<=ufH .ha false flat k l s a d j z p b y P R v T
     V (Tag.limit .ha B D m) (cap63 .ha false B D) ((B-2097152-4*T)/4))
    (bonus68:0<=ufQ .ha false flat pure k l s a d j z p b y P R v T
     V (Tag.limit .ha B D m) (cap63 .ha false B D) ((B-2097152-4*T)/4))
    (bonus69:0<=ufi .ha false flat pure fine even k l s a d j z p b y P R v T
     V (Tag.limit .ha B D m) (cap63 .ha false B D) ((B-2097152-4*T)/4) E (2*u))
    (ufk:0<=ufL .ha false flat pure fine even k l s a d j z p b y P R v T
     V (Tag.limit .ha B D m) (cap63 .ha false B D) ((B-2097152-4*T)/4) E (2*u))
    (uc2:∀ alt,0<=ufY .ha false active flat pure fine even alt deeper top tier k l s a d j z p b y P R v T V (Tag.limit .ha B D m) (cap63 .ha false B D) ((B-2097152-4*T)/4) E (2*u))
    (wide:∀ n,wep n .ha false active flat pure fine even deeper top tier->0<=ufq n k l s a d j z p b y P R v T V (Tag.limit .ha B D m) (cap63 .ha false B D) ((B-2097152-4*T)/4) E (u+bd))
    (bonus67b:0<=ufh .ha false active k l s a d j z p b y P R v T
     V (Tag.limit .ha B D m) (cap63 .ha false B D) E)
    (vc:V<=(Tag.route .ha).cap ((B-2097152)/2+2*T) m R)
    (strong:Tag.ha=.pb->2*V<=4*T+max (k+4*v-2*o-2*R) (2*m))
    (zero:Tag.zero .ha=true->m=u-y) (cap:4*(m+y)<=a+h-2*j) (tr:R=T+524288) (de:2*D=e-2*o) (loss:l=1048576+o-e) (den:fo=d+2*bd):(0<=-1572858+8*p+(-1)*o+R+2*y+2*u+(-8)*v+z+(-1)*b+2*(k+4*v)+e/\0<=111+100*p+4*j+37*y+37*u+42*d+(-100)*v+(-50)*s+(-23)*z+23*a+25*(k+4*v)/\0<=-1048576+7*p+(-1)*o+(-1)*R+(-6)*v+(-1)*s+z+(-2)*b+2*(k+4*v)+e/\0<=10*p+(-12)*v+1*a+3*(k+4*v)+1*e+(-1)*o+2*y+2*u+2*d+(-3)*s+ -1048570):=by
 have extra0:=wide .root411_0 .root411_0
 have low:=uc2 false
 have high:=uc2 true
 clear uc2 wide
 simp only[slit72,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,cap63,
  ite_false,ite_true,Tag.zero,Tag.route,Tag.limit,ufS,ue7,grade,ufq,Route.cap,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at *
 omega
theorem uC90 {flag active flat pure fine even deeper top:Bool} {tier:wdb} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ}
    (first:0<=grade .hb k l s a d j z p b y P R v T
     ((Tag.route .hb).cap ((B-2097152)/2+2*T) m R) (slit72 .hb (Tag.limit .hb B D m) (a+2*R-(k+4*v)/2) (m+R-D)))
    (snd:0<=ue7 .hb k l s a d j z p b y P R v T
     ((Tag.route .hb).cap ((B-2097152)/2+2*T) m R) (Tag.limit .hb B D m))
    (payoff:0<=ufS .hb k l s a d j z p b y P R v T
     ((Tag.route .hb).cap ((B-2097152)/2+2*T) m R) (Tag.limit .hb B D m))
    (bonus:0<=ufP .hb flag k l s a d j z p b y P R v T
     V (Tag.limit .hb B D m) (cap63 .hb flag B D))
    (bonus64:0<=ufT .hb flag active k l s a d j z p b y P R v T
     V (Tag.limit .hb B D m) (cap63 .hb flag B D) E)
    (bonus65:0<=ufK .hb flag active k l s a d j z p b y P R v T
     V (Tag.limit .hb B D m) (cap63 .hb flag B D) E)
    (bonus66:0<=ufb .hb flag active k l s a d j z p b y P R v T
     V (Tag.limit .hb B D m) (cap63 .hb flag B D) E)
    (bonus66b:0<=ufp .hb flag active k l s a d j z p b y P R v T
     V (Tag.limit .hb B D m) (cap63 .hb flag B D) E)
    (bonus67:0<=ufH .hb flag flat k l s a d j z p b y P R v T
     V (Tag.limit .hb B D m) (cap63 .hb flag B D) ((B-2097152-4*T)/4))
    (bonus68:0<=ufQ .hb flag flat pure k l s a d j z p b y P R v T
     V (Tag.limit .hb B D m) (cap63 .hb flag B D) ((B-2097152-4*T)/4))
    (bonus69:0<=ufi .hb flag flat pure fine even k l s a d j z p b y P R v T
     V (Tag.limit .hb B D m) (cap63 .hb flag B D) ((B-2097152-4*T)/4) E (2*u))
    (ufk:0<=ufL .hb flag flat pure fine even k l s a d j z p b y P R v T
     V (Tag.limit .hb B D m) (cap63 .hb flag B D) ((B-2097152-4*T)/4) E (2*u))
    (uc2:∀ alt,0<=ufY .hb flag active flat pure fine even alt deeper top tier k l s a d j z p b y P R v T V (Tag.limit .hb B D m) (cap63 .hb flag B D) ((B-2097152-4*T)/4) E (2*u))
    (wide:∀ n,wep n .hb flag active flat pure fine even deeper top tier->0<=ufq n k l s a d j z p b y P R v T V (Tag.limit .hb B D m) (cap63 .hb flag B D) ((B-2097152-4*T)/4) E (u+bd))
    (bonus67b:0<=ufh .hb flag active k l s a d j z p b y P R v T
     V (Tag.limit .hb B D m) (cap63 .hb flag B D) E)
    (vc:V<=(Tag.route .hb).cap ((B-2097152)/2+2*T) m R)
    (strong:Tag.hb=.pb->2*V<=4*T+max (k+4*v-2*o-2*R) (2*m))
    (zero:Tag.zero .hb=true->m=u-y) (cap:4*(m+y)<=a+h-2*j) (tr:R=T+524288) (de:2*D=e-2*o) (loss:l=1048576+o-e) (den:fo=d+2*bd):(0<=-1048573+8*p+(-1)*o+(-1)*j+y+u+2*d+(-7)*v+(-1)*s+(-2)*z+(-3)*b+a+2*(k+4*v)+e/\0<=-1048567+12*p+(-1)*o+(-2)*R+2*j+4*y+3*u+2*d+(-3)*v+(-2)*s+(-5)*b+(-1)*a+2*(k+4*v)+e/\0<=2*k-l-s+a+2*d-j-z+7*p-3*b+2*y+(u-y+3)):=by
 have low:=uc2 false
 have high:=uc2 true
 clear uc2 wide
 simp only[slit72,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,cap63,
  ite_false,ite_true,Tag.zero,Tag.route,Tag.limit,ufS,ue7,grade,ufq,Route.cap,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at *
 omega
theorem uC92 {flag active flat pure fine even deeper top:Bool} {tier:wdb} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ}
    (first:0<=grade .tilt k l s a d j z p b y P R v T
     ((Tag.route .tilt).cap ((B-2097152)/2+2*T) m R) (slit72 .tilt (Tag.limit .tilt B D m) (a+2*R-(k+4*v)/2) (m+R-D)))
    (snd:0<=ue7 .tilt k l s a d j z p b y P R v T
     ((Tag.route .tilt).cap ((B-2097152)/2+2*T) m R) (Tag.limit .tilt B D m))
    (payoff:0<=ufS .tilt k l s a d j z p b y P R v T
     ((Tag.route .tilt).cap ((B-2097152)/2+2*T) m R) (Tag.limit .tilt B D m))
    (bonus:0<=ufP .tilt flag k l s a d j z p b y P R v T
     V (Tag.limit .tilt B D m) (cap63 .tilt flag B D))
    (bonus64:0<=ufT .tilt flag active k l s a d j z p b y P R v T
     V (Tag.limit .tilt B D m) (cap63 .tilt flag B D) E)
    (bonus65:0<=ufK .tilt flag active k l s a d j z p b y P R v T
     V (Tag.limit .tilt B D m) (cap63 .tilt flag B D) E)
    (bonus66:0<=ufb .tilt flag active k l s a d j z p b y P R v T
     V (Tag.limit .tilt B D m) (cap63 .tilt flag B D) E)
    (bonus66b:0<=ufp .tilt flag active k l s a d j z p b y P R v T
     V (Tag.limit .tilt B D m) (cap63 .tilt flag B D) E)
    (bonus67:0<=ufH .tilt flag flat k l s a d j z p b y P R v T
     V (Tag.limit .tilt B D m) (cap63 .tilt flag B D) ((B-2097152-4*T)/4))
    (bonus68:0<=ufQ .tilt flag flat pure k l s a d j z p b y P R v T
     V (Tag.limit .tilt B D m) (cap63 .tilt flag B D) ((B-2097152-4*T)/4))
    (bonus69:0<=ufi .tilt flag flat pure fine even k l s a d j z p b y P R v T
     V (Tag.limit .tilt B D m) (cap63 .tilt flag B D) ((B-2097152-4*T)/4) E (2*u))
    (ufk:0<=ufL .tilt flag flat pure fine even k l s a d j z p b y P R v T
     V (Tag.limit .tilt B D m) (cap63 .tilt flag B D) ((B-2097152-4*T)/4) E (2*u))
    (uc2:∀ alt,0<=ufY .tilt flag active flat pure fine even alt deeper top tier k l s a d j z p b y P R v T V (Tag.limit .tilt B D m) (cap63 .tilt flag B D) ((B-2097152-4*T)/4) E (2*u))
    (wide:∀ n,wep n .tilt flag active flat pure fine even deeper top tier->0<=ufq n k l s a d j z p b y P R v T V (Tag.limit .tilt B D m) (cap63 .tilt flag B D) ((B-2097152-4*T)/4) E (u+bd))
    (bonus67b:0<=ufh .tilt flag active k l s a d j z p b y P R v T
     V (Tag.limit .tilt B D m) (cap63 .tilt flag B D) E)
    (vc:V<=(Tag.route .tilt).cap ((B-2097152)/2+2*T) m R)
    (strong:Tag.tilt=.pb->2*V<=4*T+max (k+4*v-2*o-2*R) (2*m))
    (zero:Tag.zero .tilt=true->m=u-y) (cap:4*(m+y)<=a+h-2*j) (tr:R=T+524288) (de:2*D=e-2*o) (loss:l=1048576+o-e) (den:fo=d+2*bd):(0<=-1048576+7*p+(-1)*o+2*d+(-4)*v+(-4)*z+2*a+(k+4*v)+e/\0<=-2097152+10*p+(-2)*o+(-8)*v+(-1)*z+(-2)*b+a+2*(k+4*v)+2*e/\0<=12*p+(-12)*v+(-6)*z+4*a+3*(k+4*v)+2*e+(-2)*o+(-6)*j+12*d+ -2097152):=by
 have low:=uc2 false
 have high:=uc2 true
 clear uc2 wide
 simp only[slit72,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,cap63,
  ite_false,ite_true,Tag.zero,Tag.route,Tag.limit,ufS,ue7,grade,ufq,Route.cap,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at *
 omega
theorem uC9P {flag active flat pure fine even deeper top:Bool} {tier:wdb} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ}
    (first:0<=grade .ea k l s a d j z p b y P R v T
     ((Tag.route .ea).cap ((B-2097152)/2+2*T) m R) (slit72 .ea (Tag.limit .ea B D m) (a+2*R-(k+4*v)/2) (m+R-D)))
    (snd:0<=ue7 .ea k l s a d j z p b y P R v T
     ((Tag.route .ea).cap ((B-2097152)/2+2*T) m R) (Tag.limit .ea B D m))
    (payoff:0<=ufS .ea k l s a d j z p b y P R v T
     ((Tag.route .ea).cap ((B-2097152)/2+2*T) m R) (Tag.limit .ea B D m))
    (bonus:0<=ufP .ea flag k l s a d j z p b y P R v T
     V (Tag.limit .ea B D m) (cap63 .ea flag B D))
    (bonus64:0<=ufT .ea flag active k l s a d j z p b y P R v T
     V (Tag.limit .ea B D m) (cap63 .ea flag B D) E)
    (bonus65:0<=ufK .ea flag active k l s a d j z p b y P R v T
     V (Tag.limit .ea B D m) (cap63 .ea flag B D) E)
    (bonus66:0<=ufb .ea flag active k l s a d j z p b y P R v T
     V (Tag.limit .ea B D m) (cap63 .ea flag B D) E)
    (bonus66b:0<=ufp .ea flag active k l s a d j z p b y P R v T
     V (Tag.limit .ea B D m) (cap63 .ea flag B D) E)
    (bonus67:0<=ufH .ea flag flat k l s a d j z p b y P R v T
     V (Tag.limit .ea B D m) (cap63 .ea flag B D) ((B-2097152-4*T)/4))
    (bonus68:0<=ufQ .ea flag flat pure k l s a d j z p b y P R v T
     V (Tag.limit .ea B D m) (cap63 .ea flag B D) ((B-2097152-4*T)/4))
    (bonus69:0<=ufi .ea flag flat pure fine even k l s a d j z p b y P R v T
     V (Tag.limit .ea B D m) (cap63 .ea flag B D) ((B-2097152-4*T)/4) E (2*u))
    (ufk:0<=ufL .ea flag flat pure fine even k l s a d j z p b y P R v T
     V (Tag.limit .ea B D m) (cap63 .ea flag B D) ((B-2097152-4*T)/4) E (2*u))
    (uc2:∀ alt,0<=ufY .ea flag active flat pure fine even alt deeper top tier k l s a d j z p b y P R v T V (Tag.limit .ea B D m) (cap63 .ea flag B D) ((B-2097152-4*T)/4) E (2*u))
    (wide:∀ n,wep n .ea flag active flat pure fine even deeper top tier->0<=ufq n k l s a d j z p b y P R v T V (Tag.limit .ea B D m) (cap63 .ea flag B D) ((B-2097152-4*T)/4) E (u+bd))
    (bonus67b:0<=ufh .ea flag active k l s a d j z p b y P R v T
     V (Tag.limit .ea B D m) (cap63 .ea flag B D) E)
    (vc:V<=(Tag.route .ea).cap ((B-2097152)/2+2*T) m R)
    (strong:Tag.ea=.pb->2*V<=4*T+max (k+4*v-2*o-2*R) (2*m))
    (zero:Tag.zero .ea=true->m=u-y) (cap:4*(m+y)<=a+h-2*j) (tr:R=T+524288) (de:2*D=e-2*o) (loss:l=1048576+o-e) (den:fo=d+2*bd):(0<=-12582912+48*p+(-4)*R+8*j+(-8)*y+8*u+(-16)*d+3*B+(-48)*v+16*(k+4*v)+4*e/\0<=-12582912+64*p+(-4)*R+(-8)*j+(-8)*y+8*u+16*d+3*B+(-40)*v+(-8)*z+(-16)*b+8*a+16*(k+4*v)+4*e):=by
 have low:=uc2 false
 have high:=uc2 true
 clear uc2 wide
 simp only[slit72,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,cap63,
  ite_false,ite_true,Tag.zero,Tag.route,Tag.limit,ufS,ue7,grade,ufq,Route.cap,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at *
 omega
theorem uC9Q {flag active flat pure fine even deeper top:Bool} {tier:wdb} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ}
    (first:0<=grade .eb k l s a d j z p b y P R v T
     ((Tag.route .eb).cap ((B-2097152)/2+2*T) m R) (slit72 .eb (Tag.limit .eb B D m) (a+2*R-(k+4*v)/2) (m+R-D)))
    (snd:0<=ue7 .eb k l s a d j z p b y P R v T
     ((Tag.route .eb).cap ((B-2097152)/2+2*T) m R) (Tag.limit .eb B D m))
    (payoff:0<=ufS .eb k l s a d j z p b y P R v T
     ((Tag.route .eb).cap ((B-2097152)/2+2*T) m R) (Tag.limit .eb B D m))
    (bonus:0<=ufP .eb flag k l s a d j z p b y P R v T
     V (Tag.limit .eb B D m) (cap63 .eb flag B D))
    (bonus64:0<=ufT .eb flag active k l s a d j z p b y P R v T
     V (Tag.limit .eb B D m) (cap63 .eb flag B D) E)
    (bonus65:0<=ufK .eb flag active k l s a d j z p b y P R v T
     V (Tag.limit .eb B D m) (cap63 .eb flag B D) E)
    (bonus66:0<=ufb .eb flag active k l s a d j z p b y P R v T
     V (Tag.limit .eb B D m) (cap63 .eb flag B D) E)
    (bonus66b:0<=ufp .eb flag active k l s a d j z p b y P R v T
     V (Tag.limit .eb B D m) (cap63 .eb flag B D) E)
    (bonus67:0<=ufH .eb flag flat k l s a d j z p b y P R v T
     V (Tag.limit .eb B D m) (cap63 .eb flag B D) ((B-2097152-4*T)/4))
    (bonus68:0<=ufQ .eb flag flat pure k l s a d j z p b y P R v T
     V (Tag.limit .eb B D m) (cap63 .eb flag B D) ((B-2097152-4*T)/4))
    (bonus69:0<=ufi .eb flag flat pure fine even k l s a d j z p b y P R v T
     V (Tag.limit .eb B D m) (cap63 .eb flag B D) ((B-2097152-4*T)/4) E (2*u))
    (ufk:0<=ufL .eb flag flat pure fine even k l s a d j z p b y P R v T
     V (Tag.limit .eb B D m) (cap63 .eb flag B D) ((B-2097152-4*T)/4) E (2*u))
    (uc2:∀ alt,0<=ufY .eb flag active flat pure fine even alt deeper top tier k l s a d j z p b y P R v T V (Tag.limit .eb B D m) (cap63 .eb flag B D) ((B-2097152-4*T)/4) E (2*u))
    (wide:∀ n,wep n .eb flag active flat pure fine even deeper top tier->0<=ufq n k l s a d j z p b y P R v T V (Tag.limit .eb B D m) (cap63 .eb flag B D) ((B-2097152-4*T)/4) E (u+bd))
    (bonus67b:0<=ufh .eb flag active k l s a d j z p b y P R v T
     V (Tag.limit .eb B D m) (cap63 .eb flag B D) E)
    (vc:V<=(Tag.route .eb).cap ((B-2097152)/2+2*T) m R)
    (strong:Tag.eb=.pb->2*V<=4*T+max (k+4*v-2*o-2*R) (2*m))
    (zero:Tag.zero .eb=true->m=u-y) (cap:4*(m+y)<=a+h-2*j) (tr:R=T+524288) (de:2*D=e-2*o) (loss:l=1048576+o-e) (den:fo=d+2*bd):(0<=-4194304+28*p+4*R+4*y+4*d+B+(-32)*v+(-4)*s+(-4)*z+4*a+8*(k+4*v)/\0<=-4194304+24*p+4*R+B+(-32)*v+(-4)*s+4*a+8*(k+4*v)):=by
 have extra0:=wide .even1_0 .even1_0
 have low:=uc2 false
 have high:=uc2 true
 clear uc2 wide
 simp only[slit72,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,cap63,
  ite_false,ite_true,Tag.zero,Tag.route,Tag.limit,ufS,ue7,grade,ufq,Route.cap,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at *
 omega
theorem uC9s {active flat pure fine even deeper top:Bool} {tier:wdb} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ}
    (first:0<=grade .pa k l s a d j z p b y P R v T
     ((Tag.route .pa).cap ((B-2097152)/2+2*T) m R) (slit72 .pa (Tag.limit .pa B D m) (a+2*R-(k+4*v)/2) (m+R-D)))
    (snd:0<=ue7 .pa k l s a d j z p b y P R v T
     ((Tag.route .pa).cap ((B-2097152)/2+2*T) m R) (Tag.limit .pa B D m))
    (payoff:0<=ufS .pa k l s a d j z p b y P R v T
     ((Tag.route .pa).cap ((B-2097152)/2+2*T) m R) (Tag.limit .pa B D m))
    (bonus:0<=ufP .pa false k l s a d j z p b y P R v T
     V (Tag.limit .pa B D m) (cap63 .pa false B D))
    (bonus64:0<=ufT .pa false active k l s a d j z p b y P R v T
     V (Tag.limit .pa B D m) (cap63 .pa false B D) E)
    (bonus65:0<=ufK .pa false active k l s a d j z p b y P R v T
     V (Tag.limit .pa B D m) (cap63 .pa false B D) E)
    (bonus66:0<=ufb .pa false active k l s a d j z p b y P R v T
     V (Tag.limit .pa B D m) (cap63 .pa false B D) E)
    (bonus66b:0<=ufp .pa false active k l s a d j z p b y P R v T
     V (Tag.limit .pa B D m) (cap63 .pa false B D) E)
    (bonus67:0<=ufH .pa false flat k l s a d j z p b y P R v T
     V (Tag.limit .pa B D m) (cap63 .pa false B D) ((B-2097152-4*T)/4))
    (bonus68:0<=ufQ .pa false flat pure k l s a d j z p b y P R v T
     V (Tag.limit .pa B D m) (cap63 .pa false B D) ((B-2097152-4*T)/4))
    (bonus69:0<=ufi .pa false flat pure fine even k l s a d j z p b y P R v T
     V (Tag.limit .pa B D m) (cap63 .pa false B D) ((B-2097152-4*T)/4) E (2*u))
    (ufk:0<=ufL .pa false flat pure fine even k l s a d j z p b y P R v T
     V (Tag.limit .pa B D m) (cap63 .pa false B D) ((B-2097152-4*T)/4) E (2*u))
    (uc2:∀ alt,0<=ufY .pa false active flat pure fine even alt deeper top tier k l s a d j z p b y P R v T V (Tag.limit .pa B D m) (cap63 .pa false B D) ((B-2097152-4*T)/4) E (2*u))
    (wide:∀ n,wep n .pa false active flat pure fine even deeper top tier->0<=ufq n k l s a d j z p b y P R v T V (Tag.limit .pa B D m) (cap63 .pa false B D) ((B-2097152-4*T)/4) E (u+bd))
    (bonus67b:0<=ufh .pa false active k l s a d j z p b y P R v T
     V (Tag.limit .pa B D m) (cap63 .pa false B D) E)
    (vc:V<=(Tag.route .pa).cap ((B-2097152)/2+2*T) m R)
    (strong:Tag.pa=.pb->2*V<=4*T+max (k+4*v-2*o-2*R) (2*m))
    (zero:Tag.zero .pa=true->m=u-y) (cap:4*(m+y)<=a+h-2*j) (tr:R=T+524288) (de:2*D=e-2*o) (loss:l=1048576+o-e) (den:fo=d+2*bd):(0<=-18874368+96*p+24*R+12*j+(-8)*d+3*B+(-96)*v+(-4)*z+(-16)*b+8*a+24*(k+4*v)/\0<=-20971520+92*p+20*R+2*j+5*B+(-48)*v+6*s+(-26)*b+12*a+22*(k+4*v)/\0<=4*p+(-4)*v+(-1)*s+(-2)*z+a+(k+4*v)/\0<=28*p+(-32)*v+(-4)*z+4*a+8*(k+4*v)+4*R+1*B+(-4)*s+ -4194304):=by
 have extra0:=wide .product0_0 .product0_0
 have low:=uc2 false
 have high:=uc2 true
 have c75:=wide .c75gW .c75gW
 clear uc2 wide
 simp only[slit72,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,cap63,
  ite_false,ite_true,Tag.zero,Tag.route,Tag.limit,ufS,ue7,grade,ufq,Route.cap,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at *
 omega
theorem uC9t {active flat pure fine even deeper top:Bool} {tier:wdb} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ}
    (first:0<=grade .pa k l s a d j z p b y P R v T
     ((Tag.route .pa).cap ((B-2097152)/2+2*T) m R) (slit72 .pa (Tag.limit .pa B D m) (a+2*R-(k+4*v)/2) (m+R-D)))
    (snd:0<=ue7 .pa k l s a d j z p b y P R v T
     ((Tag.route .pa).cap ((B-2097152)/2+2*T) m R) (Tag.limit .pa B D m))
    (payoff:0<=ufS .pa k l s a d j z p b y P R v T
     ((Tag.route .pa).cap ((B-2097152)/2+2*T) m R) (Tag.limit .pa B D m))
    (bonus:0<=ufP .pa true k l s a d j z p b y P R v T
     V (Tag.limit .pa B D m) (cap63 .pa true B D))
    (bonus64:0<=ufT .pa true active k l s a d j z p b y P R v T
     V (Tag.limit .pa B D m) (cap63 .pa true B D) E)
    (bonus65:0<=ufK .pa true active k l s a d j z p b y P R v T
     V (Tag.limit .pa B D m) (cap63 .pa true B D) E)
    (bonus66:0<=ufb .pa true active k l s a d j z p b y P R v T
     V (Tag.limit .pa B D m) (cap63 .pa true B D) E)
    (bonus66b:0<=ufp .pa true active k l s a d j z p b y P R v T
     V (Tag.limit .pa B D m) (cap63 .pa true B D) E)
    (bonus67:0<=ufH .pa true flat k l s a d j z p b y P R v T
     V (Tag.limit .pa B D m) (cap63 .pa true B D) ((B-2097152-4*T)/4))
    (bonus68:0<=ufQ .pa true flat pure k l s a d j z p b y P R v T
     V (Tag.limit .pa B D m) (cap63 .pa true B D) ((B-2097152-4*T)/4))
    (bonus69:0<=ufi .pa true flat pure fine even k l s a d j z p b y P R v T
     V (Tag.limit .pa B D m) (cap63 .pa true B D) ((B-2097152-4*T)/4) E (2*u))
    (ufk:0<=ufL .pa true flat pure fine even k l s a d j z p b y P R v T
     V (Tag.limit .pa B D m) (cap63 .pa true B D) ((B-2097152-4*T)/4) E (2*u))
    (uc2:∀ alt,0<=ufY .pa true active flat pure fine even alt deeper top tier k l s a d j z p b y P R v T V (Tag.limit .pa B D m) (cap63 .pa true B D) ((B-2097152-4*T)/4) E (2*u))
    (wide:∀ n,wep n .pa true active flat pure fine even deeper top tier->0<=ufq n k l s a d j z p b y P R v T V (Tag.limit .pa B D m) (cap63 .pa true B D) ((B-2097152-4*T)/4) E (u+bd))
    (bonus67b:0<=ufh .pa true active k l s a d j z p b y P R v T
     V (Tag.limit .pa B D m) (cap63 .pa true B D) E)
    (vc:V<=(Tag.route .pa).cap ((B-2097152)/2+2*T) m R)
    (strong:Tag.pa=.pb->2*V<=4*T+max (k+4*v-2*o-2*R) (2*m))
    (zero:Tag.zero .pa=true->m=u-y) (cap:4*(m+y)<=a+h-2*j) (tr:R=T+524288) (de:2*D=e-2*o) (loss:l=1048576+o-e) (den:fo=d+2*bd):(0<=-6291456+28*p+(-2)*o+2*j+(-2)*d+B+(-18)*v+(-2)*z+(-4)*b+2*a+8*(k+4*v)+2*e/\0<=-18874368+96*p-96*v-4*z-16*b+8*a+24*(k+4*v)+24*R+12*j-8*d+3*B)\/(0<=-3145728+14*p+o+j+(-1)*d+B+(-9)*v+(-1)*z+(-2)*b+a+4*(k+4*v)/\0<=96*p+(-96)*v+(-4)*z+(-16)*b+8*a+24*(k+4*v)+24*R+12*j+(-8)*d+3*B+ -18874368):=by
 have low:=uc2 false
 have high:=uc2 true
 clear uc2 wide
 simp only[slit72,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,cap63,
  ite_false,ite_true,Tag.zero,Tag.route,Tag.limit,ufS,ue7,grade,ufq,Route.cap,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at *
 omega
theorem uC9u {flag active flat pure fine even deeper top:Bool} {tier:wdb} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ}
    (first:0<=grade .pb k l s a d j z p b y P R v T
     ((Tag.route .pb).cap ((B-2097152)/2+2*T) m R) (slit72 .pb (Tag.limit .pb B D m) (a+2*R-(k+4*v)/2) (m+R-D)))
    (snd:0<=ue7 .pb k l s a d j z p b y P R v T
     ((Tag.route .pb).cap ((B-2097152)/2+2*T) m R) (Tag.limit .pb B D m))
    (payoff:0<=ufS .pb k l s a d j z p b y P R v T
     ((Tag.route .pb).cap ((B-2097152)/2+2*T) m R) (Tag.limit .pb B D m))
    (bonus:0<=ufP .pb flag k l s a d j z p b y P R v T
     V (Tag.limit .pb B D m) (cap63 .pb flag B D))
    (bonus64:0<=ufT .pb flag active k l s a d j z p b y P R v T
     V (Tag.limit .pb B D m) (cap63 .pb flag B D) E)
    (bonus65:0<=ufK .pb flag active k l s a d j z p b y P R v T
     V (Tag.limit .pb B D m) (cap63 .pb flag B D) E)
    (bonus66:0<=ufb .pb flag active k l s a d j z p b y P R v T
     V (Tag.limit .pb B D m) (cap63 .pb flag B D) E)
    (bonus66b:0<=ufp .pb flag active k l s a d j z p b y P R v T
     V (Tag.limit .pb B D m) (cap63 .pb flag B D) E)
    (bonus67:0<=ufH .pb flag flat k l s a d j z p b y P R v T
     V (Tag.limit .pb B D m) (cap63 .pb flag B D) ((B-2097152-4*T)/4))
    (bonus68:0<=ufQ .pb flag flat pure k l s a d j z p b y P R v T
     V (Tag.limit .pb B D m) (cap63 .pb flag B D) ((B-2097152-4*T)/4))
    (bonus69:0<=ufi .pb flag flat pure fine even k l s a d j z p b y P R v T
     V (Tag.limit .pb B D m) (cap63 .pb flag B D) ((B-2097152-4*T)/4) E (2*u))
    (ufk:0<=ufL .pb flag flat pure fine even k l s a d j z p b y P R v T
     V (Tag.limit .pb B D m) (cap63 .pb flag B D) ((B-2097152-4*T)/4) E (2*u))
    (uc2:∀ alt,0<=ufY .pb flag active flat pure fine even alt deeper top tier k l s a d j z p b y P R v T V (Tag.limit .pb B D m) (cap63 .pb flag B D) ((B-2097152-4*T)/4) E (2*u))
    (wide:∀ n,wep n .pb flag active flat pure fine even deeper top tier->0<=ufq n k l s a d j z p b y P R v T V (Tag.limit .pb B D m) (cap63 .pb flag B D) ((B-2097152-4*T)/4) E (u+bd))
    (bonus67b:0<=ufh .pb flag active k l s a d j z p b y P R v T
     V (Tag.limit .pb B D m) (cap63 .pb flag B D) E)
    (vc:V<=(Tag.route .pb).cap ((B-2097152)/2+2*T) m R)
    (strong:Tag.pb=.pb->2*V<=4*T+max (k+4*v-2*o-2*R) (2*m))
    (zero:Tag.zero .pb=true->m=u-y) (cap:4*(m+y)<=a+h-2*j) (tr:R=T+524288) (de:2*D=e-2*o) (loss:l=1048576+o-e) (den:fo=d+2*bd):(0<=-2097152+8*p+4*j+B+(-8)*v+2*(k+4*v)/\0<=-29360128+142*p+56*j+14*y+(-70)*d+14*B+(-77)*v+(-42)*z+(-2)*b+14*a+28*(k+4*v)/\0<=-524288+2*p+(-1)*o+j+(-2)*v+(k+4*v)/\0<=-2097152+8*p+4*j+2*y+(-2)*d+B+(-8)*v+2*z+(-2)*b+2*(k+4*v)/\0<=-2097152+8*p-8*v+2*(k+4*v)+4*j+2*y-2*d+1*B)\/(0<=-2097152+8*p+4*j+B+(-8)*v+2*(k+4*v)/\0<=-29360128+142*p+56*j+14*y+(-70)*d+14*B+(-77)*v+(-42)*z+(-2)*b+14*a+28*(k+4*v)/\0<=-7864320+51*p+7*R+j+2*d+2*B+(-42)*v+(-2)*z+(-15)*b+3*a+11*(k+4*v)/\0<=-7340032+74*p+14*R+10*j+(-12)*y+12*u+(-12)*d+(-55)*v+(-8)*s+(-12)*z+(-18)*b+6*a+14*(k+4*v)/\0<=-7864320+22*p+15*R+13*j+(-13)*y+14*u+(-12)*d+(-15)*v+4*s+2*z+(-6)*b+3*a+5*(k+4*v)/\(0<=2*p+(-2)*v+1*(k+4*v)+(-1)*o+1*j+ -524288\/0<=4*p+(-4)*v+1*(k+4*v)+2*R+2*j+(-2)*y+2*u+ -1048576)/\0<=-2097152+8*p-8*v+2*z-2*b+2*(k+4*v)+4*j+2*y-2*d+B):=by
 have extra0:=wide .product3_0 .product3_0
 have extra76gZ:=wide .extra76gZ .extra76gZ
 have low:=uc2 false
 have high:=uc2 true
 have key75:=strong rfl
 clear uc2 wide
 simp only[slit72,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,cap63,
  ite_false,ite_true,Tag.zero,Tag.route,Tag.limit,ufS,ue7,grade,ufq,Route.cap,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at *
 omega
theorem uC9v {flag active pure fine even deeper top:Bool} {tier:wdb} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ}
    (first:0<=grade .qa k l s a d j z p b y P R v T
     ((Tag.route .qa).cap ((B-2097152)/2+2*T) m R) (slit72 .qa (Tag.limit .qa B D m) (a+2*R-(k+4*v)/2) (m+R-D)))
    (snd:0<=ue7 .qa k l s a d j z p b y P R v T
     ((Tag.route .qa).cap ((B-2097152)/2+2*T) m R) (Tag.limit .qa B D m))
    (payoff:0<=ufS .qa k l s a d j z p b y P R v T
     ((Tag.route .qa).cap ((B-2097152)/2+2*T) m R) (Tag.limit .qa B D m))
    (bonus:0<=ufP .qa flag k l s a d j z p b y P R v T
     V (Tag.limit .qa B D m) (cap63 .qa flag B D))
    (bonus64:0<=ufT .qa flag active k l s a d j z p b y P R v T
     V (Tag.limit .qa B D m) (cap63 .qa flag B D) E)
    (bonus65:0<=ufK .qa flag active k l s a d j z p b y P R v T
     V (Tag.limit .qa B D m) (cap63 .qa flag B D) E)
    (bonus66:0<=ufb .qa flag active k l s a d j z p b y P R v T
     V (Tag.limit .qa B D m) (cap63 .qa flag B D) E)
    (bonus66b:0<=ufp .qa flag active k l s a d j z p b y P R v T
     V (Tag.limit .qa B D m) (cap63 .qa flag B D) E)
    (bonus67:0<=ufH .qa flag false k l s a d j z p b y P R v T
     V (Tag.limit .qa B D m) (cap63 .qa flag B D) ((B-2097152-4*T)/4))
    (bonus68:0<=ufQ .qa flag false pure k l s a d j z p b y P R v T
     V (Tag.limit .qa B D m) (cap63 .qa flag B D) ((B-2097152-4*T)/4))
    (bonus69:0<=ufi .qa flag false pure fine even k l s a d j z p b y P R v T
     V (Tag.limit .qa B D m) (cap63 .qa flag B D) ((B-2097152-4*T)/4) E (2*u))
    (ufk:0<=ufL .qa flag false pure fine even k l s a d j z p b y P R v T
     V (Tag.limit .qa B D m) (cap63 .qa flag B D) ((B-2097152-4*T)/4) E (2*u))
    (uc2:∀ alt,0<=ufY .qa flag active false pure fine even alt deeper top tier k l s a d j z p b y P R v T V (Tag.limit .qa B D m) (cap63 .qa flag B D) ((B-2097152-4*T)/4) E (2*u))
    (wide:∀ n,wep n .qa flag active false pure fine even deeper top tier->0<=ufq n k l s a d j z p b y P R v T V (Tag.limit .qa B D m) (cap63 .qa flag B D) ((B-2097152-4*T)/4) E (u+bd))
    (bonus67b:0<=ufh .qa flag active k l s a d j z p b y P R v T
     V (Tag.limit .qa B D m) (cap63 .qa flag B D) E)
    (vc:V<=(Tag.route .qa).cap ((B-2097152)/2+2*T) m R)
    (strong:Tag.qa=.pb->2*V<=4*T+max (k+4*v-2*o-2*R) (2*m))
    (zero:Tag.zero .qa=true->m=u-y) (cap:4*(m+y)<=a+h-2*j) (tr:R=T+524288) (de:2*D=e-2*o) (loss:l=1048576+o-e) (den:fo=d+2*bd):(0<=-3145728+13*p+(-3)*o+(-2)*R+(-12)*v+(-1)*a+4*(k+4*v)+3*e/\0<=-3145727+13*p+(-3)*o+2*R+(-12)*v+a+3*(k+4*v)+3*e)\/(0<=-3145728+13*p+(-3)*o+(-2)*R+(-12)*v+(-1)*a+4*(k+4*v)+3*e/\0<=-3145727+13*p+(-3)*o+2*R+(-12)*v+a+3*(k+4*v)+3*e)\/(0<=-3145728+13*p+(-1)*o+(-2)*y+2*u+(-12)*v+(-1)*a+4*(k+4*v)+2*e)\/(0<=-3145728+13*p+(-1)*o+(-2)*y+2*u+(-12)*v+(-1)*a+4*(k+4*v)+2*e):=by
 have low:=uc2 false
 have high:=uc2 true
 clear uc2 wide
 simp only[slit72,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,cap63,
  ite_false,ite_true,Tag.zero,Tag.route,Tag.limit,ufS,ue7,grade,ufq,Route.cap,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at *
 omega
theorem uC9w {flag active pure fine even deeper top:Bool} {tier:wdb} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ}
    (first:0<=grade .qa k l s a d j z p b y P R v T
     ((Tag.route .qa).cap ((B-2097152)/2+2*T) m R) (slit72 .qa (Tag.limit .qa B D m) (a+2*R-(k+4*v)/2) (m+R-D)))
    (snd:0<=ue7 .qa k l s a d j z p b y P R v T
     ((Tag.route .qa).cap ((B-2097152)/2+2*T) m R) (Tag.limit .qa B D m))
    (payoff:0<=ufS .qa k l s a d j z p b y P R v T
     ((Tag.route .qa).cap ((B-2097152)/2+2*T) m R) (Tag.limit .qa B D m))
    (bonus:0<=ufP .qa flag k l s a d j z p b y P R v T
     V (Tag.limit .qa B D m) (cap63 .qa flag B D))
    (bonus64:0<=ufT .qa flag active k l s a d j z p b y P R v T
     V (Tag.limit .qa B D m) (cap63 .qa flag B D) E)
    (bonus65:0<=ufK .qa flag active k l s a d j z p b y P R v T
     V (Tag.limit .qa B D m) (cap63 .qa flag B D) E)
    (bonus66:0<=ufb .qa flag active k l s a d j z p b y P R v T
     V (Tag.limit .qa B D m) (cap63 .qa flag B D) E)
    (bonus66b:0<=ufp .qa flag active k l s a d j z p b y P R v T
     V (Tag.limit .qa B D m) (cap63 .qa flag B D) E)
    (bonus67:0<=ufH .qa flag true k l s a d j z p b y P R v T
     V (Tag.limit .qa B D m) (cap63 .qa flag B D) ((B-2097152-4*T)/4))
    (bonus68:0<=ufQ .qa flag true pure k l s a d j z p b y P R v T
     V (Tag.limit .qa B D m) (cap63 .qa flag B D) ((B-2097152-4*T)/4))
    (bonus69:0<=ufi .qa flag true pure fine even k l s a d j z p b y P R v T
     V (Tag.limit .qa B D m) (cap63 .qa flag B D) ((B-2097152-4*T)/4) E (2*u))
    (ufk:0<=ufL .qa flag true pure fine even k l s a d j z p b y P R v T
     V (Tag.limit .qa B D m) (cap63 .qa flag B D) ((B-2097152-4*T)/4) E (2*u))
    (uc2:∀ alt,0<=ufY .qa flag active true pure fine even alt deeper top tier k l s a d j z p b y P R v T V (Tag.limit .qa B D m) (cap63 .qa flag B D) ((B-2097152-4*T)/4) E (2*u))
    (wide:∀ n,wep n .qa flag active true pure fine even deeper top tier->0<=ufq n k l s a d j z p b y P R v T V (Tag.limit .qa B D m) (cap63 .qa flag B D) ((B-2097152-4*T)/4) E (u+bd))
    (bonus67b:0<=ufh .qa flag active k l s a d j z p b y P R v T
     V (Tag.limit .qa B D m) (cap63 .qa flag B D) E)
    (vc:V<=(Tag.route .qa).cap ((B-2097152)/2+2*T) m R)
    (strong:Tag.qa=.pb->2*V<=4*T+max (k+4*v-2*o-2*R) (2*m))
    (zero:Tag.zero .qa=true->m=u-y) (cap:4*(m+y)<=a+h-2*j) (tr:R=T+524288) (de:2*D=e-2*o) (loss:l=1048576+o-e) (den:fo=d+2*bd):(0<=-3145728+13*p+(-3)*o+(-2)*R+(-12)*v+(-1)*a+4*(k+4*v)+3*e/\0<=-3145727+13*p+(-3)*o+2*R+(-12)*v+a+3*(k+4*v)+3*e)\/(0<=-3145728+13*p+(-3)*o+(-2)*R+(-12)*v+(-1)*a+4*(k+4*v)+3*e/\0<=-3145727+13*p+(-3)*o+2*R+(-12)*v+a+3*(k+4*v)+3*e)\/(0<=-3145728+13*p+(-1)*o+(-2)*y+2*u+(-12)*v+(-1)*a+4*(k+4*v)+2*e)\/(0<=-3145728+13*p+(-1)*o+(-2)*y+2*u+(-12)*v+(-1)*a+4*(k+4*v)+2*e):=by
 have low:=uc2 false
 have high:=uc2 true
 clear uc2 wide
 simp only[slit72,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,cap63,
  ite_false,ite_true,Tag.zero,Tag.route,Tag.limit,ufS,ue7,grade,ufq,Route.cap,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at *
 omega
theorem uC9x {flag active flat pure fine even deeper top:Bool} {tier:wdb} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ}
    (first:0<=grade .qb k l s a d j z p b y P R v T
     ((Tag.route .qb).cap ((B-2097152)/2+2*T) m R) (slit72 .qb (Tag.limit .qb B D m) (a+2*R-(k+4*v)/2) (m+R-D)))
    (snd:0<=ue7 .qb k l s a d j z p b y P R v T
     ((Tag.route .qb).cap ((B-2097152)/2+2*T) m R) (Tag.limit .qb B D m))
    (payoff:0<=ufS .qb k l s a d j z p b y P R v T
     ((Tag.route .qb).cap ((B-2097152)/2+2*T) m R) (Tag.limit .qb B D m))
    (bonus:0<=ufP .qb flag k l s a d j z p b y P R v T
     V (Tag.limit .qb B D m) (cap63 .qb flag B D))
    (bonus64:0<=ufT .qb flag active k l s a d j z p b y P R v T
     V (Tag.limit .qb B D m) (cap63 .qb flag B D) E)
    (bonus65:0<=ufK .qb flag active k l s a d j z p b y P R v T
     V (Tag.limit .qb B D m) (cap63 .qb flag B D) E)
    (bonus66:0<=ufb .qb flag active k l s a d j z p b y P R v T
     V (Tag.limit .qb B D m) (cap63 .qb flag B D) E)
    (bonus66b:0<=ufp .qb flag active k l s a d j z p b y P R v T
     V (Tag.limit .qb B D m) (cap63 .qb flag B D) E)
    (bonus67:0<=ufH .qb flag flat k l s a d j z p b y P R v T
     V (Tag.limit .qb B D m) (cap63 .qb flag B D) ((B-2097152-4*T)/4))
    (bonus68:0<=ufQ .qb flag flat pure k l s a d j z p b y P R v T
     V (Tag.limit .qb B D m) (cap63 .qb flag B D) ((B-2097152-4*T)/4))
    (bonus69:0<=ufi .qb flag flat pure fine even k l s a d j z p b y P R v T
     V (Tag.limit .qb B D m) (cap63 .qb flag B D) ((B-2097152-4*T)/4) E (2*u))
    (ufk:0<=ufL .qb flag flat pure fine even k l s a d j z p b y P R v T
     V (Tag.limit .qb B D m) (cap63 .qb flag B D) ((B-2097152-4*T)/4) E (2*u))
    (uc2:∀ alt,0<=ufY .qb flag active flat pure fine even alt deeper top tier k l s a d j z p b y P R v T V (Tag.limit .qb B D m) (cap63 .qb flag B D) ((B-2097152-4*T)/4) E (2*u))
    (wide:∀ n,wep n .qb flag active flat pure fine even deeper top tier->0<=ufq n k l s a d j z p b y P R v T V (Tag.limit .qb B D m) (cap63 .qb flag B D) ((B-2097152-4*T)/4) E (u+bd))
    (bonus67b:0<=ufh .qb flag active k l s a d j z p b y P R v T
     V (Tag.limit .qb B D m) (cap63 .qb flag B D) E)
    (vc:V<=(Tag.route .qb).cap ((B-2097152)/2+2*T) m R)
    (strong:Tag.qb=.pb->2*V<=4*T+max (k+4*v-2*o-2*R) (2*m))
    (zero:Tag.zero .qb=true->m=u-y) (cap:4*(m+y)<=a+h-2*j) (tr:R=T+524288) (de:2*D=e-2*o) (loss:l=1048576+o-e) (den:fo=d+2*bd):(0<=-1048576+23*p+(-1)*o+(-2)*R+3*j+4*y+4*u+2*d+(-10)*v+(-4)*s+(-2)*z+(-15)*b+3*(k+4*v)+e):=by
 have low:=uc2 false
 have high:=uc2 true
 clear uc2 wide
 simp only[slit72,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,cap63,
  ite_false,ite_true,Tag.zero,Tag.route,Tag.limit,ufS,ue7,grade,ufq,Route.cap,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at *
 omega
theorem uC9T {flag active flat pure fine even deeper top:Bool} {tier:wdb} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ}
    (first:0<=grade .lg k l s a d j z p b y P R v T
     ((Tag.route .lg).cap ((B-2097152)/2+2*T) m R) (slit72 .lg (Tag.limit .lg B D m) (a+2*R-(k+4*v)/2) (m+R-D)))
    (snd:0<=ue7 .lg k l s a d j z p b y P R v T
     ((Tag.route .lg).cap ((B-2097152)/2+2*T) m R) (Tag.limit .lg B D m))
    (payoff:0<=ufS .lg k l s a d j z p b y P R v T
     ((Tag.route .lg).cap ((B-2097152)/2+2*T) m R) (Tag.limit .lg B D m))
    (bonus:0<=ufP .lg flag k l s a d j z p b y P R v T
     V (Tag.limit .lg B D m) (cap63 .lg flag B D))
    (bonus64:0<=ufT .lg flag active k l s a d j z p b y P R v T
     V (Tag.limit .lg B D m) (cap63 .lg flag B D) E)
    (bonus65:0<=ufK .lg flag active k l s a d j z p b y P R v T
     V (Tag.limit .lg B D m) (cap63 .lg flag B D) E)
    (bonus66:0<=ufb .lg flag active k l s a d j z p b y P R v T
     V (Tag.limit .lg B D m) (cap63 .lg flag B D) E)
    (bonus66b:0<=ufp .lg flag active k l s a d j z p b y P R v T
     V (Tag.limit .lg B D m) (cap63 .lg flag B D) E)
    (bonus67:0<=ufH .lg flag flat k l s a d j z p b y P R v T
     V (Tag.limit .lg B D m) (cap63 .lg flag B D) ((B-2097152-4*T)/4))
    (bonus68:0<=ufQ .lg flag flat pure k l s a d j z p b y P R v T
     V (Tag.limit .lg B D m) (cap63 .lg flag B D) ((B-2097152-4*T)/4))
    (bonus69:0<=ufi .lg flag flat pure fine even k l s a d j z p b y P R v T
     V (Tag.limit .lg B D m) (cap63 .lg flag B D) ((B-2097152-4*T)/4) E (2*u))
    (ufk:0<=ufL .lg flag flat pure fine even k l s a d j z p b y P R v T
     V (Tag.limit .lg B D m) (cap63 .lg flag B D) ((B-2097152-4*T)/4) E (2*u))
    (uc2:∀ alt,0<=ufY .lg flag active flat pure fine even alt deeper top tier k l s a d j z p b y P R v T V (Tag.limit .lg B D m) (cap63 .lg flag B D) ((B-2097152-4*T)/4) E (2*u))
    (wide:∀ n,wep n .lg flag active flat pure fine even deeper top tier->0<=ufq n k l s a d j z p b y P R v T V (Tag.limit .lg B D m) (cap63 .lg flag B D) ((B-2097152-4*T)/4) E (u+bd))
    (bonus67b:0<=ufh .lg flag active k l s a d j z p b y P R v T
     V (Tag.limit .lg B D m) (cap63 .lg flag B D) E)
    (vc:V<=(Tag.route .lg).cap ((B-2097152)/2+2*T) m R)
    (strong:Tag.lg=.pb->2*V<=4*T+max (k+4*v-2*o-2*R) (2*m))
    (zero:Tag.zero .lg=true->m=u-y) (cap:4*(m+y)<=a+h-2*j) (tr:R=T+524288) (de:2*D=e-2*o) (loss:l=1048576+o-e) (den:fo=d+2*bd):(0<=-1048576+5*p+(-1)*o+j+(-2)*d+(-4)*v+(-1)*z+(k+4*v)+e/\0<=-1048576+5*p-4*v-1*b+1*(k+4*v)+1*e-1*o):=by
 have extra0:=wide .logarithm0_0 .logarithm0_0
 have extra76f4:=wide .extra76f4 .extra76f4
 have low:=uc2 false
 have high:=uc2 true
 clear uc2 wide
 simp only[slit72,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,cap63,
  ite_false,ite_true,Tag.zero,Tag.route,Tag.limit,ufS,ue7,grade,ufq,Route.cap,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at *
 omega
theorem uC9V {flag active flat pure fine even deeper top:Bool} {tier:wdb} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ}
    (first:0<=grade .np k l s a d j z p b y P R v T
     ((Tag.route .np).cap ((B-2097152)/2+2*T) m R) (slit72 .np (Tag.limit .np B D m) (a+2*R-(k+4*v)/2) (m+R-D)))
    (snd:0<=ue7 .np k l s a d j z p b y P R v T
     ((Tag.route .np).cap ((B-2097152)/2+2*T) m R) (Tag.limit .np B D m))
    (payoff:0<=ufS .np k l s a d j z p b y P R v T
     ((Tag.route .np).cap ((B-2097152)/2+2*T) m R) (Tag.limit .np B D m))
    (bonus:0<=ufP .np flag k l s a d j z p b y P R v T
     V (Tag.limit .np B D m) (cap63 .np flag B D))
    (bonus64:0<=ufT .np flag active k l s a d j z p b y P R v T
     V (Tag.limit .np B D m) (cap63 .np flag B D) E)
    (bonus65:0<=ufK .np flag active k l s a d j z p b y P R v T
     V (Tag.limit .np B D m) (cap63 .np flag B D) E)
    (bonus66:0<=ufb .np flag active k l s a d j z p b y P R v T
     V (Tag.limit .np B D m) (cap63 .np flag B D) E)
    (bonus66b:0<=ufp .np flag active k l s a d j z p b y P R v T
     V (Tag.limit .np B D m) (cap63 .np flag B D) E)
    (bonus67:0<=ufH .np flag flat k l s a d j z p b y P R v T
     V (Tag.limit .np B D m) (cap63 .np flag B D) ((B-2097152-4*T)/4))
    (bonus68:0<=ufQ .np flag flat pure k l s a d j z p b y P R v T
     V (Tag.limit .np B D m) (cap63 .np flag B D) ((B-2097152-4*T)/4))
    (bonus69:0<=ufi .np flag flat pure fine even k l s a d j z p b y P R v T
     V (Tag.limit .np B D m) (cap63 .np flag B D) ((B-2097152-4*T)/4) E (2*u))
    (ufk:0<=ufL .np flag flat pure fine even k l s a d j z p b y P R v T
     V (Tag.limit .np B D m) (cap63 .np flag B D) ((B-2097152-4*T)/4) E (2*u))
    (uc2:∀ alt,0<=ufY .np flag active flat pure fine even alt deeper top tier k l s a d j z p b y P R v T V (Tag.limit .np B D m) (cap63 .np flag B D) ((B-2097152-4*T)/4) E (2*u))
    (wide:∀ n,wep n .np flag active flat pure fine even deeper top tier->0<=ufq n k l s a d j z p b y P R v T V (Tag.limit .np B D m) (cap63 .np flag B D) ((B-2097152-4*T)/4) E (u+bd))
    (bonus67b:0<=ufh .np flag active k l s a d j z p b y P R v T
     V (Tag.limit .np B D m) (cap63 .np flag B D) E)
    (vc:V<=(Tag.route .np).cap ((B-2097152)/2+2*T) m R)
    (strong:Tag.np=.pb->2*V<=4*T+max (k+4*v-2*o-2*R) (2*m))
    (zero:Tag.zero .np=true->m=u-y) (cap:4*(m+y)<=a+h-2*j) (tr:R=T+524288) (de:2*D=e-2*o) (loss:l=1048576+o-e) (den:fo=d+2*bd):(0<=-4194304+16*p+4*R+4*d+4*P+B+(-16)*v+4*(k+4*v)):=by
 have low:=uc2 false
 have high:=uc2 true
 clear uc2 wide
 simp only[slit72,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,cap63,
  ite_false,ite_true,Tag.zero,Tag.route,Tag.limit,ufS,ue7,grade,ufq,Route.cap,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at *
 omega
theorem uC9r {flag active flat pure fine even deeper top:Bool} {tier:wdb} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ}
    (first:0<=grade .ns k l s a d j z p b y P R v T
     ((Tag.route .ns).cap ((B-2097152)/2+2*T) m R) (slit72 .ns (Tag.limit .ns B D m) (a+2*R-(k+4*v)/2) (m+R-D)))
    (snd:0<=ue7 .ns k l s a d j z p b y P R v T
     ((Tag.route .ns).cap ((B-2097152)/2+2*T) m R) (Tag.limit .ns B D m))
    (payoff:0<=ufS .ns k l s a d j z p b y P R v T
     ((Tag.route .ns).cap ((B-2097152)/2+2*T) m R) (Tag.limit .ns B D m))
    (bonus:0<=ufP .ns flag k l s a d j z p b y P R v T
     V (Tag.limit .ns B D m) (cap63 .ns flag B D))
    (bonus64:0<=ufT .ns flag active k l s a d j z p b y P R v T
     V (Tag.limit .ns B D m) (cap63 .ns flag B D) E)
    (bonus65:0<=ufK .ns flag active k l s a d j z p b y P R v T
     V (Tag.limit .ns B D m) (cap63 .ns flag B D) E)
    (bonus66:0<=ufb .ns flag active k l s a d j z p b y P R v T
     V (Tag.limit .ns B D m) (cap63 .ns flag B D) E)
    (bonus66b:0<=ufp .ns flag active k l s a d j z p b y P R v T
     V (Tag.limit .ns B D m) (cap63 .ns flag B D) E)
    (bonus67:0<=ufH .ns flag flat k l s a d j z p b y P R v T
     V (Tag.limit .ns B D m) (cap63 .ns flag B D) ((B-2097152-4*T)/4))
    (bonus68:0<=ufQ .ns flag flat pure k l s a d j z p b y P R v T
     V (Tag.limit .ns B D m) (cap63 .ns flag B D) ((B-2097152-4*T)/4))
    (bonus69:0<=ufi .ns flag flat pure fine even k l s a d j z p b y P R v T
     V (Tag.limit .ns B D m) (cap63 .ns flag B D) ((B-2097152-4*T)/4) E (2*u))
    (ufk:0<=ufL .ns flag flat pure fine even k l s a d j z p b y P R v T
     V (Tag.limit .ns B D m) (cap63 .ns flag B D) ((B-2097152-4*T)/4) E (2*u))
    (uc2:∀ alt,0<=ufY .ns flag active flat pure fine even alt deeper top tier k l s a d j z p b y P R v T V (Tag.limit .ns B D m) (cap63 .ns flag B D) ((B-2097152-4*T)/4) E (2*u))
    (wide:∀ n,wep n .ns flag active flat pure fine even deeper top tier->0<=ufq n k l s a d j z p b y P R v T V (Tag.limit .ns B D m) (cap63 .ns flag B D) ((B-2097152-4*T)/4) E (u+bd))
    (bonus67b:0<=ufh .ns flag active k l s a d j z p b y P R v T
     V (Tag.limit .ns B D m) (cap63 .ns flag B D) E)
    (vc:V<=(Tag.route .ns).cap ((B-2097152)/2+2*T) m R)
    (strong:Tag.ns=.pb->2*V<=4*T+max (k+4*v-2*o-2*R) (2*m))
    (zero:Tag.zero .ns=true->m=u-y) (cap:4*(m+y)<=a+h-2*j) (tr:R=T+524288) (de:2*D=e-2*o) (loss:l=1048576+o-e) (den:fo=d+2*bd):(0<=-6291456+32*p+(-6)*o+6*j+2*d+14*P+(-20)*v+(-4)*s+(-2)*z+(-4)*a+5*(k+4*v)+6*e):=by
 have low:=uc2 false
 have high:=uc2 true
 clear uc2 wide
 simp only[slit72,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,cap63,
  ite_false,ite_true,Tag.zero,Tag.route,Tag.limit,ufS,ue7,grade,ufq,Route.cap,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at *
 omega
theorem uC9W {flag active pure fine even deeper top:Bool} {tier:wdb} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ}
    (first:0<=grade .nq k l s a d j z p b y P R v T
     ((Tag.route .nq).cap ((B-2097152)/2+2*T) m R) (slit72 .nq (Tag.limit .nq B D m) (a+2*R-(k+4*v)/2) (m+R-D)))
    (snd:0<=ue7 .nq k l s a d j z p b y P R v T
     ((Tag.route .nq).cap ((B-2097152)/2+2*T) m R) (Tag.limit .nq B D m))
    (payoff:0<=ufS .nq k l s a d j z p b y P R v T
     ((Tag.route .nq).cap ((B-2097152)/2+2*T) m R) (Tag.limit .nq B D m))
    (bonus:0<=ufP .nq flag k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D))
    (bonus64:0<=ufT .nq flag active k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D) E)
    (bonus65:0<=ufK .nq flag active k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D) E)
    (bonus66:0<=ufb .nq flag active k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D) E)
    (bonus66b:0<=ufp .nq flag active k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D) E)
    (bonus67:0<=ufH .nq flag false k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D) ((B-2097152-4*T)/4))
    (bonus68:0<=ufQ .nq flag false pure k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D) ((B-2097152-4*T)/4))
    (bonus69:0<=ufi .nq flag false pure fine even k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D) ((B-2097152-4*T)/4) E (2*u))
    (ufk:0<=ufL .nq flag false pure fine even k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D) ((B-2097152-4*T)/4) E (2*u))
    (uc2:∀ alt,0<=ufY .nq flag active false pure fine even alt deeper top tier k l s a d j z p b y P R v T V (Tag.limit .nq B D m) (cap63 .nq flag B D) ((B-2097152-4*T)/4) E (2*u))
    (wide:∀ n,wep n .nq flag active false pure fine even deeper top tier->0<=ufq n k l s a d j z p b y P R v T V (Tag.limit .nq B D m) (cap63 .nq flag B D) ((B-2097152-4*T)/4) E (u+bd))
    (bonus67b:0<=ufh .nq flag active k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D) E)
    (vc:V<=(Tag.route .nq).cap ((B-2097152)/2+2*T) m R)
    (strong:Tag.nq=.pb->2*V<=4*T+max (k+4*v-2*o-2*R) (2*m))
    (zero:Tag.zero .nq=true->m=u-y) (cap:4*(m+y)<=a+h-2*j) (tr:R=T+524288) (de:2*D=e-2*o) (loss:l=1048576+o-e) (den:fo=d+2*bd):(0<=-3145728+24*p+(-3)*o+(-2)*R+2*j+(-1)*d+3*P+(-26)*v+(-6)*s+7*(k+4*v)+3*e/\0<=-4718592+49*p+(-4)*o+(-1)*R+4*d+4*P+(-48)*v+(-10)*s+(-1)*z+(-8)*b+a+12*(k+4*v)+4*e/\0<=-16777216+88*p+(-4)*o+8*R+8*j+16*P+3*B+(-32)*v+(-8)*z+(-24)*b+8*a+16*(k+4*v)+4*e/\0<=28*p+(-32)*v+(-2)*z+2*a+8*(k+4*v)+3*e+(-3)*o+(-2)*R+1*j+2*d+4*P+(-8)*s+2*E+ -3145728/\0<=-6291456+57*p-63*v-4*z-b+4*a+16*(k+4*v)+6*e-6*o-4*R+j+6*d+8*P-16*s+E):=by
 have low:=uc2 false
 have high:=uc2 true
 clear uc2 wide
 simp only[slit72,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,cap63,
  ite_false,ite_true,Tag.zero,Tag.route,Tag.limit,ufS,ue7,grade,ufq,Route.cap,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at *
 omega
theorem uC9X {flag active deeper top:Bool} {tier:wdb} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ}
    (first:0<=grade .nq k l s a d j z p b y P R v T
     ((Tag.route .nq).cap ((B-2097152)/2+2*T) m R) (slit72 .nq (Tag.limit .nq B D m) (a+2*R-(k+4*v)/2) (m+R-D)))
    (snd:0<=ue7 .nq k l s a d j z p b y P R v T
     ((Tag.route .nq).cap ((B-2097152)/2+2*T) m R) (Tag.limit .nq B D m))
    (payoff:0<=ufS .nq k l s a d j z p b y P R v T
     ((Tag.route .nq).cap ((B-2097152)/2+2*T) m R) (Tag.limit .nq B D m))
    (bonus:0<=ufP .nq flag k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D))
    (bonus64:0<=ufT .nq flag active k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D) E)
    (bonus65:0<=ufK .nq flag active k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D) E)
    (bonus66:0<=ufb .nq flag active k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D) E)
    (bonus66b:0<=ufp .nq flag active k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D) E)
    (bonus67:0<=ufH .nq flag true k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D) ((B-2097152-4*T)/4))
    (bonus68:0<=ufQ .nq flag true true k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D) ((B-2097152-4*T)/4))
    (bonus69:0<=ufi .nq flag true true true false k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D) ((B-2097152-4*T)/4) E (2*u))
    (ufk:0<=ufL .nq flag true true true false k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D) ((B-2097152-4*T)/4) E (2*u))
    (uc2:∀ alt,0<=ufY .nq flag active true true true false alt deeper top tier k l s a d j z p b y P R v T V (Tag.limit .nq B D m) (cap63 .nq flag B D) ((B-2097152-4*T)/4) E (2*u))
    (wide:∀ n,wep n .nq flag active true true true false deeper top tier->0<=ufq n k l s a d j z p b y P R v T V (Tag.limit .nq B D m) (cap63 .nq flag B D) ((B-2097152-4*T)/4) E (u+bd))
    (bonus67b:0<=ufh .nq flag active k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D) E)
    (vc:V<=(Tag.route .nq).cap ((B-2097152)/2+2*T) m R)
    (strong:Tag.nq=.pb->2*V<=4*T+max (k+4*v-2*o-2*R) (2*m))
    (zero:Tag.zero .nq=true->m=u-y) (cap:4*(m+y)<=a+h-2*j) (tr:R=T+524288) (de:2*D=e-2*o) (loss:l=1048576+o-e) (den:fo=d+2*bd):(0<=-6291456+24*p+(-6)*o+(-4)*R+(-1)*j+4*y+46*u+13*d+7*P+(-9)*v+(-6)*s+(-5)*z+(-2)*b+6*a+5*(k+4*v)+6*e):=by
 have low:=uc2 false
 have high:=uc2 true
 clear uc2 wide
 simp only[slit72,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,cap63,
  ite_false,ite_true,Tag.zero,Tag.route,Tag.limit,ufS,ue7,grade,ufq,Route.cap,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at *
 omega
theorem uC9Y {flag active:Bool} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ}
    (first:0<=grade .nq k l s a d j z p b y P R v T
     ((Tag.route .nq).cap ((B-2097152)/2+2*T) m R) (slit72 .nq (Tag.limit .nq B D m) (a+2*R-(k+4*v)/2) (m+R-D)))
    (snd:0<=ue7 .nq k l s a d j z p b y P R v T
     ((Tag.route .nq).cap ((B-2097152)/2+2*T) m R) (Tag.limit .nq B D m))
    (payoff:0<=ufS .nq k l s a d j z p b y P R v T
     ((Tag.route .nq).cap ((B-2097152)/2+2*T) m R) (Tag.limit .nq B D m))
    (bonus:0<=ufP .nq flag k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D))
    (bonus64:0<=ufT .nq flag active k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D) E)
    (bonus65:0<=ufK .nq flag active k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D) E)
    (bonus66:0<=ufb .nq flag active k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D) E)
    (bonus66b:0<=ufp .nq flag active k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D) E)
    (bonus67:0<=ufH .nq flag true k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D) ((B-2097152-4*T)/4))
    (bonus68:0<=ufQ .nq flag true true k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D) ((B-2097152-4*T)/4))
    (bonus69:0<=ufi .nq flag true true true true k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D) ((B-2097152-4*T)/4) E (2*u))
    (ufk:0<=ufL .nq flag true true true true k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D) ((B-2097152-4*T)/4) E (2*u))
    (uc2:∀ alt,0<=ufY .nq flag active true true true true alt true false .two k l s a d j z p b y P R v T V (Tag.limit .nq B D m) (cap63 .nq flag B D) ((B-2097152-4*T)/4) E (2*u))
    (wide:∀ n,wep n .nq flag active true true true true true false .two->0<=ufq n k l s a d j z p b y P R v T V (Tag.limit .nq B D m) (cap63 .nq flag B D) ((B-2097152-4*T)/4) E (u+bd))
    (bonus67b:0<=ufh .nq flag active k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D) E)
    (vc:V<=(Tag.route .nq).cap ((B-2097152)/2+2*T) m R)
    (strong:Tag.nq=.pb->2*V<=4*T+max (k+4*v-2*o-2*R) (2*m))
    (zero:Tag.zero .nq=true->m=u-y) (cap:4*(m+y)<=a+h-2*j) (tr:R=T+524288) (de:2*D=e-2*o) (loss:l=1048576+o-e) (den:fo=d+2*bd):(0<=-2097152+4*p+(-2)*o+2*j+10*u+(-7)*d+2*P+5*fo+(-2)*z+2*a+2*e/\0<=-5767168+12*p-4*v-2*z+2*a+1*(k+4*v)+4*e-4*o+2*R-2*j+24*u-1*d+6*P+12*fo):=by
 have extra0:=wide .nq2_low_s2_0 .nq2_low_s2_0
 have extra76f9:=wide .extra76f9 .extra76f9
 have low:=uc2 false
 have high:=uc2 true
 clear uc2 wide
 simp only[slit72,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,cap63,
  ite_false,ite_true,Tag.zero,Tag.route,Tag.limit,ufS,ue7,grade,ufq,Route.cap,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at *
 omega
theorem uAkc {flag active:Bool} {tier:wdb} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ} (lv:utO tier)
    (first:0<=grade .nq k l s a d j z p b y P R v T
     ((Tag.route .nq).cap ((B-2097152)/2+2*T) m R) (slit72 .nq (Tag.limit .nq B D m) (a+2*R-(k+4*v)/2) (m+R-D)))
    (snd:0<=ue7 .nq k l s a d j z p b y P R v T
     ((Tag.route .nq).cap ((B-2097152)/2+2*T) m R) (Tag.limit .nq B D m))
    (payoff:0<=ufS .nq k l s a d j z p b y P R v T
     ((Tag.route .nq).cap ((B-2097152)/2+2*T) m R) (Tag.limit .nq B D m))
    (bonus:0<=ufP .nq flag k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D))
    (bonus64:0<=ufT .nq flag active k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D) E)
    (bonus65:0<=ufK .nq flag active k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D) E)
    (bonus66:0<=ufb .nq flag active k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D) E)
    (bonus66b:0<=ufp .nq flag active k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D) E)
    (bonus67:0<=ufH .nq flag true k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D) ((B-2097152-4*T)/4))
    (bonus68:0<=ufQ .nq flag true true k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D) ((B-2097152-4*T)/4))
    (bonus69:0<=ufi .nq flag true true true true k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D) ((B-2097152-4*T)/4) E (2*u))
    (ufk:0<=ufL .nq flag true true true true k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D) ((B-2097152-4*T)/4) E (2*u))
    (uc2:∀ alt,0<=ufY .nq flag active true true true true alt true false tier k l s a d j z p b y P R v T V (Tag.limit .nq B D m) (cap63 .nq flag B D) ((B-2097152-4*T)/4) E (2*u))
    (wide:∀ n,wep n .nq flag active true true true true true false tier->0<=ufq n k l s a d j z p b y P R v T V (Tag.limit .nq B D m) (cap63 .nq flag B D) ((B-2097152-4*T)/4) E (u+bd))
    (bonus67b:0<=ufh .nq flag active k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D) E)
    (vc:V<=(Tag.route .nq).cap ((B-2097152)/2+2*T) m R)
    (strong:Tag.nq=.pb->2*V<=4*T+max (k+4*v-2*o-2*R) (2*m))
    (zero:Tag.zero .nq=true->m=u-y) (cap:4*(m+y)<=a+h-2*j) (tr:R=T+524288) (de:2*D=e-2*o) (loss:l=1048576+o-e) (den:fo=d+2*bd):(0<=-5242880+49*p+(-5)*o+(-8)*R+3*j+6*d+12*P+(-50)*v+(-19)*s+(-7)*z+7*a+14*(k+4*v)+5*e/\0<=-20971520+144*p+(-16)*o+(-16)*R+4*j+16*d+24*P+B+(-120)*v+(-24)*s+(-12)*z+(-16)*b+12*a+32*(k+4*v)+16*e/\0<=18*p+(-20)*v+(-1)*z+1*a+5*(k+4*v)+1*e+(-1)*o+(-1)*j+4*d+2*P+(-6)*s+ -1048576/\0<=-2097152+12*p-10*v+3*(k+4*v)+1*e-1*o+1*j+1*d+3*P-2*s):=by
 have extra0:=wide .nq2_low_g4_0 (.nq2_low_g4_0 lv)
 have extra76f8:=wide .extra76f8 (.extra76f8 lv)
 have low:=uc2 false
 have high:=uc2 true
 have c75:=wide .c75f8 (.c75f8 lv)
 clear uc2 wide
 simp only[slit72,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,cap63,
  ite_false,ite_true,Tag.zero,Tag.route,Tag.limit,ufS,ue7,grade,ufq,Route.cap,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at *
 omega
theorem uC9Z {flag active:Bool} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ}
    (first:0<=grade .nq k l s a d j z p b y P R v T
     ((Tag.route .nq).cap ((B-2097152)/2+2*T) m R) (slit72 .nq (Tag.limit .nq B D m) (a+2*R-(k+4*v)/2) (m+R-D)))
    (snd:0<=ue7 .nq k l s a d j z p b y P R v T
     ((Tag.route .nq).cap ((B-2097152)/2+2*T) m R) (Tag.limit .nq B D m))
    (payoff:0<=ufS .nq k l s a d j z p b y P R v T
     ((Tag.route .nq).cap ((B-2097152)/2+2*T) m R) (Tag.limit .nq B D m))
    (bonus:0<=ufP .nq flag k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D))
    (bonus64:0<=ufT .nq flag active k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D) E)
    (bonus65:0<=ufK .nq flag active k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D) E)
    (bonus66:0<=ufb .nq flag active k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D) E)
    (bonus66b:0<=ufp .nq flag active k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D) E)
    (bonus67:0<=ufH .nq flag true k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D) ((B-2097152-4*T)/4))
    (bonus68:0<=ufQ .nq flag true true k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D) ((B-2097152-4*T)/4))
    (bonus69:0<=ufi .nq flag true true true true k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D) ((B-2097152-4*T)/4) E (2*u))
    (ufk:0<=ufL .nq flag true true true true k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D) ((B-2097152-4*T)/4) E (2*u))
    (uc2:∀ alt,0<=ufY .nq flag active true true true true alt true true .two k l s a d j z p b y P R v T V (Tag.limit .nq B D m) (cap63 .nq flag B D) ((B-2097152-4*T)/4) E (2*u))
    (wide:∀ n,wep n .nq flag active true true true true true true .two->0<=ufq n k l s a d j z p b y P R v T V (Tag.limit .nq B D m) (cap63 .nq flag B D) ((B-2097152-4*T)/4) E (u+bd))
    (bonus67b:0<=ufh .nq flag active k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D) E)
    (vc:V<=(Tag.route .nq).cap ((B-2097152)/2+2*T) m R)
    (strong:Tag.nq=.pb->2*V<=4*T+max (k+4*v-2*o-2*R) (2*m))
    (zero:Tag.zero .nq=true->m=u-y) (cap:4*(m+y)<=a+h-2*j) (tr:R=T+524288) (de:2*D=e-2*o) (loss:l=1048576+o-e) (den:fo=d+2*bd):(0<=-5242880+49*p+(-5)*o+(-8)*R+3*j+6*d+12*P+(-50)*v+(-19)*s+(-7)*z+7*a+14*(k+4*v)+5*e/\0<=-524288+2*p+2*R+6*u+(-1)*d+3*fo+(-2)*z+2*a/\0<=46*p+(-18)*z+(-2)*b+18*a+2*R+38*u+37*d+48*P+19*fo+(-42)*s):=by
 have extra0:=wide .nq2_tpl_s2_0 .nq2_tpl_s2_0
 have low:=uc2 false
 have high:=uc2 true
 have c75:=wide .c75gB .c75gB
 clear uc2 wide
 simp only[slit72,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,cap63,
  ite_false,ite_true,Tag.zero,Tag.route,Tag.limit,ufS,ue7,grade,ufq,Route.cap,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at *
 omega
theorem uAkd {flag active:Bool} {tier:wdb} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ} (lv:utO tier)
    (first:0<=grade .nq k l s a d j z p b y P R v T
     ((Tag.route .nq).cap ((B-2097152)/2+2*T) m R) (slit72 .nq (Tag.limit .nq B D m) (a+2*R-(k+4*v)/2) (m+R-D)))
    (snd:0<=ue7 .nq k l s a d j z p b y P R v T
     ((Tag.route .nq).cap ((B-2097152)/2+2*T) m R) (Tag.limit .nq B D m))
    (payoff:0<=ufS .nq k l s a d j z p b y P R v T
     ((Tag.route .nq).cap ((B-2097152)/2+2*T) m R) (Tag.limit .nq B D m))
    (bonus:0<=ufP .nq flag k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D))
    (bonus64:0<=ufT .nq flag active k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D) E)
    (bonus65:0<=ufK .nq flag active k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D) E)
    (bonus66:0<=ufb .nq flag active k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D) E)
    (bonus66b:0<=ufp .nq flag active k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D) E)
    (bonus67:0<=ufH .nq flag true k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D) ((B-2097152-4*T)/4))
    (bonus68:0<=ufQ .nq flag true true k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D) ((B-2097152-4*T)/4))
    (bonus69:0<=ufi .nq flag true true true true k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D) ((B-2097152-4*T)/4) E (2*u))
    (ufk:0<=ufL .nq flag true true true true k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D) ((B-2097152-4*T)/4) E (2*u))
    (uc2:∀ alt,0<=ufY .nq flag active true true true true alt true true tier k l s a d j z p b y P R v T V (Tag.limit .nq B D m) (cap63 .nq flag B D) ((B-2097152-4*T)/4) E (2*u))
    (wide:∀ n,wep n .nq flag active true true true true true true tier->0<=ufq n k l s a d j z p b y P R v T V (Tag.limit .nq B D m) (cap63 .nq flag B D) ((B-2097152-4*T)/4) E (u+bd))
    (bonus67b:0<=ufh .nq flag active k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D) E)
    (vc:V<=(Tag.route .nq).cap ((B-2097152)/2+2*T) m R)
    (strong:Tag.nq=.pb->2*V<=4*T+max (k+4*v-2*o-2*R) (2*m))
    (zero:Tag.zero .nq=true->m=u-y) (cap:4*(m+y)<=a+h-2*j) (tr:R=T+524288) (de:2*D=e-2*o) (loss:l=1048576+o-e) (den:fo=d+2*bd):(0<=-5242880+53*p+(-5)*o+(-8)*R+3*j+7*d+13*P+(-54)*v+(-21)*s+(-7)*z+7*a+15*(k+4*v)+5*e/\0<=152*p+(-152)*v+(-19)*z+(-21)*b+19*a+38*(k+4*v)+1*R+38*d+38*P+(-75)*s/\0<=-2097152+12*p-10*v+3*(k+4*v)+1*e-1*o+1*j+1*d+3*P-2*s):=by
 have extra0:=wide .nq2_tpl_g4_0 (.nq2_tpl_g4_0 lv)
 have extra76f8:=wide .extra76f8 (.extra76gA lv)
 have low:=uc2 false
 have high:=uc2 true
 have c75:=wide .c75gA (.c75gA lv)
 clear uc2 wide
 simp only[slit72,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,cap63,
  ite_false,ite_true,Tag.zero,Tag.route,Tag.limit,ufS,ue7,grade,ufq,Route.cap,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at *
 omega
theorem uC9a {flag active top:Bool} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ}
    (first:0<=grade .nq k l s a d j z p b y P R v T
     ((Tag.route .nq).cap ((B-2097152)/2+2*T) m R) (slit72 .nq (Tag.limit .nq B D m) (a+2*R-(k+4*v)/2) (m+R-D)))
    (snd:0<=ue7 .nq k l s a d j z p b y P R v T
     ((Tag.route .nq).cap ((B-2097152)/2+2*T) m R) (Tag.limit .nq B D m))
    (payoff:0<=ufS .nq k l s a d j z p b y P R v T
     ((Tag.route .nq).cap ((B-2097152)/2+2*T) m R) (Tag.limit .nq B D m))
    (bonus:0<=ufP .nq flag k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D))
    (bonus64:0<=ufT .nq flag active k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D) E)
    (bonus65:0<=ufK .nq flag active k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D) E)
    (bonus66:0<=ufb .nq flag active k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D) E)
    (bonus66b:0<=ufp .nq flag active k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D) E)
    (bonus67:0<=ufH .nq flag true k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D) ((B-2097152-4*T)/4))
    (bonus68:0<=ufQ .nq flag true true k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D) ((B-2097152-4*T)/4))
    (bonus69:0<=ufi .nq flag true true true true k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D) ((B-2097152-4*T)/4) E (2*u))
    (ufk:0<=ufL .nq flag true true true true k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D) ((B-2097152-4*T)/4) E (2*u))
    (uc2:∀ alt,0<=ufY .nq flag active true true true true alt false top .two k l s a d j z p b y P R v T V (Tag.limit .nq B D m) (cap63 .nq flag B D) ((B-2097152-4*T)/4) E (2*u))
    (wide:∀ n,wep n .nq flag active true true true true false top .two->0<=ufq n k l s a d j z p b y P R v T V (Tag.limit .nq B D m) (cap63 .nq flag B D) ((B-2097152-4*T)/4) E (u+bd))
    (bonus67b:0<=ufh .nq flag active k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D) E)
    (vc:V<=(Tag.route .nq).cap ((B-2097152)/2+2*T) m R)
    (strong:Tag.nq=.pb->2*V<=4*T+max (k+4*v-2*o-2*R) (2*m))
    (zero:Tag.zero .nq=true->m=u-y) (cap:4*(m+y)<=a+h-2*j) (tr:R=T+524288) (de:2*D=e-2*o) (loss:l=1048576+o-e) (den:fo=d+2*bd):(0<=-30408704+351*p+(-25)*o+(-19)*j+49*d+11*P+B+(-416)*v+(-89)*s+(-25)*z+(-32)*b+25*a+104*(k+4*v)+25*e/\0<=-2097152+4*p+(-2)*o+6*u+d+4*P+3*fo+(-2)*z+2*a+2*e/\0<=-4194304+12*p-16*v+4*(k+4*v)+4*e-4*o-4*R+6*u-3*d+3*fo):=by
 have extra0:=wide .nq3_s2_1 .nq3_s2_1
 have extra76gD:=wide .extra76gD .extra76gD
 have low:=uc2 false
 have high:=uc2 true
 clear uc2 wide
 simp only[slit72,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,cap63,
  ite_false,ite_true,Tag.zero,Tag.route,Tag.limit,ufS,ue7,grade,ufq,Route.cap,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at *
 omega
theorem uAke {flag active top:Bool} {tier:wdb} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ} (lv:utO tier)
    (first:0<=grade .nq k l s a d j z p b y P R v T
     ((Tag.route .nq).cap ((B-2097152)/2+2*T) m R) (slit72 .nq (Tag.limit .nq B D m) (a+2*R-(k+4*v)/2) (m+R-D)))
    (snd:0<=ue7 .nq k l s a d j z p b y P R v T
     ((Tag.route .nq).cap ((B-2097152)/2+2*T) m R) (Tag.limit .nq B D m))
    (payoff:0<=ufS .nq k l s a d j z p b y P R v T
     ((Tag.route .nq).cap ((B-2097152)/2+2*T) m R) (Tag.limit .nq B D m))
    (bonus:0<=ufP .nq flag k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D))
    (bonus64:0<=ufT .nq flag active k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D) E)
    (bonus65:0<=ufK .nq flag active k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D) E)
    (bonus66:0<=ufb .nq flag active k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D) E)
    (bonus66b:0<=ufp .nq flag active k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D) E)
    (bonus67:0<=ufH .nq flag true k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D) ((B-2097152-4*T)/4))
    (bonus68:0<=ufQ .nq flag true true k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D) ((B-2097152-4*T)/4))
    (bonus69:0<=ufi .nq flag true true true true k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D) ((B-2097152-4*T)/4) E (2*u))
    (ufk:0<=ufL .nq flag true true true true k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D) ((B-2097152-4*T)/4) E (2*u))
    (uc2:∀ alt,0<=ufY .nq flag active true true true true alt false top tier k l s a d j z p b y P R v T V (Tag.limit .nq B D m) (cap63 .nq flag B D) ((B-2097152-4*T)/4) E (2*u))
    (wide:∀ n,wep n .nq flag active true true true true false top tier->0<=ufq n k l s a d j z p b y P R v T V (Tag.limit .nq B D m) (cap63 .nq flag B D) ((B-2097152-4*T)/4) E (u+bd))
    (bonus67b:0<=ufh .nq flag active k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D) E)
    (vc:V<=(Tag.route .nq).cap ((B-2097152)/2+2*T) m R)
    (strong:Tag.nq=.pb->2*V<=4*T+max (k+4*v-2*o-2*R) (2*m))
    (zero:Tag.zero .nq=true->m=u-y) (cap:4*(m+y)<=a+h-2*j) (tr:R=T+524288) (de:2*D=e-2*o) (loss:l=1048576+o-e) (den:fo=d+2*bd):(0<=-30408704+351*p+(-25)*o+(-19)*j+49*d+11*P+B+(-416)*v+(-89)*s+(-25)*z+(-32)*b+25*a+104*(k+4*v)+25*e/\0<=-8388608+70*p+(-8)*o+(-12)*R+5*j+10*P+(-51)*v+(-22)*s+(-8)*z+(-13)*b+8*a+21*(k+4*v)+8*e/\0<=-3145728+34*p+(-3)*o+(-3)*R+j+2*d+4*P+(-39)*v+(-11)*s+(-5)*z+(-10)*b+5*a+10*(k+4*v)+3*e/\0<=14*p+(-16)*v+(-1)*z+1*a+4*(k+4*v)+1*e+(-1)*o+(-1)*R+2*d+2*P+(-5)*s+ -1048576/\0<=0+4*p+2*v-1*z+1*a+3*d+3*P-2*s+2*E):=by
 have extra0:=wide .nq3_g4_1 (.nq3_g4_1 lv)
 have extra76gC:=wide .extra76gC (.extra76gC lv)
 have low:=uc2 false
 have high:=uc2 true
 have c75:=wide .c75gC (.c75gC lv)
 clear uc2 wide
 simp only[slit72,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,cap63,
  ite_false,ite_true,Tag.zero,Tag.route,Tag.limit,ufS,ue7,grade,ufq,Route.cap,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at *
 omega
theorem uC9b {flag active deeper top:Bool} {tier:wdb} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ}
    (first:0<=grade .nq k l s a d j z p b y P R v T
     ((Tag.route .nq).cap ((B-2097152)/2+2*T) m R) (slit72 .nq (Tag.limit .nq B D m) (a+2*R-(k+4*v)/2) (m+R-D)))
    (snd:0<=ue7 .nq k l s a d j z p b y P R v T
     ((Tag.route .nq).cap ((B-2097152)/2+2*T) m R) (Tag.limit .nq B D m))
    (payoff:0<=ufS .nq k l s a d j z p b y P R v T
     ((Tag.route .nq).cap ((B-2097152)/2+2*T) m R) (Tag.limit .nq B D m))
    (bonus:0<=ufP .nq flag k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D))
    (bonus64:0<=ufT .nq flag active k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D) E)
    (bonus65:0<=ufK .nq flag active k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D) E)
    (bonus66:0<=ufb .nq flag active k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D) E)
    (bonus66b:0<=ufp .nq flag active k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D) E)
    (bonus67:0<=ufH .nq flag true k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D) ((B-2097152-4*T)/4))
    (bonus68:0<=ufQ .nq flag true true k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D) ((B-2097152-4*T)/4))
    (bonus69:0<=ufi .nq flag true true false false k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D) ((B-2097152-4*T)/4) E (2*u))
    (ufk:0<=ufL .nq flag true true false false k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D) ((B-2097152-4*T)/4) E (2*u))
    (uc2:∀ alt,0<=ufY .nq flag active true true false false alt deeper top tier k l s a d j z p b y P R v T V (Tag.limit .nq B D m) (cap63 .nq flag B D) ((B-2097152-4*T)/4) E (2*u))
    (wide:∀ n,wep n .nq flag active true true false false deeper top tier->0<=ufq n k l s a d j z p b y P R v T V (Tag.limit .nq B D m) (cap63 .nq flag B D) ((B-2097152-4*T)/4) E (u+bd))
    (bonus67b:0<=ufh .nq flag active k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D) E)
    (vc:V<=(Tag.route .nq).cap ((B-2097152)/2+2*T) m R)
    (strong:Tag.nq=.pb->2*V<=4*T+max (k+4*v-2*o-2*R) (2*m))
    (zero:Tag.zero .nq=true->m=u-y) (cap:4*(m+y)<=a+h-2*j) (tr:R=T+524288) (de:2*D=e-2*o) (loss:l=1048576+o-e) (den:fo=d+2*bd):(0<=-37748736+264*p+(-32)*o+(-20)*R+(-4)*j+52*d+44*P+B+(-88)*v+(-44)*s+(-4)*z+(-84)*b+4*a+60*(k+4*v)+32*e/\0<=-2097152+6*p+(-2)*o+6*u+d+4*P+3*fo+(-2)*z+2*a+2*e/\0<=-1048576+3*p+(-1)*o+(-1)*R+2*u+(-1)*d+fo+(-4)*v+(k+4*v)+e/\0<=4*p+(-4)*v+(-1)*z+1*a+1*(k+4*v)+1*d+1*P+(-2)*s):=by
 have extra0:=wide .nq4_1 .nq4_1
 have extra1:=wide .nq4_2 .nq4_2
 have low:=uc2 false
 have high:=uc2 true
 have c75:=wide .c75gE .c75gE
 clear uc2 wide
 simp only[slit72,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,cap63,
  ite_false,ite_true,Tag.zero,Tag.route,Tag.limit,ufS,ue7,grade,ufq,Route.cap,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at *
 omega
theorem uC9c {flag active deeper top:Bool} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ}
    (first:0<=grade .nq k l s a d j z p b y P R v T
     ((Tag.route .nq).cap ((B-2097152)/2+2*T) m R) (slit72 .nq (Tag.limit .nq B D m) (a+2*R-(k+4*v)/2) (m+R-D)))
    (snd:0<=ue7 .nq k l s a d j z p b y P R v T
     ((Tag.route .nq).cap ((B-2097152)/2+2*T) m R) (Tag.limit .nq B D m))
    (payoff:0<=ufS .nq k l s a d j z p b y P R v T
     ((Tag.route .nq).cap ((B-2097152)/2+2*T) m R) (Tag.limit .nq B D m))
    (bonus:0<=ufP .nq flag k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D))
    (bonus64:0<=ufT .nq flag active k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D) E)
    (bonus65:0<=ufK .nq flag active k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D) E)
    (bonus66:0<=ufb .nq flag active k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D) E)
    (bonus66b:0<=ufp .nq flag active k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D) E)
    (bonus67:0<=ufH .nq flag true k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D) ((B-2097152-4*T)/4))
    (bonus68:0<=ufQ .nq flag true true k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D) ((B-2097152-4*T)/4))
    (bonus69:0<=ufi .nq flag true true false true k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D) ((B-2097152-4*T)/4) E (2*u))
    (ufk:0<=ufL .nq flag true true false true k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D) ((B-2097152-4*T)/4) E (2*u))
    (uc2:∀ alt,0<=ufY .nq flag active true true false true alt deeper top .two k l s a d j z p b y P R v T V (Tag.limit .nq B D m) (cap63 .nq flag B D) ((B-2097152-4*T)/4) E (2*u))
    (wide:∀ n,wep n .nq flag active true true false true deeper top .two->0<=ufq n k l s a d j z p b y P R v T V (Tag.limit .nq B D m) (cap63 .nq flag B D) ((B-2097152-4*T)/4) E (u+bd))
    (bonus67b:0<=ufh .nq flag active k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D) E)
    (vc:V<=(Tag.route .nq).cap ((B-2097152)/2+2*T) m R)
    (strong:Tag.nq=.pb->2*V<=4*T+max (k+4*v-2*o-2*R) (2*m))
    (zero:Tag.zero .nq=true->m=u-y) (cap:4*(m+y)<=a+h-2*j) (tr:R=T+524288) (de:2*D=e-2*o) (loss:l=1048576+o-e) (den:fo=d+2*bd):(0<=-205520896+1568*p+(-140)*o+(-160)*R+100*j+224*d+424*P+9*B+(-1400)*v+(-452)*s+(-180)*z+180*a+392*(k+4*v)+140*e/\0<=-10485760+168*p+(-6)*o+(-2)*R+2*j+26*d+30*P+B+(-152)*v+(-50)*s+(-16)*z+(-34)*b+16*a+38*(k+4*v)+6*e/\0<=-1572864+9*p+(-1)*o+(-1)*R+j+d+3*P+(-6)*v+(-2)*s+E+2*(k+4*v)+e/\0<=19*p+(-18)*v+(-1)*z+1*a+5*(k+4*v)+1*e+(-1)*o+1*R+1*j+2*d+4*P+(-4)*s+ -2621440):=by
 have extra0:=wide .nq5_s2_1 .nq5_s2_1
 have extra1:=wide .nq5_s2_3 .nq5_s2_3
 have low:=uc2 false
 have high:=uc2 true
 have c75:=wide .c75gG .c75gG
 clear uc2 wide
 simp only[slit72,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,cap63,
  ite_false,ite_true,Tag.zero,Tag.route,Tag.limit,ufS,ue7,grade,ufq,Route.cap,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at *
 omega
theorem uC9d {flag active deeper top:Bool} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ}
    (first:0<=grade .nq k l s a d j z p b y P R v T
     ((Tag.route .nq).cap ((B-2097152)/2+2*T) m R) (slit72 .nq (Tag.limit .nq B D m) (a+2*R-(k+4*v)/2) (m+R-D)))
    (snd:0<=ue7 .nq k l s a d j z p b y P R v T
     ((Tag.route .nq).cap ((B-2097152)/2+2*T) m R) (Tag.limit .nq B D m))
    (payoff:0<=ufS .nq k l s a d j z p b y P R v T
     ((Tag.route .nq).cap ((B-2097152)/2+2*T) m R) (Tag.limit .nq B D m))
    (bonus:0<=ufP .nq flag k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D))
    (bonus64:0<=ufT .nq flag active k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D) E)
    (bonus65:0<=ufK .nq flag active k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D) E)
    (bonus66:0<=ufb .nq flag active k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D) E)
    (bonus66b:0<=ufp .nq flag active k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D) E)
    (bonus67:0<=ufH .nq flag true k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D) ((B-2097152-4*T)/4))
    (bonus68:0<=ufQ .nq flag true true k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D) ((B-2097152-4*T)/4))
    (bonus69:0<=ufi .nq flag true true false true k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D) ((B-2097152-4*T)/4) E (2*u))
    (ufk:0<=ufL .nq flag true true false true k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D) ((B-2097152-4*T)/4) E (2*u))
    (uc2:∀ alt,0<=ufY .nq flag active true true false true alt deeper top .four k l s a d j z p b y P R v T V (Tag.limit .nq B D m) (cap63 .nq flag B D) ((B-2097152-4*T)/4) E (2*u))
    (wide:∀ n,wep n .nq flag active true true false true deeper top .four->0<=ufq n k l s a d j z p b y P R v T V (Tag.limit .nq B D m) (cap63 .nq flag B D) ((B-2097152-4*T)/4) E (u+bd))
    (bonus67b:0<=ufh .nq flag active k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D) E)
    (vc:V<=(Tag.route .nq).cap ((B-2097152)/2+2*T) m R)
    (strong:Tag.nq=.pb->2*V<=4*T+max (k+4*v-2*o-2*R) (2*m))
    (zero:Tag.zero .nq=true->m=u-y) (cap:4*(m+y)<=a+h-2*j) (tr:R=T+524288) (de:2*D=e-2*o) (loss:l=1048576+o-e) (den:fo=d+2*bd):(0<=-3145728+25*p+(-3)*o+(-2)*R+3*d+3*P+(-28)*v+(-6)*s+(-1)*z+(-1)*b+a+7*(k+4*v)+3*e/\0<=-22020096+130*p+(-21)*o+(-31)*R+24*j+(-10)*d+38*P+(-131)*v+(-43)*s+(-17)*z+(-8)*b+17*a+38*(k+4*v)+21*e/\0<=-4194304+36*p+4*R+4*d+4*P+B+(-32)*v+(-4)*s+(-4)*z+(-8)*b+4*a+8*(k+4*v)/\0<=-1048576+6*p+(-1)*o+(-1)*R+(-7)*v+(-1)*s+2*(k+4*v)+e/\0<=220*p+(-240)*v+(-28)*z+28*a+60*(k+4*v)+20*e+(-20)*o+(-12)*R+(-4)*j+56*d+48*P+1*B+(-68)*s+ -25165824/\0<=4*k-l-4*s+a+d-z+14*p-4*b+P/\0<=4*(98*k-35*l-113*s+45*a+56*d+25*j-45*z+392*p+106*P-59*R+42*v+28*(R-524288))+9*(B-2097152-4*(R-524288))):=by
 have extra0:=wide .nq5_s4_1 .nq5_s4_1
 have extra1:=wide .nq5_s4_2 .nq5_s4_2
 have b76gH:=wide .b76gF .b76gH
 have low:=uc2 false
 have high:=uc2 true
 clear uc2 wide
 simp only[slit72,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,cap63,
  ite_false,ite_true,Tag.zero,Tag.route,Tag.limit,ufS,ue7,grade,ufq,Route.cap,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at *
 omega
theorem uBCF {flag active deeper top:Bool} {tier:wdb} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ} (lv:uzm tier)
    (first:0<=grade .nq k l s a d j z p b y P R v T
     ((Tag.route .nq).cap ((B-2097152)/2+2*T) m R) (slit72 .nq (Tag.limit .nq B D m) (a+2*R-(k+4*v)/2) (m+R-D)))
    (snd:0<=ue7 .nq k l s a d j z p b y P R v T
     ((Tag.route .nq).cap ((B-2097152)/2+2*T) m R) (Tag.limit .nq B D m))
    (payoff:0<=ufS .nq k l s a d j z p b y P R v T
     ((Tag.route .nq).cap ((B-2097152)/2+2*T) m R) (Tag.limit .nq B D m))
    (bonus:0<=ufP .nq flag k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D))
    (bonus64:0<=ufT .nq flag active k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D) E)
    (bonus65:0<=ufK .nq flag active k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D) E)
    (bonus66:0<=ufb .nq flag active k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D) E)
    (bonus66b:0<=ufp .nq flag active k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D) E)
    (bonus67:0<=ufH .nq flag true k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D) ((B-2097152-4*T)/4))
    (bonus68:0<=ufQ .nq flag true true k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D) ((B-2097152-4*T)/4))
    (bonus69:0<=ufi .nq flag true true false true k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D) ((B-2097152-4*T)/4) E (2*u))
    (ufk:0<=ufL .nq flag true true false true k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D) ((B-2097152-4*T)/4) E (2*u))
    (uc2:∀ alt,0<=ufY .nq flag active true true false true alt deeper top tier k l s a d j z p b y P R v T V (Tag.limit .nq B D m) (cap63 .nq flag B D) ((B-2097152-4*T)/4) E (2*u))
    (wide:∀ n,wep n .nq flag active true true false true deeper top tier->0<=ufq n k l s a d j z p b y P R v T V (Tag.limit .nq B D m) (cap63 .nq flag B D) ((B-2097152-4*T)/4) E (u+bd))
    (bonus67b:0<=ufh .nq flag active k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D) E)
    (vc:V<=(Tag.route .nq).cap ((B-2097152)/2+2*T) m R)
    (strong:Tag.nq=.pb->2*V<=4*T+max (k+4*v-2*o-2*R) (2*m))
    (zero:Tag.zero .nq=true->m=u-y) (cap:4*(m+y)<=a+h-2*j) (tr:R=T+524288) (de:2*D=e-2*o) (loss:l=1048576+o-e) (den:fo=d+2*bd):(0<=-3145728+25*p+(-3)*o+(-2)*R+3*d+3*P+(-28)*v+(-6)*s+(-1)*z+(-1)*b+a+7*(k+4*v)+3*e/\0<=-22020096+130*p+(-21)*o+(-31)*R+24*j+(-10)*d+38*P+(-131)*v+(-43)*s+(-17)*z+(-8)*b+17*a+38*(k+4*v)+21*e/\0<=-1048576+6*p+(-1)*o+(-1)*R+(-7)*v+(-1)*s+2*(k+4*v)+e/\0<=-4194304+28*p+4*R+4*d+4*P+B+(-32)*v+(-4)*s+(-4)*z+4*a+8*(k+4*v)/\0<=220*p+(-240)*v+(-28)*z+28*a+60*(k+4*v)+20*e+(-20)*o+(-12)*R+(-4)*j+56*d+48*P+1*B+(-68)*s+ -25165824/\0<=4*k-l-4*s+a+d-z+14*p-4*b+P/\0<=4*(98*k-35*l-113*s+45*a+56*d+25*j-45*z+392*p+106*P-59*R+42*v+28*(R-524288))+9*(B-2097152-4*(R-524288))):=by
 have extra0:=wide .nq5_g8_1 (.nq5_g8_1 lv)
 have extra1:=wide .nq5_g8_2 (.nq5_g8_2 lv)
 have b76gF:=wide .b76gF (.b76gF lv)
 have low:=uc2 false
 have high:=uc2 true
 clear uc2 wide
 simp only[slit72,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,cap63,
  ite_false,ite_true,Tag.zero,Tag.route,Tag.limit,ufS,ue7,grade,ufq,Route.cap,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at *
 omega
theorem uC9f {flag active fine deeper top:Bool} {tier:wdb} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ}
    (first:0<=grade .nq k l s a d j z p b y P R v T
     ((Tag.route .nq).cap ((B-2097152)/2+2*T) m R) (slit72 .nq (Tag.limit .nq B D m) (a+2*R-(k+4*v)/2) (m+R-D)))
    (snd:0<=ue7 .nq k l s a d j z p b y P R v T
     ((Tag.route .nq).cap ((B-2097152)/2+2*T) m R) (Tag.limit .nq B D m))
    (payoff:0<=ufS .nq k l s a d j z p b y P R v T
     ((Tag.route .nq).cap ((B-2097152)/2+2*T) m R) (Tag.limit .nq B D m))
    (bonus:0<=ufP .nq flag k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D))
    (bonus64:0<=ufT .nq flag active k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D) E)
    (bonus65:0<=ufK .nq flag active k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D) E)
    (bonus66:0<=ufb .nq flag active k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D) E)
    (bonus66b:0<=ufp .nq flag active k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D) E)
    (bonus67:0<=ufH .nq flag true k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D) ((B-2097152-4*T)/4))
    (bonus68:0<=ufQ .nq flag true false k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D) ((B-2097152-4*T)/4))
    (bonus69:0<=ufi .nq flag true false fine false k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D) ((B-2097152-4*T)/4) E (2*u))
    (ufk:0<=ufL .nq flag true false fine false k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D) ((B-2097152-4*T)/4) E (2*u))
    (uc2:∀ alt,0<=ufY .nq flag active true false fine false alt deeper top tier k l s a d j z p b y P R v T V (Tag.limit .nq B D m) (cap63 .nq flag B D) ((B-2097152-4*T)/4) E (2*u))
    (wide:∀ n,wep n .nq flag active true false fine false deeper top tier->0<=ufq n k l s a d j z p b y P R v T V (Tag.limit .nq B D m) (cap63 .nq flag B D) ((B-2097152-4*T)/4) E (u+bd))
    (bonus67b:0<=ufh .nq flag active k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D) E)
    (vc:V<=(Tag.route .nq).cap ((B-2097152)/2+2*T) m R)
    (strong:Tag.nq=.pb->2*V<=4*T+max (k+4*v-2*o-2*R) (2*m))
    (zero:Tag.zero .nq=true->m=u-y) (cap:4*(m+y)<=a+h-2*j) (tr:R=T+524288) (de:2*D=e-2*o) (loss:l=1048576+o-e) (den:fo=d+2*bd):(0<=-20971520+132*p+(-16)*o+(-20)*R+16*j+(-4)*d+28*P+B+(-76)*v+(-24)*s+(-8)*z+(-36)*b+8*a+28*(k+4*v)+16*e/\0<=-2097152+6*p+(-2)*o+6*u+d+4*P+3*fo+(-2)*z+2*a+2*e/\0<=5*p+(-1)*z+1*a+1*e+(-1)*o+2*u+1*d+2*P+1*fo+ -1048576):=by
 have extra0:=wide .nq6_s1_0 .nq6_s1_0
 have low:=uc2 false
 have high:=uc2 true
 have c75:=wide .c75gJ .c75gJ
 clear uc2 wide
 simp only[slit72,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,cap63,
  ite_false,ite_true,Tag.zero,Tag.route,Tag.limit,ufS,ue7,grade,ufq,Route.cap,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at *
 omega
theorem uC9e {flag active fine deeper top:Bool} {tier:wdb} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ}
    (first:0<=grade .nq k l s a d j z p b y P R v T
     ((Tag.route .nq).cap ((B-2097152)/2+2*T) m R) (slit72 .nq (Tag.limit .nq B D m) (a+2*R-(k+4*v)/2) (m+R-D)))
    (snd:0<=ue7 .nq k l s a d j z p b y P R v T
     ((Tag.route .nq).cap ((B-2097152)/2+2*T) m R) (Tag.limit .nq B D m))
    (payoff:0<=ufS .nq k l s a d j z p b y P R v T
     ((Tag.route .nq).cap ((B-2097152)/2+2*T) m R) (Tag.limit .nq B D m))
    (bonus:0<=ufP .nq flag k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D))
    (bonus64:0<=ufT .nq flag active k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D) E)
    (bonus65:0<=ufK .nq flag active k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D) E)
    (bonus66:0<=ufb .nq flag active k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D) E)
    (bonus66b:0<=ufp .nq flag active k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D) E)
    (bonus67:0<=ufH .nq flag true k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D) ((B-2097152-4*T)/4))
    (bonus68:0<=ufQ .nq flag true false k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D) ((B-2097152-4*T)/4))
    (bonus69:0<=ufi .nq flag true false fine true k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D) ((B-2097152-4*T)/4) E (2*u))
    (ufk:0<=ufL .nq flag true false fine true k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D) ((B-2097152-4*T)/4) E (2*u))
    (uc2:∀ alt,0<=ufY .nq flag active true false fine true alt deeper top tier k l s a d j z p b y P R v T V (Tag.limit .nq B D m) (cap63 .nq flag B D) ((B-2097152-4*T)/4) E (2*u))
    (wide:∀ n,wep n .nq flag active true false fine true deeper top tier->0<=ufq n k l s a d j z p b y P R v T V (Tag.limit .nq B D m) (cap63 .nq flag B D) ((B-2097152-4*T)/4) E (u+bd))
    (bonus67b:0<=ufh .nq flag active k l s a d j z p b y P R v T
     V (Tag.limit .nq B D m) (cap63 .nq flag B D) E)
    (vc:V<=(Tag.route .nq).cap ((B-2097152)/2+2*T) m R)
    (strong:Tag.nq=.pb->2*V<=4*T+max (k+4*v-2*o-2*R) (2*m))
    (zero:Tag.zero .nq=true->m=u-y) (cap:4*(m+y)<=a+h-2*j) (tr:R=T+524288) (de:2*D=e-2*o) (loss:l=1048576+o-e) (den:fo=d+2*bd):(0<=-20971520+132*p+(-16)*o+(-20)*R+16*j+(-4)*d+28*P+B+(-76)*v+(-24)*s+(-8)*z+(-36)*b+8*a+28*(k+4*v)+16*e/\0<=-4194304+28*p+4*R+4*d+4*P+B+(-32)*v+(-4)*s+(-4)*z+4*a+8*(k+4*v)):=by
 have extra0:=wide .nq6_g2_1 .nq6_g2_1
 have low:=uc2 false
 have high:=uc2 true
 clear uc2 wide
 simp only[slit72,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,cap63,
  ite_false,ite_true,Tag.zero,Tag.route,Tag.limit,ufS,ue7,grade,ufq,Route.cap,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at *
 omega
theorem uC9g {flag active deeper top:Bool} {tier:wdb} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ}
    (first:0<=grade .nr k l s a d j z p b y P R v T
     ((Tag.route .nr).cap ((B-2097152)/2+2*T) m R) (slit72 .nr (Tag.limit .nr B D m) (a+2*R-(k+4*v)/2) (m+R-D)))
    (snd:0<=ue7 .nr k l s a d j z p b y P R v T
     ((Tag.route .nr).cap ((B-2097152)/2+2*T) m R) (Tag.limit .nr B D m))
    (payoff:0<=ufS .nr k l s a d j z p b y P R v T
     ((Tag.route .nr).cap ((B-2097152)/2+2*T) m R) (Tag.limit .nr B D m))
    (bonus:0<=ufP .nr flag k l s a d j z p b y P R v T
     V (Tag.limit .nr B D m) (cap63 .nr flag B D))
    (bonus64:0<=ufT .nr flag active k l s a d j z p b y P R v T
     V (Tag.limit .nr B D m) (cap63 .nr flag B D) E)
    (bonus65:0<=ufK .nr flag active k l s a d j z p b y P R v T
     V (Tag.limit .nr B D m) (cap63 .nr flag B D) E)
    (bonus66:0<=ufb .nr flag active k l s a d j z p b y P R v T
     V (Tag.limit .nr B D m) (cap63 .nr flag B D) E)
    (bonus66b:0<=ufp .nr flag active k l s a d j z p b y P R v T
     V (Tag.limit .nr B D m) (cap63 .nr flag B D) E)
    (bonus67:0<=ufH .nr flag true k l s a d j z p b y P R v T
     V (Tag.limit .nr B D m) (cap63 .nr flag B D) ((B-2097152-4*T)/4))
    (bonus68:0<=ufQ .nr flag true true k l s a d j z p b y P R v T
     V (Tag.limit .nr B D m) (cap63 .nr flag B D) ((B-2097152-4*T)/4))
    (bonus69:0<=ufi .nr flag true true true false k l s a d j z p b y P R v T
     V (Tag.limit .nr B D m) (cap63 .nr flag B D) ((B-2097152-4*T)/4) E (2*u))
    (ufk:0<=ufL .nr flag true true true false k l s a d j z p b y P R v T
     V (Tag.limit .nr B D m) (cap63 .nr flag B D) ((B-2097152-4*T)/4) E (2*u))
    (uc2:∀ alt,0<=ufY .nr flag active true true true false alt deeper top tier k l s a d j z p b y P R v T V (Tag.limit .nr B D m) (cap63 .nr flag B D) ((B-2097152-4*T)/4) E (2*u))
    (wide:∀ n,wep n .nr flag active true true true false deeper top tier->0<=ufq n k l s a d j z p b y P R v T V (Tag.limit .nr B D m) (cap63 .nr flag B D) ((B-2097152-4*T)/4) E (u+bd))
    (bonus67b:0<=ufh .nr flag active k l s a d j z p b y P R v T
     V (Tag.limit .nr B D m) (cap63 .nr flag B D) E)
    (vc:V<=(Tag.route .nr).cap ((B-2097152)/2+2*T) m R)
    (strong:Tag.nr=.pb->2*V<=4*T+max (k+4*v-2*o-2*R) (2*m))
    (zero:Tag.zero .nr=true->m=u-y) (cap:4*(m+y)<=a+h-2*j) (tr:R=T+524288) (de:2*D=e-2*o) (loss:l=1048576+o-e) (den:fo=d+2*bd):(0<=-4194304+20*p+(-2)*o+2*R+(-2)*j+4*y+24*u+10*d+2*P+(-2)*v+(-2)*z+(-6)*b+3*a+h+2*(k+4*v)+2*e):=by
 have low:=uc2 false
 have high:=uc2 true
 clear uc2 wide
 simp only[slit72,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,cap63,
  ite_false,ite_true,Tag.zero,Tag.route,Tag.limit,ufS,ue7,grade,ufq,Route.cap,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at *
 omega
theorem uC9h {flag active top:Bool} {tier:wdb} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ}
    (first:0<=grade .nr k l s a d j z p b y P R v T
     ((Tag.route .nr).cap ((B-2097152)/2+2*T) m R) (slit72 .nr (Tag.limit .nr B D m) (a+2*R-(k+4*v)/2) (m+R-D)))
    (snd:0<=ue7 .nr k l s a d j z p b y P R v T
     ((Tag.route .nr).cap ((B-2097152)/2+2*T) m R) (Tag.limit .nr B D m))
    (payoff:0<=ufS .nr k l s a d j z p b y P R v T
     ((Tag.route .nr).cap ((B-2097152)/2+2*T) m R) (Tag.limit .nr B D m))
    (bonus:0<=ufP .nr flag k l s a d j z p b y P R v T
     V (Tag.limit .nr B D m) (cap63 .nr flag B D))
    (bonus64:0<=ufT .nr flag active k l s a d j z p b y P R v T
     V (Tag.limit .nr B D m) (cap63 .nr flag B D) E)
    (bonus65:0<=ufK .nr flag active k l s a d j z p b y P R v T
     V (Tag.limit .nr B D m) (cap63 .nr flag B D) E)
    (bonus66:0<=ufb .nr flag active k l s a d j z p b y P R v T
     V (Tag.limit .nr B D m) (cap63 .nr flag B D) E)
    (bonus66b:0<=ufp .nr flag active k l s a d j z p b y P R v T
     V (Tag.limit .nr B D m) (cap63 .nr flag B D) E)
    (bonus67:0<=ufH .nr flag true k l s a d j z p b y P R v T
     V (Tag.limit .nr B D m) (cap63 .nr flag B D) ((B-2097152-4*T)/4))
    (bonus68:0<=ufQ .nr flag true true k l s a d j z p b y P R v T
     V (Tag.limit .nr B D m) (cap63 .nr flag B D) ((B-2097152-4*T)/4))
    (bonus69:0<=ufi .nr flag true true true true k l s a d j z p b y P R v T
     V (Tag.limit .nr B D m) (cap63 .nr flag B D) ((B-2097152-4*T)/4) E (2*u))
    (ufk:0<=ufL .nr flag true true true true k l s a d j z p b y P R v T
     V (Tag.limit .nr B D m) (cap63 .nr flag B D) ((B-2097152-4*T)/4) E (2*u))
    (uc2:∀ alt,0<=ufY .nr flag active true true true true alt false top tier k l s a d j z p b y P R v T V (Tag.limit .nr B D m) (cap63 .nr flag B D) ((B-2097152-4*T)/4) E (2*u))
    (wide:∀ n,wep n .nr flag active true true true true false top tier->0<=ufq n k l s a d j z p b y P R v T V (Tag.limit .nr B D m) (cap63 .nr flag B D) ((B-2097152-4*T)/4) E (u+bd))
    (bonus67b:0<=ufh .nr flag active k l s a d j z p b y P R v T
     V (Tag.limit .nr B D m) (cap63 .nr flag B D) E)
    (vc:V<=(Tag.route .nr).cap ((B-2097152)/2+2*T) m R)
    (strong:Tag.nr=.pb->2*V<=4*T+max (k+4*v-2*o-2*R) (2*m))
    (zero:Tag.zero .nr=true->m=u-y) (cap:4*(m+y)<=a+h-2*j) (tr:R=T+524288) (de:2*D=e-2*o) (loss:l=1048576+o-e) (den:fo=d+2*bd):(0<=-543162368+8304*p+(-428)*o+96*R+(-378)*j+76*y+1228*d+396*P+20*B+(-9552)*v+(-2428)*s+(-636)*z+(-1160)*b+655*a+19*h+2388*(k+4*v)+428*e/\0<=32*P-8*R+24*(R-524288)+48*a-136*b+96*d+528*p+120*k+16*j-176*s+96*y-48*z+12*(a+h-2*j-4*y)+3*(B-2097152-4*(R-524288))):=by
 have b76gL:=wide .b76gL .b76gL
 have low:=uc2 false
 have high:=uc2 true
 clear uc2 wide
 simp only[slit72,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,cap63,
  ite_false,ite_true,Tag.zero,Tag.route,Tag.limit,ufS,ue7,grade,ufq,Route.cap,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at *
 omega
theorem uC9j {flag active:Bool} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ}
    (first:0<=grade .nr k l s a d j z p b y P R v T
     ((Tag.route .nr).cap ((B-2097152)/2+2*T) m R) (slit72 .nr (Tag.limit .nr B D m) (a+2*R-(k+4*v)/2) (m+R-D)))
    (snd:0<=ue7 .nr k l s a d j z p b y P R v T
     ((Tag.route .nr).cap ((B-2097152)/2+2*T) m R) (Tag.limit .nr B D m))
    (payoff:0<=ufS .nr k l s a d j z p b y P R v T
     ((Tag.route .nr).cap ((B-2097152)/2+2*T) m R) (Tag.limit .nr B D m))
    (bonus:0<=ufP .nr flag k l s a d j z p b y P R v T
     V (Tag.limit .nr B D m) (cap63 .nr flag B D))
    (bonus64:0<=ufT .nr flag active k l s a d j z p b y P R v T
     V (Tag.limit .nr B D m) (cap63 .nr flag B D) E)
    (bonus65:0<=ufK .nr flag active k l s a d j z p b y P R v T
     V (Tag.limit .nr B D m) (cap63 .nr flag B D) E)
    (bonus66:0<=ufb .nr flag active k l s a d j z p b y P R v T
     V (Tag.limit .nr B D m) (cap63 .nr flag B D) E)
    (bonus66b:0<=ufp .nr flag active k l s a d j z p b y P R v T
     V (Tag.limit .nr B D m) (cap63 .nr flag B D) E)
    (bonus67:0<=ufH .nr flag true k l s a d j z p b y P R v T
     V (Tag.limit .nr B D m) (cap63 .nr flag B D) ((B-2097152-4*T)/4))
    (bonus68:0<=ufQ .nr flag true true k l s a d j z p b y P R v T
     V (Tag.limit .nr B D m) (cap63 .nr flag B D) ((B-2097152-4*T)/4))
    (bonus69:0<=ufi .nr flag true true true true k l s a d j z p b y P R v T
     V (Tag.limit .nr B D m) (cap63 .nr flag B D) ((B-2097152-4*T)/4) E (2*u))
    (ufk:0<=ufL .nr flag true true true true k l s a d j z p b y P R v T
     V (Tag.limit .nr B D m) (cap63 .nr flag B D) ((B-2097152-4*T)/4) E (2*u))
    (uc2:∀ alt,0<=ufY .nr flag active true true true true alt true false .two k l s a d j z p b y P R v T V (Tag.limit .nr B D m) (cap63 .nr flag B D) ((B-2097152-4*T)/4) E (2*u))
    (wide:∀ n,wep n .nr flag active true true true true true false .two->0<=ufq n k l s a d j z p b y P R v T V (Tag.limit .nr B D m) (cap63 .nr flag B D) ((B-2097152-4*T)/4) E (u+bd))
    (bonus67b:0<=ufh .nr flag active k l s a d j z p b y P R v T
     V (Tag.limit .nr B D m) (cap63 .nr flag B D) E)
    (vc:V<=(Tag.route .nr).cap ((B-2097152)/2+2*T) m R)
    (strong:Tag.nr=.pb->2*V<=4*T+max (k+4*v-2*o-2*R) (2*m))
    (zero:Tag.zero .nr=true->m=u-y) (cap:4*(m+y)<=a+h-2*j) (tr:R=T+524288) (de:2*D=e-2*o) (loss:l=1048576+o-e) (den:fo=d+2*bd):(0<=-46137344+936*p+(-44)*o+(-4)*R+(-42)*j+20*y+152*d+48*P+(-840)*v+(-308)*s+(-72)*z+(-216)*b+77*a+5*h+268*(k+4*v)+44*e/\0<=-1048576+4*p+(-1)*o+(-1)*j+6*u+2*d+(-4)*v+(-1)*z+a+(k+4*v)+e):=by
 have low:=uc2 false
 have high:=uc2 true
 clear uc2 wide
 simp only[slit72,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,cap63,
  ite_false,ite_true,Tag.zero,Tag.route,Tag.limit,ufS,ue7,grade,ufq,Route.cap,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at *
 omega
theorem uC9i {flag active:Bool} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ}
    (first:0<=grade .nr k l s a d j z p b y P R v T
     ((Tag.route .nr).cap ((B-2097152)/2+2*T) m R) (slit72 .nr (Tag.limit .nr B D m) (a+2*R-(k+4*v)/2) (m+R-D)))
    (snd:0<=ue7 .nr k l s a d j z p b y P R v T
     ((Tag.route .nr).cap ((B-2097152)/2+2*T) m R) (Tag.limit .nr B D m))
    (payoff:0<=ufS .nr k l s a d j z p b y P R v T
     ((Tag.route .nr).cap ((B-2097152)/2+2*T) m R) (Tag.limit .nr B D m))
    (bonus:0<=ufP .nr flag k l s a d j z p b y P R v T
     V (Tag.limit .nr B D m) (cap63 .nr flag B D))
    (bonus64:0<=ufT .nr flag active k l s a d j z p b y P R v T
     V (Tag.limit .nr B D m) (cap63 .nr flag B D) E)
    (bonus65:0<=ufK .nr flag active k l s a d j z p b y P R v T
     V (Tag.limit .nr B D m) (cap63 .nr flag B D) E)
    (bonus66:0<=ufb .nr flag active k l s a d j z p b y P R v T
     V (Tag.limit .nr B D m) (cap63 .nr flag B D) E)
    (bonus66b:0<=ufp .nr flag active k l s a d j z p b y P R v T
     V (Tag.limit .nr B D m) (cap63 .nr flag B D) E)
    (bonus67:0<=ufH .nr flag true k l s a d j z p b y P R v T
     V (Tag.limit .nr B D m) (cap63 .nr flag B D) ((B-2097152-4*T)/4))
    (bonus68:0<=ufQ .nr flag true true k l s a d j z p b y P R v T
     V (Tag.limit .nr B D m) (cap63 .nr flag B D) ((B-2097152-4*T)/4))
    (bonus69:0<=ufi .nr flag true true true true k l s a d j z p b y P R v T
     V (Tag.limit .nr B D m) (cap63 .nr flag B D) ((B-2097152-4*T)/4) E (2*u))
    (ufk:0<=ufL .nr flag true true true true k l s a d j z p b y P R v T
     V (Tag.limit .nr B D m) (cap63 .nr flag B D) ((B-2097152-4*T)/4) E (2*u))
    (uc2:∀ alt,0<=ufY .nr flag active true true true true alt true false .four k l s a d j z p b y P R v T V (Tag.limit .nr B D m) (cap63 .nr flag B D) ((B-2097152-4*T)/4) E (2*u))
    (wide:∀ n,wep n .nr flag active true true true true true false .four->0<=ufq n k l s a d j z p b y P R v T V (Tag.limit .nr B D m) (cap63 .nr flag B D) ((B-2097152-4*T)/4) E (u+bd))
    (bonus67b:0<=ufh .nr flag active k l s a d j z p b y P R v T
     V (Tag.limit .nr B D m) (cap63 .nr flag B D) E)
    (vc:V<=(Tag.route .nr).cap ((B-2097152)/2+2*T) m R)
    (strong:Tag.nr=.pb->2*V<=4*T+max (k+4*v-2*o-2*R) (2*m))
    (zero:Tag.zero .nr=true->m=u-y) (cap:4*(m+y)<=a+h-2*j) (tr:R=T+524288) (de:2*D=e-2*o) (loss:l=1048576+o-e) (den:fo=d+2*bd):(0<=-46137344+936*p+(-44)*o+(-4)*R+(-42)*j+20*y+152*d+48*P+(-840)*v+(-308)*s+(-72)*z+(-216)*b+77*a+5*h+268*(k+4*v)+44*e/\0<=-1048576+4*p+(-1)*o+(-1)*j+6*u+2*d+(-4)*v+(-1)*z+a+(k+4*v)+e):=by
 have low:=uc2 false
 have high:=uc2 true
 clear uc2 wide
 simp only[slit72,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,cap63,
  ite_false,ite_true,Tag.zero,Tag.route,Tag.limit,ufS,ue7,grade,ufq,Route.cap,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at *
 omega
theorem uC9k {flag active:Bool} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ}
    (first:0<=grade .nr k l s a d j z p b y P R v T
     ((Tag.route .nr).cap ((B-2097152)/2+2*T) m R) (slit72 .nr (Tag.limit .nr B D m) (a+2*R-(k+4*v)/2) (m+R-D)))
    (snd:0<=ue7 .nr k l s a d j z p b y P R v T
     ((Tag.route .nr).cap ((B-2097152)/2+2*T) m R) (Tag.limit .nr B D m))
    (payoff:0<=ufS .nr k l s a d j z p b y P R v T
     ((Tag.route .nr).cap ((B-2097152)/2+2*T) m R) (Tag.limit .nr B D m))
    (bonus:0<=ufP .nr flag k l s a d j z p b y P R v T
     V (Tag.limit .nr B D m) (cap63 .nr flag B D))
    (bonus64:0<=ufT .nr flag active k l s a d j z p b y P R v T
     V (Tag.limit .nr B D m) (cap63 .nr flag B D) E)
    (bonus65:0<=ufK .nr flag active k l s a d j z p b y P R v T
     V (Tag.limit .nr B D m) (cap63 .nr flag B D) E)
    (bonus66:0<=ufb .nr flag active k l s a d j z p b y P R v T
     V (Tag.limit .nr B D m) (cap63 .nr flag B D) E)
    (bonus66b:0<=ufp .nr flag active k l s a d j z p b y P R v T
     V (Tag.limit .nr B D m) (cap63 .nr flag B D) E)
    (bonus67:0<=ufH .nr flag true k l s a d j z p b y P R v T
     V (Tag.limit .nr B D m) (cap63 .nr flag B D) ((B-2097152-4*T)/4))
    (bonus68:0<=ufQ .nr flag true true k l s a d j z p b y P R v T
     V (Tag.limit .nr B D m) (cap63 .nr flag B D) ((B-2097152-4*T)/4))
    (bonus69:0<=ufi .nr flag true true true true k l s a d j z p b y P R v T
     V (Tag.limit .nr B D m) (cap63 .nr flag B D) ((B-2097152-4*T)/4) E (2*u))
    (ufk:0<=ufL .nr flag true true true true k l s a d j z p b y P R v T
     V (Tag.limit .nr B D m) (cap63 .nr flag B D) ((B-2097152-4*T)/4) E (2*u))
    (uc2:∀ alt,0<=ufY .nr flag active true true true true alt true false .eight k l s a d j z p b y P R v T V (Tag.limit .nr B D m) (cap63 .nr flag B D) ((B-2097152-4*T)/4) E (2*u))
    (wide:∀ n,wep n .nr flag active true true true true true false .eight->0<=ufq n k l s a d j z p b y P R v T V (Tag.limit .nr B D m) (cap63 .nr flag B D) ((B-2097152-4*T)/4) E (u+bd))
    (bonus67b:0<=ufh .nr flag active k l s a d j z p b y P R v T
     V (Tag.limit .nr B D m) (cap63 .nr flag B D) E)
    (vc:V<=(Tag.route .nr).cap ((B-2097152)/2+2*T) m R)
    (strong:Tag.nr=.pb->2*V<=4*T+max (k+4*v-2*o-2*R) (2*m))
    (zero:Tag.zero .nr=true->m=u-y) (cap:4*(m+y)<=a+h-2*j) (tr:R=T+524288) (de:2*D=e-2*o) (loss:l=1048576+o-e) (den:fo=d+2*bd):(0<=-46137344+936*p+(-44)*o+(-4)*R+(-42)*j+20*y+152*d+48*P+(-840)*v+(-308)*s+(-72)*z+(-216)*b+77*a+5*h+268*(k+4*v)+44*e/\0<=-1111490560+15156*p+(-1060)*o+(-284)*R+(-786)*j+332*y+544*u+2472*d+548*P+(-17412)*v+(-4344)*s+(-1076)*z+(-1724)*b+1159*a+83*h+4356*(k+4*v)+1060*e/\0<=-2097152+16*p+(-2)*o+(-2)*R+4*y+4*u+4*d+2*P+2*fo+(-12)*v+(-6)*s+4*E+(-2)*z+3*a+h+4*(k+4*v)+2*e/\0<=52*p+(-28)*v+(-4)*z+(-4)*b+7*a+3*h+8*(k+4*v)+4*e+(-4)*o+(-8)*R+(-6)*j+12*y+20*u+26*d+12*P+10*fo+(-20)*s+ -4194304/\0<=0+4*p-4*v-1*z+1*a+1*(k+4*v)+1*j-1*d+1*P-2*s):=by
 have extra0:=wide .nr3_1 .nr3_1
 have extra76gN:=wide .extra76gN .extra76gN
 have low:=uc2 false
 have high:=uc2 true
 have c75:=wide .c75gN .c75gN
 clear uc2 wide
 simp only[slit72,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,cap63,
  ite_false,ite_true,Tag.zero,Tag.route,Tag.limit,ufS,ue7,grade,ufq,Route.cap,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at *
 omega
theorem uC9l {flag active:Bool} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ}
    (first:0<=grade .nr k l s a d j z p b y P R v T
     ((Tag.route .nr).cap ((B-2097152)/2+2*T) m R) (slit72 .nr (Tag.limit .nr B D m) (a+2*R-(k+4*v)/2) (m+R-D)))
    (snd:0<=ue7 .nr k l s a d j z p b y P R v T
     ((Tag.route .nr).cap ((B-2097152)/2+2*T) m R) (Tag.limit .nr B D m))
    (payoff:0<=ufS .nr k l s a d j z p b y P R v T
     ((Tag.route .nr).cap ((B-2097152)/2+2*T) m R) (Tag.limit .nr B D m))
    (bonus:0<=ufP .nr flag k l s a d j z p b y P R v T
     V (Tag.limit .nr B D m) (cap63 .nr flag B D))
    (bonus64:0<=ufT .nr flag active k l s a d j z p b y P R v T
     V (Tag.limit .nr B D m) (cap63 .nr flag B D) E)
    (bonus65:0<=ufK .nr flag active k l s a d j z p b y P R v T
     V (Tag.limit .nr B D m) (cap63 .nr flag B D) E)
    (bonus66:0<=ufb .nr flag active k l s a d j z p b y P R v T
     V (Tag.limit .nr B D m) (cap63 .nr flag B D) E)
    (bonus66b:0<=ufp .nr flag active k l s a d j z p b y P R v T
     V (Tag.limit .nr B D m) (cap63 .nr flag B D) E)
    (bonus67:0<=ufH .nr flag true k l s a d j z p b y P R v T
     V (Tag.limit .nr B D m) (cap63 .nr flag B D) ((B-2097152-4*T)/4))
    (bonus68:0<=ufQ .nr flag true true k l s a d j z p b y P R v T
     V (Tag.limit .nr B D m) (cap63 .nr flag B D) ((B-2097152-4*T)/4))
    (bonus69:0<=ufi .nr flag true true true true k l s a d j z p b y P R v T
     V (Tag.limit .nr B D m) (cap63 .nr flag B D) ((B-2097152-4*T)/4) E (2*u))
    (ufk:0<=ufL .nr flag true true true true k l s a d j z p b y P R v T
     V (Tag.limit .nr B D m) (cap63 .nr flag B D) ((B-2097152-4*T)/4) E (2*u))
    (uc2:∀ alt,0<=ufY .nr flag active true true true true alt true false .full k l s a d j z p b y P R v T V (Tag.limit .nr B D m) (cap63 .nr flag B D) ((B-2097152-4*T)/4) E (2*u))
    (wide:∀ n,wep n .nr flag active true true true true true false .full->0<=ufq n k l s a d j z p b y P R v T V (Tag.limit .nr B D m) (cap63 .nr flag B D) ((B-2097152-4*T)/4) E (u+bd))
    (bonus67b:0<=ufh .nr flag active k l s a d j z p b y P R v T
     V (Tag.limit .nr B D m) (cap63 .nr flag B D) E)
    (vc:V<=(Tag.route .nr).cap ((B-2097152)/2+2*T) m R)
    (strong:Tag.nr=.pb->2*V<=4*T+max (k+4*v-2*o-2*R) (2*m))
    (zero:Tag.zero .nr=true->m=u-y) (cap:4*(m+y)<=a+h-2*j) (tr:R=T+524288) (de:2*D=e-2*o) (loss:l=1048576+o-e) (den:fo=d+2*bd):(0<=-46137344+936*p+(-44)*o+(-4)*R+(-42)*j+20*y+152*d+48*P+(-840)*v+(-308)*s+(-72)*z+(-216)*b+77*a+5*h+268*(k+4*v)+44*e/\0<=-4194304+74*p+(-4)*o+(-2)*R+(-2)*j+4*y+11*d+3*P+(-84)*v+(-24)*s+(-4)*z+(-8)*b+5*a+h+21*(k+4*v)+4*e/\0<=-4194304+56*p+4*R+12*d+12*P+B+(-48)*v+(-16)*s+(-12)*z+12*a+12*(k+4*v)/\0<=824*p+(-832)*v+(-100)*z+(-100)*b+101*a+1*h+208*(k+4*v)+64*R+30*j+4*y+140*d+196*P+16*B+(-280)*s+ -67108864):=by
 have low:=uc2 false
 have high:=uc2 true
 have c75:=wide .c75gO .c75gO
 clear uc2 wide
 simp only[slit72,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,cap63,
  ite_false,ite_true,Tag.zero,Tag.route,Tag.limit,ufS,ue7,grade,ufq,Route.cap,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at *
 omega
theorem uC9m {flag active:Bool} {tier:wdb} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ}
    (first:0<=grade .nr k l s a d j z p b y P R v T
     ((Tag.route .nr).cap ((B-2097152)/2+2*T) m R) (slit72 .nr (Tag.limit .nr B D m) (a+2*R-(k+4*v)/2) (m+R-D)))
    (snd:0<=ue7 .nr k l s a d j z p b y P R v T
     ((Tag.route .nr).cap ((B-2097152)/2+2*T) m R) (Tag.limit .nr B D m))
    (payoff:0<=ufS .nr k l s a d j z p b y P R v T
     ((Tag.route .nr).cap ((B-2097152)/2+2*T) m R) (Tag.limit .nr B D m))
    (bonus:0<=ufP .nr flag k l s a d j z p b y P R v T
     V (Tag.limit .nr B D m) (cap63 .nr flag B D))
    (bonus64:0<=ufT .nr flag active k l s a d j z p b y P R v T
     V (Tag.limit .nr B D m) (cap63 .nr flag B D) E)
    (bonus65:0<=ufK .nr flag active k l s a d j z p b y P R v T
     V (Tag.limit .nr B D m) (cap63 .nr flag B D) E)
    (bonus66:0<=ufb .nr flag active k l s a d j z p b y P R v T
     V (Tag.limit .nr B D m) (cap63 .nr flag B D) E)
    (bonus66b:0<=ufp .nr flag active k l s a d j z p b y P R v T
     V (Tag.limit .nr B D m) (cap63 .nr flag B D) E)
    (bonus67:0<=ufH .nr flag true k l s a d j z p b y P R v T
     V (Tag.limit .nr B D m) (cap63 .nr flag B D) ((B-2097152-4*T)/4))
    (bonus68:0<=ufQ .nr flag true true k l s a d j z p b y P R v T
     V (Tag.limit .nr B D m) (cap63 .nr flag B D) ((B-2097152-4*T)/4))
    (bonus69:0<=ufi .nr flag true true true true k l s a d j z p b y P R v T
     V (Tag.limit .nr B D m) (cap63 .nr flag B D) ((B-2097152-4*T)/4) E (2*u))
    (ufk:0<=ufL .nr flag true true true true k l s a d j z p b y P R v T
     V (Tag.limit .nr B D m) (cap63 .nr flag B D) ((B-2097152-4*T)/4) E (2*u))
    (uc2:∀ alt,0<=ufY .nr flag active true true true true alt true true tier k l s a d j z p b y P R v T V (Tag.limit .nr B D m) (cap63 .nr flag B D) ((B-2097152-4*T)/4) E (2*u))
    (wide:∀ n,wep n .nr flag active true true true true true true tier->0<=ufq n k l s a d j z p b y P R v T V (Tag.limit .nr B D m) (cap63 .nr flag B D) ((B-2097152-4*T)/4) E (u+bd))
    (bonus67b:0<=ufh .nr flag active k l s a d j z p b y P R v T
     V (Tag.limit .nr B D m) (cap63 .nr flag B D) E)
    (vc:V<=(Tag.route .nr).cap ((B-2097152)/2+2*T) m R)
    (strong:Tag.nr=.pb->2*V<=4*T+max (k+4*v-2*o-2*R) (2*m))
    (zero:Tag.zero .nr=true->m=u-y) (cap:4*(m+y)<=a+h-2*j) (tr:R=T+524288) (de:2*D=e-2*o) (loss:l=1048576+o-e) (den:fo=d+2*bd):(0<=-0x8627c0ae00000+50321516179*p+(-2250752174)*o+(-148966949)*R+(-2152912586)*j+320186228*y+8691034426*d+4065023026*P+(-57173819856)*v+(-17382068852)*s+(-4456381378)*z+(-7066027454)*b+4536427935*a+80046557*h+14293454964*(k+4*v)+2250752174*e/\0<=138*p+(-139)*v+(-17)*z+(-21)*b+17*a+35*(k+4*v)+1*R+(-1)*j+34*d+32*P+(-67)*s):=by
 have low:=uc2 false
 have high:=uc2 true
 have c75:=wide .c75gP .c75gP
 clear uc2 wide
 simp only[slit72,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,cap63,
  ite_false,ite_true,Tag.zero,Tag.route,Tag.limit,ufS,ue7,grade,ufq,Route.cap,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at *
 omega
theorem uAkf {flag active deeper top:Bool} {tier:wdb} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ} (lv:utO tier)
    (first:0<=grade .nr k l s a d j z p b y P R v T
     ((Tag.route .nr).cap ((B-2097152)/2+2*T) m R) (slit72 .nr (Tag.limit .nr B D m) (a+2*R-(k+4*v)/2) (m+R-D)))
    (snd:0<=ue7 .nr k l s a d j z p b y P R v T
     ((Tag.route .nr).cap ((B-2097152)/2+2*T) m R) (Tag.limit .nr B D m))
    (payoff:0<=ufS .nr k l s a d j z p b y P R v T
     ((Tag.route .nr).cap ((B-2097152)/2+2*T) m R) (Tag.limit .nr B D m))
    (bonus:0<=ufP .nr flag k l s a d j z p b y P R v T
     V (Tag.limit .nr B D m) (cap63 .nr flag B D))
    (bonus64:0<=ufT .nr flag active k l s a d j z p b y P R v T
     V (Tag.limit .nr B D m) (cap63 .nr flag B D) E)
    (bonus65:0<=ufK .nr flag active k l s a d j z p b y P R v T
     V (Tag.limit .nr B D m) (cap63 .nr flag B D) E)
    (bonus66:0<=ufb .nr flag active k l s a d j z p b y P R v T
     V (Tag.limit .nr B D m) (cap63 .nr flag B D) E)
    (bonus66b:0<=ufp .nr flag active k l s a d j z p b y P R v T
     V (Tag.limit .nr B D m) (cap63 .nr flag B D) E)
    (bonus67:0<=ufH .nr flag true k l s a d j z p b y P R v T
     V (Tag.limit .nr B D m) (cap63 .nr flag B D) ((B-2097152-4*T)/4))
    (bonus68:0<=ufQ .nr flag true true k l s a d j z p b y P R v T
     V (Tag.limit .nr B D m) (cap63 .nr flag B D) ((B-2097152-4*T)/4))
    (bonus69:0<=ufi .nr flag true true false true k l s a d j z p b y P R v T
     V (Tag.limit .nr B D m) (cap63 .nr flag B D) ((B-2097152-4*T)/4) E (2*u))
    (ufk:0<=ufL .nr flag true true false true k l s a d j z p b y P R v T
     V (Tag.limit .nr B D m) (cap63 .nr flag B D) ((B-2097152-4*T)/4) E (2*u))
    (uc2:∀ alt,0<=ufY .nr flag active true true false true alt deeper top tier k l s a d j z p b y P R v T V (Tag.limit .nr B D m) (cap63 .nr flag B D) ((B-2097152-4*T)/4) E (2*u))
    (wide:∀ n,wep n .nr flag active true true false true deeper top tier->0<=ufq n k l s a d j z p b y P R v T V (Tag.limit .nr B D m) (cap63 .nr flag B D) ((B-2097152-4*T)/4) E (u+bd))
    (bonus67b:0<=ufh .nr flag active k l s a d j z p b y P R v T
     V (Tag.limit .nr B D m) (cap63 .nr flag B D) E)
    (vc:V<=(Tag.route .nr).cap ((B-2097152)/2+2*T) m R)
    (strong:Tag.nr=.pb->2*V<=4*T+max (k+4*v-2*o-2*R) (2*m))
    (zero:Tag.zero .nr=true->m=u-y) (cap:4*(m+y)<=a+h-2*j) (tr:R=T+524288) (de:2*D=e-2*o) (loss:l=1048576+o-e) (den:fo=d+2*bd):(0<=-6291456+131*p+(-6)*o+(-1)*R+(-6)*j+4*y+22*d+6*P+(-152)*v+(-44)*s+(-10)*z+(-15)*b+11*a+h+38*(k+4*v)+6*e/\0<=-29360128+320*p+(-16)*o+4*R+(-2)*j+12*y+32*d+16*P+3*B+(-144)*v+(-52)*s+(-16)*z+(-100)*b+19*a+3*h+68*(k+4*v)+16*e/\0<=-4194304+32*p+4*R+4*j+(-4)*d+4*P+B+(-32)*v+(-4)*s+(-4)*z+4*a+8*(k+4*v)/\0<=44*p+(-32)*v+(-4)*z+4*a+8*(k+4*v)+4*R+4*j+8*P+1*B+(-8)*s+ -4194304):=by
 have extra0:=wide .nr6_g4_0 (.nr6_g4_0 lv)
 have low:=uc2 false
 have high:=uc2 true
 have c75:=wide .c75gQ (.c75gQ lv)
 clear uc2 wide
 simp only[slit72,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,cap63,
  ite_false,ite_true,Tag.zero,Tag.route,Tag.limit,ufS,ue7,grade,ufq,Route.cap,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at *
 omega
theorem uC9n {flag active deeper top:Bool} {tier:wdb} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ}
    (first:0<=grade .nr k l s a d j z p b y P R v T
     ((Tag.route .nr).cap ((B-2097152)/2+2*T) m R) (slit72 .nr (Tag.limit .nr B D m) (a+2*R-(k+4*v)/2) (m+R-D)))
    (snd:0<=ue7 .nr k l s a d j z p b y P R v T
     ((Tag.route .nr).cap ((B-2097152)/2+2*T) m R) (Tag.limit .nr B D m))
    (payoff:0<=ufS .nr k l s a d j z p b y P R v T
     ((Tag.route .nr).cap ((B-2097152)/2+2*T) m R) (Tag.limit .nr B D m))
    (bonus:0<=ufP .nr flag k l s a d j z p b y P R v T
     V (Tag.limit .nr B D m) (cap63 .nr flag B D))
    (bonus64:0<=ufT .nr flag active k l s a d j z p b y P R v T
     V (Tag.limit .nr B D m) (cap63 .nr flag B D) E)
    (bonus65:0<=ufK .nr flag active k l s a d j z p b y P R v T
     V (Tag.limit .nr B D m) (cap63 .nr flag B D) E)
    (bonus66:0<=ufb .nr flag active k l s a d j z p b y P R v T
     V (Tag.limit .nr B D m) (cap63 .nr flag B D) E)
    (bonus66b:0<=ufp .nr flag active k l s a d j z p b y P R v T
     V (Tag.limit .nr B D m) (cap63 .nr flag B D) E)
    (bonus67:0<=ufH .nr flag true k l s a d j z p b y P R v T
     V (Tag.limit .nr B D m) (cap63 .nr flag B D) ((B-2097152-4*T)/4))
    (bonus68:0<=ufQ .nr flag true true k l s a d j z p b y P R v T
     V (Tag.limit .nr B D m) (cap63 .nr flag B D) ((B-2097152-4*T)/4))
    (bonus69:0<=ufi .nr flag true true false false k l s a d j z p b y P R v T
     V (Tag.limit .nr B D m) (cap63 .nr flag B D) ((B-2097152-4*T)/4) E (2*u))
    (ufk:0<=ufL .nr flag true true false false k l s a d j z p b y P R v T
     V (Tag.limit .nr B D m) (cap63 .nr flag B D) ((B-2097152-4*T)/4) E (2*u))
    (uc2:∀ alt,0<=ufY .nr flag active true true false false alt deeper top tier k l s a d j z p b y P R v T V (Tag.limit .nr B D m) (cap63 .nr flag B D) ((B-2097152-4*T)/4) E (2*u))
    (wide:∀ n,wep n .nr flag active true true false false deeper top tier->0<=ufq n k l s a d j z p b y P R v T V (Tag.limit .nr B D m) (cap63 .nr flag B D) ((B-2097152-4*T)/4) E (u+bd))
    (bonus67b:0<=ufh .nr flag active k l s a d j z p b y P R v T
     V (Tag.limit .nr B D m) (cap63 .nr flag B D) E)
    (vc:V<=(Tag.route .nr).cap ((B-2097152)/2+2*T) m R)
    (strong:Tag.nr=.pb->2*V<=4*T+max (k+4*v-2*o-2*R) (2*m))
    (zero:Tag.zero .nr=true->m=u-y) (cap:4*(m+y)<=a+h-2*j) (tr:R=T+524288) (de:2*D=e-2*o) (loss:l=1048576+o-e) (den:fo=d+2*bd):(0<=-6291456+131*p+(-6)*o+(-1)*R+(-6)*j+4*y+22*d+6*P+(-152)*v+(-44)*s+(-10)*z+(-15)*b+11*a+h+38*(k+4*v)+6*e/\0<=-29360128+320*p+(-16)*o+4*R+(-2)*j+12*y+32*d+16*P+3*B+(-144)*v+(-52)*s+(-16)*z+(-100)*b+19*a+3*h+68*(k+4*v)+16*e/\0<=4*p+6*j+4*y+12*u+(-10)*d+6*fo+4*v+(-4)*s+(-4)*z+5*a+h/\0<=-3145728+18*p-4*z+5*a+1*h+2*e-2*o-2*j+6*y+18*u+3*d+2*P+9*fo):=by
 have extra0:=wide .nr6_s1_0 .nr6_s1_0
 have extra76gR:=wide .extra76gR .extra76gR
 have low:=uc2 false
 have high:=uc2 true
 clear uc2 wide
 simp only[slit72,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,cap63,
  ite_false,ite_true,Tag.zero,Tag.route,Tag.limit,ufS,ue7,grade,ufq,Route.cap,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at *
 omega
theorem uC9o {flag active deeper top:Bool} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ}
    (first:0<=grade .nr k l s a d j z p b y P R v T
     ((Tag.route .nr).cap ((B-2097152)/2+2*T) m R) (slit72 .nr (Tag.limit .nr B D m) (a+2*R-(k+4*v)/2) (m+R-D)))
    (snd:0<=ue7 .nr k l s a d j z p b y P R v T
     ((Tag.route .nr).cap ((B-2097152)/2+2*T) m R) (Tag.limit .nr B D m))
    (payoff:0<=ufS .nr k l s a d j z p b y P R v T
     ((Tag.route .nr).cap ((B-2097152)/2+2*T) m R) (Tag.limit .nr B D m))
    (bonus:0<=ufP .nr flag k l s a d j z p b y P R v T
     V (Tag.limit .nr B D m) (cap63 .nr flag B D))
    (bonus64:0<=ufT .nr flag active k l s a d j z p b y P R v T
     V (Tag.limit .nr B D m) (cap63 .nr flag B D) E)
    (bonus65:0<=ufK .nr flag active k l s a d j z p b y P R v T
     V (Tag.limit .nr B D m) (cap63 .nr flag B D) E)
    (bonus66:0<=ufb .nr flag active k l s a d j z p b y P R v T
     V (Tag.limit .nr B D m) (cap63 .nr flag B D) E)
    (bonus66b:0<=ufp .nr flag active k l s a d j z p b y P R v T
     V (Tag.limit .nr B D m) (cap63 .nr flag B D) E)
    (bonus67:0<=ufH .nr flag true k l s a d j z p b y P R v T
     V (Tag.limit .nr B D m) (cap63 .nr flag B D) ((B-2097152-4*T)/4))
    (bonus68:0<=ufQ .nr flag true true k l s a d j z p b y P R v T
     V (Tag.limit .nr B D m) (cap63 .nr flag B D) ((B-2097152-4*T)/4))
    (bonus69:0<=ufi .nr flag true true false true k l s a d j z p b y P R v T
     V (Tag.limit .nr B D m) (cap63 .nr flag B D) ((B-2097152-4*T)/4) E (2*u))
    (ufk:0<=ufL .nr flag true true false true k l s a d j z p b y P R v T
     V (Tag.limit .nr B D m) (cap63 .nr flag B D) ((B-2097152-4*T)/4) E (2*u))
    (uc2:∀ alt,0<=ufY .nr flag active true true false true alt deeper top .two k l s a d j z p b y P R v T V (Tag.limit .nr B D m) (cap63 .nr flag B D) ((B-2097152-4*T)/4) E (2*u))
    (wide:∀ n,wep n .nr flag active true true false true deeper top .two->0<=ufq n k l s a d j z p b y P R v T V (Tag.limit .nr B D m) (cap63 .nr flag B D) ((B-2097152-4*T)/4) E (u+bd))
    (bonus67b:0<=ufh .nr flag active k l s a d j z p b y P R v T
     V (Tag.limit .nr B D m) (cap63 .nr flag B D) E)
    (vc:V<=(Tag.route .nr).cap ((B-2097152)/2+2*T) m R)
    (strong:Tag.nr=.pb->2*V<=4*T+max (k+4*v-2*o-2*R) (2*m))
    (zero:Tag.zero .nr=true->m=u-y) (cap:4*(m+y)<=a+h-2*j) (tr:R=T+524288) (de:2*D=e-2*o) (loss:l=1048576+o-e) (den:fo=d+2*bd):(0<=-4194304+74*p+(-4)*o+(-2)*R+(-2)*j+4*y+11*d+3*P+(-84)*v+(-24)*s+(-4)*z+(-8)*b+5*a+h+21*(k+4*v)+4*e/\0<=-29360128+320*p+(-16)*o+4*R+(-2)*j+12*y+32*d+16*P+3*B+(-144)*v+(-52)*s+(-16)*z+(-100)*b+19*a+3*h+68*(k+4*v)+16*e/\0<=16*p+2*j+4*y+4*u+(-2)*d+2*fo+(-16)*v+(-8)*s+(-4)*z+5*a+h+4*(k+4*v)/\0<=16*p+(-16)*v+(-4)*z+5*a+1*h+4*(k+4*v)+(-2)*j+4*y+8*u+4*d+4*fo+(-8)*s/\0<=-6291456+131*p-152*v-10*z-15*b+11*a+h+38*(k+4*v)+6*e-6*o-R-6*j+4*y+22*d+6*P-44*s):=by
 have extra0:=wide .nr6_s2_0 .nr6_s2_0
 have low:=uc2 false
 have high:=uc2 true
 have c75:=wide .c75gS .c75gS
 clear uc2 wide
 simp only[slit72,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,cap63,
  ite_false,ite_true,Tag.zero,Tag.route,Tag.limit,ufS,ue7,grade,ufq,Route.cap,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at *
 omega
theorem uC9p {flag active fine even deeper top:Bool} {tier:wdb} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ}
    (first:0<=grade .nr k l s a d j z p b y P R v T
     ((Tag.route .nr).cap ((B-2097152)/2+2*T) m R) (slit72 .nr (Tag.limit .nr B D m) (a+2*R-(k+4*v)/2) (m+R-D)))
    (snd:0<=ue7 .nr k l s a d j z p b y P R v T
     ((Tag.route .nr).cap ((B-2097152)/2+2*T) m R) (Tag.limit .nr B D m))
    (payoff:0<=ufS .nr k l s a d j z p b y P R v T
     ((Tag.route .nr).cap ((B-2097152)/2+2*T) m R) (Tag.limit .nr B D m))
    (bonus:0<=ufP .nr flag k l s a d j z p b y P R v T
     V (Tag.limit .nr B D m) (cap63 .nr flag B D))
    (bonus64:0<=ufT .nr flag active k l s a d j z p b y P R v T
     V (Tag.limit .nr B D m) (cap63 .nr flag B D) E)
    (bonus65:0<=ufK .nr flag active k l s a d j z p b y P R v T
     V (Tag.limit .nr B D m) (cap63 .nr flag B D) E)
    (bonus66:0<=ufb .nr flag active k l s a d j z p b y P R v T
     V (Tag.limit .nr B D m) (cap63 .nr flag B D) E)
    (bonus66b:0<=ufp .nr flag active k l s a d j z p b y P R v T
     V (Tag.limit .nr B D m) (cap63 .nr flag B D) E)
    (bonus67:0<=ufH .nr flag true k l s a d j z p b y P R v T
     V (Tag.limit .nr B D m) (cap63 .nr flag B D) ((B-2097152-4*T)/4))
    (bonus68:0<=ufQ .nr flag true false k l s a d j z p b y P R v T
     V (Tag.limit .nr B D m) (cap63 .nr flag B D) ((B-2097152-4*T)/4))
    (bonus69:0<=ufi .nr flag true false fine even k l s a d j z p b y P R v T
     V (Tag.limit .nr B D m) (cap63 .nr flag B D) ((B-2097152-4*T)/4) E (2*u))
    (ufk:0<=ufL .nr flag true false fine even k l s a d j z p b y P R v T
     V (Tag.limit .nr B D m) (cap63 .nr flag B D) ((B-2097152-4*T)/4) E (2*u))
    (uc2:∀ alt,0<=ufY .nr flag active true false fine even alt deeper top tier k l s a d j z p b y P R v T V (Tag.limit .nr B D m) (cap63 .nr flag B D) ((B-2097152-4*T)/4) E (2*u))
    (wide:∀ n,wep n .nr flag active true false fine even deeper top tier->0<=ufq n k l s a d j z p b y P R v T V (Tag.limit .nr B D m) (cap63 .nr flag B D) ((B-2097152-4*T)/4) E (u+bd))
    (bonus67b:0<=ufh .nr flag active k l s a d j z p b y P R v T
     V (Tag.limit .nr B D m) (cap63 .nr flag B D) E)
    (vc:V<=(Tag.route .nr).cap ((B-2097152)/2+2*T) m R)
    (strong:Tag.nr=.pb->2*V<=4*T+max (k+4*v-2*o-2*R) (2*m))
    (zero:Tag.zero .nr=true->m=u-y) (cap:4*(m+y)<=a+h-2*j) (tr:R=T+524288) (de:2*D=e-2*o) (loss:l=1048576+o-e) (den:fo=d+2*bd):(0<=-54525952+1136*p+(-52)*o+(-12)*R+(-34)*j+68*y+172*d+36*P+(-1288)*v+(-376)*s+(-84)*z+(-136)*b+101*a+17*h+322*(k+4*v)+52*e/\0<=-12582912+144*p+(-4)*o+(-8)*R+10*j+20*y+12*d+8*P+2*B+(-96)*v+(-40)*s+(-8)*z+12*b+13*a+5*h+36*(k+4*v)+4*e/\0<=-20971520+240*p+(-8)*o+8*R+(-2)*j+12*y+40*d+28*P+3*B+(-192)*v+(-68)*s+(-24)*z+(-36)*b+27*a+3*h+64*(k+4*v)+8*e/\0<=74*p+(-84)*v+(-4)*z+(-8)*b+5*a+1*h+21*(k+4*v)+4*e+(-4)*o+(-2)*R+(-2)*j+4*y+11*d+3*P+(-24)*s+ -4194304/\0<=0+1*p+1*j):=by
 have extra76gT:=wide .extra76gT .extra76gT
 have low:=uc2 false
 have high:=uc2 true
 clear uc2 wide
 simp only[slit72,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,cap63,
  ite_false,ite_true,Tag.zero,Tag.route,Tag.limit,ufS,ue7,grade,ufq,Route.cap,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at *
 omega
theorem uC9q {flag active pure fine even deeper top:Bool} {tier:wdb} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ}
    (first:0<=grade .nr k l s a d j z p b y P R v T
     ((Tag.route .nr).cap ((B-2097152)/2+2*T) m R) (slit72 .nr (Tag.limit .nr B D m) (a+2*R-(k+4*v)/2) (m+R-D)))
    (snd:0<=ue7 .nr k l s a d j z p b y P R v T
     ((Tag.route .nr).cap ((B-2097152)/2+2*T) m R) (Tag.limit .nr B D m))
    (payoff:0<=ufS .nr k l s a d j z p b y P R v T
     ((Tag.route .nr).cap ((B-2097152)/2+2*T) m R) (Tag.limit .nr B D m))
    (bonus:0<=ufP .nr flag k l s a d j z p b y P R v T
     V (Tag.limit .nr B D m) (cap63 .nr flag B D))
    (bonus64:0<=ufT .nr flag active k l s a d j z p b y P R v T
     V (Tag.limit .nr B D m) (cap63 .nr flag B D) E)
    (bonus65:0<=ufK .nr flag active k l s a d j z p b y P R v T
     V (Tag.limit .nr B D m) (cap63 .nr flag B D) E)
    (bonus66:0<=ufb .nr flag active k l s a d j z p b y P R v T
     V (Tag.limit .nr B D m) (cap63 .nr flag B D) E)
    (bonus66b:0<=ufp .nr flag active k l s a d j z p b y P R v T
     V (Tag.limit .nr B D m) (cap63 .nr flag B D) E)
    (bonus67:0<=ufH .nr flag false k l s a d j z p b y P R v T
     V (Tag.limit .nr B D m) (cap63 .nr flag B D) ((B-2097152-4*T)/4))
    (bonus68:0<=ufQ .nr flag false pure k l s a d j z p b y P R v T
     V (Tag.limit .nr B D m) (cap63 .nr flag B D) ((B-2097152-4*T)/4))
    (bonus69:0<=ufi .nr flag false pure fine even k l s a d j z p b y P R v T
     V (Tag.limit .nr B D m) (cap63 .nr flag B D) ((B-2097152-4*T)/4) E (2*u))
    (ufk:0<=ufL .nr flag false pure fine even k l s a d j z p b y P R v T
     V (Tag.limit .nr B D m) (cap63 .nr flag B D) ((B-2097152-4*T)/4) E (2*u))
    (uc2:∀ alt,0<=ufY .nr flag active false pure fine even alt deeper top tier k l s a d j z p b y P R v T V (Tag.limit .nr B D m) (cap63 .nr flag B D) ((B-2097152-4*T)/4) E (2*u))
    (wide:∀ n,wep n .nr flag active false pure fine even deeper top tier->0<=ufq n k l s a d j z p b y P R v T V (Tag.limit .nr B D m) (cap63 .nr flag B D) ((B-2097152-4*T)/4) E (u+bd))
    (bonus67b:0<=ufh .nr flag active k l s a d j z p b y P R v T
     V (Tag.limit .nr B D m) (cap63 .nr flag B D) E)
    (vc:V<=(Tag.route .nr).cap ((B-2097152)/2+2*T) m R)
    (strong:Tag.nr=.pb->2*V<=4*T+max (k+4*v-2*o-2*R) (2*m))
    (zero:Tag.zero .nr=true->m=u-y) (cap:4*(m+y)<=a+h-2*j) (tr:R=T+524288) (de:2*D=e-2*o) (loss:l=1048576+o-e) (den:fo=d+2*bd):(0<=-2097152+32*p+(-2)*o+(-2)*R+2*j+4*y+2*d+2*P+(-32)*v+(-10)*s+(-2)*z+(-8)*b+3*a+h+8*(k+4*v)+2*e/\0<=-4194304+72*p+(-4)*o+(-4)*R+2*j+4*y+8*d+8*P+(-28)*v+(-16)*s+(-4)*z+(-28)*b+5*a+h+12*(k+4*v)+4*e/\0<=-4194304+40*p+4*R+B+(-48)*v+(-8)*s+(-4)*z+4*a+12*(k+4*v)):=by
 have low:=uc2 false
 have high:=uc2 true
 clear uc2 wide
 simp only[slit72,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,cap63,
  ite_false,ite_true,Tag.zero,Tag.route,Tag.limit,ufS,ue7,grade,ufq,Route.cap,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at *
 omega
set_option maxHeartbeats 16000000 in
theorem pay74 (c:Tag) (flag active flat pure fine even deeper top:Bool) (tier:wdb) (k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ)
    (first:0<=grade c k l s a d j z p b y P R v T
     (c.route.cap ((B-2097152)/2+2*T) m R) (slit72 c (c.limit B D m) (a+2*R-(k+4*v)/2) (m+R-D)))
    (snd:0<=ue7 c k l s a d j z p b y P R v T
     (c.route.cap ((B-2097152)/2+2*T) m R) (c.limit B D m))
    (payoff:0<=ufS c k l s a d j z p b y P R v T
     (c.route.cap ((B-2097152)/2+2*T) m R) (c.limit B D m))
    (bonus:0<=ufP c flag k l s a d j z p b y P R v T
     V (c.limit B D m) (cap63 c flag B D))
    (bonus64:0<=ufT c flag active k l s a d j z p b y P R v T
     V (c.limit B D m) (cap63 c flag B D) E)
    (bonus65:0<=ufK c flag active k l s a d j z p b y P R v T
     V (c.limit B D m) (cap63 c flag B D) E)
    (bonus66:0<=ufb c flag active k l s a d j z p b y P R v T
     V (c.limit B D m) (cap63 c flag B D) E)
    (bonus66b:0<=ufp c flag active k l s a d j z p b y P R v T
     V (c.limit B D m) (cap63 c flag B D) E)
    (bonus67:0<=ufH c flag flat k l s a d j z p b y P R v T
     V (c.limit B D m) (cap63 c flag B D) ((B-2097152-4*T)/4))
    (bonus68:0<=ufQ c flag flat pure k l s a d j z p b y P R v T
     V (c.limit B D m) (cap63 c flag B D) ((B-2097152-4*T)/4))
    (bonus69:0<=ufi c flag flat pure fine even k l s a d j z p b y P R v T
     V (c.limit B D m) (cap63 c flag B D) ((B-2097152-4*T)/4) E (2*u))
    (ufk:0<=ufL c flag flat pure fine even k l s a d j z p b y P R v T
     V (c.limit B D m) (cap63 c flag B D) ((B-2097152-4*T)/4) E (2*u))
    (uc2:∀ alt,0<=ufY c flag active flat pure fine even alt deeper top tier k l s a d j z p b y P R v T V (c.limit B D m) (cap63 c flag B D) ((B-2097152-4*T)/4) E (2*u))
    (wide:∀ n,wep n c flag active flat pure fine even deeper top tier->0<=ufq n k l s a d j z p b y P R v T V (c.limit B D m) (cap63 c flag B D) ((B-2097152-4*T)/4) E (u+bd))
    (bonus67b:0<=ufh c flag active k l s a d j z p b y P R v T
     V (c.limit B D m) (cap63 c flag B D) E)
    (vc:V<=c.route.cap ((B-2097152)/2+2*T) m R)
    (strong:c=.pb->2*V<=4*T+max (k+4*v-2*o-2*R) (2*m))
    (zero:c.zero=true->m=u-y) (cap:4*(m+y)<=a+h-2*j) (tr:R=T+524288) (de:2*D=e-2*o) (loss:l=1048576+o-e) (den:fo=d+2*bd):
    (c.zero=true->urg c.route k l s a d j z p b y R v B u e o)/\
    (c.zero=false->Xol k l s a d j z p b y R v B h P E u e o fo):=by
 cases c
 all_goals simp only [Tag.zero,Tag.route,Bool.true_eq_false,Bool.false_eq_true,urg,Xol,false_implies,true_implies,and_true,true_and]
 case pa =>
  cases flag
  ·have res:=uC9s first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 wide bonus67b vc strong zero cap tr de loss den
   exact (Or.inl res)
  ·rcases uC9t first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 wide bonus67b vc strong zero cap tr de loss den with res|res
   ·exact (Or.inr (Or.inl res))
   ·exact (Or.inr (Or.inr (Or.inl res)))
 case pb =>
  rcases uC9u first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 wide bonus67b vc strong zero cap tr de loss den with res|res
  ·exact (Or.inr (Or.inr (Or.inr (Or.inl res))))
  ·exact (Or.inr (Or.inr (Or.inr (Or.inr res))))
 case qa =>
  cases flat
  ·rcases uC9v first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 wide bonus67b vc strong zero cap tr de loss den with res|res|res|res
   ·exact (Or.inl res)
   ·exact (Or.inr (Or.inl res))
   ·exact (Or.inr (Or.inr (Or.inl res)))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inl res))))
  ·rcases uC9w first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 wide bonus67b vc strong zero cap tr de loss den with res|res|res|res
   ·exact (Or.inl res)
   ·exact (Or.inr (Or.inl res))
   ·exact (Or.inr (Or.inr (Or.inl res)))
   ·exact (Or.inr (Or.inr (Or.inr (Or.inl res))))
 case qb =>
  have res:=uC9x first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 wide bonus67b vc strong zero cap tr de loss den
  exact (Or.inr (Or.inr (Or.inr (Or.inr res))))
 case lg =>
  have res:=uC9T first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 wide bonus67b vc strong zero cap tr de loss den
  exact res
 case ea =>
  have res:=uC9P first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 wide bonus67b vc strong zero cap tr de loss den
  exact (Or.inl res)
 case eb =>
  have res:=uC9Q first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 wide bonus67b vc strong zero cap tr de loss den
  exact (Or.inr res)
 case tilt =>
  have res:=uC92 first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 wide bonus67b vc strong zero cap tr de loss den
  exact res
 case ha =>
  cases flag
  ·have res:=uC9z first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 wide bonus67b vc strong zero cap tr de loss den
   exact (Or.inr (Or.inl res))
  ·have res:=uC9y first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 wide bonus67b vc strong zero cap tr de loss den
   exact (Or.inl res)
 case hb =>
  have res:=uC90 first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 wide bonus67b vc strong zero cap tr de loss den
  exact (Or.inr (Or.inr res))
 case four =>
  cases flag
  ·have res:=uC9S first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 wide bonus67b vc strong zero cap tr de loss den
   exact (Or.inr (Or.inr res))
  ·rcases uC9R first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 wide bonus67b vc strong zero cap tr de loss den with res|res
   ·exact (Or.inl res)
   ·exact (Or.inr (Or.inl res))
 case eight =>
  cases active
  ·have res:=uC9M first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 wide bonus67b vc strong zero cap tr de loss den
   exact (Or.inl res)
  ·cases flag
   ·have res:=uC9N first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 wide bonus67b vc strong zero cap tr de loss den
    exact (Or.inr (Or.inl res))
   ·have res:=uC9O first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 wide bonus67b vc strong zero cap tr de loss den
    exact (Or.inr (Or.inr res))
 case np =>
  have res:=uC9V first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 wide bonus67b vc strong zero cap tr de loss den
  exact (Or.inl res)
 case nq =>
  cases flat
  ·have res:=uC9W first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 wide bonus67b vc strong zero cap tr de loss den
   exact (Or.inr (Or.inl res))
  ·cases pure
   ·cases even
    ·have res:=uC9f first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 wide bonus67b vc strong zero cap tr de loss den
     exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl res)))))))))))))))
    ·have res:=uC9e first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 wide bonus67b vc strong zero cap tr de loss den
     exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl res))))))))))))))
   ·cases fine
    ·cases even
     ·have res:=uC9b first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 wide bonus67b vc strong zero cap tr de loss den
      exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl res))))))))))
     ·cases tier
      ·have res:=uC9c first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 wide bonus67b vc strong zero cap tr de loss den
       exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl res))))))))))))
      ·have res:=uC9d first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 wide bonus67b vc strong zero cap tr de loss den
       exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl res)))))))))))))
      ·have res:=uBCF (by trivial) first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 wide bonus67b vc strong zero cap tr de loss den
       exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl res)))))))))))
      ·have res:=uBCF (by trivial) first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 wide bonus67b vc strong zero cap tr de loss den
       exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl res)))))))))))
    ·cases even
     ·have res:=uC9X first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 wide bonus67b vc strong zero cap tr de loss den
      exact (Or.inr (Or.inr (Or.inl res)))
     ·cases deeper
      ·cases tier
       ·have res:=uC9a first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 wide bonus67b vc strong zero cap tr de loss den
        exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl res)))))))))
       ·have res:=uAke (by trivial) first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 wide bonus67b vc strong zero cap tr de loss den
        exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl res))))))))
       ·have res:=uAke (by trivial) first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 wide bonus67b vc strong zero cap tr de loss den
        exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl res))))))))
       ·have res:=uAke (by trivial) first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 wide bonus67b vc strong zero cap tr de loss den
        exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl res))))))))
      ·cases top
       ·cases tier
        ·have res:=uC9Y first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 wide bonus67b vc strong zero cap tr de loss den
         exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl res)))))
        ·have res:=uAkc (by trivial) first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 wide bonus67b vc strong zero cap tr de loss den
         exact (Or.inr (Or.inr (Or.inr (Or.inl res))))
        ·have res:=uAkc (by trivial) first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 wide bonus67b vc strong zero cap tr de loss den
         exact (Or.inr (Or.inr (Or.inr (Or.inl res))))
        ·have res:=uAkc (by trivial) first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 wide bonus67b vc strong zero cap tr de loss den
         exact (Or.inr (Or.inr (Or.inr (Or.inl res))))
       ·cases tier
        ·have res:=uC9Z first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 wide bonus67b vc strong zero cap tr de loss den
         exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl res)))))))
        ·have res:=uAkd (by trivial) first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 wide bonus67b vc strong zero cap tr de loss den
         exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl res))))))
        ·have res:=uAkd (by trivial) first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 wide bonus67b vc strong zero cap tr de loss den
         exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl res))))))
        ·have res:=uAkd (by trivial) first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 wide bonus67b vc strong zero cap tr de loss den
         exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl res))))))
 case nr =>
  cases flat
  ·have res:=uC9q first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 wide bonus67b vc strong zero cap tr de loss den
   exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl res))))))))))))))))))))))))))
  ·cases pure
   ·have res:=uC9p first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 wide bonus67b vc strong zero cap tr de loss den
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl res)))))))))))))))))))))))))
   ·cases fine
    ·cases even
     ·have res:=uC9n first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 wide bonus67b vc strong zero cap tr de loss den
      exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl res)))))))))))))))))))))))
     ·cases tier
      ·have res:=uC9o first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 wide bonus67b vc strong zero cap tr de loss den
       exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl res))))))))))))))))))))))))
      ·have res:=uAkf (by trivial) first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 wide bonus67b vc strong zero cap tr de loss den
       exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl res))))))))))))))))))))))
      ·have res:=uAkf (by trivial) first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 wide bonus67b vc strong zero cap tr de loss den
       exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl res))))))))))))))))))))))
      ·have res:=uAkf (by trivial) first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 wide bonus67b vc strong zero cap tr de loss den
       exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl res))))))))))))))))))))))
    ·cases even
     ·have res:=uC9g first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 wide bonus67b vc strong zero cap tr de loss den
      exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl res))))))))))))))))
     ·cases deeper
      ·have res:=uC9h first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 wide bonus67b vc strong zero cap tr de loss den
       exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl res)))))))))))))))))
      ·cases top
       ·cases tier
        ·have res:=uC9j first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 wide bonus67b vc strong zero cap tr de loss den
         exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl res))))))))))))))))))
        ·have res:=uC9i first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 wide bonus67b vc strong zero cap tr de loss den
         exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl res))))))))))))))))))
        ·have res:=uC9k first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 wide bonus67b vc strong zero cap tr de loss den
         exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl res)))))))))))))))))))
        ·have res:=uC9l first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 wide bonus67b vc strong zero cap tr de loss den
         exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl res))))))))))))))))))))
       ·have res:=uC9m first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 wide bonus67b vc strong zero cap tr de loss den
        exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl res)))))))))))))))))))))
 case ns =>
  have res:=uC9r first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 wide bonus67b vc strong zero cap tr de loss den
  exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr res))))))))))))))))))))))))))
set_option maxHeartbeats 1800000
local notation "K" =>BinaryIRSProfile.Field
local notation "L" =>AlgebraicClosure K
local notation "E" =>FractionRing K[X]
local notation "G" =>FractionRing L[X]
local notation "jK" =>(algebraMap K L)
local notation "ext" =>(extend jK)
attribute [local irreducible] Ndom
private theorem nz62 (p:K[X]) (pn:p≠0):planeMap p≠0:=
  fun z=>pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
private noncomputable def uob (u:G):Finset L:=
  (ratModel u).num.roots.toFinset∪(ratModel u).denom.roots.toFinset
private theorem u3G (u:E) (un:u≠0) (s:Finset L) (h:uob (ext u)⊆s):
    (∑ x∈s,ord x (ext u))=spatialDegree u:=by
  rw[ujp _ _ (Finset.subset_union_left.trans h) (Finset.subset_union_right.trans h)]
  exact uec jK u un
theorem uBgL {D:ubN} {s:ubh D}
    {p q:K[X]} {R T:E} (A:NativeAlphaData s p q R T)
    (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0) (r:K[X])
    (p2:p^2=(D.gj 2*D.gj 0).derivative)
    (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
    (Rn:R≠0) (Tn:T≠0) (Φn:A.secondPhi B≠0)
    (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
     (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
    (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<527182)
    (cap: ∀ i,D.k i<=3)
    (primitive: ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0\/
     D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
    {c:Tag} {v w:G} (j:Pass A r c v w):
    let k:=spatialDegree (udG p q r)-4*(D.n3:ℤ)
    let l:= -spatialDegree (ud5 s q r)
    let pole:ℤ:=A.secondPhiPoleDegree B
    let i:ℤ:=(D.n0+D.n1:ℕ)
    let a:ℤ:=(D.gj 2).natDegree
    let d:=spatialDegree B.next
    let o:=spatialDegree A.layer.next
    let b:ℤ:=D.n1
    let z:ℤ:=(uby.denominator (D.gj 2)).natDegree
    let y:ℤ:=A.layer.den.natDegree
    0<=ufS c k l pole a d o z i b y (spatialDegree A.P) (spatialDegree R) D.n3 (spatialDegree T)
     (c.route.cap ((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T) (height A) (spatialDegree R))
     (c.limit (NativeAlphaData.bound4 D s) (distance A) (height A)):=by
  let k:=udG p q r
  let u:=ud5 s q r
  let a:=planeMap (D.gj 2)
  let Φ:=ext (A.secondPhi B)
  let pΦ:=(ratModel Φ).denom.roots.toFinset
  let S₁:=uob (ext k)∪uob (ext u)
  let S₂:=uob (ext B.next)∪(uob (ext A.P)∪uob (ext a))
  let lead:=((D.gj 2).map jK).roots.toFinset
  let S₃:=(pΦ∪uil D)∪((ui8 D∪lead)∪uob (ext A.layer.next))
  let den:=planeMap A.layer.den
  let S₄:=uob (ext den)∪(uob v∪((uob (ext R)∪uob (ext T))∪uob w))
  let set:=(S₁∪S₂)∪(S₃∪S₄)
  have ck:uob (ext k)⊆set:=
   Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left)
  have cu:uob (ext u)⊆set:=
   Finset.subset_union_right.trans (Finset.subset_union_left.trans Finset.subset_union_left)
  have cf:uob (ext B.next)⊆set:=
   Finset.subset_union_left.trans (Finset.subset_union_right.trans Finset.subset_union_left)
  have cp:uob (ext A.P)⊆set:=Finset.subset_union_left.trans
   (Finset.subset_union_right.trans (Finset.subset_union_right.trans Finset.subset_union_left))
  have ca:uob (ext a)⊆set:=Finset.subset_union_right.trans
   (Finset.subset_union_right.trans (Finset.subset_union_right.trans Finset.subset_union_left))
  have c₃:S₃⊆set:=Finset.subset_union_left.trans Finset.subset_union_right;have c₄:S₄⊆set:=Finset.subset_union_right.trans Finset.subset_union_right;have cd:uob (ext den)⊆set:=Finset.subset_union_left.trans c₄;have cv:uob v⊆set:=Finset.subset_union_left.trans (Finset.subset_union_right.trans c₄)
  have crt:uob (ext R)∪uob (ext T)⊆set:=
   Finset.subset_union_left.trans (Finset.subset_union_right.trans (Finset.subset_union_right.trans c₄))
  have cw:uob w⊆set:=
   Finset.subset_union_right.trans (Finset.subset_union_right.trans (Finset.subset_union_right.trans c₄))
  have cr:uob (ext R)⊆set:=Finset.subset_union_left.trans crt;have tsT:=u3G T Tn set (Finset.subset_union_right.trans crt);have rs:=u3G R Rn set cr;have ct:pΦ⊆set:=Finset.subset_union_left.trans (Finset.subset_union_left.trans c₃)
  have cc:uil D⊆set:=Finset.subset_union_right.trans (Finset.subset_union_left.trans c₃);have co:ui8 D∪lead⊆set:=Finset.subset_union_left.trans (Finset.subset_union_right.trans c₃);have cl:uob (ext A.layer.next)⊆set:=Finset.subset_union_right.trans (Finset.subset_union_right.trans c₃);have ks:=u3G k (ukF s p q r p2 q2 r2) set ck
  have us:=u3G u (ukT s p0 q r q2 r2) set cu;have fs:=u3G B.next B.next_ne set cf;have ts:=uxK Φ set ct;have three:=uo9 D cap set cc
  have slots:=umP D set;have asum:=u3G a (nz62 _ D.ucc) set ca
  have asum':(∑ x∈set,ord x (ext a))=((D.gj 2).natDegree:ℤ):=by
   dsimp only[a] at asum
   rw[spatialDegree_algebraMap] at asum
   exact asum
  let z:ℤ:=(uby.denominator (D.gj 2)).natDegree
  let odd (x:L):=ord x (ext a)%2
  have osum:(∑ x∈set,odd x)=z:=by
   have h:=unq jK (D.gj 2) D.ucc set
    (Finset.subset_union_right.trans co)
   unfold z
   rw[h,Nat.cast_sum]
   apply Finset.sum_congr rfl
   intro x _
   dsimp only[odd,a]
   rw[ucj];omega
  let b:=uem D
  have bs:(∑ x∈set,b x)=(D.n1:ℤ):=urE D set (Finset.subset_union_left.trans co);have ls:=u3G A.layer.next A.layer.next_ne _ cl
  let pole (x:L):=((-ord x Φ).toNat:ℤ)
  have zs:(∑ x∈set,pole x)=((A.secondPhiPoleDegree B):ℤ):=by
   dsimp only[pole]
   rw[<- Nat.cast_sum,ts]
   rfl
  have pn (x:L):pole x=max 0 (-ord x Φ):=by dsimp only[pole];omega
  let val (x:L):=ord x (ext k)-4*udQ D x
  have vs:(∑ x∈set,val x)=spatialDegree k-4*(D.n3:ℤ):=by
   dsimp only[val]
   rw[Finset.sum_sub_distrib,<- Finset.mul_sum,ks,three]
  have ds:(∑ x∈set,ord x (ext den))=(A.layer.den.natDegree:ℤ):=by
   have h:=u3G den (nz62 _ A.layer.den_ne) set cd
   dsimp only[den] at h
   rwa [spatialDegree_algebraMap] at h
  have dv:(∑ x∈set,ord x v)=spatialDegree v:=
   ujp v set (Finset.subset_union_left.trans cv) (Finset.subset_union_right.trans cv)
  have dw:(∑ x∈set,ord x w)=spatialDegree w:=
   ujp w set (Finset.subset_union_left.trans cw) (Finset.subset_union_right.trans cw)
  have ps:(∑ x∈set,ord x (ext A.P))=spatialDegree A.P:=by
   by_cases h:A.P=0
   ·rw[ujp _ _ (Finset.subset_union_left.trans cp) (Finset.subset_union_right.trans cp),
      h,map_zero]
    simp[spatialDegree]
   exact u3G A.P h set cp
  have row (x:L) (_:x∈set):
    0<=ufS c (val x) (-ord x (ext u)) (pole x) (ord x (ext a)) (ord x (ext B.next))
     (ord x (ext A.layer.next)) (odd x) (ucY D x) (b x) (ord x (ext den))
     (ord x (ext A.P)) (ord x (ext R)) (udQ D x) (ord x (ext T)) (ord x v) (ord x w):=by
   obtain ⟨e,m,π₀,rw₀⟩:=site A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap primitive x j
   rw[pn]
   exact Xk7 rw₀ (prior A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap primitive x j)
  have cost:=Finset.sum_nonneg row;have form:=uCMO c set val (fun x=> -ord x (ext u)) pole (fun x=>ord x (ext a))
     (fun x=>ord x (ext B.next)) (fun x=>ord x (ext A.layer.next)) odd (ucY D) b
     (fun x=>ord x (ext den)) (fun x=>ord x (ext A.P)) (fun x=>ord x (ext R)) (udQ D)
     (fun x=>ord x (ext T)) (fun x=>ord x v) (fun x=>ord x w)
  rw[form,vs,Finset.sum_neg_distrib,us,zs,asum',fs,ls,osum,bs,ds,ps,rs,three,tsT,dv,dw] at cost
  exact uCMN _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cost slots j.vc j.lc
end
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
namespace ProximityPrize.SubmissionBinaryLower.ubQ.NativeAlphaData
open Polynomial ubl ubY ucB ucP
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 850000
local notation "K" =>BinaryIRSProfile.Field
local notation "E" =>FractionRing K[X]
variable {D:ubN} {s:ubh D} {p q:K[X]} {R T:E}
private theorem VWz (v:K[X]) (vn:v≠0):planeMap v≠0:=
 fun z=>vn ((IsFractionRing.injective K[X] E) (by simpa using z))
theorem uDcq (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (bn:D.gj 1≠0) (hp:A.P=0):
  ((D.gj 2).natDegree:ℤ)+((D.gj 1).natDegree-2097152:ℤ)=
   3*spatialDegree A.layer.next-2*spatialDegree B.next:=by
 obtain ⟨k,kn,_,_,_,hy,_⟩:=A.u1t B hp
 have mn:Ndom≠0:=by
  intro z;have h:=udu;rw[z,natDegree_zero] at h;omega
 have yn:planeMap A.Y≠0:=
  VWz _ (uic (c:=C A.eta) A.layer.coprime).ne_zero
 have fn:udN D=A.layer.next^2*planeMap A.Y:=A.layer.factor
 have degree:=congrArg spatialDegree fn
 unfold udN at degree
 rw[ufz (VWz _ (mul_ne_zero D.ucc bn)) (VWz _ mn),
   uc8 (pow_ne_zero 2 A.layer.next_ne) yn,udA A.layer.next_ne,
   spatialDegree_algebraMap,natDegree_mul D.ucc bn,spatialDegree_algebraMap,udu] at degree
 have snd:=B.factor
 rw[hy,map_mul,map_pow] at snd
 have sec:=congrArg spatialDegree snd
 have cn:=VWz _ (C_ne_zero.mpr kn)
 rw[uc8 (pow_ne_zero 2 B.next_ne) (mul_ne_zero (pow_ne_zero 4 cn) yn),
  uc8 (pow_ne_zero 4 cn) yn,udA B.next_ne,
  udA cn,spatialDegree_algebraMap,natDegree_C] at sec
 omega
end ProximityPrize.SubmissionBinaryLower.ubQ.NativeAlphaData
namespace ProximityPrize.SubmissionBinaryLower.ubQ
section
open Polynomial ubl ubY ucB ucP
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
section
set_option maxHeartbeats 1950000
set_option maxRecDepth 6200
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "E" =>FractionRing K[X]
attribute [local irreducible] Ndom
private theorem nz (p:K[X]) (pn:p≠0):planeMap p≠0:=
 fun z=>pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
theorem uCZy {D:ubN}
  (s:ubh D) (p0:s.P0≠0)
  (p q r:K[X]) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (On:rationalOdd (udN D)≠0)
  (R T:E) (Tn:T≠0) (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (Φn:A.secondPhi B≠0)
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<527182)
  (gateI:1000*((D.W_F:ℤ)-5242874)+1360*((D.n0+D.n1:ℕ):ℤ)<333107001+1053*(D.n3:ℤ))
  (u1B:1000*((D.W_F:ℤ)-5242874)+1300*(2*(D.n0:ℤ)+(D.n1:ℤ))<=317720000+1197*(D.n3:ℤ))
  (a4:1000000*((D.W_F:ℤ)-5242874)+2294668*(D.n0:ℤ)+1147192*(D.n1:ℤ)-1103801*(D.n3:ℤ)-96674*((uby.denominator (D.gj 2)).natDegree:ℤ)<286580000000)
  (eft:1000000*((D.W_F:ℤ)-5242874)+1978040*(D.n0:ℤ)+988800*(D.n1:ℤ)-987960*(D.n3:ℤ)-163660*((uby.denominator (D.gj 2)).natDegree:ℤ)<273291000000)
  (qat:1000000*((D.W_F:ℤ)-5242874)+2231880*(D.n0:ℤ)+1115773*(D.n1:ℤ)-1113741*(D.n3:ℤ)-115585*((uby.denominator (D.gj 2)).natDegree:ℤ)<282503000000)
  (h26:((ucu.nativeExceptional D:ℤ)+3*(D.n3:ℤ)<=282503/\1788184254<((D.W_F:ℤ)-5242874)+3288*((uby.denominator (D.gj 2)).natDegree:ℤ)+2770*((D.n0:ℤ)+(D.n1:ℤ))+66*(D.n3:ℤ)+2770*(ucu.nativeExceptional D:ℤ))\/1000000*((D.W_F:ℤ)-5242874)+2438450*(D.n0:ℤ)+1219161*(D.n1:ℤ)-1153087*(D.n3:ℤ)-81240*((uby.denominator (D.gj 2)).natDegree:ℤ)<293214000000)
  (pcH182:(0<=-1242171021+((D.W_F:ℤ)-5242874)+530*(D.n3:ℤ)+1576*(ucu.nativeExceptional D:ℤ)+2510*((uby.denominator (D.gj 2)).natDegree:ℤ)+2238*(D.n0:ℤ)+2238*(D.n1:ℤ)\/0<=287850341906059+(-1000000000)*((D.W_F:ℤ)-5242874)+1097861693*(D.n3:ℤ)+(-19751674)*(ucu.nativeExceptional D:ℤ)+91522917*((uby.denominator (D.gj 2)).natDegree:ℤ)+(-2312719386)*(D.n0:ℤ)+(-1156215107)*(D.n1:ℤ)))
  (pcH205:(0<=-1301961095+((D.W_F:ℤ)-5242874)+504*(D.n3:ℤ)+1674*(ucu.nativeExceptional D:ℤ)+2622*((uby.denominator (D.gj 2)).natDegree:ℤ)+2330*(D.n0:ℤ)+2330*(D.n1:ℤ)\/0<=288069685107353+(-1000000000)*((D.W_F:ℤ)-5242874)+1101088056*(D.n3:ℤ)+(-19823068)*(ucu.nativeExceptional D:ℤ)+90825385*((uby.denominator (D.gj 2)).natDegree:ℤ)+(-2320632483)*(D.n0:ℤ)+(-1160179016)*(D.n1:ℤ)))
  (eighthPrice:1000000*((D.W_F:ℤ)-5242874)+1924341*(D.n0:ℤ)+961526*(D.n1:ℤ)-961668*(D.n3:ℤ)-592*(ucu.nativeExceptional D:ℤ)-171022*((uby.denominator (D.gj 2)).natDegree:ℤ)<271704287956)
  (eighthEF:1000000*((D.W_F:ℤ)-5242874)+1980449*(D.n0:ℤ)+989979*(D.n1:ℤ)-989228*(D.n3:ℤ)+11*(ucu.nativeExceptional D:ℤ)-163876*((uby.denominator (D.gj 2)).natDegree:ℤ)<273102710215)
  (nqFourPrice:1000000*((D.W_F:ℤ)-5242874)+2282276*(D.n0:ℤ)+1140995*(D.n1:ℤ)-1098913*(D.n3:ℤ)-99221*((uby.denominator (D.gj 2)).natDegree:ℤ)+95*(ucu.nativeExceptional D:ℤ)<285456547041)
  (nqNonflatPrice:(0<=282527535786-1000000*((D.W_F:ℤ)-5242874)+1112974*(D.n3:ℤ)+110522*((uby.denominator (D.gj 2)).natDegree:ℤ)-2228049*(D.n0:ℤ)-1113873*(D.n1:ℤ)-92*(ucu.nativeExceptional D:ℤ)\/0<=-1304854195+2796*((uby.denominator (D.gj 2)).natDegree:ℤ)+2400*((D.n0:ℤ)+(D.n1:ℤ))-414*(D.n3:ℤ)+2398*(ucu.nativeExceptional D:ℤ)\/0<=-1304854196+2795*((uby.denominator (D.gj 2)).natDegree:ℤ)+((D.W_F:ℤ)-5242874)+2400*((D.n0:ℤ)+(D.n1:ℤ))-414*(D.n3:ℤ)+2398*(ucu.nativeExceptional D:ℤ)))
  (haRootPrice:1000000*((D.W_F:ℤ)-5242874)+2062239*(D.n0:ℤ)+1030870*(D.n1:ℤ)-1026443*(D.n3:ℤ)+42*(ucu.nativeExceptional D:ℤ)-145541*((uby.denominator (D.gj 2)).natDegree:ℤ)<275715029302)
  (pcH212:0<=288774609890+(-1000000)*((D.W_F:ℤ)-5242874)+1087569*(D.n3:ℤ)+89769*((uby.denominator (D.gj 2)).natDegree:ℤ)+(-2308008)*(D.n0:ℤ)+(-1153875)*(D.n1:ℤ))
  (cap: ∀ i,D.k i<=3)
  (primitive: ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0\/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0):
 298123*1000000<=1000000*((D.W_F:ℤ)-5242874)+2436490*(D.n0:ℤ)+1218181*(D.n1:ℤ)-
   1087331*(D.n3:ℤ)-67688*((uby.denominator (D.gj 2)).natDegree:ℤ)\/
 300586*1000000<=1000000*((D.W_F:ℤ)-5242874)+2490636*(D.n0:ℤ)+1245221*(D.n1:ℤ)-
   1108016*(D.n3:ℤ)-63613*((uby.denominator (D.gj 2)).natDegree:ℤ)\/
 279312*1000000<=1000000*((D.W_F:ℤ)-5242874)+2157363*(D.n0:ℤ)+1078506*(D.n1:ℤ)-
   1072975*(D.n3:ℤ)-131578*((uby.denominator (D.gj 2)).natDegree:ℤ)+63*(ucu.nativeExceptional D:ℤ)\/
 282908*1000000<=1000000*((D.W_F:ℤ)-5242874)+2244772*(D.n0:ℤ)+1122289*(D.n1:ℤ)-
   1101832*(D.n3:ℤ)-109671*((uby.denominator (D.gj 2)).natDegree:ℤ)+128*(ucu.nativeExceptional D:ℤ)\/
 283911*1000000<=1000000*((D.W_F:ℤ)-5242874)+2280921*(D.n0:ℤ)+1140374*(D.n1:ℤ)-
   1126357*(D.n3:ℤ)-109203*((uby.denominator (D.gj 2)).natDegree:ℤ)+126*(ucu.nativeExceptional D:ℤ)\/
 284085*1000000<=1000000*((D.W_F:ℤ)-5242874)+2284487*(D.n0:ℤ)+1142110*(D.n1:ℤ)-
   1125920*(D.n3:ℤ)-108072*((uby.denominator (D.gj 2)).natDegree:ℤ)+117*(ucu.nativeExceptional D:ℤ)\/
 286085*1000000<=1000000*((D.W_F:ℤ)-5242874)+2316888*(D.n0:ℤ)+1158323*(D.n1:ℤ)-
   1124016*(D.n3:ℤ)-98910*((uby.denominator (D.gj 2)).natDegree:ℤ)+129*(ucu.nativeExceptional D:ℤ)\/
 295336*1000000<=1000000*((D.W_F:ℤ)-5242874)+2460846*(D.n0:ℤ)+1230349*(D.n1:ℤ)-
   1146553*(D.n3:ℤ)-75293*((uby.denominator (D.gj 2)).natDegree:ℤ)+144*(ucu.nativeExceptional D:ℤ)\/
 284151*1000000<=1000000*((D.W_F:ℤ)-5242874)+2276421*(D.n0:ℤ)+1138094*(D.n1:ℤ)-
   1113172*(D.n3:ℤ)-105408*((uby.denominator (D.gj 2)).natDegree:ℤ)+125*(ucu.nativeExceptional D:ℤ)\/
 296831*1000000<=1000000*((D.W_F:ℤ)-5242874)+2478426*(D.n0:ℤ)+1239127*(D.n1:ℤ)-
   1147673*(D.n3:ℤ)-72576*((uby.denominator (D.gj 2)).natDegree:ℤ)+22780*(ucu.nativeExceptional D:ℤ)\/
 294648*1000000<=1000000*((D.W_F:ℤ)-5242874)+2434298*(D.n0:ℤ)+1217079*(D.n1:ℤ)-
   1122903*(D.n3:ℤ)-74742*((uby.denominator (D.gj 2)).natDegree:ℤ)+31034*(ucu.nativeExceptional D:ℤ)\/
 278562*1000000<=1000000*((D.W_F:ℤ)-5242874)+2137647*(D.n0:ℤ)+1068663*(D.n1:ℤ)-
   1070781*(D.n3:ℤ)-129025*((uby.denominator (D.gj 2)).natDegree:ℤ)+104*(ucu.nativeExceptional D:ℤ)\/
 300679*1000000<=1000000*((D.W_F:ℤ)-5242874)+2521551*(D.n0:ℤ)+1260696*(D.n1:ℤ)-
   1162101*(D.n3:ℤ)-67279*((uby.denominator (D.gj 2)).natDegree:ℤ)+146*(ucu.nativeExceptional D:ℤ)\/
 293082*1000000<=1000000*((D.W_F:ℤ)-5242874)+2409906*(D.n0:ℤ)+1204858*(D.n1:ℤ)-
   1123419*(D.n3:ℤ)-78860*((uby.denominator (D.gj 2)).natDegree:ℤ)+147*(ucu.nativeExceptional D:ℤ)\/
 289755*1000000<=1000000*((D.W_F:ℤ)-5242874)+2355789*(D.n0:ℤ)+1177788*(D.n1:ℤ)-
   1116839*(D.n3:ℤ)-87874*((uby.denominator (D.gj 2)).natDegree:ℤ)+139*(ucu.nativeExceptional D:ℤ)\/
 290135*1000000<=1000000*((D.W_F:ℤ)-5242874)+2350477*(D.n0:ℤ)+1175133*(D.n1:ℤ)-
   1103560*(D.n3:ℤ)-85519*((uby.denominator (D.gj 2)).natDegree:ℤ)+146*(ucu.nativeExceptional D:ℤ)\/
 294870*1000000<=1000000*((D.W_F:ℤ)-5242874)+2446384*(D.n0:ℤ)+1223102*(D.n1:ℤ)-
   1143624*(D.n3:ℤ)-74742*((uby.denominator (D.gj 2)).natDegree:ℤ)+147*(ucu.nativeExceptional D:ℤ)\/
 288730*1000000<=1000000*((D.W_F:ℤ)-5242874)+2325379*(D.n0:ℤ)+1162566*(D.n1:ℤ)-
   1100485*(D.n3:ℤ)-89951*((uby.denominator (D.gj 2)).natDegree:ℤ)+135*(ucu.nativeExceptional D:ℤ)\/
 294169*1000000<=1000000*((D.W_F:ℤ)-5242874)+2418879*(D.n0:ℤ)+1209322*(D.n1:ℤ)-
   1118652*(D.n3:ℤ)-76475*((uby.denominator (D.gj 2)).natDegree:ℤ)+30003*(ucu.nativeExceptional D:ℤ)\/
 288268*1000000<=1000000*((D.W_F:ℤ)-5242874)+2336795*(D.n0:ℤ)+1168273*(D.n1:ℤ)-
   1114047*(D.n3:ℤ)-90374*((uby.denominator (D.gj 2)).natDegree:ℤ)+119*(ucu.nativeExceptional D:ℤ):=by
 let t:ℤ:=(D.W_F:ℤ)-5242874
 let l:ℤ:=(D.n0+D.n1:ℕ)
 let a:ℤ:=(D.gj 2).natDegree
 let h:ℤ:=((D.gj 1).natDegree:ℤ)-2097152
 let Kd:=udG p q r
 let k:=spatialDegree Kd
 let E₀:=planeMap q*ud5 s q r
 let e:=spatialDegree E₀
 let ε:=max 0 (spatialDegree (planeValue s)-wY)
 let φ:=spatialDegree (rationalOdd (udN D))
 let ρ:=spatialDegree R
 let d₁:=spatialDegree A.layer.next
 let dy:ℤ:=A.layer.den.natDegree
 let dz:ℤ:=max B.num.natDegree B.den.natDegree
 let d₂:=spatialDegree B.next
 let dp:=spatialDegree A.P
 let fo:=spatialDegree (rationalOdd A.layer.next)
 let pole:ℤ:=A.secondPhiPoleDegree B
 let z:ℤ:=(uby.denominator (D.gj 2)).natDegree
 have bn:D.gj 1≠0:=fun z=>p0 (uAVd s z)
 have w0:5242874<= D.W_F:=by
  have h:=D.hWF_lo
  change 5242875<= D.W_F+1 at h
  omega
 have w:(wY:ℤ)=1048575:=by decide
 have qdeg:=utm bn q qn q2 width On
 have uN:=ukT s p0 q r q2 r2
 have kN:Kd≠0:=ukF s p q r p2 q2 r2
 have EN:E₀≠0:=mul_ne_zero (nz _ qn) uN
 have phiCap:2*φ+ε+3<=2*t:=by
  have u:=u2V s 2 1 q qn q2
  change 2*(q.natDegree:ℤ)+ε<=2*(D.W_F:ℤ)+1-2*(2:ℤ)*wY-2*(1:ℤ)*wY-2*wY at u
  change (q.natDegree:ℤ)=1048576+φ at qdeg
  unfold t
  omega
 have kcap:k+ε+5<=2*t:=by
  have h:=u4z s kN p2 q2 r2
  change k+ε+5<=2*((D.W_F:ℤ)+1-5242875) at h
  unfold t
  omega
 have fdeg:φ=d₁+2*dy:=by
  have eq:=congrArg spatialDegree A.layer.odd_eq
  have dn:=nz _ A.layer.den_ne
  rw[uc8 A.layer.next_ne (pow_ne_zero _ dn),udA dn,spatialDegree_algebraMap] at eq
  exact eq
 have aCap:a<= t:=by
  have e:=D.uh3 2
  change (D.gj 2).natDegree<= D.W_F+1-5242875 at e
  unfold a t
  omega
 have hCap:h+2<= t:=by
  have e:=D.uh3 1
  change (D.gj 1).natDegree<= D.W_F+1-3145725 at e
  unfold h t
  omega
 have ⟨Rn,Rlo⟩:=uAii s p0 bn p q r qn p2 q2 r2 R T Tn norm cap gateI
 have Rlo':524288+4*(D.n3:ℤ)<=ρ+k+3*l:=Rlo
 have poleLower: -spatialDegree (A.secondPhi B)<= pole:=by
  let Φ:=extend (algebraMap K (AlgebraicClosure K)) (A.secondPhi B)
  rw[<-uec (algebraMap K (AlgebraicClosure K)) _ Φn]
  change -(((ratModel Φ).num.natDegree:ℤ)-(ratModel Φ).denom.natDegree)<=
   ((ratModel Φ).denom.natDegree:ℤ)
  have n0:0<=((ratModel Φ).num.natDegree:ℤ):=by positivity
  linarith only[n0]
 have poleBudget:2097152-NativeAlphaData.bound4 D s-4*dz<=4*pole:=by
  have h:=A.uDKh B Tn Φn norm
  change 2097152-NativeAlphaData.bound4 D s-4*dz<= -4*spatialDegree (A.secondPhi B) at h
  linarith only[h,poleLower]
 have wjj:4*dz+2*d₂<= d₁:=A.uDKe B
 have loss:(1048576+φ)-e= -spatialDegree (ud5 s q r):=by
  unfold e E₀
  rw[uc8 (nz _ qn) uN,spatialDegree_algebraMap,qdeg]
  ring
 have finite:=uCZg A B p0 bn qn r p2 q2 r2 Rn Tn Φn
  norm width cap primitive
 have polar:(e<=k\/e<=2*a+4*ρ)/\(2*a+4*ρ<= k\/2*a+4*ρ<= e):=by
  let b:=planeMap (C (Ndom.coeff 1))*(planeMap (D.gj 2))^2*R^4
  have cn':=nz _ (C_ne_zero.mpr ue4.2.1)
  have an:=nz _ D.ucc
  have rel:E₀=Kd+b:=utn s p q r p2 q2 r2 R T norm
  have bdeg:spatialDegree b=2*a+4*ρ:=by
   unfold b
   rw[uc8 (mul_ne_zero cn' (pow_ne_zero _ an)) (pow_ne_zero _ Rn),
    uc8 cn' (pow_ne_zero _ an),udA an,udA Rn,
    spatialDegree_algebraMap,spatialDegree_algebraMap,natDegree_C]
   push_cast
   simp only[a,ρ,zero_add]
  have hd:=ukm (rel ▸ EN)
  rw[<-rel,bdeg] at hd
  have bn':b≠0:=mul_ne_zero (mul_ne_zero cn' (pow_ne_zero 2 an)) (pow_ne_zero 4 Rn)
  have rev:b=E₀+Kd:=by
   rw[rel,add_comm Kd b,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have hr:=ukm (rev ▸ bn')
  rw[<-rev,bdeg] at hr
  exact ⟨le_max_iff.mp hd,(le_max_iff.mp hr).symm⟩
 have comp:=uAGp s q r qn uN qdeg (uAGm s r r2)
 have zCap:z<=a:=by
  obtain ⟨g,gn,_,fact⟩:=udk.u6m (D.gj 2) D.ucc
  have hdn:uby.denominator (D.gj 2)≠0:=
   fun h=>D.ucc (by simpa [h] using fact.symm)
  have hd:=congrArg Polynomial.natDegree fact
  rw[Polynomial.natDegree_mul gn hdn] at hd
  unfold z
  unfold a
  omega
 have qcap:2*φ+1<= a+h:=by
  have dep:(D.gj 2*D.gj 1).derivative≠0:=by rw[<-q2];exact pow_ne_zero _ qn
  have deg:=natDegree_derivative_lt (fun z=>dep (derivative_of_natDegree_zero z))
  rw[<-q2,natDegree_pow,natDegree_mul D.ucc bn] at deg
  change (q.natDegree:ℤ)=1048576+φ at qdeg
  unfold a h
  omega
 have extra:(1048576+φ)-e+2*pole+d₁-2*d₂<=3*k+10*l-12*(D.n3:ℤ)+a-z:=by
  rw[loss]
  exact finite.2.1
 have od:=congrArg spatialDegree B.odd_eq
 have dn:=nz _ B.den_ne
 rw[uc8 B.next_ne (pow_ne_zero _ dn),udA dn,spatialDegree_algebraMap] at od
 have den:fo<=d₂+2*dz:=by
  change fo=d₂+2*(B.den.natDegree:ℤ) at od
  have le:(B.den.natDegree:ℤ)<=dz:=by unfold dz;exact_mod_cast le_max_right _ _
  omega
 have large:NativeAlphaData.bound4 D s-2097152<4*ρ:=by
  change max (t-a-4) (max (4*ε-4) (h-a+2*ε-2))-2097152<4*ρ
  have an:0<=a:=by unfold a;positivity
  have ln:0<=l:=by unfold l;positivity
  have en:0<=ε:=le_max_left _ _
  have v0:0<=(D.n3:ℤ):=by positivity
  change 1000*t+1360*l<333107001+1053*(D.n3:ℤ) at gateI
  have t0:0<=t:=by unfold t;clear*-w0;omega
  clear*-kcap Rlo' gateI an ln en v0 hCap t0
  omega
 obtain ⟨ts,ru⟩:=A.uBgi B Rn Tn Φn norm large
 have tr:=Cp60.FOq A Rn Tn norm large ts
 obtain ⟨c,V,W,cp⟩:=Cp60.native A p0 qn r p2 q2 r2 Rn Tn norm tr bn width
 have total:=ucs.total A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap primitive c.route V (cp.old B)
 have bill:=Cp60.collect A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap primitive cp
 have bill61:=Cp60.uBgK A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap primitive cp
 have bill62:=Cp60.uBgL A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap primitive cp
 obtain ⟨flag,active,bill63,bill64,bill65,bill66,bill66b,bill67b,flat,pure,fine,even,bill67,bill68,bill69,bill70,deeper,top,tier,bill71,zhM⟩:=Cp60.uBgM A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap primitive cp
 have eqd:=Cp60.uBly A p0 qn r p2 q2 r2 norm φ fdeg qdeg
 have plus:=Cp60.pay74 c flag active flat pure fine even deeper top tier (k-4*(D.n3:ℤ)) (-spatialDegree (ud5 s q r)) pole a d₂ d₁ z l D.n1 dy ρ D.n3 (NativeAlphaData.bound4 D s) dz e φ h dp (spatialDegree T) (Cp60.height A) (Cp60.distance A) (ucu.nativeExceptional D:ℤ)
   (spatialDegree V) fo B.den.natDegree bill bill61 bill62 bill63 bill64 bill65 bill66 bill66b bill67 bill68 bill69 bill70 bill71 zhM bill67b cp.vc (by
    intro hv
    have step:=cp.pb hv
    change 2*spatialDegree V<=4*spatialDegree T+max (k-2*(d₁+2*dy)-2*ρ) (2*Cp60.height A) at step
    rw[<-fdeg] at step
    clear*-step
    omega) (fun g=>Cp60.uAzp B (cp.same.mp g)) (Cp60.uCNg A bn) tr eqd loss.symm od
 refine uBgj t l D.n3 z D.n0 D.n1 a h k e ε φ ρ d₁ dy dz d₂ dp fo
  (NativeAlphaData.bound4 D s) pole (ucu.nativeExceptional D) (by positivity) (by unfold z;positivity) (zCap.trans aCap) zCap qcap (by positivity) (by positivity)
  (by positivity) (by simp[l]) (by unfold dz;positivity) (by unfold dy;positivity)
  aCap hCap (le_max_left _ _)
  kcap phiCap fdeg poleBudget wjj comp polar.1 polar.2 rfl
  (A.uBFg bn qn Rn p2 q2 width) Rlo' extra den ru u1B a4 eft qat h26 pcH182 pcH205 eighthPrice eighthEF nqFourPrice nqNonflatPrice haRootPrice pcH212 ?_
 by_cases Pzero:A.P=0
 ·left
  have inf:=A.uDKg B Pzero Φn bn qn r p2 q2 r2 width norm
  change -2*spatialDegree (A.secondPhi B)=2*(524288+d₁+dy)-e at inf
  refine ⟨A.uDcq B bn Pzero,(A.uAld B Pzero Φn).2.2.2,by linarith only[inf,poleLower],?_,?_,(total.2 Pzero).2.1,?_⟩
  ·have f: -3*spatialDegree (ud5 s q r)+18*pole+
     max (4*(D.n1:ℤ)) ((D.n1:ℤ)+3*z)<=18*k+4*a+6*d₂+60*l-72*(D.n3:ℤ):=
    finite.2.2 Pzero
   linarith only[loss,f]
  ·exact (total.2 Pzero).1
  ·rw[loss]
   simp only[one_mul]
   obtain ⟨aux,row⟩:=(total.2 Pzero).2.2
   have newCost:=plus.1 (cp.same.mpr Pzero)
   generalize c.route=tag at row newCost
   have fresh:=(row true).2
   have aux40:=(row true).1.1
   have add43:=(row true).1.2
   have add45:=(row false).1.2
   have row:=(row false).1.1
   cases tag with
   | eighth52=>exact Or.inl (Or.inl (Or.inl (Or.inr ⟨newCost,add45,row,aux40,add43,fresh⟩)))
   | fourth=>
    left;left;left;left
    refine ⟨newCost,?_⟩
    have lo:4*(((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T)/2+7) <=
      NativeAlphaData.bound4 D s+4*ρ-4194304+28:=by
     unfold ρ
     clear*-ts
     omega
    change 0<=10*(k-4*(D.n3:ℤ))-2*(-spatialDegree (ud5 s q r))-7*pole+3*a+
     5*d₂-3*d₁-2*z+33*l-4*(D.n1:ℤ)+2*dy+(((NativeAlphaData.bound4 D s-2097152)/2+
     2*spatialDegree T)/2+7)+ρ+2*(D.n3:ℤ) at row
    change 0<=8*(k-4*(D.n3:ℤ))-(-spatialDegree (ud5 s q r))-4*pole+4*a+4*d₂-3*d₁-2*z+26*l-8*(D.n1:ℤ)+2*dy+2*ρ+2*(((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T)/2+7) at fresh
    exact ⟨add45,by linarith only[row,lo],aux40,add43,by linarith only[fresh,lo]⟩
   | root41=>exact Or.inl (Or.inl (Or.inr (Or.inl ⟨newCost,row,aux40,add45,add43,fresh⟩)))
   | tilt41=>
    left;left
    have lo:8*(((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T)/4) <=
      NativeAlphaData.bound4 D s+4*ρ-4194304:=by
     unfold ρ
     clear*-ts
     omega
    refine Or.inr (Or.inr ⟨newCost,row,?_,?_,?_,fresh⟩)
    ·exact aux40
    ·change 0<=4*(k-4*(D.n3:ℤ))-2*(-spatialDegree (ud5 s q r))+a-z+14*l+dy+
      2*(((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T)/4) at add43
     linarith only[add43,lo]
    ·change 0<=10*(k-4*(D.n3:ℤ))-3*(-spatialDegree (ud5 s q r))+6*a+2*d₂-4*z+36*l-13*(D.n1:ℤ)+5*dy+
      8*(((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T)/4)+4*ρ at add45
     linarith only[add45,lo]
   | even=>
    left;right
    refine ⟨newCost,?_⟩
    have lo:8*(((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T)/4) <=
      NativeAlphaData.bound4 D s+4*ρ-4194304:=by
     unfold ρ
     clear*-ts
     omega
    change 0<=9*(k-4*(D.n3:ℤ))-(-spatialDegree (ud5 s q r))-2*pole+3*a+3*d₂-2*d₁-z+33*l-5*(D.n1:ℤ)+dy+
     8*(((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T)/4) at aux40
    change 0<=6*(k-4*(D.n3:ℤ))-pole+2*a+23*l-5*(D.n1:ℤ)+
     7*(((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T)/4)+((ucu.nativeExceptional D:ℤ)+D.n3) at row
    change 0<=6*(k-4*(D.n3:ℤ))-3*pole+2*a+d₂+22*l-4*(D.n1:ℤ)+
     5*(((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T)/4) at add45
    change 0<=27*(k-4*(D.n3:ℤ))-(-spatialDegree (ud5 s q r))-6*pole+9*a+6*d₂-3*d₁-5*z+86*l+28*(((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T)/4) at fresh
    exact ⟨add43,by linarith only[aux40,lo],by linarith only[row,lo],by linarith only[add45,lo],by linarith only[fresh,lo]⟩
   | product=>
    right;left
    refine ⟨newCost,?_⟩
    change 0<=6*(k-4*(D.n3:ℤ))+3*a-z+20*l-2*(D.n1:ℤ)+
     4*(((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T)/2) at row
    have lo:4*(((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T)/2) <=
      NativeAlphaData.bound4 D s+4*ρ-4194304:=by
     unfold ρ
     clear*-ts
     omega
    change 0<=12*(k-4*(D.n3:ℤ))-(-spatialDegree (ud5 s q r))-6*pole+4*a-d₁-z+40*l-3*(D.n1:ℤ)+
     4*(((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T)/2) at aux40
    change 0<=6*(k-4*(D.n3:ℤ))+4*a+2*d₂-4*z+22*l-2*(D.n1:ℤ)+
     4*(((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T)/2) at add43
    change 0<=9*(k-4*(D.n3:ℤ))-4*pole+3*a+d₂-z+30*l-2*(D.n1:ℤ)+
     4*(((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T)/2) at add45
    change 0<=6*(k-4*(D.n3:ℤ))+2*a-z+20*l-(D.n1:ℤ)+3*(D.n3:ℤ)+
     4*(((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T)/2) at fresh
    exact ⟨by linarith only[row,lo],by linarith only[aux40,lo],by linarith only[add43,lo],by linarith only[add45,lo],by linarith only[fresh,lo]⟩
   | quotient=>
    refine Or.inr (Or.inr (Or.inl ⟨newCost,row,aux40,?_⟩))
    cases aux
    ·exact Or.inl fresh
    right
    have lo:8*(((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T)/4) <=
      NativeAlphaData.bound4 D s+4*ρ-4194304:=by
     unfold ρ
     clear*-ts
     omega
    simp only[ucs.uey,ite_true,ucs.uAWv,ucs.Route.cap] at fresh
    linarith only[fresh,lo]
   | logarithm=>exact Or.inr (Or.inr (Or.inr ⟨newCost,row⟩))
 ·right
  have degP:2*dp+d₁+1<= a+h:=by
   have hb:=A.uAeb bn Pzero
   unfold a h dp d₁
   linarith only[hb]
  have cross38:=A.uBjT B bn Pzero
  have odd:d₂<=fo:=by
   change fo=d₂+2*(B.den.natDegree:ℤ) at od
   omega
  refine ⟨degP,?_,odd,?_,cross38,A.uAec bn qn Pzero Rn p2 q2 width On,?_,?_⟩
  ·have f: -2*spatialDegree (ud5 s q r)+2*pole <=
     4*k+dp+d₂+14*l-16*(D.n3:ℤ):=finite.1 Pzero
   linarith only[loss,f]
  ·rw[loss]
   exact total.1 Pzero
  ·have split:=A.uDdZ B Rn Tn Φn norm large
   change fo=d₂+2*(B.den.natDegree:ℤ) at od
   rcases split with left|right
   ·exact Or.inl (by linarith only[poleLower,od,left])
   ·exact Or.inr (by linarith only[poleLower,right])
  ·obtain ⟨route,prod39,paid,paidB⟩:=u9S.total A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width
    cap primitive Pzero
   rw[loss]
   exact ⟨paidB,paid,plus.2 (by cases g:c.zero;exact rfl;exact False.elim (Pzero (cp.same.mp g)))⟩
end
end
end ProximityPrize.SubmissionBinaryLower.ubQ
