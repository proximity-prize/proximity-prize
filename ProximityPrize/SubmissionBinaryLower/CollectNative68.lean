import ProximityPrize.SubmissionBinaryLower.Projection68
import ProximityPrize.SubmissionBinaryLower.NativeCompanionFinite6432
import ProximityPrize.SubmissionBinaryLower.NativeCompanionFinite6435
import ProximityPrize.SubmissionBinaryLower.PackOfFourthVAB47
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.KV
open O5
section
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
end
section
open scoped Classical BigOperators
open Polynomial ubl lY Fl Hv O5
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 1800000
set_option maxRecDepth 6400
theorem lV5 {F:Type} (c:Tag) (set:Finset F) (k l s a d o z i b yy P R H T v w:F→ℤ):
  (∑ x∈set,ufS c (k x) (l x) (s x) (a x) (d x) (o x) (z x) (i x) (b x) (yy x) (P x) (R x) (H x) (T x) (v x) (w x))=
  ufS c (∑ x∈set,k x) (∑ x∈set,l x) (∑ x∈set,s x) (∑ x∈set,a x) (∑ x∈set,d x) (∑ x∈set,o x) (∑ x∈set,z x)
   (∑ x∈set,i x) (∑ x∈set,b x) (∑ x∈set,yy x) (∑ x∈set,P x) (∑ x∈set,R x) (∑ x∈set,H x) (∑ x∈set,T x)
   (∑ x∈set,v x) (∑ x∈set,w x):=by
 cases c<;>simp only[ufS,grade,Finset.sum_add_distrib,Finset.sum_sub_distrib,<-Finset.mul_sum]
theorem lV4 (c:Tag) (k l s a d o z i b yy P R H T v w j V₀ W₀:ℤ)
  (r:0<=ufS c k l s a d o z i b yy P R H T v w) (ij:i<=j) (vv:v<=V₀) (ww:w<=W₀):
  0<=ufS c k l s a d o z j b yy P R H T V₀ W₀:=by
 cases c<;>simp only[ufS,grade] at *<;>omega
set_option maxHeartbeats 3200000
private abbrev atr (c:Tag) (flag active flat pure aao even deeper top:Bool) (tier:acb)
 (k l s a d j z p b y R v B u e o h P T m D E V fo bd w78:ℤ) (result:Prop):Prop:=
  (0<=grade c k l s a d j z p b y P R v T ((Tag.FL c).cap ((B-2097152)/2+2*T) m R) (slit72 c (Tag.limit c B D m) (a+2*R-(k+4*v)/2) (m+R-D))) ->
  (0<=ue7 c k l s a d j z p b y P R v T ((Tag.FL c).cap ((B-2097152)/2+2*T) m R) (Tag.limit c B D m)) ->
  (0<=ufS c k l s a d j z p b y P R v T ((Tag.FL c).cap ((B-2097152)/2+2*T) m R) (Tag.limit c B D m)) ->
  (0<=ufP c flag k l s a d j z p b y P R v T V (Tag.limit c B D m) (adh c flag B D)) ->
  (0<=ufT c flag active k l s a d j z p b y P R v T V (Tag.limit c B D m) (adh c flag B D) E) ->
  (0<=ufK c flag active k l s a d j z p b y P R v T V (Tag.limit c B D m) (adh c flag B D) E) ->
  (0<=ufb c flag active k l s a d j z p b y P R v T V (Tag.limit c B D m) (adh c flag B D) E) ->
  (0<=ufp c flag active k l s a d j z p b y P R v T V (Tag.limit c B D m) (adh c flag B D) E) ->
  (0<=ufH c flag flat k l s a d j z p b y P R v T V (Tag.limit c B D m) (adh c flag B D) ((B-2097152-4*T)/4)) ->
  (0<=ufQ c flag flat pure k l s a d j z p b y P R v T V (Tag.limit c B D m) (adh c flag B D) ((B-2097152-4*T)/4)) ->
  (0<=ufi c flag flat pure aao even k l s a d j z p b y P R v T V (Tag.limit c B D m) (adh c flag B D) ((B-2097152-4*T)/4) E (2*u)) ->
  (0<=ufL c flag flat pure aao even k l s a d j z p b y P R v T V (Tag.limit c B D m) (adh c flag B D) ((B-2097152-4*T)/4) E (2*u)) ->
  (∀ alt,0<=ufY c flag active flat pure aao even alt deeper top tier k l s a d j z p b y P R v T V (Tag.limit c B D m) (adh c flag B D) ((B-2097152-4*T)/4) E (2*u)) ->
  (∀ n,aeG n c flag active flat pure aao even deeper top tier->0<=ufq n k l s a d j z p b y P R v T V (Tag.limit c B D m) w78 ((B-2097152-4*T)/4) E (u+bd) (a+h-2*j)) ->
  (0<=ufh c flag active k l s a d j z p b y P R v T V (Tag.limit c B D m) (adh c flag B D) E) ->
  (V<=(Tag.FL c).cap ((B-2097152)/2+2*T) m R) ->
  (c=.pb->2*V<=4*T+max (k+4*v-2*o-2*R-2) (2*m)) ->
  (Tag.zero c=true->m=u-y) ->
  (4*(m+y)<=a+h-2*j) ->
  (R=T+524288) ->
  (2*D=e-2*o) ->
  (l=1048576+o-e) ->
  (fo=d+2*bd)->result
theorem lLk {active flat pure aao even deeper top:Bool} {tier:acb} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ} :atr .four true active flat pure aao even deeper top tier k l s a d j z p b y R v B u e o h P T m D E V fo bd (adh .four true B D) ((0<=-8388580+36*p+(-4)*o+B+(-48)*v+12*(k+4*v)+4*e/\0<=-4194276+92*p+18*R+(-4)*j+8*d+B+(-12)*v+(-14)*s+(-30)*z+(-54)*b+14*a+20*(k+4*v)/\0<=-25165740+156*p+(-12)*o+4*j+8*d+3*B+(-72)*v+(-4)*s+4*z+(-68)*b+36*(k+4*v)+12*e/\0<=-1048576+5*p+(-1)*o+(-1)*d+(-5)*v+s+(-2)*z+(-1)*b+(k+4*v)+e/\0<=(k+4*v)+(-3)*v+(-1)*s+a+(-2)*z+5*p+(-4)*b+R/\0<=23*p+(-20)*v+(-8)*z+a+5*(k+4*v)+3*e+(-3)*o+(-4)*d+-3145728/\0<=0+6*p-2*v-3*z-4*b+a+(k+4*v)+R-s)\/(0<=-4194276+92*p+18*R+(-4)*j+8*d+B+(-12)*v+(-14)*s+(-30)*z+(-54)*b+14*a+20*(k+4*v)/\0<=-4194276+18*p+B+(-24)*v+6*(k+4*v)+e/\0<=-100662484+624*p+20*o+16*j+32*d+29*B+(-288)*v+(-16)*s+16*z+(-272)*b+144*(k+4*v)+14*e/\0<=-16777188+80*p+(-12)*o+(-16)*d+B+(-80)*v+16*s+(-32)*z+(-16)*b+16*(k+4*v)+14*e/\0<=(k+4*v)+(-3)*v+(-1)*s+a+(-2)*z+5*p+(-4)*b+R/\0<=23*p+(-20)*v+(-8)*z+a+5*(k+4*v)+3*e+(-3)*o+(-4)*d+-3145728/\0<=6*p-2*v-3*z-4*b+a+(k+4*v)+R-s)):=by
 intro first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 aIp bonus67b vc avK zero cap tr de Di den
 have price77Df1:=aIp .price77Df1 .price77Df1
 have extra0:=aIp .fourth0_0 .fourth0_0
 have low:=uc2 false
 have high:=uc2 true
 have gainuDf1S8500:=aIp .bill80xuDf1S8500 .bill80xuDf1S8500
 clear uc2 aIp
 simp only[slit72,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,adh,
  ite_false,ite_true,Tag.zero,Tag.FL,Tag.limit,ufS,ue7,grade,ufq,VG.cap,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at *
 omega
theorem lLl {active flat pure aao even deeper top:Bool} {tier:acb} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ} :atr .four false active flat pure aao even deeper top tier k l s a d j z p b y R v B u e o h P T m D E V fo bd (adh .four false B D) ((0<=-12582828+76*p+12*R+(-8)*j+24*d+3*B+(-88)*v+(-12)*s+4*z+(-8)*b+12*a+24*(k+4*v)/\0<=-4194276+28*p+4*R+4*d+B+(-32)*v+(-4)*s+(-4)*z+4*a+8*(k+4*v)/\0<=6*p+(-2)*v+(-3)*z+(-4)*b+1*a+1*(k+4*v)+1*R+(-1)*s/\0<=36*p+(-28)*v+(-12)*z+4*a+8*(k+4*v)+2*e+(-2)*o+4*R+2*j+(-4)*d+B+-6291428/\0<=17*p-12*v-7*z-12*b+2*a+3*(k+4*v)+3*R+2*j-3*d-3*s)):=by
 intro first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 aIp bonus67b vc avK zero cap tr de Di den
 have price77Df3:=aIp .price77Df3 .price77Df3
 have extra0:=aIp .fourth2_0 .fourth2_0
 have low:=uc2 false
 have high:=uc2 true
 have zDf30:=aIp .b81uDf30 .b81uDf30
 clear uc2 aIp
 simp only[slit72,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,adh,
  ite_false,ite_true,Tag.zero,Tag.FL,Tag.limit,ufS,ue7,grade,ufq,VG.cap,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at *
 omega
theorem lLf {flag flat pure aao even deeper top:Bool} {tier:acb} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ} :atr .aaD flag false flat pure aao even deeper top tier k l s a d j z p b y R v B u e o h P T m D E V fo bd (adh .aaD flag B D) ((0<=-3145728+59*p+(-3)*o+2*R+(-5)*j+10*d+(-61)*v+(-16)*s+(-6)*z+(-16)*b+5*a+17*(k+4*v)+3*e/\0<=40*p+8*j+(-12)*d+108*v+(-12)*s+(-12)*z+2*a+9*(k+4*v)/\0<=-2097152+30*p+(-2)*o+2*R+(-3)*j+4*d+(-28)*v+(-6)*s+(-4)*z+(-16)*b+3*a+8*(k+4*v)+2*e/\0<=29*p+2*R+j+(-30)*v+(-10)*s+(-4)*z+(-15)*b+3*a+8*(k+4*v)/\duW k l s a d j z p b R v/\0<=-1048576+8*(k+4*v)+(-8)*v+(-1)*o+e+(-8)*s+3*a+9*d+(-4)*j+(-5)*z+31*p+(-17)*b+2*R/\0<=a+5*z+(-6)*E+34*p+(-32)*v+(-6)*z+2*a+9*(k+4*v)+2*e+(-2)*o+(-8)*s+-2097152+34*p+(-32)*v+(-6)*z+2*a+9*(k+4*v)+2*e+(-2)*o+(-8)*s+-2097152/\0<=34*p+(-32)*v+(-6)*z+2*a+9*(k+4*v)+2*e+(-2)*o+(-8)*s+-2097152/\0<=18757*p+(-21769)*v+189*z+(-56)*b+1372*a+6094*(k+4*v)+96*e+(-96)*o+7*R+(-2607)*j+7725*d+(-7931)*s+(-432)*E+-100663296/\(0<=(-50331648)+232*p+(-240)*v+(-4)*z+(-44)*b+16*a+60*(k+4*v)+12*e+(-12)*o+36*R+(-4)*j+9*B+16*s\/0<=(-1048576)+26*p+(-24)*v+(-4)*z+(-12)*b+2*a+7*(k+4*v)+1*e+(-1)*o+1*R+(-1)*j+3*d+(-7)*s)/\(0<=-12582912+76*p-94*v-2*z+6*a+24*(k+4*v)+12*R-2*j+12*d+3*B-8*s\/0<=0+25*p-25*v-3*z-11*b+2*a+7*(k+4*v)+R+3*d-9*s)/\(0<=106*p-28*v-21*z-49*b+10*a+27*(k+4*v)+6*R-10*j+y+28*d-34*s-E\/0<=20*p-20*v-5*z-13*b+2*a+5*(k+4*v)+R+d-6*s))):=by
 intro first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 aIp bonus67b vc avK zero cap tr de Di den
 have excBound77:=aIp .excBound77 .excBound77
 have price77Dfw7:=aIp .price77Dfw7 .price77Dfw7
 have extra0:=aIp .eighth520_0 .eighth520_0
 have extra1:=aIp .eighth520_1 .eighth520_1
 have eighth520Parity:=aIp .eighth520Parity .eighth520Parity
 have p78uDfw0:=aIp .p78uDfw0 .p78uDfw0
 have p79uDfwB:(0<=(-50331648)+232*p+(-240)*v+(-4)*z+(-44)*b+16*a+60*(k+4*v)+12*e+(-12)*o+36*R+(-4)*j+9*B+16*s\/0<=(-1048576)+26*p+(-24)*v+(-4)*z+(-12)*b+2*a+7*(k+4*v)+1*e+(-1)*o+1*R+(-1)*j+3*d+(-7)*s):=by
  cases flat
  ·have hr:=aIp .p79uDfw0 .p79uDfw0
   simp only[ufq] at hr
   left
   clear*-hr Di tr
   omega
  ·have hr:=aIp .p79uDfw1 .p79uDfw1
   simp only[ufq] at hr
   right
   clear*-hr Di tr
   omega
 have low:=uc2 false
 have high:=uc2 true
 have cut79:(0<=ufq .bill80xuDfwa7700 k l s a d j z p b y 0 R v T V 0 0 ((B-2097152-4*T)/4) E 0\/0<=ufq .bill80xuDfwf7700 k l s a d j z p b y 0 R v T V 0 0 ((B-2097152-4*T)/4) E 0):=by
  by_cases df:flat=true
  ·right;exact aIp .bill80xuDfwf7700 (.bill80xuDfwf7700 df)
  ·left;exact aIp .bill80xuDfwa7700 (.bill80xuDfwa7700 df)
 have nyZ:(0<=ufq .b81uDfw0 k l s a d j z p b y 0 R v T V 0 0 ((B-2097152-4*T)/4) E 0\/0<=ufq .b81uDfw1 k l s a d j z p b y 0 R v T V 0 0 ((B-2097152-4*T)/4) E 0):=by
  by_cases df:flat=true
  ·right;exact aIp .b81uDfw1 (.b81uDfw1 df)
  ·left;exact aIp .b81uDfw0 (.b81uDfw0 df)
 clear uc2 aIp
 simp only[slit72,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,adh,
  ite_false,ite_true,Tag.zero,Tag.FL,Tag.limit,ufS,ue7,grade,ufq,VG.cap,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at *
 unfold duW
 exact⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,p79uDfwB,by omega,by omega⟩
theorem lLg {flat pure aao even deeper top:Bool} {tier:acb} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ} :atr .aaD false true flat pure aao even deeper top tier k l s a d j z p b y R v B u e o h P T m D E V fo bd (adh .aaD false B D) ((0<=-3145728+59*p+(-3)*o+2*R+(-5)*j+10*d+(-61)*v+(-16)*s+(-6)*z+(-16)*b+5*a+17*(k+4*v)+3*e/\0<=-1048576+31*p+(-1)*o+2*R+(-4)*j+9*d+(-8)*v+(-8)*s+(-5)*z+(-17)*b+3*a+8*(k+4*v)+e/\0<=-1048562+4*p+(-1)*o+(-1)*R+2*j+2*y+2*u+(-2)*d+(-4)*v+(-1)*z+(-2)*b+(k+4*v)+e/\0<=2*k-2*l+s-a+d-z+8*p+y+u-R+7/\0<=20*p+(-20)*v+(-4)*z+(-8)*b+5*(k+4*v)+4*e+(-4)*o+(-2)*R+j+4*y+3*u+-4194283)):=by
 intro first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 aIp bonus67b vc avK zero cap tr de Di den
 have price77Dfx:=aIp .price77Dfx .price77Dfx
 have extra0:=aIp .eighth521_0 .eighth521_0
 have low:=uc2 false
 have high:=uc2 true
 clear uc2 aIp
 simp only[slit72,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,adh,
  ite_false,ite_true,Tag.zero,Tag.FL,Tag.limit,ufS,ue7,grade,ufq,VG.cap,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at *
 exact⟨by omega,by omega,by omega,by omega⟩
theorem lLh {flat pure aao even deeper top:Bool} {tier:acb} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ} :atr .aaD true true flat pure aao even deeper top tier k l s a d j z p b y R v B u e o h P T m D E V fo bd (adh .aaD true B D) ((0<=-1048576+31*p+(-1)*o+2*R+(-4)*j+9*d+(-8)*v+(-8)*s+(-5)*z+(-17)*b+3*a+8*(k+4*v)+e/\0<=-1048576+23*p+(-1)*o+R+(-1)*j+3*d+(-27)*v+(-7)*s+(-1)*z+(-8)*b+2*a+7*(k+4*v)+e/\0<=-2097152+17*p+(-2)*o+R+(-3)*d+(-15)*v+(-1)*s+(-5)*z+(-8)*b+2*a+4*(k+4*v)+2*e/\0<=-1048569+5*p+(-1)*o+(-1)*R+2*j+y+u+(-4)*d+(-8)*v+(-1)*s+z+2*(k+4*v)+e/\0<=7*k-5*l+s+2*a+3*d-5*j-4*z+26*p-8*b+R+4*v/\0<=-1048569+2*(k+4*v)+(-8)*v+(-1)*o+e+(-1)*s+d+6*p+y+(-1)*R+u/\0<=-3145728+17*(k+4*v)+(-61)*v+(-3)*o+3*e+(-16)*s+5*a+10*d+(-5)*j+(-6)*z+59*p+(-16)*b+2*R/\0<=-8388608+(53)*p+(-41)*v+(-13)*z+(-8)*b+(4)*a+(13)*(k+4*v)+(8)*e+(-8)*o+(1)*R+(-8)*j+(5)*d+(-1)*s/\0<=-1048569+13*p-16*v-z+4*(k+4*v)+e-o-2*R+j+y+u+d-4*s)):=by
 intro first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 aIp bonus67b vc avK zero cap tr de Di den
 have extra0:=aIp .eighth522_0 .eighth522_0
 have p79uDfy0:=aIp .p79uDfy0 .p79uDfy0
 have low:=uc2 false
 have high:=uc2 true
 have gainuDfy7700:=aIp .bill80xuDfy7700 .bill80xuDfy7700
 clear uc2 aIp
 simp only[slit72,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,adh,
  ite_false,ite_true,Tag.zero,Tag.FL,Tag.limit,ufS,ue7,grade,ufq,VG.cap,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at *
 exact⟨by omega,by omega,by omega,by omega,by omega⟩
theorem lLR {active flat pure aao even deeper top:Bool} {tier:acb} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ} :atr .ha true active flat pure aao even deeper top tier k l s a d j z p b y R v B u e o h P T m D E V fo bd (adh .ha true B D) ((0<=-29360017+148*p+(-28)*o+(-8)*R+(-20)*j+37*y+37*u+40*d+(-168)*v+(-20)*s+(-8)*z+20*a+46*(k+4*v)+28*e/\0<=-2097152+10*p+(-2)*o+(-8)*v+(-1)*z+(-1)*b+a+2*(k+4*v)+2*e/\0<=-1048573+5*p+(-1)*o+(-1)*j+y+u+2*d+(-4)*v+(-1)*z+(-1)*b+a+(k+4*v)+e/\0<=26*p+(-18)*v+7*z+(-14)*b+a+6*(k+4*v)+4*e+(-4)*o+(-10)*j+16*d+-4194304/\0<=(-1048576)+6*p+(-4)*v+(-1)*z+(-2)*b+1*a+1*(k+4*v)+1*e+(-1)*o+(-1)*j+1*y+2*d/\0<=-1048573+5*p-6*v+z+2*(k+4*v)+e-o-R+y+u-s)):=by
 intro first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 aIp bonus67b vc avK zero cap tr de Di den
 have price77Dgg:=aIp .price77Dgg .price77Dgg
 have extra0:=aIp .root410_0 .root410_0
 have p79uDgg0:=aIp .p79uDgg0 .p79uDgg0
 have low:=uc2 false
 have high:=uc2 true
 have gainuDgg0:=aIp .bill80xuDgg0 .bill80xuDgg0
 clear uc2 aIp
 simp only[slit72,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,adh,
  ite_false,ite_true,Tag.zero,Tag.FL,Tag.limit,ufS,ue7,grade,ufq,VG.cap,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at *
 omega
theorem lLS {active flat pure aao even deeper top:Bool} {tier:acb} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ} :atr .ha false active flat pure aao even deeper top tier k l s a d j z p b y R v B u e o h P T m D E V fo bd (adh .ha false B D) ((0<=-1572858+8*p+(-1)*o+R+2*y+2*u+(-8)*v+z+(-1)*b+2*(k+4*v)+e/\0<=111+100*p+4*j+37*y+37*u+42*d+(-100)*v+(-50)*s+(-23)*z+23*a+25*(k+4*v)/\0<=-1048576+7*p+(-1)*o+(-1)*R+(-6)*v+(-1)*s+z+(-2)*b+2*(k+4*v)+e/\0<=10*p+(-12)*v+1*a+3*(k+4*v)+1*e+(-1)*o+2*y+2*u+2*d+(-3)*s+ -1048570/\0<=18*p+(-14)*v+4*(k+4*v)+4*e+(-4)*o+5*j+4*y+4*u+(-8)*d+-4194292/\0<=-3669995+(64)*p+(-52)*v+(11)*z+(-26)*b+(2)*a+(15)*(k+4*v)+(3)*e+(-3)*o+(-3)*R+(7)*y+(7)*u+(14)*d+(-18)*s+(-7)*E/\0<=(k+4*v)+(-2)*j+(-2)*R/\0<=-1048570+4*p-4*v+(k+4*v)+e-o+j+2*y+2*u-2*d/\0<=-3145716+11*p-12*v+a+3*(k+4*v)+3*e-3*o+4*y+4*u/\0<=5*p-4*v+z-b+2*(k+4*v)-2*R-j-2*s)):=by
 intro first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 aIp bonus67b vc avK zero cap tr de Di den
 have p78uDgh0:=aIp .p78uDgh0 .p78uDgh0
 have extra0:=aIp .root411_0 .root411_0
 have p79uDgh0:=aIp .p79uDgh0 .p79uDgh0
 have p79uDgh1:=aIp .p79uDgh1 .p79uDgh1
 have low:=uc2 false
 have high:=uc2 true
 have gainuDghhb:=aIp .bill80xuDghhb0 .bill80xuDghhb0
 have gainuDghha:=aIp .bill80xuDghha0 .bill80xuDghha0
 have zDgh0:=aIp .b81uDgh0 .b81uDgh0
 clear uc2 aIp
 simp only[slit72,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,adh,
  ite_false,ite_true,Tag.zero,Tag.FL,Tag.limit,ufS,ue7,grade,ufq,VG.cap,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at *
 omega
theorem lKW {flag active flat pure aao even deeper top:Bool} {tier:acb} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ} :atr .hb flag active flat pure aao even deeper top tier k l s a d j z p b y R v B u e o h P T m D E V fo bd (adh .hb flag B D) ((0<=-1048573+8*p+(-1)*o+(-1)*j+y+u+2*d+(-7)*v+(-1)*s+(-2)*z+(-3)*b+a+2*(k+4*v)+e/\0<=-1048567+12*p+(-1)*o+(-2)*R+2*j+4*y+3*u+2*d+(-3)*v+(-2)*s+(-5)*b+(-1)*a+2*(k+4*v)+e/\0<=2*k-l-s+a+2*d-j-z+7*p-3*b+2*y+(u-y+3)/\0<=20*p+(-13)*v+(-4)*z+(-12)*b+2*a+5*(k+4*v)+2*e+(-2)*o+4*y+4*u+(-3)*s+-2097140/\0<=-1048573+8*p-8*v-2*z-4*b+a+2*(k+4*v)+e-o+y+u-s/\0<=2*p-4*v+z+(k+4*v)+d-s-3*E/\0<=3+7*p-8*v-z-4*b+a+2*(k+4*v)+y+u+2*d-3*s)):=by
 intro first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 aIp bonus67b vc avK zero cap tr de Di den
 have p78uDgi0:=aIp .p78uDgi0 .p78uDgi0
 have low:=uc2 false
 have high:=uc2 true
 have gainuDgi0m:=aIp .bill80xuDgi0m .bill80xuDgi0m
 have zDgi1:=aIp .b81uDgi1 .b81uDgi1
 have zDgi2:=aIp .b81uDgi2 .b81uDgi2
 clear uc2 aIp
 simp only[slit72,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,adh,
  ite_false,ite_true,Tag.zero,Tag.FL,Tag.limit,ufS,ue7,grade,ufq,VG.cap,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at *
 omega
theorem lKY {flag active flat pure aao even deeper top:Bool} {tier:acb} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ} :atr .ag3 flag active flat pure aao even deeper top tier k l s a d j z p b y R v B u e o h P T m D E V fo bd (adh .ag3 flag B D) ((0<=-1048576+7*p+(-1)*o+2*d+(-4)*v+(-4)*z+2*a+(k+4*v)+e/\0<=-2097152+10*p+(-2)*o+(-8)*v+(-1)*z+(-2)*b+a+2*(k+4*v)+2*e/\0<=12*p+(-12)*v+(-6)*z+4*a+3*(k+4*v)+2*e+(-2)*o+(-6)*j+12*d+ -2097152/\0<=(-1048576)+6*p+(-4)*v+(-1)*z+1*a+1*(k+4*v)+1*e+(-1)*o+1*j+1*y+(-1)*s+1*E/\0<=-1048576+8*p-8*v+a+2*(k+4*v)+e-o+2*j-3*s)):=by
 intro first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 aIp bonus67b vc avK zero cap tr de Di den
 have p79uDgj0:=aIp .p79uDgj0 .p79uDgj0
 have low:=uc2 false
 have high:=uc2 true
 have gainuDgj0:=aIp .bill80xuDgj0 .bill80xuDgj0
 clear uc2 aIp
 simp only[slit72,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,adh,
  ite_false,ite_true,Tag.zero,Tag.FL,Tag.limit,ufS,ue7,grade,ufq,VG.cap,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at *
 omega
theorem lLi {flag active flat pure aao even deeper top:Bool} {tier:acb} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ} :atr .ea flag active flat pure aao even deeper top tier k l s a d j z p b y R v B u e o h P T m D E V fo bd (adh .ea flag B D) ((0<=-12582912+48*p+(-4)*R+8*j+(-8)*y+8*u+(-16)*d+3*B+(-48)*v+16*(k+4*v)+4*e/\0<=-12582912+64*p+(-4)*R+(-8)*j+(-8)*y+8*u+16*d+3*B+(-40)*v+(-8)*z+(-16)*b+8*a+16*(k+4*v)+4*e/\0<=24*p+(-24)*v+(-8)*z+4*a+6*(k+4*v)+4*R+B+8*E+-4194304/\0<=-23068672+(102)*p+(-88)*v+(-6)*z+(8)*a+(32)*(k+4*v)+(4)*e+(-2)*o+(12)*R+(-4)*y+(4)*u+(-4)*d+(5)*B/\0<=-20971520+96*p-96*v-8*z+8*a+32*(k+4*v)+8*o-4*R+8*j-16*y+16*u+7*B-8*s)):=by
 intro first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 aIp bonus67b vc avK zero cap tr de Di den
 have p78uDfz0:=aIp .p78uDfz0 .p78uDfz0
 have p79uDfz0:=aIp .p79uDfz0 .p79uDfz0
 have low:=uc2 false
 have high:=uc2 true
 have gainuDfz0:=aIp .bill80xuDfz0 .bill80xuDfz0
 clear uc2 aIp
 simp only[slit72,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,adh,
  ite_false,ite_true,Tag.zero,Tag.FL,Tag.limit,ufS,ue7,grade,ufq,VG.cap,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at *
 omega
theorem lLj {flag active flat pure aao even deeper top:Bool} {tier:acb} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ} :atr .eb flag active flat pure aao even deeper top tier k l s a d j z p b y R v B u e o h P T m D E V fo bd (adh .eb flag B D) ((0<=-4194304+28*p+4*R+4*y+4*d+B+(-32)*v+(-4)*s+(-4)*z+4*a+8*(k+4*v)/\0<=-4194304+24*p+4*R+B+(-32)*v+(-4)*s+4*a+8*(k+4*v))):=by
 intro first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 aIp bonus67b vc avK zero cap tr de Di den
 have extra0:=aIp .even1_0 .even1_0
 have low:=uc2 false
 have high:=uc2 true
 clear uc2 aIp
 simp only[slit72,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,adh,
  ite_false,ite_true,Tag.zero,Tag.FL,Tag.limit,ufS,ue7,grade,ufq,VG.cap,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at *
 omega
theorem lLL {active flat pure aao even deeper top:Bool} {tier:acb} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ} :atr .pa false active flat pure aao even deeper top tier k l s a d j z p b y R v B u e o h P T m D E V fo bd (adh .pa false B D) ((0<=-18874368+96*p+24*R+12*j+(-8)*d+3*B+(-96)*v+(-4)*z+(-16)*b+8*a+24*(k+4*v)/\0<=-20971520+92*p+20*R+2*j+5*B+(-48)*v+6*s+(-26)*b+12*a+22*(k+4*v)/\0<=4*p+(-4)*v+(-1)*s+(-2)*z+a+(k+4*v)/\0<=28*p+(-32)*v+(-4)*z+4*a+8*(k+4*v)+4*R+1*B+(-4)*s+ -4194304)):=by
 intro first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 aIp bonus67b vc avK zero cap tr de Di den
 have extra0:=aIp .product0_0 .product0_0
 have low:=uc2 false
 have high:=uc2 true
 have c75:=aIp .c75gW .c75gW
 clear uc2 aIp
 simp only[slit72,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,adh,
  ite_false,ite_true,Tag.zero,Tag.FL,Tag.limit,ufS,ue7,grade,ufq,VG.cap,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at *
 omega
theorem lLM {active flat pure aao even deeper top:Bool} {tier:acb} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ} :atr .pa true active flat pure aao even deeper top tier k l s a d j z p b y R v B u e o h P T m D E V fo bd (adh .pa true B D) ((0<=-6291456+28*p+(-2)*o+2*j+(-2)*d+B+(-18)*v+(-2)*z+(-4)*b+2*a+8*(k+4*v)+2*e/\0<=-18874368+96*p-96*v-4*z-16*b+8*a+24*(k+4*v)+24*R+12*j-8*d+3*B/\0<=d+p)\/(0<=-3145728+14*p+o+j+(-1)*d+B+(-9)*v+(-1)*z+(-2)*b+a+4*(k+4*v)/\0<=96*p+(-96)*v+(-4)*z+(-16)*b+8*a+24*(k+4*v)+24*R+12*j+(-8)*d+3*B+ -18874368/\0<=0+p+d)):=by
 intro first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 aIp bonus67b vc avK zero cap tr de Di den
 have low:=uc2 false
 have high:=uc2 true
 have gainuDgY:=aIp .bill80xuDgY0 .bill80xuDgY0
 have dz81:=aIp .dz81 .dz81
 clear uc2 aIp
 simp only[slit72,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,adh,
  ite_false,ite_true,Tag.zero,Tag.FL,Tag.limit,ufS,ue7,grade,ufq,VG.cap,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at *
 omega
theorem lLN {flag active flat pure aao even deeper top:Bool} {tier:acb} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ} :atr .pb flag active flat pure aao even deeper top tier k l s a d j z p b y R v B u e o h P T m D E V fo bd (bhG .pb flag B D ((e-(k+4*v))/2) ((k+4*v)-2*a-4*R)) ((0<=-2097152+8*p+4*j+B+(-8)*v+2*(k+4*v)/\0<=-29360128+142*p+56*j+14*y+(-70)*d+14*B+(-77)*v+(-42)*z+(-2)*b+14*a+28*(k+4*v)/\0<=-524288+2*p+(-1)*o+j+(-2)*v+(k+4*v)/\0<=-2097152+8*p+4*j+2*y+(-2)*d+B+(-8)*v+2*z+(-2)*b+2*(k+4*v)/\0<=-2097152+8*p-8*v+2*(k+4*v)+4*j+2*y-2*d+1*B/\0<=-7864320+11*(k+4*v)+(-42)*v+3*a+2*d+j+(-2)*z+51*p+(-15)*b+7*R+2*B/\0<=18*p+(-20)*v+(-2)*b+a+5*(k+4*v)+3*R+j+2*y+B+-3670016/\0<=-4194304+16*p+(-16)*v+4*(k+4*v)+8*j+4*y+(-4)*d+2*B)\/(0<=-2097152+8*p+4*j+B+(-8)*v+2*(k+4*v)/\0<=-29360128+142*p+56*j+14*y+(-70)*d+14*B+(-77)*v+(-42)*z+(-2)*b+14*a+28*(k+4*v)/\0<=-7864320+51*p+7*R+j+2*d+2*B+(-42)*v+(-2)*z+(-15)*b+3*a+11*(k+4*v)/\0<=-7340032+74*p+14*R+10*j+(-12)*y+12*u+(-12)*d+(-55)*v+(-8)*s+(-12)*z+(-18)*b+6*a+14*(k+4*v)/\0<=-7864320+22*p+15*R+13*j+(-13)*y+14*u+(-12)*d+(-15)*v+4*s+2*z+(-6)*b+3*a+5*(k+4*v)/\(0<=2*p+(-2)*v+1*(k+4*v)+(-1)*o+1*j+ -524288\/0<=4*p+(-4)*v+1*(k+4*v)+2*R+2*j+(-2)*y+2*u+ -1048576)/\0<=-2097152+8*p-8*v+2*z-2*b+2*(k+4*v)+4*j+2*y-2*d+B/\0<=-2097152+2*(k+4*v)+(-8)*v+(-2)*d+4*j+8*p+2*y+B/\0<=524287+(-2)*p+o+(-1)*j+2*v+(-1)*(k+4*v)/\0<=-3145728+16*p-16*v-4*z+2*a+4*(k+4*v)+2*R+2*j-4*d+B)):=by
 intro first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 aIp bonus67b vc avK zero cap tr de Di den
 have extra0:=aIp .product3_0 .product3_0
 have price77Z:=aIp .price77Z .price77Z
 have extra76gZ:=aIp .extra76gZ .extra76gZ
 have low:=uc2 false
 have high:=uc2 true
 have key75:=avK rfl
 have gainuDga:=aIp .bill80xuDga0 .bill80xuDga0
 clear uc2 aIp
 simp only[slit72,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,adh,
  ite_false,ite_true,Tag.zero,Tag.FL,Tag.limit,ufS,ue7,grade,ufq,VG.cap,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at *
 omega
theorem lLO {flag active pure aao even deeper top:Bool} {tier:acb} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ} :atr .qa flag active false pure aao even deeper top tier k l s a d j z p b y R v B u e o h P T m D E V fo bd (adh .qa flag B D) ((0<=-3145728+13*p+(-3)*o+(-2)*R+(-12)*v+(-1)*a+4*(k+4*v)+3*e/\0<=-3145727+13*p+(-3)*o+2*R+(-12)*v+a+3*(k+4*v)+3*e)\/(0<=-3145728+13*p+(-3)*o+(-2)*R+(-12)*v+(-1)*a+4*(k+4*v)+3*e/\0<=-3145727+13*p+(-3)*o+2*R+(-12)*v+a+3*(k+4*v)+3*e)\/(0<=-3145728+13*p+(-1)*o+(-2)*y+2*u+(-12)*v+(-1)*a+4*(k+4*v)+2*e)\/(0<=-3145728+13*p+(-1)*o+(-2)*y+2*u+(-12)*v+(-1)*a+4*(k+4*v)+2*e)):=by
 intro first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 aIp bonus67b vc avK zero cap tr de Di den
 have low:=uc2 false
 have high:=uc2 true
 clear uc2 aIp
 simp only[slit72,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,adh,
  ite_false,ite_true,Tag.zero,Tag.FL,Tag.limit,ufS,ue7,grade,ufq,VG.cap,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at *
 omega
theorem lLP {flag active pure aao even deeper top:Bool} {tier:acb} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ} :atr .qa flag active true pure aao even deeper top tier k l s a d j z p b y R v B u e o h P T m D E V fo bd (adh .qa flag B D) ((0<=-3145728+13*p+(-3)*o+(-2)*R+(-12)*v+(-1)*a+4*(k+4*v)+3*e/\0<=-3145727+13*p+(-3)*o+2*R+(-12)*v+a+3*(k+4*v)+3*e)\/(0<=-3145728+13*p+(-3)*o+(-2)*R+(-12)*v+(-1)*a+4*(k+4*v)+3*e/\0<=-3145727+13*p+(-3)*o+2*R+(-12)*v+a+3*(k+4*v)+3*e)\/(0<=-3145728+13*p+(-1)*o+(-2)*y+2*u+(-12)*v+(-1)*a+4*(k+4*v)+2*e)\/(0<=-3145728+13*p+(-1)*o+(-2)*y+2*u+(-12)*v+(-1)*a+4*(k+4*v)+2*e)):=by
 intro first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 aIp bonus67b vc avK zero cap tr de Di den
 have low:=uc2 false
 have high:=uc2 true
 clear uc2 aIp
 simp only[slit72,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,adh,
  ite_false,ite_true,Tag.zero,Tag.FL,Tag.limit,ufS,ue7,grade,ufq,VG.cap,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at *
 omega
theorem lLQ {flag active flat pure aao even deeper top:Bool} {tier:acb} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ} :atr .qb flag active flat pure aao even deeper top tier k l s a d j z p b y R v B u e o h P T m D E V fo bd (adh .qb flag B D) ((0<=-1048576+23*p+(-1)*o+(-2)*R+3*j+4*y+4*u+2*d+(-10)*v+(-4)*s+(-2)*z+(-15)*b+3*(k+4*v)+e)):=by
 intro first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 aIp bonus67b vc avK zero cap tr de Di den
 have low:=uc2 false
 have high:=uc2 true
 clear uc2 aIp
 simp only[slit72,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,adh,
  ite_false,ite_true,Tag.zero,Tag.FL,Tag.limit,ufS,ue7,grade,ufq,VG.cap,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at *
 omega
theorem lLm {flag active flat pure aao even deeper top:Bool} {tier:acb} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ} :atr .lg flag active flat pure aao even deeper top tier k l s a d j z p b y R v B u e o h P T m D E V fo bd (adh .lg flag B D) ((0<=-1048576+5*p+(-1)*o+j+(-2)*d+(-4)*v+(-1)*z+(k+4*v)+e/\0<=-1048576+5*p-4*v-1*b+1*(k+4*v)+1*e-1*o/\0<=0+4*p-4*v-2*z+a+(k+4*v)+d-s/\0<=5*p-3*v-3*z+a+(k+4*v)+d-s)):=by
 intro first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 aIp bonus67b vc avK zero cap tr de Di den
 have extra0:=aIp .logarithm0_0 .logarithm0_0
 have extra76f4:=aIp .extra76f4 .extra76f4
 have low:=uc2 false
 have high:=uc2 true
 have gainuDf4:=aIp .bill80xuDf40 .bill80xuDf40
 have zDf40:=aIp .b81uDf40 .b81uDf40
 clear uc2 aIp
 simp only[slit72,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,adh,
  ite_false,ite_true,Tag.zero,Tag.FL,Tag.limit,ufS,ue7,grade,ufq,VG.cap,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at *
 omega
theorem lLo {flag active flat pure aao even deeper top:Bool} {tier:acb} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ} :atr .np flag active flat pure aao even deeper top tier k l s a d j z p b y R v B u e o h P T m D E V fo bd (adh .np flag B D) ((0<=-4194304+16*p+4*R+4*d+4*P+B+(-16)*v+4*(k+4*v))):=by
 intro first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 aIp bonus67b vc avK zero cap tr de Di den
 have low:=uc2 false
 have high:=uc2 true
 clear uc2 aIp
 simp only[slit72,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,adh,
  ite_false,ite_true,Tag.zero,Tag.FL,Tag.limit,ufS,ue7,grade,ufq,VG.cap,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at *
 omega
theorem lLK {flag active flat pure aao even deeper top:Bool} {tier:acb} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ} :atr .ns flag active flat pure aao even deeper top tier k l s a d j z p b y R v B u e o h P T m D E V fo bd (adh .ns flag B D) ((0<=-6291456+32*p+(-6)*o+6*j+2*d+14*P+(-20)*v+(-4)*s+(-2)*z+(-4)*a+5*(k+4*v)+6*e/\0<=7*p-8*v+a+2*(k+4*v)+j+2*P-4*s)):=by
 intro first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 aIp bonus67b vc avK zero cap tr de Di den
 have low:=uc2 false
 have high:=uc2 true
 have zDgV0:=aIp .b81uDgV0 .b81uDgV0
 clear uc2 aIp
 simp only[slit72,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,adh,
  ite_false,ite_true,Tag.zero,Tag.FL,Tag.limit,ufS,ue7,grade,ufq,VG.cap,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at *
 omega
theorem lLp {flag active pure aao even deeper top:Bool} {tier:acb} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ} :atr .nq flag active false pure aao even deeper top tier k l s a d j z p b y R v B u e o h P T m D E V fo bd (adh .nq flag B D) ((0<=-3145728+24*p+(-3)*o+(-2)*R+2*j+(-1)*d+3*P+(-26)*v+(-6)*s+7*(k+4*v)+3*e/\0<=-4718592+49*p+(-4)*o+(-1)*R+4*d+4*P+(-48)*v+(-10)*s+(-1)*z+(-8)*b+a+12*(k+4*v)+4*e/\0<=-16777216+88*p+(-4)*o+8*R+8*j+16*P+3*B+(-32)*v+(-8)*z+(-24)*b+8*a+16*(k+4*v)+4*e/\0<=28*p+(-32)*v+(-2)*z+2*a+8*(k+4*v)+3*e+(-3)*o+(-2)*R+1*j+2*d+4*P+(-8)*s+2*E+ -3145728/\0<=-6291456+57*p-63*v-4*z-b+4*a+16*(k+4*v)+6*e-6*o-4*R+j+6*d+8*P-16*s+E/\0<=4*p+(-4)*v+(-1)*z+a+(k+4*v)+d+P+(-2)*s/\0<=-3145728+7*(k+4*v)+(-28)*v+(-3)*o+3*e+(-6)*s+a+3*d+(-1)*z+25*p+(-1)*b+3*P+(-2)*R/\0<=66*p+(-38)*v+(-5)*z+(-20)*b+5*a+11*(k+4*v)+10*R+8*j+16*P+3*B+(-2)*s+6*E+-12582912/\0<=-4194304+40*p-32*v-4*z-8*b+4*a+8*(k+4*v)+4*R+8*d+8*P+B-8*s)):=by
 intro first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 aIp bonus67b vc avK zero cap tr de Di den
 have price77Df6:=aIp .price77Df6 .price77Df6
 have p78uDf60:=aIp .p78uDf60 .p78uDf60
 have low:=uc2 false
 have high:=uc2 true
 have gainuDf60:=aIp .bill80xuDf60 .bill80xuDf60
 clear uc2 aIp
 simp only[slit72,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,adh,
  ite_false,ite_true,Tag.zero,Tag.FL,Tag.limit,ufS,ue7,grade,ufq,VG.cap,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at *
 omega
theorem lLq {flag active deeper top:Bool} {tier:acb} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ} :atr .nq flag active true true true false deeper top tier k l s a d j z p b y R v B u e o h P T m D E V fo bd (adh .nq flag B D) ((0<=-6291456+24*p+(-6)*o+(-4)*R+(-1)*j+4*y+46*u+13*d+7*P+(-9)*v+(-6)*s+(-5)*z+(-2)*b+6*a+5*(k+4*v)+6*e/\0<=0+(4)*p+(-4)*v+(-1)*z+(1)*a+(1)*(k+4*v)+(1)*d+(1)*P+(-2)*s/\0<=-2097152+8*p-2*z-4*b+2*a+2*e-2*o-2*j+10*u+d+2*P+5*fo)):=by
 intro first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 aIp bonus67b vc avK zero cap tr de Di den
 have p79nqAll:=aIp .price77Df6 .price77Df6
 have low:=uc2 false
 have high:=uc2 true
 have gainuDf78510:=aIp .bill80xuDf78510 .bill80xuDf78510
 clear uc2 aIp
 simp only[slit72,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,adh,
  ite_false,ite_true,Tag.zero,Tag.FL,Tag.limit,ufS,ue7,grade,ufq,VG.cap,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at *
 omega
theorem lLr {flag active:Bool} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ} :atr .nq flag active true true true true true false .two k l s a d j z p b y R v B u e o h P T m D E V fo bd (adh .nq flag B D) ((0<=-2097152+4*p+(-2)*o+2*j+10*u+(-7)*d+2*P+5*fo+(-2)*z+2*a+2*e/\0<=-5767168+12*p-4*v-2*z+2*a+1*(k+4*v)+4*e-4*o+2*R-2*j+24*u-1*d+6*P+12*fo)):=by
 intro first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 aIp bonus67b vc avK zero cap tr de Di den
 have extra0:=aIp .nq2_low_s2_0 .nq2_low_s2_0
 have extra76f9:=aIp .extra76f9 .extra76f9
 have low:=uc2 false
 have high:=uc2 true
 clear uc2 aIp
 simp only[slit72,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,adh,
  ite_false,ite_true,Tag.zero,Tag.FL,Tag.limit,ufS,ue7,grade,ufq,VG.cap,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at *
 omega
theorem fuX {flag active:Bool} {tier:acb} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ} (lv:utO tier):atr .nq flag active true true true true true false tier k l s a d j z p b y R v B u e o h P T m D E V fo bd (adh .nq flag B D) ((0<=-5242880+49*p+(-5)*o+(-8)*R+3*j+6*d+12*P+(-50)*v+(-19)*s+(-7)*z+7*a+14*(k+4*v)+5*e/\0<=-20971520+144*p+(-16)*o+(-16)*R+4*j+16*d+24*P+B+(-120)*v+(-24)*s+(-12)*z+(-16)*b+12*a+32*(k+4*v)+16*e/\0<=-2097152+12*p-10*v+3*(k+4*v)+1*e-1*o+1*j+1*d+3*P-2*s/\0<=0+(4)*p+(-4)*v+(-1)*z+(1)*a+(1)*(k+4*v)+(1)*d+(1)*P+(-2)*s/\0<=-25165824+212*p-144*v-8*z-36*b+8*a+40*(k+4*v)+20*e-20*o-24*R+8*j+28*d+44*P+B-44*s/\0<=-8388608+70*p-51*v-8*z-13*b+8*a+21*(k+4*v)+8*e-8*o-12*R+5*j+10*P-22*s)):=by
 intro first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 aIp bonus67b vc avK zero cap tr de Di den
 have extra0:=aIp .nq2_low_g4_0 (.nq2_low_g4_0 lv)
 have extra76f8:=aIp .extra76f8 (.extra76f8 lv)
 have p79nqAll:=aIp .price77Df6 .price77Df6
 have low:=uc2 false
 have high:=uc2 true
 have zDf80:=aIp .b81uDf80 (.b81uDf80 lv)
 clear uc2 aIp
 simp only[slit72,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,adh,
  ite_false,ite_true,Tag.zero,Tag.FL,Tag.limit,ufS,ue7,grade,ufq,VG.cap,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at *
 omega
theorem lLs {flag active:Bool} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ} :atr .nq flag active true true true true true true .two k l s a d j z p b y R v B u e o h P T m D E V fo bd (adh .nq flag B D) ((0<=-5242880+49*p+(-5)*o+(-8)*R+3*j+6*d+12*P+(-50)*v+(-19)*s+(-7)*z+7*a+14*(k+4*v)+5*e/\0<=-524288+2*p+2*R+6*u+(-1)*d+3*fo+(-2)*z+2*a/\0<=46*p+(-18)*z+(-2)*b+18*a+2*R+38*u+37*d+48*P+19*fo+(-42)*s)):=by
 intro first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 aIp bonus67b vc avK zero cap tr de Di den
 have extra0:=aIp .nq2_tpl_s2_0 .nq2_tpl_s2_0
 have low:=uc2 false
 have high:=uc2 true
 have c75:=aIp .c75gB .c75gB
 clear uc2 aIp
 simp only[slit72,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,adh,
  ite_false,ite_true,Tag.zero,Tag.FL,Tag.limit,ufS,ue7,grade,ufq,VG.cap,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at *
 omega
theorem fuY {flag active:Bool} {tier:acb} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ} (lv:utO tier):atr .nq flag active true true true true true true tier k l s a d j z p b y R v B u e o h P T m D E V fo bd (adh .nq flag B D) ((0<=-5242880+53*p+(-5)*o+(-8)*R+3*j+7*d+13*P+(-54)*v+(-21)*s+(-7)*z+7*a+15*(k+4*v)+5*e/\0<=-2097152+12*p-10*v+3*(k+4*v)+1*e-1*o+1*j+1*d+3*P-2*s/\0<=0+(4)*p+(-4)*v+(-1)*z+(1)*a+(1)*(k+4*v)+(1)*d+(1)*P+(-2)*s/\(0<=-2097152+4*p+2*e-2*o-2*j+6*u+5*d+4*P+3*fo\/0<=-3145728+19*p-21*v-z+a+h+6*(k+4*v)+3*e-3*o-4*R-j+d-4*s\/0<=-1048576+p-h+e-o+j+d+3*P\/0<=22*p-12*v-4*b+a+h+4*(k+4*v)-2*R+4*y+6*d-8*s)/\0<=d+p)):=by
 intro first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 aIp bonus67b vc avK zero cap tr de Di den
 have extra0:=aIp .nq2_tpl_g4_0 (.nq2_tpl_g4_0 lv)
 have extra76f8:=aIp .extra76f8 (.extra76gA lv)
 have p79nqAll:=aIp .price77Df6 .price77Df6
 have low:=uc2 false
 have high:=uc2 true
 have zDgA:(0<=-2097152+4*p+2*e-2*o-2*j+6*u+5*d+4*P+3*fo\/0<=-3145728+19*p-21*v-z+a+h+6*(k+4*v)+3*e-3*o-4*R-j+d-4*s\/0<=-1048576+p-h+e-o+j+d+3*P\/0<=22*p-12*v-4*b+a+h+4*(k+4*v)-2*R+4*y+6*d-8*s):=by
  cases tier
  ·exact False.elim lv
  ·left;have hx:=aIp .b81uDgA0 .b81uDgA0
   simp only[ufq,Tag.limit,adh,Tag.FL,VG.cap] at hx vc
   clear*-hx vc cap tr Di den;omega
  ·left;have hx:=aIp .b81uDgA1 .b81uDgA1
   simp only[ufq,Tag.limit,adh,Tag.FL,VG.cap] at hx vc
   clear*-hx vc cap tr Di den;omega
  ·cases flag
   ·cases active
    ·right;right;left;have hx:=aIp .b81uDgA4 .b81uDgA4
     simp only[ufq,Tag.limit,adh,Tag.FL,VG.cap] at hx vc
     clear*-hx vc cap tr Di den;omega
    ·right;right;right;have hx:=aIp .b81uDgA5 .b81uDgA5
     simp only[ufq,Tag.limit,adh,Tag.FL,VG.cap] at hx vc
     clear*-hx vc cap tr Di den;omega
   ·right;left;have hx:=aIp .b81uDgA3 .b81uDgA3
    simp only[ufq,Tag.limit,adh,Tag.FL,VG.cap] at hx vc
    clear*-hx vc cap tr Di den;omega
 have dz81:=aIp .dz81 .dz81
 clear uc2 aIp
 simp only[slit72,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,adh,
  ite_false,ite_true,Tag.zero,Tag.FL,Tag.limit,ufS,ue7,grade,ufq,VG.cap,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at *
 omega
theorem lLt {flag active top:Bool} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ} :atr .nq flag active true true true true false top .two k l s a d j z p b y R v B u e o h P T m D E V fo bd (adh .nq flag B D) ((0<=-30408704+351*p+(-25)*o+(-19)*j+49*d+11*P+B+(-416)*v+(-89)*s+(-25)*z+(-32)*b+25*a+104*(k+4*v)+25*e/\0<=-2097152+4*p+(-2)*o+6*u+d+4*P+3*fo+(-2)*z+2*a+2*e/\0<=8*p+(-1)*z+a+2*e+(-2)*o+(-2)*j+10*u+2*d+3*P+5*fo+-2097152)):=by
 intro first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 aIp bonus67b vc avK zero cap tr de Di den
 have price77DgD:=aIp .price77DgD .price77DgD
 have extra0:=aIp .nq3_s2_1 .nq3_s2_1
 have low:=uc2 false
 have high:=uc2 true
 clear uc2 aIp
 simp only[slit72,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,adh,
  ite_false,ite_true,Tag.zero,Tag.FL,Tag.limit,ufS,ue7,grade,ufq,VG.cap,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at *
 omega
theorem fuZ {flag active top:Bool} {tier:acb} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ} (lv:utO tier):atr .nq flag active true true true true false top tier k l s a d j z p b y R v B u e o h P T m D E V fo bd (adh .nq flag B D) ((0<=-30408704+351*p+(-25)*o+(-19)*j+49*d+11*P+B+(-416)*v+(-89)*s+(-25)*z+(-32)*b+25*a+104*(k+4*v)+25*e/\0<=-8388608+70*p+(-8)*o+(-12)*R+5*j+10*P+(-51)*v+(-22)*s+(-8)*z+(-13)*b+8*a+21*(k+4*v)+8*e/\0<=-3145728+34*p+(-3)*o+(-3)*R+j+2*d+4*P+(-39)*v+(-11)*s+(-5)*z+(-10)*b+5*a+10*(k+4*v)+3*e/\0<=-2097152+(12)*p+(-10)*v+(3)*(k+4*v)+(1)*e+(-1)*o+(1)*j+(1)*d+(3)*P+(-2)*s/\0<=0+(4)*p+(-4)*v+(-1)*z+(1)*a+(1)*(k+4*v)+(1)*d+(1)*P+(-2)*s/\((0<=-8388608+26*p-32*v+8*(k+4*v)+8*e-8*o-6*R-2*j+6*u+d+3*fo+2*s/\0<=-2097152+18*p-16*v-2*z+2*a+4*(k+4*v)+2*e-2*o-2*j+2*u+3*d+fo-2*s)\/0<=-6291456+30*p-32*v+8*(k+4*v)+6*e-6*o-6*R+2*u+3*d+4*P+fo-4*s\/0<=-4194304+40*p-48*v-4*z+4*a+12*(k+4*v)+4*R+8*d+B-8*s))):=by
 intro first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 aIp bonus67b vc avK zero cap tr de Di den
 have extra0:=aIp .nq3_g4_1 (.nq3_g4_1 lv)
 have p79nqAll:=aIp .price77Df6 .price77Df6
 have p79uDgC0:=aIp .p79uDgC0 (.p79uDgC0 lv)
 have low:=uc2 false
 have high:=uc2 true
 have zDgC:((0<=-8388608+26*p-32*v+8*(k+4*v)+8*e-8*o-6*R-2*j+6*u+d+3*fo+2*s/\0<=-2097152+18*p-16*v-2*z+2*a+4*(k+4*v)+2*e-2*o-2*j+2*u+3*d+fo-2*s)\/0<=-6291456+30*p-32*v+8*(k+4*v)+6*e-6*o-6*R+2*u+3*d+4*P+fo-4*s\/0<=-4194304+40*p-48*v-4*z+4*a+12*(k+4*v)+4*R+8*d+B-8*s):=by
  cases tier
  ·exact False.elim lv
  ·left;constructor
   ·have hx:=aIp .b81uDgC0 .b81uDgC0
    simp only[ufq,Tag.limit,adh,Tag.FL,VG.cap] at hx vc
    clear*-hx vc cap tr Di den;omega
   ·have hx:=aIp .b81uDgC1 .b81uDgC1
    simp only[ufq,Tag.limit,adh,Tag.FL,VG.cap] at hx vc
    clear*-hx vc cap tr Di den;omega
  ·right;left;have hx:=aIp .b81uDgC4 .b81uDgC4
   simp only[ufq,Tag.limit,adh,Tag.FL,VG.cap] at hx vc
   clear*-hx vc cap tr Di den;omega
  ·right;right;have hx:=aIp .b81uDgC3 .b81uDgC3
   simp only[ufq,Tag.limit,adh,Tag.FL,VG.cap] at hx vc
   clear*-hx vc cap tr Di den;omega
 clear uc2 aIp
 simp only[slit72,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,adh,
  ite_false,ite_true,Tag.zero,Tag.FL,Tag.limit,ufS,ue7,grade,ufq,VG.cap,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at *
 omega
theorem lLu {flag active deeper top:Bool} {tier:acb} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ} :atr .nq flag active true true false false deeper top tier k l s a d j z p b y R v B u e o h P T m D E V fo bd (adh .nq flag B D) ((0<=-37748736+264*p+(-32)*o+(-20)*R+(-4)*j+52*d+44*P+B+(-88)*v+(-44)*s+(-4)*z+(-84)*b+4*a+60*(k+4*v)+32*e/\0<=-2097152+6*p+(-2)*o+6*u+d+4*P+3*fo+(-2)*z+2*a+2*e/\0<=-1048576+3*p+(-1)*o+(-1)*R+2*u+(-1)*d+fo+(-4)*v+(k+4*v)+e/\0<=4*p+(-4)*v+(-1)*z+1*a+1*(k+4*v)+1*d+1*P+(-2)*s/\0<=12*p+(-2)*z+2*a+2*e+(-2)*o+(-2)*j+10*u+3*d+2*P+5*fo+2*E+-2097152)):=by
 intro first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 aIp bonus67b vc avK zero cap tr de Di den
 have price77DgE:=aIp .price77DgE .price77DgE
 have extra0:=aIp .nq4_1 .nq4_1
 have extra1:=aIp .nq4_2 .nq4_2
 have low:=uc2 false
 have high:=uc2 true
 have c75:=aIp .price77Df6 .price77Df6
 clear uc2 aIp
 simp only[slit72,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,adh,
  ite_false,ite_true,Tag.zero,Tag.FL,Tag.limit,ufS,ue7,grade,ufq,VG.cap,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at *
 omega
theorem lLv {flag active deeper top:Bool} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ} :atr .nq flag active true true false true deeper top .two k l s a d j z p b y R v B u e o h P T m D E V fo bd (adh .nq flag B D) ((0<=-205520896+1568*p+(-140)*o+(-160)*R+100*j+224*d+424*P+9*B+(-1400)*v+(-452)*s+(-180)*z+180*a+392*(k+4*v)+140*e/\0<=-10485760+168*p+(-6)*o+(-2)*R+2*j+26*d+30*P+B+(-152)*v+(-50)*s+(-16)*z+(-34)*b+16*a+38*(k+4*v)+6*e/\0<=-1572864+9*p+(-1)*o+(-1)*R+j+d+3*P+(-6)*v+(-2)*s+E+2*(k+4*v)+e/\0<=19*p+(-18)*v+(-1)*z+1*a+5*(k+4*v)+1*e+(-1)*o+1*R+1*j+2*d+4*P+(-4)*s+ -2621440/\0<=-25165824+60*(k+4*v)+(-240)*v+(-20)*o+20*e+(-68)*s+28*a+56*d+(-4)*j+(-28)*z+220*p+48*P+(-12)*R+B/\0<=0+(4)*p+(-4)*v+(-1)*z+(1)*a+(1)*(k+4*v)+(1)*d+(1)*P+(-2)*s/\(0<=-7340032+20*p-8*v+4*z-4*a-4*h+2*(k+4*v)+6*e-6*o+2*R+2*j+10*u+5*d+14*P+5*fo+2*s\/0<=-2097152+8*p-7*v+h+2*(k+4*v)+2*e-2*o-2*R-j+2*u+d+P+fo-s)/\0<=d+p)):=by
 intro first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 aIp bonus67b vc avK zero cap tr de Di den
 have extra0:=aIp .nq5_s2_1 .nq5_s2_1
 have extra1:=aIp .nq5_s2_3 .nq5_s2_3
 have p79nqAll:=aIp .price77Df6 .price77Df6
 have low:=uc2 false
 have high:=uc2 true
 have c75:=aIp .c75gG .c75gG
 have zDgG:(0<=-7340032+20*p-8*v+4*z-4*a-4*h+2*(k+4*v)+6*e-6*o+2*R+2*j+10*u+5*d+14*P+5*fo+2*s\/0<=-2097152+8*p-7*v+h+2*(k+4*v)+2*e-2*o-2*R-j+2*u+d+P+fo-s):=by
  cases flag
  ·left;have hx:=aIp .b81uDgG0 .b81uDgG0
   simp only[ufq,Tag.limit,adh,Tag.FL,VG.cap] at hx vc
   clear*-hx vc cap tr Di den;omega
  ·right;have hx:=aIp .b81uDgG3 .b81uDgG3
   simp only[ufq,Tag.limit,adh,Tag.FL,VG.cap] at hx vc
   clear*-hx vc cap tr Di den;omega
 have dz81:=aIp .dz81 .dz81
 clear uc2 aIp
 simp only[slit72,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,adh,
  ite_false,ite_true,Tag.zero,Tag.FL,Tag.limit,ufS,ue7,grade,ufq,VG.cap,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at *
 omega
theorem lLw {flag active deeper top:Bool} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ} :atr .nq flag active true true false true deeper top .four k l s a d j z p b y R v B u e o h P T m D E V fo bd (adh .nq flag B D) ((0<=-3145728+25*p+(-3)*o+(-2)*R+3*d+3*P+(-28)*v+(-6)*s+(-1)*z+(-1)*b+a+7*(k+4*v)+3*e/\0<=-22020096+130*p+(-21)*o+(-31)*R+24*j+(-10)*d+38*P+(-131)*v+(-43)*s+(-17)*z+(-8)*b+17*a+38*(k+4*v)+21*e/\0<=-4194304+36*p+4*R+4*d+4*P+B+(-32)*v+(-4)*s+(-4)*z+(-8)*b+4*a+8*(k+4*v)/\0<=-1048576+6*p+(-1)*o+(-1)*R+(-7)*v+(-1)*s+2*(k+4*v)+e/\0<=220*p+(-240)*v+(-28)*z+28*a+60*(k+4*v)+20*e+(-20)*o+(-12)*R+(-4)*j+56*d+48*P+1*B+(-68)*s+ -25165824/\0<=64*p+(-48)*v+(-8)*z+(-16)*b+8*a+12*(k+4*v)+4*R+4*j+8*d+12*P+B+(-16)*s+-4194304/\0<=-12582912+(160)*p+(-128)*v+(-16)*z+(-32)*b+(16)*a+(32)*(k+4*v)+(12)*R+(32)*d+(32)*P+(3)*B+(-40)*s)):=by
 intro first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 aIp bonus67b vc avK zero cap tr de Di den
 have price77DgH:=aIp .price77DgH .price77DgH
 have extra0:=aIp .nq5_s4_1 .nq5_s4_1
 have extra1:=aIp .nq5_s4_2 .nq5_s4_2
 have p79uDgH0:=aIp .p79uDgH0 .p79uDgH0
 have low:=uc2 false
 have high:=uc2 true
 clear uc2 aIp
 simp only[slit72,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,adh,
  ite_false,ite_true,Tag.zero,Tag.FL,Tag.limit,ufS,ue7,grade,ufq,VG.cap,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at *
 omega
theorem hOY {flag active deeper top:Bool} {tier:acb} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ} (lv:uzm tier):atr .nq flag active true true false true deeper top tier k l s a d j z p b y R v B u e o h P T m D E V fo bd (adh .nq flag B D) ((0<=-3145728+25*p+(-3)*o+(-2)*R+3*d+3*P+(-28)*v+(-6)*s+(-1)*z+(-1)*b+a+7*(k+4*v)+3*e/\0<=-22020096+130*p+(-21)*o+(-31)*R+24*j+(-10)*d+38*P+(-131)*v+(-43)*s+(-17)*z+(-8)*b+17*a+38*(k+4*v)+21*e/\0<=-1048576+6*p+(-1)*o+(-1)*R+(-7)*v+(-1)*s+2*(k+4*v)+e/\0<=-4194304+28*p+4*R+4*d+4*P+B+(-32)*v+(-4)*s+(-4)*z+4*a+8*(k+4*v)/\0<=220*p+(-240)*v+(-28)*z+28*a+60*(k+4*v)+20*e+(-20)*o+(-12)*R+(-4)*j+56*d+48*P+1*B+(-68)*s+ -25165824/\0<=-4718592+12*(k+4*v)+(-48)*v+(-4)*o+4*e+(-10)*s+a+4*d+(-1)*z+49*p+(-8)*b+4*P+(-1)*R/\0<=-16777216+96*p+(-96)*v+(-16)*z+16*a+24*(k+4*v)+4*e+(-4)*o+12*R+4*j+12*d+20*P+3*B+(-12)*s/\0<=-4194304+64*p+(-48)*v+(-8)*z+(-16)*b+8*a+12*(k+4*v)+4*R+4*j+8*d+12*P+1*B+(-16)*s/\0<=-4194304+32*p-32*v-4*z+4*a+8*(k+4*v)+4*R+4*j+8*P+B-8*s)):=by
 intro first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 aIp bonus67b vc avK zero cap tr de Di den
 have extra0:=aIp .nq5_g8_1 (.nq5_g8_1 lv)
 have extra1:=aIp .nq5_g8_2 (.nq5_g8_2 lv)
 have p79HtoF:=aIp .price77DgH (.price79HtoF lv)
 have low:=uc2 false
 have high:=uc2 true
 have x76:=aIp .extra76F (.extra76F lv)
 have gainuDgFm:=aIp .bill80xuDgFm (.bill80xuDgFm lv)
 clear uc2 aIp
 simp only[slit72,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,adh,
  ite_false,ite_true,Tag.zero,Tag.FL,Tag.limit,ufS,ue7,grade,ufq,VG.cap,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at *
 omega
theorem lLy {flag active aao deeper top:Bool} {tier:acb} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ} :atr .nq flag active true false aao false deeper top tier k l s a d j z p b y R v B u e o h P T m D E V fo bd (adh .nq flag B D) ((0<=-20971520+132*p+(-16)*o+(-20)*R+16*j+(-4)*d+28*P+B+(-76)*v+(-24)*s+(-8)*z+(-36)*b+8*a+28*(k+4*v)+16*e/\0<=-2097152+6*p+(-2)*o+6*u+d+4*P+3*fo+(-2)*z+2*a+2*e/\0<=-16777216+(80)*p+(-48)*v+(-4)*z+(4)*a+(12)*(k+4*v)+(12)*e+(-12)*o+(4)*R+(-12)*j+(16)*u+(32)*d+(16)*P+(8)*fo+(1)*B/\0<=-1048576+5*p-4*v-z+a+(k+4*v)+e-o+2*u-d+fo/\0<=4*p-4*v-z+a+(k+4*v)+d+P-2*s)):=by
 intro first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 aIp bonus67b vc avK zero cap tr de Di den
 have extra0:=aIp .nq6_s1_0 .nq6_s1_0
 have p79uDgJ0:=aIp .p79uDgJ0 .p79uDgJ0
 have low:=uc2 false
 have high:=uc2 true
 have gainuDgJ8600:=aIp .bill80xuDgJ8600 .bill80xuDgJ8600
 have zDgJ0:=aIp .b81uDgJ0 (.b81uDgJ0 rfl)
 clear uc2 aIp
 simp only[slit72,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,adh,
  ite_false,ite_true,Tag.zero,Tag.FL,Tag.limit,ufS,ue7,grade,ufq,VG.cap,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at *
 omega
theorem lLx {flag active aao deeper top:Bool} {tier:acb} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ} :atr .nq flag active true false aao true deeper top tier k l s a d j z p b y R v B u e o h P T m D E V fo bd (adh .nq flag B D) ((0<=-20971520+132*p+(-16)*o+(-20)*R+16*j+(-4)*d+28*P+B+(-76)*v+(-24)*s+(-8)*z+(-36)*b+8*a+28*(k+4*v)+16*e/\0<=-4194304+28*p+4*R+4*d+4*P+B+(-32)*v+(-4)*s+(-4)*z+4*a+8*(k+4*v)/\0<=-4194304+32*p-32*v-4*z+4*a+8*(k+4*v)+4*R+8*d+8*P+B-8*s)):=by
 intro first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 aIp bonus67b vc avK zero cap tr de Di den
 have extra0:=aIp .nq6_g2_1 .nq6_g2_1
 have low:=uc2 false
 have high:=uc2 true
 have gainuDgI:=aIp .bill80xuDgI0 .bill80xuDgI0
 clear uc2 aIp
 simp only[slit72,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,adh,
  ite_false,ite_true,Tag.zero,Tag.FL,Tag.limit,ufS,ue7,grade,ufq,VG.cap,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at *
 omega
theorem lLz {flag active deeper top:Bool} {tier:acb} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ} :atr .nr flag active true true true false deeper top tier k l s a d j z p b y R v B u e o h P T m D E V fo bd (adh .nr flag B D) ((0<=-4194304+20*p+(-2)*o+2*R+(-2)*j+4*y+24*u+10*d+2*P+(-2)*v+(-2)*z+(-6)*b+3*a+h+2*(k+4*v)+2*e/\0<=-6291456+38*(k+4*v)+(-152)*v+(-6)*o+6*e+(-44)*s+11*a+22*d+(-6)*j+(-10)*z+131*p+(-15)*b+4*y+6*P+(-1)*R+h)):=by
 intro first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 aIp bonus67b vc avK zero cap tr de Di den
 have low:=uc2 false
 have high:=uc2 true
 clear uc2 aIp
 simp only[slit72,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,adh,
  ite_false,ite_true,Tag.zero,Tag.FL,Tag.limit,ufS,ue7,grade,ufq,VG.cap,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at *
 omega
theorem lLA {flag active top:Bool} {tier:acb} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ} :atr .nr flag active true true true true false top tier k l s a d j z p b y R v B u e o h P T m D E V fo bd (adh .nr flag B D) ((0<=-543162368+8304*p+(-428)*o+96*R+(-378)*j+76*y+1228*d+396*P+20*B+(-9552)*v+(-2428)*s+(-636)*z+(-1160)*b+655*a+19*h+2388*(k+4*v)+428*e/\0<=32*P-8*R+24*(R-524288)+48*a-136*b+96*d+528*p+120*k+16*j-176*s+96*y-48*z+12*(a+h-2*j-4*y)+3*(B-2097152-4*(R-524288))/\0<=-12582912+32*P+3*B+4*R+60*a+(-136)*b+96*d+528*p+120*(k+4*v)+(-480)*v+(-8)*j+(-176)*s+12*h+48*y+(-48)*z/\0<=0+52*p-40*v-8*z-4*b+9*a+h+12*(k+4*v)-10*j+4*y+28*d+4*P-20*s)):=by
 intro first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 aIp bonus67b vc avK zero cap tr de Di den
 have b76gL:=aIp .b76gL .b76gL
 have low:=uc2 false
 have high:=uc2 true
 have gainuDgLm:=aIp .bill80xuDgLm .bill80xuDgLm
 clear uc2 aIp
 simp only[slit72,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,adh,
  ite_false,ite_true,Tag.zero,Tag.FL,Tag.limit,ufS,ue7,grade,ufq,VG.cap,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at *
 omega
theorem lLC {flag active:Bool} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ} :atr .nr flag active true true true true true false .two k l s a d j z p b y R v B u e o h P T m D E V fo bd (adh .nr flag B D) ((0<=-46137344+936*p+(-44)*o+(-4)*R+(-42)*j+20*y+152*d+48*P+(-840)*v+(-308)*s+(-72)*z+(-216)*b+77*a+5*h+268*(k+4*v)+44*e/\0<=-1048576+4*p+(-1)*o+(-1)*j+6*u+2*d+(-4)*v+(-1)*z+a+(k+4*v)+e/\0<=14*p+(-2)*v+a+h+2*(k+4*v)+(-2)*R+(-6)*j+4*y+26*d+10*P+(-10)*s/\0<=-2097152+4*p+2*e-2*o+6*u+d+4*P+3*fo)):=by
 intro first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 aIp bonus67b vc avK zero cap tr de Di den
 have price77DgM:=aIp .price77DgM .price77DgM
 have low:=uc2 false
 have high:=uc2 true
 have gainuDgM1:=aIp .bill80xuDgM1 .bill80xuDgM1
 clear uc2 aIp
 simp only[slit72,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,adh,
  ite_false,ite_true,Tag.zero,Tag.FL,Tag.limit,ufS,ue7,grade,ufq,VG.cap,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at *
 omega
theorem lLB {flag active:Bool} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ} :atr .nr flag active true true true true true false .four k l s a d j z p b y R v B u e o h P T m D E V fo bd (adh .nr flag B D) ((0<=-46137344+936*p+(-44)*o+(-4)*R+(-42)*j+20*y+152*d+48*P+(-840)*v+(-308)*s+(-72)*z+(-216)*b+77*a+5*h+268*(k+4*v)+44*e/\0<=-1048576+4*p+(-1)*o+(-1)*j+6*u+2*d+(-4)*v+(-1)*z+a+(k+4*v)+e/\0<=14*p+(-2)*v+a+h+2*(k+4*v)+(-2)*R+(-6)*j+4*y+26*d+10*P+(-10)*s/\0<=-2097152+4*p+2*e-2*o+6*u+d+4*P+3*fo)):=by
 intro first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 aIp bonus67b vc avK zero cap tr de Di den
 have price77DgM:=aIp .price77DgM .price77DgM
 have low:=uc2 false
 have high:=uc2 true
 have gainuDgM0:=aIp .bill80xuDgM0 .bill80xuDgM0
 clear uc2 aIp
 simp only[slit72,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,adh,
  ite_false,ite_true,Tag.zero,Tag.FL,Tag.limit,ufS,ue7,grade,ufq,VG.cap,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at *
 omega
theorem lLD {flag active:Bool} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ} :atr .nr flag active true true true true true false .aaD k l s a d j z p b y R v B u e o h P T m D E V fo bd (adh .nr flag B D) ((0<=-46137344+936*p+(-44)*o+(-4)*R+(-42)*j+20*y+152*d+48*P+(-840)*v+(-308)*s+(-72)*z+(-216)*b+77*a+5*h+268*(k+4*v)+44*e/\0<=-1111490560+15156*p+(-1060)*o+(-284)*R+(-786)*j+332*y+544*u+2472*d+548*P+(-17412)*v+(-4344)*s+(-1076)*z+(-1724)*b+1159*a+83*h+4356*(k+4*v)+1060*e/\0<=-2097152+16*p+(-2)*o+(-2)*R+4*y+4*u+4*d+2*P+2*fo+(-12)*v+(-6)*s+4*E+(-2)*z+3*a+h+4*(k+4*v)+2*e/\0<=52*p+(-28)*v+(-4)*z+(-4)*b+7*a+3*h+8*(k+4*v)+4*e+(-4)*o+(-8)*R+(-6)*j+12*y+20*u+26*d+12*P+10*fo+(-20)*s+ -4194304/\0<=0+4*p-4*v-1*z+1*a+1*(k+4*v)+1*j-1*d+1*P-2*s/\0<=0+(4)*p+(-4)*v+(-1)*z+(1)*a+(1)*(k+4*v)+(1)*d+(1)*P+(-2)*s/\0<=0+44*p-48*v-4*z-8*b+5*a+h+12*(k+4*v)-2*j+4*y+12*d+4*P-20*s/\0<=-2097152+46*p-52*v-2*z+2*a+13*(k+4*v)+2*e-2*o+2*j+4*P-16*s)):=by
 intro first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 aIp bonus67b vc avK zero cap tr de Di den
 have extra0:=aIp .nr3_1 .nr3_1
 have extra76gN:=aIp .extra76gN .extra76gN
 have p79nqAll:=aIp .price77Df6 .nrAll79
 have low:=uc2 false
 have high:=uc2 true
 have c75:=aIp .c75gN .c75gN
 have gainuDgNNb:=aIp .bill80xuDgNNb0 .bill80xuDgNNb0
 have gainuDgNNa:=aIp .bill80xuDgNNa0 .bill80xuDgNNa0
 clear uc2 aIp
 simp only[slit72,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,adh,
  ite_false,ite_true,Tag.zero,Tag.FL,Tag.limit,ufS,ue7,grade,ufq,VG.cap,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at *
 omega
theorem lLE {flag active:Bool} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ} :atr .nr flag active true true true true true false .full k l s a d j z p b y R v B u e o h P T m D E V fo bd (adh .nr flag B D) ((0<=-46137344+936*p+(-44)*o+(-4)*R+(-42)*j+20*y+152*d+48*P+(-840)*v+(-308)*s+(-72)*z+(-216)*b+77*a+5*h+268*(k+4*v)+44*e/\0<=-4194304+74*p+(-4)*o+(-2)*R+(-2)*j+4*y+11*d+3*P+(-84)*v+(-24)*s+(-4)*z+(-8)*b+5*a+h+21*(k+4*v)+4*e/\0<=-4194304+56*p+4*R+12*d+12*P+B+(-48)*v+(-16)*s+(-12)*z+12*a+12*(k+4*v)/\0<=824*p+(-832)*v+(-100)*z+(-100)*b+101*a+1*h+208*(k+4*v)+64*R+30*j+4*y+140*d+196*P+16*B+(-280)*s+ -67108864)):=by
 intro first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 aIp bonus67b vc avK zero cap tr de Di den
 have low:=uc2 false
 have high:=uc2 true
 have c75:=aIp .c75gO .c75gO
 clear uc2 aIp
 simp only[slit72,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,adh,
  ite_false,ite_true,Tag.zero,Tag.FL,Tag.limit,ufS,ue7,grade,ufq,VG.cap,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at *
 omega
theorem lLF {flag active:Bool} {tier:acb} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ} :atr .nr flag active true true true true true true tier k l s a d j z p b y R v B u e o h P T m D E V fo bd (adh .nr flag B D) ((0<=-2360084711604224+50321516179*p+(-2250752174)*o+(-148966949)*R+(-2152912586)*j+320186228*y+8691034426*d+4065023026*P+(-57173819856)*v+(-17382068852)*s+(-4456381378)*z+(-7066027454)*b+4536427935*a+80046557*h+14293454964*(k+4*v)+2250752174*e/\0<=1178*p+(-760)*v+(-127)*z+(-284)*b+130*a+3*h+305*(k+4*v)+6*e+(-6)*o+(-76)*j+12*y+406*d+242*P+(-556)*s+-6291456/\0<=0+44*p-48*v-4*z-8*b+5*a+h+12*(k+4*v)-2*j+4*y+12*d+4*P-20*s/\0<=4*p-4*v-z+a+(k+4*v)+d+P-2*s/\0<=76*p-80*v+5*a+5*h+20*(k+4*v)-8*R+10*j+20*y+4*d-36*s)):=by
 intro first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 aIp bonus67b vc avK zero cap tr de Di den
 have p78uDgP78:=aIp .p78uDgP78 .p78uDgP78
 have low:=uc2 false
 have high:=uc2 true
 have gainuDgPPa:=aIp .bill80xuDgPPa0 .bill80xuDgPPa0
 have zDgJ0:=aIp .b81uDgJ0 (.b81uDgJ0 rfl)
 have zDgP0:=aIp .b81uDgP0 .b81uDgP0
 clear uc2 aIp
 simp only[slit72,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,adh,
  ite_false,ite_true,Tag.zero,Tag.FL,Tag.limit,ufS,ue7,grade,ufq,VG.cap,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at *
 omega
theorem fu0 {flag active deeper top:Bool} {tier:acb} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ} (lv:utO tier):atr .nr flag active true true false true deeper top tier k l s a d j z p b y R v B u e o h P T m D E V fo bd (adh .nr flag B D) ((0<=-6291456+131*p+(-6)*o+(-1)*R+(-6)*j+4*y+22*d+6*P+(-152)*v+(-44)*s+(-10)*z+(-15)*b+11*a+h+38*(k+4*v)+6*e/\0<=-29360128+320*p+(-16)*o+4*R+(-2)*j+12*y+32*d+16*P+3*B+(-144)*v+(-52)*s+(-16)*z+(-100)*b+19*a+3*h+68*(k+4*v)+16*e/\0<=-4194304+32*p+4*R+4*j+(-4)*d+4*P+B+(-32)*v+(-4)*s+(-4)*z+4*a+8*(k+4*v)/\0<=-4194304+21*(k+4*v)+(-84)*v+(-4)*o+4*e+(-24)*s+5*a+11*d+(-4)*z+74*p+(-8)*b+4*y+3*P+(-2)*R+h+(-2)*j/\0<=-71303168+(960)*p+(-576)*v+(-64)*z+(-448)*b+(64)*a+(144)*(k+4*v)+(84)*R+(64)*j+(128)*P+(17)*B+(-136)*s/\0<=-4194304+44*p-32*v-4*z-12*b+4*a+8*(k+4*v)+4*R+4*j+8*P+B-8*s)):=by
 intro first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 aIp bonus67b vc avK zero cap tr de Di den
 have extra0:=aIp .nr6_g4_0 (.nr6_g4_0 lv)
 have p79uDgQ0:=aIp .p79uDgQ0 (.p79uDgQ0 lv)
 have low:=uc2 false
 have high:=uc2 true
 have gainuDgQB0:=aIp .bill80xuDgQB0 (.bill80xuDgQB0 lv)
 clear uc2 aIp
 simp only[slit72,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,adh,
  ite_false,ite_true,Tag.zero,Tag.FL,Tag.limit,ufS,ue7,grade,ufq,VG.cap,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at *
 omega
theorem lLG {flag active deeper top:Bool} {tier:acb} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ} :atr .nr flag active true true false false deeper top tier k l s a d j z p b y R v B u e o h P T m D E V fo bd (adh .nr flag B D) ((0<=-6291456+131*p+(-6)*o+(-1)*R+(-6)*j+4*y+22*d+6*P+(-152)*v+(-44)*s+(-10)*z+(-15)*b+11*a+h+38*(k+4*v)+6*e/\0<=-29360128+320*p+(-16)*o+4*R+(-2)*j+12*y+32*d+16*P+3*B+(-144)*v+(-52)*s+(-16)*z+(-100)*b+19*a+3*h+68*(k+4*v)+16*e/\0<=4*p+6*j+4*y+12*u+(-10)*d+6*fo+4*v+(-4)*s+(-4)*z+5*a+h/\0<=17*p+(-1)*z+(-6)*b+a+2*(k+4*v)+2*e+(-2)*o+2*R+(-2)*j+y+8*u+4*d+3*P+4*fo+-3145728)):=by
 intro first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 aIp bonus67b vc avK zero cap tr de Di den
 have price77DgR:=aIp .price77DgR .price77DgR
 have extra0:=aIp .nr6_s1_0 .nr6_s1_0
 have low:=uc2 false
 have high:=uc2 true
 clear uc2 aIp
 simp only[slit72,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,adh,
  ite_false,ite_true,Tag.zero,Tag.FL,Tag.limit,ufS,ue7,grade,ufq,VG.cap,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at *
 omega
theorem lLH {flag active deeper top:Bool} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ} :atr .nr flag active true true false true deeper top .two k l s a d j z p b y R v B u e o h P T m D E V fo bd (adh .nr flag B D) ((0<=-4194304+74*p+(-4)*o+(-2)*R+(-2)*j+4*y+11*d+3*P+(-84)*v+(-24)*s+(-4)*z+(-8)*b+5*a+h+21*(k+4*v)+4*e/\0<=-29360128+320*p+(-16)*o+4*R+(-2)*j+12*y+32*d+16*P+3*B+(-144)*v+(-52)*s+(-16)*z+(-100)*b+19*a+3*h+68*(k+4*v)+16*e/\0<=16*p+2*j+4*y+4*u+(-2)*d+2*fo+(-16)*v+(-8)*s+(-4)*z+5*a+h+4*(k+4*v)/\0<=16*p+(-16)*v+(-4)*z+5*a+1*h+4*(k+4*v)+(-2)*j+4*y+8*u+4*d+4*fo+(-8)*s/\0<=-6291456+131*p-152*v-10*z-15*b+11*a+h+38*(k+4*v)+6*e-6*o-R-6*j+4*y+22*d+6*P-44*s/\0<=16*p+(-16)*v+(-2)*z+3*a+h+4*(k+4*v)+2*e+(-2)*o+(-2)*R+(-2)*j+4*y+6*u+7*d+2*P+3*fo+(-6)*s+-2097152/\0<=4*p-4*v-z+a+(k+4*v)+d+P-2*s)):=by
 intro first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 aIp bonus67b vc avK zero cap tr de Di den
 have price77DgS:=aIp .price77DgS .price77DgS
 have extra0:=aIp .nr6_s2_0 .nr6_s2_0
 have low:=uc2 false
 have high:=uc2 true
 have c75:=aIp .c75gS .c75gS
 have zDgJ0:=aIp .b81uDgJ0 (.b81uDgJ0 rfl)
 clear uc2 aIp
 simp only[slit72,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,adh,
  ite_false,ite_true,Tag.zero,Tag.FL,Tag.limit,ufS,ue7,grade,ufq,VG.cap,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at *
 omega
theorem lLI {flag active aao even deeper top:Bool} {tier:acb} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ} :atr .nr flag active true false aao even deeper top tier k l s a d j z p b y R v B u e o h P T m D E V fo bd (adh .nr flag B D) ((0<=-54525952+1136*p+(-52)*o+(-12)*R+(-34)*j+68*y+172*d+36*P+(-1288)*v+(-376)*s+(-84)*z+(-136)*b+101*a+17*h+322*(k+4*v)+52*e/\0<=-12582912+144*p+(-4)*o+(-8)*R+10*j+20*y+12*d+8*P+2*B+(-96)*v+(-40)*s+(-8)*z+12*b+13*a+5*h+36*(k+4*v)+4*e/\0<=-20971520+240*p+(-8)*o+8*R+(-2)*j+12*y+40*d+28*P+3*B+(-192)*v+(-68)*s+(-24)*z+(-36)*b+27*a+3*h+64*(k+4*v)+8*e/\0<=74*p+(-84)*v+(-4)*z+(-8)*b+5*a+1*h+21*(k+4*v)+4*e+(-4)*o+(-2)*R+(-2)*j+4*y+11*d+3*P+(-24)*s+ -4194304/\0<=20*p+(-24)*v+(-1)*z+a+6*(k+4*v)+2*j+(-8)*s/\0<=-8388608+(56)*p+(-48)*v+(-4)*z+(-12)*b+(6)*a+(2)*h+(12)*(k+4*v)+(4)*e+(-4)*o+(-4)*R+(8)*y+(12)*d+(4)*P+(1)*B+(-8)*s+(-4)*E/\0<=0+8*p-8*v-z+a+2*(k+4*v)+2*j-2*d+2*P-4*s/\0<=0+4*p-4*v-z+a+(k+4*v)+d+P-2*s)):=by
 intro first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 aIp bonus67b vc avK zero cap tr de Di den
 have price77DgT:=aIp .price77DgT .price77DgT
 have p79uDgT0:=aIp .p79uDgT0 .p79uDgT0
 have low:=uc2 false
 have high:=uc2 true
 have gainuDgTTb:=aIp .bill80xuDgTTb0 .bill80xuDgTTb0
 have gainuDgTTa:=aIp .bill80xuDgTTa0 .bill80xuDgTTa0
 clear uc2 aIp
 simp only[slit72,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,adh,
  ite_false,ite_true,Tag.zero,Tag.FL,Tag.limit,ufS,ue7,grade,ufq,VG.cap,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at *
 omega
theorem lLJ {flag active pure aao even deeper top:Bool} {tier:acb} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ} :atr .nr flag active false pure aao even deeper top tier k l s a d j z p b y R v B u e o h P T m D E V fo bd (adh .nr flag B D) ((0<=-2097152+32*p+(-2)*o+(-2)*R+2*j+4*y+2*d+2*P+(-32)*v+(-10)*s+(-2)*z+(-8)*b+3*a+h+8*(k+4*v)+2*e/\0<=-4194304+72*p+(-4)*o+(-4)*R+2*j+4*y+8*d+8*P+(-28)*v+(-16)*s+(-4)*z+(-28)*b+5*a+h+12*(k+4*v)+4*e/\0<=-4194304+40*p+4*R+B+(-48)*v+(-8)*s+(-4)*z+4*a+12*(k+4*v)/\0<=24*p+(-16)*v+(-8)*b+4*(k+4*v)+4*R+4*d+4*P+B+-4194304)):=by
 intro first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 aIp bonus67b vc avK zero cap tr de Di den
 have p78uDgU0:=aIp .p78uDgU0 .p78uDgU0
 have low:=uc2 false
 have high:=uc2 true
 clear uc2 aIp
 simp only[slit72,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,adh,
  ite_false,ite_true,Tag.zero,Tag.FL,Tag.limit,ufS,ue7,grade,ufq,VG.cap,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at *
 omega
set_option maxHeartbeats 16000000 in
theorem jR4 (c:Tag) (flag active flat pure aao even deeper top:Bool) (tier:acb) (k l s a d j z p b y R v B u e o h P T m D E V fo bd tg cg:ℤ)
    (first:0<=grade c k l s a d j z p b y P R v T
     (c.FL.cap ((B-2097152)/2+2*T) m R) (slit72 c (c.limit B D m) (a+2*R-(k+4*v)/2) (m+R-D)))
    (snd:0<=ue7 c k l s a d j z p b y P R v T
     (c.FL.cap ((B-2097152)/2+2*T) m R) (c.limit B D m))
    (payoff:0<=ufS c k l s a d j z p b y P R v T
     (c.FL.cap ((B-2097152)/2+2*T) m R) (c.limit B D m))
    (bonus:0<=ufP c flag k l s a d j z p b y P R v T
     V (c.limit B D m) (adh c flag B D))
    (bonus64:0<=ufT c flag active k l s a d j z p b y P R v T
     V (c.limit B D m) (adh c flag B D) E)
    (bonus65:0<=ufK c flag active k l s a d j z p b y P R v T
     V (c.limit B D m) (adh c flag B D) E)
    (bonus66:0<=ufb c flag active k l s a d j z p b y P R v T
     V (c.limit B D m) (adh c flag B D) E)
    (bonus66b:0<=ufp c flag active k l s a d j z p b y P R v T
     V (c.limit B D m) (adh c flag B D) E)
    (bonus67:0<=ufH c flag flat k l s a d j z p b y P R v T
     V (c.limit B D m) (adh c flag B D) ((B-2097152-4*T)/4))
    (bonus68:0<=ufQ c flag flat pure k l s a d j z p b y P R v T
     V (c.limit B D m) (adh c flag B D) ((B-2097152-4*T)/4))
    (bonus69:0<=ufi c flag flat pure aao even k l s a d j z p b y P R v T
     V (c.limit B D m) (adh c flag B D) ((B-2097152-4*T)/4) E (2*u))
    (ufk:0<=ufL c flag flat pure aao even k l s a d j z p b y P R v T
     V (c.limit B D m) (adh c flag B D) ((B-2097152-4*T)/4) E (2*u))
    (uc2:∀ alt,0<=ufY c flag active flat pure aao even alt deeper top tier k l s a d j z p b y P R v T V (c.limit B D m) (adh c flag B D) ((B-2097152-4*T)/4) E (2*u))
    (aIp:∀ n,aeG n c flag active flat pure aao even deeper top tier->0<=ufq n k l s a d j z p b y P R v T V (c.limit B D m) (bhG c flag B D ((e-(k+4*v))/2) ((k+4*v)-2*a-4*R)) ((B-2097152-4*T)/4) E (u+bd) (a+h-2*j))
    (bonus67b:0<=ufh c flag active k l s a d j z p b y P R v T
     V (c.limit B D m) (adh c flag B D) E)
    (vc:V<=c.FL.cap ((B-2097152)/2+2*T) m R)
    (fo79:o=j+2*y)
    (fee79:c=.nr->cVu tg a cg o j fo e (4*V-4*a-4*R+2*(k+4*v)+2*e-4*D))
    (hiPass671:c=.pb->4*(V-R+1048576)<=max (ccO tg a cg o j fo e-4*o) (4*R+4*m))
    (pbUPass78:c=.pb->(j+T-a)%2=0)
    (strongZ78:c=.pb->2*V<=4*T+max (min (min (k+4*v-2) (e-2)) (if (k+4*v-2*a-4*R)%4=2 then k+4*v-2 else k+4*v-4)-2*o-2*R) (2*m))
    (zero:c.zero=true->m=u-y) (cap:4*(m+y)<=a+h-2*j) (tr:R=T+524288) (de:2*D=e-2*o) (Di:l=1048576+o-e) (den:fo=d+2*bd):
    (c.zero=true->urg c.FL k l s a d j z p b y R v B u e o E tg cg fo) /\
    (c.zero=false->egB k l s a d j z p b y R v B h P E u e o fo tg cg):=by
 have avK:c=.pb->2*V<=4*T+max (k+4*v-2*o-2*R-2) (2*m):=by
  intro hpb
  have hs:=strongZ78 hpb
  clear*-hs
  omega
 cases c
 all_goals simp only [Tag.zero,Tag.FL,Bool.true_eq_false,Bool.false_eq_true,urg,egB,false_implies,true_implies,and_true,true_and]
 case pa =>
  cases flag
  ·have res:=lLL first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 aIp bonus67b vc avK zero cap tr de Di den
   exact(Or.inl res)
  ·rcases lLM first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 aIp bonus67b vc avK zero cap tr de Di den with res|res
   ·exact(Or.inr (Or.inl res))
   ·exact(Or.inr (Or.inr (Or.inl res)))
 case pb =>
  have pvFinal671:(0<=-11+2*tg+(-1)*cg+(-2)*o+(-1)*(4*(V-R+1048576))\/0<=-4+4*cg+(-4)*j+(-1)*(4*(V-R+1048576))+8*fo\/0<=-8+4*tg+(-4)*a+(-1)*(4*(V-R+1048576))\/0<=-8388608+2*e+(-4)*o+(-1)*(4*(V-R+1048576))\/0<=4*R+(-4)*y+4*u+(-1)*(4*(V-R+1048576))):=by
   have vl:=hiPass671 rfl
   have mz:=zero rfl
   unfold ccO at vl
   clear*-vl mz
   omega
  have tail678:0<=-4194304+16*p+(-16)*v+4*(k+4*v)+8*j+4*y+(-4)*d+2*(4*(V-R+1048576)):=by
   have MS:=aIp .extra76gZ .extra76gZ
   simp only [ufq] at MS
   clear*-tr MS
   omega
  rcases lLN first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 aIp bonus67b vc avK zero cap tr de Di den with res|res
  ·exact(Or.inr (Or.inr (Or.inr (Or.inl ⟨4*(V-R+1048576),pvFinal671,tail678,res⟩))))
  ·exact(Or.inr (Or.inr (Or.inr (Or.inr ⟨4*(V-R+1048576),pvFinal671,tail678,res⟩))))
 case qa =>
  cases flat
  ·rcases lLO first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 aIp bonus67b vc avK zero cap tr de Di den with res|res|res|res
   ·exact(Or.inl res)
   ·exact(Or.inr (Or.inl res))
   ·exact(Or.inr (Or.inr (Or.inl res)))
   ·exact(Or.inr (Or.inr (Or.inr (Or.inl res))))
  ·rcases lLP first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 aIp bonus67b vc avK zero cap tr de Di den with res|res|res|res
   ·exact(Or.inl res)
   ·exact(Or.inr (Or.inl res))
   ·exact(Or.inr (Or.inr (Or.inl res)))
   ·exact(Or.inr (Or.inr (Or.inr (Or.inl res))))
 case qb =>
  have res:=lLQ first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 aIp bonus67b vc avK zero cap tr de Di den
  exact(Or.inr (Or.inr (Or.inr (Or.inr res))))
 case lg =>
  have res:=lLm first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 aIp bonus67b vc avK zero cap tr de Di den
  exact res
 case ea =>
  have res:=lLi first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 aIp bonus67b vc avK zero cap tr de Di den
  exact(Or.inl res)
 case eb =>
  have res:=lLj first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 aIp bonus67b vc avK zero cap tr de Di den
  exact(Or.inr res)
 case ag3 =>
  have res:=lKY first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 aIp bonus67b vc avK zero cap tr de Di den
  exact res
 case ha =>
  cases flag
  ·have res:=lLS first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 aIp bonus67b vc avK zero cap tr de Di den
   exact(Or.inr (Or.inl res))
  ·have res:=lLR first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 aIp bonus67b vc avK zero cap tr de Di den
   exact(Or.inl res)
 case hb =>
  have res:=lKW first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 aIp bonus67b vc avK zero cap tr de Di den
  exact(Or.inr (Or.inr res))
 case four =>
  cases flag
  ·have res:=lLl first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 aIp bonus67b vc avK zero cap tr de Di den
   exact(Or.inr (Or.inr res))
  ·rcases lLk first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 aIp bonus67b vc avK zero cap tr de Di den with res|res
   ·exact(Or.inl res)
   ·exact(Or.inr (Or.inl res))
 case aaD =>
  cases active
  ·have res:=lLf first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 aIp bonus67b vc avK zero cap tr de Di den
   exact(Or.inl res)
  ·cases flag
   ·have res:=lLg first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 aIp bonus67b vc avK zero cap tr de Di den
    exact(Or.inr (Or.inl res))
   ·have res:=lLh first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 aIp bonus67b vc avK zero cap tr de Di den
    exact(Or.inr (Or.inr res))
 case np =>
  have res:=lLo first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 aIp bonus67b vc avK zero cap tr de Di den
  exact(Or.inl res)
 case nq =>
  cases flat
  ·have res:=lLp first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 aIp bonus67b vc avK zero cap tr de Di den
   exact(Or.inr (Or.inl res))
  ·cases pure
   ·cases even
    ·have res:=lLy first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 aIp bonus67b vc avK zero cap tr de Di den
     exact(Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl res)))))))))))))))
    ·have res:=lLx first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 aIp bonus67b vc avK zero cap tr de Di den
     exact(Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl res))))))))))))))
   ·cases aao
    ·cases even
     ·have res:=lLu first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 aIp bonus67b vc avK zero cap tr de Di den
      exact(Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl res))))))))))
     ·cases tier
      ·have res:=lLv first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 aIp bonus67b vc avK zero cap tr de Di den
       exact(Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl res))))))))))))
      ·have res:=lLw first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 aIp bonus67b vc avK zero cap tr de Di den
       exact(Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl res)))))))))))))
      ·have res:=hOY (by trivial) first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 aIp bonus67b vc avK zero cap tr de Di den
       exact(Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl res)))))))))))
      ·have res:=hOY (by trivial) first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 aIp bonus67b vc avK zero cap tr de Di den
       exact(Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl res)))))))))))
    ·cases even
     ·have res:=lLq first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 aIp bonus67b vc avK zero cap tr de Di den
      exact(Or.inr (Or.inr (Or.inl res)))
     ·cases deeper
      ·cases tier
       ·have res:=lLt first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 aIp bonus67b vc avK zero cap tr de Di den
        exact(Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl res)))))))))
       ·have res:=fuZ (by trivial) first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 aIp bonus67b vc avK zero cap tr de Di den
        exact(Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl res))))))))
       ·have res:=fuZ (by trivial) first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 aIp bonus67b vc avK zero cap tr de Di den
        exact(Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl res))))))))
       ·have res:=fuZ (by trivial) first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 aIp bonus67b vc avK zero cap tr de Di den
        exact(Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl res))))))))
      ·cases top
       ·cases tier
        ·have res:=lLr first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 aIp bonus67b vc avK zero cap tr de Di den
         exact(Or.inr (Or.inr (Or.inr (Or.inr (Or.inl res)))))
        ·have res:=fuX (by trivial) first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 aIp bonus67b vc avK zero cap tr de Di den
         exact(Or.inr (Or.inr (Or.inr (Or.inl res))))
        ·have res:=fuX (by trivial) first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 aIp bonus67b vc avK zero cap tr de Di den
         exact(Or.inr (Or.inr (Or.inr (Or.inl res))))
        ·have res:=fuX (by trivial) first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 aIp bonus67b vc avK zero cap tr de Di den
         exact(Or.inr (Or.inr (Or.inr (Or.inl res))))
       ·cases tier
        ·have res:=lLs first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 aIp bonus67b vc avK zero cap tr de Di den
         exact(Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl res)))))))
        ·have res:=fuY (by trivial) first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 aIp bonus67b vc avK zero cap tr de Di den
         exact(Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl res))))))
        ·have res:=fuY (by trivial) first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 aIp bonus67b vc avK zero cap tr de Di den
         exact(Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl res))))))
        ·have res:=fuY (by trivial) first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 aIp bonus67b vc avK zero cap tr de Di den
         exact(Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl res))))))
 case nr =>
  cases flat
  ·have res:=lLJ first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 aIp bonus67b vc avK zero cap tr de Di den
   exact(Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl res))))))))))))))))))))))))))
  ·cases pure
   ·have res:=lLI first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 aIp bonus67b vc avK zero cap tr de Di den
    exact(Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl res)))))))))))))))))))))))))
   ·cases aao
    ·cases even
     ·have res:=lLG first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 aIp bonus67b vc avK zero cap tr de Di den
      exact(Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl res)))))))))))))))))))))))
     ·cases tier
      ·have res:=lLH first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 aIp bonus67b vc avK zero cap tr de Di den
       exact(Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl res))))))))))))))))))))))))
      ·have res:=fu0 (by trivial) first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 aIp bonus67b vc avK zero cap tr de Di den
       exact(Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl res))))))))))))))))))))))
      ·have res:=fu0 (by trivial) first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 aIp bonus67b vc avK zero cap tr de Di den
       exact(Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl res))))))))))))))))))))))
      ·have res:=fu0 (by trivial) first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 aIp bonus67b vc avK zero cap tr de Di den
       exact(Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl res))))))))))))))))))))))
    ·cases even
     ·have res:=lLz first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 aIp bonus67b vc avK zero cap tr de Di den
      exact(Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl res))))))))))))))))
     ·cases deeper
      ·have res:=lLA first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 aIp bonus67b vc avK zero cap tr de Di den
       have dy79:cg<=0\/4*o+4*cg-4-4*j+8*fo<=2*o+2*tg-cg-11\/4*o+4*cg-4-4*j+8*fo<=4*o+4*tg-8-4*a\/4*o+4*cg-4-4*j+8*fo<=2*e-8388608\/4*o+4*cg-4-4*j+8*fo+4*a+4*R-2*(k+4*v)-4*o<=a+h-2*o:=by
        have dy:=fee79 rfl
        have vh:V<=m:=vc
        unfold cVu at dy
        clear*-dy vh cap de fo79
        omega
       exact(Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨dy79,res⟩)))))))))))))))))
      ·cases top
       ·cases tier
        ·have res:=lLC first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 aIp bonus67b vc avK zero cap tr de Di den
         exact(Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl res))))))))))))))))))
        ·have res:=lLB first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 aIp bonus67b vc avK zero cap tr de Di den
         exact(Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl res))))))))))))))))))
        ·have res:=lLD first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 aIp bonus67b vc avK zero cap tr de Di den
         have dy79:cg<=0\/4*o+4*cg-4-4*j+8*fo<=2*o+2*tg-cg-11\/4*o+4*cg-4-4*j+8*fo<=4*o+4*tg-8-4*a\/4*o+4*cg-4-4*j+8*fo<=2*e-8388608\/4*o+4*cg-4-4*j+8*fo+4*a+4*R-2*(k+4*v)-4*o<=a+h-2*o:=by
          have dy:=fee79 rfl
          have vh:V<=m:=vc
          unfold cVu at dy
          clear*-dy vh cap de fo79
          omega
         exact(Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨dy79,res⟩)))))))))))))))))))
        ·have res:=lLE first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 aIp bonus67b vc avK zero cap tr de Di den
         exact(Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl res))))))))))))))))))))
       ·have res:=lLF first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 aIp bonus67b vc avK zero cap tr de Di den
        have dy79:cg<=0\/4*o+4*cg-4-4*j+8*fo<=2*o+2*tg-cg-11\/4*o+4*cg-4-4*j+8*fo<=4*o+4*tg-8-4*a\/4*o+4*cg-4-4*j+8*fo<=2*e-8388608\/4*o+4*cg-4-4*j+8*fo+4*a+4*R-2*(k+4*v)-4*o<=a+h-2*o:=by
         have dy:=fee79 rfl
         have vh:V<=m:=vc
         unfold cVu at dy
         clear*-dy vh cap de fo79
         omega
        exact(Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨dy79,res⟩)))))))))))))))))))))
 case ns =>
  have res:=lLK first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 aIp bonus67b vc avK zero cap tr de Di den
  exact(Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr res))))))))))))))))))))))))))
set_option maxHeartbeats 1800000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
attribute [local irreducible] jF
private theorem hxO (p:K[X]) (pn:p≠0):ji p≠0:=
 fun z=>pn ((IsFractionRing.injective K[X] E) (by simpa [ji] using z))
private noncomputable def uob (u:G):Finset L:=
 (ratModel u).num.roots.toFinset∪(ratModel u).denom.roots.toFinset
private theorem u3G (u:E) (un:u≠0) (s:Finset L) (h:uob (ext u)⊆s):
  (∑ x∈s,ord x (ext u))=jO u:=by
 rw[ujp _ _ (Finset.subset_union_left.trans h) (Finset.subset_union_right.trans h)]
 exact uec jK u un
theorem lqP {D:kA} {s:pX D}
    {p q:K[X]} {R T:E} (A:CQ s p q R T)
    (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
    (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0) (r:K[X])
    (p2:p^2=(D.gj 2*D.gj 0).derivative)
    (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
    (Rn:R≠0) (Tn:T≠0) (Φn:A.ag5 B≠0)
    (norm:(D.f1.map ji).eval (Ec s)/ji (D.gj 2)=
     (ji jF)^3*R^4+(ji jF)^4*T^4)
    (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<537681)
    (cap: ∀ i,D.k i<=3)
    (aij: ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
     D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
    {c:Tag} {v w:G} (j:Pass A r c v w):
    let k:=jO (PE p q r)-4*(D.n3:ℤ)
    let l:= -jO (Uy s q r)
    let OY:ℤ:=A.aUw B
    let i:ℤ:=(D.n0+D.n1:ℕ)
    let a:ℤ:=(D.gj 2).natDegree
    let d:=jO B.next
    let o:=jO A.lU.next
    let b:ℤ:=D.n1
    let z:ℤ:=(sY.denominator (D.gj 2)).natDegree
    let y:ℤ:=A.lU.den.natDegree
    0<=ufS c k l OY a d o z i b y (jO A.P) (jO R) D.n3 (jO T)
     (c.FL.cap ((CQ.aea D s-2097152)/2+2*jO T) (height A) (jO R))
     (c.limit (CQ.aea D s) (distance A) (height A)):=by
  let k:=PE p q r
  let u:=Uy s q r
  let a:=ji (D.gj 2)
  let Φ:=ext (A.ag5 B)
  let pΦ:=(ratModel Φ).denom.roots.toFinset
  let S₁:=uob (ext k)∪uob (ext u)
  let S₂:=uob (ext B.next)∪(uob (ext A.P)∪uob (ext a))
  let alW:=((D.gj 2).map jK).roots.toFinset
  let S₃:=(pΦ∪uil D)∪((ui8 D∪alW)∪uob (ext A.lU.next))
  let den:=ji A.lU.den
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
  have cc:uil D⊆set:=Finset.subset_union_right.trans (Finset.subset_union_left.trans c₃);have co:ui8 D∪alW⊆set:=Finset.subset_union_left.trans (Finset.subset_union_right.trans c₃);have cl:uob (ext A.lU.next)⊆set:=Finset.subset_union_right.trans (Finset.subset_union_right.trans c₃);have ks:=u3G k (ukF s p q r p2 q2 r2) set ck
  have us:=u3G u (ukT s p0 q r q2 r2) set cu;have fs:=u3G B.next B.next_ne set cf;have ts:=uxK Φ set ct;have three:=uo9 D cap set cc
  have slots:=umP D set;have asum:=u3G a (hxO _ D.GV) set ca
  have asum':(∑ x∈set,ord x (ext a))=((D.gj 2).natDegree:ℤ):=by
   dsimp only[a] at asum
   rw[spatialDegree_algebraMap] at asum
   exact asum
  let z:ℤ:=(sY.denominator (D.gj 2)).natDegree
  let odd (x:L):=ord x (ext a)%2
  have osum:(∑ x∈set,odd x)=z:=by
   have h:=unq jK (D.gj 2) D.GV set
    (Finset.subset_union_right.trans co)
   unfold z
   rw[h,Nat.cast_sum]
   apply Finset.sum_congr rfl
   intro x _
   dsimp only[odd,a]
   rw[LD];omega
  let b:=TN D
  have bs:(∑ x∈set,b x)=(D.n1:ℤ):=urE D set (Finset.subset_union_left.trans co);have ls:=u3G A.lU.next A.lU.next_ne _ cl
  let OY (x:L):=((-ord x Φ).toNat:ℤ)
  have zs:(∑ x∈set,OY x)=((A.aUw B):ℤ):=by
   dsimp only[OY]
   rw[<- Nat.cast_sum,ts]
   rfl
  have pn (x:L):OY x=max 0 (-ord x Φ):=by dsimp only[OY];omega
  let val (x:L):=ord x (ext k)-4*PA D x
  have vs:(∑ x∈set,val x)=jO k-4*(D.n3:ℤ):=by
   dsimp only[val]
   rw[Finset.sum_sub_distrib,<- Finset.mul_sum,ks,three]
  have ds:(∑ x∈set,ord x (ext den))=(A.lU.den.natDegree:ℤ):=by
   have h:=u3G den (hxO _ A.lU.abU) set cd
   dsimp only[den] at h
   rwa [spatialDegree_algebraMap] at h
  have dv:(∑ x∈set,ord x v)=jO v:=
   ujp v set (Finset.subset_union_left.trans cv) (Finset.subset_union_right.trans cv)
  have dw:(∑ x∈set,ord x w)=jO w:=
   ujp w set (Finset.subset_union_left.trans cw) (Finset.subset_union_right.trans cw)
  have ps:(∑ x∈set,ord x (ext A.P))=jO A.P:=by
   by_cases h:A.P=0
   ·rw[ujp _ _ (Finset.subset_union_left.trans cp) (Finset.subset_union_right.trans cp),
      h,map_zero]
    simp[jO]
   exact u3G A.P h set cp
  have row (x:L) (_:x∈set):
    0<=ufS c (val x) (-ord x (ext u)) (OY x) (ord x (ext a)) (ord x (ext B.next))
     (ord x (ext A.lU.next)) (odd x) (Fb D x) (b x) (ord x (ext den))
     (ord x (ext A.P)) (ord x (ext R)) (PA D x) (ord x (ext T)) (ord x v) (ord x w):=by
   obtain⟨e,m,π₀,rw₀⟩:=site A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap aij x j
   rw[pn]
   exact drP rw₀ (al9 A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap aij x j)
  have cost:=Finset.sum_nonneg row;have form:=lV5 c set val (fun x=> -ord x (ext u)) OY (fun x=>ord x (ext a))
     (fun x=>ord x (ext B.next)) (fun x=>ord x (ext A.lU.next)) odd (Fb D) b
     (fun x=>ord x (ext den)) (fun x=>ord x (ext A.P)) (fun x=>ord x (ext R)) (PA D)
     (fun x=>ord x (ext T)) (fun x=>ord x v) (fun x=>ord x w)
  rw[form,vs,Finset.sum_neg_distrib,us,zs,asum',fs,ls,osum,bs,ds,ps,rs,three,tsT,dv,dw] at cost
  exact lV4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cost slots j.vc j.lc
end
end ProximityPrize.SubmissionBinaryLower.ubQ.KV
namespace ProximityPrize.SubmissionBinaryLower.ubQ.CQ
open Polynomial ubl lY Fl Hv
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 850000
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
variable {D:kA} {s:pX D} {p q:K[X]} {R T:E}
private theorem egG (v:K[X]) (vn:v≠0):ji v≠0:=
 fun z=>vn ((IsFractionRing.injective K[X] E) (by simpa using z))
theorem mGI (A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
  (bn:D.gj 1≠0) (hp:A.P=0):
  ((D.gj 2).natDegree:ℤ)+((D.gj 1).natDegree-2097152:ℤ)=
   3*jO A.lU.next-2*jO B.next:=by
 obtain⟨k,kn,_,_,_,hy,_⟩:=A.u1t B hp
 have mn:jF≠0:=by
  intro z;have h:=UZ;rw[z,natDegree_zero] at h;omega
 have yn:ji A.Y≠0:=
  egG _ (uic (c:=C A.eta) A.lU.coprime).ne_zero
 have fn:St D=A.lU.next^2*ji A.Y:=A.lU.factor
 have degree:=congrArg jO fn
 unfold St at degree
 rw[ufz (egG _ (mul_ne_zero D.GV bn)) (egG _ mn),
   EU (pow_ne_zero 2 A.lU.next_ne) yn,El A.lU.next_ne,
   spatialDegree_algebraMap,natDegree_mul D.GV bn,spatialDegree_algebraMap,UZ] at degree
 have snd:=B.factor
 rw[hy,map_mul,map_pow] at snd
 have sec:=congrArg jO snd
 have cn:=egG _ (C_ne_zero.mpr kn)
 rw[EU (pow_ne_zero 2 B.next_ne) (mul_ne_zero (pow_ne_zero 4 cn) yn),
  EU (pow_ne_zero 4 cn) yn,El B.next_ne,
  El cn,spatialDegree_algebraMap,natDegree_C] at sec
 omega
end ProximityPrize.SubmissionBinaryLower.ubQ.CQ
namespace ProximityPrize.SubmissionBinaryLower.ubQ
section
open Polynomial ubl lY Fl Hv
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
section
set_option maxHeartbeats 1950000
set_option maxRecDepth 6200
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
attribute [local irreducible] jF
private theorem nz (p:K[X]) (pn:p≠0):ji p≠0:=
 fun z=>pn ((IsFractionRing.injective K[X] E) (by simpa [ji] using z))
private theorem im5 {D:kA} {s:pX D} {p q:K[X]} {R T:E}
 (A:CQ s p q R T)
 (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
 (od:jO (Hj A.lU.next)=jO B.next+2*(B.den.natDegree:ℤ)):
 let u:ℤ:=max B.num.natDegree B.den.natDegree
 let d:=jO B.next
 let j:=jO A.lU.next
 let fo:=jO (Hj A.lU.next)
 (0<=4*u+2*d+(-1)*j\/0<=2*fo+2+(-1)*j):=by
 have a4M:(Polynomial.X+(C A.eta)^2*Polynomial.X^2:K[X]).natDegree<=2:=by
  refine(natDegree_add_le _ _).trans (max_le ?_ (natDegree_mul_le.trans ?_))
  ·rw[natDegree_X];decide
  ·rw[natDegree_pow,natDegree_C,natDegree_pow,natDegree_X]
 have ht:(Kr (C A.eta) B.num B.den).natDegree<=
   max (4*B.num.natDegree) (4*B.den.natDegree+2):=by
  unfold Kr
  refine(natDegree_add_le _ _).trans (max_le_max ?_ (natDegree_mul_le.trans ?_))
  ·rw[natDegree_pow]
  ·rw[natDegree_pow];omega
 have eq:=A.ei2 B
 dsimp only
 omega
private theorem fJF (f:E) (ne:f≠0)
 (h:rationalDerivative f≠0->jO (rationalDerivative f)+1<jO f) :
 jO f%2=0:=by
 let X₀:=ji (Polynomial.X:K[X])
 have xe:X₀≠0:=nz _ Polynomial.X_ne_zero
 have xd:jO X₀=1:=by dsimp only[X₀];rw[spatialDegree_algebraMap,natDegree_X];rfl
 have sq:X₀*rationalDerivative f+f=(awj f)^2:=by
  have q:f=(awj f)^2+X₀*rationalDerivative f:=utC f
  linear_combination q+(X₀*rationalDerivative f)*CharTwo.two_eq_zero (R:=E)
 have deg:jO (X₀*rationalDerivative f+f)=jO f/\X₀*rationalDerivative f+f≠0:=by
  by_cases hn:rationalDerivative f=0
  ·simpa only [hn,mul_zero,zero_add] using And.intro (rfl:jO f=jO f) ne
  have w:=usV (mul_ne_zero xe hn) ne (by rw[EU xe hn,xd,add_comm];exact h hn)
  exact⟨w.2,w.1⟩
 rw[sq] at deg
 have e:awj f≠0:=fun z=>deg.2 (by rw[z,zero_pow (by decide:(2:ℕ)≠0)])
 rw[<-deg.1,El e]
 omega
private theorem fEW {D:kA} (s:pX D) (i:Fin 3)
 (gi:D.gj i≠0) (c t a:ℤ)
 (dc:c=max 0 (jO (Ec s)-1048575)) (ta:a<=t)
 (bd:2*((D.Pj i).natDegree:ℤ)<=t-a+((D.gj i).natDegree:ℤ)+1048574)
 (da:((D.gj i).natDegree:ℤ)%2=a%2) :
 a+c<=t\/(a+c)%2=1:=by
 by_cases hh:a+c<=t
 ·exact Or.inl hh
 right
 have high:1048575<jO (Ec s):=by omega
 have vn:Ec s≠0:=fun z=>by
  rw[z,show jO (0:E)=0 by simp[jO]] at high
  omega
 have h:=fJF (ji (D.gj i)*Ec s) (mul_ne_zero (nz _ gi) vn) (by
  intro _
  rw[us8 s i,EU (nz _ gi) vn,spatialDegree_algebraMap,spatialDegree_algebraMap]
  have e:((D.Pj i).comp (Polynomial.X^2)).natDegree=2*(D.Pj i).natDegree:=ujX _
  omega)
 rw[EU (nz _ gi) vn,spatialDegree_algebraMap] at h
 omega
private theorem imb {D:kA} (s:pX D) (bn:D.gj 1≠0)
 (t a h c:ℤ) (dt:t=(D.W_F:ℤ)-5242874) (da:a=(D.gj 2).natDegree)
 (dh:h=((D.gj 1).natDegree:ℤ)-2097152) (dc:c=max 0 (jO (Ec s)-wY))
 (ta:a<=t) (th:h+2<=t) :
 (a+c<=t\/(a+c)%2=1)/\(h+2+c<=t\/(h+2+c)%2=1):=by
 change c=max 0 (jO (Ec s)-1048575) at dc
 constructor
 ·refine fEW s 2 D.GV c t a dc ta ?_ (by omega)
  have h₀:=D.ulA 2
  change 2*(D.Pj 2).natDegree<=D.W_F-4194300 at h₀
  omega
 ·refine fEW s 1 bn c t (h+2) dc th ?_ (by omega)
  have h₁:=D.ulA 1
  change 2*(D.Pj 1).natDegree<=D.W_F-2097150 at h₁
  omega
open lY.kA in
private theorem jbH {D:kA} (S:pX D)
  (q r:K[X]) (qn:q≠0) (un:Uy S q r≠0)
  (degq:(q.natDegree:ℤ)=1048576+jO (Hj (St D)))
  (capr:(r.natDegree:ℤ)<=(D.W_F:ℤ)-5242874+3*wY-1) :
  let φ:=jO (Hj (St D))
  let t:=(D.W_F:ℤ)-5242874
  let ε:=max 0 (jO (Ec S)-wY)
  let E₀:=jO (ji q*Uy S q r)
  ε<=0\/2*φ+2*ε-2<=φ+t-4\/2*φ+2*ε-2<=E₀:=by
 have Mn:ji jF≠0:=nz _ (fun z=>by
  have h:=UZ
  rw[z,natDegree_zero] at h
  omega)
 let v:=Ec S
 let p:=ji r+ji q*v^2
 have pn:p≠0:=fun z=>un (by change p/(ji jF)^2=0;rw[z,zero_div])
 have de:jO (ji q*Uy S q r)=
   (q.natDegree:ℤ)+jO p-4194304:=by
  rw[EU (nz _ qn) un,spatialDegree_algebraMap]
  change (q.natDegree:ℤ)+jO (p/(ji jF)^2)=_
  rw[ufz pn (pow_ne_zero _ Mn),El Mn,spatialDegree_algebraMap,UZ]
  norm_num
  ring
 dsimp only
 rw[de]
 have nn:(wY:ℤ)=1048575:=by decide
 by_cases vn:v=0
 ·left
  change max 0 (jO v-wY)<=0
  rw[vn,nn]
  have hz:jO (0:E)=0:=by
   have hs:=spatialDegree_algebraMap (0:K[X])
   simpa using hs
  rw[hz]
  decide
 have hn:ji q*v^2≠0:=mul_ne_zero (nz _ qn) (pow_ne_zero _ vn)
 have hh:ji q*v^2=ji r+p:=by
  unfold p
  rw[<-add_assoc,CharTwo.add_self_eq_zero,zero_add]
 have h:=ukm (hh ▸ hn)
 rw[<-hh,spatialDegree_algebraMap,EU (nz _ qn) (pow_ne_zero _ vn),
  spatialDegree_algebraMap,El vn] at h
 unfold v at h
 omega
open lY.kA in
private theorem iFA {D:kA} (s:pX D) (bn:D.gj 1≠0)
 (p q r:K[X]) (ne:PE p q r≠0)
 (p2:p^2=(D.gj 2*D.gj 0).derivative) (q2:q^2=(D.gj 2*D.gj 1).derivative)
 (r2:r^2=(D.gj 1*D.gj 0).derivative)
 (t a h k c o:ℤ) (dt:t=(D.W_F:ℤ)-5242874) (da:a=(D.gj 2).natDegree)
 (dh:h=((D.gj 1).natDegree:ℤ)-2097152) (dk:k=jO (PE p q r))
 (dc:c=max 0 (jO (Ec s)-wY))
 (qo:(q.natDegree:ℤ)=1048576+o) (cap:k+c+5<=2*t) :
 0<=2*o+t+(-1)*k+(-1)*h+-4\/0<=2*t+a+(-1)*k+(-1)*h+(-1)*c+-7\/0<=2*o+2*t+(-2)*k+(-1)*c+-7:=by
 have eq:PE p q r=ji (p^2+q*r)/(ji jF)^2:=by
  simp only[PE,map_add,map_mul,map_pow]
 have dn:p^2+q*r≠0:=fun z=>ne (by rw[eq,z,map_zero,zero_div])
 have mn:ji jF≠0:=nz _ (fun z=>by have h:=UZ;rw[z,natDegree_zero] at h;omega)
 rw[eq,ufz (nz _ dn) (pow_ne_zero _ mn),El mn,spatialDegree_algebraMap,
   spatialDegree_algebraMap,UZ] at dk
 have gr:2*(r.natDegree:ℤ)+c<=2*t+6291449:=by
  by_cases rn:r=0
  ·rw[rn,natDegree_zero];omega
  have b:=u2V s 1 0 r rn r2
  rw[<-dc] at b
  change 2*(r.natDegree:ℤ)+c<=2*(D.W_F:ℤ)+1-2*(1:ℤ)*1048575-2*(0:ℤ)*1048575-2*1048575 at b
  omega
 have ht:(D.gj 0).natDegree<=D.W_F+1-1048575:=D.uh3 0
 have hw:5242875<=D.W_F+1:=D.hWF_lo
 have m:D.gj 1*(p^2+q*r)=D.gj 2*r^2+D.gj 0*q^2+D.gj 1*(q*r):=by
  rw[mul_add,r2,p2,q2,derivative_mul,derivative_mul,derivative_mul]
  linear_combination -(D.gj 2*D.gj 0*derivative (D.gj 1))*CharTwo.two_eq_zero (R:=K[X])
 have b:(D.gj 1).natDegree+(p^2+q*r).natDegree<=
   max (max ((D.gj 2).natDegree+2*r.natDegree) ((D.gj 0).natDegree+2*q.natDegree))
    ((D.gj 1).natDegree+(q.natDegree+r.natDegree)):=by
  rw[<-natDegree_mul bn dn,m]
  refine(natDegree_add_le _ _).trans (max_le_max ((natDegree_add_le _ _).trans (max_le_max ?_ ?_)) ?_)
  ·exact natDegree_mul_le.trans (by rw[natDegree_pow])
  ·exact natDegree_mul_le.trans (by rw[natDegree_pow])
  ·exact natDegree_mul_le.trans (Nat.add_le_add_left natDegree_mul_le _)
 omega
open lY.kA in
private theorem i1H {D:kA} (s:pX D) (bn:D.gj 1≠0)
 (p q r:K[X]) (qn:q≠0) (ne:PE p q r≠0) (r2:r^2=(D.gj 1*D.gj 0).derivative)
 {R T:E} (A:CQ s p q R T) (zp:A.P=0)
 (t h k c o:ℤ) (dt:t=(D.W_F:ℤ)-5242874)
 (dh:h=((D.gj 1).natDegree:ℤ)-2097152) (dk:k=jO (PE p q r))
 (dc:c=max 0 (jO (Ec s)-wY))
 (qo:(q.natDegree:ℤ)=1048576+o) (cap:k+c+5<=2*t) :
 2*k+c+7<=2*o+2*t\/2*h+k-2*o+6<=2*t\/(2*h+k-2*o)%4=0:=by
 by_cases small:2*k+c+7<=2*o+2*t
 ·exact Or.inl small
 right
 by_cases low:2*h+k-2*o+6<=2*t
 ·exact Or.inl low
 right
 have eq:PE p q r=ji (p^2+q*r)/(ji jF)^2:=by
  simp only[PE,map_add,map_mul,map_pow]
 have dn:p^2+q*r≠0:=fun z=>ne (by rw[eq,z,map_zero,zero_div])
 have mn:ji jF≠0:=nz _ (fun z=>by have h:=UZ;rw[z,natDegree_zero] at h;omega)
 rw[eq,ufz (nz _ dn) (pow_ne_zero _ mn),El mn,spatialDegree_algebraMap,
    spatialDegree_algebraMap,UZ] at dk
 have gr:2*(r.natDegree:ℤ)+c<=2*t+6291449:=by
  by_cases rn:r=0
  ·rw[rn,natDegree_zero];omega
  have b:=u2V s 1 0 r rn r2
  rw[<-dc] at b
  change 2*(r.natDegree:ℤ)+c<=2*(D.W_F:ℤ)+1-2*(1:ℤ)*1048575-2*(0:ℤ)*1048575-2*1048575 at b
  omega
 have lt:(q*r).natDegree<(p^2+q*r).natDegree:=by
  have x:=(natDegree_mul_le (p:=q) (q:=r))
  omega
 have hq:(q*r).natDegree<(p^2).natDegree:=by
  have x:=natDegree_add_le (p^2) (q*r)
  omega
 have pn:p≠0:=by intro z;rw[z,zero_pow (by decide:(2:ℕ)≠0),natDegree_zero] at hq;omega
 rw[natDegree_add_eq_left_of_natDegree_lt hq,natDegree_pow] at dk
 have b:=D.ulA 1
 change 2*(D.Pj 1).natDegree<=D.W_F-2097150 at b
 have h₀:((D.Pj 1).comp (Polynomial.X^2)).natDegree=2*(D.Pj 1).natDegree:=ujX _
 have hd:rationalDerivative (ji (D.gj 1)*(ji p/ji q))=
   ji ((D.Pj 1).comp (Polynomial.X^2)):=by
  have aux:=(A.cMT qn).1
  rw[zp,mul_zero,add_zero] at aux
  rw[<-us8 s 1]
  change (Hj _)^2=(Hj _)^2
  exact congrArg (·^2) aux.symm
 have v:=fJF _ (mul_ne_zero (nz _ bn) (div_ne_zero (nz _ pn) (nz _ qn))) (by
  intro _
  rw[hd,EU (nz _ bn) (div_ne_zero (nz _ pn) (nz _ qn)),ufz (nz _ pn) (nz _ qn),
    spatialDegree_algebraMap,spatialDegree_algebraMap,spatialDegree_algebraMap,spatialDegree_algebraMap]
  omega)
 rw[EU (nz _ bn) (div_ne_zero (nz _ pn) (nz _ qn)),ufz (nz _ pn) (nz _ qn),
  spatialDegree_algebraMap,spatialDegree_algebraMap,spatialDegree_algebraMap] at v
 omega
theorem l5s {D:kA}
  (s:pX D) (p0:s.P0≠0)
  (p q r:K[X]) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (On:Hj (St D)≠0)
  (R T:E) (Tn:T≠0) (norm:(D.f1.map ji).eval (Ec s)/ji (D.gj 2)=
   (ji jF)^3*R^4+(ji jF)^4*T^4)
  (A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
  (Φn:A.ag5 B≠0)
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<537681)
  (gateI:1000*((D.W_F:ℤ)-5242874)+1360*((D.n0+D.n1:ℕ):ℤ)<337685001+1053*(D.n3:ℤ))
  (u1B:1000*((D.W_F:ℤ)-5242874)+1300*(2*(D.n0:ℤ)+(D.n1:ℤ))<=320796000+1197*(D.n3:ℤ))
  (a4:1000000*((D.W_F:ℤ)-5242874)+2294668*(D.n0:ℤ)+1147192*(D.n1:ℤ)-1103801*(D.n3:ℤ)-96674*((sY.denominator (D.gj 2)).natDegree:ℤ)<288648000000)
  (g_new6800004:10000000000*((D.W_F:ℤ)-5242874)+22717846530*(D.n0:ℤ)+11357723139*(D.n1:ℤ)-10918747538*(D.n3:ℤ)-997281687*((sY.denominator (D.gj 2)).natDegree:ℤ)<2876833306775149)
  (g_new6800011:10000000000*((D.W_F:ℤ)-5242874)+22930607267*(D.n0:ℤ)+11464163865*(D.n1:ℤ)-10950274254*(D.n3:ℤ)-957321446*((sY.denominator (D.gj 2)).natDegree:ℤ)<2889203149960363)
  (g_new6800012:10000000000*((D.W_F:ℤ)-5242874)+22924173411*(D.n0:ℤ)+11460943321*(D.n1:ℤ)-11639164033*(D.n3:ℤ)-958561619*((sY.denominator (D.gj 2)).natDegree:ℤ)<2888807475053811)
  (g_new6800000:10000000000*((D.W_F:ℤ)-5242874)+22495389151*(D.n0:ℤ)+11246434167*(D.n1:ℤ)-10897119515*(D.n3:ℤ)-1038770340*((sY.denominator (D.gj 2)).natDegree:ℤ)<2864771466851823)
  (eft:1000000*((D.W_F:ℤ)-5242874)+1978040*(D.n0:ℤ)+988800*(D.n1:ℤ)-987960*(D.n3:ℤ)-163660*((sY.denominator (D.gj 2)).natDegree:ℤ)<275145000000)
  (qat:1000000*((D.W_F:ℤ)-5242874)+2231880*(D.n0:ℤ)+1115773*(D.n1:ℤ)-1113741*(D.n3:ℤ)-115585*((sY.denominator (D.gj 2)).natDegree:ℤ)<284139000000)
  (NN:((Ef.HV D:ℤ)+3*(D.n3:ℤ)<=299639/\1787079676<((D.W_F:ℤ)-5242874)+3288*((sY.denominator (D.gj 2)).natDegree:ℤ)+2770*((D.n0:ℤ)+(D.n1:ℤ))+66*(D.n3:ℤ)+2770*(Ef.HV D:ℤ))\/1000000*((D.W_F:ℤ)-5242874)+2438450*(D.n0:ℤ)+1219161*(D.n1:ℤ)-1153087*(D.n3:ℤ)-81240*((sY.denominator (D.gj 2)).natDegree:ℤ)<296004287051)
  (cxL:0<=283268068882+(-1000000)*((D.W_F:ℤ)-5242874)+1059403*(D.n3:ℤ)+116374*((sY.denominator (D.gj 2)).natDegree:ℤ)+(-2170494)*(D.n0:ℤ)+(-1085083)*(D.n1:ℤ))
  (uADBB:0<=281506349797+(-1000000)*((D.W_F:ℤ)-5242874)+1080019*(D.n3:ℤ)+124132*((sY.denominator (D.gj 2)).natDegree:ℤ)+(-2149203)*(D.n0:ℤ)+(-1074423)*(D.n1:ℤ))
  (upper249:0<=434716+(-1)*((D.W_F:ℤ)-5242874))
  (tight249:0<=324779000+(-1000)*((D.W_F:ℤ)-5242874)+(-1317)*(D.n0:ℤ)+(-1317)*(D.n1:ℤ)+1145*(D.n3:ℤ))
  (cbx:(0<=-623107029+(-5992)*(D.n3:ℤ)+2694*((sY.denominator (D.gj 2)).natDegree:ℤ)+2366*(D.n0:ℤ)+2366*(D.n1:ℤ)\/0<=2835008429226+(-10000000)*((D.W_F:ℤ)-5242874)+10671644*(D.n3:ℤ)+1152919*((sY.denominator (D.gj 2)).natDegree:ℤ)+(-21859579)*(D.n0:ℤ)+(-10928086)*(D.n1:ℤ)))
  (cap249:0<=299639+(-1)*(Ef.HV D:ℤ)+(-3)*(D.n3:ℤ))
  (SP9001:(0<=(-900385874)+5031*((D.W_F:ℤ)-5242874)+2644*(D.n3:ℤ)+4042*(Ef.HV D:ℤ)\/0<=(-6037201)+4042*(Ef.HV D:ℤ)\/0<=288913282089961-1000000000*((D.W_F:ℤ)-5242874)-2337121664*(D.n0:ℤ)-1168479172*(D.n1:ℤ)+1139983169*(D.n3:ℤ)+113296026*(Ef.HV D:ℤ)+102698115*((sY.denominator (D.gj 2)).natDegree:ℤ)))
  (SP9002:(0<=(-1155390593)+3280*((D.W_F:ℤ)-5242874)+5404*(D.n3:ℤ)+126*(Ef.HV D:ℤ)\/0<=(-20061409)+126*(Ef.HV D:ℤ)\/0<=306618607974773-1000000000*((D.W_F:ℤ)-5242874)-2515587737*(D.n0:ℤ)-1257721869*(D.n1:ℤ)+1097925405*(D.n3:ℤ)-7185745*(Ef.HV D:ℤ)+59042735*((sY.denominator (D.gj 2)).natDegree:ℤ)))
  (pl77x7:(0<=-977008066+1*((D.W_F:ℤ)-5242874)+2436*(D.n0:ℤ)+2436*(D.n1:ℤ)+2258*(D.n3:ℤ)+2380*(Ef.HV D:ℤ)+3157*((sY.denominator (D.gj 2)).natDegree:ℤ)\/0<=274323443949974+(-1000000000)*((D.W_F:ℤ)-5242874)+(-1950552863)*(D.n0:ℤ)+(-975076301)*(D.n1:ℤ)+974036704*(D.n3:ℤ)+(-215508)*(Ef.HV D:ℤ)+164736147*((sY.denominator (D.gj 2)).natDegree:ℤ)))
  (pl77x68:(0<=-616021680+1*((D.W_F:ℤ)-5242874)+2118*(D.n0:ℤ)+2118*(D.n1:ℤ)+212*(D.n3:ℤ)+1532*(Ef.HV D:ℤ)+2983*((sY.denominator (D.gj 2)).natDegree:ℤ)\/0<=289674825700990+(-1000000000)*((D.W_F:ℤ)-5242874)+(-2338121353)*(D.n0:ℤ)+(-1168950990)*(D.n1:ℤ)+1125027497*(D.n3:ℤ)+(-14279069)*(Ef.HV D:ℤ)+95513410*((sY.denominator (D.gj 2)).natDegree:ℤ)))
  (pl77x249:(0<=-89028+1*(Ef.HV D:ℤ)\/0<=-1305294098+1*((D.W_F:ℤ)-5242874)+2592*(D.n0:ℤ)+2592*(D.n1:ℤ)+(-200)*(D.n3:ℤ)+1650*(Ef.HV D:ℤ)+3385*((sY.denominator (D.gj 2)).natDegree:ℤ)\/0<=293018401297996+(-1000000000)*((D.W_F:ℤ)-5242874)+(-2399704450)*(D.n0:ℤ)+(-1199765389)*(D.n1:ℤ)+1151716762*(D.n3:ℤ)+(-15768989)*(Ef.HV D:ℤ)+89533873*((sY.denominator (D.gj 2)).natDegree:ℤ)))
  (pcH182:(0<=-1241436141+((D.W_F:ℤ)-5242874)+530*(D.n3:ℤ)+1576*(Ef.HV D:ℤ)+2510*((sY.denominator (D.gj 2)).natDegree:ℤ)+2238*(D.n0:ℤ)+2238*(D.n1:ℤ)\/0<=290366629674787+(-1000000000)*((D.W_F:ℤ)-5242874)+1097861693*(D.n3:ℤ)+(-19751674)*(Ef.HV D:ℤ)+91522917*((sY.denominator (D.gj 2)).natDegree:ℤ)+(-2312719386)*(D.n0:ℤ)+(-1156215107)*(D.n1:ℤ)))
  (pcH205:(0<=-1301186055+((D.W_F:ℤ)-5242874)+504*(D.n3:ℤ)+1674*(Ef.HV D:ℤ)+2622*((sY.denominator (D.gj 2)).natDegree:ℤ)+2330*(D.n0:ℤ)+2330*(D.n1:ℤ)\/0<=290601564504560+(-1000000000)*((D.W_F:ℤ)-5242874)+1101088056*(D.n3:ℤ)+(-19823068)*(Ef.HV D:ℤ)+90825385*((sY.denominator (D.gj 2)).natDegree:ℤ)+(-2320632483)*(D.n0:ℤ)+(-1160179016)*(D.n1:ℤ)))
  (eighthPrice:1000000*((D.W_F:ℤ)-5242874)+1924341*(D.n0:ℤ)+961526*(D.n1:ℤ)-961668*(D.n3:ℤ)-592*(Ef.HV D:ℤ)-171022*((sY.denominator (D.gj 2)).natDegree:ℤ)<273493363308)
  (eighthEF:1000000*((D.W_F:ℤ)-5242874)+1980449*(D.n0:ℤ)+989979*(D.n1:ℤ)-989228*(D.n3:ℤ)+11*(Ef.HV D:ℤ)-163876*((sY.denominator (D.gj 2)).natDegree:ℤ)<274945385020)
  (nqFourPrice:1000000*((D.W_F:ℤ)-5242874)+2282276*(D.n0:ℤ)+1140995*(D.n1:ℤ)-1098913*(D.n3:ℤ)-99221*((sY.denominator (D.gj 2)).natDegree:ℤ)+95*(Ef.HV D:ℤ)<287865304889)
  (nqNonflatPrice:(0<=284764316085-1000000*((D.W_F:ℤ)-5242874)+1112974*(D.n3:ℤ)+110522*((sY.denominator (D.gj 2)).natDegree:ℤ)-2228049*(D.n0:ℤ)-1113873*(D.n1:ℤ)-92*(Ef.HV D:ℤ)\/0<=-1304178515+2796*((sY.denominator (D.gj 2)).natDegree:ℤ)+2400*((D.n0:ℤ)+(D.n1:ℤ))-414*(D.n3:ℤ)+2398*(Ef.HV D:ℤ)\/0<=-1304178516+2795*((sY.denominator (D.gj 2)).natDegree:ℤ)+((D.W_F:ℤ)-5242874)+2400*((D.n0:ℤ)+(D.n1:ℤ))-414*(D.n3:ℤ)+2398*(Ef.HV D:ℤ)))
  (haRootPrice:1000000*((D.W_F:ℤ)-5242874)+2062239*(D.n0:ℤ)+1030870*(D.n1:ℤ)-1026443*(D.n3:ℤ)+42*(Ef.HV D:ℤ)-145541*((sY.denominator (D.gj 2)).natDegree:ℤ)<277663951756)
  (pcH212:0<=291073285075+(-1000000)*((D.W_F:ℤ)-5242874)+1087569*(D.n3:ℤ)+89769*((sY.denominator (D.gj 2)).natDegree:ℤ)+(-2308008)*(D.n0:ℤ)+(-1153875)*(D.n1:ℤ))
  (cap: ∀ i,D.k i<=3)
  (aij: ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0):
 300866*1000000<=1000000*((D.W_F:ℤ)-5242874)+2436490*(D.n0:ℤ)+1218181*(D.n1:ℤ)-
   1087331*(D.n3:ℤ)-67688*((sY.denominator (D.gj 2)).natDegree:ℤ) \/
 303531*1000000<=1000000*((D.W_F:ℤ)-5242874)+2490636*(D.n0:ℤ)+1245221*(D.n1:ℤ)-
   1108016*(D.n3:ℤ)-63613*((sY.denominator (D.gj 2)).natDegree:ℤ) \/
 280852*1000000<=1000000*((D.W_F:ℤ)-5242874)+2157363*(D.n0:ℤ)+1078506*(D.n1:ℤ)-
   1072975*(D.n3:ℤ)-131578*((sY.denominator (D.gj 2)).natDegree:ℤ)+63*(Ef.HV D:ℤ) \/
 285150*1000000<=1000000*((D.W_F:ℤ)-5242874)+2244772*(D.n0:ℤ)+1122289*(D.n1:ℤ)-
   1101832*(D.n3:ℤ)-109671*((sY.denominator (D.gj 2)).natDegree:ℤ)+128*(Ef.HV D:ℤ) \/
 286181*1000000<=1000000*((D.W_F:ℤ)-5242874)+2280921*(D.n0:ℤ)+1140374*(D.n1:ℤ)-
   1126357*(D.n3:ℤ)-109203*((sY.denominator (D.gj 2)).natDegree:ℤ)+126*(Ef.HV D:ℤ) \/
 286390*1000000<=1000000*((D.W_F:ℤ)-5242874)+2284487*(D.n0:ℤ)+1142110*(D.n1:ℤ)-
   1125920*(D.n3:ℤ)-108072*((sY.denominator (D.gj 2)).natDegree:ℤ)+117*(Ef.HV D:ℤ) \/
 288503*1000000<=1000000*((D.W_F:ℤ)-5242874)+2316888*(D.n0:ℤ)+1158323*(D.n1:ℤ)-
   1124016*(D.n3:ℤ)-98910*((sY.denominator (D.gj 2)).natDegree:ℤ)+129*(Ef.HV D:ℤ) \/
 298224*1000000<=1000000*((D.W_F:ℤ)-5242874)+2460846*(D.n0:ℤ)+1230349*(D.n1:ℤ)-
   1146553*(D.n3:ℤ)-75293*((sY.denominator (D.gj 2)).natDegree:ℤ)+144*(Ef.HV D:ℤ) \/
 286466*1000000<=1000000*((D.W_F:ℤ)-5242874)+2276421*(D.n0:ℤ)+1138094*(D.n1:ℤ)-
   1113172*(D.n3:ℤ)-105408*((sY.denominator (D.gj 2)).natDegree:ℤ)+125*(Ef.HV D:ℤ) \/
 299784*1000000<=1000000*((D.W_F:ℤ)-5242874)+2478426*(D.n0:ℤ)+1239127*(D.n1:ℤ)-
   1147673*(D.n3:ℤ)-72576*((sY.denominator (D.gj 2)).natDegree:ℤ)+22780*(Ef.HV D:ℤ) \/
 297478*1000000<=1000000*((D.W_F:ℤ)-5242874)+2434298*(D.n0:ℤ)+1217079*(D.n1:ℤ)-
   1122903*(D.n3:ℤ)-74742*((sY.denominator (D.gj 2)).natDegree:ℤ)+31034*(Ef.HV D:ℤ) \/
 280613*1000000<=1000000*((D.W_F:ℤ)-5242874)+2137647*(D.n0:ℤ)+1068663*(D.n1:ℤ)-
   1070781*(D.n3:ℤ)-129025*((sY.denominator (D.gj 2)).natDegree:ℤ)+104*(Ef.HV D:ℤ) \/
 303551*1000000<=1000000*((D.W_F:ℤ)-5242874)+2521551*(D.n0:ℤ)+1260696*(D.n1:ℤ)-
   1162101*(D.n3:ℤ)-67279*((sY.denominator (D.gj 2)).natDegree:ℤ)+146*(Ef.HV D:ℤ) \/
 295460*1000000<=1000000*((D.W_F:ℤ)-5242874)+2409906*(D.n0:ℤ)+1204858*(D.n1:ℤ)-
   1123419*(D.n3:ℤ)-78860*((sY.denominator (D.gj 2)).natDegree:ℤ)+147*(Ef.HV D:ℤ) \/
 291765*1000000<=1000000*((D.W_F:ℤ)-5242874)+2355789*(D.n0:ℤ)+1177788*(D.n1:ℤ)-
   1116839*(D.n3:ℤ)-87874*((sY.denominator (D.gj 2)).natDegree:ℤ)+139*(Ef.HV D:ℤ) \/
 292512*1000000<=1000000*((D.W_F:ℤ)-5242874)+2350477*(D.n0:ℤ)+1175133*(D.n1:ℤ)-
   1103560*(D.n3:ℤ)-85519*((sY.denominator (D.gj 2)).natDegree:ℤ)+146*(Ef.HV D:ℤ) \/
 297683*1000000<=1000000*((D.W_F:ℤ)-5242874)+2446384*(D.n0:ℤ)+1223102*(D.n1:ℤ)-
   1143624*(D.n3:ℤ)-74742*((sY.denominator (D.gj 2)).natDegree:ℤ)+147*(Ef.HV D:ℤ) \/
 290883*1000000<=1000000*((D.W_F:ℤ)-5242874)+2325379*(D.n0:ℤ)+1162566*(D.n1:ℤ)-
   1100485*(D.n3:ℤ)-89951*((sY.denominator (D.gj 2)).natDegree:ℤ)+135*(Ef.HV D:ℤ) \/
 296536*1000000<=1000000*((D.W_F:ℤ)-5242874)+2418879*(D.n0:ℤ)+1209322*(D.n1:ℤ)-
   1118652*(D.n3:ℤ)-76475*((sY.denominator (D.gj 2)).natDegree:ℤ)+30003*(Ef.HV D:ℤ) \/
 290797*1000000<=1000000*((D.W_F:ℤ)-5242874)+2336795*(D.n0:ℤ)+1168273*(D.n1:ℤ)-
   1114047*(D.n3:ℤ)-90374*((sY.denominator (D.gj 2)).natDegree:ℤ)+119*(Ef.HV D:ℤ):=by
 let t:ℤ:=(D.W_F:ℤ)-5242874
 let l:ℤ:=(D.n0+D.n1:ℕ)
 let a:ℤ:=(D.gj 2).natDegree
 let h:ℤ:=((D.gj 1).natDegree:ℤ)-2097152
 let Kd:=PE p q r
 let k:=jO Kd
 let E₀:=ji q*Uy s q r
 let e:=jO E₀
 let ε:=max 0 (jO (Ec s)-wY)
 let φ:=jO (Hj (St D))
 let ρ:=jO R
 let d₁:=jO A.lU.next
 let dy:ℤ:=A.lU.den.natDegree
 let dz:ℤ:=max B.num.natDegree B.den.natDegree
 let d₂:=jO B.next
 let dp:=jO A.P
 let fo:=jO (Hj A.lU.next)
 let OY:ℤ:=A.aUw B
 let z:ℤ:=(sY.denominator (D.gj 2)).natDegree
 have bn:D.gj 1≠0:=fun z=>p0 (egZ s z)
 have w0:5242874<=D.W_F:=by
  have h:=D.hWF_lo
  change 5242875<=D.W_F+1 at h
  omega
 have w:(wY:ℤ)=1048575:=by decide
 have nRs:=utm bn q qn q2 width On
 have uN:=ukT s p0 q r q2 r2
 have kN:Kd≠0:=ukF s p q r p2 q2 r2
 have EN:E₀≠0:=mul_ne_zero (nz _ qn) uN
 obtain⟨kParity78,eParity78⟩ :k%2=0/\e%2=0:=by
  have qeq:ji q=A.lU.next*(ji A.G)^2:=A.lU.wronskian
  have eEq:ji q*Uy s q r=(A.lU.next*ji A.G*A.phi)^2:=by
   rw[A.bsm r p2 q2 r2 norm]
   calc
    _=(A.lU.next*(ji A.G)^2)*(A.lU.next*A.phi^2):=
     congrArg (fun q0:E=>q0*(A.lU.next*A.phi^2)) qeq
    _=_:=by ring
  have gamma:(ji (C A.gamma))^4=ji (C (jF.coeff 1)):=by
   rw[<-map_pow,<-C_pow,A.gamma_eq]
  have Bk:=utn s p q r p2 q2 r2 R T norm
  have det:PE p q r=A.adO^2:=by
   unfold CQ.adO
   rw[add_pow_char _ _ 2,<-eEq,mul_pow,mul_pow,<-pow_mul,<-pow_mul,gamma,Bk]
   rw[add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have sq (x:E) (hn:x^2≠0):jO (x^2)%2=0:=by
   have xn:x≠0:=fun h=>hn (by rw[h,zero_pow (by decide:(2:ℕ)≠0)])
   rw[El xn]
   change (2*jO x)%2=0
   clear*-x
   omega
  unfold k e Kd E₀
  unfold Kd at kN
  unfold E₀ at EN
  rw[det] at kN ⊢
  rw[eEq] at EN ⊢
  exact⟨sq _ kN,sq _ EN⟩
 have phiCap:2*φ+ε+3<=2*t:=by
  have u:=u2V s 2 1 q qn q2
  change 2*(q.natDegree:ℤ)+ε<=2*(D.W_F:ℤ)+1-2*(2:ℤ)*wY-2*(1:ℤ)*wY-2*wY at u
  change (q.natDegree:ℤ)=1048576+φ at nRs
  unfold t
  omega
 have kcap654:k+ε+5+t%2<=2*t:=by
  have h:=gb2 s kN p2 q2 r2
  change k+ε+5+(D.W_F:ℤ)%2<=2*((D.W_F:ℤ)+1-5242875) at h
  unfold t
  omega
 have kcap:k+ε+5<=2*t:=by clear*-kcap654;omega
 have gOj:φ=d₁+2*dy:=by
  have eq:=congrArg jO A.lU.odd_eq
  have dn:=nz _ A.lU.abU
  rw[EU A.lU.next_ne (pow_ne_zero _ dn),El dn,spatialDegree_algebraMap] at eq
  exact eq
 have aCap:a<=t:=by
  have e:=D.uh3 2
  change (D.gj 2).natDegree<=D.W_F+1-5242875 at e
  unfold a t
  omega
 have hCap:h+2<=t:=by
  have e:=D.uh3 1
  change (D.gj 1).natDegree<=D.W_F+1-3145725 at e
  unfold h t
  omega
 have⟨Rn,Rlo⟩:=ft4 s p0 bn p q r qn p2 q2 r2 R T Tn norm cap gateI
 have Rlo':524288+4*(D.n3:ℤ)<=ρ+k+3*l:=Rlo
 have poleLower: -jO (A.ag5 B)<=OY:=by
  let Φ:=extend (algebraMap K (AlgebraicClosure K)) (A.ag5 B)
  rw[<-uec (algebraMap K (AlgebraicClosure K)) _ Φn]
  change -(((ratModel Φ).num.natDegree:ℤ)-(ratModel Φ).denom.natDegree)<=
   ((ratModel Φ).denom.natDegree:ℤ)
  have n0:0<=((ratModel Φ).num.natDegree:ℤ):=by positivity
  linarith only[n0]
 have poleBudget:2097152-CQ.aea D s-4*dz<=4*OY:=by
  have h:=A.mmi B Tn Φn norm
  change 2097152-CQ.aea D s-4*dz<=-4*jO (A.ag5 B) at h
  linarith only[h,poleLower]
 have byA:4*dz+2*d₂<=d₁:=A.mmf B
 have Di:(1048576+φ)-e= -jO (Uy s q r):=by
  unfold e E₀
  rw[EU (nz _ qn) uN,spatialDegree_algebraMap,nRs]
  ring
 have finite:=l5b A B p0 bn qn r p2 q2 r2 Rn Tn Φn
  norm width cap aij
 have polar:(e<=k\/e<=2*a+4*ρ)/\(2*a+4*ρ<=k\/2*a+4*ρ<=e)/\(k<=e\/k<=2*a+4*ρ):=by
  let b:=ji (C (jF.coeff 1))*(ji (D.gj 2))^2*R^4
  have cn':=nz _ (C_ne_zero.mpr ue4.2.1)
  have an:=nz _ D.GV
  have rel:E₀=Kd+b:=utn s p q r p2 q2 r2 R T norm
  have bdeg:jO b=2*a+4*ρ:=by
   unfold b
   rw[EU (mul_ne_zero cn' (pow_ne_zero _ an)) (pow_ne_zero _ Rn),
    EU cn' (pow_ne_zero _ an),El an,El Rn,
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
  have backZ78:Kd=E₀+b:=by
   rw[rel,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have ht:=ukm (backZ78 ▸ kN)
  rw[<-backZ78,bdeg] at ht
  exact⟨le_max_iff.mp hd,(le_max_iff.mp hr).symm,le_max_iff.mp ht⟩
 have comp:=djh s q r qn uN nRs (djf s r r2)
 obtain⟨zCap,azParity78⟩ :z<=a/\(a-z)%2=0:=by
  obtain⟨g,gn,chb,fact⟩:=VE.u6m (D.gj 2) D.GV
  have hdn:sY.denominator (D.gj 2)≠0:=
   fun h=>D.GV (by simpa [h] using fact.symm)
  have hd:=congrArg Polynomial.natDegree fact
  rw[Polynomial.natDegree_mul gn hdn] at hd
  have hg:=utP.co9 chb
  unfold z a
  clear*-hg hd
  omega
 have qcap:2*φ+1<=a+h:=by
  have dep:(D.gj 2*D.gj 1).derivative≠0:=by rw[<-q2];exact pow_ne_zero _ qn
  have deg:=natDegree_derivative_lt (fun z=>dep (derivative_of_natDegree_zero z))
  rw[<-q2,natDegree_pow,natDegree_mul D.GV bn] at deg
  change (q.natDegree:ℤ)=1048576+φ at nRs
  unfold a h
  omega
 have extra:(1048576+φ)-e+2*OY+d₁-2*d₂<=3*k+10*l-12*(D.n3:ℤ)+a-z:=by
  rw[Di]
  exact finite.2.1
 have od:=congrArg jO B.odd_eq
 have dn:=nz _ B.abU
 rw[EU B.next_ne (pow_ne_zero _ dn),El dn,spatialDegree_algebraMap] at od
 have den:fo<=d₂+2*dz:=by
  change fo=d₂+2*(B.den.natDegree:ℤ) at od
  have le:(B.den.natDegree:ℤ)<=dz:=by unfold dz;exact_mod_cast le_max_right _ _
  omega
 have large:CQ.aea D s-2097152<4*ρ:=by
  change max (t-a-4) (max (4*ε-4) (h-a+2*ε-2))-2097152<4*ρ
  have an:0<=a:=by unfold a;positivity
  have ln:0<=l:=by unfold l;positivity
  have en:0<=ε:=le_max_left _ _
  have v0:0<=(D.n3:ℤ):=by positivity
  change 1000*t+1360*l<337685001+1053*(D.n3:ℤ) at gateI
  have t0:0<=t:=by unfold t;clear*-w0;omega
  clear*-kcap Rlo' gateI an ln en v0 hCap t0
  omega
 obtain⟨ts,ru⟩:=A.lrb B Rn Tn Φn norm large
 have tr:=KV.i8a A Rn Tn norm large ts
 obtain⟨c,V,W,cp⟩:=KV.native A p0 qn r p2 q2 r2 Rn Tn norm tr bn width
 have total:=O5.total A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap aij c.FL V (cp.QZ B)
 have OZ:=KV.collect A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap aij cp
 have bill61:=KV.lqO A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap aij cp
 have bill62:=KV.lqP A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap aij cp
 obtain⟨flag,active,bill63,bill64,bill65,bill66,bill66b,bill67b,flat,pure,aao,even,bill67,bill68,bill69,bill70,deeper,top,tier,bill71,bnE⟩:=KV.lqQ A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap aij cp
 have eqd:=KV.lvU A p0 qn r p2 q2 r2 norm φ gOj nRs
 have plus:=KV.jR4 c flag active flat pure aao even deeper top tier (k-4*(D.n3:ℤ)) (-jO (Uy s q r)) OY a d₂ d₁ z l D.n1 dy ρ D.n3 (CQ.aea D s) dz e φ h dp (jO T) (KV.height A) (KV.distance A) (Ef.HV D:ℤ)
   (jO V) fo B.den.natDegree t ε OZ bill61 bill62 bill63 bill64 bill65 bill66 bill66b bill67 bill68 bill69 bill70 bill71 (by rw[sub_add_cancel];exact bnE) bill67b cp.vc gOj (by
    intro hv
    have step:=cp.nr79 hv
    rw[sub_add_cancel]
    rw[gOj]
    exact step) (by
    intro hv
    have step:=(cp.pb hv).2
    rw[gOj]
    exact step) (KV.iAz A cp Tn) (by
    intro hv
    have step:=(cp.pb hv).1
    change 2*jO V<=4*jO T+max (min (min (k-2) (e-2)) (if (k-2*a-4*ρ)%4=2 then k-2 else k-4)-2*(d₁+2*dy)-2*ρ) (2*KV.height A) at step
    rw[<-gOj] at step
    rw[sub_add_cancel]
    exact step) (fun g=>KV.hNO B (cp.abl.mp g)) (KV.lXc A bn) tr eqd Di.symm od
 refine lrc t l D.n3 z D.n0 D.n1 a h k e ε φ ρ d₁ dy dz d₂ dp fo
  (CQ.aea D s) OY (Ef.HV D) (by positivity) (by unfold z;positivity) (zCap.trans aCap) zCap azParity78 qcap (by positivity) (by positivity)
  (by positivity) (by simp[l]) (by unfold dz;positivity) (by unfold dy;positivity)
  aCap hCap (le_max_left _ _)
  (imb s bn t a h ε rfl rfl rfl rfl aCap hCap)
  kcap kcap654 (iFA s bn p q r kN p2 q2 r2 t a h k ε φ rfl rfl rfl rfl rfl nRs kcap) kParity78 eParity78 phiCap gOj poleBudget byA (im5 A B od) comp (by have hr:=jbH s q r qn uN nRs (djf s r r2);change ε<=0\/2*φ+2*ε-2<=φ+t-4\/2*φ+2*ε-2<=e at hr;clear*-hr;omega) polar.1 polar.2.1 polar.2.2 rfl
  (A.hR5 bn qn Rn p2 q2 width) Rlo' extra den ru u1B a4 g_new6800004 g_new6800011 g_new6800012 g_new6800000 eft qat NN cxL uADBB upper249 tight249 cbx cap249 SP9001 SP9002 pl77x7 pl77x68 pl77x249 pcH182 pcH205 eighthPrice eighthEF nqFourPrice nqNonflatPrice haRootPrice pcH212 ?_
 by_cases Pzero:A.P=0
 ·left
  have inf:=A.mmh B Pzero Φn bn qn r p2 q2 r2 width norm
  change -2*jO (A.ag5 B)=2*(524288+d₁+dy)-e at inf
  refine⟨i1H s bn p q r qn kN r2 A Pzero t h k ε φ rfl rfl rfl rfl nRs kcap,A.mGI B bn Pzero,(A.fvE B Pzero Φn).2.2.2,by linarith only[inf,poleLower],?_,?_,(total.2 Pzero).2.1,?_⟩
  ·have f: -3*jO (Uy s q r)+18*OY+
     max (4*(D.n1:ℤ)) ((D.n1:ℤ)+3*z)<=18*k+4*a+6*d₂+60*l-72*(D.n3:ℤ):=
    finite.2.2 Pzero
   linarith only[Di,f]
  ·exact(total.2 Pzero).1
  ·rw[Di]
   simp only[one_mul]
   obtain⟨aux,row⟩:=(total.2 Pzero).2.2
   have newCost:=plus.1 (cp.abl.mpr Pzero)
   generalize c.FL=tag at row newCost
   have fresh:=(row true).2
   have aux40:=(row true).1.1
   have add43:=(row true).1.2
   have add45:=(row false).1.2
   have row:=(row false).1.1
   cases tag with
   | eighth52=>exact Or.inl (Or.inl (Or.inl (Or.inr ⟨newCost,add45,row,aux40,add43,fresh⟩)))
   | GW=>
    left;left;left;left
    refine⟨newCost,?_⟩
    have lo:4*(((CQ.aea D s-2097152)/2+2*jO T)/2+7) <=
      CQ.aea D s+4*ρ-4194304+28:=by
     unfold ρ
     clear*-ts
     omega
    change 0<=10*(k-4*(D.n3:ℤ))-2*(-jO (Uy s q r))-7*OY+3*a+
     5*d₂-3*d₁-2*z+33*l-4*(D.n1:ℤ)+2*dy+(((CQ.aea D s-2097152)/2+
     2*jO T)/2+7)+ρ+2*(D.n3:ℤ) at row
    change 0<=8*(k-4*(D.n3:ℤ))-(-jO (Uy s q r))-4*OY+4*a+4*d₂-3*d₁-2*z+26*l-8*(D.n1:ℤ)+2*dy+2*ρ+2*(((CQ.aea D s-2097152)/2+2*jO T)/2+7) at fresh
    exact⟨add45,by linarith only[row,lo],aux40,add43,by linarith only[fresh,lo]⟩
   | root41=>exact Or.inl (Or.inl (Or.inr (Or.inl ⟨newCost,row,aux40,add45,add43,fresh⟩)))
   | bgU=>
    left;left
    have lo:8*(((CQ.aea D s-2097152)/2+2*jO T)/4) <=
      CQ.aea D s+4*ρ-4194304:=by
     unfold ρ
     clear*-ts
     omega
    refine Or.inr (Or.inr ⟨newCost,row,?_,?_,?_,fresh⟩)
    ·exact aux40
    ·change 0<=4*(k-4*(D.n3:ℤ))-2*(-jO (Uy s q r))+a-z+14*l+dy+
      2*(((CQ.aea D s-2097152)/2+2*jO T)/4) at add43
     linarith only[add43,lo]
    ·change 0<=10*(k-4*(D.n3:ℤ))-3*(-jO (Uy s q r))+6*a+2*d₂-4*z+36*l-13*(D.n1:ℤ)+5*dy+
      8*(((CQ.aea D s-2097152)/2+2*jO T)/4)+4*ρ at add45
     linarith only[add45,lo]
   | even=>
    left;right
    refine⟨newCost,?_⟩
    have lo:8*(((CQ.aea D s-2097152)/2+2*jO T)/4) <=
      CQ.aea D s+4*ρ-4194304:=by
     unfold ρ
     clear*-ts
     omega
    change 0<=9*(k-4*(D.n3:ℤ))-(-jO (Uy s q r))-2*OY+3*a+3*d₂-2*d₁-z+33*l-5*(D.n1:ℤ)+dy+
     8*(((CQ.aea D s-2097152)/2+2*jO T)/4) at aux40
    change 0<=6*(k-4*(D.n3:ℤ))-OY+2*a+23*l-5*(D.n1:ℤ)+
     7*(((CQ.aea D s-2097152)/2+2*jO T)/4)+((Ef.HV D:ℤ)+D.n3) at row
    change 0<=6*(k-4*(D.n3:ℤ))-3*OY+2*a+d₂+22*l-4*(D.n1:ℤ)+
     5*(((CQ.aea D s-2097152)/2+2*jO T)/4) at add45
    change 0<=27*(k-4*(D.n3:ℤ))-(-jO (Uy s q r))-6*OY+9*a+6*d₂-3*d₁-5*z+86*l+28*(((CQ.aea D s-2097152)/2+2*jO T)/4) at fresh
    exact⟨add43,by linarith only[aux40,lo],by linarith only[row,lo],by linarith only[add45,lo],by linarith only[fresh,lo]⟩
   | product=>
    right;left
    refine⟨newCost,?_⟩
    change 0<=6*(k-4*(D.n3:ℤ))+3*a-z+20*l-2*(D.n1:ℤ)+
     4*(((CQ.aea D s-2097152)/2+2*jO T)/2) at row
    have lo:4*(((CQ.aea D s-2097152)/2+2*jO T)/2) <=
      CQ.aea D s+4*ρ-4194304:=by
     unfold ρ
     clear*-ts
     omega
    change 0<=12*(k-4*(D.n3:ℤ))-(-jO (Uy s q r))-6*OY+4*a-d₁-z+40*l-3*(D.n1:ℤ)+
     4*(((CQ.aea D s-2097152)/2+2*jO T)/2) at aux40
    change 0<=6*(k-4*(D.n3:ℤ))+4*a+2*d₂-4*z+22*l-2*(D.n1:ℤ)+
     4*(((CQ.aea D s-2097152)/2+2*jO T)/2) at add43
    change 0<=9*(k-4*(D.n3:ℤ))-4*OY+3*a+d₂-z+30*l-2*(D.n1:ℤ)+
     4*(((CQ.aea D s-2097152)/2+2*jO T)/2) at add45
    change 0<=6*(k-4*(D.n3:ℤ))+2*a-z+20*l-(D.n1:ℤ)+3*(D.n3:ℤ)+
     4*(((CQ.aea D s-2097152)/2+2*jO T)/2) at fresh
    exact⟨by linarith only[row,lo],by linarith only[aux40,lo],by linarith only[add43,lo],by linarith only[add45,lo],by linarith only[fresh,lo]⟩
   | quotient=>
    refine Or.inr (Or.inr (Or.inl ⟨newCost,row,aux40,?_⟩))
    cases aux
    ·exact Or.inl fresh
    right
    have lo:8*(((CQ.aea D s-2097152)/2+2*jO T)/4) <=
      CQ.aea D s+4*ρ-4194304:=by
     unfold ρ
     clear*-ts
     omega
    simp only[O5.uey,ite_true,O5.ehE,O5.VG.cap] at fresh
    linarith only[fresh,lo]
   | a8j=>exact Or.inr (Or.inr (Or.inr ⟨newCost,row⟩))
 ·right
  have degP:2*dp+d₁+1<=a+h:=by
   have hb:=A.fre bn Pzero
   unfold a h dp d₁
   linarith only[hb]
  have cross38:=A.ltI B bn Pzero
  have odd:d₂<=fo:=by
   change fo=d₂+2*(B.den.natDegree:ℤ) at od
   omega
  refine⟨degP,?_,odd,?_,cross38,A.frf bn qn Pzero Rn p2 q2 width On,?_,?_⟩
  ·have f: -2*jO (Uy s q r)+2*OY <=
     4*k+dp+d₂+14*l-16*(D.n3:ℤ):=finite.1 Pzero
   linarith only[Di,f]
  ·rw[Di]
   exact total.1 Pzero
  ·have split:=A.mHe B Rn Tn Φn norm large
   change fo=d₂+2*(B.den.natDegree:ℤ) at od
   rcases split with left|right
   ·exact Or.inl (by linarith only[poleLower,od,left])
   ·exact Or.inr (by linarith only[poleLower,right])
  ·obtain⟨FL,prod39,paid,paidB⟩:=u9S.total A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width
    cap aij Pzero
   rw[Di]
   exact⟨paidB,paid,plus.2 (by cases g:c.zero;exact rfl;exact False.elim (Pzero (cp.abl.mp g)))⟩
end
end
end ProximityPrize.SubmissionBinaryLower.ubQ
