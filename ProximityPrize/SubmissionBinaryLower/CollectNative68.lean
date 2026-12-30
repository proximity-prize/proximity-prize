import ProximityPrize.SubmissionBinaryLower.Projection68
import ProximityPrize.SubmissionBinaryLower.NativeCompanionFinite6432
import ProximityPrize.SubmissionBinaryLower.NativeCompanionFinite6435
import ProximityPrize.SubmissionBinaryLower.PackOfFourthVAB47
import ProximityPrize.SubmissionBinaryLower.Narrow62Eight
set_option Elab.async false
set_option linter.all false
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

theorem uCMO {F:Type} (c:Tag) (set:Finset F) (k l s a d o z i b yy P R H T v w:F→ℤ):
    (∑ x∈set,ufS c (k x) (l x) (s x) (a x) (d x) (o x) (z x) (i x) (b x) (yy x) (P x) (R x) (H x) (T x) (v x) (w x))=
    ufS c (∑ x∈set,k x) (∑ x∈set,l x) (∑ x∈set,s x) (∑ x∈set,a x) (∑ x∈set,d x) (∑ x∈set,o x) (∑ x∈set,z x)
     (∑ x∈set,i x) (∑ x∈set,b x) (∑ x∈set,yy x) (∑ x∈set,P x) (∑ x∈set,R x) (∑ x∈set,H x) (∑ x∈set,T x)
     (∑ x∈set,v x) (∑ x∈set,w x):=by
  cases c<;>simp only[ufS,grade,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum]

theorem uCMN (c:Tag) (k l s a d o z i b yy P R H T v w j V₀ W₀:ℤ)
    (r:0≤ufS c k l s a d o z i b yy P R H T v w) (ij:i≤j) (vv:v≤V₀) (ww:w≤W₀):
    0≤ufS c k l s a d o z j b yy P R H T V₀ W₀:=by
  cases c<;>simp only[ufS,grade] at *<;>omega

set_option maxHeartbeats 3200000
private abbrev sharedCN78 (c:Tag) (flag active flat pure fine even deeper top:Bool) (tier:SecTier73)
 (k l s a d j z p b y R v B u e o h P T m D E V fo bd w78:ℤ) (result:Prop):Prop:=
  (0≤grade c k l s a d j z p b y P R v T ((Tag.route c).cap ((B-2097152)/2+2*T) m R) (slit72 c (Tag.limit c B D m) (a+2*R-(k+4*v)/2) (m+R-D))) →
  (0≤ue7 c k l s a d j z p b y P R v T ((Tag.route c).cap ((B-2097152)/2+2*T) m R) (Tag.limit c B D m)) →
  (0≤ufS c k l s a d j z p b y P R v T ((Tag.route c).cap ((B-2097152)/2+2*T) m R) (Tag.limit c B D m)) →
  (0≤ufP c flag k l s a d j z p b y P R v T V (Tag.limit c B D m) (cap63 c flag B D)) →
  (0≤ufT c flag active k l s a d j z p b y P R v T V (Tag.limit c B D m) (cap63 c flag B D) E) →
  (0≤ufK c flag active k l s a d j z p b y P R v T V (Tag.limit c B D m) (cap63 c flag B D) E) →
  (0≤ufb c flag active k l s a d j z p b y P R v T V (Tag.limit c B D m) (cap63 c flag B D) E) →
  (0≤ufp c flag active k l s a d j z p b y P R v T V (Tag.limit c B D m) (cap63 c flag B D) E) →
  (0≤ufH c flag flat k l s a d j z p b y P R v T V (Tag.limit c B D m) (cap63 c flag B D) ((B-2097152-4*T)/4)) →
  (0≤ufQ c flag flat pure k l s a d j z p b y P R v T V (Tag.limit c B D m) (cap63 c flag B D) ((B-2097152-4*T)/4)) →
  (0≤ufi c flag flat pure fine even k l s a d j z p b y P R v T V (Tag.limit c B D m) (cap63 c flag B D) ((B-2097152-4*T)/4) E (2*u)) →
  (0≤ufL c flag flat pure fine even k l s a d j z p b y P R v T V (Tag.limit c B D m) (cap63 c flag B D) ((B-2097152-4*T)/4) E (2*u)) →
  (∀ alt,0≤ufY c flag active flat pure fine even alt deeper top tier k l s a d j z p b y P R v T V (Tag.limit c B D m) (cap63 c flag B D) ((B-2097152-4*T)/4) E (2*u)) →
  (∀ n,Gate74 n c flag active flat pure fine even deeper top tier→0≤ufq n k l s a d j z p b y P R v T V (Tag.limit c B D m) w78 ((B-2097152-4*T)/4) E (u+bd)) →
  (0≤ufh c flag active k l s a d j z p b y P R v T V (Tag.limit c B D m) (cap63 c flag B D) E) →
  (V≤(Tag.route c).cap ((B-2097152)/2+2*T) m R) →
  (c=.pb→2*V≤4*T+max (k+4*v-2*o-2*R-2) (2*m)) →
  (Tag.zero c=true→m=u-y) →
  (4*(m+y)≤a+h-2*j) →
  (R=T+524288) →
  (2*D=e-2*o) →
  (l=1048576+o-e) →
  (fo=d+2*bd) → result
theorem uC9R {active flat pure fine even deeper top:Bool} {tier:SecTier73} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ} : sharedCN78 .four true active flat pure fine even deeper top tier k l s a d j z p b y R v B u e o h P T m D E V fo bd (cap63 .four true B D) ((0≤-8388580+36*p+(-4)*o+B+(-48)*v+12*(k+4*v)+4*e ∧ 0≤-4194276+92*p+18*R+(-4)*j+8*d+B+(-12)*v+(-14)*s+(-30)*z+(-54)*b+14*a+20*(k+4*v) ∧ 0≤-25165740+156*p+(-12)*o+4*j+8*d+3*B+(-72)*v+(-4)*s+4*z+(-68)*b+36*(k+4*v)+12*e ∧ 0≤-1048576+5*p+(-1)*o+(-1)*d+(-5)*v+s+(-2)*z+(-1)*b+(k+4*v)+e ∧ (0≤40*p+(-44)*v+(-6)*z+2*a+12*(k+4*v)+4*e+(-4)*o+1*B+ -8388580∨0≤20*p+(-22)*v+(-3)*z+1*a+6*(k+4*v)+1*e+1*B+ -4194276) ∧ 0≤(k+4*v)+(-3)*v+(-1)*s+a+(-2)*z+5*p+(-4)*b+R ∧ 0≤23*p+(-20)*v+(-8)*z+a+5*(k+4*v)+3*e+(-3)*o+(-4)*d+-3145728) ∨ (0≤-4194276+92*p+18*R+(-4)*j+8*d+B+(-12)*v+(-14)*s+(-30)*z+(-54)*b+14*a+20*(k+4*v) ∧ 0≤-4194276+18*p+B+(-24)*v+6*(k+4*v)+e ∧ 0≤-100662484+624*p+20*o+16*j+32*d+29*B+(-288)*v+(-16)*s+16*z+(-272)*b+144*(k+4*v)+14*e ∧ 0≤-16777188+80*p+(-12)*o+(-16)*d+B+(-80)*v+16*s+(-32)*z+(-16)*b+16*(k+4*v)+14*e ∧ (0≤40*p+(-44)*v+(-6)*z+2*a+12*(k+4*v)+4*e+(-4)*o+1*B+ -8388580∨0≤20*p+(-22)*v+(-3)*z+1*a+6*(k+4*v)+1*e+1*B+ -4194276) ∧ 0≤(k+4*v)+(-3)*v+(-1)*s+a+(-2)*z+5*p+(-4)*b+R ∧ 0≤23*p+(-20)*v+(-8)*z+a+5*(k+4*v)+3*e+(-3)*o+(-4)*d+-3145728)):=by
 intro first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 wide bonus67b vc strong zero cap tr de loss den
 have price77Df1:=wide .price77Df1 .price77Df1
 have extra0:=wide .fourth0_0 .fourth0_0
 have low:=uc2 false
 have high:=uc2 true
 have c75:=wide .c75f1 .c75f1
 clear uc2 wide
 simp only[slit72,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,cap63,
  ite_false,ite_true,Tag.zero,Tag.route,Tag.limit,ufS,ue7,grade,ufq,Route.cap,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at *
 omega
theorem uC9S {active flat pure fine even deeper top:Bool} {tier:SecTier73} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ} : sharedCN78 .four false active flat pure fine even deeper top tier k l s a d j z p b y R v B u e o h P T m D E V fo bd (cap63 .four false B D) ((0≤-12582828+76*p+12*R+(-8)*j+24*d+3*B+(-88)*v+(-12)*s+4*z+(-8)*b+12*a+24*(k+4*v) ∧ 0≤-4194276+28*p+4*R+4*d+B+(-32)*v+(-4)*s+(-4)*z+4*a+8*(k+4*v) ∧ 0≤6*p+(-2)*v+(-3)*z+(-4)*b+1*a+1*(k+4*v)+1*R+(-1)*s ∧ 0≤36*p+(-28)*v+(-12)*z+4*a+8*(k+4*v)+2*e+(-2)*o+4*R+2*j+(-4)*d+B+-6291428)):=by
 intro first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 wide bonus67b vc strong zero cap tr de loss den
 have price77Df3:=wide .price77Df3 .price77Df3
 have extra0:=wide .fourth2_0 .fourth2_0
 have low:=uc2 false
 have high:=uc2 true
 clear uc2 wide
 simp only[slit72,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,cap63,
  ite_false,ite_true,Tag.zero,Tag.route,Tag.limit,ufS,ue7,grade,ufq,Route.cap,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at *
 omega
theorem uC9M {flag flat pure fine even deeper top:Bool} {tier:SecTier73} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ} : sharedCN78 .eight flag false flat pure fine even deeper top tier k l s a d j z p b y R v B u e o h P T m D E V fo bd (cap63 .eight flag B D) ((0≤-3145728+59*p+(-3)*o+2*R+(-5)*j+10*d+(-61)*v+(-16)*s+(-6)*z+(-16)*b+5*a+17*(k+4*v)+3*e ∧ 0≤40*p+8*j+(-12)*d+108*v+(-12)*s+(-12)*z+2*a+9*(k+4*v) ∧ 0≤-2097152+30*p+(-2)*o+2*R+(-3)*j+4*d+(-28)*v+(-6)*s+(-4)*z+(-16)*b+3*a+8*(k+4*v)+2*e ∧ 0≤29*p+2*R+j+(-30)*v+(-10)*s+(-4)*z+(-15)*b+3*a+8*(k+4*v) ∧ eighthParity76 k l s a d j z p b R v ∧ 0≤-1048576+8*(k+4*v)+(-8)*v+(-1)*o+e+(-8)*s+3*a+9*d+(-4)*j+(-5)*z+31*p+(-17)*b+2*R ∧ 0≤a+5*z+(-6)*E+34*p+(-32)*v+(-6)*z+2*a+9*(k+4*v)+2*e+(-2)*o+(-8)*s+-2097152+34*p+(-32)*v+(-6)*z+2*a+9*(k+4*v)+2*e+(-2)*o+(-8)*s+-2097152 ∧ 0≤34*p+(-32)*v+(-6)*z+2*a+9*(k+4*v)+2*e+(-2)*o+(-8)*s+-2097152 ∧ 0≤18757*p+(-21769)*v+189*z+(-56)*b+1372*a+6094*(k+4*v)+96*e+(-96)*o+7*R+(-2607)*j+7725*d+(-7931)*s+(-432)*E+-100663296)):=by
 intro first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 wide bonus67b vc strong zero cap tr de loss den
 have excBound77:=wide .excBound77 .excBound77
 have price77Dfw7:=wide .price77Dfw7 .price77Dfw7
 have extra0:=wide .eighth520_0 .eighth520_0
 have extra1:=wide .eighth520_1 .eighth520_1
 have eighth520Parity:=wide .eighth520Parity .eighth520Parity
 have p78uDfw0:=wide .p78uDfw0 .p78uDfw0
 have low:=uc2 false
 have high:=uc2 true
 clear uc2 wide
 simp only[slit72,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,cap63,
  ite_false,ite_true,Tag.zero,Tag.route,Tag.limit,ufS,ue7,grade,ufq,Route.cap,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at *
 unfold eighthParity76
 exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩
theorem uC9N {flat pure fine even deeper top:Bool} {tier:SecTier73} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ} : sharedCN78 .eight false true flat pure fine even deeper top tier k l s a d j z p b y R v B u e o h P T m D E V fo bd (cap63 .eight false B D) ((0≤-3145728+59*p+(-3)*o+2*R+(-5)*j+10*d+(-61)*v+(-16)*s+(-6)*z+(-16)*b+5*a+17*(k+4*v)+3*e ∧ 0≤-1048576+31*p+(-1)*o+2*R+(-4)*j+9*d+(-8)*v+(-8)*s+(-5)*z+(-17)*b+3*a+8*(k+4*v)+e ∧ 0≤-1048562+4*p+(-1)*o+(-1)*R+2*j+2*y+2*u+(-2)*d+(-4)*v+(-1)*z+(-2)*b+(k+4*v)+e ∧ 0≤2*k-2*l+s-a+d-z+8*p+y+u-R+7 ∧ 0≤20*p+(-20)*v+(-4)*z+(-8)*b+5*(k+4*v)+4*e+(-4)*o+(-2)*R+j+4*y+3*u+-4194283)):=by
 intro first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 wide bonus67b vc strong zero cap tr de loss den
 have price77Dfx:=wide .price77Dfx .price77Dfx
 have extra0:=wide .eighth521_0 .eighth521_0
 have low:=uc2 false
 have high:=uc2 true
 clear uc2 wide
 simp only[slit72,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,cap63,
  ite_false,ite_true,Tag.zero,Tag.route,Tag.limit,ufS,ue7,grade,ufq,Route.cap,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at *
 exact ⟨by omega,by omega,by omega,by omega⟩
theorem uC9O {flat pure fine even deeper top:Bool} {tier:SecTier73} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ} : sharedCN78 .eight true true flat pure fine even deeper top tier k l s a d j z p b y R v B u e o h P T m D E V fo bd (cap63 .eight true B D) ((0≤-1048576+31*p+(-1)*o+2*R+(-4)*j+9*d+(-8)*v+(-8)*s+(-5)*z+(-17)*b+3*a+8*(k+4*v)+e ∧ 0≤-1048576+23*p+(-1)*o+R+(-1)*j+3*d+(-27)*v+(-7)*s+(-1)*z+(-8)*b+2*a+7*(k+4*v)+e ∧ 0≤-2097152+17*p+(-2)*o+R+(-3)*d+(-15)*v+(-1)*s+(-5)*z+(-8)*b+2*a+4*(k+4*v)+2*e ∧ 0≤-1048569+5*p+(-1)*o+(-1)*R+2*j+y+u+(-4)*d+(-8)*v+(-1)*s+z+2*(k+4*v)+e ∧ 0≤7*k-5*l+s+2*a+3*d-5*j-4*z+26*p-8*b+R+4*v ∧ 0≤-1048569+2*(k+4*v)+(-8)*v+(-1)*o+e+(-1)*s+d+6*p+y+(-1)*R+u ∧ 0≤-3145728+17*(k+4*v)+(-61)*v+(-3)*o+3*e+(-16)*s+5*a+10*d+(-5)*j+(-6)*z+59*p+(-16)*b+2*R ∧ 0≤81*p+(-64)*v+(-23)*z+5*a+19*(k+4*v)+4*e+(-4)*o+(-17)*s+-4194304)):=by
 intro first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 wide bonus67b vc strong zero cap tr de loss den
 have price77Dfy:=wide .price77Dfy .price77Dfy
 have extra0:=wide .eighth522_0 .eighth522_0
 have low:=uc2 false
 have high:=uc2 true
 clear uc2 wide
 simp only[slit72,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,cap63,
  ite_false,ite_true,Tag.zero,Tag.route,Tag.limit,ufS,ue7,grade,ufq,Route.cap,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at *
 exact ⟨by omega,by omega,by omega,by omega,by omega⟩
theorem uC9y {active flat pure fine even deeper top:Bool} {tier:SecTier73} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ} : sharedCN78 .ha true active flat pure fine even deeper top tier k l s a d j z p b y R v B u e o h P T m D E V fo bd (cap63 .ha true B D) ((0≤-29360017+148*p+(-28)*o+(-8)*R+(-20)*j+37*y+37*u+40*d+(-168)*v+(-20)*s+(-8)*z+20*a+46*(k+4*v)+28*e ∧ 0≤-2097152+10*p+(-2)*o+(-8)*v+(-1)*z+(-1)*b+a+2*(k+4*v)+2*e ∧ 0≤-1048573+5*p+(-1)*o+(-1)*j+y+u+2*d+(-4)*v+(-1)*z+(-1)*b+a+(k+4*v)+e ∧ 0≤3*k-2*l+7*d-4*j+5*z+13*p-8*b+2*y-R+2*v+(u-y+3) ∧ 0≤26*p+(-18)*v+7*z+(-14)*b+a+6*(k+4*v)+4*e+(-4)*o+(-10)*j+16*d+-4194304)):=by
 intro first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 wide bonus67b vc strong zero cap tr de loss den
 have price77Dgg:=wide .price77Dgg .price77Dgg
 have extra0:=wide .root410_0 .root410_0
 have haRoot:=wide .rootHa76 .rootHa76
 have low:=uc2 false
 have high:=uc2 true
 clear uc2 wide
 simp only[slit72,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,cap63,
  ite_false,ite_true,Tag.zero,Tag.route,Tag.limit,ufS,ue7,grade,ufq,Route.cap,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at *
 omega
theorem uC9z {active flat pure fine even deeper top:Bool} {tier:SecTier73} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ} : sharedCN78 .ha false active flat pure fine even deeper top tier k l s a d j z p b y R v B u e o h P T m D E V fo bd (cap63 .ha false B D) ((0≤-1572858+8*p+(-1)*o+R+2*y+2*u+(-8)*v+z+(-1)*b+2*(k+4*v)+e ∧ 0≤111+100*p+4*j+37*y+37*u+42*d+(-100)*v+(-50)*s+(-23)*z+23*a+25*(k+4*v) ∧ 0≤-1048576+7*p+(-1)*o+(-1)*R+(-6)*v+(-1)*s+z+(-2)*b+2*(k+4*v)+e ∧ 0≤10*p+(-12)*v+1*a+3*(k+4*v)+1*e+(-1)*o+2*y+2*u+2*d+(-3)*s+ -1048570 ∧ 0≤23*p+(-16)*v+5*z+(-12)*b+5*(k+4*v)+e+(-1)*o+(-2)*R+y+u+4*d+(-6)*s+-1048573 ∧ 0≤18*p+(-14)*v+4*(k+4*v)+4*e+(-4)*o+5*j+4*y+4*u+(-8)*d+-4194292)):=by
 intro first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 wide bonus67b vc strong zero cap tr de loss den
 have price77Dgh:=wide .price77Dgh .price77Dgh
 have p78uDgh0:=wide .p78uDgh0 .p78uDgh0
 have extra0:=wide .root411_0 .root411_0
 have low:=uc2 false
 have high:=uc2 true
 clear uc2 wide
 simp only[slit72,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,cap63,
  ite_false,ite_true,Tag.zero,Tag.route,Tag.limit,ufS,ue7,grade,ufq,Route.cap,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at *
 omega
theorem uC90 {flag active flat pure fine even deeper top:Bool} {tier:SecTier73} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ} : sharedCN78 .hb flag active flat pure fine even deeper top tier k l s a d j z p b y R v B u e o h P T m D E V fo bd (cap63 .hb flag B D) ((0≤-1048573+8*p+(-1)*o+(-1)*j+y+u+2*d+(-7)*v+(-1)*s+(-2)*z+(-3)*b+a+2*(k+4*v)+e ∧ 0≤-1048567+12*p+(-1)*o+(-2)*R+2*j+4*y+3*u+2*d+(-3)*v+(-2)*s+(-5)*b+(-1)*a+2*(k+4*v)+e ∧ 0≤2*k-l-s+a+2*d-j-z+7*p-3*b+2*y+(u-y+3) ∧ 0≤20*p+(-13)*v+(-4)*z+(-12)*b+2*a+5*(k+4*v)+2*e+(-2)*o+4*y+4*u+(-3)*s+-2097140)):=by
 intro first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 wide bonus67b vc strong zero cap tr de loss den
 have p78uDgi0:=wide .p78uDgi0 .p78uDgi0
 have low:=uc2 false
 have high:=uc2 true
 clear uc2 wide
 simp only[slit72,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,cap63,
  ite_false,ite_true,Tag.zero,Tag.route,Tag.limit,ufS,ue7,grade,ufq,Route.cap,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at *
 omega
theorem uC92 {flag active flat pure fine even deeper top:Bool} {tier:SecTier73} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ} : sharedCN78 .tilt flag active flat pure fine even deeper top tier k l s a d j z p b y R v B u e o h P T m D E V fo bd (cap63 .tilt flag B D) ((0≤-1048576+7*p+(-1)*o+2*d+(-4)*v+(-4)*z+2*a+(k+4*v)+e ∧ 0≤-2097152+10*p+(-2)*o+(-8)*v+(-1)*z+(-2)*b+a+2*(k+4*v)+2*e ∧ 0≤12*p+(-12)*v+(-6)*z+4*a+3*(k+4*v)+2*e+(-2)*o+(-6)*j+12*d+ -2097152)):=by
 intro first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 wide bonus67b vc strong zero cap tr de loss den
 have low:=uc2 false
 have high:=uc2 true
 clear uc2 wide
 simp only[slit72,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,cap63,
  ite_false,ite_true,Tag.zero,Tag.route,Tag.limit,ufS,ue7,grade,ufq,Route.cap,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at *
 omega
theorem uC9P {flag active flat pure fine even deeper top:Bool} {tier:SecTier73} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ} : sharedCN78 .ea flag active flat pure fine even deeper top tier k l s a d j z p b y R v B u e o h P T m D E V fo bd (cap63 .ea flag B D) ((0≤-12582912+48*p+(-4)*R+8*j+(-8)*y+8*u+(-16)*d+3*B+(-48)*v+16*(k+4*v)+4*e ∧ 0≤-12582912+64*p+(-4)*R+(-8)*j+(-8)*y+8*u+16*d+3*B+(-40)*v+(-8)*z+(-16)*b+8*a+16*(k+4*v)+4*e ∧ 0≤224*p+(-168)*v+(-56)*z+16*a+56*(k+4*v)+8*e+(-8)*o+28*R+32*j+(-72)*d+7*B+-37748736 ∧ 0≤24*p+(-24)*v+(-8)*z+4*a+6*(k+4*v)+4*R+B+8*E+-4194304)):=by
 intro first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 wide bonus67b vc strong zero cap tr de loss den
 have price77Dfz:=wide .price77Dfz .price77Dfz
 have p78uDfz0:=wide .p78uDfz0 .p78uDfz0
 have low:=uc2 false
 have high:=uc2 true
 clear uc2 wide
 simp only[slit72,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,cap63,
  ite_false,ite_true,Tag.zero,Tag.route,Tag.limit,ufS,ue7,grade,ufq,Route.cap,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at *
 omega
theorem uC9Q {flag active flat pure fine even deeper top:Bool} {tier:SecTier73} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ} : sharedCN78 .eb flag active flat pure fine even deeper top tier k l s a d j z p b y R v B u e o h P T m D E V fo bd (cap63 .eb flag B D) ((0≤-4194304+28*p+4*R+4*y+4*d+B+(-32)*v+(-4)*s+(-4)*z+4*a+8*(k+4*v) ∧ 0≤-4194304+24*p+4*R+B+(-32)*v+(-4)*s+4*a+8*(k+4*v))):=by
 intro first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 wide bonus67b vc strong zero cap tr de loss den
 have extra0:=wide .even1_0 .even1_0
 have low:=uc2 false
 have high:=uc2 true
 clear uc2 wide
 simp only[slit72,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,cap63,
  ite_false,ite_true,Tag.zero,Tag.route,Tag.limit,ufS,ue7,grade,ufq,Route.cap,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at *
 omega
theorem uC9s {active flat pure fine even deeper top:Bool} {tier:SecTier73} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ} : sharedCN78 .pa false active flat pure fine even deeper top tier k l s a d j z p b y R v B u e o h P T m D E V fo bd (cap63 .pa false B D) ((0≤-18874368+96*p+24*R+12*j+(-8)*d+3*B+(-96)*v+(-4)*z+(-16)*b+8*a+24*(k+4*v) ∧ 0≤-20971520+92*p+20*R+2*j+5*B+(-48)*v+6*s+(-26)*b+12*a+22*(k+4*v) ∧ 0≤4*p+(-4)*v+(-1)*s+(-2)*z+a+(k+4*v) ∧ 0≤28*p+(-32)*v+(-4)*z+4*a+8*(k+4*v)+4*R+1*B+(-4)*s+ -4194304)):=by
 intro first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 wide bonus67b vc strong zero cap tr de loss den
 have extra0:=wide .product0_0 .product0_0
 have low:=uc2 false
 have high:=uc2 true
 have c75:=wide .c75gW .c75gW
 clear uc2 wide
 simp only[slit72,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,cap63,
  ite_false,ite_true,Tag.zero,Tag.route,Tag.limit,ufS,ue7,grade,ufq,Route.cap,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at *
 omega
theorem uC9t {active flat pure fine even deeper top:Bool} {tier:SecTier73} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ} : sharedCN78 .pa true active flat pure fine even deeper top tier k l s a d j z p b y R v B u e o h P T m D E V fo bd (cap63 .pa true B D) ((0≤-6291456+28*p+(-2)*o+2*j+(-2)*d+B+(-18)*v+(-2)*z+(-4)*b+2*a+8*(k+4*v)+2*e ∧ 0≤-18874368+96*p-96*v-4*z-16*b+8*a+24*(k+4*v)+24*R+12*j-8*d+3*B) ∨ (0≤-3145728+14*p+o+j+(-1)*d+B+(-9)*v+(-1)*z+(-2)*b+a+4*(k+4*v) ∧ 0≤96*p+(-96)*v+(-4)*z+(-16)*b+8*a+24*(k+4*v)+24*R+12*j+(-8)*d+3*B+ -18874368)):=by
 intro first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 wide bonus67b vc strong zero cap tr de loss den
 have low:=uc2 false
 have high:=uc2 true
 clear uc2 wide
 simp only[slit72,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,cap63,
  ite_false,ite_true,Tag.zero,Tag.route,Tag.limit,ufS,ue7,grade,ufq,Route.cap,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at *
 omega
theorem uC9u {flag active flat pure fine even deeper top:Bool} {tier:SecTier73} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ} : sharedCN78 .pb flag active flat pure fine even deeper top tier k l s a d j z p b y R v B u e o h P T m D E V fo bd (capDiffZ78 .pb flag B D ((e-(k+4*v))/2) ((k+4*v)-2*a-4*R)) ((0≤-2097152+8*p+4*j+B+(-8)*v+2*(k+4*v) ∧ 0≤-29360128+142*p+56*j+14*y+(-70)*d+14*B+(-77)*v+(-42)*z+(-2)*b+14*a+28*(k+4*v) ∧ 0≤-524288+2*p+(-1)*o+j+(-2)*v+(k+4*v) ∧ 0≤-2097152+8*p+4*j+2*y+(-2)*d+B+(-8)*v+2*z+(-2)*b+2*(k+4*v) ∧ 0≤-2097152+8*p-8*v+2*(k+4*v)+4*j+2*y-2*d+1*B ∧ 0≤-7864320+11*(k+4*v)+(-42)*v+3*a+2*d+j+(-2)*z+51*p+(-15)*b+7*R+2*B ∧ 0≤18*p+(-20)*v+(-2)*b+a+5*(k+4*v)+3*R+j+2*y+B+-3670016 ∧ 0≤-4194304+16*p+(-16)*v+4*(k+4*v)+8*j+4*y+(-4)*d+2*B) ∨ (0≤-2097152+8*p+4*j+B+(-8)*v+2*(k+4*v) ∧ 0≤-29360128+142*p+56*j+14*y+(-70)*d+14*B+(-77)*v+(-42)*z+(-2)*b+14*a+28*(k+4*v) ∧ 0≤-7864320+51*p+7*R+j+2*d+2*B+(-42)*v+(-2)*z+(-15)*b+3*a+11*(k+4*v) ∧ 0≤-7340032+74*p+14*R+10*j+(-12)*y+12*u+(-12)*d+(-55)*v+(-8)*s+(-12)*z+(-18)*b+6*a+14*(k+4*v) ∧ 0≤-7864320+22*p+15*R+13*j+(-13)*y+14*u+(-12)*d+(-15)*v+4*s+2*z+(-6)*b+3*a+5*(k+4*v) ∧ (0≤2*p+(-2)*v+1*(k+4*v)+(-1)*o+1*j+ -524288∨0≤4*p+(-4)*v+1*(k+4*v)+2*R+2*j+(-2)*y+2*u+ -1048576) ∧ 0≤-2097152+8*p-8*v+2*z-2*b+2*(k+4*v)+4*j+2*y-2*d+B ∧ 0≤-2097152+2*(k+4*v)+(-8)*v+(-2)*d+4*j+8*p+2*y+B)):=by
 intro first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 wide bonus67b vc strong zero cap tr de loss den
 have extra0:=wide .product3_0 .product3_0
 have price77Z:=wide .price77Z .price77Z
 have extra76gZ:=wide .extra76gZ .extra76gZ
 have low:=uc2 false
 have high:=uc2 true
 have key75:=strong rfl
 clear uc2 wide
 simp only[slit72,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,cap63,
  ite_false,ite_true,Tag.zero,Tag.route,Tag.limit,ufS,ue7,grade,ufq,Route.cap,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at *
 omega
theorem uC9v {flag active pure fine even deeper top:Bool} {tier:SecTier73} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ} : sharedCN78 .qa flag active false pure fine even deeper top tier k l s a d j z p b y R v B u e o h P T m D E V fo bd (cap63 .qa flag B D) ((0≤-3145728+13*p+(-3)*o+(-2)*R+(-12)*v+(-1)*a+4*(k+4*v)+3*e ∧ 0≤-3145727+13*p+(-3)*o+2*R+(-12)*v+a+3*(k+4*v)+3*e) ∨ (0≤-3145728+13*p+(-3)*o+(-2)*R+(-12)*v+(-1)*a+4*(k+4*v)+3*e ∧ 0≤-3145727+13*p+(-3)*o+2*R+(-12)*v+a+3*(k+4*v)+3*e) ∨ (0≤-3145728+13*p+(-1)*o+(-2)*y+2*u+(-12)*v+(-1)*a+4*(k+4*v)+2*e) ∨ (0≤-3145728+13*p+(-1)*o+(-2)*y+2*u+(-12)*v+(-1)*a+4*(k+4*v)+2*e)):=by
 intro first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 wide bonus67b vc strong zero cap tr de loss den
 have low:=uc2 false
 have high:=uc2 true
 clear uc2 wide
 simp only[slit72,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,cap63,
  ite_false,ite_true,Tag.zero,Tag.route,Tag.limit,ufS,ue7,grade,ufq,Route.cap,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at *
 omega
theorem uC9w {flag active pure fine even deeper top:Bool} {tier:SecTier73} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ} : sharedCN78 .qa flag active true pure fine even deeper top tier k l s a d j z p b y R v B u e o h P T m D E V fo bd (cap63 .qa flag B D) ((0≤-3145728+13*p+(-3)*o+(-2)*R+(-12)*v+(-1)*a+4*(k+4*v)+3*e ∧ 0≤-3145727+13*p+(-3)*o+2*R+(-12)*v+a+3*(k+4*v)+3*e) ∨ (0≤-3145728+13*p+(-3)*o+(-2)*R+(-12)*v+(-1)*a+4*(k+4*v)+3*e ∧ 0≤-3145727+13*p+(-3)*o+2*R+(-12)*v+a+3*(k+4*v)+3*e) ∨ (0≤-3145728+13*p+(-1)*o+(-2)*y+2*u+(-12)*v+(-1)*a+4*(k+4*v)+2*e) ∨ (0≤-3145728+13*p+(-1)*o+(-2)*y+2*u+(-12)*v+(-1)*a+4*(k+4*v)+2*e)):=by
 intro first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 wide bonus67b vc strong zero cap tr de loss den
 have low:=uc2 false
 have high:=uc2 true
 clear uc2 wide
 simp only[slit72,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,cap63,
  ite_false,ite_true,Tag.zero,Tag.route,Tag.limit,ufS,ue7,grade,ufq,Route.cap,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at *
 omega
theorem uC9x {flag active flat pure fine even deeper top:Bool} {tier:SecTier73} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ} : sharedCN78 .qb flag active flat pure fine even deeper top tier k l s a d j z p b y R v B u e o h P T m D E V fo bd (cap63 .qb flag B D) ((0≤-1048576+23*p+(-1)*o+(-2)*R+3*j+4*y+4*u+2*d+(-10)*v+(-4)*s+(-2)*z+(-15)*b+3*(k+4*v)+e)):=by
 intro first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 wide bonus67b vc strong zero cap tr de loss den
 have low:=uc2 false
 have high:=uc2 true
 clear uc2 wide
 simp only[slit72,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,cap63,
  ite_false,ite_true,Tag.zero,Tag.route,Tag.limit,ufS,ue7,grade,ufq,Route.cap,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at *
 omega
theorem uC9T {flag active flat pure fine even deeper top:Bool} {tier:SecTier73} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ} : sharedCN78 .lg flag active flat pure fine even deeper top tier k l s a d j z p b y R v B u e o h P T m D E V fo bd (cap63 .lg flag B D) ((0≤-1048576+5*p+(-1)*o+j+(-2)*d+(-4)*v+(-1)*z+(k+4*v)+e ∧ 0≤-1048576+5*p-4*v-1*b+1*(k+4*v)+1*e-1*o)):=by
 intro first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 wide bonus67b vc strong zero cap tr de loss den
 have extra0:=wide .logarithm0_0 .logarithm0_0
 have extra76f4:=wide .extra76f4 .extra76f4
 have low:=uc2 false
 have high:=uc2 true
 clear uc2 wide
 simp only[slit72,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,cap63,
  ite_false,ite_true,Tag.zero,Tag.route,Tag.limit,ufS,ue7,grade,ufq,Route.cap,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at *
 omega
theorem uC9V {flag active flat pure fine even deeper top:Bool} {tier:SecTier73} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ} : sharedCN78 .np flag active flat pure fine even deeper top tier k l s a d j z p b y R v B u e o h P T m D E V fo bd (cap63 .np flag B D) ((0≤-4194304+16*p+4*R+4*d+4*P+B+(-16)*v+4*(k+4*v))):=by
 intro first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 wide bonus67b vc strong zero cap tr de loss den
 have low:=uc2 false
 have high:=uc2 true
 clear uc2 wide
 simp only[slit72,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,cap63,
  ite_false,ite_true,Tag.zero,Tag.route,Tag.limit,ufS,ue7,grade,ufq,Route.cap,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at *
 omega
theorem uC9r {flag active flat pure fine even deeper top:Bool} {tier:SecTier73} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ} : sharedCN78 .ns flag active flat pure fine even deeper top tier k l s a d j z p b y R v B u e o h P T m D E V fo bd (cap63 .ns flag B D) ((0≤-6291456+32*p+(-6)*o+6*j+2*d+14*P+(-20)*v+(-4)*s+(-2)*z+(-4)*a+5*(k+4*v)+6*e)):=by
 intro first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 wide bonus67b vc strong zero cap tr de loss den
 have low:=uc2 false
 have high:=uc2 true
 clear uc2 wide
 simp only[slit72,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,cap63,
  ite_false,ite_true,Tag.zero,Tag.route,Tag.limit,ufS,ue7,grade,ufq,Route.cap,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at *
 omega
theorem uC9W {flag active pure fine even deeper top:Bool} {tier:SecTier73} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ} : sharedCN78 .nq flag active false pure fine even deeper top tier k l s a d j z p b y R v B u e o h P T m D E V fo bd (cap63 .nq flag B D) ((0≤-3145728+24*p+(-3)*o+(-2)*R+2*j+(-1)*d+3*P+(-26)*v+(-6)*s+7*(k+4*v)+3*e ∧ 0≤-4718592+49*p+(-4)*o+(-1)*R+4*d+4*P+(-48)*v+(-10)*s+(-1)*z+(-8)*b+a+12*(k+4*v)+4*e ∧ 0≤-16777216+88*p+(-4)*o+8*R+8*j+16*P+3*B+(-32)*v+(-8)*z+(-24)*b+8*a+16*(k+4*v)+4*e ∧ 0≤28*p+(-32)*v+(-2)*z+2*a+8*(k+4*v)+3*e+(-3)*o+(-2)*R+1*j+2*d+4*P+(-8)*s+2*E+ -3145728 ∧ 0≤-6291456+57*p-63*v-4*z-b+4*a+16*(k+4*v)+6*e-6*o-4*R+j+6*d+8*P-16*s+E ∧ 0≤4*p+(-4)*v+(-1)*z+a+(k+4*v)+d+P+(-2)*s ∧ 0≤-3145728+7*(k+4*v)+(-28)*v+(-3)*o+3*e+(-6)*s+a+3*d+(-1)*z+25*p+(-1)*b+3*P+(-2)*R ∧ 0≤66*p+(-38)*v+(-5)*z+(-20)*b+5*a+11*(k+4*v)+10*R+8*j+16*P+3*B+(-2)*s+6*E+-12582912)):=by
 intro first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 wide bonus67b vc strong zero cap tr de loss den
 have price77Df6:=wide .price77Df6 .price77Df6
 have p78uDf60:=wide .p78uDf60 .p78uDf60
 have low:=uc2 false
 have high:=uc2 true
 clear uc2 wide
 simp only[slit72,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,cap63,
  ite_false,ite_true,Tag.zero,Tag.route,Tag.limit,ufS,ue7,grade,ufq,Route.cap,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at *
 omega
theorem uC9X {flag active deeper top:Bool} {tier:SecTier73} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ} : sharedCN78 .nq flag active true true true false deeper top tier k l s a d j z p b y R v B u e o h P T m D E V fo bd (cap63 .nq flag B D) ((0≤-6291456+24*p+(-6)*o+(-4)*R+(-1)*j+4*y+46*u+13*d+7*P+(-9)*v+(-6)*s+(-5)*z+(-2)*b+6*a+5*(k+4*v)+6*e)):=by
 intro first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 wide bonus67b vc strong zero cap tr de loss den
 have low:=uc2 false
 have high:=uc2 true
 clear uc2 wide
 simp only[slit72,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,cap63,
  ite_false,ite_true,Tag.zero,Tag.route,Tag.limit,ufS,ue7,grade,ufq,Route.cap,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at *
 omega
theorem uC9Y {flag active:Bool} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ} : sharedCN78 .nq flag active true true true true true false .two k l s a d j z p b y R v B u e o h P T m D E V fo bd (cap63 .nq flag B D) ((0≤-2097152+4*p+(-2)*o+2*j+10*u+(-7)*d+2*P+5*fo+(-2)*z+2*a+2*e ∧ 0≤-5767168+12*p-4*v-2*z+2*a+1*(k+4*v)+4*e-4*o+2*R-2*j+24*u-1*d+6*P+12*fo)):=by
 intro first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 wide bonus67b vc strong zero cap tr de loss den
 have extra0:=wide .nq2_low_s2_0 .nq2_low_s2_0
 have extra76f9:=wide .extra76f9 .extra76f9
 have low:=uc2 false
 have high:=uc2 true
 clear uc2 wide
 simp only[slit72,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,cap63,
  ite_false,ite_true,Tag.zero,Tag.route,Tag.limit,ufS,ue7,grade,ufq,Route.cap,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at *
 omega
theorem uAkc {flag active:Bool} {tier:SecTier73} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ} (lv:utO tier) : sharedCN78 .nq flag active true true true true true false tier k l s a d j z p b y R v B u e o h P T m D E V fo bd (cap63 .nq flag B D) ((0≤-5242880+49*p+(-5)*o+(-8)*R+3*j+6*d+12*P+(-50)*v+(-19)*s+(-7)*z+7*a+14*(k+4*v)+5*e ∧ 0≤-20971520+144*p+(-16)*o+(-16)*R+4*j+16*d+24*P+B+(-120)*v+(-24)*s+(-12)*z+(-16)*b+12*a+32*(k+4*v)+16*e ∧ 0≤18*p+(-20)*v+(-1)*z+1*a+5*(k+4*v)+1*e+(-1)*o+(-1)*j+4*d+2*P+(-6)*s+ -1048576 ∧ 0≤-2097152+12*p-10*v+3*(k+4*v)+1*e-1*o+1*j+1*d+3*P-2*s ∧ 0≤5*p+(-4)*v+(-1)*z+a+(k+4*v)+d+P+(-2)*s)):=by
 intro first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 wide bonus67b vc strong zero cap tr de loss den
 have extra0:=wide .nq2_low_g4_0 (.nq2_low_g4_0 lv)
 have extra76f8:=wide .extra76f8 (.extra76f8 lv)
 have p78uDf80:=wide .p78uDf80 (.p78uDf80 lv)
 have low:=uc2 false
 have high:=uc2 true
 have c75:=wide .c75f8 (.c75f8 lv)
 clear uc2 wide
 simp only[slit72,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,cap63,
  ite_false,ite_true,Tag.zero,Tag.route,Tag.limit,ufS,ue7,grade,ufq,Route.cap,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at *
 omega
theorem uC9Z {flag active:Bool} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ} : sharedCN78 .nq flag active true true true true true true .two k l s a d j z p b y R v B u e o h P T m D E V fo bd (cap63 .nq flag B D) ((0≤-5242880+49*p+(-5)*o+(-8)*R+3*j+6*d+12*P+(-50)*v+(-19)*s+(-7)*z+7*a+14*(k+4*v)+5*e ∧ 0≤-524288+2*p+2*R+6*u+(-1)*d+3*fo+(-2)*z+2*a ∧ 0≤46*p+(-18)*z+(-2)*b+18*a+2*R+38*u+37*d+48*P+19*fo+(-42)*s)):=by
 intro first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 wide bonus67b vc strong zero cap tr de loss den
 have extra0:=wide .nq2_tpl_s2_0 .nq2_tpl_s2_0
 have low:=uc2 false
 have high:=uc2 true
 have c75:=wide .c75gB .c75gB
 clear uc2 wide
 simp only[slit72,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,cap63,
  ite_false,ite_true,Tag.zero,Tag.route,Tag.limit,ufS,ue7,grade,ufq,Route.cap,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at *
 omega
theorem uAkd {flag active:Bool} {tier:SecTier73} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ} (lv:utO tier) : sharedCN78 .nq flag active true true true true true true tier k l s a d j z p b y R v B u e o h P T m D E V fo bd (cap63 .nq flag B D) ((0≤-5242880+53*p+(-5)*o+(-8)*R+3*j+7*d+13*P+(-54)*v+(-21)*s+(-7)*z+7*a+15*(k+4*v)+5*e ∧ 0≤152*p+(-152)*v+(-19)*z+(-21)*b+19*a+38*(k+4*v)+1*R+38*d+38*P+(-75)*s ∧ 0≤-2097152+12*p-10*v+3*(k+4*v)+1*e-1*o+1*j+1*d+3*P-2*s)):=by
 intro first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 wide bonus67b vc strong zero cap tr de loss den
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
theorem uC9a {flag active top:Bool} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ} : sharedCN78 .nq flag active true true true true false top .two k l s a d j z p b y R v B u e o h P T m D E V fo bd (cap63 .nq flag B D) ((0≤-30408704+351*p+(-25)*o+(-19)*j+49*d+11*P+B+(-416)*v+(-89)*s+(-25)*z+(-32)*b+25*a+104*(k+4*v)+25*e ∧ 0≤-2097152+4*p+(-2)*o+6*u+d+4*P+3*fo+(-2)*z+2*a+2*e ∧ 0≤-4194304+12*p-16*v+4*(k+4*v)+4*e-4*o-4*R+6*u-3*d+3*fo ∧ 0≤8*p+(-1)*z+a+2*e+(-2)*o+(-2)*j+10*u+2*d+3*P+5*fo+-2097152)):=by
 intro first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 wide bonus67b vc strong zero cap tr de loss den
 have price77DgD:=wide .price77DgD .price77DgD
 have extra0:=wide .nq3_s2_1 .nq3_s2_1
 have extra76gD:=wide .extra76gD .extra76gD
 have low:=uc2 false
 have high:=uc2 true
 clear uc2 wide
 simp only[slit72,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,cap63,
  ite_false,ite_true,Tag.zero,Tag.route,Tag.limit,ufS,ue7,grade,ufq,Route.cap,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at *
 omega
theorem uAke {flag active top:Bool} {tier:SecTier73} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ} (lv:utO tier) : sharedCN78 .nq flag active true true true true false top tier k l s a d j z p b y R v B u e o h P T m D E V fo bd (cap63 .nq flag B D) ((0≤-30408704+351*p+(-25)*o+(-19)*j+49*d+11*P+B+(-416)*v+(-89)*s+(-25)*z+(-32)*b+25*a+104*(k+4*v)+25*e ∧ 0≤-8388608+70*p+(-8)*o+(-12)*R+5*j+10*P+(-51)*v+(-22)*s+(-8)*z+(-13)*b+8*a+21*(k+4*v)+8*e ∧ 0≤-3145728+34*p+(-3)*o+(-3)*R+j+2*d+4*P+(-39)*v+(-11)*s+(-5)*z+(-10)*b+5*a+10*(k+4*v)+3*e ∧ 0≤14*p+(-16)*v+(-1)*z+1*a+4*(k+4*v)+1*e+(-1)*o+(-1)*R+2*d+2*P+(-5)*s+ -1048576 ∧ 0≤0+4*p+2*v-1*z+1*a+3*d+3*P-2*s+2*E ∧ 0≤72*p+(-63)*v+(-13)*z+(-24)*b+13*a+16*(k+4*v)+5*e+(-5)*o+3*R+3*j+16*d+22*P+(-15)*s+E+-10485760 ∧ 0≤132*p+(-144)*v+(-8)*b+36*(k+4*v)+16*e+(-16)*o+(-4)*R+(-4)*j+28*d+20*P+B+(-20)*s+-23068672)):=by
 intro first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 wide bonus67b vc strong zero cap tr de loss den
 have price77DgC:=wide .price77DgC (.price77DgC lv)
 have extra0:=wide .nq3_g4_1 (.nq3_g4_1 lv)
 have extra76gC:=wide .extra76gC (.extra76gC lv)
 have p78uDgC1:=wide .p78uDgC1 (.p78uDgC1 lv)
 have low:=uc2 false
 have high:=uc2 true
 have c75:=wide .c75gC (.c75gC lv)
 clear uc2 wide
 simp only[slit72,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,cap63,
  ite_false,ite_true,Tag.zero,Tag.route,Tag.limit,ufS,ue7,grade,ufq,Route.cap,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at *
 omega
theorem uC9b {flag active deeper top:Bool} {tier:SecTier73} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ} : sharedCN78 .nq flag active true true false false deeper top tier k l s a d j z p b y R v B u e o h P T m D E V fo bd (cap63 .nq flag B D) ((0≤-37748736+264*p+(-32)*o+(-20)*R+(-4)*j+52*d+44*P+B+(-88)*v+(-44)*s+(-4)*z+(-84)*b+4*a+60*(k+4*v)+32*e ∧ 0≤-2097152+6*p+(-2)*o+6*u+d+4*P+3*fo+(-2)*z+2*a+2*e ∧ 0≤-1048576+3*p+(-1)*o+(-1)*R+2*u+(-1)*d+fo+(-4)*v+(k+4*v)+e ∧ 0≤4*p+(-4)*v+(-1)*z+1*a+1*(k+4*v)+1*d+1*P+(-2)*s ∧ 0≤12*p+(-2)*z+2*a+2*e+(-2)*o+(-2)*j+10*u+3*d+2*P+5*fo+2*E+-2097152)):=by
 intro first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 wide bonus67b vc strong zero cap tr de loss den
 have price77DgE:=wide .price77DgE .price77DgE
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
theorem uC9c {flag active deeper top:Bool} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ} : sharedCN78 .nq flag active true true false true deeper top .two k l s a d j z p b y R v B u e o h P T m D E V fo bd (cap63 .nq flag B D) ((0≤-205520896+1568*p+(-140)*o+(-160)*R+100*j+224*d+424*P+9*B+(-1400)*v+(-452)*s+(-180)*z+180*a+392*(k+4*v)+140*e ∧ 0≤-10485760+168*p+(-6)*o+(-2)*R+2*j+26*d+30*P+B+(-152)*v+(-50)*s+(-16)*z+(-34)*b+16*a+38*(k+4*v)+6*e ∧ 0≤-1572864+9*p+(-1)*o+(-1)*R+j+d+3*P+(-6)*v+(-2)*s+E+2*(k+4*v)+e ∧ 0≤19*p+(-18)*v+(-1)*z+1*a+5*(k+4*v)+1*e+(-1)*o+1*R+1*j+2*d+4*P+(-4)*s+ -2621440 ∧ 0≤8*p+(-8)*v+(-2)*z+2*a+2*(k+4*v)+j+2*P+(-4)*s ∧ 0≤-25165824+60*(k+4*v)+(-240)*v+(-20)*o+20*e+(-68)*s+28*a+56*d+(-4)*j+(-28)*z+220*p+48*P+(-12)*R+B)):=by
 intro first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 wide bonus67b vc strong zero cap tr de loss den
 have extra0:=wide .nq5_s2_1 .nq5_s2_1
 have extra1:=wide .nq5_s2_3 .nq5_s2_3
 have p78uDgG0:=wide .p78uDgG0 .p78uDgG0
 have low:=uc2 false
 have high:=uc2 true
 have c75:=wide .c75gG .c75gG
 clear uc2 wide
 simp only[slit72,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,cap63,
  ite_false,ite_true,Tag.zero,Tag.route,Tag.limit,ufS,ue7,grade,ufq,Route.cap,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at *
 omega
theorem uC9d {flag active deeper top:Bool} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ} : sharedCN78 .nq flag active true true false true deeper top .four k l s a d j z p b y R v B u e o h P T m D E V fo bd (cap63 .nq flag B D) ((0≤-3145728+25*p+(-3)*o+(-2)*R+3*d+3*P+(-28)*v+(-6)*s+(-1)*z+(-1)*b+a+7*(k+4*v)+3*e ∧ 0≤-22020096+130*p+(-21)*o+(-31)*R+24*j+(-10)*d+38*P+(-131)*v+(-43)*s+(-17)*z+(-8)*b+17*a+38*(k+4*v)+21*e ∧ 0≤-4194304+36*p+4*R+4*d+4*P+B+(-32)*v+(-4)*s+(-4)*z+(-8)*b+4*a+8*(k+4*v) ∧ 0≤-1048576+6*p+(-1)*o+(-1)*R+(-7)*v+(-1)*s+2*(k+4*v)+e ∧ 0≤220*p+(-240)*v+(-28)*z+28*a+60*(k+4*v)+20*e+(-20)*o+(-12)*R+(-4)*j+56*d+48*P+1*B+(-68)*s+ -25165824 ∧ 0≤4*k-l-4*s+a+d-z+14*p-4*b+P ∧ 0≤4*(98*k-35*l-113*s+45*a+56*d+25*j-45*z+392*p+106*P-59*R+42*v+28*(R-524288))+9*(B-2097152-4*(R-524288)) ∧ 0≤64*p+(-48)*v+(-8)*z+(-16)*b+8*a+12*(k+4*v)+4*R+4*j+8*d+12*P+B+(-16)*s+-4194304)):=by
 intro first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 wide bonus67b vc strong zero cap tr de loss den
 have price77DgH:=wide .price77DgH .price77DgH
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
theorem uBCF {flag active deeper top:Bool} {tier:SecTier73} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ} (lv:uzm tier) : sharedCN78 .nq flag active true true false true deeper top tier k l s a d j z p b y R v B u e o h P T m D E V fo bd (cap63 .nq flag B D) ((0≤-3145728+25*p+(-3)*o+(-2)*R+3*d+3*P+(-28)*v+(-6)*s+(-1)*z+(-1)*b+a+7*(k+4*v)+3*e ∧ 0≤-22020096+130*p+(-21)*o+(-31)*R+24*j+(-10)*d+38*P+(-131)*v+(-43)*s+(-17)*z+(-8)*b+17*a+38*(k+4*v)+21*e ∧ 0≤-1048576+6*p+(-1)*o+(-1)*R+(-7)*v+(-1)*s+2*(k+4*v)+e ∧ 0≤-4194304+28*p+4*R+4*d+4*P+B+(-32)*v+(-4)*s+(-4)*z+4*a+8*(k+4*v) ∧ 0≤220*p+(-240)*v+(-28)*z+28*a+60*(k+4*v)+20*e+(-20)*o+(-12)*R+(-4)*j+56*d+48*P+1*B+(-68)*s+ -25165824 ∧ 0≤4*k-l-4*s+a+d-z+14*p-4*b+P ∧ 0≤4*(98*k-35*l-113*s+45*a+56*d+25*j-45*z+392*p+106*P-59*R+42*v+28*(R-524288))+9*(B-2097152-4*(R-524288)) ∧ 0≤-4718592+12*(k+4*v)+(-48)*v+(-4)*o+4*e+(-10)*s+a+4*d+(-1)*z+49*p+(-8)*b+4*P+(-1)*R ∧ 0≤-16777216+96*p+(-96)*v+(-16)*z+16*a+24*(k+4*v)+4*e+(-4)*o+12*R+4*j+12*d+20*P+3*B+(-12)*s)):=by
 intro first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 wide bonus67b vc strong zero cap tr de loss den
 have extra0:=wide .nq5_g8_1 (.nq5_g8_1 lv)
 have extra1:=wide .nq5_g8_2 (.nq5_g8_2 lv)
 have b76gF:=wide .b76gF (.b76gF lv)
 have low:=uc2 false
 have high:=uc2 true
 have x76:=wide .extra76F (.extra76F lv)
 clear uc2 wide
 simp only[slit72,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,cap63,
  ite_false,ite_true,Tag.zero,Tag.route,Tag.limit,ufS,ue7,grade,ufq,Route.cap,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at *
 omega
theorem uC9f {flag active fine deeper top:Bool} {tier:SecTier73} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ} : sharedCN78 .nq flag active true false fine false deeper top tier k l s a d j z p b y R v B u e o h P T m D E V fo bd (cap63 .nq flag B D) ((0≤-20971520+132*p+(-16)*o+(-20)*R+16*j+(-4)*d+28*P+B+(-76)*v+(-24)*s+(-8)*z+(-36)*b+8*a+28*(k+4*v)+16*e ∧ 0≤-2097152+6*p+(-2)*o+6*u+d+4*P+3*fo+(-2)*z+2*a+2*e ∧ 0≤5*p+(-1)*z+1*a+1*e+(-1)*o+2*u+1*d+2*P+1*fo+ -1048576 ∧ 0≤50*p+(-52)*v+(-5)*z+(-2)*b+5*a+13*(k+4*v)+2*e+(-2)*o+2*R+(-2)*j+12*d+8*P+(-16)*s+-3145728)):=by
 intro first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 wide bonus67b vc strong zero cap tr de loss den
 have price77DgJ:=wide .price77DgJ .price77DgJ
 have extra0:=wide .nq6_s1_0 .nq6_s1_0
 have low:=uc2 false
 have high:=uc2 true
 have c75:=wide .c75gJ .c75gJ
 clear uc2 wide
 simp only[slit72,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,cap63,
  ite_false,ite_true,Tag.zero,Tag.route,Tag.limit,ufS,ue7,grade,ufq,Route.cap,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at *
 omega
theorem uC9e {flag active fine deeper top:Bool} {tier:SecTier73} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ} : sharedCN78 .nq flag active true false fine true deeper top tier k l s a d j z p b y R v B u e o h P T m D E V fo bd (cap63 .nq flag B D) ((0≤-20971520+132*p+(-16)*o+(-20)*R+16*j+(-4)*d+28*P+B+(-76)*v+(-24)*s+(-8)*z+(-36)*b+8*a+28*(k+4*v)+16*e ∧ 0≤-4194304+28*p+4*R+4*d+4*P+B+(-32)*v+(-4)*s+(-4)*z+4*a+8*(k+4*v))):=by
 intro first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 wide bonus67b vc strong zero cap tr de loss den
 have extra0:=wide .nq6_g2_1 .nq6_g2_1
 have low:=uc2 false
 have high:=uc2 true
 clear uc2 wide
 simp only[slit72,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,cap63,
  ite_false,ite_true,Tag.zero,Tag.route,Tag.limit,ufS,ue7,grade,ufq,Route.cap,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at *
 omega
theorem uC9g {flag active deeper top:Bool} {tier:SecTier73} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ} : sharedCN78 .nr flag active true true true false deeper top tier k l s a d j z p b y R v B u e o h P T m D E V fo bd (cap63 .nr flag B D) ((0≤-4194304+20*p+(-2)*o+2*R+(-2)*j+4*y+24*u+10*d+2*P+(-2)*v+(-2)*z+(-6)*b+3*a+h+2*(k+4*v)+2*e ∧ 0≤-6291456+38*(k+4*v)+(-152)*v+(-6)*o+6*e+(-44)*s+11*a+22*d+(-6)*j+(-10)*z+131*p+(-15)*b+4*y+6*P+(-1)*R+h)):=by
 intro first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 wide bonus67b vc strong zero cap tr de loss den
 have low:=uc2 false
 have high:=uc2 true
 clear uc2 wide
 simp only[slit72,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,cap63,
  ite_false,ite_true,Tag.zero,Tag.route,Tag.limit,ufS,ue7,grade,ufq,Route.cap,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at *
 omega
theorem uC9h {flag active top:Bool} {tier:SecTier73} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ} : sharedCN78 .nr flag active true true true true false top tier k l s a d j z p b y R v B u e o h P T m D E V fo bd (cap63 .nr flag B D) ((0≤-543162368+8304*p+(-428)*o+96*R+(-378)*j+76*y+1228*d+396*P+20*B+(-9552)*v+(-2428)*s+(-636)*z+(-1160)*b+655*a+19*h+2388*(k+4*v)+428*e ∧ 0≤32*P-8*R+24*(R-524288)+48*a-136*b+96*d+528*p+120*k+16*j-176*s+96*y-48*z+12*(a+h-2*j-4*y)+3*(B-2097152-4*(R-524288)) ∧ 0≤2000*p+(-1968)*v+(-124)*z+(-436)*b+131*a+7*h+492*(k+4*v)+72*e+(-72)*o+28*R+(-14)*j+28*y+236*d+180*P+11*B+(-556)*s+36*E+-121634816 ∧ 0≤-12582912+32*P+3*B+4*R+60*a+(-136)*b+96*d+528*p+120*(k+4*v)+(-480)*v+(-8)*j+(-176)*s+12*h+48*y+(-48)*z)):=by
 intro first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 wide bonus67b vc strong zero cap tr de loss den
 have b76gL:=wide .b76gL .b76gL
 have price77L:=wide .price77L .price77L
 have low:=uc2 false
 have high:=uc2 true
 clear uc2 wide
 simp only[slit72,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,cap63,
  ite_false,ite_true,Tag.zero,Tag.route,Tag.limit,ufS,ue7,grade,ufq,Route.cap,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at *
 omega
theorem uC9j {flag active:Bool} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ} : sharedCN78 .nr flag active true true true true true false .two k l s a d j z p b y R v B u e o h P T m D E V fo bd (cap63 .nr flag B D) ((0≤-46137344+936*p+(-44)*o+(-4)*R+(-42)*j+20*y+152*d+48*P+(-840)*v+(-308)*s+(-72)*z+(-216)*b+77*a+5*h+268*(k+4*v)+44*e ∧ 0≤-1048576+4*p+(-1)*o+(-1)*j+6*u+2*d+(-4)*v+(-1)*z+a+(k+4*v)+e ∧ 0≤14*p+(-2)*v+a+h+2*(k+4*v)+(-2)*R+(-6)*j+4*y+26*d+10*P+(-10)*s)):=by
 intro first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 wide bonus67b vc strong zero cap tr de loss den
 have price77DgM:=wide .price77DgM .price77DgM
 have low:=uc2 false
 have high:=uc2 true
 clear uc2 wide
 simp only[slit72,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,cap63,
  ite_false,ite_true,Tag.zero,Tag.route,Tag.limit,ufS,ue7,grade,ufq,Route.cap,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at *
 omega
theorem uC9i {flag active:Bool} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ} : sharedCN78 .nr flag active true true true true true false .four k l s a d j z p b y R v B u e o h P T m D E V fo bd (cap63 .nr flag B D) ((0≤-46137344+936*p+(-44)*o+(-4)*R+(-42)*j+20*y+152*d+48*P+(-840)*v+(-308)*s+(-72)*z+(-216)*b+77*a+5*h+268*(k+4*v)+44*e ∧ 0≤-1048576+4*p+(-1)*o+(-1)*j+6*u+2*d+(-4)*v+(-1)*z+a+(k+4*v)+e ∧ 0≤14*p+(-2)*v+a+h+2*(k+4*v)+(-2)*R+(-6)*j+4*y+26*d+10*P+(-10)*s)):=by
 intro first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 wide bonus67b vc strong zero cap tr de loss den
 have price77DgM:=wide .price77DgM .price77DgM
 have low:=uc2 false
 have high:=uc2 true
 clear uc2 wide
 simp only[slit72,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,cap63,
  ite_false,ite_true,Tag.zero,Tag.route,Tag.limit,ufS,ue7,grade,ufq,Route.cap,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at *
 omega
theorem uC9k {flag active:Bool} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ} : sharedCN78 .nr flag active true true true true true false .eight k l s a d j z p b y R v B u e o h P T m D E V fo bd (cap63 .nr flag B D) ((0≤-46137344+936*p+(-44)*o+(-4)*R+(-42)*j+20*y+152*d+48*P+(-840)*v+(-308)*s+(-72)*z+(-216)*b+77*a+5*h+268*(k+4*v)+44*e ∧ 0≤-1111490560+15156*p+(-1060)*o+(-284)*R+(-786)*j+332*y+544*u+2472*d+548*P+(-17412)*v+(-4344)*s+(-1076)*z+(-1724)*b+1159*a+83*h+4356*(k+4*v)+1060*e ∧ 0≤-2097152+16*p+(-2)*o+(-2)*R+4*y+4*u+4*d+2*P+2*fo+(-12)*v+(-6)*s+4*E+(-2)*z+3*a+h+4*(k+4*v)+2*e ∧ 0≤52*p+(-28)*v+(-4)*z+(-4)*b+7*a+3*h+8*(k+4*v)+4*e+(-4)*o+(-8)*R+(-6)*j+12*y+20*u+26*d+12*P+10*fo+(-20)*s+ -4194304 ∧ 0≤0+4*p-4*v-1*z+1*a+1*(k+4*v)+1*j-1*d+1*P-2*s)):=by
 intro first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 wide bonus67b vc strong zero cap tr de loss den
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
theorem uC9l {flag active:Bool} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ} : sharedCN78 .nr flag active true true true true true false .full k l s a d j z p b y R v B u e o h P T m D E V fo bd (cap63 .nr flag B D) ((0≤-46137344+936*p+(-44)*o+(-4)*R+(-42)*j+20*y+152*d+48*P+(-840)*v+(-308)*s+(-72)*z+(-216)*b+77*a+5*h+268*(k+4*v)+44*e ∧ 0≤-4194304+74*p+(-4)*o+(-2)*R+(-2)*j+4*y+11*d+3*P+(-84)*v+(-24)*s+(-4)*z+(-8)*b+5*a+h+21*(k+4*v)+4*e ∧ 0≤-4194304+56*p+4*R+12*d+12*P+B+(-48)*v+(-16)*s+(-12)*z+12*a+12*(k+4*v) ∧ 0≤824*p+(-832)*v+(-100)*z+(-100)*b+101*a+1*h+208*(k+4*v)+64*R+30*j+4*y+140*d+196*P+16*B+(-280)*s+ -67108864)):=by
 intro first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 wide bonus67b vc strong zero cap tr de loss den
 have low:=uc2 false
 have high:=uc2 true
 have c75:=wide .c75gO .c75gO
 clear uc2 wide
 simp only[slit72,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,cap63,
  ite_false,ite_true,Tag.zero,Tag.route,Tag.limit,ufS,ue7,grade,ufq,Route.cap,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at *
 omega
theorem uC9m {flag active:Bool} {tier:SecTier73} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ} : sharedCN78 .nr flag active true true true true true true tier k l s a d j z p b y R v B u e o h P T m D E V fo bd (cap63 .nr flag B D) ((0≤-2360084711604224+50321516179*p+(-2250752174)*o+(-148966949)*R+(-2152912586)*j+320186228*y+8691034426*d+4065023026*P+(-57173819856)*v+(-17382068852)*s+(-4456381378)*z+(-7066027454)*b+4536427935*a+80046557*h+14293454964*(k+4*v)+2250752174*e ∧ 0≤138*p+(-139)*v+(-17)*z+(-21)*b+17*a+35*(k+4*v)+1*R+(-1)*j+34*d+32*P+(-67)*s ∧ 0≤184*p+(-176)*v+(-16)*z+(-124)*b+23*a+7*h+44*(k+4*v)+(-8)*R+(-6)*j+28*y+64*d+52*P+(-104)*s ∧ 0≤1200*p+(-1184)*v+(-96)*z+(-248)*b+97*a+h+296*(k+4*v)+20*e+(-20)*o+(-22)*j+4*y+244*d+188*P+(-480)*s+36*E+-20971520 ∧ 0≤4*p+(-4)*v+(-1)*z+a+(k+4*v)+d+P+(-2)*s ∧ 0≤360*p+(-352)*v+(-20)*z+33*a+13*h+88*(k+4*v)+(-8)*R+(-18)*j+52*y+100*d+60*P+(-176)*s ∧ 0≤11*p+(-12)*v+(-1)*z+a+3*(k+4*v)+R+2*j+(-2)*d+2*P+(-4)*s+-524288 ∧ 0≤8*p+(-6)*v+(-1)*z+a+2*(k+4*v)+2*d+2*P+(-4)*s+2*E ∧ 0≤1178*p+(-760)*v+(-127)*z+(-284)*b+130*a+3*h+305*(k+4*v)+6*e+(-6)*o+(-76)*j+12*y+406*d+242*P+(-556)*s+-6291456)):=by
 intro first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 wide bonus67b vc strong zero cap tr de loss den
 have price77DgP1:=wide .price77DgP1 .price77DgP1
 have price77DgP13:=wide .price77DgP13 .price77DgP13
 have p78uDgP78:=wide .p78uDgP78 .p78uDgP78
 have p78uDgP15:=wide .p78uDgP15 .p78uDgP15
 have p78uDgP9:=wide .p78uDgP9 .p78uDgP9
 have price77DgP14:=wide .price77DgP14 .price77DgP14
 have price77DgP17:=wide .price77DgP17 .price77DgP17
 have low:=uc2 false
 have high:=uc2 true
 have c75:=wide .c75gP .c75gP
 clear uc2 wide
 simp only[slit72,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,cap63,
  ite_false,ite_true,Tag.zero,Tag.route,Tag.limit,ufS,ue7,grade,ufq,Route.cap,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at *
 omega
theorem uAkf {flag active deeper top:Bool} {tier:SecTier73} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ} (lv:utO tier) : sharedCN78 .nr flag active true true false true deeper top tier k l s a d j z p b y R v B u e o h P T m D E V fo bd (cap63 .nr flag B D) ((0≤-6291456+131*p+(-6)*o+(-1)*R+(-6)*j+4*y+22*d+6*P+(-152)*v+(-44)*s+(-10)*z+(-15)*b+11*a+h+38*(k+4*v)+6*e ∧ 0≤-29360128+320*p+(-16)*o+4*R+(-2)*j+12*y+32*d+16*P+3*B+(-144)*v+(-52)*s+(-16)*z+(-100)*b+19*a+3*h+68*(k+4*v)+16*e ∧ 0≤-4194304+32*p+4*R+4*j+(-4)*d+4*P+B+(-32)*v+(-4)*s+(-4)*z+4*a+8*(k+4*v) ∧ 0≤44*p+(-32)*v+(-4)*z+4*a+8*(k+4*v)+4*R+4*j+8*P+1*B+(-8)*s+ -4194304 ∧ 0≤-4194304+21*(k+4*v)+(-84)*v+(-4)*o+4*e+(-24)*s+5*a+11*d+(-4)*z+74*p+(-8)*b+4*y+3*P+(-2)*R+h+(-2)*j ∧ 0≤56*p+(-40)*v+(-6)*z+(-28)*b+6*a+10*(k+4*v)+6*R+12*d+8*P+B+(-10)*s+-4194304)):=by
 intro first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 wide bonus67b vc strong zero cap tr de loss den
 have price77DgQ:=wide .price77DgQ (.price77DgQ lv)
 have extra0:=wide .nr6_g4_0 (.nr6_g4_0 lv)
 have low:=uc2 false
 have high:=uc2 true
 have c75:=wide .c75gQ (.c75gQ lv)
 clear uc2 wide
 simp only[slit72,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,cap63,
  ite_false,ite_true,Tag.zero,Tag.route,Tag.limit,ufS,ue7,grade,ufq,Route.cap,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at *
 omega
theorem uC9n {flag active deeper top:Bool} {tier:SecTier73} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ} : sharedCN78 .nr flag active true true false false deeper top tier k l s a d j z p b y R v B u e o h P T m D E V fo bd (cap63 .nr flag B D) ((0≤-6291456+131*p+(-6)*o+(-1)*R+(-6)*j+4*y+22*d+6*P+(-152)*v+(-44)*s+(-10)*z+(-15)*b+11*a+h+38*(k+4*v)+6*e ∧ 0≤-29360128+320*p+(-16)*o+4*R+(-2)*j+12*y+32*d+16*P+3*B+(-144)*v+(-52)*s+(-16)*z+(-100)*b+19*a+3*h+68*(k+4*v)+16*e ∧ 0≤4*p+6*j+4*y+12*u+(-10)*d+6*fo+4*v+(-4)*s+(-4)*z+5*a+h ∧ 0≤-3145728+18*p-4*z+5*a+1*h+2*e-2*o-2*j+6*y+18*u+3*d+2*P+9*fo ∧ 0≤17*p+(-1)*z+(-6)*b+a+2*(k+4*v)+2*e+(-2)*o+2*R+(-2)*j+y+8*u+4*d+3*P+4*fo+-3145728)):=by
 intro first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 wide bonus67b vc strong zero cap tr de loss den
 have price77DgR:=wide .price77DgR .price77DgR
 have extra0:=wide .nr6_s1_0 .nr6_s1_0
 have extra76gR:=wide .extra76gR .extra76gR
 have low:=uc2 false
 have high:=uc2 true
 clear uc2 wide
 simp only[slit72,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,cap63,
  ite_false,ite_true,Tag.zero,Tag.route,Tag.limit,ufS,ue7,grade,ufq,Route.cap,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at *
 omega
theorem uC9o {flag active deeper top:Bool} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ} : sharedCN78 .nr flag active true true false true deeper top .two k l s a d j z p b y R v B u e o h P T m D E V fo bd (cap63 .nr flag B D) ((0≤-4194304+74*p+(-4)*o+(-2)*R+(-2)*j+4*y+11*d+3*P+(-84)*v+(-24)*s+(-4)*z+(-8)*b+5*a+h+21*(k+4*v)+4*e ∧ 0≤-29360128+320*p+(-16)*o+4*R+(-2)*j+12*y+32*d+16*P+3*B+(-144)*v+(-52)*s+(-16)*z+(-100)*b+19*a+3*h+68*(k+4*v)+16*e ∧ 0≤16*p+2*j+4*y+4*u+(-2)*d+2*fo+(-16)*v+(-8)*s+(-4)*z+5*a+h+4*(k+4*v) ∧ 0≤16*p+(-16)*v+(-4)*z+5*a+1*h+4*(k+4*v)+(-2)*j+4*y+8*u+4*d+4*fo+(-8)*s ∧ 0≤-6291456+131*p-152*v-10*z-15*b+11*a+h+38*(k+4*v)+6*e-6*o-R-6*j+4*y+22*d+6*P-44*s ∧ 0≤16*p+(-16)*v+(-2)*z+3*a+h+4*(k+4*v)+2*e+(-2)*o+(-2)*R+(-2)*j+4*y+6*u+7*d+2*P+3*fo+(-6)*s+-2097152)):=by
 intro first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 wide bonus67b vc strong zero cap tr de loss den
 have price77DgS:=wide .price77DgS .price77DgS
 have extra0:=wide .nr6_s2_0 .nr6_s2_0
 have low:=uc2 false
 have high:=uc2 true
 have c75:=wide .c75gS .c75gS
 clear uc2 wide
 simp only[slit72,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,cap63,
  ite_false,ite_true,Tag.zero,Tag.route,Tag.limit,ufS,ue7,grade,ufq,Route.cap,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at *
 omega
theorem uC9p {flag active fine even deeper top:Bool} {tier:SecTier73} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ} : sharedCN78 .nr flag active true false fine even deeper top tier k l s a d j z p b y R v B u e o h P T m D E V fo bd (cap63 .nr flag B D) ((0≤-54525952+1136*p+(-52)*o+(-12)*R+(-34)*j+68*y+172*d+36*P+(-1288)*v+(-376)*s+(-84)*z+(-136)*b+101*a+17*h+322*(k+4*v)+52*e ∧ 0≤-12582912+144*p+(-4)*o+(-8)*R+10*j+20*y+12*d+8*P+2*B+(-96)*v+(-40)*s+(-8)*z+12*b+13*a+5*h+36*(k+4*v)+4*e ∧ 0≤-20971520+240*p+(-8)*o+8*R+(-2)*j+12*y+40*d+28*P+3*B+(-192)*v+(-68)*s+(-24)*z+(-36)*b+27*a+3*h+64*(k+4*v)+8*e ∧ 0≤74*p+(-84)*v+(-4)*z+(-8)*b+5*a+1*h+21*(k+4*v)+4*e+(-4)*o+(-2)*R+(-2)*j+4*y+11*d+3*P+(-24)*s+ -4194304 ∧ 0≤0+1*p+1*j ∧ 0≤20*p+(-24)*v+(-1)*z+a+6*(k+4*v)+2*j+(-8)*s)):=by
 intro first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 wide bonus67b vc strong zero cap tr de loss den
 have extra76gT:=wide .extra76gT .extra76gT
 have price77DgT:=wide .price77DgT .price77DgT
 have low:=uc2 false
 have high:=uc2 true
 clear uc2 wide
 simp only[slit72,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,cap63,
  ite_false,ite_true,Tag.zero,Tag.route,Tag.limit,ufS,ue7,grade,ufq,Route.cap,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at *
 omega
theorem uC9q {flag active pure fine even deeper top:Bool} {tier:SecTier73} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ} : sharedCN78 .nr flag active false pure fine even deeper top tier k l s a d j z p b y R v B u e o h P T m D E V fo bd (cap63 .nr flag B D) ((0≤-2097152+32*p+(-2)*o+(-2)*R+2*j+4*y+2*d+2*P+(-32)*v+(-10)*s+(-2)*z+(-8)*b+3*a+h+8*(k+4*v)+2*e ∧ 0≤-4194304+72*p+(-4)*o+(-4)*R+2*j+4*y+8*d+8*P+(-28)*v+(-16)*s+(-4)*z+(-28)*b+5*a+h+12*(k+4*v)+4*e ∧ 0≤-4194304+40*p+4*R+B+(-48)*v+(-8)*s+(-4)*z+4*a+12*(k+4*v) ∧ 0≤24*p+(-16)*v+(-8)*b+4*(k+4*v)+4*R+4*d+4*P+B+-4194304)):=by
 intro first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 wide bonus67b vc strong zero cap tr de loss den
 have p78uDgU0:=wide .p78uDgU0 .p78uDgU0
 have low:=uc2 false
 have high:=uc2 true
 clear uc2 wide
 simp only[slit72,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,cap63,
  ite_false,ite_true,Tag.zero,Tag.route,Tag.limit,ufS,ue7,grade,ufq,Route.cap,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at *
 omega
set_option maxHeartbeats 16000000 in
theorem pay74 (c:Tag) (flag active flat pure fine even deeper top:Bool) (tier:SecTier73) (k l s a d j z p b y R v B u e o h P T m D E V fo bd tg cg:ℤ)
    (first:0≤grade c k l s a d j z p b y P R v T
     (c.route.cap ((B-2097152)/2+2*T) m R) (slit72 c (c.limit B D m) (a+2*R-(k+4*v)/2) (m+R-D)))
    (snd:0≤ue7 c k l s a d j z p b y P R v T
     (c.route.cap ((B-2097152)/2+2*T) m R) (c.limit B D m))
    (payoff:0≤ufS c k l s a d j z p b y P R v T
     (c.route.cap ((B-2097152)/2+2*T) m R) (c.limit B D m))
    (bonus:0≤ufP c flag k l s a d j z p b y P R v T
     V (c.limit B D m) (cap63 c flag B D))
    (bonus64:0≤ufT c flag active k l s a d j z p b y P R v T
     V (c.limit B D m) (cap63 c flag B D) E)
    (bonus65:0≤ufK c flag active k l s a d j z p b y P R v T
     V (c.limit B D m) (cap63 c flag B D) E)
    (bonus66:0≤ufb c flag active k l s a d j z p b y P R v T
     V (c.limit B D m) (cap63 c flag B D) E)
    (bonus66b:0≤ufp c flag active k l s a d j z p b y P R v T
     V (c.limit B D m) (cap63 c flag B D) E)
    (bonus67:0≤ufH c flag flat k l s a d j z p b y P R v T
     V (c.limit B D m) (cap63 c flag B D) ((B-2097152-4*T)/4))
    (bonus68:0≤ufQ c flag flat pure k l s a d j z p b y P R v T
     V (c.limit B D m) (cap63 c flag B D) ((B-2097152-4*T)/4))
    (bonus69:0≤ufi c flag flat pure fine even k l s a d j z p b y P R v T
     V (c.limit B D m) (cap63 c flag B D) ((B-2097152-4*T)/4) E (2*u))
    (ufk:0≤ufL c flag flat pure fine even k l s a d j z p b y P R v T
     V (c.limit B D m) (cap63 c flag B D) ((B-2097152-4*T)/4) E (2*u))
    (uc2:∀ alt,0≤ufY c flag active flat pure fine even alt deeper top tier k l s a d j z p b y P R v T V (c.limit B D m) (cap63 c flag B D) ((B-2097152-4*T)/4) E (2*u))
    (wide:∀ n,Gate74 n c flag active flat pure fine even deeper top tier→0≤ufq n k l s a d j z p b y P R v T V (c.limit B D m) (capDiffZ78 c flag B D ((e-(k+4*v))/2) ((k+4*v)-2*a-4*R)) ((B-2097152-4*T)/4) E (u+bd))
    (bonus67b:0≤ufh c flag active k l s a d j z p b y P R v T
     V (c.limit B D m) (cap63 c flag B D) E)
    (vc:V≤c.route.cap ((B-2097152)/2+2*T) m R)
    (hiPass671:c=.pb→4*(V-R+1048576)≤max (highD671 tg a cg o j fo e-4*o) (4*R+4*m))
    (pbUPass78:c=.pb→(j+T-a)%2=0)
    (strongZ78:c=.pb→2*V≤4*T+max (min (min (k+4*v-2) (e-2)) (if (k+4*v-2*a-4*R)%4=2 then k+4*v-2 else k+4*v-4)-2*o-2*R) (2*m))
    (zero:c.zero=true→m=u-y) (cap:4*(m+y)≤a+h-2*j) (tr:R=T+524288) (de:2*D=e-2*o) (loss:l=1048576+o-e) (den:fo=d+2*bd):
    (c.zero=true→urg c.route k l s a d j z p b y R v B u e o E tg cg fo) ∧
    (c.zero=false→uAV7 k l s a d j z p b y R v B h P E u e o fo):=by
 have strong:c=.pb→2*V≤4*T+max (k+4*v-2*o-2*R-2) (2*m):=by
  intro hpb
  have hs:=strongZ78 hpb
  clear * - hs
  omega
 cases c
 all_goals simp only [Tag.zero,Tag.route,Bool.true_eq_false,Bool.false_eq_true,urg,uAV7,false_implies,true_implies,and_true,true_and]
 case pa =>
  cases flag
  ·have res:=uC9s first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 wide bonus67b vc strong zero cap tr de loss den
   exact (Or.inl res)
  ·rcases uC9t first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 wide bonus67b vc strong zero cap tr de loss den with res|res
   ·exact (Or.inr (Or.inl res))
   ·exact (Or.inr (Or.inr (Or.inl res)))
 case pb =>
  have pvFinal671:(0≤-11+2*tg+(-1)*cg+(-2)*o+(-1)*(4*(V-R+1048576))∨0≤-4+4*cg+(-4)*j+(-1)*(4*(V-R+1048576))+8*fo∨0≤-8+4*tg+(-4)*a+(-1)*(4*(V-R+1048576))∨0≤-8388608+2*e+(-4)*o+(-1)*(4*(V-R+1048576))∨0≤4*R+(-4)*y+4*u+(-1)*(4*(V-R+1048576))) :=by
   have vl:=hiPass671 rfl
   have mz:=zero rfl
   unfold highD671 at vl
   clear * - vl mz
   omega
  have tail678:0≤-4194304+16*p+(-16)*v+4*(k+4*v)+8*j+4*y+(-4)*d+2*(4*(V-R+1048576)) :=by
   have price:=wide .extra76gZ .extra76gZ
   simp only [ufq] at price
   clear * - tr price
   omega
  rcases uC9u first snd payoff bonus bonus64 bonus65 bonus66 bonus66b bonus67 bonus68 bonus69 ufk uc2 wide bonus67b vc strong zero cap tr de loss den with res|res
  ·exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨4*(V-R+1048576),pvFinal671,tail678,res⟩))))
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
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
attribute [local irreducible] Ndom

private theorem nz62 (p:K[X]) (pn:p≠0):planeMap p≠0:=
  fun z=> pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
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
    (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<531380)
    (cap: ∀ i,D.k i≤3)
    (primitive: ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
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
    0≤ufS c k l pole a d o z i b y (spatialDegree A.P) (spatialDegree R) D.n3 (spatialDegree T)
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
  have c₃:S₃⊆set:=Finset.subset_union_left.trans Finset.subset_union_right; have c₄:S₄⊆set:=Finset.subset_union_right.trans Finset.subset_union_right; have cd:uob (ext den)⊆set:=Finset.subset_union_left.trans c₄; have cv:uob v⊆set:=Finset.subset_union_left.trans (Finset.subset_union_right.trans c₄)
  have crt:uob (ext R)∪uob (ext T)⊆set:=
   Finset.subset_union_left.trans (Finset.subset_union_right.trans (Finset.subset_union_right.trans c₄))
  have cw:uob w⊆set:=
   Finset.subset_union_right.trans (Finset.subset_union_right.trans (Finset.subset_union_right.trans c₄))
  have cr:uob (ext R)⊆set:=Finset.subset_union_left.trans crt; have tsT:=u3G T Tn set (Finset.subset_union_right.trans crt); have rs:=u3G R Rn set cr; have ct:pΦ⊆set:=Finset.subset_union_left.trans (Finset.subset_union_left.trans c₃)
  have cc:uil D⊆set:=Finset.subset_union_right.trans (Finset.subset_union_left.trans c₃); have co:ui8 D∪lead⊆set:=Finset.subset_union_left.trans (Finset.subset_union_right.trans c₃); have cl:uob (ext A.layer.next)⊆set:=Finset.subset_union_right.trans (Finset.subset_union_right.trans c₃); have ks:=u3G k (ukF s p q r p2 q2 r2) set ck
  have us:=u3G u (ukT s p0 q r q2 r2) set cu; have fs:=u3G B.next B.next_ne set cf; have ts:=uxK Φ set ct; have three:=uo9 D cap set cc
  have slots:=umP D set; have asum:=u3G a (nz62 _ D.ucc) set ca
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
  have bs:(∑ x∈set,b x)=(D.n1:ℤ):=urE D set (Finset.subset_union_left.trans co); have ls:=u3G A.layer.next A.layer.next_ne _ cl
  let pole (x:L):=((-ord x Φ).toNat:ℤ)
  have zs:(∑ x∈set,pole x)=((A.secondPhiPoleDegree B):ℤ):=by
   dsimp only[pole]
   rw[← Nat.cast_sum,ts]
   rfl
  have pn (x:L):pole x=max 0 (-ord x Φ):=by dsimp only[pole];omega
  let val (x:L):=ord x (ext k)-4*udQ D x
  have vs:(∑ x∈set,val x)=spatialDegree k-4*(D.n3:ℤ):=by
   dsimp only[val]
   rw[Finset.sum_sub_distrib,← Finset.mul_sum,ks,three]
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
    0≤ufS c (val x) (-ord x (ext u)) (pole x) (ord x (ext a)) (ord x (ext B.next))
     (ord x (ext A.layer.next)) (odd x) (ucY D x) (b x) (ord x (ext den))
     (ord x (ext A.P)) (ord x (ext R)) (udQ D x) (ord x (ext T)) (ord x v) (ord x w):=by
   obtain ⟨e,m,π₀,rw₀⟩:=site A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap primitive x j
   rw[pn]
   exact uASV rw₀ (prior A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap primitive x j)
  have cost:=Finset.sum_nonneg row; have form:=uCMO c set val (fun x=> -ord x (ext u)) pole (fun x=> ord x (ext a))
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
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
variable {D:ubN} {s:ubh D} {p q:K[X]} {R T:E}
private theorem uAVJ (v:K[X]) (vn:v≠0):planeMap v≠0:=
 fun z=> vn ((IsFractionRing.injective K[X] E) (by simpa using z))
theorem uDcq (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (bn:D.gj 1≠0) (hp:A.P=0):
  ((D.gj 2).natDegree:ℤ)+((D.gj 1).natDegree-2097152:ℤ)=
   3*spatialDegree A.layer.next-2*spatialDegree B.next:=by
 obtain ⟨k,kn,_,_,_,hy,_⟩:=A.u1t B hp
 have mn:Ndom≠0:=by
  intro z;have h:=udu;rw[z,natDegree_zero] at h;omega
 have yn:planeMap A.Y≠0:=
  uAVJ _ (uic (c:=C A.eta) A.layer.coprime).ne_zero
 have fn:udN D=A.layer.next^2*planeMap A.Y:=A.layer.factor
 have degree:=congrArg spatialDegree fn
 unfold udN at degree
 rw[ufz (uAVJ _ (mul_ne_zero D.ucc bn)) (uAVJ _ mn),
   uc8 (pow_ne_zero 2 A.layer.next_ne) yn,udA A.layer.next_ne,
   spatialDegree_algebraMap,natDegree_mul D.ucc bn,spatialDegree_algebraMap,udu] at degree
 have snd:=B.factor
 rw[hy,map_mul,map_pow] at snd
 have sec:=congrArg spatialDegree snd
 have cn:=uAVJ _ (C_ne_zero.mpr kn)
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
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
attribute [local irreducible] Ndom
private theorem nz (p:K[X]) (pn:p≠0):planeMap p≠0:=
 fun z=> pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
private theorem upperAlphaY78 {D:ubN} {s:ubh D} {p q:K[X]} {R T:E}
 (A:NativeAlphaData s p q R T)
 (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
 (od:spatialDegree (rationalOdd A.layer.next)=spatialDegree B.next+2*(B.den.natDegree:ℤ)):
 let u:ℤ:=max B.num.natDegree B.den.natDegree
 let d:=spatialDegree B.next
 let j:=spatialDegree A.layer.next
 let fo:=spatialDegree (rationalOdd A.layer.next)
 (0≤4*u+2*d+(-1)*j∨0≤2*fo+2+(-1)*j):=by
 have tiny:(Polynomial.X+(C A.eta)^2*Polynomial.X^2:K[X]).natDegree≤2:=by
  refine (natDegree_add_le _ _).trans (max_le ?_ (natDegree_mul_le.trans ?_))
  ·rw[natDegree_X];decide
  ·rw[natDegree_pow,natDegree_C,natDegree_pow,natDegree_X]
 have ht:(alphaY (C A.eta) B.num B.den).natDegree≤
      max (4*B.num.natDegree) (4*B.den.natDegree+2):=by
  unfold alphaY
  refine (natDegree_add_le _ _).trans (max_le_max ?_ (natDegree_mul_le.trans ?_))
  ·rw[natDegree_pow]
  ·rw[natDegree_pow];omega
 have eq:=A.uAlc B
 dsimp only
 omega
private theorem shortOdd631 (f:E) (ne:f≠0)
 (h:rationalDerivative f≠0→spatialDegree (rationalDerivative f)+1<spatialDegree f) :
 spatialDegree f%2=0:=by
 let X₀:=planeMap (Polynomial.X:K[X])
 have xe:X₀≠0:=nz _ Polynomial.X_ne_zero
 have xd:spatialDegree X₀=1:=by dsimp only[X₀];rw[spatialDegree_algebraMap,natDegree_X];rfl
 have sq:X₀*rationalDerivative f+f=(rationalEven f)^2:=by
  have q:f=(rationalEven f)^2+X₀*rationalDerivative f:=utC f
  linear_combination q+(X₀*rationalDerivative f)*CharTwo.two_eq_zero (R:=E)
 have deg:spatialDegree (X₀*rationalDerivative f+f)=spatialDegree f ∧ X₀*rationalDerivative f+f≠0:=by
  by_cases hn:rationalDerivative f=0
  ·simpa only [hn,mul_zero,zero_add] using And.intro (rfl:spatialDegree f=spatialDegree f) ne
  have w:=usV (mul_ne_zero xe hn) ne (by rw[uc8 xe hn,xd,add_comm];exact h hn)
  exact ⟨w.2,w.1⟩
 rw[sq] at deg
 have e:rationalEven f≠0:=fun z=>deg.2 (by rw[z,zero_pow (by decide : (2:ℕ)≠0)])
 rw[←deg.1,udA e]
 omega
private theorem planeParity631 {D:ubN} (s:ubh D) (i:Fin 3)
 (gi:D.gj i≠0) (c t a:ℤ)
 (dc:c=max 0 (spatialDegree (planeValue s)-1048575)) (ta:a≤t)
 (bd:2*((D.Pj i).natDegree:ℤ)≤t-a+((D.gj i).natDegree:ℤ)+1048574)
 (da:((D.gj i).natDegree:ℤ)%2=a%2) :
 a+c≤t ∨ (a+c)%2=1:=by
 by_cases hh:a+c≤t
 ·exact Or.inl hh
 right
 have high:1048575<spatialDegree (planeValue s):=by omega
 have vn:planeValue s≠0:=fun z=>by
  rw[z,show spatialDegree (0:E)=0 by simp[spatialDegree]] at high
  omega
 have h:=shortOdd631 (planeMap (D.gj i)*planeValue s) (mul_ne_zero (nz _ gi) vn) (by
  intro _
  rw[us8 s i,uc8 (nz _ gi) vn,spatialDegree_algebraMap,spatialDegree_algebraMap]
  have e:((D.Pj i).comp (Polynomial.X^2)).natDegree=2*(D.Pj i).natDegree:=ujX _
  omega)
 rw[uc8 (nz _ gi) vn,spatialDegree_algebraMap] at h
 omega
private theorem pairParity631 {D:ubN} (s:ubh D) (bn:D.gj 1≠0)
 (t a h c:ℤ) (dt:t=(D.W_F:ℤ)-5242874) (da:a=(D.gj 2).natDegree)
 (dh:h=((D.gj 1).natDegree:ℤ)-2097152) (dc:c=max 0 (spatialDegree (planeValue s)-wY))
 (ta:a≤t) (th:h+2≤t) :
 (a+c≤t ∨ (a+c)%2=1) ∧ (h+2+c≤t ∨ (h+2+c)%2=1):=by
 change c=max 0 (spatialDegree (planeValue s)-1048575) at dc
 constructor
 ·refine planeParity631 s 2 D.ucc c t a dc ta ?_ (by omega)
  have h₀:=D.ulA 2
  change 2*(D.Pj 2).natDegree≤D.W_F-4194300 at h₀
  omega
 ·refine planeParity631 s 1 bn c t (h+2) dc th ?_ (by omega)
  have h₁:=D.ulA 1
  change 2*(D.Pj 1).natDegree≤D.W_F-2097150 at h₁
  omega
open ubY.ubN in
private theorem rev644 {D:ubN} (S:ubh D)
  (q r:K[X]) (qn:q≠0) (un:ud5 S q r≠0)
  (degq:(q.natDegree:ℤ)=1048576+spatialDegree (rationalOdd (udN D)))
  (capr:(r.natDegree:ℤ)≤(D.W_F:ℤ)-5242874+3*wY-1) :
  let φ:=spatialDegree (rationalOdd (udN D))
  let t:=(D.W_F:ℤ)-5242874
  let ε:=max 0 (spatialDegree (planeValue S)-wY)
  let E₀:=spatialDegree (planeMap q*ud5 S q r)
  ε≤0∨2*φ+2*ε-2≤φ+t-4∨2*φ+2*ε-2≤E₀:=by
 have Mn:planeMap Ndom≠0:=nz _ (fun z=>by
  have h:=udu
  rw[z,natDegree_zero] at h
  omega)
 let v:=planeValue S
 let p:=planeMap r+planeMap q*v^2
 have pn:p≠0:=fun z => un (by change p/(planeMap Ndom)^2=0; rw[z,zero_div])
 have de:spatialDegree (planeMap q*ud5 S q r)=
   (q.natDegree:ℤ)+spatialDegree p-4194304:=by
  rw[uc8 (nz _ qn) un,spatialDegree_algebraMap]
  change (q.natDegree:ℤ)+spatialDegree (p/(planeMap Ndom)^2)=_
  rw[ufz pn (pow_ne_zero _ Mn),udA Mn,spatialDegree_algebraMap,udu]
  norm_num
  ring
 dsimp only
 rw[de]
 have nn:(wY:ℤ)=1048575:=by decide
 by_cases vn:v=0
 ·left
  change max 0 (spatialDegree v-wY)≤0
  rw[vn,nn]
  have hz:spatialDegree (0:E)=0:=by
   have hs:=spatialDegree_algebraMap (0:K[X])
   simpa using hs
  rw[hz]
  decide
 have hn:planeMap q*v^2≠0:=mul_ne_zero (nz _ qn) (pow_ne_zero _ vn)
 have hh:planeMap q*v^2=planeMap r+p:=by
  unfold p
  rw[←add_assoc,CharTwo.add_self_eq_zero,zero_add]
 have h:=ukm (hh ▸ hn)
 rw[←hh,spatialDegree_algebraMap,uc8 (nz _ qn) (pow_ne_zero _ vn),
  spatialDegree_algebraMap,udA vn] at h
 unfold v at h
 omega
open ubY.ubN in
private theorem det656cap {D:ubN} (s:ubh D) (bn:D.gj 1≠0)
 (p q r:K[X]) (ne:udG p q r≠0)
 (p2:p^2=(D.gj 2*D.gj 0).derivative) (q2:q^2=(D.gj 2*D.gj 1).derivative)
 (r2:r^2=(D.gj 1*D.gj 0).derivative)
 (t a h k c o:ℤ) (dt:t=(D.W_F:ℤ)-5242874) (da:a=(D.gj 2).natDegree)
 (dh:h=((D.gj 1).natDegree:ℤ)-2097152) (dk:k=spatialDegree (udG p q r))
 (dc:c=max 0 (spatialDegree (planeValue s)-wY))
 (qo:(q.natDegree:ℤ)=1048576+o) (cap:k+c+5≤2*t) :
 0≤2*o+t+(-1)*k+(-1)*h+-4∨0≤2*t+a+(-1)*k+(-1)*h+(-1)*c+-7∨0≤2*o+2*t+(-2)*k+(-1)*c+-7:=by
 have eq:udG p q r=planeMap (p^2+q*r)/(planeMap Ndom)^2:=by
  simp only[udG,map_add,map_mul,map_pow]
 have dn:p^2+q*r≠0:=fun z=> ne (by rw[eq,z,map_zero,zero_div])
 have mn:planeMap Ndom≠0:=nz _ (fun z=>by have h:=udu;rw[z,natDegree_zero] at h;omega)
 rw[eq,ufz (nz _ dn) (pow_ne_zero _ mn),udA mn,spatialDegree_algebraMap,
    spatialDegree_algebraMap,udu] at dk
 have gr:2*(r.natDegree:ℤ)+c≤2*t+6291449:=by
  by_cases rn:r=0
  ·rw[rn,natDegree_zero];omega
  have b:=u2V s 1 0 r rn r2
  rw[←dc] at b
  change 2*(r.natDegree:ℤ)+c≤2*(D.W_F:ℤ)+1-2*(1:ℤ)*1048575-2*(0:ℤ)*1048575-2*1048575 at b
  omega
 have ht:(D.gj 0).natDegree≤D.W_F+1-1048575:=D.uh3 0
 have hw:5242875≤ D.W_F+1:=D.hWF_lo
 have m:D.gj 1*(p^2+q*r)=D.gj 2*r^2+D.gj 0*q^2+D.gj 1*(q*r):=by
  rw[mul_add,r2,p2,q2,derivative_mul,derivative_mul,derivative_mul]
  linear_combination -(D.gj 2*D.gj 0*derivative (D.gj 1))*CharTwo.two_eq_zero (R:=K[X])
 have b: (D.gj 1).natDegree+(p^2+q*r).natDegree≤
    max (max ((D.gj 2).natDegree+2*r.natDegree) ((D.gj 0).natDegree+2*q.natDegree))
      ((D.gj 1).natDegree+(q.natDegree+r.natDegree)):=by
  rw[←natDegree_mul bn dn,m]
  refine (natDegree_add_le _ _).trans (max_le_max ((natDegree_add_le _ _).trans (max_le_max ?_ ?_)) ?_)
  ·exact natDegree_mul_le.trans (by rw[natDegree_pow])
  ·exact natDegree_mul_le.trans (by rw[natDegree_pow])
  ·exact natDegree_mul_le.trans (Nat.add_le_add_left natDegree_mul_le _)
 omega
open ubY.ubN in
private theorem zero660 {D:ubN} (s:ubh D) (bn:D.gj 1≠0)
 (p q r:K[X]) (qn:q≠0) (ne:udG p q r≠0) (r2:r^2=(D.gj 1*D.gj 0).derivative)
 {R T:E} (A:NativeAlphaData s p q R T) (zp:A.P=0)
 (t h k c o:ℤ) (dt:t=(D.W_F:ℤ)-5242874)
 (dh:h=((D.gj 1).natDegree:ℤ)-2097152) (dk:k=spatialDegree (udG p q r))
 (dc:c=max 0 (spatialDegree (planeValue s)-wY))
 (qo:(q.natDegree:ℤ)=1048576+o) (cap:k+c+5≤2*t) :
 2*k+c+7≤2*o+2*t ∨ 2*h+k-2*o+6≤2*t ∨ (2*h+k-2*o)%4=0:=by
 by_cases small:2*k+c+7≤2*o+2*t
 ·exact Or.inl small
 right
 by_cases low:2*h+k-2*o+6≤2*t
 ·exact Or.inl low
 right
 have eq:udG p q r=planeMap (p^2+q*r)/(planeMap Ndom)^2:=by
  simp only[udG,map_add,map_mul,map_pow]
 have dn:p^2+q*r≠0:=fun z=> ne (by rw[eq,z,map_zero,zero_div])
 have mn:planeMap Ndom≠0:=nz _ (fun z=>by have h:=udu;rw[z,natDegree_zero] at h;omega)
 rw[eq,ufz (nz _ dn) (pow_ne_zero _ mn),udA mn,spatialDegree_algebraMap,
    spatialDegree_algebraMap,udu] at dk
 have gr:2*(r.natDegree:ℤ)+c≤2*t+6291449:=by
  by_cases rn:r=0
  ·rw[rn,natDegree_zero];omega
  have b:=u2V s 1 0 r rn r2
  rw[←dc] at b
  change 2*(r.natDegree:ℤ)+c≤2*(D.W_F:ℤ)+1-2*(1:ℤ)*1048575-2*(0:ℤ)*1048575-2*1048575 at b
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
 change 2*(D.Pj 1).natDegree≤D.W_F-2097150 at b
 have h₀:((D.Pj 1).comp (Polynomial.X^2)).natDegree=2*(D.Pj 1).natDegree:=ujX _
 have hd: rationalDerivative (planeMap (D.gj 1)*(planeMap p/planeMap q))=
   planeMap ((D.Pj 1).comp (Polynomial.X^2)):=by
  have aux:=(A.uAHD qn).1
  rw[zp,mul_zero,add_zero] at aux
  rw[←us8 s 1]
  change (rationalOdd _)^2=(rationalOdd _)^2
  exact congrArg (·^2) aux.symm
 have v:=shortOdd631 _ (mul_ne_zero (nz _ bn) (div_ne_zero (nz _ pn) (nz _ qn))) (by
  intro _
  rw[hd,uc8 (nz _ bn) (div_ne_zero (nz _ pn) (nz _ qn)),ufz (nz _ pn) (nz _ qn),
    spatialDegree_algebraMap,spatialDegree_algebraMap,spatialDegree_algebraMap,spatialDegree_algebraMap]
  omega)
 rw[uc8 (nz _ bn) (div_ne_zero (nz _ pn) (nz _ qn)),ufz (nz _ pn) (nz _ qn),
  spatialDegree_algebraMap,spatialDegree_algebraMap,spatialDegree_algebraMap] at v
 omega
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
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<531380)
  (gateI:1000*((D.W_F:ℤ)-5242874)+1360*((D.n0+D.n1:ℕ):ℤ)<334938001+1053*(D.n3:ℤ))
  (u1B:1000*((D.W_F:ℤ)-5242874)+1300*(2*(D.n0:ℤ)+(D.n1:ℤ))≤318949000+1197*(D.n3:ℤ))
  (a4:1000000*((D.W_F:ℤ)-5242874)+2294668*(D.n0:ℤ)+1147192*(D.n1:ℤ)-1103801*(D.n3:ℤ)-96674*((uby.denominator (D.gj 2)).natDegree:ℤ)<287184000000)
  (eft:1000000*((D.W_F:ℤ)-5242874)+1978040*(D.n0:ℤ)+988800*(D.n1:ℤ)-987960*(D.n3:ℤ)-163660*((uby.denominator (D.gj 2)).natDegree:ℤ)<274031000000)
  (qat:1000000*((D.W_F:ℤ)-5242874)+2231880*(D.n0:ℤ)+1115773*(D.n1:ℤ)-1113741*(D.n3:ℤ)-115585*((uby.denominator (D.gj 2)).natDegree:ℤ)<282958000000)
  (h26:((ucu.nativeExceptional D:ℤ)+3*(D.n3:ℤ)≤289394∧1788184254<((D.W_F:ℤ)-5242874)+3288*((uby.denominator (D.gj 2)).natDegree:ℤ)+2770*((D.n0:ℤ)+(D.n1:ℤ))+66*(D.n3:ℤ)+2770*(ucu.nativeExceptional D:ℤ))∨1000000*((D.W_F:ℤ)-5242874)+2438450*(D.n0:ℤ)+1219161*(D.n1:ℤ)-1153087*(D.n3:ℤ)-81240*((uby.denominator (D.gj 2)).natDegree:ℤ)<294327132187)
  (rear77:0≤281966114209+(-1000000)*((D.W_F:ℤ)-5242874)+1059403*(D.n3:ℤ)+116374*((uby.denominator (D.gj 2)).natDegree:ℤ)+(-2170494)*(D.n0:ℤ)+(-1085083)*(D.n1:ℤ))
  (uADBB:0≤280241588808+(-1000000)*((D.W_F:ℤ)-5242874)+1080019*(D.n3:ℤ)+124132*((uby.denominator (D.gj 2)).natDegree:ℤ)+(-2149203)*(D.n0:ℤ)+(-1074423)*(D.n1:ℤ))
  (upper249:0≤428621+(-1)*((D.W_F:ℤ)-5242874))
  (tight249:0≤322671000+(-1000)*((D.W_F:ℤ)-5242874)+(-1317)*(D.n0:ℤ)+(-1317)*(D.n1:ℤ)+1145*(D.n3:ℤ))
  (paired145002:(0≤-623725749+(-5992)*(D.n3:ℤ)+2694*((uby.denominator (D.gj 2)).natDegree:ℤ)+2366*(D.n0:ℤ)+2366*(D.n1:ℤ)∨0≤2821861679930+(-10000000)*((D.W_F:ℤ)-5242874)+10671644*(D.n3:ℤ)+1152919*((uby.denominator (D.gj 2)).natDegree:ℤ)+(-21859579)*(D.n0:ℤ)+(-10928086)*(D.n1:ℤ)))
  (cap249:0≤289394+(-1)*(ucu.nativeExceptional D:ℤ)+(-3)*(D.n3:ℤ))
  (pl77x0:(0≤-277927578+1*((D.W_F:ℤ)-5242874)+2042*(D.n0:ℤ)+2042*(D.n1:ℤ)+1904*(D.n3:ℤ)+1992*(ucu.nativeExceptional D:ℤ)+3107*((uby.denominator (D.gj 2)).natDegree:ℤ)∨0≤270722894362146+(-1000000000)*((D.W_F:ℤ)-5242874)+(-1869103988)*(D.n0:ℤ)+(-931772192)*(D.n1:ℤ)+939230618*(D.n3:ℤ)+4885543*(ucu.nativeExceptional D:ℤ)+184405349*((uby.denominator (D.gj 2)).natDegree:ℤ)))
  (pl77x7:(0≤-977508386+1*((D.W_F:ℤ)-5242874)+2436*(D.n0:ℤ)+2436*(D.n1:ℤ)+2258*(D.n3:ℤ)+2380*(ucu.nativeExceptional D:ℤ)+3157*((uby.denominator (D.gj 2)).natDegree:ℤ)∨0≤273225972573394+(-1000000000)*((D.W_F:ℤ)-5242874)+(-1950552863)*(D.n0:ℤ)+(-975076301)*(D.n1:ℤ)+974036704*(D.n3:ℤ)+(-215508)*(ucu.nativeExceptional D:ℤ)+164736147*((uby.denominator (D.gj 2)).natDegree:ℤ)))
  (pl77x8:(0≤-486111670+1*((D.W_F:ℤ)-5242874)+2188*(D.n0:ℤ)+2188*(D.n1:ℤ)+2014*(D.n3:ℤ)+2134*(ucu.nativeExceptional D:ℤ)+3141*((uby.denominator (D.gj 2)).natDegree:ℤ)∨0≤272517981296588+(-1000000000)*((D.W_F:ℤ)-5242874)+(-1926868606)*(D.n0:ℤ)+(-962969645)*(D.n1:ℤ)+962526767*(D.n3:ℤ)+281591*(ucu.nativeExceptional D:ℤ)+169635392*((uby.denominator (D.gj 2)).natDegree:ℤ)))
  (pl77x9:(0≤-518126858+1*((D.W_F:ℤ)-5242874)+2202*(D.n0:ℤ)+2202*(D.n1:ℤ)+2034*(D.n3:ℤ)+2148*(ucu.nativeExceptional D:ℤ)+3139*((uby.denominator (D.gj 2)).natDegree:ℤ)∨0≤272593560325547+(-1000000000)*((D.W_F:ℤ)-5242874)+(-1929544903)*(D.n0:ℤ)+(-964350178)*(D.n1:ℤ)+963810619*(D.n3:ℤ)+201241*(ucu.nativeExceptional D:ℤ)+169125709*((uby.denominator (D.gj 2)).natDegree:ℤ)))
  (pl77x10:(0≤-550142050+1*((D.W_F:ℤ)-5242874)+2218*(D.n0:ℤ)+2218*(D.n1:ℤ)+2054*(D.n3:ℤ)+2164*(ucu.nativeExceptional D:ℤ)+3139*((uby.denominator (D.gj 2)).natDegree:ℤ)∨0≤272652087224751+(-1000000000)*((D.W_F:ℤ)-5242874)+(-1931384842)*(D.n0:ℤ)+(-965301921)*(D.n1:ℤ)+964684612*(D.n3:ℤ)+138813*(ucu.nativeExceptional D:ℤ)+168689623*((uby.denominator (D.gj 2)).natDegree:ℤ)))
  (pl77x11:(0≤-582542052+1*((D.W_F:ℤ)-5242874)+2234*(D.n0:ℤ)+2234*(D.n1:ℤ)+2074*(D.n3:ℤ)+2178*(ucu.nativeExceptional D:ℤ)+3139*((uby.denominator (D.gj 2)).natDegree:ℤ)∨0≤272696312733365+(-1000000000)*((D.W_F:ℤ)-5242874)+(-1932761676)*(D.n0:ℤ)+(-966012712)*(D.n1:ℤ)+965342009*(D.n3:ℤ)+93479*(ucu.nativeExceptional D:ℤ)+168364012*((uby.denominator (D.gj 2)).natDegree:ℤ)))
  (pl77x12:(0≤-614942054+1*((D.W_F:ℤ)-5242874)+2250*(D.n0:ℤ)+2250*(D.n1:ℤ)+2092*(D.n3:ℤ)+2194*(ucu.nativeExceptional D:ℤ)+3139*((uby.denominator (D.gj 2)).natDegree:ℤ)∨0≤272740288903114+(-1000000000)*((D.W_F:ℤ)-5242874)+(-1934135515)*(D.n0:ℤ)+(-966720646)*(D.n1:ℤ)+966001271*(D.n3:ℤ)+52285*(ucu.nativeExceptional D:ℤ)+168039675*((uby.denominator (D.gj 2)).natDegree:ℤ)))
  (pl77x13:(0≤-647726866+1*((D.W_F:ℤ)-5242874)+2266*(D.n0:ℤ)+2266*(D.n1:ℤ)+2110*(D.n3:ℤ)+2210*(ucu.nativeExceptional D:ℤ)+3139*((uby.denominator (D.gj 2)).natDegree:ℤ)∨0≤272769804419787+(-1000000000)*((D.W_F:ℤ)-5242874)+(-1935049937)*(D.n0:ℤ)+(-967191193)*(D.n1:ℤ)+966441638*(D.n3:ℤ)+26167*(ucu.nativeExceptional D:ℤ)+167824144*((uby.denominator (D.gj 2)).natDegree:ℤ)))
  (pl77x19:(0≤-543291884+1*((D.W_F:ℤ)-5242874)+2310*(D.n0:ℤ)+2310*(D.n1:ℤ)+882*(D.n3:ℤ)+2310*(ucu.nativeExceptional D:ℤ)+3303*((uby.denominator (D.gj 2)).natDegree:ℤ)∨0≤282562344905315+(-1000000000)*((D.W_F:ℤ)-5242874)+(-2222937275)*(D.n0:ℤ)+(-1111345124)*(D.n1:ℤ)+1089491204*(D.n3:ℤ)+(-31488)*(ucu.nativeExceptional D:ℤ)+115035732*((uby.denominator (D.gj 2)).natDegree:ℤ)))
  (pl77x25:(0≤-538964044+1*((D.W_F:ℤ)-5242874)+2140*(D.n0:ℤ)+2140*(D.n1:ℤ)+700*(D.n3:ℤ)+1732*(ucu.nativeExceptional D:ℤ)+3027*((uby.denominator (D.gj 2)).natDegree:ℤ)∨0≤283458236897256+(-1000000000)*((D.W_F:ℤ)-5242874)+(-2241355542)*(D.n0:ℤ)+(-1120549717)*(D.n1:ℤ)+1094964864*(D.n3:ℤ)+(-8194900)*(ucu.nativeExceptional D:ℤ)+111349325*((uby.denominator (D.gj 2)).natDegree:ℤ)))
  (pl77x52:(0≤-654251426+1*((D.W_F:ℤ)-5242874)+2196*(D.n0:ℤ)+2196*(D.n1:ℤ)+974*(D.n3:ℤ)+1786*(ucu.nativeExceptional D:ℤ)+2955*((uby.denominator (D.gj 2)).natDegree:ℤ)∨0≤282288755321334+(-1000000000)*((D.W_F:ℤ)-5242874)+(-2201020261)*(D.n0:ℤ)+(-1100374281)*(D.n1:ℤ)+1076296586*(D.n3:ℤ)+(-7885082)*(ucu.nativeExceptional D:ℤ)+115083820*((uby.denominator (D.gj 2)).natDegree:ℤ)))
  (pl77x59:(0≤-798395700+1*((D.W_F:ℤ)-5242874)+2258*(D.n0:ℤ)+2258*(D.n1:ℤ)+1122*(D.n3:ℤ)+1756*(ucu.nativeExceptional D:ℤ)+2889*((uby.denominator (D.gj 2)).natDegree:ℤ)∨0≤284221400470111+(-1000000000)*((D.W_F:ℤ)-5242874)+(-2230276583)*(D.n0:ℤ)+(-1115010179)*(D.n1:ℤ)+1083476745*(D.n3:ℤ)+(-11349363)*(ucu.nativeExceptional D:ℤ)+107142127*((uby.denominator (D.gj 2)).natDegree:ℤ)))
  (pl77x60:(0≤-709953080+1*((D.W_F:ℤ)-5242874)+2238*(D.n0:ℤ)+2238*(D.n1:ℤ)+1128*(D.n3:ℤ)+1876*(ucu.nativeExceptional D:ℤ)+2933*((uby.denominator (D.gj 2)).natDegree:ℤ)∨0≤280458091251934+(-1000000000)*((D.W_F:ℤ)-5242874)+(-2143011384)*(D.n0:ℤ)+(-1071358683)*(D.n1:ℤ)+1052359609*(D.n3:ℤ)+(-6174305)*(ucu.nativeExceptional D:ℤ)+123000089*((uby.denominator (D.gj 2)).natDegree:ℤ)))
  (pl77x61:(0≤-746689924+1*((D.W_F:ℤ)-5242874)+2260*(D.n0:ℤ)+2260*(D.n1:ℤ)+1172*(D.n3:ℤ)+1832*(ucu.nativeExceptional D:ℤ)+2935*((uby.denominator (D.gj 2)).natDegree:ℤ)∨0≤282323184033481+(-1000000000)*((D.W_F:ℤ)-5242874)+(-2188363215)*(D.n0:ℤ)+(-1094045871)*(D.n1:ℤ)+1069002651*(D.n3:ℤ)+(-8558174)*(ucu.nativeExceptional D:ℤ)+114751988*((uby.denominator (D.gj 2)).natDegree:ℤ)))
  (pl77x68:(0≤-616871600+1*((D.W_F:ℤ)-5242874)+2118*(D.n0:ℤ)+2118*(D.n1:ℤ)+212*(D.n3:ℤ)+1532*(ucu.nativeExceptional D:ℤ)+2983*((uby.denominator (D.gj 2)).natDegree:ℤ)∨0≤288173216697486+(-1000000000)*((D.W_F:ℤ)-5242874)+(-2338121353)*(D.n0:ℤ)+(-1168950990)*(D.n1:ℤ)+1125027497*(D.n3:ℤ)+(-14279069)*(ucu.nativeExceptional D:ℤ)+95513410*((uby.denominator (D.gj 2)).natDegree:ℤ)))
  (pl77x74:(0≤-1063088114+1*((D.W_F:ℤ)-5242874)+2460*(D.n0:ℤ)+2460*(D.n1:ℤ)+2248*(D.n3:ℤ)+2384*(ucu.nativeExceptional D:ℤ)+3073*((uby.denominator (D.gj 2)).natDegree:ℤ)∨0≤273125608345460+(-1000000000)*((D.W_F:ℤ)-5242874)+(-1932336968)*(D.n0:ℤ)+(-965947493)*(D.n1:ℤ)+964477957*(D.n3:ℤ)+(-355677)*(ucu.nativeExceptional D:ℤ)+164121894*((uby.denominator (D.gj 2)).natDegree:ℤ)))
  (pl77x75:(0≤-739700642+1*((D.W_F:ℤ)-5242874)+2274*(D.n0:ℤ)+2274*(D.n1:ℤ)+1798*(D.n3:ℤ)+2070*(ucu.nativeExceptional D:ℤ)+3029*((uby.denominator (D.gj 2)).natDegree:ℤ)∨0≤276718793099590+(-1000000000)*((D.W_F:ℤ)-5242874)+(-2054665295)*(D.n0:ℤ)+(-1027166288)*(D.n1:ℤ)+1020847703*(D.n3:ℤ)+(-2096074)*(ucu.nativeExceptional D:ℤ)+142374954*((uby.denominator (D.gj 2)).natDegree:ℤ)))
  (pl77x80:(0≤-704946452+1*((D.W_F:ℤ)-5242874)+2274*(D.n0:ℤ)+2274*(D.n1:ℤ)+2098*(D.n3:ℤ)+2222*(ucu.nativeExceptional D:ℤ)+3121*((uby.denominator (D.gj 2)).natDegree:ℤ)∨0≤272825153356538+(-1000000000)*((D.W_F:ℤ)-5242874)+(-1939339876)*(D.n0:ℤ)+(-969345248)*(D.n1:ℤ)+968688723*(D.n3:ℤ)+37887*(ucu.nativeExceptional D:ℤ)+167939386*((uby.denominator (D.gj 2)).natDegree:ℤ)))
  (pl77x99:(0≤-519461861+1615*((D.W_F:ℤ)-5242874)+6460*(D.n0:ℤ)+3230*(D.n1:ℤ)+(-3230)*(D.n3:ℤ)+411*(ucu.nativeExceptional D:ℤ)∨0≤-1083812814+1*((D.W_F:ℤ)-5242874)+2630*(D.n0:ℤ)+2630*(D.n1:ℤ)+144*(D.n3:ℤ)+1808*(ucu.nativeExceptional D:ℤ)+3229*((uby.denominator (D.gj 2)).natDegree:ℤ)∨0≤288136673220002+(-1000000000)*((D.W_F:ℤ)-5242874)+(-2302834761)*(D.n0:ℤ)+(-1151316435)*(D.n1:ℤ)+1095584569*(D.n3:ℤ)+(-18418100)*(ucu.nativeExceptional D:ℤ)+93522902*((uby.denominator (D.gj 2)).natDegree:ℤ)))
  (pl77x170:(0≤-508421085+1562*((D.W_F:ℤ)-5242874)+6248*(D.n0:ℤ)+3124*(D.n1:ℤ)+(-3124)*(D.n3:ℤ)+359*(ucu.nativeExceptional D:ℤ)∨0≤-953012884+1*((D.W_F:ℤ)-5242874)+2500*(D.n0:ℤ)+2500*(D.n1:ℤ)+356*(D.n3:ℤ)+1782*(ucu.nativeExceptional D:ℤ)+3123*((uby.denominator (D.gj 2)).natDegree:ℤ)∨0≤286655345816137+(-1000000000)*((D.W_F:ℤ)-5242874)+(-2274573382)*(D.n0:ℤ)+(-1137175776)*(D.n1:ℤ)+1089388613*(D.n3:ℤ)+(-15775520)*(ucu.nativeExceptional D:ℤ)+98334883*((uby.denominator (D.gj 2)).natDegree:ℤ)))
  (pl77x195:(0≤-61169294+193*((D.W_F:ℤ)-5242874)+772*(D.n0:ℤ)+386*(D.n1:ℤ)+(-386)*(D.n3:ℤ)+8*(ucu.nativeExceptional D:ℤ)∨0≤-665445496+1*((D.W_F:ℤ)-5242874)+2266*(D.n0:ℤ)+2266*(D.n1:ℤ)+1966*(D.n3:ℤ)+2138*(ucu.nativeExceptional D:ℤ)+3087*((uby.denominator (D.gj 2)).natDegree:ℤ)∨0≤274739978381386+(-1000000000)*((D.W_F:ℤ)-5242874)+(-1995370400)*(D.n0:ℤ)+(-997504410)*(D.n1:ℤ)+994659420*(D.n3:ℤ)+(-860885)*(ucu.nativeExceptional D:ℤ)+154078173*((uby.denominator (D.gj 2)).natDegree:ℤ)))
  (pl77x197:(0≤-490172837+1555*((D.W_F:ℤ)-5242874)+6220*(D.n0:ℤ)+3110*(D.n1:ℤ)+(-3110)*(D.n3:ℤ)+72*(ucu.nativeExceptional D:ℤ)∨0≤-426946746+1*((D.W_F:ℤ)-5242874)+2156*(D.n0:ℤ)+2156*(D.n1:ℤ)+1850*(D.n3:ℤ)+2012*(ucu.nativeExceptional D:ℤ)+3109*((uby.denominator (D.gj 2)).natDegree:ℤ)∨0≤275315431937563+(-1000000000)*((D.W_F:ℤ)-5242874)+(-2018395741)*(D.n0:ℤ)+(-1009021070)*(D.n1:ℤ)+1005780126*(D.n3:ℤ)+(-1045512)*(ucu.nativeExceptional D:ℤ)+150899570*((uby.denominator (D.gj 2)).natDegree:ℤ)))
  (pl77x198:(0≤-489261520+1563*((D.W_F:ℤ)-5242874)+6252*(D.n0:ℤ)+3126*(D.n1:ℤ)+(-3126)*(D.n3:ℤ)+59*(ucu.nativeExceptional D:ℤ)∨0≤-409939184+1*((D.W_F:ℤ)-5242874)+2160*(D.n0:ℤ)+2160*(D.n1:ℤ)+1822*(D.n3:ℤ)+2042*(ucu.nativeExceptional D:ℤ)+3125*((uby.denominator (D.gj 2)).natDegree:ℤ)∨0≤274593325417373+(-1000000000)*((D.W_F:ℤ)-5242874)+(-1993801819)*(D.n0:ℤ)+(-996719712)*(D.n1:ℤ)+994132365*(D.n3:ℤ)+(-732243)*(ucu.nativeExceptional D:ℤ)+155199821*((uby.denominator (D.gj 2)).natDegree:ℤ)))
  (pl77x199:(0≤-54201584+173*((D.W_F:ℤ)-5242874)+692*(D.n0:ℤ)+346*(D.n1:ℤ)+(-346)*(D.n3:ℤ)+7*(ucu.nativeExceptional D:ℤ)∨0≤-386831884+1*((D.W_F:ℤ)-5242874)+2140*(D.n0:ℤ)+2140*(D.n1:ℤ)+1756*(D.n3:ℤ)+2014*(ucu.nativeExceptional D:ℤ)+3113*((uby.denominator (D.gj 2)).natDegree:ℤ)∨0≤274838007813291+(-1000000000)*((D.W_F:ℤ)-5242874)+(-2002524443)*(D.n0:ℤ)+(-1001081800)*(D.n1:ℤ)+998201277*(D.n3:ℤ)+(-825553)*(ucu.nativeExceptional D:ℤ)+153749309*((uby.denominator (D.gj 2)).natDegree:ℤ)))
  (pl77x200:(0≤-488091781+1557*((D.W_F:ℤ)-5242874)+6228*(D.n0:ℤ)+3114*(D.n1:ℤ)+(-3114)*(D.n3:ℤ)+65*(ucu.nativeExceptional D:ℤ)∨0≤-376220962+1*((D.W_F:ℤ)-5242874)+2134*(D.n0:ℤ)+2134*(D.n1:ℤ)+1734*(D.n3:ℤ)+2004*(ucu.nativeExceptional D:ℤ)+3113*((uby.denominator (D.gj 2)).natDegree:ℤ)∨0≤274957840970032+(-1000000000)*((D.W_F:ℤ)-5242874)+(-2006837910)*(D.n0:ℤ)+(-1003239343)*(D.n1:ℤ)+1000221069*(D.n3:ℤ)+(-871384)*(ucu.nativeExceptional D:ℤ)+153054130*((uby.denominator (D.gj 2)).natDegree:ℤ)))
  (pl77x207:(0≤-507234097+1598*((D.W_F:ℤ)-5242874)+6392*(D.n0:ℤ)+3196*(D.n1:ℤ)+(-3196)*(D.n3:ℤ)+69*(ucu.nativeExceptional D:ℤ)∨0≤-449216612+1*((D.W_F:ℤ)-5242874)+2214*(D.n0:ℤ)+2214*(D.n1:ℤ)+1810*(D.n3:ℤ)+2076*(ucu.nativeExceptional D:ℤ)+3195*((uby.denominator (D.gj 2)).natDegree:ℤ)∨0≤275205315312615+(-1000000000)*((D.W_F:ℤ)-5242874)+(-2016877492)*(D.n0:ℤ)+(-1008267567)*(D.n1:ℤ)+1005090725*(D.n3:ℤ)+(-931143)*(ucu.nativeExceptional D:ℤ)+151829947*((uby.denominator (D.gj 2)).natDegree:ℤ)))
  (pl77x218:(0≤-128548266+412*((D.W_F:ℤ)-5242874)+1648*(D.n0:ℤ)+824*(D.n1:ℤ)+(-824)*(D.n3:ℤ)+81*(ucu.nativeExceptional D:ℤ)∨0≤-1015091440+1*((D.W_F:ℤ)-5242874)+2638*(D.n0:ℤ)+2638*(D.n1:ℤ)+694*(D.n3:ℤ)+1990*(ucu.nativeExceptional D:ℤ)+3295*((uby.denominator (D.gj 2)).natDegree:ℤ)∨0≤284566032642977+(-1000000000)*((D.W_F:ℤ)-5242874)+(-2233601109)*(D.n0:ℤ)+(-1116687469)*(D.n1:ℤ)+1079564167*(D.n3:ℤ)+(-12232940)*(ucu.nativeExceptional D:ℤ)+105718419*((uby.denominator (D.gj 2)).natDegree:ℤ)))
  (pl77x249:(0≤-99811+1*(ucu.nativeExceptional D:ℤ)∨0≤-1306337138+1*((D.W_F:ℤ)-5242874)+2592*(D.n0:ℤ)+2592*(D.n1:ℤ)+(-200)*(D.n3:ℤ)+1650*(ucu.nativeExceptional D:ℤ)+3385*((uby.denominator (D.gj 2)).natDegree:ℤ)∨0≤291389440604922+(-1000000000)*((D.W_F:ℤ)-5242874)+(-2399704450)*(D.n0:ℤ)+(-1199765389)*(D.n1:ℤ)+1151716762*(D.n3:ℤ)+(-15768989)*(ucu.nativeExceptional D:ℤ)+89533873*((uby.denominator (D.gj 2)).natDegree:ℤ)))
  (pl77x331:(0≤-519207887+1653*((D.W_F:ℤ)-5242874)+6612*(D.n0:ℤ)+3306*(D.n1:ℤ)+(-3306)*(D.n3:ℤ)+272*(ucu.nativeExceptional D:ℤ)∨0≤-914284304+1*((D.W_F:ℤ)-5242874)+2580*(D.n0:ℤ)+2580*(D.n1:ℤ)+742*(D.n3:ℤ)+2036*(ucu.nativeExceptional D:ℤ)+3305*((uby.denominator (D.gj 2)).natDegree:ℤ)∨0≤284003574569192+(-1000000000)*((D.W_F:ℤ)-5242874)+(-2227618867)*(D.n0:ℤ)+(-1113694603)*(D.n1:ℤ)+1080015223*(D.n3:ℤ)+(-10953310)*(ucu.nativeExceptional D:ℤ)+107823314*((uby.denominator (D.gj 2)).natDegree:ℤ)))
  (pcH182:(0≤-1242171021+((D.W_F:ℤ)-5242874)+530*(D.n3:ℤ)+1576*(ucu.nativeExceptional D:ℤ)+2510*((uby.denominator (D.gj 2)).natDegree:ℤ)+2238*(D.n0:ℤ)+2238*(D.n1:ℤ)∨0≤288858995181457+(-1000000000)*((D.W_F:ℤ)-5242874)+1097861693*(D.n3:ℤ)+(-19751674)*(ucu.nativeExceptional D:ℤ)+91522917*((uby.denominator (D.gj 2)).natDegree:ℤ)+(-2312719386)*(D.n0:ℤ)+(-1156215107)*(D.n1:ℤ)))
  (pcH205:(0≤-1301961095+((D.W_F:ℤ)-5242874)+504*(D.n3:ℤ)+1674*(ucu.nativeExceptional D:ℤ)+2622*((uby.denominator (D.gj 2)).natDegree:ℤ)+2330*(D.n0:ℤ)+2330*(D.n1:ℤ)∨0≤289084848299538+(-1000000000)*((D.W_F:ℤ)-5242874)+1101088056*(D.n3:ℤ)+(-19823068)*(ucu.nativeExceptional D:ℤ)+90825385*((uby.denominator (D.gj 2)).natDegree:ℤ)+(-2320632483)*(D.n0:ℤ)+(-1160179016)*(D.n1:ℤ)))
  (eighthPrice:1000000*((D.W_F:ℤ)-5242874)+1924341*(D.n0:ℤ)+961526*(D.n1:ℤ)-961668*(D.n3:ℤ)-592*(ucu.nativeExceptional D:ℤ)-171022*((uby.denominator (D.gj 2)).natDegree:ℤ)<272420398790)
  (eighthEF:1000000*((D.W_F:ℤ)-5242874)+1980449*(D.n0:ℤ)+989979*(D.n1:ℤ)-989228*(D.n3:ℤ)+11*(ucu.nativeExceptional D:ℤ)-163876*((uby.denominator (D.gj 2)).natDegree:ℤ)<273840715070)
  (nqFourPrice:1000000*((D.W_F:ℤ)-5242874)+2282276*(D.n0:ℤ)+1140995*(D.n1:ℤ)-1098913*(D.n3:ℤ)-99221*((uby.denominator (D.gj 2)).natDegree:ℤ)+95*(ucu.nativeExceptional D:ℤ)<286417199581)
  (nqNonflatPrice:(0≤283403973653-1000000*((D.W_F:ℤ)-5242874)+1112974*(D.n3:ℤ)+110522*((uby.denominator (D.gj 2)).natDegree:ℤ)-2228049*(D.n0:ℤ)-1113873*(D.n1:ℤ)-92*(ucu.nativeExceptional D:ℤ)∨0≤-1304178515+2796*((uby.denominator (D.gj 2)).natDegree:ℤ)+2400*((D.n0:ℤ)+(D.n1:ℤ))-414*(D.n3:ℤ)+2398*(ucu.nativeExceptional D:ℤ)∨0≤-1304178516+2795*((uby.denominator (D.gj 2)).natDegree:ℤ)+((D.W_F:ℤ)-5242874)+2400*((D.n0:ℤ)+(D.n1:ℤ))-414*(D.n3:ℤ)+2398*(ucu.nativeExceptional D:ℤ)))
  (haRootPrice:1000000*((D.W_F:ℤ)-5242874)+2062239*(D.n0:ℤ)+1030870*(D.n1:ℤ)-1026443*(D.n3:ℤ)+42*(ucu.nativeExceptional D:ℤ)-145541*((uby.denominator (D.gj 2)).natDegree:ℤ)<276492804020)
  (pcH212:0≤289550360213+(-1000000)*((D.W_F:ℤ)-5242874)+1087569*(D.n3:ℤ)+89769*((uby.denominator (D.gj 2)).natDegree:ℤ)+(-2308008)*(D.n0:ℤ)+(-1153875)*(D.n1:ℤ))
  (cap: ∀ i,D.k i≤3)
  (primitive: ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0):
 299026*1000000≤1000000*((D.W_F:ℤ)-5242874)+2436490*(D.n0:ℤ)+1218181*(D.n1:ℤ)-
   1087331*(D.n3:ℤ)-67688*((uby.denominator (D.gj 2)).natDegree:ℤ) ∨
 301587*1000000≤1000000*((D.W_F:ℤ)-5242874)+2490636*(D.n0:ℤ)+1245221*(D.n1:ℤ)-
   1108016*(D.n3:ℤ)-63613*((uby.denominator (D.gj 2)).natDegree:ℤ) ∨
 279735*1000000≤1000000*((D.W_F:ℤ)-5242874)+2157363*(D.n0:ℤ)+1078506*(D.n1:ℤ)-
   1072975*(D.n3:ℤ)-131578*((uby.denominator (D.gj 2)).natDegree:ℤ)+63*(ucu.nativeExceptional D:ℤ) ∨
 283784*1000000≤1000000*((D.W_F:ℤ)-5242874)+2244772*(D.n0:ℤ)+1122289*(D.n1:ℤ)-
   1101832*(D.n3:ℤ)-109671*((uby.denominator (D.gj 2)).natDegree:ℤ)+128*(ucu.nativeExceptional D:ℤ) ∨
 284795*1000000≤1000000*((D.W_F:ℤ)-5242874)+2280921*(D.n0:ℤ)+1140374*(D.n1:ℤ)-
   1126357*(D.n3:ℤ)-109203*((uby.denominator (D.gj 2)).natDegree:ℤ)+126*(ucu.nativeExceptional D:ℤ) ∨
 284993*1000000≤1000000*((D.W_F:ℤ)-5242874)+2284487*(D.n0:ℤ)+1142110*(D.n1:ℤ)-
   1125920*(D.n3:ℤ)-108072*((uby.denominator (D.gj 2)).natDegree:ℤ)+117*(ucu.nativeExceptional D:ℤ) ∨
 287039*1000000≤1000000*((D.W_F:ℤ)-5242874)+2316888*(D.n0:ℤ)+1158323*(D.n1:ℤ)-
   1124016*(D.n3:ℤ)-98910*((uby.denominator (D.gj 2)).natDegree:ℤ)+129*(ucu.nativeExceptional D:ℤ) ∨
 296472*1000000≤1000000*((D.W_F:ℤ)-5242874)+2460846*(D.n0:ℤ)+1230349*(D.n1:ℤ)-
   1146553*(D.n3:ℤ)-75293*((uby.denominator (D.gj 2)).natDegree:ℤ)+144*(ucu.nativeExceptional D:ℤ) ∨
 285061*1000000≤1000000*((D.W_F:ℤ)-5242874)+2276421*(D.n0:ℤ)+1138094*(D.n1:ℤ)-
   1113172*(D.n3:ℤ)-105408*((uby.denominator (D.gj 2)).natDegree:ℤ)+125*(ucu.nativeExceptional D:ℤ) ∨
 297988*1000000≤1000000*((D.W_F:ℤ)-5242874)+2478426*(D.n0:ℤ)+1239127*(D.n1:ℤ)-
   1147673*(D.n3:ℤ)-72576*((uby.denominator (D.gj 2)).natDegree:ℤ)+22780*(ucu.nativeExceptional D:ℤ) ∨
 295738*1000000≤1000000*((D.W_F:ℤ)-5242874)+2434298*(D.n0:ℤ)+1217079*(D.n1:ℤ)-
   1122903*(D.n3:ℤ)-74742*((uby.denominator (D.gj 2)).natDegree:ℤ)+31034*(ucu.nativeExceptional D:ℤ) ∨
 279369*1000000≤1000000*((D.W_F:ℤ)-5242874)+2137647*(D.n0:ℤ)+1068663*(D.n1:ℤ)-
   1070781*(D.n3:ℤ)-129025*((uby.denominator (D.gj 2)).natDegree:ℤ)+104*(ucu.nativeExceptional D:ℤ) ∨
 301669*1000000≤1000000*((D.W_F:ℤ)-5242874)+2521551*(D.n0:ℤ)+1260696*(D.n1:ℤ)-
   1162101*(D.n3:ℤ)-67279*((uby.denominator (D.gj 2)).natDegree:ℤ)+146*(ucu.nativeExceptional D:ℤ) ∨
 293782*1000000≤1000000*((D.W_F:ℤ)-5242874)+2409906*(D.n0:ℤ)+1204858*(D.n1:ℤ)-
   1123419*(D.n3:ℤ)-78860*((uby.denominator (D.gj 2)).natDegree:ℤ)+147*(ucu.nativeExceptional D:ℤ) ∨
 290284*1000000≤1000000*((D.W_F:ℤ)-5242874)+2355789*(D.n0:ℤ)+1177788*(D.n1:ℤ)-
   1116839*(D.n3:ℤ)-87874*((uby.denominator (D.gj 2)).natDegree:ℤ)+139*(ucu.nativeExceptional D:ℤ) ∨
 290929*1000000≤1000000*((D.W_F:ℤ)-5242874)+2350477*(D.n0:ℤ)+1175133*(D.n1:ℤ)-
   1103560*(D.n3:ℤ)-85519*((uby.denominator (D.gj 2)).natDegree:ℤ)+146*(ucu.nativeExceptional D:ℤ) ∨
 295948*1000000≤1000000*((D.W_F:ℤ)-5242874)+2446384*(D.n0:ℤ)+1223102*(D.n1:ℤ)-
   1143624*(D.n3:ℤ)-74742*((uby.denominator (D.gj 2)).natDegree:ℤ)+147*(ucu.nativeExceptional D:ℤ) ∨
 289352*1000000≤1000000*((D.W_F:ℤ)-5242874)+2325379*(D.n0:ℤ)+1162566*(D.n1:ℤ)-
   1100485*(D.n3:ℤ)-89951*((uby.denominator (D.gj 2)).natDegree:ℤ)+135*(ucu.nativeExceptional D:ℤ) ∨
 294820*1000000≤1000000*((D.W_F:ℤ)-5242874)+2418879*(D.n0:ℤ)+1209322*(D.n1:ℤ)-
   1118652*(D.n3:ℤ)-76475*((uby.denominator (D.gj 2)).natDegree:ℤ)+30003*(ucu.nativeExceptional D:ℤ) ∨
 289263*1000000≤1000000*((D.W_F:ℤ)-5242874)+2336795*(D.n0:ℤ)+1168273*(D.n1:ℤ)-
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
 have bn:D.gj 1≠0:=fun z=> p0 (uAVd s z)
 have w0:5242874≤ D.W_F:=by
  have h:=D.hWF_lo
  change 5242875≤ D.W_F+1 at h
  omega
 have w:(wY:ℤ)=1048575:=by decide
 have qdeg:=utm bn q qn q2 width On
 have uN:=ukT s p0 q r q2 r2
 have kN:Kd≠0:=ukF s p q r p2 q2 r2
 have EN:E₀≠0:=mul_ne_zero (nz _ qn) uN
 obtain ⟨kParity78,eParity78⟩ : k%2=0 ∧ e%2=0 := by
  have qeq:planeMap q=A.layer.next*(planeMap A.G)^2:=A.layer.wronskian
  have eEq:planeMap q*ud5 s q r=(A.layer.next*planeMap A.G*A.phi)^2:=by
   rw[A.shifted_eq r p2 q2 r2 norm]
   calc
    _=(A.layer.next*(planeMap A.G)^2)*(A.layer.next*A.phi^2):=
     congrArg (fun q0:E=> q0*(A.layer.next*A.phi^2)) qeq
    _=_:=by ring
  have gamma:(planeMap (C A.gamma))^4=planeMap (C (Ndom.coeff 1)):=by
   rw[←map_pow,←C_pow,A.gamma_eq]
  have pol:=utn s p q r p2 q2 r2 R T norm
  have det:udG p q r=A.terminalK^2:=by
   unfold NativeAlphaData.terminalK
   rw[add_pow_char _ _ 2,←eEq,mul_pow,mul_pow,←pow_mul,←pow_mul,gamma,pol]
   rw[add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have sq (x:E) (hn:x^2≠0) : spatialDegree (x^2)%2=0 := by
   have xn:x≠0:=fun h=>hn (by rw[h,zero_pow (by decide:(2:ℕ)≠0)])
   rw[udA xn]
   change (2*spatialDegree x)%2=0
   clear * - x
   omega
  unfold k e Kd E₀
  unfold Kd at kN
  unfold E₀ at EN
  rw[det] at kN ⊢
  rw[eEq] at EN ⊢
  exact ⟨sq _ kN,sq _ EN⟩
 have phiCap:2*φ+ε+3≤2*t:=by
  have u:=u2V s 2 1 q qn q2
  change 2*(q.natDegree:ℤ)+ε≤2*(D.W_F:ℤ)+1-2*(2:ℤ)*wY-2*(1:ℤ)*wY-2*wY at u
  change (q.natDegree:ℤ)=1048576+φ at qdeg
  unfold t
  omega
 have kcap654:k+ε+5+t%2≤2*t:=by
  have h:=u4z654 s kN p2 q2 r2
  change k+ε+5+(D.W_F:ℤ)%2≤2*((D.W_F:ℤ)+1-5242875) at h
  unfold t
  omega
 have kcap:k+ε+5≤2*t:=by clear * - kcap654;omega
 have fdeg:φ=d₁+2*dy:=by
  have eq:=congrArg spatialDegree A.layer.odd_eq
  have dn:=nz _ A.layer.den_ne
  rw[uc8 A.layer.next_ne (pow_ne_zero _ dn),udA dn,spatialDegree_algebraMap] at eq
  exact eq
 have aCap:a≤ t:=by
  have e:=D.uh3 2
  change (D.gj 2).natDegree≤ D.W_F+1-5242875 at e
  unfold a t
  omega
 have hCap:h+2≤ t:=by
  have e:=D.uh3 1
  change (D.gj 1).natDegree≤ D.W_F+1-3145725 at e
  unfold h t
  omega
 have ⟨Rn,Rlo⟩:=uAii s p0 bn p q r qn p2 q2 r2 R T Tn norm cap gateI
 have Rlo':524288+4*(D.n3:ℤ)≤ρ+k+3*l:=Rlo
 have poleLower: -spatialDegree (A.secondPhi B)≤ pole:=by
  let Φ:=extend (algebraMap K (AlgebraicClosure K)) (A.secondPhi B)
  rw[←uec (algebraMap K (AlgebraicClosure K)) _ Φn]
  change -(((ratModel Φ).num.natDegree:ℤ)-(ratModel Φ).denom.natDegree)≤
   ((ratModel Φ).denom.natDegree:ℤ)
  have n0:0≤((ratModel Φ).num.natDegree:ℤ):=by positivity
  linarith only[n0]
 have poleBudget:2097152-NativeAlphaData.bound4 D s-4*dz≤4*pole:=by
  have h:=A.uDKh B Tn Φn norm
  change 2097152-NativeAlphaData.bound4 D s-4*dz≤ -4*spatialDegree (A.secondPhi B) at h
  linarith only[h,poleLower]
 have degreeBudget:4*dz+2*d₂≤ d₁:=A.uDKe B
 have loss:(1048576+φ)-e= -spatialDegree (ud5 s q r):=by
  unfold e E₀
  rw[uc8 (nz _ qn) uN,spatialDegree_algebraMap,qdeg]
  ring
 have finite:=uCZg A B p0 bn qn r p2 q2 r2 Rn Tn Φn
  norm width cap primitive
 have polar:(e≤k∨e≤2*a+4*ρ)∧(2*a+4*ρ≤ k∨2*a+4*ρ≤ e)∧(k≤e∨k≤2*a+4*ρ):=by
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
  rw[←rel,bdeg] at hd
  have bn':b≠0:=mul_ne_zero (mul_ne_zero cn' (pow_ne_zero 2 an)) (pow_ne_zero 4 Rn)
  have rev:b=E₀+Kd:=by
   rw[rel,add_comm Kd b,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have hr:=ukm (rev ▸ bn')
  rw[←rev,bdeg] at hr
  have backZ78:Kd=E₀+b:=by
   rw[rel,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have ht:=ukm (backZ78 ▸ kN)
  rw[←backZ78,bdeg] at ht
  exact ⟨le_max_iff.mp hd,(le_max_iff.mp hr).symm,le_max_iff.mp ht⟩
 have comp:=uAGp s q r qn uN qdeg (uAGm s r r2)
 obtain ⟨zCap,azParity78⟩ : z≤a ∧ (a-z)%2=0 := by
  obtain ⟨g,gn,hflat,fact⟩:=udk.u6m (D.gj 2) D.ucc
  have hdn:uby.denominator (D.gj 2)≠0:=
   fun h=> D.ucc (by simpa [h] using fact.symm)
  have hd:=congrArg Polynomial.natDegree fact
  rw[Polynomial.natDegree_mul gn hdn] at hd
  have hg:=utP.uABJ hflat
  unfold z a
  clear * - hg hd
  omega
 have qcap:2*φ+1≤ a+h:=by
  have dep:(D.gj 2*D.gj 1).derivative≠0:=by rw[←q2];exact pow_ne_zero _ qn
  have deg:=natDegree_derivative_lt (fun z=> dep (derivative_of_natDegree_zero z))
  rw[←q2,natDegree_pow,natDegree_mul D.ucc bn] at deg
  change (q.natDegree:ℤ)=1048576+φ at qdeg
  unfold a h
  omega
 have extra:(1048576+φ)-e+2*pole+d₁-2*d₂≤3*k+10*l-12*(D.n3:ℤ)+a-z:=by
  rw[loss]
  exact finite.2.1
 have od:=congrArg spatialDegree B.odd_eq
 have dn:=nz _ B.den_ne
 rw[uc8 B.next_ne (pow_ne_zero _ dn),udA dn,spatialDegree_algebraMap] at od
 have den:fo≤d₂+2*dz:=by
  change fo=d₂+2*(B.den.natDegree:ℤ) at od
  have le:(B.den.natDegree:ℤ)≤dz:=by unfold dz;exact_mod_cast le_max_right _ _
  omega
 have large:NativeAlphaData.bound4 D s-2097152<4*ρ:=by
  change max (t-a-4) (max (4*ε-4) (h-a+2*ε-2))-2097152<4*ρ
  have an:0≤a:=by unfold a;positivity
  have ln:0≤l:=by unfold l;positivity
  have en:0≤ε:=le_max_left _ _
  have v0:0≤(D.n3:ℤ):=by positivity
  change 1000*t+1360*l<334938001+1053*(D.n3:ℤ) at gateI
  have t0:0≤t:=by unfold t;clear * - w0;omega
  clear * - kcap Rlo' gateI an ln en v0 hCap t0
  omega
 obtain ⟨ts,ru⟩:=A.uBgi B Rn Tn Φn norm large
 have tr:=Cp60.exactT A Rn Tn norm large ts
 obtain ⟨c,V,W,cp⟩:=Cp60.native A p0 qn r p2 q2 r2 Rn Tn norm tr bn width
 have total:=ucs.total A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap primitive c.route V (cp.old B)
 have bill:=Cp60.collect A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap primitive cp
 have bill61:=Cp60.uBgK A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap primitive cp
 have bill62:=Cp60.uBgL A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap primitive cp
 obtain ⟨flag,active,bill63,bill64,bill65,bill66,bill66b,bill67b,flat,pure,fine,even,bill67,bill68,bill69,bill70,deeper,top,tier,bill71,wide74⟩:=Cp60.uBgM A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap primitive cp
 have eqd:=Cp60.uBly A p0 qn r p2 q2 r2 norm φ fdeg qdeg
 have plus:=Cp60.pay74 c flag active flat pure fine even deeper top tier (k-4*(D.n3:ℤ)) (-spatialDegree (ud5 s q r)) pole a d₂ d₁ z l D.n1 dy ρ D.n3 (NativeAlphaData.bound4 D s) dz e φ h dp (spatialDegree T) (Cp60.height A) (Cp60.distance A) (ucu.nativeExceptional D:ℤ)
   (spatialDegree V) fo B.den.natDegree t ε bill bill61 bill62 bill63 bill64 bill65 bill66 bill66b bill67 bill68 bill69 bill70 bill71 (by rw[sub_add_cancel];exact wide74) bill67b cp.vc (by
    intro hv
    have step:=(cp.pb hv).2
    rw[fdeg]
    exact step) (Cp60.pbParity78 A cp Tn) (by
    intro hv
    have step:=(cp.pb hv).1
    change 2*spatialDegree V≤4*spatialDegree T+max (min (min (k-2) (e-2)) (if (k-2*a-4*ρ)%4=2 then k-2 else k-4)-2*(d₁+2*dy)-2*ρ) (2*Cp60.height A) at step
    rw[←fdeg] at step
    rw[sub_add_cancel]
    exact step) (fun g=>Cp60.uAzp B (cp.same.mp g)) (Cp60.uCNg A bn) tr eqd loss.symm od
 refine uBgj t l D.n3 z D.n0 D.n1 a h k e ε φ ρ d₁ dy dz d₂ dp fo
  (NativeAlphaData.bound4 D s) pole (ucu.nativeExceptional D) (by positivity) (by unfold z;positivity) (zCap.trans aCap) zCap azParity78 qcap (by positivity) (by positivity)
  (by positivity) (by simp[l]) (by unfold dz;positivity) (by unfold dy;positivity)
  aCap hCap (le_max_left _ _)
  (pairParity631 s bn t a h ε rfl rfl rfl rfl aCap hCap)
  kcap kcap654 (det656cap s bn p q r kN p2 q2 r2 t a h k ε φ rfl rfl rfl rfl rfl qdeg kcap) kParity78 eParity78 phiCap fdeg poleBudget degreeBudget (upperAlphaY78 A B od) comp (by have hr:=rev644 s q r qn uN qdeg (uAGm s r r2);change ε≤0∨2*φ+2*ε-2≤φ+t-4∨2*φ+2*ε-2≤e at hr;clear * - hr;omega) polar.1 polar.2.1 polar.2.2 rfl
  (A.uBFg bn qn Rn p2 q2 width) Rlo' extra den ru u1B a4 eft qat h26 rear77 uADBB upper249 tight249 paired145002 cap249 pl77x0 pl77x7 pl77x8 pl77x9 pl77x10 pl77x11 pl77x12 pl77x13 pl77x19 pl77x25 pl77x52 pl77x59 pl77x60 pl77x61 pl77x68 pl77x74 pl77x75 pl77x80 pl77x99 pl77x170 pl77x195 pl77x197 pl77x198 pl77x199 pl77x200 pl77x207 pl77x218 pl77x249 pl77x331 pcH182 pcH205 eighthPrice eighthEF nqFourPrice nqNonflatPrice haRootPrice pcH212 ?_
 by_cases Pzero:A.P=0
 ·left
  have inf:=A.uDKg B Pzero Φn bn qn r p2 q2 r2 width norm
  change -2*spatialDegree (A.secondPhi B)=2*(524288+d₁+dy)-e at inf
  refine ⟨zero660 s bn p q r qn kN r2 A Pzero t h k ε φ rfl rfl rfl rfl qdeg kcap,A.uDcq B bn Pzero,(A.uAld B Pzero Φn).2.2.2,by linarith only[inf,poleLower],?_,?_,(total.2 Pzero).2.1,?_⟩
  ·have f: -3*spatialDegree (ud5 s q r)+18*pole+
     max (4*(D.n1:ℤ)) ((D.n1:ℤ)+3*z)≤18*k+4*a+6*d₂+60*l-72*(D.n3:ℤ):=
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
   | eighth52=> exact Or.inl (Or.inl (Or.inl (Or.inr ⟨newCost,add45,row,aux40,add43,fresh⟩)))
   | fourth=>
    left;left;left;left
    refine ⟨newCost,?_⟩
    have lo:4*(((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T)/2+7) ≤
      NativeAlphaData.bound4 D s+4*ρ-4194304+28:=by
     unfold ρ
     clear * - ts
     omega
    change 0≤10*(k-4*(D.n3:ℤ))-2*(-spatialDegree (ud5 s q r))-7*pole+3*a+
     5*d₂-3*d₁-2*z+33*l-4*(D.n1:ℤ)+2*dy+(((NativeAlphaData.bound4 D s-2097152)/2+
     2*spatialDegree T)/2+7)+ρ+2*(D.n3:ℤ) at row
    change 0≤8*(k-4*(D.n3:ℤ))-(-spatialDegree (ud5 s q r))-4*pole+4*a+4*d₂-3*d₁-2*z+26*l-8*(D.n1:ℤ)+2*dy+2*ρ+2*(((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T)/2+7) at fresh
    exact ⟨add45,by linarith only[row,lo],aux40,add43,by linarith only[fresh,lo]⟩
   | root41=> exact Or.inl (Or.inl (Or.inr (Or.inl ⟨newCost,row,aux40,add45,add43,fresh⟩)))
   | tilt41=>
    left;left
    have lo:8*(((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T)/4) ≤
      NativeAlphaData.bound4 D s+4*ρ-4194304:=by
     unfold ρ
     clear * - ts
     omega
    refine Or.inr (Or.inr ⟨newCost,row,?_,?_,?_,fresh⟩)
    ·exact aux40
    ·change 0≤4*(k-4*(D.n3:ℤ))-2*(-spatialDegree (ud5 s q r))+a-z+14*l+dy+
      2*(((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T)/4) at add43
     linarith only[add43,lo]
    ·change 0≤10*(k-4*(D.n3:ℤ))-3*(-spatialDegree (ud5 s q r))+6*a+2*d₂-4*z+36*l-13*(D.n1:ℤ)+5*dy+
      8*(((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T)/4)+4*ρ at add45
     linarith only[add45,lo]
   | even=>
    left;right
    refine ⟨newCost,?_⟩
    have lo:8*(((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T)/4) ≤
      NativeAlphaData.bound4 D s+4*ρ-4194304:=by
     unfold ρ
     clear * - ts
     omega
    change 0≤9*(k-4*(D.n3:ℤ))-(-spatialDegree (ud5 s q r))-2*pole+3*a+3*d₂-2*d₁-z+33*l-5*(D.n1:ℤ)+dy+
     8*(((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T)/4) at aux40
    change 0≤6*(k-4*(D.n3:ℤ))-pole+2*a+23*l-5*(D.n1:ℤ)+
     7*(((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T)/4)+((ucu.nativeExceptional D:ℤ)+D.n3) at row
    change 0≤6*(k-4*(D.n3:ℤ))-3*pole+2*a+d₂+22*l-4*(D.n1:ℤ)+
     5*(((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T)/4) at add45
    change 0≤27*(k-4*(D.n3:ℤ))-(-spatialDegree (ud5 s q r))-6*pole+9*a+6*d₂-3*d₁-5*z+86*l+28*(((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T)/4) at fresh
    exact ⟨add43,by linarith only[aux40,lo],by linarith only[row,lo],by linarith only[add45,lo],by linarith only[fresh,lo]⟩
   | product=>
    right;left
    refine ⟨newCost,?_⟩
    change 0≤6*(k-4*(D.n3:ℤ))+3*a-z+20*l-2*(D.n1:ℤ)+
     4*(((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T)/2) at row
    have lo:4*(((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T)/2) ≤
      NativeAlphaData.bound4 D s+4*ρ-4194304:=by
     unfold ρ
     clear * - ts
     omega
    change 0≤12*(k-4*(D.n3:ℤ))-(-spatialDegree (ud5 s q r))-6*pole+4*a-d₁-z+40*l-3*(D.n1:ℤ)+
     4*(((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T)/2) at aux40
    change 0≤6*(k-4*(D.n3:ℤ))+4*a+2*d₂-4*z+22*l-2*(D.n1:ℤ)+
     4*(((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T)/2) at add43
    change 0≤9*(k-4*(D.n3:ℤ))-4*pole+3*a+d₂-z+30*l-2*(D.n1:ℤ)+
     4*(((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T)/2) at add45
    change 0≤6*(k-4*(D.n3:ℤ))+2*a-z+20*l-(D.n1:ℤ)+3*(D.n3:ℤ)+
     4*(((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T)/2) at fresh
    exact ⟨by linarith only[row,lo],by linarith only[aux40,lo],by linarith only[add43,lo],by linarith only[add45,lo],by linarith only[fresh,lo]⟩
   | quotient=>
    refine Or.inr (Or.inr (Or.inl ⟨newCost,row,aux40,?_⟩))
    cases aux
    ·exact Or.inl fresh
    right
    have lo:8*(((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T)/4) ≤
      NativeAlphaData.bound4 D s+4*ρ-4194304:=by
     unfold ρ
     clear * - ts
     omega
    simp only[ucs.uey,ite_true,ucs.uAWv,ucs.Route.cap] at fresh
    linarith only[fresh,lo]
   | logarithm=> exact Or.inr (Or.inr (Or.inr ⟨newCost,row⟩))
 ·right
  have degP:2*dp+d₁+1≤ a+h:=by
   have hb:=A.uAeb bn Pzero
   unfold a h dp d₁
   linarith only[hb]
  have cross38:=A.uBjT B bn Pzero
  have odd:d₂≤fo:=by
   change fo=d₂+2*(B.den.natDegree:ℤ) at od
   omega
  refine ⟨degP,?_,odd,?_,cross38,A.uAec bn qn Pzero Rn p2 q2 width On,?_,?_⟩
  ·have f: -2*spatialDegree (ud5 s q r)+2*pole ≤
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
