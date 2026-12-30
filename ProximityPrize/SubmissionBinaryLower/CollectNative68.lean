import ProximityPrize.SubmissionBinaryLower.Projection68
import ProximityPrize.SubmissionBinaryLower.NativeCompanionFinite6432
import ProximityPrize.SubmissionBinaryLower.NativeCompanionFinite6435
import ProximityPrize.SubmissionBinaryLower.PackOfFourthVAB47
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
theorem SKS {F:Type} (c:Tag) (set:Finset F) (k l s a d o z i b yy P R H T v w:F->ℤ):
    (∑ x∈set,ufS c (k x) (l x) (s x) (a x) (d x) (o x) (z x) (i x) (b x) (yy x) (P x) (R x) (H x) (T x) (v x) (w x))=
    ufS c (∑ x∈set,k x) (∑ x∈set,l x) (∑ x∈set,s x) (∑ x∈set,a x) (∑ x∈set,d x) (∑ x∈set,o x) (∑ x∈set,z x)
     (∑ x∈set,i x) (∑ x∈set,b x) (∑ x∈set,yy x) (∑ x∈set,P x) (∑ x∈set,R x) (∑ x∈set,H x) (∑ x∈set,T x)
     (∑ x∈set,v x) (∑ x∈set,w x):=by
  cases c<;>simp only[ufS,ABY,Finset.sum_add_distrib,Finset.sum_sub_distrib,<-Finset.mul_sum]
theorem SKR (c:Tag) (k l s a d o z i b yy P R H T v w j ALt W₀:ℤ)
    (r:0<=ufS c k l s a d o z i b yy P R H T v w) (ij:i<=j) (vv:v<=ALt) (ww:w<=W₀):
    0<=ufS c k l s a d o z j b yy P R H T ALt W₀:=by
  cases c<;>simp only[ufS,ABY] at*<;>omega
private abbrev K2 (t:Tag) (fl active flat pure ABP even deeper top:Bool) (PI:ARr)
    (k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ) (Q:Prop):Prop:=
  (0<=ABY t k l s a d j z p b y P R v T ((Tag.kM t).Kw ((B-2097152)/2+2*T) m R) (BEt t (Tag.limit t B D m) (a+2*R-(k+4*v)/2) (m+R-D))) ->
  (0<=ue7 t k l s a d j z p b y P R v T ((Tag.kM t).Kw ((B-2097152)/2+2*T) m R) (Tag.limit t B D m)) ->
  (0<=ufS t k l s a d j z p b y P R v T ((Tag.kM t).Kw ((B-2097152)/2+2*T) m R) (Tag.limit t B D m)) ->
  (0<=ufP t fl k l s a d j z p b y P R v T V (Tag.limit t B D m) (AvC t fl B D)) ->
  (0<=ufT t fl active k l s a d j z p b y P R v T V (Tag.limit t B D m) (AvC t fl B D) E) ->
  (0<=ufK t fl active k l s a d j z p b y P R v T V (Tag.limit t B D m) (AvC t fl B D) E) ->
  (0<=ufb t fl active k l s a d j z p b y P R v T V (Tag.limit t B D m) (AvC t fl B D) E) ->
  (0<=ufp t fl active k l s a d j z p b y P R v T V (Tag.limit t B D m) (AvC t fl B D) E) ->
  (0<=ufH t fl flat k l s a d j z p b y P R v T V (Tag.limit t B D m) (AvC t fl B D) ((B-2097152-4*T)/4)) ->
  (0<=ufQ t fl flat pure k l s a d j z p b y P R v T V (Tag.limit t B D m) (AvC t fl B D) ((B-2097152-4*T)/4)) ->
  (0<=ufi t fl flat pure ABP even k l s a d j z p b y P R v T V (Tag.limit t B D m) (AvC t fl B D) ((B-2097152-4*T)/4) E (2*u)) ->
  (0<=ufL t fl flat pure ABP even k l s a d j z p b y P R v T V (Tag.limit t B D m) (AvC t fl B D) ((B-2097152-4*T)/4) E (2*u)) ->
  (∀ alt,0<=ufY t fl active flat pure ABP even alt deeper top PI k l s a d j z p b y P R v T V (Tag.limit t B D m) (AvC t fl B D) ((B-2097152-4*T)/4) E (2*u)) ->
  (∀ n,Ae4 n t fl active flat pure ABP even deeper top PI->0<=ufq n k l s a d j z p b y P R v T V (Tag.limit t B D m) (AvC t fl B D) ((B-2097152-4*T)/4) E (u+bd)) ->
  (0<=ufh t fl active k l s a d j z p b y P R v T V (Tag.limit t B D m) (AvC t fl B D) E) ->
  (V<=(Tag.kM t).Kw ((B-2097152)/2+2*T) m R) ->
  (t=.pb->2*V<=4*T+max (k+4*v-2*o-2*R) (2*m)) ->
  (Tag.zero t=true→m=u-y) ->(4*(m+y)<=a+h-2*j) ->(R=T+524288) ->(2*D=e-2*o) ->(l=1048576+o-e) ->(fo=d+2*bd) ->Q
set_option maxHeartbeats 3200000
theorem SAj {active flat pure ABP even deeper top:Bool} {PI:ARr} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ}:K2 .four true active flat pure ABP even deeper top PI k l s a d j z p b y R v B u e o h P T m D E V fo bd ((0<=-8388580+36*p+(-4)*o+B+(-48)*v+12*(k+4*v)+4*e/\ 0<=-4194276+92*p+18*R+(-4)*j+8*d+B+(-12)*v+(-14)*s+(-30)*z+(-54)*b+14*a+20*(k+4*v)/\ 0<=-25165740+156*p+(-12)*o+4*j+8*d+3*B+(-72)*v+(-4)*s+4*z+(-68)*b+36*(k+4*v)+12*e/\ 0<=-1048576+5*p+(-1)*o+(-1)*d+(-5)*v+s+(-2)*z+(-1)*b+(k+4*v)+e/\ (0<=40*p+(-44)*v+(-6)*z+2*a+12*(k+4*v)+4*e+(-4)*o+1*B+ -8388580\/0<=20*p+(-22)*v+(-3)*z+1*a+6*(k+4*v)+1*e+1*B+ -4194276)/\ 0<=(k+4*v)+(-3)*v+(-1)*s+a+(-2)*z+5*p+(-4)*b+R/\ 0<=2*a+3*j+10*(k+4*v)-6*(1048576+o-e)-12*d+48*p-43*v-18*z) \/(0<=-4194276+92*p+18*R+(-4)*j+8*d+B+(-12)*v+(-14)*s+(-30)*z+(-54)*b+14*a+20*(k+4*v)/\ 0<=-4194276+18*p+B+(-24)*v+6*(k+4*v)+e/\ 0<=-100662484+624*p+20*o+16*j+32*d+29*B+(-288)*v+(-16)*s+16*z+(-272)*b+144*(k+4*v)+14*e/\ 0<=-16777188+80*p+(-12)*o+(-16)*d+B+(-80)*v+16*s+(-32)*z+(-16)*b+16*(k+4*v)+14*e/\ (0<=40*p+(-44)*v+(-6)*z+2*a+12*(k+4*v)+4*e+(-4)*o+1*B+ -8388580\/0<=20*p+(-22)*v+(-3)*z+1*a+6*(k+4*v)+1*e+1*B+ -4194276)/\ 0<=(k+4*v)+(-3)*v+(-1)*s+a+(-2)*z+5*p+(-4)*b+R/\ 0<=2*a+3*j+10*(k+4*v)-6*(1048576+o-e)-12*d+48*p-43*v-18*z)):=by
 intro first snd Adh AB3 bonus64 Ab1 bonus66 bonus66b bonus67 AgY bonus69 ufk uc2 Yw bonus67b vc AA0 zero Kw tr de XC den
 have FD6:=Yw .FD6 .FD6
 have BK8:=Yw .fourth0_0 .fourth0_0
 have low:=uc2 false
 have high:=uc2 true
 have c75:=Yw .c75f1 .c75f1
 clear uc2 Yw
 simp only[BEt,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,AvC,
  ite_false,ite_true,Tag.zero,Tag.kM,Tag.limit,ufS,ue7,ABY,ufq,AML.Kw,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at*
 omega
theorem SAk {active flat pure ABP even deeper top:Bool} {PI:ARr} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ}:K2 .four false active flat pure ABP even deeper top PI k l s a d j z p b y R v B u e o h P T m D E V fo bd ((0<=-12582828+76*p+12*R+(-8)*j+24*d+3*B+(-88)*v+(-12)*s+4*z+(-8)*b+12*a+24*(k+4*v)/\ 0<=-4194276+28*p+4*R+4*d+B+(-32)*v+(-4)*s+(-4)*z+4*a+8*(k+4*v)/\ 0<=6*p+(-2)*v+(-3)*z+(-4)*b+1*a+1*(k+4*v)+1*R+(-1)*s/\ 0<=36*p+(-28)*v+(-12)*z+4*a+8*(k+4*v)+2*e+(-2)*o+4*R+2*j+(-4)*d+B+-6291428)):=by
 intro first snd Adh AB3 bonus64 Ab1 bonus66 bonus66b bonus67 AgY bonus69 ufk uc2 Yw bonus67b vc AA0 zero Kw tr de XC den
 have FD7:=Yw .FD7 .FD7
 have BK8:=Yw .fourth2_0 .fourth2_0
 have low:=uc2 false
 have high:=uc2 true
 clear uc2 Yw
 simp only[BEt,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,AvC,
  ite_false,ite_true,Tag.zero,Tag.kM,Tag.limit,ufS,ue7,ABY,ufq,AML.Kw,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at*
 omega
theorem SAe {flag flat pure ABP even deeper top:Bool} {PI:ARr} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ}:K2 .eight flag false flat pure ABP even deeper top PI k l s a d j z p b y R v B u e o h P T m D E V fo bd ((0<=-3145728+59*p+(-3)*o+2*R+(-5)*j+10*d+(-61)*v+(-16)*s+(-6)*z+(-16)*b+5*a+17*(k+4*v)+3*e/\ 0<=40*p+8*j+(-12)*d+108*v+(-12)*s+(-12)*z+2*a+9*(k+4*v)/\ 0<=-2097152+30*p+(-2)*o+2*R+(-3)*j+4*d+(-28)*v+(-6)*s+(-4)*z+(-16)*b+3*a+8*(k+4*v)+2*e/\ 0<=29*p+2*R+j+(-30)*v+(-10)*s+(-4)*z+(-15)*b+3*a+8*(k+4*v)/\ HRv k l s a d j z p b R v/\ 0<=-1048576+8*(k+4*v)+(-8)*v+(-1)*o+e+(-8)*s+3*a+9*d+(-4)*j+(-5)*z+31*p+(-17)*b+2*R/\ 0<=a+5*z+(-6)*E+34*p+(-32)*v+(-6)*z+2*a+9*(k+4*v)+2*e+(-2)*o+(-8)*s+-2097152+34*p+(-32)*v+(-6)*z+2*a+9*(k+4*v)+2*e+(-2)*o+(-8)*s+-2097152/\ 0<=34*p+(-32)*v+(-6)*z+2*a+9*(k+4*v)+2*e+(-2)*o+(-8)*s+-2097152/\ 0<=3*a+11*(k+4*v)-14*s-9*j+22*d+R+36*p-8*b-7*E-2*z)):=by
 intro first snd Adh AB3 bonus64 Ab1 bonus66 bonus66b bonus67 AgY bonus69 ufk uc2 Yw bonus67b vc AA0 zero Kw tr de XC den
 have DzY:=Yw .DzY .DzY
 have EGy:=Yw .EGy .EGy
 have EV2:=Yw .EV2 .EV2
 have BK8:=Yw .eighth520_0 .eighth520_0
 have EHs:=Yw .eighth520_1 .eighth520_1
 have EVj:=Yw .EVj .EVj
 have low:=uc2 false
 have high:=uc2 true
 clear uc2 Yw
 simp only[BEt,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,AvC,
  ite_false,ite_true,Tag.zero,Tag.kM,Tag.limit,ufS,ue7,ABY,ufq,AML.Kw,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at*
 unfold HRv
 exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩
theorem SAf {flat pure ABP even deeper top:Bool} {PI:ARr} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ}:K2 .eight false true flat pure ABP even deeper top PI k l s a d j z p b y R v B u e o h P T m D E V fo bd ((0<=-3145728+59*p+(-3)*o+2*R+(-5)*j+10*d+(-61)*v+(-16)*s+(-6)*z+(-16)*b+5*a+17*(k+4*v)+3*e/\ 0<=-1048576+31*p+(-1)*o+2*R+(-4)*j+9*d+(-8)*v+(-8)*s+(-5)*z+(-17)*b+3*a+8*(k+4*v)+e/\ 0<=-1048562+4*p+(-1)*o+(-1)*R+2*j+2*y+2*u+(-2)*d+(-4)*v+(-1)*z+(-2)*b+(k+4*v)+e/\ 0<=2*k-2*l+s-a+d-z+8*p+y+u-R+7/\ 0<=20*p+(-20)*v+(-4)*z+(-8)*b+5*(k+4*v)+4*e+(-4)*o+(-2)*R+j+4*y+3*u+-4194283)):=by
 intro first snd Adh AB3 bonus64 Ab1 bonus66 bonus66b bonus67 AgY bonus69 ufk uc2 Yw bonus67b vc AA0 zero Kw tr de XC den
 have FD9:=Yw .FD9 .FD9
 have BK8:=Yw .eighth521_0 .eighth521_0
 have low:=uc2 false
 have high:=uc2 true
 clear uc2 Yw
 simp only[BEt,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,AvC,
  ite_false,ite_true,Tag.zero,Tag.kM,Tag.limit,ufS,ue7,ABY,ufq,AML.Kw,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at*
 exact ⟨by omega,by omega,by omega,by omega⟩
theorem SAg {flat pure ABP even deeper top:Bool} {PI:ARr} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ}:K2 .eight true true flat pure ABP even deeper top PI k l s a d j z p b y R v B u e o h P T m D E V fo bd ((0<=-1048576+31*p+(-1)*o+2*R+(-4)*j+9*d+(-8)*v+(-8)*s+(-5)*z+(-17)*b+3*a+8*(k+4*v)+e/\ 0<=-1048576+23*p+(-1)*o+R+(-1)*j+3*d+(-27)*v+(-7)*s+(-1)*z+(-8)*b+2*a+7*(k+4*v)+e/\ 0<=-2097152+17*p+(-2)*o+R+(-3)*d+(-15)*v+(-1)*s+(-5)*z+(-8)*b+2*a+4*(k+4*v)+2*e/\ 0<=-1048569+5*p+(-1)*o+(-1)*R+2*j+y+u+(-4)*d+(-8)*v+(-1)*s+z+2*(k+4*v)+e/\ 0<=7*k-5*l+s+2*a+3*d-5*j-4*z+26*p-8*b+R+4*v/\ 0<=-1048569+2*(k+4*v)+(-8)*v+(-1)*o+e+(-1)*s+d+6*p+y+(-1)*R+u/\ 0<=-3145728+17*(k+4*v)+(-61)*v+(-3)*o+3*e+(-16)*s+5*a+10*d+(-5)*j+(-6)*z+59*p+(-16)*b+2*R/\ 0<=81*p+(-64)*v+(-23)*z+5*a+19*(k+4*v)+4*e+(-4)*o+(-17)*s+-4194304/\ 0<=2*a-3*j+4*d+4*(k+4*v)-2*(1048576+o-e)+R+9*p-5*b-14*E+5*z)):=by
 intro first snd Adh AB3 bonus64 Ab1 bonus66 bonus66b bonus67 AgY bonus69 ufk uc2 Yw bonus67b vc AA0 zero Kw tr de XC den
 have L9:=Yw .price78Eight .price78Eight
 have FEA:=Yw .FEA .FEA
 have BK8:=Yw .eighth522_0 .eighth522_0
 have low:=uc2 false
 have high:=uc2 true
 clear uc2 Yw
 simp only[BEt,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,AvC,
  ite_false,ite_true,Tag.zero,Tag.kM,Tag.limit,ufS,ue7,ABY,ufq,AML.Kw,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at*
 exact ⟨by omega,by omega,by omega,by omega,by omega⟩
theorem SBF {active flat pure ABP even deeper top:Bool} {PI:ARr} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ}:K2 .ha true active flat pure ABP even deeper top PI k l s a d j z p b y R v B u e o h P T m D E V fo bd ((0<=-29360017+148*p+(-28)*o+(-8)*R+(-20)*j+37*y+37*u+40*d+(-168)*v+(-20)*s+(-8)*z+20*a+46*(k+4*v)+28*e/\ 0<=-2097152+10*p+(-2)*o+(-8)*v+(-1)*z+(-1)*b+a+2*(k+4*v)+2*e/\ 0<=-1048573+5*p+(-1)*o+(-1)*j+y+u+2*d+(-4)*v+(-1)*z+(-1)*b+a+(k+4*v)+e/\ 0<=3*k-2*l+7*d-4*j+5*z+13*p-8*b+2*y-R+2*v+(u-y+3)/\ 0<=26*p+(-18)*v+7*z+(-14)*b+a+6*(k+4*v)+4*e+(-4)*o+(-10)*j+16*d+-4194304)):=by
 intro first snd Adh AB3 bonus64 Ab1 bonus66 bonus66b bonus67 AgY bonus69 ufk uc2 Yw bonus67b vc AA0 zero Kw tr de XC den
 have FEL:=Yw .FEL .FEL
 have BK8:=Yw .root410_0 .root410_0
 have LC:=Yw .rootHa76 .rootHa76
 have low:=uc2 false
 have high:=uc2 true
 clear uc2 Yw
 simp only[BEt,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,AvC,
  ite_false,ite_true,Tag.zero,Tag.kM,Tag.limit,ufS,ue7,ABY,ufq,AML.Kw,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at*
 omega
theorem SBG {active flat pure ABP even deeper top:Bool} {PI:ARr} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ}:K2 .ha false active flat pure ABP even deeper top PI k l s a d j z p b y R v B u e o h P T m D E V fo bd ((0<=-1572858+8*p+(-1)*o+R+2*y+2*u+(-8)*v+z+(-1)*b+2*(k+4*v)+e/\ 0<=111+100*p+4*j+37*y+37*u+42*d+(-100)*v+(-50)*s+(-23)*z+23*a+25*(k+4*v)/\ 0<=-1048576+7*p+(-1)*o+(-1)*R+(-6)*v+(-1)*s+z+(-2)*b+2*(k+4*v)+e/\ 0<=10*p+(-12)*v+1*a+3*(k+4*v)+1*e+(-1)*o+2*y+2*u+2*d+(-3)*s+ -1048570/\ 0<=23*p+(-16)*v+5*z+(-12)*b+5*(k+4*v)+e+(-1)*o+(-2)*R+y+u+4*d+(-6)*s+-1048573/\ 0<=49*p-46*v-11*z-2*b+6*a+12*(k+4*v)+R+7*j+11*y+11*u-d-17*s-1048543/\ 0<=2*a+5*(k+4*v)-5*(1048576+o-e)+s-4*j+6*d+8*y-R+21*p-6*b-15*v+z+4*(u-y+3))):=by
 intro first snd Adh AB3 bonus64 Ab1 bonus66 bonus66b bonus67 AgY bonus69 ufk uc2 Yw bonus67b vc AA0 zero Kw tr de XC den
 have FKC:=Yw .FKC .FKC
 have FEM:=Yw .FEM .FEM
 have BK8:=Yw .root411_0 .root411_0
 have low:=uc2 false
 have high:=uc2 true
 clear uc2 Yw
 simp only[BEt,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,AvC,
  ite_false,ite_true,Tag.zero,Tag.kM,Tag.limit,ufS,ue7,ABY,ufq,AML.Kw,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at*
 omega
theorem SAL {flag active flat pure ABP even deeper top:Bool} {PI:ARr} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ}:K2 .hb flag active flat pure ABP even deeper top PI k l s a d j z p b y R v B u e o h P T m D E V fo bd ((0<=-1048573+8*p+(-1)*o+(-1)*j+y+u+2*d+(-7)*v+(-1)*s+(-2)*z+(-3)*b+a+2*(k+4*v)+e/\ 0<=-1048567+12*p+(-1)*o+(-2)*R+2*j+4*y+3*u+2*d+(-3)*v+(-2)*s+(-5)*b+(-1)*a+2*(k+4*v)+e/\ 0<=2*k-l-s+a+2*d-j-z+7*p-3*b+2*y+(u-y+3)/\ 0<=a+3*j-2*d+4*(k+4*v)-(1048576+o-e)-4*s+6*y+17*p-9*b-4*z+3*(u-y+3))):=by
 intro first snd Adh AB3 bonus64 Ab1 bonus66 bonus66b bonus67 AgY bonus69 ufk uc2 Yw bonus67b vc AA0 zero Kw tr de XC den
 have FKD:=Yw .FKD .FKD
 have low:=uc2 false
 have high:=uc2 true
 clear uc2 Yw
 simp only[BEt,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,AvC,
  ite_false,ite_true,Tag.zero,Tag.kM,Tag.limit,ufS,ue7,ABY,ufq,AML.Kw,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at*
 omega
theorem SAM {flag active flat pure ABP even deeper top:Bool} {PI:ARr} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ}:K2 .Aap flag active flat pure ABP even deeper top PI k l s a d j z p b y R v B u e o h P T m D E V fo bd ((0<=-1048576+7*p+(-1)*o+2*d+(-4)*v+(-4)*z+2*a+(k+4*v)+e/\ 0<=-2097152+10*p+(-2)*o+(-8)*v+(-1)*z+(-2)*b+a+2*(k+4*v)+2*e/\ 0<=12*p+(-12)*v+(-6)*z+4*a+3*(k+4*v)+2*e+(-2)*o+(-6)*j+12*d+ -2097152)):=by
 intro first snd Adh AB3 bonus64 Ab1 bonus66 bonus66b bonus67 AgY bonus69 ufk uc2 Yw bonus67b vc AA0 zero Kw tr de XC den
 have low:=uc2 false
 have high:=uc2 true
 clear uc2 Yw
 simp only[BEt,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,AvC,
  ite_false,ite_true,Tag.zero,Tag.kM,Tag.limit,ufS,ue7,ABY,ufq,AML.Kw,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at*
 omega
theorem SAh {flag active flat pure ABP even deeper top:Bool} {PI:ARr} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ}:K2 .ea flag active flat pure ABP even deeper top PI k l s a d j z p b y R v B u e o h P T m D E V fo bd ((0<=-12582912+48*p+(-4)*R+8*j+(-8)*y+8*u+(-16)*d+3*B+(-48)*v+16*(k+4*v)+4*e/\ 0<=-12582912+64*p+(-4)*R+(-8)*j+(-8)*y+8*u+16*d+3*B+(-40)*v+(-8)*z+(-16)*b+8*a+16*(k+4*v)+4*e/\ 0<=224*p+(-168)*v+(-56)*z+16*a+56*(k+4*v)+8*e+(-8)*o+28*R+32*j+(-72)*d+7*B+-37748736/\ 0<=8*(a+3*(k+4*v)-s+10*p-3*v-z)+3*(B+4*R-4194304))):=by
 intro first snd Adh AB3 bonus64 Ab1 bonus66 bonus66b bonus67 AgY bonus69 ufk uc2 Yw bonus67b vc AA0 zero Kw tr de XC den
 have FJ0:=Yw .FJ0 .FJ0
 have FEB:=Yw .FEB .FEB
 have low:=uc2 false
 have high:=uc2 true
 clear uc2 Yw
 simp only[BEt,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,AvC,
  ite_false,ite_true,Tag.zero,Tag.kM,Tag.limit,ufS,ue7,ABY,ufq,AML.Kw,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at*
 omega
theorem SAi {flag active flat pure ABP even deeper top:Bool} {PI:ARr} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ}:K2 .eb flag active flat pure ABP even deeper top PI k l s a d j z p b y R v B u e o h P T m D E V fo bd ((0<=-4194304+28*p+4*R+4*y+4*d+B+(-32)*v+(-4)*s+(-4)*z+4*a+8*(k+4*v)/\ 0<=-4194304+24*p+4*R+B+(-32)*v+(-4)*s+4*a+8*(k+4*v))):=by
 intro first snd Adh AB3 bonus64 Ab1 bonus66 bonus66b bonus67 AgY bonus69 ufk uc2 Yw bonus67b vc AA0 zero Kw tr de XC den
 have BK8:=Yw .even1_0 .even1_0
 have low:=uc2 false
 have high:=uc2 true
 clear uc2 Yw
 simp only[BEt,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,AvC,
  ite_false,ite_true,Tag.zero,Tag.kM,Tag.limit,ufS,ue7,ABY,ufq,AML.Kw,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at*
 omega
theorem SA9 {active flat pure ABP even deeper top:Bool} {PI:ARr} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ}:K2 .pa false active flat pure ABP even deeper top PI k l s a d j z p b y R v B u e o h P T m D E V fo bd ((0<=-18874368+96*p+24*R+12*j+(-8)*d+3*B+(-96)*v+(-4)*z+(-16)*b+8*a+24*(k+4*v)/\ 0<=-20971520+92*p+20*R+2*j+5*B+(-48)*v+6*s+(-26)*b+12*a+22*(k+4*v)/\ 0<=4*p+(-4)*v+(-1)*s+(-2)*z+a+(k+4*v)/\ 0<=28*p+(-32)*v+(-4)*z+4*a+8*(k+4*v)+4*R+1*B+(-4)*s+ -4194304)):=by
 intro first snd Adh AB3 bonus64 Ab1 bonus66 bonus66b bonus67 AgY bonus69 ufk uc2 Yw bonus67b vc AA0 zero Kw tr de XC den
 have BK8:=Yw .product0_0 .product0_0
 have low:=uc2 false
 have high:=uc2 true
 have c75:=Yw .c75gW .c75gW
 clear uc2 Yw
 simp only[BEt,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,AvC,
  ite_false,ite_true,Tag.zero,Tag.kM,Tag.limit,ufS,ue7,ABY,ufq,AML.Kw,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at*
 omega
theorem SBA {active flat pure ABP even deeper top:Bool} {PI:ARr} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ}:K2 .pa true active flat pure ABP even deeper top PI k l s a d j z p b y R v B u e o h P T m D E V fo bd ((0<=-6291456+28*p+(-2)*o+2*j+(-2)*d+B+(-18)*v+(-2)*z+(-4)*b+2*a+8*(k+4*v)+2*e/\ 0<=-18874368+96*p-96*v-4*z-16*b+8*a+24*(k+4*v)+24*R+12*j-8*d+3*B) \/(0<=-3145728+14*p+o+j+(-1)*d+B+(-9)*v+(-1)*z+(-2)*b+a+4*(k+4*v)/\ 0<=96*p+(-96)*v+(-4)*z+(-16)*b+8*a+24*(k+4*v)+24*R+12*j+(-8)*d+3*B+ -18874368)):=by
 intro first snd Adh AB3 bonus64 Ab1 bonus66 bonus66b bonus67 AgY bonus69 ufk uc2 Yw bonus67b vc AA0 zero Kw tr de XC den
 have low:=uc2 false
 have high:=uc2 true
 clear uc2 Yw
 simp only[BEt,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,AvC,
  ite_false,ite_true,Tag.zero,Tag.kM,Tag.limit,ufS,ue7,ABY,ufq,AML.Kw,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at*
 omega
theorem SBB {flag active flat pure ABP even deeper top:Bool} {PI:ARr} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ}:K2 .pb flag active flat pure ABP even deeper top PI k l s a d j z p b y R v B u e o h P T m D E V fo bd ((0<=-2097152+8*p+4*j+B+(-8)*v+2*(k+4*v)/\ 0<=-29360128+142*p+56*j+14*y+(-70)*d+14*B+(-77)*v+(-42)*z+(-2)*b+14*a+28*(k+4*v)/\ 0<=-524288+2*p+(-1)*o+j+(-2)*v+(k+4*v)/\ 0<=-2097152+8*p+4*j+2*y+(-2)*d+B+(-8)*v+2*z+(-2)*b+2*(k+4*v)/\ 0<=-2097152+8*p-8*v+2*(k+4*v)+4*j+2*y-2*d+1*B/\ 0<=-7864320+11*(k+4*v)+(-42)*v+3*a+2*d+j+(-2)*z+51*p+(-15)*b+7*R+2*B/\ 0<=18*p+(-20)*v+(-2)*b+a+5*(k+4*v)+3*R+j+2*y+B+-3670016/\ 0<=-4194304+16*p+(-16)*v+4*(k+4*v)+8*j+4*y+(-4)*d+2*B∧(0≤8*(k+4*v)+2*j+24*p+B-6291456-2*o+2*e∨0≤8*(k+4*v)+2*j+24*p+2*B-6291456+2*o)) \/(0<=-2097152+8*p+4*j+B+(-8)*v+2*(k+4*v)/\ 0<=-29360128+142*p+56*j+14*y+(-70)*d+14*B+(-77)*v+(-42)*z+(-2)*b+14*a+28*(k+4*v)/\ 0<=-7864320+51*p+7*R+j+2*d+2*B+(-42)*v+(-2)*z+(-15)*b+3*a+11*(k+4*v)/\ 0<=-7340032+74*p+14*R+10*j+(-12)*y+12*u+(-12)*d+(-55)*v+(-8)*s+(-12)*z+(-18)*b+6*a+14*(k+4*v)/\ 0<=-7864320+22*p+15*R+13*j+(-13)*y+14*u+(-12)*d+(-15)*v+4*s+2*z+(-6)*b+3*a+5*(k+4*v)/\ (0<=2*p+(-2)*v+1*(k+4*v)+(-1)*o+1*j+ -524288\/0<=4*p+(-4)*v+1*(k+4*v)+2*R+2*j+(-2)*y+2*u+ -1048576)/\ 0<=-2097152+8*p-8*v+2*z-2*b+2*(k+4*v)+4*j+2*y-2*d+B/\ 0<=-2097152+2*(k+4*v)+(-8)*v+(-2)*d+4*j+8*p+2*y+B)):=by
 intro first snd Adh AB3 bonus64 Ab1 bonus66 bonus66b bonus67 AgY bonus69 ufk uc2 Yw bonus67b vc AA0 zero Kw tr de XC den
 have BK8:=Yw .product3_0 .product3_0
 have EOS:=Yw .EOS .EOS
 have FF2:=Yw .FF2 .FF2
 have Ep4:=Yw .Ep4 .Ep4
 have low:=uc2 false
 have high:=uc2 true
 have IvK:=AA0 rfl
 clear uc2 Yw
 simp only[BEt,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,AvC,
  ite_false,ite_true,Tag.zero,Tag.kM,Tag.limit,ufS,ue7,ABY,ufq,AML.Kw,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at*
 omega
theorem SBC {flag active pure ABP even deeper top:Bool} {PI:ARr} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ}:K2 .qa flag active false pure ABP even deeper top PI k l s a d j z p b y R v B u e o h P T m D E V fo bd ((0<=-3145728+13*p+(-3)*o+(-2)*R+(-12)*v+(-1)*a+4*(k+4*v)+3*e/\ 0<=-3145727+13*p+(-3)*o+2*R+(-12)*v+a+3*(k+4*v)+3*e) \/(0<=-3145728+13*p+(-3)*o+(-2)*R+(-12)*v+(-1)*a+4*(k+4*v)+3*e/\ 0<=-3145727+13*p+(-3)*o+2*R+(-12)*v+a+3*(k+4*v)+3*e) \/(0<=-3145728+13*p+(-1)*o+(-2)*y+2*u+(-12)*v+(-1)*a+4*(k+4*v)+2*e) \/(0<=-3145728+13*p+(-1)*o+(-2)*y+2*u+(-12)*v+(-1)*a+4*(k+4*v)+2*e)):=by
 intro first snd Adh AB3 bonus64 Ab1 bonus66 bonus66b bonus67 AgY bonus69 ufk uc2 Yw bonus67b vc AA0 zero Kw tr de XC den
 have low:=uc2 false
 have high:=uc2 true
 clear uc2 Yw
 simp only[BEt,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,AvC,
  ite_false,ite_true,Tag.zero,Tag.kM,Tag.limit,ufS,ue7,ABY,ufq,AML.Kw,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at*
 omega
theorem SBD {flag active pure ABP even deeper top:Bool} {PI:ARr} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ}:K2 .qa flag active true pure ABP even deeper top PI k l s a d j z p b y R v B u e o h P T m D E V fo bd ((0<=-3145728+13*p+(-3)*o+(-2)*R+(-12)*v+(-1)*a+4*(k+4*v)+3*e/\ 0<=-3145727+13*p+(-3)*o+2*R+(-12)*v+a+3*(k+4*v)+3*e) \/(0<=-3145728+13*p+(-3)*o+(-2)*R+(-12)*v+(-1)*a+4*(k+4*v)+3*e/\ 0<=-3145727+13*p+(-3)*o+2*R+(-12)*v+a+3*(k+4*v)+3*e) \/(0<=-3145728+13*p+(-1)*o+(-2)*y+2*u+(-12)*v+(-1)*a+4*(k+4*v)+2*e) \/(0<=-3145728+13*p+(-1)*o+(-2)*y+2*u+(-12)*v+(-1)*a+4*(k+4*v)+2*e)):=by
 intro first snd Adh AB3 bonus64 Ab1 bonus66 bonus66b bonus67 AgY bonus69 ufk uc2 Yw bonus67b vc AA0 zero Kw tr de XC den
 have low:=uc2 false
 have high:=uc2 true
 clear uc2 Yw
 simp only[BEt,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,AvC,
  ite_false,ite_true,Tag.zero,Tag.kM,Tag.limit,ufS,ue7,ABY,ufq,AML.Kw,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at*
 omega
theorem SBE {flag active flat pure ABP even deeper top:Bool} {PI:ARr} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ}:K2 .qb flag active flat pure ABP even deeper top PI k l s a d j z p b y R v B u e o h P T m D E V fo bd ((0<=-1048576+23*p+(-1)*o+(-2)*R+3*j+4*y+4*u+2*d+(-10)*v+(-4)*s+(-2)*z+(-15)*b+3*(k+4*v)+e)):=by
 intro first snd Adh AB3 bonus64 Ab1 bonus66 bonus66b bonus67 AgY bonus69 ufk uc2 Yw bonus67b vc AA0 zero Kw tr de XC den
 have low:=uc2 false
 have high:=uc2 true
 clear uc2 Yw
 simp only[BEt,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,AvC,
  ite_false,ite_true,Tag.zero,Tag.kM,Tag.limit,ufS,ue7,ABY,ufq,AML.Kw,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at*
 omega
theorem SAl {flag active flat pure ABP even deeper top:Bool} {PI:ARr} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ}:K2 .lg flag active flat pure ABP even deeper top PI k l s a d j z p b y R v B u e o h P T m D E V fo bd ((0<=-1048576+5*p+(-1)*o+j+(-2)*d+(-4)*v+(-1)*z+(k+4*v)+e/\ 0<=-1048576+5*p-4*v-1*b+1*(k+4*v)+1*e-1*o)):=by
 intro first snd Adh AB3 bonus64 Ab1 bonus66 bonus66b bonus67 AgY bonus69 ufk uc2 Yw bonus67b vc AA0 zero Kw tr de XC den
 have BK8:=Yw .logarithm0_0 .logarithm0_0
 have EWI:=Yw .EWI .EWI
 have low:=uc2 false
 have high:=uc2 true
 clear uc2 Yw
 simp only[BEt,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,AvC,
  ite_false,ite_true,Tag.zero,Tag.kM,Tag.limit,ufS,ue7,ABY,ufq,AML.Kw,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at*
 omega
theorem SAm {flag active flat pure ABP even deeper top:Bool} {PI:ARr} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ}:K2 .np flag active flat pure ABP even deeper top PI k l s a d j z p b y R v B u e o h P T m D E V fo bd ((0<=-4194304+16*p+4*R+4*d+4*P+B+(-16)*v+4*(k+4*v))):=by
 intro first snd Adh AB3 bonus64 Ab1 bonus66 bonus66b bonus67 AgY bonus69 ufk uc2 Yw bonus67b vc AA0 zero Kw tr de XC den
 have low:=uc2 false
 have high:=uc2 true
 clear uc2 Yw
 simp only[BEt,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,AvC,
  ite_false,ite_true,Tag.zero,Tag.kM,Tag.limit,ufS,ue7,ABY,ufq,AML.Kw,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at*
 omega
theorem SA8 {flag active flat pure ABP even deeper top:Bool} {PI:ARr} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ}:K2 .ns flag active flat pure ABP even deeper top PI k l s a d j z p b y R v B u e o h P T m D E V fo bd ((0<=-6291456+32*p+(-6)*o+6*j+2*d+14*P+(-20)*v+(-4)*s+(-2)*z+(-4)*a+5*(k+4*v)+6*e)):=by
 intro first snd Adh AB3 bonus64 Ab1 bonus66 bonus66b bonus67 AgY bonus69 ufk uc2 Yw bonus67b vc AA0 zero Kw tr de XC den
 have low:=uc2 false
 have high:=uc2 true
 clear uc2 Yw
 simp only[BEt,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,AvC,
  ite_false,ite_true,Tag.zero,Tag.kM,Tag.limit,ufS,ue7,ABY,ufq,AML.Kw,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at*
 omega
theorem SAn {flag active pure ABP even deeper top:Bool} {PI:ARr} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ}:K2 .nq flag active false pure ABP even deeper top PI k l s a d j z p b y R v B u e o h P T m D E V fo bd ((0<=-3145728+24*p+(-3)*o+(-2)*R+2*j+(-1)*d+3*P+(-26)*v+(-6)*s+7*(k+4*v)+3*e/\ 0<=-4718592+49*p+(-4)*o+(-1)*R+4*d+4*P+(-48)*v+(-10)*s+(-1)*z+(-8)*b+a+12*(k+4*v)+4*e/\ 0<=-16777216+88*p+(-4)*o+8*R+8*j+16*P+3*B+(-32)*v+(-8)*z+(-24)*b+8*a+16*(k+4*v)+4*e/\ 0<=28*p+(-32)*v+(-2)*z+2*a+8*(k+4*v)+3*e+(-3)*o+(-2)*R+1*j+2*d+4*P+(-8)*s+2*E+ -3145728/\ 0<=-6291456+57*p-63*v-4*z-b+4*a+16*(k+4*v)+6*e-6*o-4*R+j+6*d+8*P-16*s+E/\ 0<=4*p+(-4)*v+(-1)*z+a+(k+4*v)+d+P+(-2)*s/\ 0<=-3145728+7*(k+4*v)+(-28)*v+(-3)*o+3*e+(-6)*s+a+3*d+(-1)*z+25*p+(-1)*b+3*P+(-2)*R/\ 0<=4*(2*a+2*(k+4*v)+j+4*(R-524288)+11*p-2*b-2*z+2*P)+2*(B-4*R))):=by
 intro first snd Adh AB3 bonus64 Ab1 bonus66 bonus66b bonus67 AgY bonus69 ufk uc2 Yw bonus67b vc AA0 zero Kw tr de XC den
 have FKs:=Yw .FKs .FKs
 have FD8:=Yw .FD8 .FD8
 have low:=uc2 false
 have high:=uc2 true
 clear uc2 Yw
 simp only[BEt,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,AvC,
  ite_false,ite_true,Tag.zero,Tag.kM,Tag.limit,ufS,ue7,ABY,ufq,AML.Kw,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at*
 omega
theorem SAo {flag active deeper top:Bool} {PI:ARr} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ}:K2 .nq flag active true true true false deeper top PI k l s a d j z p b y R v B u e o h P T m D E V fo bd ((0<=-6291456+24*p+(-6)*o+(-4)*R+(-1)*j+4*y+46*u+13*d+7*P+(-9)*v+(-6)*s+(-5)*z+(-2)*b+6*a+5*(k+4*v)+6*e)):=by
 intro first snd Adh AB3 bonus64 Ab1 bonus66 bonus66b bonus67 AgY bonus69 ufk uc2 Yw bonus67b vc AA0 zero Kw tr de XC den
 have low:=uc2 false
 have high:=uc2 true
 clear uc2 Yw
 simp only[BEt,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,AvC,
  ite_false,ite_true,Tag.zero,Tag.kM,Tag.limit,ufS,ue7,ABY,ufq,AML.Kw,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at*
 omega
theorem SAp {flag active:Bool} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ}:K2 .nq flag active true true true true true false .two k l s a d j z p b y R v B u e o h P T m D E V fo bd ((0<=-2097152+4*p+(-2)*o+2*j+10*u+(-7)*d+2*P+5*fo+(-2)*z+2*a+2*e/\ 0<=-5767168+12*p-4*v-2*z+2*a+1*(k+4*v)+4*e-4*o+2*R-2*j+24*u-1*d+6*P+12*fo)):=by
 intro first snd Adh AB3 bonus64 Ab1 bonus66 bonus66b bonus67 AgY bonus69 ufk uc2 Yw bonus67b vc AA0 zero Kw tr de XC den
 have BK8:=Yw .nq2_low_s2_0 .nq2_low_s2_0
 have EWJ:=Yw .EWJ .EWJ
 have low:=uc2 false
 have high:=uc2 true
 clear uc2 Yw
 simp only[BEt,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,AvC,
  ite_false,ite_true,Tag.zero,Tag.kM,Tag.limit,ufS,ue7,ABY,ufq,AML.Kw,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at*
 omega
theorem Jqv {flag active:Bool} {PI:ARr} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ} (lv:utO PI):K2 .nq flag active true true true true true false PI k l s a d j z p b y R v B u e o h P T m D E V fo bd ((0<=-5242880+49*p+(-5)*o+(-8)*R+3*j+6*d+12*P+(-50)*v+(-19)*s+(-7)*z+7*a+14*(k+4*v)+5*e/\ 0<=-20971520+144*p+(-16)*o+(-16)*R+4*j+16*d+24*P+B+(-120)*v+(-24)*s+(-12)*z+(-16)*b+12*a+32*(k+4*v)+16*e/\ 0<=18*p+(-20)*v+(-1)*z+1*a+5*(k+4*v)+1*e+(-1)*o+(-1)*j+4*d+2*P+(-6)*s+ -1048576/\ 0<=-2097152+12*p-10*v+3*(k+4*v)+1*e-1*o+1*j+1*d+3*P-2*s)):=by
 intro first snd Adh AB3 bonus64 Ab1 bonus66 bonus66b bonus67 AgY bonus69 ufk uc2 Yw bonus67b vc AA0 zero Kw tr de XC den
 have BK8:=Yw .nq2_low_g4_0 (.nq2_low_g4_0 lv)
 have DPN:=Yw .DPN (.DPN lv)
 have low:=uc2 false
 have high:=uc2 true
 have c75:=Yw .c75f8 (.c75f8 lv)
 clear uc2 Yw
 simp only[BEt,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,AvC,
  ite_false,ite_true,Tag.zero,Tag.kM,Tag.limit,ufS,ue7,ABY,ufq,AML.Kw,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at*
 omega
theorem SAq {flag active:Bool} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ}:K2 .nq flag active true true true true true true .two k l s a d j z p b y R v B u e o h P T m D E V fo bd ((0<=-5242880+49*p+(-5)*o+(-8)*R+3*j+6*d+12*P+(-50)*v+(-19)*s+(-7)*z+7*a+14*(k+4*v)+5*e/\ 0<=-524288+2*p+2*R+6*u+(-1)*d+3*fo+(-2)*z+2*a/\ 0<=46*p+(-18)*z+(-2)*b+18*a+2*R+38*u+37*d+48*P+19*fo+(-42)*s)):=by
 intro first snd Adh AB3 bonus64 Ab1 bonus66 bonus66b bonus67 AgY bonus69 ufk uc2 Yw bonus67b vc AA0 zero Kw tr de XC den
 have BK8:=Yw .nq2_tpl_s2_0 .nq2_tpl_s2_0
 have low:=uc2 false
 have high:=uc2 true
 have c75:=Yw .c75gB .c75gB
 clear uc2 Yw
 simp only[BEt,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,AvC,
  ite_false,ite_true,Tag.zero,Tag.kM,Tag.limit,ufS,ue7,ABY,ufq,AML.Kw,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at*
 omega
theorem Jqw {flag active:Bool} {PI:ARr} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ} (lv:utO PI):K2 .nq flag active true true true true true true PI k l s a d j z p b y R v B u e o h P T m D E V fo bd ((0<=-5242880+53*p+(-5)*o+(-8)*R+3*j+7*d+13*P+(-54)*v+(-21)*s+(-7)*z+7*a+15*(k+4*v)+5*e/\ 0<=152*p+(-152)*v+(-19)*z+(-21)*b+19*a+38*(k+4*v)+1*R+38*d+38*P+(-75)*s/\ 0<=-2097152+12*p-10*v+3*(k+4*v)+1*e-1*o+1*j+1*d+3*P-2*s)):=by
 intro first snd Adh AB3 bonus64 Ab1 bonus66 bonus66b bonus67 AgY bonus69 ufk uc2 Yw bonus67b vc AA0 zero Kw tr de XC den
 have BK8:=Yw .nq2_tpl_g4_0 (.nq2_tpl_g4_0 lv)
 have DPN:=Yw .DPN (.extra76gA lv)
 have low:=uc2 false
 have high:=uc2 true
 have c75:=Yw .c75gA (.c75gA lv)
 clear uc2 Yw
 simp only[BEt,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,AvC,
  ite_false,ite_true,Tag.zero,Tag.kM,Tag.limit,ufS,ue7,ABY,ufq,AML.Kw,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at*
 omega
theorem SAr {flag active top:Bool} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ}:K2 .nq flag active true true true true false top .two k l s a d j z p b y R v B u e o h P T m D E V fo bd ((0<=-30408704+351*p+(-25)*o+(-19)*j+49*d+11*P+B+(-416)*v+(-89)*s+(-25)*z+(-32)*b+25*a+104*(k+4*v)+25*e/\ 0<=-2097152+4*p+(-2)*o+6*u+d+4*P+3*fo+(-2)*z+2*a+2*e/\ 0<=-4194304+12*p-16*v+4*(k+4*v)+4*e-4*o-4*R+6*u-3*d+3*fo/\ 0<=8*p+(-1)*z+a+2*e+(-2)*o+(-2)*j+10*u+2*d+3*P+5*fo+-2097152)):=by
 intro first snd Adh AB3 bonus64 Ab1 bonus66 bonus66b bonus67 AgY bonus69 ufk uc2 Yw bonus67b vc AA0 zero Kw tr de XC den
 have FED:=Yw .FED .FED
 have BK8:=Yw .nq3_s2_1 .nq3_s2_1
 have Ep1:=Yw .Ep1 .Ep1
 have low:=uc2 false
 have high:=uc2 true
 clear uc2 Yw
 simp only[BEt,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,AvC,
  ite_false,ite_true,Tag.zero,Tag.kM,Tag.limit,ufS,ue7,ABY,ufq,AML.Kw,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at*
 omega
theorem Jqx {flag active top:Bool} {PI:ARr} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ} (lv:utO PI):K2 .nq flag active true true true true false top PI k l s a d j z p b y R v B u e o h P T m D E V fo bd ((0<=-30408704+351*p+(-25)*o+(-19)*j+49*d+11*P+B+(-416)*v+(-89)*s+(-25)*z+(-32)*b+25*a+104*(k+4*v)+25*e/\ 0<=-8388608+70*p+(-8)*o+(-12)*R+5*j+10*P+(-51)*v+(-22)*s+(-8)*z+(-13)*b+8*a+21*(k+4*v)+8*e/\ 0<=-3145728+34*p+(-3)*o+(-3)*R+j+2*d+4*P+(-39)*v+(-11)*s+(-5)*z+(-10)*b+5*a+10*(k+4*v)+3*e/\ 0<=14*p+(-16)*v+(-1)*z+1*a+4*(k+4*v)+1*e+(-1)*o+(-1)*R+2*d+2*P+(-5)*s+ -1048576/\ 0<=0+4*p+2*v-1*z+1*a+3*d+3*P-2*s+2*E/\ 0<=72*p+(-63)*v+(-13)*z+(-24)*b+13*a+16*(k+4*v)+5*e+(-5)*o+3*R+3*j+16*d+22*P+(-15)*s+E+-10485760/\ 0<=2*(k+4*v)+e-o+j-2097152+8*p+2*P)):=by
 intro first snd Adh AB3 bonus64 Ab1 bonus66 bonus66b bonus67 AgY bonus69 ufk uc2 Yw bonus67b vc AA0 zero Kw tr de XC den
 have FKr:=Yw .FKr (.FKr lv)
 have FEC:=Yw .FEC (.FEC lv)
 have BK8:=Yw .nq3_g4_1 (.nq3_g4_1 lv)
 have EWK:=Yw .EWK (.EWK lv)
 have low:=uc2 false
 have high:=uc2 true
 have c75:=Yw .c75gC (.c75gC lv)
 clear uc2 Yw
 simp only[BEt,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,AvC,
  ite_false,ite_true,Tag.zero,Tag.kM,Tag.limit,ufS,ue7,ABY,ufq,AML.Kw,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at*
 omega
theorem SAs {flag active deeper top:Bool} {PI:ARr} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ}:K2 .nq flag active true true false false deeper top PI k l s a d j z p b y R v B u e o h P T m D E V fo bd ((0<=-37748736+264*p+(-32)*o+(-20)*R+(-4)*j+52*d+44*P+B+(-88)*v+(-44)*s+(-4)*z+(-84)*b+4*a+60*(k+4*v)+32*e/\ 0<=-2097152+6*p+(-2)*o+6*u+d+4*P+3*fo+(-2)*z+2*a+2*e/\ 0<=-1048576+3*p+(-1)*o+(-1)*R+2*u+(-1)*d+fo+(-4)*v+(k+4*v)+e/\ 0<=4*p+(-4)*v+(-1)*z+1*a+1*(k+4*v)+1*d+1*P+(-2)*s/\ 0<=12*p+(-2)*z+2*a+2*e+(-2)*o+(-2)*j+10*u+3*d+2*P+5*fo+2*E+-2097152)):=by
 intro first snd Adh AB3 bonus64 Ab1 bonus66 bonus66b bonus67 AgY bonus69 ufk uc2 Yw bonus67b vc AA0 zero Kw tr de XC den
 have FEE:=Yw .FEE .FEE
 have BK8:=Yw .nq4_1 .nq4_1
 have EHs:=Yw .nq4_2 .nq4_2
 have low:=uc2 false
 have high:=uc2 true
 have c75:=Yw .c75gE .c75gE
 clear uc2 Yw
 simp only[BEt,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,AvC,
  ite_false,ite_true,Tag.zero,Tag.kM,Tag.limit,ufS,ue7,ABY,ufq,AML.Kw,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at*
 omega
theorem SAt {flag active deeper top:Bool} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ}:K2 .nq flag active true true false true deeper top .two k l s a d j z p b y R v B u e o h P T m D E V fo bd ((0<=-205520896+1568*p+(-140)*o+(-160)*R+100*j+224*d+424*P+9*B+(-1400)*v+(-452)*s+(-180)*z+180*a+392*(k+4*v)+140*e/\ 0<=-10485760+168*p+(-6)*o+(-2)*R+2*j+26*d+30*P+B+(-152)*v+(-50)*s+(-16)*z+(-34)*b+16*a+38*(k+4*v)+6*e/\ 0<=-1572864+9*p+(-1)*o+(-1)*R+j+d+3*P+(-6)*v+(-2)*s+E+2*(k+4*v)+e/\ 0<=19*p+(-18)*v+(-1)*z+1*a+5*(k+4*v)+1*e+(-1)*o+1*R+1*j+2*d+4*P+(-4)*s+ -2621440)):=by
 intro first snd Adh AB3 bonus64 Ab1 bonus66 bonus66b bonus67 AgY bonus69 ufk uc2 Yw bonus67b vc AA0 zero Kw tr de XC den
 have BK8:=Yw .nq5_s2_1 .nq5_s2_1
 have EHs:=Yw .nq5_s2_3 .nq5_s2_3
 have low:=uc2 false
 have high:=uc2 true
 have c75:=Yw .c75gG .c75gG
 clear uc2 Yw
 simp only[BEt,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,AvC,
  ite_false,ite_true,Tag.zero,Tag.kM,Tag.limit,ufS,ue7,ABY,ufq,AML.Kw,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at*
 omega
theorem SAu {flag active deeper top:Bool} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ}:K2 .nq flag active true true false true deeper top .four k l s a d j z p b y R v B u e o h P T m D E V fo bd ((0<=-3145728+25*p+(-3)*o+(-2)*R+3*d+3*P+(-28)*v+(-6)*s+(-1)*z+(-1)*b+a+7*(k+4*v)+3*e/\ 0<=-22020096+130*p+(-21)*o+(-31)*R+24*j+(-10)*d+38*P+(-131)*v+(-43)*s+(-17)*z+(-8)*b+17*a+38*(k+4*v)+21*e/\ 0<=-4194304+36*p+4*R+4*d+4*P+B+(-32)*v+(-4)*s+(-4)*z+(-8)*b+4*a+8*(k+4*v)/\ 0<=-1048576+6*p+(-1)*o+(-1)*R+(-7)*v+(-1)*s+2*(k+4*v)+e/\ 0<=220*p+(-240)*v+(-28)*z+28*a+60*(k+4*v)+20*e+(-20)*o+(-12)*R+(-4)*j+56*d+48*P+1*B+(-68)*s+ -25165824/\ 0<=4*k-l-4*s+a+d-z+14*p-4*b+P/\ 0<=4*(98*k-35*l-113*s+45*a+56*d+25*j-45*z+392*p+106*P-59*R+42*v+28*(R-524288))+9*(B-2097152-4*(R-524288))/\ 0<=64*p+(-48)*v+(-8)*z+(-16)*b+8*a+12*(k+4*v)+4*R+4*j+8*d+12*P+B+(-16)*s+-4194304)):=by
 intro first snd Adh AB3 bonus64 Ab1 bonus66 bonus66b bonus67 AgY bonus69 ufk uc2 Yw bonus67b vc AA0 zero Kw tr de XC den
 have FEF:=Yw .FEF .FEF
 have BK8:=Yw .nq5_s4_1 .nq5_s4_1
 have EHs:=Yw .nq5_s4_2 .nq5_s4_2
 have HeE:=Yw .D2m .HeE
 have low:=uc2 false
 have high:=uc2 true
 clear uc2 Yw
 simp only[BEt,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,AvC,
  ite_false,ite_true,Tag.zero,Tag.kM,Tag.limit,ufS,ue7,ABY,ufq,AML.Kw,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at*
 omega
theorem M2U {flag active deeper top:Bool} {PI:ARr} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ} (lv:uzm PI):K2 .nq flag active true true false true deeper top PI k l s a d j z p b y R v B u e o h P T m D E V fo bd ((0<=-3145728+25*p+(-3)*o+(-2)*R+3*d+3*P+(-28)*v+(-6)*s+(-1)*z+(-1)*b+a+7*(k+4*v)+3*e/\ 0<=-22020096+130*p+(-21)*o+(-31)*R+24*j+(-10)*d+38*P+(-131)*v+(-43)*s+(-17)*z+(-8)*b+17*a+38*(k+4*v)+21*e/\ 0<=-1048576+6*p+(-1)*o+(-1)*R+(-7)*v+(-1)*s+2*(k+4*v)+e/\ 0<=-4194304+28*p+4*R+4*d+4*P+B+(-32)*v+(-4)*s+(-4)*z+4*a+8*(k+4*v)/\ 0<=220*p+(-240)*v+(-28)*z+28*a+60*(k+4*v)+20*e+(-20)*o+(-12)*R+(-4)*j+56*d+48*P+1*B+(-68)*s+ -25165824/\ 0<=4*k-l-4*s+a+d-z+14*p-4*b+P/\ 0<=4*(98*k-35*l-113*s+45*a+56*d+25*j-45*z+392*p+106*P-59*R+42*v+28*(R-524288))+9*(B-2097152-4*(R-524288))/\ 0<=-4718592+12*(k+4*v)+(-48)*v+(-4)*o+4*e+(-10)*s+a+4*d+(-1)*z+49*p+(-8)*b+4*P+(-1)*R/\ 0<=-16777216+96*p+(-96)*v+(-16)*z+16*a+24*(k+4*v)+4*e+(-4)*o+12*R+4*j+12*d+20*P+3*B+(-12)*s)):=by
 intro first snd Adh AB3 bonus64 Ab1 bonus66 bonus66b bonus67 AgY bonus69 ufk uc2 Yw bonus67b vc AA0 zero Kw tr de XC den
 have BK8:=Yw .nq5_g8_1 (.nq5_g8_1 lv)
 have EHs:=Yw .nq5_g8_2 (.nq5_g8_2 lv)
 have D2m:=Yw .D2m (.D2m lv)
 have low:=uc2 false
 have high:=uc2 true
 have x76:=Yw .extra76F (.extra76F lv)
 clear uc2 Yw
 simp only[BEt,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,AvC,
  ite_false,ite_true,Tag.zero,Tag.kM,Tag.limit,ufS,ue7,ABY,ufq,AML.Kw,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at*
 omega
theorem SAw {flag active ABP deeper top:Bool} {PI:ARr} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ}:K2 .nq flag active true false ABP false deeper top PI k l s a d j z p b y R v B u e o h P T m D E V fo bd ((0<=-20971520+132*p+(-16)*o+(-20)*R+16*j+(-4)*d+28*P+B+(-76)*v+(-24)*s+(-8)*z+(-36)*b+8*a+28*(k+4*v)+16*e/\ 0<=-2097152+6*p+(-2)*o+6*u+d+4*P+3*fo+(-2)*z+2*a+2*e/\ 0<=5*p+(-1)*z+1*a+1*e+(-1)*o+2*u+1*d+2*P+1*fo+ -1048576/\ 0<=40*p+(-24)*v+(-12)*b+6*(k+4*v)+4*e+(-4)*o+4*R+(-4)*j+6*u+17*d+12*P+3*fo+(-4)*s+-6291456)):=by
 intro first snd Adh AB3 bonus64 Ab1 bonus66 bonus66b bonus67 AgY bonus69 ufk uc2 Yw bonus67b vc AA0 zero Kw tr de XC den
 have FEG:=Yw .FEG .FEG
 have BK8:=Yw .nq6_s1_0 .nq6_s1_0
 have low:=uc2 false
 have high:=uc2 true
 have c75:=Yw .c75gJ .c75gJ
 clear uc2 Yw
 simp only[BEt,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,AvC,
  ite_false,ite_true,Tag.zero,Tag.kM,Tag.limit,ufS,ue7,ABY,ufq,AML.Kw,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at*
 omega
theorem SAv {flag active ABP deeper top:Bool} {PI:ARr} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ}:K2 .nq flag active true false ABP true deeper top PI k l s a d j z p b y R v B u e o h P T m D E V fo bd ((0<=-20971520+132*p+(-16)*o+(-20)*R+16*j+(-4)*d+28*P+B+(-76)*v+(-24)*s+(-8)*z+(-36)*b+8*a+28*(k+4*v)+16*e/\ 0<=-4194304+28*p+4*R+4*d+4*P+B+(-32)*v+(-4)*s+(-4)*z+4*a+8*(k+4*v))):=by
 intro first snd Adh AB3 bonus64 Ab1 bonus66 bonus66b bonus67 AgY bonus69 ufk uc2 Yw bonus67b vc AA0 zero Kw tr de XC den
 have BK8:=Yw .nq6_g2_1 .nq6_g2_1
 have low:=uc2 false
 have high:=uc2 true
 clear uc2 Yw
 simp only[BEt,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,AvC,
  ite_false,ite_true,Tag.zero,Tag.kM,Tag.limit,ufS,ue7,ABY,ufq,AML.Kw,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at*
 omega
theorem SAx {flag active deeper top:Bool} {PI:ARr} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ}:K2 .nr flag active true true true false deeper top PI k l s a d j z p b y R v B u e o h P T m D E V fo bd ((0<=-4194304+20*p+(-2)*o+2*R+(-2)*j+4*y+24*u+10*d+2*P+(-2)*v+(-2)*z+(-6)*b+3*a+h+2*(k+4*v)+2*e/\ 0<=-6291456+38*(k+4*v)+(-152)*v+(-6)*o+6*e+(-44)*s+11*a+22*d+(-6)*j+(-10)*z+131*p+(-15)*b+4*y+6*P+(-1)*R+h)):=by
 intro first snd Adh AB3 bonus64 Ab1 bonus66 bonus66b bonus67 AgY bonus69 ufk uc2 Yw bonus67b vc AA0 zero Kw tr de XC den
 have low:=uc2 false
 have high:=uc2 true
 clear uc2 Yw
 simp only[BEt,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,AvC,
  ite_false,ite_true,Tag.zero,Tag.kM,Tag.limit,ufS,ue7,ABY,ufq,AML.Kw,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at*
 omega
theorem SAy {flag active top:Bool} {PI:ARr} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ}:K2 .nr flag active true true true true false top PI k l s a d j z p b y R v B u e o h P T m D E V fo bd ((0<=-543162368+8304*p+(-428)*o+96*R+(-378)*j+76*y+1228*d+396*P+20*B+(-9552)*v+(-2428)*s+(-636)*z+(-1160)*b+655*a+19*h+2388*(k+4*v)+428*e/\ 0<=32*P-8*R+24*(R-524288)+48*a-136*b+96*d+528*p+120*k+16*j-176*s+96*y-48*z+12*(a+h-2*j-4*y)+3*(B-2097152-4*(R-524288))/\ 0<=2000*p+(-1968)*v+(-124)*z+(-436)*b+131*a+7*h+492*(k+4*v)+72*e+(-72)*o+28*R+(-14)*j+28*y+236*d+180*P+11*B+(-556)*s+36*E+-121634816/\ 0<=-12582912+32*P+3*B+4*R+60*a+(-136)*b+96*d+528*p+120*(k+4*v)+(-480)*v+(-8)*j+(-176)*s+12*h+48*y+(-48)*z)):=by
 intro first snd Adh AB3 bonus64 Ab1 bonus66 bonus66b bonus67 AgY bonus69 ufk uc2 Yw bonus67b vc AA0 zero Kw tr de XC den
 have Etf:=Yw .Etf .Etf
 have FF1:=Yw .FF1 .FF1
 have low:=uc2 false
 have high:=uc2 true
 clear uc2 Yw
 simp only[BEt,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,AvC,
  ite_false,ite_true,Tag.zero,Tag.kM,Tag.limit,ufS,ue7,ABY,ufq,AML.Kw,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at*
 omega
theorem SA0 {flag active:Bool} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ}:K2 .nr flag active true true true true true false .two k l s a d j z p b y R v B u e o h P T m D E V fo bd ((0<=-46137344+936*p+(-44)*o+(-4)*R+(-42)*j+20*y+152*d+48*P+(-840)*v+(-308)*s+(-72)*z+(-216)*b+77*a+5*h+268*(k+4*v)+44*e/\ 0<=-1048576+4*p+(-1)*o+(-1)*j+6*u+2*d+(-4)*v+(-1)*z+a+(k+4*v)+e/\ 0<=12*p+(-4)*v+a+h+2*(k+4*v)+(-2)*R+(-4)*j+4*y+24*d+10*P+(-10)*s/\ 0<=267400*a+1121948*(k+4*v)-167596*(1048576+o-e)-1267556*s-106068*j+806728*d+320428*y-54892*R+99120*(R-524288)+4000000*p-554892*b-3346936*v-267400*z+275192*P+36897*(a+h-2*j-4*y))):=by
 intro first snd Adh AB3 bonus64 Ab1 bonus66 bonus66b bonus67 AgY bonus69 ufk uc2 Yw bonus67b vc AA0 zero Kw tr de XC den
 have EI8:=Yw .EI8 .EI8
 have EGj:=Yw .EGj .EGj
 have low:=uc2 false
 have high:=uc2 true
 clear uc2 Yw
 simp only[BEt,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,AvC,
  ite_false,ite_true,Tag.zero,Tag.kM,Tag.limit,ufS,ue7,ABY,ufq,AML.Kw,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at*
 omega
theorem SAz {flag active:Bool} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ}:K2 .nr flag active true true true true true false .four k l s a d j z p b y R v B u e o h P T m D E V fo bd ((0<=-46137344+936*p+(-44)*o+(-4)*R+(-42)*j+20*y+152*d+48*P+(-840)*v+(-308)*s+(-72)*z+(-216)*b+77*a+5*h+268*(k+4*v)+44*e/\ 0<=-1048576+4*p+(-1)*o+(-1)*j+6*u+2*d+(-4)*v+(-1)*z+a+(k+4*v)+e/\ 0<=12*p+(-4)*v+a+h+2*(k+4*v)+(-2)*R+(-4)*j+4*y+24*d+10*P+(-10)*s/\ 0<=267400*a+1121948*(k+4*v)-167596*(1048576+o-e)-1267556*s-106068*j+806728*d+320428*y-54892*R+99120*(R-524288)+4000000*p-554892*b-3346936*v-267400*z+275192*P+36897*(a+h-2*j-4*y))):=by
 intro first snd Adh AB3 bonus64 Ab1 bonus66 bonus66b bonus67 AgY bonus69 ufk uc2 Yw bonus67b vc AA0 zero Kw tr de XC den
 have EI8:=Yw .EI8 .EI8
 have EGj:=Yw .EGj .EGj
 have low:=uc2 false
 have high:=uc2 true
 clear uc2 Yw
 simp only[BEt,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,AvC,
  ite_false,ite_true,Tag.zero,Tag.kM,Tag.limit,ufS,ue7,ABY,ufq,AML.Kw,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at*
 omega
theorem SA1 {flag active:Bool} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ}:K2 .nr flag active true true true true true false .eight k l s a d j z p b y R v B u e o h P T m D E V fo bd ((0<=-46137344+936*p+(-44)*o+(-4)*R+(-42)*j+20*y+152*d+48*P+(-840)*v+(-308)*s+(-72)*z+(-216)*b+77*a+5*h+268*(k+4*v)+44*e/\ 0<=-1111490560+15156*p+(-1060)*o+(-284)*R+(-786)*j+332*y+544*u+2472*d+548*P+(-17412)*v+(-4344)*s+(-1076)*z+(-1724)*b+1159*a+83*h+4356*(k+4*v)+1060*e/\ 0<=-2097152+16*p+(-2)*o+(-2)*R+4*y+4*u+4*d+2*P+2*fo+(-12)*v+(-6)*s+4*E+(-2)*z+3*a+h+4*(k+4*v)+2*e/\ 0<=52*p+(-28)*v+(-4)*z+(-4)*b+7*a+3*h+8*(k+4*v)+4*e+(-4)*o+(-8)*R+(-6)*j+12*y+20*u+26*d+12*P+10*fo+(-20)*s+ -4194304/\ 0<=0+4*p-4*v-1*z+1*a+1*(k+4*v)+1*j-1*d+1*P-2*s)):=by
 intro first snd Adh AB3 bonus64 Ab1 bonus66 bonus66b bonus67 AgY bonus69 ufk uc2 Yw bonus67b vc AA0 zero Kw tr de XC den
 have BK8:=Yw .nr3_1 .nr3_1
 have EWL:=Yw .EWL .EWL
 have low:=uc2 false
 have high:=uc2 true
 have c75:=Yw .c75gN .c75gN
 clear uc2 Yw
 simp only[BEt,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,AvC,
  ite_false,ite_true,Tag.zero,Tag.kM,Tag.limit,ufS,ue7,ABY,ufq,AML.Kw,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at*
 omega
theorem SA2 {flag active:Bool} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ}:K2 .nr flag active true true true true true false .full k l s a d j z p b y R v B u e o h P T m D E V fo bd ((0<=-46137344+936*p+(-44)*o+(-4)*R+(-42)*j+20*y+152*d+48*P+(-840)*v+(-308)*s+(-72)*z+(-216)*b+77*a+5*h+268*(k+4*v)+44*e/\ 0<=-4194304+74*p+(-4)*o+(-2)*R+(-2)*j+4*y+11*d+3*P+(-84)*v+(-24)*s+(-4)*z+(-8)*b+5*a+h+21*(k+4*v)+4*e/\ 0<=-4194304+56*p+4*R+12*d+12*P+B+(-48)*v+(-16)*s+(-12)*z+12*a+12*(k+4*v)/\ 0<=824*p+(-832)*v+(-100)*z+(-100)*b+101*a+1*h+208*(k+4*v)+64*R+30*j+4*y+140*d+196*P+16*B+(-280)*s+ -67108864)):=by
 intro first snd Adh AB3 bonus64 Ab1 bonus66 bonus66b bonus67 AgY bonus69 ufk uc2 Yw bonus67b vc AA0 zero Kw tr de XC den
 have low:=uc2 false
 have high:=uc2 true
 have c75:=Yw .c75gO .c75gO
 clear uc2 Yw
 simp only[BEt,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,AvC,
  ite_false,ite_true,Tag.zero,Tag.kM,Tag.limit,ufS,ue7,ABY,ufq,AML.Kw,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at*
 omega
theorem SA3 {flag active:Bool} {PI:ARr} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ}:K2 .nr flag active true true true true true true PI k l s a d j z p b y R v B u e o h P T m D E V fo bd ((0<=-2360084711604224+50321516179*p+(-2250752174)*o+(-148966949)*R+(-2152912586)*j+320186228*y+8691034426*d+4065023026*P+(-57173819856)*v+(-17382068852)*s+(-4456381378)*z+(-7066027454)*b+4536427935*a+80046557*h+14293454964*(k+4*v)+2250752174*e/\ 0<=138*p+(-139)*v+(-17)*z+(-21)*b+17*a+35*(k+4*v)+1*R+(-1)*j+34*d+32*P+(-67)*s/\ 0<=184*p+(-176)*v+(-16)*z+(-124)*b+23*a+7*h+44*(k+4*v)+(-8)*R+(-6)*j+28*y+64*d+52*P+(-104)*s/\ 0<=1200*p+(-1184)*v+(-96)*z+(-248)*b+97*a+h+296*(k+4*v)+20*e+(-20)*o+(-22)*j+4*y+244*d+188*P+(-480)*s+36*E+-20971520/\ 0<=4*p+(-4)*v+(-1)*z+a+(k+4*v)+d+P+(-2)*s/\ 0<=360*p+(-352)*v+(-20)*z+33*a+13*h+88*(k+4*v)+(-8)*R+(-18)*j+52*y+100*d+60*P+(-176)*s/\ 0<=4*(22*a+64*(k+4*v)-4*(1048576+o-e)-106*s-4*j+53*d+2*y+242*p-38*b-145*v-22*z+43*P)+a+h-2*j-4*y)):=by
 intro first snd Adh AB3 bonus64 Ab1 bonus66 bonus66b bonus67 AgY bonus69 ufk uc2 Yw bonus67b vc AA0 zero Kw tr de XC den
 have FKt:=Yw .FKt .FKt
 have FDq:=Yw .FDq .FDq
 have FDR:=Yw .FDR .FDR
 have FDS:=Yw .FDS .FDS
 have FDT:=Yw .FDT .FDT
 have low:=uc2 false
 have high:=uc2 true
 have c75:=Yw .c75gP .c75gP
 clear uc2 Yw
 simp only[BEt,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,AvC,
  ite_false,ite_true,Tag.zero,Tag.kM,Tag.limit,ufS,ue7,ABY,ufq,AML.Kw,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at*
 omega
theorem Jqy {flag active deeper top:Bool} {PI:ARr} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ} (lv:utO PI):K2 .nr flag active true true false true deeper top PI k l s a d j z p b y R v B u e o h P T m D E V fo bd ((0<=-6291456+131*p+(-6)*o+(-1)*R+(-6)*j+4*y+22*d+6*P+(-152)*v+(-44)*s+(-10)*z+(-15)*b+11*a+h+38*(k+4*v)+6*e/\ 0<=-29360128+320*p+(-16)*o+4*R+(-2)*j+12*y+32*d+16*P+3*B+(-144)*v+(-52)*s+(-16)*z+(-100)*b+19*a+3*h+68*(k+4*v)+16*e/\ 0<=-4194304+32*p+4*R+4*j+(-4)*d+4*P+B+(-32)*v+(-4)*s+(-4)*z+4*a+8*(k+4*v)/\ 0<=44*p+(-32)*v+(-4)*z+4*a+8*(k+4*v)+4*R+4*j+8*P+1*B+(-8)*s+ -4194304/\ 0<=-4194304+21*(k+4*v)+(-84)*v+(-4)*o+4*e+(-24)*s+5*a+11*d+(-4)*z+74*p+(-8)*b+4*y+3*P+(-2)*R+h+(-2)*j/\ 0<=56*p+(-40)*v+(-6)*z+(-28)*b+6*a+10*(k+4*v)+6*R+12*d+8*P+B+(-10)*s+-4194304)):=by
 intro first snd Adh AB3 bonus64 Ab1 bonus66 bonus66b bonus67 AgY bonus69 ufk uc2 Yw bonus67b vc AA0 zero Kw tr de XC den
 have FEH:=Yw .FEH (.FEH lv)
 have BK8:=Yw .nr6_g4_0 (.nr6_g4_0 lv)
 have low:=uc2 false
 have high:=uc2 true
 have c75:=Yw .c75gQ (.c75gQ lv)
 clear uc2 Yw
 simp only[BEt,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,AvC,
  ite_false,ite_true,Tag.zero,Tag.kM,Tag.limit,ufS,ue7,ABY,ufq,AML.Kw,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at*
 omega
theorem SA4 {flag active deeper top:Bool} {PI:ARr} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ}:K2 .nr flag active true true false false deeper top PI k l s a d j z p b y R v B u e o h P T m D E V fo bd ((0<=-6291456+131*p+(-6)*o+(-1)*R+(-6)*j+4*y+22*d+6*P+(-152)*v+(-44)*s+(-10)*z+(-15)*b+11*a+h+38*(k+4*v)+6*e/\ 0<=-29360128+320*p+(-16)*o+4*R+(-2)*j+12*y+32*d+16*P+3*B+(-144)*v+(-52)*s+(-16)*z+(-100)*b+19*a+3*h+68*(k+4*v)+16*e/\ 0<=4*p+6*j+4*y+12*u+(-10)*d+6*fo+4*v+(-4)*s+(-4)*z+5*a+h/\ 0<=-3145728+18*p-4*z+5*a+1*h+2*e-2*o-2*j+6*y+18*u+3*d+2*P+9*fo/\ 0<=17*p+(-1)*z+(-6)*b+a+2*(k+4*v)+2*e+(-2)*o+2*R+(-2)*j+y+8*u+4*d+3*P+4*fo+-3145728)):=by
 intro first snd Adh AB3 bonus64 Ab1 bonus66 bonus66b bonus67 AgY bonus69 ufk uc2 Yw bonus67b vc AA0 zero Kw tr de XC den
 have FEI:=Yw .FEI .FEI
 have BK8:=Yw .nr6_s1_0 .nr6_s1_0
 have Ep2:=Yw .Ep2 .Ep2
 have low:=uc2 false
 have high:=uc2 true
 clear uc2 Yw
 simp only[BEt,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,AvC,
  ite_false,ite_true,Tag.zero,Tag.kM,Tag.limit,ufS,ue7,ABY,ufq,AML.Kw,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at*
 omega
theorem SA5 {flag active deeper top:Bool} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ}:K2 .nr flag active true true false true deeper top .two k l s a d j z p b y R v B u e o h P T m D E V fo bd ((0<=-4194304+74*p+(-4)*o+(-2)*R+(-2)*j+4*y+11*d+3*P+(-84)*v+(-24)*s+(-4)*z+(-8)*b+5*a+h+21*(k+4*v)+4*e/\ 0<=-29360128+320*p+(-16)*o+4*R+(-2)*j+12*y+32*d+16*P+3*B+(-144)*v+(-52)*s+(-16)*z+(-100)*b+19*a+3*h+68*(k+4*v)+16*e/\ 0<=16*p+2*j+4*y+4*u+(-2)*d+2*fo+(-16)*v+(-8)*s+(-4)*z+5*a+h+4*(k+4*v)/\ 0<=16*p+(-16)*v+(-4)*z+5*a+1*h+4*(k+4*v)+(-2)*j+4*y+8*u+4*d+4*fo+(-8)*s/\ 0<=-6291456+131*p-152*v-10*z-15*b+11*a+h+38*(k+4*v)+6*e-6*o-R-6*j+4*y+22*d+6*P-44*s/\ 0<=16*p+(-16)*v+(-2)*z+3*a+h+4*(k+4*v)+2*e+(-2)*o+(-2)*R+(-2)*j+4*y+6*u+7*d+2*P+3*fo+(-6)*s+-2097152)):=by
 intro first snd Adh AB3 bonus64 Ab1 bonus66 bonus66b bonus67 AgY bonus69 ufk uc2 Yw bonus67b vc AA0 zero Kw tr de XC den
 have FEJ:=Yw .FEJ .FEJ
 have BK8:=Yw .nr6_s2_0 .nr6_s2_0
 have low:=uc2 false
 have high:=uc2 true
 have c75:=Yw .c75gS .c75gS
 clear uc2 Yw
 simp only[BEt,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,AvC,
  ite_false,ite_true,Tag.zero,Tag.kM,Tag.limit,ufS,ue7,ABY,ufq,AML.Kw,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at*
 omega
theorem SA6 {flag active ABP even deeper top:Bool} {PI:ARr} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ}:K2 .nr flag active true false ABP even deeper top PI k l s a d j z p b y R v B u e o h P T m D E V fo bd ((0<=-54525952+1136*p+(-52)*o+(-12)*R+(-34)*j+68*y+172*d+36*P+(-1288)*v+(-376)*s+(-84)*z+(-136)*b+101*a+17*h+322*(k+4*v)+52*e/\ 0<=-12582912+144*p+(-4)*o+(-8)*R+10*j+20*y+12*d+8*P+2*B+(-96)*v+(-40)*s+(-8)*z+12*b+13*a+5*h+36*(k+4*v)+4*e/\ 0<=-20971520+240*p+(-8)*o+8*R+(-2)*j+12*y+40*d+28*P+3*B+(-192)*v+(-68)*s+(-24)*z+(-36)*b+27*a+3*h+64*(k+4*v)+8*e/\ 0<=74*p+(-84)*v+(-4)*z+(-8)*b+5*a+1*h+21*(k+4*v)+4*e+(-4)*o+(-2)*R+(-2)*j+4*y+11*d+3*P+(-24)*s+ -4194304/\ 0<=0+1*p+1*j/\ 0<=21*p+(-24)*v+(-1)*z+a+6*(k+4*v)+3*j+(-8)*s/\ 0<=4*(a+4*(k+4*v)-(1048576+o-e)-2*s+d+2*(R-524288)+14*p-12*v-z+P)+B-4*R)):=by
 intro first snd Adh AB3 bonus64 Ab1 bonus66 bonus66b bonus67 AgY bonus69 ufk uc2 Yw bonus67b vc AA0 zero Kw tr de XC den
 have Ep3:=Yw .Ep3 .Ep3
 have FKu:=Yw .FKu .FKu
 have FEK:=Yw .FEK .FEK
 have low:=uc2 false
 have high:=uc2 true
 clear uc2 Yw
 simp only[BEt,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,AvC,
  ite_false,ite_true,Tag.zero,Tag.kM,Tag.limit,ufS,ue7,ABY,ufq,AML.Kw,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at*
 omega
theorem SA7 {flag active pure ABP even deeper top:Bool} {PI:ARr} {k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ}:K2 .nr flag active false pure ABP even deeper top PI k l s a d j z p b y R v B u e o h P T m D E V fo bd ((0<=-2097152+32*p+(-2)*o+(-2)*R+2*j+4*y+2*d+2*P+(-32)*v+(-10)*s+(-2)*z+(-8)*b+3*a+h+8*(k+4*v)+2*e/\ 0<=-4194304+72*p+(-4)*o+(-4)*R+2*j+4*y+8*d+8*P+(-28)*v+(-16)*s+(-4)*z+(-28)*b+5*a+h+12*(k+4*v)+4*e/\ 0<=-4194304+40*p+4*R+B+(-48)*v+(-8)*s+(-4)*z+4*a+12*(k+4*v)/\ 0<=4*(a+k+6*v-(1048576+o-e)+4*d+2*y-524288+10*p-5*b-z+2*P)+a+h-2*j-4*y)):=by
 intro first snd Adh AB3 bonus64 Ab1 bonus66 bonus66b bonus67 AgY bonus69 ufk uc2 Yw bonus67b vc AA0 zero Kw tr de XC den
 have FKv:=Yw .FKv .FKv
 have low:=uc2 false
 have high:=uc2 true
 clear uc2 Yw
 simp only[BEt,ufY,ufL,ufi,ufQ,ufh,ufH,ufp,ufb,ufK,ufT,ufP,AvC,
  ite_false,ite_true,Tag.zero,Tag.kM,Tag.limit,ufS,ue7,ABY,ufq,AML.Kw,
  Bool.true_eq_false,Bool.false_eq_true,false_implies,true_implies,and_true,true_and] at*
 omega
set_option maxHeartbeats 16000000 in
theorem PdI (c:Tag) (flag active flat pure ABP even deeper top:Bool) (PI:ARr) (k l s a d j z p b y R v B u e o h P T m D E V fo bd:ℤ):K2 c flag active flat pure ABP even deeper top PI k l s a d j z p b y R v B u e o h P T m D E V fo bd ((c.zero=true->urg c.kM k l s a d j z p b y R v B u e o E)/\
    (c.zero=false->ICT k l s a d j z p b y R v B h P E u e o fo)):=by
 intro first snd Adh AB3 bonus64 Ab1 bonus66 bonus66b bonus67 AgY bonus69 ufk uc2 Yw bonus67b vc AA0 zero Kw tr de XC den
 cases c
 all_goals simp only [Tag.zero,Tag.kM,Bool.true_eq_false,Bool.false_eq_true,urg,ICT,false_implies,true_implies,and_true,true_and]
 case pa=>
  cases flag
  .have res:=SA9 first snd Adh AB3 bonus64 Ab1 bonus66 bonus66b bonus67 AgY bonus69 ufk uc2 Yw bonus67b vc AA0 zero Kw tr de XC den
   exact (Or.inl res)
  .rcases SBA first snd Adh AB3 bonus64 Ab1 bonus66 bonus66b bonus67 AgY bonus69 ufk uc2 Yw bonus67b vc AA0 zero Kw tr de XC den with res|res
   .exact (Or.inr (Or.inl res))
   .exact (Or.inr (Or.inr (Or.inl res)))
 case pb=>
  rcases SBB first snd Adh AB3 bonus64 Ab1 bonus66 bonus66b bonus67 AgY bonus69 ufk uc2 Yw bonus67b vc AA0 zero Kw tr de XC den with res|res
  .exact (Or.inr (Or.inr (Or.inr (Or.inl res))))
  .exact (Or.inr (Or.inr (Or.inr (Or.inr res))))
 case qa=>
  cases flat
  .rcases SBC first snd Adh AB3 bonus64 Ab1 bonus66 bonus66b bonus67 AgY bonus69 ufk uc2 Yw bonus67b vc AA0 zero Kw tr de XC den with res|res|res|res
   .exact (Or.inl res)
   .exact (Or.inr (Or.inl res))
   .exact (Or.inr (Or.inr (Or.inl res)))
   .exact (Or.inr (Or.inr (Or.inr (Or.inl res))))
  .rcases SBD first snd Adh AB3 bonus64 Ab1 bonus66 bonus66b bonus67 AgY bonus69 ufk uc2 Yw bonus67b vc AA0 zero Kw tr de XC den with res|res|res|res
   .exact (Or.inl res)
   .exact (Or.inr (Or.inl res))
   .exact (Or.inr (Or.inr (Or.inl res)))
   .exact (Or.inr (Or.inr (Or.inr (Or.inl res))))
 case qb=>
  have res:=SBE first snd Adh AB3 bonus64 Ab1 bonus66 bonus66b bonus67 AgY bonus69 ufk uc2 Yw bonus67b vc AA0 zero Kw tr de XC den
  exact (Or.inr (Or.inr (Or.inr (Or.inr res))))
 case lg=>
  have res:=SAl first snd Adh AB3 bonus64 Ab1 bonus66 bonus66b bonus67 AgY bonus69 ufk uc2 Yw bonus67b vc AA0 zero Kw tr de XC den
  exact res
 case ea=>
  have res:=SAh first snd Adh AB3 bonus64 Ab1 bonus66 bonus66b bonus67 AgY bonus69 ufk uc2 Yw bonus67b vc AA0 zero Kw tr de XC den
  exact (Or.inl res)
 case eb=>
  have res:=SAi first snd Adh AB3 bonus64 Ab1 bonus66 bonus66b bonus67 AgY bonus69 ufk uc2 Yw bonus67b vc AA0 zero Kw tr de XC den
  exact (Or.inr res)
 case Aap=>
  have res:=SAM first snd Adh AB3 bonus64 Ab1 bonus66 bonus66b bonus67 AgY bonus69 ufk uc2 Yw bonus67b vc AA0 zero Kw tr de XC den
  exact res
 case ha=>
  cases flag
  .have res:=SBG first snd Adh AB3 bonus64 Ab1 bonus66 bonus66b bonus67 AgY bonus69 ufk uc2 Yw bonus67b vc AA0 zero Kw tr de XC den
   exact (Or.inr (Or.inl res))
  .have res:=SBF first snd Adh AB3 bonus64 Ab1 bonus66 bonus66b bonus67 AgY bonus69 ufk uc2 Yw bonus67b vc AA0 zero Kw tr de XC den
   exact (Or.inl res)
 case hb=>
  have res:=SAL first snd Adh AB3 bonus64 Ab1 bonus66 bonus66b bonus67 AgY bonus69 ufk uc2 Yw bonus67b vc AA0 zero Kw tr de XC den
  exact (Or.inr (Or.inr res))
 case four=>
  cases flag
  .have res:=SAk first snd Adh AB3 bonus64 Ab1 bonus66 bonus66b bonus67 AgY bonus69 ufk uc2 Yw bonus67b vc AA0 zero Kw tr de XC den
   exact (Or.inr (Or.inr res))
  .rcases SAj first snd Adh AB3 bonus64 Ab1 bonus66 bonus66b bonus67 AgY bonus69 ufk uc2 Yw bonus67b vc AA0 zero Kw tr de XC den with res|res
   .exact (Or.inl res)
   .exact (Or.inr (Or.inl res))
 case eight=>
  cases active
  .have res:=SAe first snd Adh AB3 bonus64 Ab1 bonus66 bonus66b bonus67 AgY bonus69 ufk uc2 Yw bonus67b vc AA0 zero Kw tr de XC den
   exact (Or.inl res)
  .cases flag
   .have res:=SAf first snd Adh AB3 bonus64 Ab1 bonus66 bonus66b bonus67 AgY bonus69 ufk uc2 Yw bonus67b vc AA0 zero Kw tr de XC den
    exact (Or.inr (Or.inl res))
   .have res:=SAg first snd Adh AB3 bonus64 Ab1 bonus66 bonus66b bonus67 AgY bonus69 ufk uc2 Yw bonus67b vc AA0 zero Kw tr de XC den
    exact (Or.inr (Or.inr res))
 case np=>
  have res:=SAm first snd Adh AB3 bonus64 Ab1 bonus66 bonus66b bonus67 AgY bonus69 ufk uc2 Yw bonus67b vc AA0 zero Kw tr de XC den
  exact (Or.inl res)
 case nq=>
  cases flat
  .have res:=SAn first snd Adh AB3 bonus64 Ab1 bonus66 bonus66b bonus67 AgY bonus69 ufk uc2 Yw bonus67b vc AA0 zero Kw tr de XC den
   exact (Or.inr (Or.inl res))
  .cases pure
   .cases even
    .have res:=SAw first snd Adh AB3 bonus64 Ab1 bonus66 bonus66b bonus67 AgY bonus69 ufk uc2 Yw bonus67b vc AA0 zero Kw tr de XC den
     exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl res)))))))))))))))
    .have res:=SAv first snd Adh AB3 bonus64 Ab1 bonus66 bonus66b bonus67 AgY bonus69 ufk uc2 Yw bonus67b vc AA0 zero Kw tr de XC den
     exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl res))))))))))))))
   .cases ABP
    .cases even
     .have res:=SAs first snd Adh AB3 bonus64 Ab1 bonus66 bonus66b bonus67 AgY bonus69 ufk uc2 Yw bonus67b vc AA0 zero Kw tr de XC den
      exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl res))))))))))
     .cases PI
      .have res:=SAt first snd Adh AB3 bonus64 Ab1 bonus66 bonus66b bonus67 AgY bonus69 ufk uc2 Yw bonus67b vc AA0 zero Kw tr de XC den
       exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl res))))))))))))
      .have res:=SAu first snd Adh AB3 bonus64 Ab1 bonus66 bonus66b bonus67 AgY bonus69 ufk uc2 Yw bonus67b vc AA0 zero Kw tr de XC den
       exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl res)))))))))))))
      .have res:=M2U (by trivial) first snd Adh AB3 bonus64 Ab1 bonus66 bonus66b bonus67 AgY bonus69 ufk uc2 Yw bonus67b vc AA0 zero Kw tr de XC den
       exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl res)))))))))))
      .have res:=M2U (by trivial) first snd Adh AB3 bonus64 Ab1 bonus66 bonus66b bonus67 AgY bonus69 ufk uc2 Yw bonus67b vc AA0 zero Kw tr de XC den
       exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl res)))))))))))
    .cases even
     .have res:=SAo first snd Adh AB3 bonus64 Ab1 bonus66 bonus66b bonus67 AgY bonus69 ufk uc2 Yw bonus67b vc AA0 zero Kw tr de XC den
      exact (Or.inr (Or.inr (Or.inl res)))
     .cases deeper
      .cases PI
       .have res:=SAr first snd Adh AB3 bonus64 Ab1 bonus66 bonus66b bonus67 AgY bonus69 ufk uc2 Yw bonus67b vc AA0 zero Kw tr de XC den
        exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl res)))))))))
       .have res:=Jqx (by trivial) first snd Adh AB3 bonus64 Ab1 bonus66 bonus66b bonus67 AgY bonus69 ufk uc2 Yw bonus67b vc AA0 zero Kw tr de XC den
        exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl res))))))))
       .have res:=Jqx (by trivial) first snd Adh AB3 bonus64 Ab1 bonus66 bonus66b bonus67 AgY bonus69 ufk uc2 Yw bonus67b vc AA0 zero Kw tr de XC den
        exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl res))))))))
       .have res:=Jqx (by trivial) first snd Adh AB3 bonus64 Ab1 bonus66 bonus66b bonus67 AgY bonus69 ufk uc2 Yw bonus67b vc AA0 zero Kw tr de XC den
        exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl res))))))))
      .cases top
       .cases PI
        .have res:=SAp first snd Adh AB3 bonus64 Ab1 bonus66 bonus66b bonus67 AgY bonus69 ufk uc2 Yw bonus67b vc AA0 zero Kw tr de XC den
         exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl res)))))
        .have res:=Jqv (by trivial) first snd Adh AB3 bonus64 Ab1 bonus66 bonus66b bonus67 AgY bonus69 ufk uc2 Yw bonus67b vc AA0 zero Kw tr de XC den
         exact (Or.inr (Or.inr (Or.inr (Or.inl res))))
        .have res:=Jqv (by trivial) first snd Adh AB3 bonus64 Ab1 bonus66 bonus66b bonus67 AgY bonus69 ufk uc2 Yw bonus67b vc AA0 zero Kw tr de XC den
         exact (Or.inr (Or.inr (Or.inr (Or.inl res))))
        .have res:=Jqv (by trivial) first snd Adh AB3 bonus64 Ab1 bonus66 bonus66b bonus67 AgY bonus69 ufk uc2 Yw bonus67b vc AA0 zero Kw tr de XC den
         exact (Or.inr (Or.inr (Or.inr (Or.inl res))))
       .cases PI
        .have res:=SAq first snd Adh AB3 bonus64 Ab1 bonus66 bonus66b bonus67 AgY bonus69 ufk uc2 Yw bonus67b vc AA0 zero Kw tr de XC den
         exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl res)))))))
        .have res:=Jqw (by trivial) first snd Adh AB3 bonus64 Ab1 bonus66 bonus66b bonus67 AgY bonus69 ufk uc2 Yw bonus67b vc AA0 zero Kw tr de XC den
         exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl res))))))
        .have res:=Jqw (by trivial) first snd Adh AB3 bonus64 Ab1 bonus66 bonus66b bonus67 AgY bonus69 ufk uc2 Yw bonus67b vc AA0 zero Kw tr de XC den
         exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl res))))))
        .have res:=Jqw (by trivial) first snd Adh AB3 bonus64 Ab1 bonus66 bonus66b bonus67 AgY bonus69 ufk uc2 Yw bonus67b vc AA0 zero Kw tr de XC den
         exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl res))))))
 case nr=>
  cases flat
  .have res:=SA7 first snd Adh AB3 bonus64 Ab1 bonus66 bonus66b bonus67 AgY bonus69 ufk uc2 Yw bonus67b vc AA0 zero Kw tr de XC den
   exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl res))))))))))))))))))))))))))
  .cases pure
   .have res:=SA6 first snd Adh AB3 bonus64 Ab1 bonus66 bonus66b bonus67 AgY bonus69 ufk uc2 Yw bonus67b vc AA0 zero Kw tr de XC den
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl res)))))))))))))))))))))))))
   .cases ABP
    .cases even
     .have res:=SA4 first snd Adh AB3 bonus64 Ab1 bonus66 bonus66b bonus67 AgY bonus69 ufk uc2 Yw bonus67b vc AA0 zero Kw tr de XC den
      exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl res)))))))))))))))))))))))
     .cases PI
      .have res:=SA5 first snd Adh AB3 bonus64 Ab1 bonus66 bonus66b bonus67 AgY bonus69 ufk uc2 Yw bonus67b vc AA0 zero Kw tr de XC den
       exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl res))))))))))))))))))))))))
      .have res:=Jqy (by trivial) first snd Adh AB3 bonus64 Ab1 bonus66 bonus66b bonus67 AgY bonus69 ufk uc2 Yw bonus67b vc AA0 zero Kw tr de XC den
       exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl res))))))))))))))))))))))
      .have res:=Jqy (by trivial) first snd Adh AB3 bonus64 Ab1 bonus66 bonus66b bonus67 AgY bonus69 ufk uc2 Yw bonus67b vc AA0 zero Kw tr de XC den
       exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl res))))))))))))))))))))))
      .have res:=Jqy (by trivial) first snd Adh AB3 bonus64 Ab1 bonus66 bonus66b bonus67 AgY bonus69 ufk uc2 Yw bonus67b vc AA0 zero Kw tr de XC den
       exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl res))))))))))))))))))))))
    .cases even
     .have res:=SAx first snd Adh AB3 bonus64 Ab1 bonus66 bonus66b bonus67 AgY bonus69 ufk uc2 Yw bonus67b vc AA0 zero Kw tr de XC den
      exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl res))))))))))))))))
     .cases deeper
      .have res:=SAy first snd Adh AB3 bonus64 Ab1 bonus66 bonus66b bonus67 AgY bonus69 ufk uc2 Yw bonus67b vc AA0 zero Kw tr de XC den
       exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl res)))))))))))))))))
      .cases top
       .cases PI
        .have res:=SA0 first snd Adh AB3 bonus64 Ab1 bonus66 bonus66b bonus67 AgY bonus69 ufk uc2 Yw bonus67b vc AA0 zero Kw tr de XC den
         exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl res))))))))))))))))))
        .have res:=SAz first snd Adh AB3 bonus64 Ab1 bonus66 bonus66b bonus67 AgY bonus69 ufk uc2 Yw bonus67b vc AA0 zero Kw tr de XC den
         exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl res))))))))))))))))))
        .have res:=SA1 first snd Adh AB3 bonus64 Ab1 bonus66 bonus66b bonus67 AgY bonus69 ufk uc2 Yw bonus67b vc AA0 zero Kw tr de XC den
         exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl res)))))))))))))))))))
        .have res:=SA2 first snd Adh AB3 bonus64 Ab1 bonus66 bonus66b bonus67 AgY bonus69 ufk uc2 Yw bonus67b vc AA0 zero Kw tr de XC den
         exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl res))))))))))))))))))))
       .have res:=SA3 first snd Adh AB3 bonus64 Ab1 bonus66 bonus66b bonus67 AgY bonus69 ufk uc2 Yw bonus67b vc AA0 zero Kw tr de XC den
        exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl res)))))))))))))))))))))
 case ns=>
  have res:=SA8 first snd Adh AB3 bonus64 Ab1 bonus66 bonus66b bonus67 AgY bonus69 ufk uc2 Yw bonus67b vc AA0 zero Kw tr de XC den
  exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr res))))))))))))))))))))))))))
set_option maxHeartbeats 1800000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
attribute [local irreducible] LY
private theorem Kj (p:K[X]) (pn:p≠0):KT p≠0:=
  fun z=>pn ((IsFractionRing.injective K[X] E) (by simpa [KT] using z))
private noncomputable def K3 (u:G):Finset L:=
  (ratModel u).num.roots.toFinset∪(ratModel u).denom.roots.toFinset
private theorem K4 (u:E) (un:u≠0) (s:Finset L) (h:K3 (ext u)⊆s):
    (∑ x∈s,ord x (ext u))=Mb u:=by
  rw[ujp _ _ (Finset.subset_union_left.trans h) (Finset.subset_union_right.trans h)]
  exact uec jK u un
set_option maxHeartbeats 2600000
set_option maxRecDepth 5200
theorem Ojk {D:Mt} {s:Ra D}
    {p q:K[X]} {R T:E} (A:Ym s p q R T)
    (B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q)
    (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0) (r:K[X])
    (p2:p^2=(D.gj 2*D.gj 0).derivative)
    (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
    (Rn:R≠0) (Tn:T≠0) (Φn:A.Akq B≠0)
    (norm:(D.f1.map KT).eval (iV s)/KT (D.gj 2)=
     (KT LY)^3*R^4+(KT LY)^4*T^4)
    (width:D.Mg+1-5*wY+2*(D.n0+D.n1)<531403)
    (Kw:∀ i,D.k i<=3)
    (ADn:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
     D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
    {c:Tag} {v w:G} (j:Pass A r c v w) (np:A.P≠0):
    let k:=Mb (udG p q r)-4*(D.n3:ℤ)
    let l:= -Mb (ud5 s q r)
    let Qw:ℤ:=A.secondPhiPoleDegree B
    let i:ℤ:=(D.n0+D.n1:ℕ)
    let a:ℤ:=(D.gj 2).natDegree
    let d:=Mb B.next
    let o:=Mb A.Ow.next
    let b:ℤ:=D.n1
    let z:ℤ:=(uby.Px (D.gj 2)).natDegree
    let y:ℤ:=A.Ow.den.natDegree
    0≤a+k+d+4*i+Mb A.P-2*Qw-z:=by
  let k:=udG p q r
  let u:=ud5 s q r
  let a:=KT (D.gj 2)
  let Φ:=ext (A.Akq B)
  let pΦ:=(ratModel Φ).denom.roots.toFinset
  let Ay0:=K3 (ext k)∪K3 (ext u)
  let BB2:=K3 (ext B.next)∪(K3 (ext A.P)∪K3 (ext a))
  let ADK:=((D.gj 2).map jK).roots.toFinset
  let CNN:=(pΦ∪uil D)∪((ui8 D∪ADK)∪K3 (ext A.Ow.next))
  let den:=KT A.Ow.den
  let Cdi:=K3 (ext den)∪(K3 v∪((K3 (ext R)∪K3 (ext T))∪K3 w))
  let set:=(Ay0∪BB2)∪(CNN∪Cdi)
  have ck:K3 (ext k)⊆set:=
   Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left)
  have cu:K3 (ext u)⊆set:=
   Finset.subset_union_right.trans (Finset.subset_union_left.trans Finset.subset_union_left)
  have cf:K3 (ext B.next)⊆set:=
   Finset.subset_union_left.trans (Finset.subset_union_right.trans Finset.subset_union_left)
  have cp:K3 (ext A.P)⊆set:=Finset.subset_union_left.trans
   (Finset.subset_union_right.trans (Finset.subset_union_right.trans Finset.subset_union_left))
  have ca:K3 (ext a)⊆set:=Finset.subset_union_right.trans
   (Finset.subset_union_right.trans (Finset.subset_union_right.trans Finset.subset_union_left))
  have AtV:CNN⊆set:=Finset.subset_union_left.trans Finset.subset_union_right;have BgG:Cdi⊆set:=Finset.subset_union_right.trans Finset.subset_union_right;have cd:K3 (ext den)⊆set:=Finset.subset_union_left.trans BgG;have cv:K3 v⊆set:=Finset.subset_union_left.trans (Finset.subset_union_right.trans BgG)
  have crt:K3 (ext R)∪K3 (ext T)⊆set:=
   Finset.subset_union_left.trans (Finset.subset_union_right.trans (Finset.subset_union_right.trans BgG))
  have cw:K3 w⊆set:=
   Finset.subset_union_right.trans (Finset.subset_union_right.trans (Finset.subset_union_right.trans BgG))
  have cr:K3 (ext R)⊆set:=Finset.subset_union_left.trans crt;have tsT:=K4 T Tn set (Finset.subset_union_right.trans crt);have rs:=K4 R Rn set cr;have ct:pΦ⊆set:=Finset.subset_union_left.trans (Finset.subset_union_left.trans AtV)
  have cc:uil D⊆set:=Finset.subset_union_right.trans (Finset.subset_union_left.trans AtV);have co:ui8 D∪ADK⊆set:=Finset.subset_union_left.trans (Finset.subset_union_right.trans AtV);have cl:K3 (ext A.Ow.next)⊆set:=Finset.subset_union_right.trans (Finset.subset_union_right.trans AtV);have ks:=K4 k (ukF s p q r p2 q2 r2) set ck
  have us:=K4 u (ukT s p0 q r q2 r2) set cu;have fs:=K4 B.next B.next_ne set cf;have ts:=uxK Φ set ct;have three:=uo9 D Kw set cc
  have slots:=umP D set;have Ay7:=K4 a (Kj _ D.ucc) set ca
  have BbB:(∑ x∈set,ord x (ext a))=((D.gj 2).natDegree:ℤ):=by
   dsimp only[a] at Ay7
   rw[AAJ] at Ay7
   exact Ay7
  let z:ℤ:=(uby.Px (D.gj 2)).natDegree
  let odd (x:L):=ord x (ext a)%2
  have Ar7:(∑ x∈set,odd x)=z:=by
   have h:=unq jK (D.gj 2) D.ucc set
    (Finset.subset_union_right.trans co)
   unfold z
   rw[h,Nat.cast_sum]
   apply Finset.sum_congr rfl
   intro x _
   dsimp only[odd,a]
   rw[ucj];omega
  let b:=uem D
  have bs:(∑ x∈set,b x)=(D.n1:ℤ):=urE D set (Finset.subset_union_left.trans co);have ls:=K4 A.Ow.next A.Ow.next_ne _ cl
  let Qw (x:L):=((-ord x Φ).toNat:ℤ)
  have zs:(∑ x∈set,Qw x)=((A.secondPhiPoleDegree B):ℤ):=by
   dsimp only[Qw]
   rw[<-Nat.cast_sum,ts]
   rfl
  have pn (x:L):Qw x=max 0 (-ord x Φ):=by dsimp only[Qw];omega
  let val (x:L):=ord x (ext k)-4*udQ D x
  have vs:(∑ x∈set,val x)=Mb k-4*(D.n3:ℤ):=by
   dsimp only[val]
   rw[Finset.sum_sub_distrib,<-Finset.mul_sum,ks,three]
  have ds:(∑ x∈set,ord x (ext den))=(A.Ow.den.natDegree:ℤ):=by
   have h:=K4 den (Kj _ A.Ow.ASI) set cd
   dsimp only[den] at h
   rwa [AAJ] at h
  have dv:(∑ x∈set,ord x v)=Mb v:=
   ujp v set (Finset.subset_union_left.trans cv) (Finset.subset_union_right.trans cv)
  have dw:(∑ x∈set,ord x w)=Mb w:=
   ujp w set (Finset.subset_union_left.trans cw) (Finset.subset_union_right.trans cw)
  have ps:(∑ x∈set,ord x (ext A.P))=Mb A.P:=by
   by_cases h:A.P=0
   .rw[ujp _ _ (Finset.subset_union_left.trans cp) (Finset.subset_union_right.trans cp),
      h,map_zero]
    simp[Mb]
   exact K4 A.P h set cp
  have row (x:L) (_:x∈set):0≤ord x (ext a)+val x+ord x (ext B.next)+4*oM D x+ord x (ext A.P)-2*Qw x-odd x:=by
   obtain ⟨e,m,KZ,me,loc66,BhY,pol74,FWN,joint74,Bmq⟩:=LYa A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm
     (A.uln B bn width).1 (A.FWo bn width).1 Kw ADn x j
   have cz:c.zero=false:=Bool.eq_false_iff.mpr (fun KG=>np (j.oY.mp KG))
   rw[pn]
   exact Ci0 cz Bmq pol74 (joint74 np).2.2.2.1
  have RA:=Finset.sum_nonneg row
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,BbB,vs,fs,ps,zs,Ar7] at RA
  apply RA.trans
  gcongr
theorem Rpl {D:Mt} {s:Ra D}
    {p q:K[X]} {R T:E} (A:Ym s p q R T)
    (B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q)
    (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0) (r:K[X])
    (p2:p^2=(D.gj 2*D.gj 0).derivative)
    (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
    (Rn:R≠0) (Tn:T≠0) (Φn:A.Akq B≠0)
    (norm:(D.f1.map KT).eval (iV s)/KT (D.gj 2)=
     (KT LY)^3*R^4+(KT LY)^4*T^4)
    (width:D.Mg+1-5*wY+2*(D.n0+D.n1)<531403)
    (Kw:∀ i,D.k i<=3)
    (ADn:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
     D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
    {c:Tag} {v w:G} (j:Pass A r c v w):
    let k:=Mb (udG p q r)-4*(D.n3:ℤ)
    let l:= -Mb (ud5 s q r)
    let Qw:ℤ:=A.secondPhiPoleDegree B
    let i:ℤ:=(D.n0+D.n1:ℕ)
    let a:ℤ:=(D.gj 2).natDegree
    let d:=Mb B.next
    let o:=Mb A.Ow.next
    let b:ℤ:=D.n1
    let z:ℤ:=(uby.Px (D.gj 2)).natDegree
    let y:ℤ:=A.Ow.den.natDegree
    0<=ufS c k l Qw a d o z i b y (Mb A.P) (Mb R) D.n3 (Mb T)
     (c.kM.Kw ((Ym.Aaa D s-2097152)/2+2*Mb T) (height A) (Mb R))
     (c.limit (Ym.Aaa D s) (distance A) (height A)):=by
  let k:=udG p q r
  let u:=ud5 s q r
  let a:=KT (D.gj 2)
  let Φ:=ext (A.Akq B)
  let pΦ:=(ratModel Φ).denom.roots.toFinset
  let Ay0:=K3 (ext k)∪K3 (ext u)
  let BB2:=K3 (ext B.next)∪(K3 (ext A.P)∪K3 (ext a))
  let ADK:=((D.gj 2).map jK).roots.toFinset
  let CNN:=(pΦ∪uil D)∪((ui8 D∪ADK)∪K3 (ext A.Ow.next))
  let den:=KT A.Ow.den
  let Cdi:=K3 (ext den)∪(K3 v∪((K3 (ext R)∪K3 (ext T))∪K3 w))
  let set:=(Ay0∪BB2)∪(CNN∪Cdi)
  have ck:K3 (ext k)⊆set:=
   Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left)
  have cu:K3 (ext u)⊆set:=
   Finset.subset_union_right.trans (Finset.subset_union_left.trans Finset.subset_union_left)
  have cf:K3 (ext B.next)⊆set:=
   Finset.subset_union_left.trans (Finset.subset_union_right.trans Finset.subset_union_left)
  have cp:K3 (ext A.P)⊆set:=Finset.subset_union_left.trans
   (Finset.subset_union_right.trans (Finset.subset_union_right.trans Finset.subset_union_left))
  have ca:K3 (ext a)⊆set:=Finset.subset_union_right.trans
   (Finset.subset_union_right.trans (Finset.subset_union_right.trans Finset.subset_union_left))
  have AtV:CNN⊆set:=Finset.subset_union_left.trans Finset.subset_union_right;have BgG:Cdi⊆set:=Finset.subset_union_right.trans Finset.subset_union_right;have cd:K3 (ext den)⊆set:=Finset.subset_union_left.trans BgG;have cv:K3 v⊆set:=Finset.subset_union_left.trans (Finset.subset_union_right.trans BgG)
  have crt:K3 (ext R)∪K3 (ext T)⊆set:=
   Finset.subset_union_left.trans (Finset.subset_union_right.trans (Finset.subset_union_right.trans BgG))
  have cw:K3 w⊆set:=
   Finset.subset_union_right.trans (Finset.subset_union_right.trans (Finset.subset_union_right.trans BgG))
  have cr:K3 (ext R)⊆set:=Finset.subset_union_left.trans crt;have tsT:=K4 T Tn set (Finset.subset_union_right.trans crt);have rs:=K4 R Rn set cr;have ct:pΦ⊆set:=Finset.subset_union_left.trans (Finset.subset_union_left.trans AtV)
  have cc:uil D⊆set:=Finset.subset_union_right.trans (Finset.subset_union_left.trans AtV);have co:ui8 D∪ADK⊆set:=Finset.subset_union_left.trans (Finset.subset_union_right.trans AtV);have cl:K3 (ext A.Ow.next)⊆set:=Finset.subset_union_right.trans (Finset.subset_union_right.trans AtV);have ks:=K4 k (ukF s p q r p2 q2 r2) set ck
  have us:=K4 u (ukT s p0 q r q2 r2) set cu;have fs:=K4 B.next B.next_ne set cf;have ts:=uxK Φ set ct;have three:=uo9 D Kw set cc
  have slots:=umP D set;have Ay7:=K4 a (Kj _ D.ucc) set ca
  have BbB:(∑ x∈set,ord x (ext a))=((D.gj 2).natDegree:ℤ):=by
   dsimp only[a] at Ay7
   rw[AAJ] at Ay7
   exact Ay7
  let z:ℤ:=(uby.Px (D.gj 2)).natDegree
  let odd (x:L):=ord x (ext a)%2
  have Ar7:(∑ x∈set,odd x)=z:=by
   have h:=unq jK (D.gj 2) D.ucc set
    (Finset.subset_union_right.trans co)
   unfold z
   rw[h,Nat.cast_sum]
   apply Finset.sum_congr rfl
   intro x _
   dsimp only[odd,a]
   rw[ucj];omega
  let b:=uem D
  have bs:(∑ x∈set,b x)=(D.n1:ℤ):=urE D set (Finset.subset_union_left.trans co);have ls:=K4 A.Ow.next A.Ow.next_ne _ cl
  let Qw (x:L):=((-ord x Φ).toNat:ℤ)
  have zs:(∑ x∈set,Qw x)=((A.secondPhiPoleDegree B):ℤ):=by
   dsimp only[Qw]
   rw[<-Nat.cast_sum,ts]
   rfl
  have pn (x:L):Qw x=max 0 (-ord x Φ):=by dsimp only[Qw];omega
  let val (x:L):=ord x (ext k)-4*udQ D x
  have vs:(∑ x∈set,val x)=Mb k-4*(D.n3:ℤ):=by
   dsimp only[val]
   rw[Finset.sum_sub_distrib,<-Finset.mul_sum,ks,three]
  have ds:(∑ x∈set,ord x (ext den))=(A.Ow.den.natDegree:ℤ):=by
   have h:=K4 den (Kj _ A.Ow.ASI) set cd
   dsimp only[den] at h
   rwa [AAJ] at h
  have dv:(∑ x∈set,ord x v)=Mb v:=
   ujp v set (Finset.subset_union_left.trans cv) (Finset.subset_union_right.trans cv)
  have dw:(∑ x∈set,ord x w)=Mb w:=
   ujp w set (Finset.subset_union_left.trans cw) (Finset.subset_union_right.trans cw)
  have ps:(∑ x∈set,ord x (ext A.P))=Mb A.P:=by
   by_cases h:A.P=0
   .rw[ujp _ _ (Finset.subset_union_left.trans cp) (Finset.subset_union_right.trans cp),
      h,map_zero]
    simp[Mb]
   exact K4 A.P h set cp
  have row (x:L) (_:x∈set):
    0<=ufS c (val x) (-ord x (ext u)) (Qw x) (ord x (ext a)) (ord x (ext B.next))
     (ord x (ext A.Ow.next)) (odd x) (oM D x) (b x) (ord x (ext den))
     (ord x (ext A.P)) (ord x (ext R)) (udQ D x) (ord x (ext T)) (ord x v) (ord x w):=by
   obtain ⟨e,m,KZ,Bmq⟩:=site A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width Kw ADn x j
   rw[pn]
   exact IAr Bmq (AAo A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width Kw ADn x j)
  have cost:=Finset.sum_nonneg row;have form:=SKS c set val (fun x=> -ord x (ext u)) Qw (fun x=>ord x (ext a))
     (fun x=>ord x (ext B.next)) (fun x=>ord x (ext A.Ow.next)) odd (oM D) b
     (fun x=>ord x (ext den)) (fun x=>ord x (ext A.P)) (fun x=>ord x (ext R)) (udQ D)
     (fun x=>ord x (ext T)) (fun x=>ord x v) (fun x=>ord x w)
  rw[form,vs,Finset.sum_neg_distrib,us,zs,BbB,fs,ls,Ar7,bs,ds,ps,rs,three,tsT,dv,dw] at cost
  exact SKR _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cost slots j.vc j.lc
end
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Ym
open Polynomial ubl ubY ucB ucP
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 850000
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
variable {D:Mt} {s:Ra D} {p q:K[X]} {R T:E}
private theorem L5 (v:K[X]) (vn:v≠0):KT v≠0:=
 fun z=>vn ((IsFractionRing.injective K[X] E) (by simpa using z))
theorem Sxw (A:Ym s p q R T)
  (B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q)
  (bn:D.gj 1≠0) (hp:A.P=0):
  ((D.gj 2).natDegree:ℤ)+((D.gj 1).natDegree-2097152:ℤ)=
   3*Mb A.Ow.next-2*Mb B.next:=by
 obtain ⟨k,kn,_,_,_,hy,_⟩:=A.u1t B hp
 have mn:LY≠0:=by
  intro z;have h:=udu;rw[z,natDegree_zero] at h;omega
 have yn:KT A.Y≠0:=
  L5 _ (uic (c:=C A.eta) A.Ow.coprime).ne_zero
 have fn:udN D=A.Ow.next^2*KT A.Y:=A.Ow.factor
 have degree:=congrArg Mb fn
 unfold udN at degree
 rw[ufz (L5 _ (mul_ne_zero D.ucc bn)) (L5 _ mn),
   uc8 (pow_ne_zero 2 A.Ow.next_ne) yn,udA A.Ow.next_ne,
   AAJ,natDegree_mul D.ucc bn,AAJ,udu] at degree
 have snd:=B.factor
 rw[hy,map_mul,map_pow] at snd
 have sec:=congrArg Mb snd
 have cn:=L5 _ (C_ne_zero.mpr kn)
 rw[uc8 (pow_ne_zero 2 B.next_ne) (mul_ne_zero (pow_ne_zero 4 cn) yn),
  uc8 (pow_ne_zero 4 cn) yn,udA B.next_ne,
  udA cn,AAJ,natDegree_C] at sec
 omega
end ProximityPrize.SubmissionBinaryLower.ubQ.Ym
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
attribute [local irreducible] LY
private theorem nz (p:K[X]) (pn:p≠0):KT p≠0:=
 fun z=>pn ((IsFractionRing.injective K[X] E) (by simpa [KT] using z))
theorem SSR {D:Mt}
  (s:Ra D) (p0:s.P0≠0)
  (p q r:K[X]) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (On:ABB (udN D)≠0)
  (R T:E) (Tn:T≠0) (norm:(D.f1.map KT).eval (iV s)/KT (D.gj 2)=
   (KT LY)^3*R^4+(KT LY)^4*T^4)
  (A:Ym s p q R T)
  (B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q)
  (Φn:A.Akq B≠0)
  (width:D.Mg+1-5*wY+2*(D.n0+D.n1)<531403)
  (CjH:1000*((D.Mg:ℤ)-5242874)+1360*((D.n0+D.n1:ℕ):ℤ)<334947001+1053*(D.n3:ℤ))
  (u1B:1000*((D.Mg:ℤ)-5242874)+1300*(2*(D.n0:ℤ)+(D.n1:ℤ))<=318958000+1197*(D.n3:ℤ))
  (a4:1000000*((D.Mg:ℤ)-5242874)+2294668*(D.n0:ℤ)+1147192*(D.n1:ℤ)-1103801*(D.n3:ℤ)-96674*((uby.Px (D.gj 2)).natDegree:ℤ)<287576000000)
  (eft:1000000*((D.Mg:ℤ)-5242874)+1978040*(D.n0:ℤ)+988800*(D.n1:ℤ)-987960*(D.n3:ℤ)-163660*((uby.Px (D.gj 2)).natDegree:ℤ)<274041000000)
  (qat:1000000*((D.Mg:ℤ)-5242874)+2231880*(D.n0:ℤ)+1115773*(D.n1:ℤ)-1113741*(D.n3:ℤ)-115585*((uby.Px (D.gj 2)).natDegree:ℤ)<283415000000)
  (h26:((ucu.sK D:ℤ)+3*(D.n3:ℤ)<=289412/\1787065694<((D.Mg:ℤ)-5242874)+3288*((uby.Px (D.gj 2)).natDegree:ℤ)+2770*((D.n0:ℤ)+(D.n1:ℤ))+66*(D.n3:ℤ)+2770*(ucu.sK D:ℤ))\/1000000*((D.Mg:ℤ)-5242874)+2438450*(D.n0:ℤ)+1219161*(D.n1:ℤ)-1153087*(D.n3:ℤ)-81240*((uby.Px (D.gj 2)).natDegree:ℤ)<294334364934)
  (EIz:1000000000*((D.Mg:ℤ)-5242874)+2246651244*(D.n0:ℤ)+1123188082*(D.n1:ℤ)-1097591944*(D.n3:ℤ)+68343*(ucu.sK D:ℤ)-110896016*((uby.Px (D.gj 2)).natDegree:ℤ)<283637019468858)
  (EZj:1000000000*((D.Mg:ℤ)-5242874)+2223964814*(D.n0:ℤ)+1111842735*(D.n1:ℤ)-1083104381*(D.n3:ℤ)+73460*(ucu.sK D:ℤ)-110696827*((uby.Px (D.gj 2)).natDegree:ℤ)<283350877644621)
  (EZk:1000000000*((D.Mg:ℤ)-5242874)+2189912031*(D.n0:ℤ)+1094808402*(D.n1:ℤ)-1075363045*(D.n3:ℤ)+67521*(ucu.sK D:ℤ)-116731495*((uby.Px (D.gj 2)).natDegree:ℤ)<281893760098114)
  (EZm:1000000000*((D.Mg:ℤ)-5242874)+1745290501*(D.n0:ℤ)+860744369*(D.n1:ℤ)-904078446*(D.n3:ℤ)-22928456*(ucu.sK D:ℤ)-209346728*((uby.Px (D.gj 2)).natDegree:ℤ)<267466372316496)
  (Eto:1000000000*((D.Mg:ℤ)-5242874)+2310488046*(D.n0:ℤ)+1155108769*(D.n1:ℤ)-1107094153*(D.n3:ℤ)+14742103*(ucu.sK D:ℤ)-94208102*((uby.Px (D.gj 2)).natDegree:ℤ)<287995171436508)
  (EZl:1000000000*((D.Mg:ℤ)-5242874)+2301585446*(D.n0:ℤ)+1150674946*(D.n1:ℤ)-1097206117*(D.n3:ℤ)+91574*(ucu.sK D:ℤ)-94301310*((uby.Px (D.gj 2)).natDegree:ℤ)<287909382506373)
  (EZn:1000000000*((D.Mg:ℤ)-5242874)+2383658936*(D.n0:ℤ)+1191724540*(D.n1:ℤ)-1133920972*(D.n3:ℤ)+88614*(ucu.sK D:ℤ)-87274424*((uby.Px (D.gj 2)).natDegree:ℤ)<291000183861883)
  (EZo:1000000000*((D.Mg:ℤ)-5242874)+1997652168*(D.n0:ℤ)+998622254*(D.n1:ℤ)-996276035*(D.n3:ℤ)+26503*(ucu.sK D:ℤ)-154708126*((uby.Px (D.gj 2)).natDegree:ℤ)<274736413400806)
  (EZp:1000000000*((D.Mg:ℤ)-5242874)+2028550398*(D.n0:ℤ)+1014078844*(D.n1:ℤ)-1011340558*(D.n3:ℤ)+31945*(ucu.sK D:ℤ)-149351425*((uby.Px (D.gj 2)).natDegree:ℤ)<275642756071740)
  (DFE:0<=281972834250+(-1000000)*((D.Mg:ℤ)-5242874)+1059403*(D.n3:ℤ)+116374*((uby.Px (D.gj 2)).natDegree:ℤ)+(-2170494)*(D.n0:ℤ)+(-1085083)*(D.n1:ℤ))
  (Eai:0<=280249856897+(-1000000)*((D.Mg:ℤ)-5242874)+1080019*(D.n3:ℤ)+124132*((uby.Px (D.gj 2)).natDegree:ℤ)+(-2149203)*(D.n0:ℤ)+(-1074423)*(D.n1:ℤ))
  (GY5:(0<=-574241068+1*((D.Mg:ℤ)-5242874)+2122*(D.n0:ℤ)+2122*(D.n1:ℤ)+1952*(D.n3:ℤ)+2074*(ucu.sK D:ℤ)+2973*((uby.Px (D.gj 2)).natDegree:ℤ)\/0<=272311285775519+(-1000000000)*((D.Mg:ℤ)-5242874)+(-1919898428)*(D.n0:ℤ)+(-959314212)*(D.n1:ℤ)+959276640*(D.n3:ℤ)+599884*(ucu.sK D:ℤ)+171411608*((uby.Px (D.gj 2)).natDegree:ℤ)))
  (GY6:(0<=-525949284+1*((D.Mg:ℤ)-5242874)+2090*(D.n0:ℤ)+2090*(D.n1:ℤ)+1928*(D.n3:ℤ)+2040*(ucu.sK D:ℤ)+2963*((uby.Px (D.gj 2)).natDegree:ℤ)\/0<=271778865693273+(-1000000000)*((D.Mg:ℤ)-5242874)+(-1901719224)*(D.n0:ℤ)+(-949727848)*(D.n1:ℤ)+951163660*(D.n3:ℤ)+1565815*(ucu.sK D:ℤ)+175321543*((uby.Px (D.gj 2)).natDegree:ℤ)))
  (EYb:(0<=-1241436141+((D.Mg:ℤ)-5242874)+530*(D.n3:ℤ)+1576*(ucu.sK D:ℤ)+2510*((uby.Px (D.gj 2)).natDegree:ℤ)+2238*(D.n0:ℤ)+2238*(D.n1:ℤ)\/0<=288867162649398+(-1000000000)*((D.Mg:ℤ)-5242874)+1097861693*(D.n3:ℤ)+(-19751674)*(ucu.sK D:ℤ)+91522917*((uby.Px (D.gj 2)).natDegree:ℤ)+(-2312719386)*(D.n0:ℤ)+(-1156215107)*(D.n1:ℤ)))
  (Hac:(0<=-1301186055+((D.Mg:ℤ)-5242874)+504*(D.n3:ℤ)+1674*(ucu.sK D:ℤ)+2622*((uby.Px (D.gj 2)).natDegree:ℤ)+2330*(D.n0:ℤ)+2330*(D.n1:ℤ)\/0<=289093055323824+(-1000000000)*((D.Mg:ℤ)-5242874)+1101088056*(D.n3:ℤ)+(-19823068)*(ucu.sK D:ℤ)+90825385*((uby.Px (D.gj 2)).natDegree:ℤ)+(-2320632483)*(D.n0:ℤ)+(-1160179016)*(D.n1:ℤ)))
  (GSQ:1000000*((D.Mg:ℤ)-5242874)+1924341*(D.n0:ℤ)+961526*(D.n1:ℤ)-961668*(D.n3:ℤ)-592*(ucu.sK D:ℤ)-171022*((uby.Px (D.gj 2)).natDegree:ℤ)<272428344348)
  (GUW:1000000*((D.Mg:ℤ)-5242874)+1980449*(D.n0:ℤ)+989979*(D.n1:ℤ)-989228*(D.n3:ℤ)+11*(ucu.sK D:ℤ)-163876*((uby.Px (D.gj 2)).natDegree:ℤ)<273849043895)
  (Fkr:1000000*((D.Mg:ℤ)-5242874)+2282276*(D.n0:ℤ)+1140995*(D.n1:ℤ)-1098913*(D.n3:ℤ)-99221*((uby.Px (D.gj 2)).natDegree:ℤ)+95*(ucu.sK D:ℤ)<286427429033)
  (FkF:(0<=283414097943-1000000*((D.Mg:ℤ)-5242874)+1112974*(D.n3:ℤ)+110522*((uby.Px (D.gj 2)).natDegree:ℤ)-2228049*(D.n0:ℤ)-1113873*(D.n1:ℤ)-92*(ucu.sK D:ℤ)\/0<=-1304178515+2796*((uby.Px (D.gj 2)).natDegree:ℤ)+2400*((D.n0:ℤ)+(D.n1:ℤ))-414*(D.n3:ℤ)+2398*(ucu.sK D:ℤ)\/0<=-1304178516+2795*((uby.Px (D.gj 2)).natDegree:ℤ)+((D.Mg:ℤ)-5242874)+2400*((D.n0:ℤ)+(D.n1:ℤ))-414*(D.n3:ℤ)+2398*(ucu.sK D:ℤ)))
  (GST:1000000*((D.Mg:ℤ)-5242874)+2062239*(D.n0:ℤ)+1030870*(D.n1:ℤ)-1026443*(D.n3:ℤ)+42*(ucu.sK D:ℤ)-145541*((uby.Px (D.gj 2)).natDegree:ℤ)<276502747430)
  (FIB:0<=289807212048+(-1000000)*((D.Mg:ℤ)-5242874)+1087569*(D.n3:ℤ)+89769*((uby.Px (D.gj 2)).natDegree:ℤ)+(-2308008)*(D.n0:ℤ)+(-1153875)*(D.n1:ℤ))
  (Kw:∀ i,D.k i<=3)
  (ADn:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0):
 299336*1000000<=1000000*((D.Mg:ℤ)-5242874)+2436490*(D.n0:ℤ)+1218181*(D.n1:ℤ)-
   1087331*(D.n3:ℤ)-67688*((uby.Px (D.gj 2)).natDegree:ℤ) \/
 301874*1000000<=1000000*((D.Mg:ℤ)-5242874)+2490636*(D.n0:ℤ)+1245221*(D.n1:ℤ)-
   1108016*(D.n3:ℤ)-63613*((uby.Px (D.gj 2)).natDegree:ℤ) \/
 280138*1000000<=1000000*((D.Mg:ℤ)-5242874)+2157363*(D.n0:ℤ)+1078506*(D.n1:ℤ)-
   1072975*(D.n3:ℤ)-131578*((uby.Px (D.gj 2)).natDegree:ℤ)+63*(ucu.sK D:ℤ) \/
 283796*1000000<=1000000*((D.Mg:ℤ)-5242874)+2244772*(D.n0:ℤ)+1122289*(D.n1:ℤ)-
   1101832*(D.n3:ℤ)-109671*((uby.Px (D.gj 2)).natDegree:ℤ)+128*(ucu.sK D:ℤ) \/
 284810*1000000<=1000000*((D.Mg:ℤ)-5242874)+2280921*(D.n0:ℤ)+1140374*(D.n1:ℤ)-
   1126357*(D.n3:ℤ)-109203*((uby.Px (D.gj 2)).natDegree:ℤ)+126*(ucu.sK D:ℤ) \/
 285002*1000000<=1000000*((D.Mg:ℤ)-5242874)+2284487*(D.n0:ℤ)+1142110*(D.n1:ℤ)-
   1125920*(D.n3:ℤ)-108072*((uby.Px (D.gj 2)).natDegree:ℤ)+117*(ucu.sK D:ℤ) \/
 287047*1000000<=1000000*((D.Mg:ℤ)-5242874)+2316888*(D.n0:ℤ)+1158323*(D.n1:ℤ)-
   1124016*(D.n3:ℤ)-98910*((uby.Px (D.gj 2)).natDegree:ℤ)+129*(ucu.sK D:ℤ) \/
 296483*1000000<=1000000*((D.Mg:ℤ)-5242874)+2460846*(D.n0:ℤ)+1230349*(D.n1:ℤ)-
   1146553*(D.n3:ℤ)-75293*((uby.Px (D.gj 2)).natDegree:ℤ)+144*(ucu.sK D:ℤ) \/
 285071*1000000<=1000000*((D.Mg:ℤ)-5242874)+2276421*(D.n0:ℤ)+1138094*(D.n1:ℤ)-
   1113172*(D.n3:ℤ)-105408*((uby.Px (D.gj 2)).natDegree:ℤ)+125*(ucu.sK D:ℤ) \/
 298003*1000000<=1000000*((D.Mg:ℤ)-5242874)+2478426*(D.n0:ℤ)+1239127*(D.n1:ℤ)-
   1147673*(D.n3:ℤ)-72576*((uby.Px (D.gj 2)).natDegree:ℤ)+22780*(ucu.sK D:ℤ) \/
 295767*1000000<=1000000*((D.Mg:ℤ)-5242874)+2434298*(D.n0:ℤ)+1217079*(D.n1:ℤ)-
   1122903*(D.n3:ℤ)-74742*((uby.Px (D.gj 2)).natDegree:ℤ)+31034*(ucu.sK D:ℤ) \/
 279377*1000000<=1000000*((D.Mg:ℤ)-5242874)+2137647*(D.n0:ℤ)+1068663*(D.n1:ℤ)-
   1070781*(D.n3:ℤ)-129025*((uby.Px (D.gj 2)).natDegree:ℤ)+104*(ucu.sK D:ℤ) \/
 301918*1000000<=1000000*((D.Mg:ℤ)-5242874)+2521551*(D.n0:ℤ)+1260696*(D.n1:ℤ)-
   1162101*(D.n3:ℤ)-67279*((uby.Px (D.gj 2)).natDegree:ℤ)+146*(ucu.sK D:ℤ) \/
 294189*1000000<=1000000*((D.Mg:ℤ)-5242874)+2409906*(D.n0:ℤ)+1204858*(D.n1:ℤ)-
   1123419*(D.n3:ℤ)-78860*((uby.Px (D.gj 2)).natDegree:ℤ)+147*(ucu.sK D:ℤ) \/
 290794*1000000<=1000000*((D.Mg:ℤ)-5242874)+2355789*(D.n0:ℤ)+1177788*(D.n1:ℤ)-
   1116839*(D.n3:ℤ)-87874*((uby.Px (D.gj 2)).natDegree:ℤ)+139*(ucu.sK D:ℤ) \/
 291180*1000000<=1000000*((D.Mg:ℤ)-5242874)+2350477*(D.n0:ℤ)+1175133*(D.n1:ℤ)-
   1103560*(D.n3:ℤ)-85519*((uby.Px (D.gj 2)).natDegree:ℤ)+146*(ucu.sK D:ℤ) \/
 296003*1000000<=1000000*((D.Mg:ℤ)-5242874)+2446384*(D.n0:ℤ)+1223102*(D.n1:ℤ)-
   1143624*(D.n3:ℤ)-74742*((uby.Px (D.gj 2)).natDegree:ℤ)+147*(ucu.sK D:ℤ) \/
 289742*1000000<=1000000*((D.Mg:ℤ)-5242874)+2325379*(D.n0:ℤ)+1162566*(D.n1:ℤ)-
   1100485*(D.n3:ℤ)-89951*((uby.Px (D.gj 2)).natDegree:ℤ)+135*(ucu.sK D:ℤ) \/
 294832*1000000<=1000000*((D.Mg:ℤ)-5242874)+2418879*(D.n0:ℤ)+1209322*(D.n1:ℤ)-
   1118652*(D.n3:ℤ)-76475*((uby.Px (D.gj 2)).natDegree:ℤ)+30003*(ucu.sK D:ℤ) \/
 289270*1000000<=1000000*((D.Mg:ℤ)-5242874)+2336795*(D.n0:ℤ)+1168273*(D.n1:ℤ)-
   1114047*(D.n3:ℤ)-90374*((uby.Px (D.gj 2)).natDegree:ℤ)+119*(ucu.sK D:ℤ):=by
 let t:ℤ:=(D.Mg:ℤ)-5242874
 let l:ℤ:=(D.n0+D.n1:ℕ)
 let a:ℤ:=(D.gj 2).natDegree
 let h:ℤ:=((D.gj 1).natDegree:ℤ)-2097152
 let Kd:=udG p q r
 let k:=Mb Kd
 let AS6:=KT q*ud5 s q r
 let e:=Mb AS6
 let ε:=max 0 (Mb (iV s)-wY)
 let φ:=Mb (ABB (udN D))
 let ρ:=Mb R
 let AHl:=Mb A.Ow.next
 let dy:ℤ:=A.Ow.den.natDegree
 let dz:ℤ:=max B.num.natDegree B.den.natDegree
 let AHT:=Mb B.next
 let dp:=Mb A.P
 let fo:=Mb (ABB A.Ow.next)
 let Qw:ℤ:=A.secondPhiPoleDegree B
 let z:ℤ:=(uby.Px (D.gj 2)).natDegree
 have bn:D.gj 1≠0:=fun z=>p0 (ICp s z)
 have w0:5242874<=D.Mg:=by
  have h:=D.ARc
  change 5242875<=D.Mg+1 at h
  omega
 have w:(wY:ℤ)=1048575:=by decide
 have CE8:=utm bn q qn q2 width On
 have uN:=ukT s p0 q r q2 r2
 have kN:Kd≠0:=ukF s p q r p2 q2 r2
 have EN:AS6≠0:=mul_ne_zero (nz _ qn) uN
 have Ba9:2*φ+ε+3<=2*t:=by
  have u:=u2V s 2 1 q qn q2
  change 2*(q.natDegree:ℤ)+ε<=2*(D.Mg:ℤ)+1-2*(2:ℤ)*wY-2*(1:ℤ)*wY-2*wY at u
  change (q.natDegree:ℤ)=1048576+φ at CE8
  unfold t
  omega
 have US:k+ε+5<=2*t:=by
  have h:=u4z s kN p2 q2 r2
  change k+ε+5<=2*((D.Mg:ℤ)+1-5242875) at h
  unfold t
  omega
 have AY6:φ=AHl+2*dy:=by
  have eq:=congrArg Mb A.Ow.odd_eq
  have dn:=nz _ A.Ow.ASI
  rw[uc8 A.Ow.next_ne (pow_ne_zero _ dn),udA dn,AAJ] at eq
  exact eq
 have BT4:a<=t:=by
  have e:=D.uh3 2
  change (D.gj 2).natDegree<=D.Mg+1-5242875 at e
  unfold a t
  omega
 have DeM:h+2<=t:=by
  have e:=D.uh3 1
  change (D.gj 1).natDegree<=D.Mg+1-3145725 at e
  unfold h t
  omega
 have ⟨Rn,Rlo⟩:=Jpd s p0 bn p q r qn p2 q2 r2 R T Tn norm Kw CjH
 have HmE:524288+4*(D.n3:ℤ)<=ρ+k+3*l:=Rlo
 have K9: -Mb (A.Akq B)<=Qw:=by
  let Φ:=extend (algebraMap K (AlgebraicClosure K)) (A.Akq B)
  rw[<-uec (algebraMap K (AlgebraicClosure K)) _ Φn]
  change -(((ratModel Φ).num.natDegree:ℤ)-(ratModel Φ).denom.natDegree)<=
   ((ratModel Φ).denom.natDegree:ℤ)
  have n0:0<=((ratModel Φ).num.natDegree:ℤ):=by positivity
  linarith only[n0]
 have L6:2097152-Ym.Aaa D s-4*dz<=4*Qw:=by
  have h:=A.Skq B Tn Φn norm
  change 2097152-Ym.Aaa D s-4*dz<= -4*Mb (A.Akq B) at h
  linarith only[h,K9]
 have DZF:4*dz+2*AHT<=AHl:=A.Skn B
 have XC:(1048576+φ)-e= -Mb (ud5 s q r):=by
  unfold e AS6
  rw[uc8 (nz _ qn) uN,AAJ,CE8]
  ring
 have finite:=SSE A B p0 bn qn r p2 q2 r2 Rn Tn Φn
  norm width Kw ADn
 have polar:(e<=k\/e<=2*a+4*ρ)/\(2*a+4*ρ<=k\/2*a+4*ρ<=e):=by
  let b:=KT (C (LY.coeff 1))*(KT (D.gj 2))^2*R^4
  have cn':=nz _ (C_ne_zero.mpr ue4.2.1)
  have an:=nz _ D.ucc
  have rel:AS6=Kd+b:=utn s p q r p2 q2 r2 R T norm
  have Ec8:Mb b=2*a+4*ρ:=by
   unfold b
   rw[uc8 (mul_ne_zero cn' (pow_ne_zero _ an)) (pow_ne_zero _ Rn),
    uc8 cn' (pow_ne_zero _ an),udA an,udA Rn,
    AAJ,AAJ,natDegree_C]
   push_cast
   simp only[a,ρ,zero_add]
  have hd:=ukm (rel ▸ EN)
  rw[<-rel,Ec8] at hd
  have bn':b≠0:=mul_ne_zero (mul_ne_zero cn' (pow_ne_zero 2 an)) (pow_ne_zero 4 Rn)
  have rev:b=AS6+Kd:=by
   rw[rel,add_comm Kd b,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have hr:=ukm (rev ▸ bn')
  rw[<-rev,Ec8] at hr
  exact ⟨le_max_iff.mp hd,(le_max_iff.mp hr).symm⟩
 have comp:=G3P s q r qn uN CE8 (H9Y s r r2)
 have IFW:z<=a:=by
  obtain ⟨g,gn,_,fact⟩:=udk.u6m (D.gj 2) D.ucc
  have hdn:uby.Px (D.gj 2)≠0:=
   fun h=>D.ucc (by simpa [h] using fact.symm)
  have hd:=congrArg Polynomial.natDegree fact
  rw[Polynomial.natDegree_mul gn hdn] at hd
  unfold z
  unfold a
  omega
 have AjB:2*φ+1<=a+h:=by
  have dep:(D.gj 2*D.gj 1).derivative≠0:=by rw[<-q2];exact pow_ne_zero _ qn
  have deg:=natDegree_derivative_lt (fun z=>dep (derivative_of_natDegree_zero z))
  rw[<-q2,natDegree_pow,natDegree_mul D.ucc bn] at deg
  change (q.natDegree:ℤ)=1048576+φ at CE8
  unfold a h
  omega
 have extra:(1048576+φ)-e+2*Qw+AHl-2*AHT<=3*k+10*l-12*(D.n3:ℤ)+a-z:=by
  rw[XC]
  exact finite.2.1
 have od:=congrArg Mb B.odd_eq
 have dn:=nz _ B.ASI
 rw[uc8 B.next_ne (pow_ne_zero _ dn),udA dn,AAJ] at od
 have den:fo<=AHT+2*dz:=by
  change fo=AHT+2*(B.den.natDegree:ℤ) at od
  have le:(B.den.natDegree:ℤ)<=dz:=by unfold dz;exact_mod_cast le_max_right _ _
  omega
 have ZU:Ym.Aaa D s-2097152<4*ρ:=by
  change max (t-a-4) (max (4*ε-4) (h-a+2*ε-2))-2097152<4*ρ
  have an:0<=a:=by unfold a;positivity
  have ln:0<=l:=by unfold l;positivity
  have en:0<=ε:=le_max_left _ _
  have v0:0<=(D.n3:ℤ):=by positivity
  change 1000*t+1360*l<334947001+1053*(D.n3:ℤ) at CjH
  have t0:0<=t:=by unfold t;clear * - w0;omega
  clear * - US HmE CjH an ln en v0 DeM t0
  omega
 obtain ⟨ts,ru⟩:=A.Rp3 B Rn Tn Φn norm ZU
 have tr:=Cp60.O0l A Rn Tn norm ZU ts
 obtain ⟨c,V,W,cp⟩:=Cp60.native A p0 qn r p2 q2 r2 Rn Tn norm tr bn width
 have total:=ucs.total A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width Kw ADn c.kM V (cp.yL B)
 have AAO:=Cp60.collect A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width Kw ADn cp
 have L7:=Cp60.Rpk A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width Kw ADn cp
 have L8:=Cp60.Rpl A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width Kw ADn cp
 obtain ⟨flag,active,bill63,bill64,bill65,bill66,bill66b,bill67b,flat,pure,ABP,even,bill67,bill68,bill69,bill70,deeper,top,PI,bill71,DbJ⟩:=Cp60.Rpm A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width Kw ADn cp
 have eqd:=Cp60.Rt1 A p0 qn r p2 q2 r2 norm φ AY6 CE8
 have plus:=Cp60.PdI c flag active flat pure ABP even deeper top PI (k-4*(D.n3:ℤ)) (-Mb (ud5 s q r)) Qw a AHT AHl z l D.n1 dy ρ D.n3 (Ym.Aaa D s) dz e φ h dp (Mb T) (Cp60.height A) (Cp60.distance A) (ucu.sK D:ℤ)
   (Mb V) fo B.den.natDegree AAO L7 L8 bill63 bill64 bill65 bill66 bill66b bill67 bill68 bill69 bill70 bill71 DbJ bill67b cp.vc (by
    intro hv
    have step:=cp.pb hv
    change 2*Mb V<=4*Mb T+max (k-2*(AHl+2*dy)-2*ρ) (2*Cp60.height A) at step
    rw[<-AY6] at step
    clear * - step
    omega) (fun g=>Cp60.M1W B (cp.oY.mp g)) (Cp60.SLS A bn) tr eqd XC.symm od
 refine Rp4 t l D.n3 z D.n0 D.n1 a h k e ε φ ρ AHl dy dz AHT dp fo
  (Ym.Aaa D s) Qw (ucu.sK D) (by positivity) (by unfold z;positivity) (IFW.trans BT4) IFW AjB (by positivity) (by positivity)
  (by positivity) (by simp[l]) (by unfold dz;positivity) (by unfold dy;positivity)
  BT4 DeM (le_max_left _ _)
  US Ba9 AY6 L6 DZF comp polar.1 polar.2 rfl
  (A.M4z bn qn Rn p2 q2 width) HmE extra den ru u1B a4 eft qat h26 EIz EZj EZk EZm Eto EZl EZn EZo EZp DFE Eai GY5 GY6 EYb Hac GSQ GUW Fkr FkF GST FIB ?_
 by_cases Bfg:A.P=0
 .left
  have inf:=A.Skp B Bfg Φn bn qn r p2 q2 r2 width norm
  change -2*Mb (A.Akq B)=2*(524288+AHl+dy)-e at inf
  refine ⟨A.Sxw B bn Bfg,(A.Jrc B Bfg Φn).2.2.2,by linarith only[inf,K9],?_,?_,(total.2 Bfg).2.1,?_⟩
  .have f: -3*Mb (ud5 s q r)+18*Qw+
     max (4*(D.n1:ℤ)) ((D.n1:ℤ)+3*z)<=18*k+4*a+6*AHT+60*l-72*(D.n3:ℤ):=
    finite.2.2 Bfg
   linarith only[XC,f]
  .exact (total.2 Bfg).1
  .rw[XC]
   simp only[one_mul]
   obtain ⟨aux,row⟩:=(total.2 Bfg).2.2
   have K5:=plus.1 (cp.oY.mpr Bfg)
   generalize c.kM=tag at row K5
   have AP9:=(row true).2
   have K7:=(row true).1.1
   have K8:=(row true).1.2
   have K6:=(row false).1.2
   have row:=(row false).1.1
   cases tag with
   | eighth52=>exact Or.inl (Or.inl (Or.inl (Or.inr ⟨K5,K6,row,K7,K8,AP9⟩)))
   | mX=>
    left;left;left;left
    refine ⟨K5,?_⟩
    have lo:4*(((Ym.Aaa D s-2097152)/2+2*Mb T)/2+7)<=
      Ym.Aaa D s+4*ρ-4194304+28:=by
     unfold ρ
     clear * - ts
     omega
    change 0<=10*(k-4*(D.n3:ℤ))-2*(-Mb (ud5 s q r))-7*Qw+3*a+
     5*AHT-3*AHl-2*z+33*l-4*(D.n1:ℤ)+2*dy+(((Ym.Aaa D s-2097152)/2+
     2*Mb T)/2+7)+ρ+2*(D.n3:ℤ) at row
    change 0<=8*(k-4*(D.n3:ℤ))-(-Mb (ud5 s q r))-4*Qw+4*a+4*AHT-3*AHl-2*z+26*l-8*(D.n1:ℤ)+2*dy+2*ρ+2*(((Ym.Aaa D s-2097152)/2+2*Mb T)/2+7) at AP9
    exact ⟨K6,by linarith only[row,lo],K7,K8,by linarith only[AP9,lo]⟩
   | root41=>exact Or.inl (Or.inl (Or.inr (Or.inl ⟨K5,row,K7,K6,K8,AP9⟩)))
   | DFG=>
    left;left
    have lo:8*(((Ym.Aaa D s-2097152)/2+2*Mb T)/4)<=
      Ym.Aaa D s+4*ρ-4194304:=by
     unfold ρ
     clear * - ts
     omega
    refine Or.inr (Or.inr ⟨K5,row,?_,?_,?_,AP9⟩)
    .exact K7
    .change 0<=4*(k-4*(D.n3:ℤ))-2*(-Mb (ud5 s q r))+a-z+14*l+dy+
      2*(((Ym.Aaa D s-2097152)/2+2*Mb T)/4) at K8
     linarith only[K8,lo]
    .change 0<=10*(k-4*(D.n3:ℤ))-3*(-Mb (ud5 s q r))+6*a+2*AHT-4*z+36*l-13*(D.n1:ℤ)+5*dy+
      8*(((Ym.Aaa D s-2097152)/2+2*Mb T)/4)+4*ρ at K6
     linarith only[K6,lo]
   | even=>
    left;right
    refine ⟨K5,?_⟩
    have lo:8*(((Ym.Aaa D s-2097152)/2+2*Mb T)/4)<=
      Ym.Aaa D s+4*ρ-4194304:=by
     unfold ρ
     clear * - ts
     omega
    change 0<=9*(k-4*(D.n3:ℤ))-(-Mb (ud5 s q r))-2*Qw+3*a+3*AHT-2*AHl-z+33*l-5*(D.n1:ℤ)+dy+
     8*(((Ym.Aaa D s-2097152)/2+2*Mb T)/4) at K7
    change 0<=6*(k-4*(D.n3:ℤ))-Qw+2*a+23*l-5*(D.n1:ℤ)+
     7*(((Ym.Aaa D s-2097152)/2+2*Mb T)/4)+((ucu.sK D:ℤ)+D.n3) at row
    change 0<=6*(k-4*(D.n3:ℤ))-3*Qw+2*a+AHT+22*l-4*(D.n1:ℤ)+
     5*(((Ym.Aaa D s-2097152)/2+2*Mb T)/4) at K6
    change 0<=27*(k-4*(D.n3:ℤ))-(-Mb (ud5 s q r))-6*Qw+9*a+6*AHT-3*AHl-5*z+86*l+28*(((Ym.Aaa D s-2097152)/2+2*Mb T)/4) at AP9
    exact ⟨K8,by linarith only[K7,lo],by linarith only[row,lo],by linarith only[K6,lo],by linarith only[AP9,lo]⟩
   | product=>
    right;left
    refine ⟨K5,?_⟩
    change 0<=6*(k-4*(D.n3:ℤ))+3*a-z+20*l-2*(D.n1:ℤ)+
     4*(((Ym.Aaa D s-2097152)/2+2*Mb T)/2) at row
    have lo:4*(((Ym.Aaa D s-2097152)/2+2*Mb T)/2)<=
      Ym.Aaa D s+4*ρ-4194304:=by
     unfold ρ
     clear * - ts
     omega
    change 0<=12*(k-4*(D.n3:ℤ))-(-Mb (ud5 s q r))-6*Qw+4*a-AHl-z+40*l-3*(D.n1:ℤ)+
     4*(((Ym.Aaa D s-2097152)/2+2*Mb T)/2) at K7
    change 0<=6*(k-4*(D.n3:ℤ))+4*a+2*AHT-4*z+22*l-2*(D.n1:ℤ)+
     4*(((Ym.Aaa D s-2097152)/2+2*Mb T)/2) at K8
    change 0<=9*(k-4*(D.n3:ℤ))-4*Qw+3*a+AHT-z+30*l-2*(D.n1:ℤ)+
     4*(((Ym.Aaa D s-2097152)/2+2*Mb T)/2) at K6
    change 0<=6*(k-4*(D.n3:ℤ))+2*a-z+20*l-(D.n1:ℤ)+3*(D.n3:ℤ)+
     4*(((Ym.Aaa D s-2097152)/2+2*Mb T)/2) at AP9
    exact ⟨by linarith only[row,lo],by linarith only[K7,lo],by linarith only[K8,lo],by linarith only[K6,lo],by linarith only[AP9,lo]⟩
   | quotient=>
    refine Or.inr (Or.inr (Or.inl ⟨K5,row,K7,?_⟩))
    cases aux
    .exact Or.inl AP9
    right
    have lo:8*(((Ym.Aaa D s-2097152)/2+2*Mb T)/4)<=
      Ym.Aaa D s+4*ρ-4194304:=by
     unfold ρ
     clear * - ts
     omega
    simp only[ucs.uey,ite_true,ucs.IDZ,ucs.AML.Kw] at AP9
    linarith only[AP9,lo]
   | logarithm=>exact Or.inr (Or.inr (Or.inr ⟨K5,row⟩))
 .right
  have DSt:2*dp+AHl+1<=a+h:=by
   have hb:=A.JnD bn Bfg
   unfold a h dp AHl
   linarith only[hb]
  have LRQ:=A.RsI B bn Bfg
  have odd:AHT<=fo:=by
   change fo=AHT+2*(B.den.natDegree:ℤ) at od
   omega
  refine ⟨DSt,?_,odd,?_,LRQ,A.JnE bn qn Bfg Rn p2 q2 width On,?_,?_⟩
  .have f: -2*Mb (ud5 s q r)+2*Qw<=
     4*k+dp+AHT+14*l-16*(D.n3:ℤ):=finite.1 Bfg
   linarith only[XC,f]
  .rw[XC]
   exact total.1 Bfg
  .have split:=A.SyN B Rn Tn Φn norm ZU
   change fo=AHT+2*(B.den.natDegree:ℤ) at od
   rcases split with left|right
   .exact Or.inl (by linarith only[K9,od,left])
   .exact Or.inr (by linarith only[K9,right])
  .obtain ⟨kM,prod39,RA,paidB⟩:=u9S.total A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width
    Kw ADn Bfg
   rw[XC]
   exact ⟨paidB,RA,Cp60.Ojk A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width Kw ADn cp Bfg,plus.2 (by cases g:c.zero;exact rfl;exact False.elim (Bfg (cp.oY.mp g)))⟩
end
end
end ProximityPrize.SubmissionBinaryLower.ubQ
