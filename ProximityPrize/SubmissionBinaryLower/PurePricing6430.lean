import ProximityPrize.SubmissionBinaryLower.MixedBand81
import ProximityPrize.SubmissionBinaryLower.E8Price81
import ProximityPrize.SubmissionBinaryLower.Cross80
import ProximityPrize.SubmissionBinaryLower.SP83
import ProximityPrize.SubmissionBinaryLower.P6Cross74x7
import ProximityPrize.SubmissionBinaryLower.P6Cross74x2
import ProximityPrize.SubmissionBinaryLower.CrossPlus73
import ProximityPrize.SubmissionBinaryLower.CrossEven73
import ProximityPrize.SubmissionBinaryLower.CrossEF71
import ProximityPrize.SubmissionBinaryLower.CrossQA71
import ProximityPrize.SubmissionBinaryLower.LateTerminalMove71
import ProximityPrize.SubmissionBinaryLower.PayBypass69
import ProximityPrize.SubmissionBinaryLower.CrossFour68
import ProximityPrize.SubmissionBinaryLower.FirstPlaces6430
import ProximityPrize.SubmissionBinaryLower.ScoreJoin60
import ProximityPrize.SubmissionBinaryLower.FirstPlan60
import ProximityPrize.SubmissionBinaryLower.GroupOfSquarePayment6430
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ujB
open Polynomial ubl lY ubQ ucb
open Fl Hv ucZ
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6500
section NativeGlobal311
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
local notation (priority:=high) "X" => Polynomial.X
attribute [local irreducible] jF
private theorem nz(p:K[X])(pn:p≠0):ji p≠0:=
 fun z=>pn ((IsFractionRing.injective K[X] E) (by simpa [ji] using z))
private noncomputable def uwG (u:G):Finset L:=
 (ratModel u).num.roots.toFinset∪(ratModel u).denom.roots.toFinset
private theorem ekN(u:E)(un:u≠0)(s:Finset L)(h:uwG (ext u)⊆s):
  (∑ x∈s,ord x (ext u))=jO u:=by
 rw[ujp _ _ (Finset.subset_union_left.trans h) (Finset.subset_union_right.trans h)]
 exact uec jK u un
theorem lPe{D:kA}{s:pX D}
  {p q:K[X]}{R T:E}(A:CQ s p q R T)
  (p0:s.P0≠0)(bn:D.gj 1≠0)(qn:q≠0)(r:K[X])
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative)(r2:r^2=(D.gj 1*D.gj 0).derivative)
  (Rn:R≠0)(Tn:T≠0)(norm:(D.f1.map ji).eval (Ec s)/ji (D.gj 2)=
   (ji jF)^3*R^4+(ji jF)^4*T^4)
  (Cn:A.aAP≠0)(cap: ∀ i,D.k i<=3)
  (aij: ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<537681)
  (On:Hj (St D)≠0):
  4*(1048576+jO (Hj (St D))) +
   jO A.lU.next+((sY.denominator (D.gj 2)).natDegree:ℤ) <=
   4*jO (ji q*Uy s q r) +
   4*jO (PE p q r)+2*jO A.P +
    4*jO A.aAP+17*((D.n0+D.n1:ℕ):ℤ)-16*(D.n3:ℤ) +
     ((D.gj 2).natDegree:ℤ) /\
  14*(1048576+jO (Hj (St D))) +
   10*jO A.lU.next+5*((sY.denominator (D.gj 2)).natDegree:ℤ) <=
   14*jO (ji q*Uy s q r) +
   14*jO (PE p q r)+3*jO A.P +
    22*jO A.aAP+65*((D.n0+D.n1:ℕ):ℤ)-7*(D.n1:ℤ)-56*(D.n3:ℤ) +
     5*((D.gj 2).natDegree:ℤ)+(((D.gj 1).natDegree:ℤ)-2097152) /\
  4*(1048576+jO (Hj (St D))) +
   2*jO A.lU.next+((sY.denominator (D.gj 2)).natDegree:ℤ) <=
   4*jO (ji q*Uy s q r) +
   4*jO (PE p q r)+jO A.P +
    6*jO A.aAP+18*((D.n0+D.n1:ℕ):ℤ)-(D.n1:ℤ)-17*(D.n3:ℤ) +
     ((D.gj 2).natDegree:ℤ):=by
 let a:=ji (D.gj 2)
 let alW:=((D.gj 2).map jK).roots.toFinset
 let u:=Uy s q r
 let k:=PE p q r
 let set0:=((uwG (ext u)∪uwG (ext k)) ∪
  (uwG (ext A.P)∪uwG (ext A.aAP)))∪((uil D∪alW)∪(uwG (ext a)∪uwG (ext A.lU.next)))
 let set:=set0∪(ui8 D∪(uwG (ext (ji (D.gj 1)))∪uwG (ext (ji jF))))
 have one:ui8 D⊆set:=Finset.subset_union_left.trans Finset.subset_union_right
 have mn:jF≠0:=fun z=>by have h:=UZ;rw[z,natDegree_zero] at h;omega
 have bmem:uwG (ext (ji (D.gj 1)))⊆set:=
  Finset.subset_union_left.trans (Finset.subset_union_right.trans Finset.subset_union_right)
 have mmem:uwG (ext (ji jF))⊆set:=
  Finset.subset_union_right.trans (Finset.subset_union_right.trans Finset.subset_union_right)
 have bsum:=ekN _ (nz _ bn) set bmem
 have msum:=ekN _ (nz _ mn) set mmem
 rw[spatialDegree_algebraMap] at bsum msum
 rw[UZ] at msum
 norm_num only [Nat.cast_ofNat] at msum
 have uw:uwG (ext u)⊆set:=
  Finset.subset_union_left.trans ((Finset.subset_union_left.trans Finset.subset_union_left).trans Finset.subset_union_left)
 have kw:uwG (ext k)⊆set:=
  Finset.subset_union_right.trans ((Finset.subset_union_left.trans Finset.subset_union_left).trans Finset.subset_union_left)
 have pw:uwG (ext A.P)⊆set:=
  Finset.subset_union_left.trans ((Finset.subset_union_right.trans Finset.subset_union_left).trans Finset.subset_union_left)
 have cw:uwG (ext A.aAP)⊆set:=
  Finset.subset_union_right.trans ((Finset.subset_union_right.trans Finset.subset_union_left).trans Finset.subset_union_left)
 have tw:uil D⊆set:=Finset.subset_union_left.trans
  ((Finset.subset_union_left.trans Finset.subset_union_right).trans Finset.subset_union_left)
 have lc:alW⊆set:=Finset.subset_union_right.trans
  ((Finset.subset_union_left.trans Finset.subset_union_right).trans Finset.subset_union_left)
 have ca:uwG (ext a)⊆set:=Finset.subset_union_left.trans
  ((Finset.subset_union_right.trans Finset.subset_union_right).trans Finset.subset_union_left)
 have cf:uwG (ext A.lU.next)⊆set:=Finset.subset_union_right.trans
  ((Finset.subset_union_right.trans Finset.subset_union_right).trans Finset.subset_union_left)
 have xs:=ekN A.lU.next A.lU.next_ne set cf
 have asum:=ekN a (nz _ D.GV) set ca
 have asum':(∑ x∈set,ord x (ext a))=((D.gj 2).natDegree:ℤ):=by
  dsimp only[a] at asum
  rw[spatialDegree_algebraMap] at asum
  exact asum
 let z:ℤ:=(sY.denominator (D.gj 2)).natDegree
 let odd (x:L):=ord x (ext a)%2
 have osum:(∑ x∈set,odd x)=z:=by
  have h:=unq jK (D.gj 2) D.GV set
   lc
  unfold z
  rw[h,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  dsimp only[odd,a]
  rw[LD];omega
 have row (x:L):=lPk A p0 bn qn r p2 q2 r2 Rn Tn norm Cn cap aij x
 have h:=Finset.sum_le_sum (s:=set) (fun x _=>(row x).1)
 have h₂:=Finset.sum_le_sum (s:=set) (fun x _=>(row x).2.1)
 have h₃:=Finset.sum_le_sum (s:=set) (fun x _=>(row x).2.2)
 change (∑ x∈set,(-14*ord x (ext u)+10*ord x (ext A.lU.next)+5*odd x)) <=
   ∑ x∈set,(14*ord x (ext k)+3*ord x (ext A.P)+22*ord x (ext A.aAP) +
    65*Fb D x-7*TN D x-56*PA D x+5*ord x (ext a)+ord x (ext (ji (D.gj 1)))-ord x (ext (ji jF))) at h₂
 simp only[Finset.sum_add_distrib,Finset.sum_sub_distrib,<-Finset.mul_sum,osum,xs,asum',bsum,msum] at h₂
 change (∑ x∈set,(-4*ord x (ext u)+2*ord x (ext A.lU.next)+odd x)) <=
   ∑ x∈set,(4*ord x (ext k)+ord x (ext A.P)+6*ord x (ext A.aAP) +
    18*Fb D x-TN D x-17*PA D x+ord x (ext a)) at h₃
 simp only[Finset.sum_add_distrib,Finset.sum_sub_distrib,<-Finset.mul_sum,osum,xs,asum'] at h₃
 change (∑ x∈set,(-4*ord x (ext u)+ord x (ext A.lU.next)+odd x)) <=
   ∑ x∈set,(4*ord x (ext k)+2*ord x (ext A.P)+4*ord x (ext A.aAP) +
    17*Fb D x-16*PA D x+ord x (ext a)) at h
 simp only[Finset.sum_add_distrib,Finset.sum_sub_distrib,<-Finset.mul_sum,osum,xs,asum'] at h
 rw[ekN u (ukT s p0 q r q2 r2) set uw,
  ekN k (ukF s p q r p2 q2 r2) set kw,
  ekN A.P (A.cN6 Cn) set pw,
  ekN A.aAP Cn set cw,
  uo9 D cap set tw] at h h₂ h₃
 rw[urE D set one] at h₂ h₃
 have hlow:=umP D set
 have un:=ukT s p0 q r q2 r2
 rw[EU (nz _ qn) un,spatialDegree_algebraMap,
  utm bn q qn q2 width On]
 refine⟨?_,?_,?_⟩
 ·unfold z at h
  linarith only[h,hlow]
 ·unfold z at h₂
  linarith only[h₂,hlow]
 ·unfold z at h₃
  linarith only[h₃,hlow]
private theorem nTD{t l n0 n1 n3 z a h k e eps phi rho d1 dy dp fo dc:ℤ}
  (hn0:0<=n0)(hn1:0<=n1)(hn3:0<=n3)(hz:0<=z)
  (hzCap:z<=a)(hl:l=n0+n1)
  (gateI:1000*t+1360*l<337685001+1053*n3)
  (h2:14*(1048576+phi)+10*d1+5*z<=14*e+14*k+3*dp+22*dc+65*l-7*n1-56*n3+5*a+h)
  (h3:4*(1048576+phi)+2*d1+z<=4*e+4*k+dp+6*dc+18*l-n1-17*n3+a)
  (u1B:1000*t+1300*(2*n0+n1)<=320796000+1197*n3)
  (ha:a<=t)(hh:h+2<=t)(heps:0<=eps)
  (hk:k+eps+5<=2*t)(hphi:2*phi+eps+3<=2*t)
  (hfdeg:phi=d1+2*dy)(hdy:0<=dy)
  (hP:2*dp<=a+h-d1-1)(hF:2*fo+1<=d1)(hC:4*dc<=d1+2*fo)
  (hR:524288+4*n3<=rho+k+3*l)
  (rR:4*(1048576+phi)+d1+z<=4*e+4*k+2*dp+4*dc+17*l-16*n3+a)
  (hcomp:e<=phi+t-4\/e<=2*phi+2*eps-2)
  (hpol:e<=k\/e<=2*a+4*rho)
  (hsp:2*(a+rho+fo-d1-dy)<=t-2\/4*(a+rho+fo-d1-dy)<=2*(a+t-phi)-eps-7)
  (hfp:2*(dp+rho)<=2*dy+t-4\/4*(dp+rho)<=4*dy+2*(h+t-phi)-eps-7)
  {ex:ℤ}(en:0<=ex)
  (noNq79:¬(287865304889<=1000000*t+2282276*n0+1140995*n1-1098913*n3-99221*z+95*ex))
  (noPair79:¬(0<=623107028+(-2366)*n0+(-2366)*n1+5992*n3+(-2694)*z /\
   0<=(-2835008429227)+10000000*t+21859579*n0+10928086*n1+(-10671644)*n3+(-1152919)*z)):
  280613*1000000<=1000000*t+2137647*n0+1068663*n1-1070781*n3-129025*z \/
  285150*1000000<=1000000*t+2244772*n0+1122289*n1-1101832*n3-109671*z \/
  290883*1000000<=1000000*t+2325379*n0+1162566*n1-1100485*n3-89951*z:=by
 right;right
 by_contra! nr
 have nq:1000000*t+2282276*n0+1140995*n1-1098913*n3-99221*z<287865304889:=by
  linarith only[lt_of_not_ge noNq79,en]
 rcases hcomp with hcomp|hcomp
 ·linarith only[hn0,hn1,hn3,hzCap,hl,h2,h3,ha,hh,heps,hk,hphi,hfdeg,hdy,hP,hF,hC,nq,nr,hcomp]
 rcases hpol with hpol|hpol
 ·linarith only[hn0,hn1,hn3,hzCap,hl,h2,h3,ha,hh,heps,hk,hphi,hfdeg,hdy,hP,hF,hC,nq,nr,hcomp,hpol]
 rcases hsp with hsp|hsp<;>rcases hfp with hfp|hfp<;>
  linarith only[hn0,hn1,hn3,hzCap,hl,h2,h3,ha,hh,heps,hk,hphi,hfdeg,hdy,hP,hF,hC,nq,nr,hcomp,hpol,hsp,hfp]
def eno(D:kA):Prop:=
 273493363308<=1000000*((D.W_F:ℤ)-5242874)+1924341*(D.n0:ℤ)+961526*(D.n1:ℤ)-
  961668*(D.n3:ℤ)-592*(Ef.HV D:ℤ)-171022*((sY.denominator (D.gj 2)).natDegree:ℤ)
def elR(D:kA):Prop:=
 274945385020<=1000000*((D.W_F:ℤ)-5242874)+1980449*(D.n0:ℤ)+989979*(D.n1:ℤ)-
  989228*(D.n3:ℤ)+11*(Ef.HV D:ℤ)-163876*((sY.denominator (D.gj 2)).natDegree:ℤ)
def crQ(D:kA):Prop:=
 287865304889<=1000000*((D.W_F:ℤ)-5242874)+2282276*(D.n0:ℤ)+1140995*(D.n1:ℤ)-1098913*(D.n3:ℤ)-99221*((sY.denominator (D.gj 2)).natDegree:ℤ)+95*(Ef.HV D:ℤ)
def duc(D:kA):Prop:=
 2400*((D.n0:ℤ)+(D.n1:ℤ))-414*(D.n3:ℤ)+2398*(Ef.HV D:ℤ)+2796*((sY.denominator (D.gj 2)).natDegree:ℤ)<=1304178514 /\
 2400*((D.n0:ℤ)+(D.n1:ℤ))-414*(D.n3:ℤ)+2398*(Ef.HV D:ℤ)+2795*((sY.denominator (D.gj 2)).natDegree:ℤ)+((D.W_F:ℤ)-5242874)<=1304178515 /\
 284764316086<=1000000*((D.W_F:ℤ)-5242874)+2228049*(D.n0:ℤ)+1113873*(D.n1:ℤ)-1112974*(D.n3:ℤ)-110522*((sY.denominator (D.gj 2)).natDegree:ℤ)+92*(Ef.HV D:ℤ)
def enr(D:kA):Prop:=
 277663951756<=1000000*((D.W_F:ℤ)-5242874)+2062239*(D.n0:ℤ)+1030870*(D.n1:ℤ)-
 1026443*(D.n3:ℤ)+42*(Ef.HV D:ℤ)-145541*((sY.denominator (D.gj 2)).natDegree:ℤ)
def fml(D:kA):Prop:=
 275145000000<=1000000*((D.W_F:ℤ)-5242874)+1978040*(D.n0:ℤ)+988800*(D.n1:ℤ)-987960*(D.n3:ℤ)-163660*((sY.denominator (D.gj 2)).natDegree:ℤ)
def fmB(D:kA):Prop:=
 284139000000<=1000000*((D.W_F:ℤ)-5242874)+2231880*(D.n0:ℤ)+1115773*(D.n1:ℤ)-1113741*(D.n3:ℤ)-115585*((sY.denominator (D.gj 2)).natDegree:ℤ)
def dg9(D:kA):Prop:=
 288648000000<=1000000*((D.W_F:ℤ)-5242874)+2294668*(D.n0:ℤ)+1147192*(D.n1:ℤ)-
  1103801*(D.n3:ℤ)-96674*((sY.denominator (D.gj 2)).natDegree:ℤ)
def dha(D:kA):Prop:=
 287910207163<=1000000*((D.W_F:ℤ)-5242874)+2277384*(D.n0:ℤ)+1138549*(D.n1:ℤ)-
  1095446*(D.n3:ℤ)-99008*((sY.denominator (D.gj 2)).natDegree:ℤ)
def b9R(D:kA):Prop:=
 (281605984639<=1000000*((D.W_F:ℤ)-5242874)+2143824*(D.n0:ℤ)+1071734*(D.n1:ℤ)-
  1075335*(D.n3:ℤ)-123822*((sY.denominator (D.gj 2)).natDegree:ℤ) \/
 281506349798<=1000000*((D.W_F:ℤ)-5242874)+2149203*(D.n0:ℤ)+1074423*(D.n1:ℤ)-
  1080019*(D.n3:ℤ)-124132*((sY.denominator (D.gj 2)).natDegree:ℤ))
def cxL(D:kA):Prop:=
 283268068883<=1000000*((D.W_F:ℤ)-5242874)+2170494*(D.n0:ℤ)+1085083*(D.n1:ℤ)-
  1059403*(D.n3:ℤ)-116374*((sY.denominator (D.gj 2)).natDegree:ℤ)
def cbx(D:kA):Prop:=
 0<=623107028+(-2366)*(D.n0:ℤ)+(-2366)*(D.n1:ℤ)+5992*(D.n3:ℤ)+(-2694)*((sY.denominator (D.gj 2)).natDegree:ℤ)/\0<=(-2835008429227)+10000000*((D.W_F:ℤ)-5242874)+21859579*(D.n0:ℤ)+10928086*(D.n1:ℤ)+(-10671644)*(D.n3:ℤ)+(-1152919)*((sY.denominator (D.gj 2)).natDegree:ℤ)
def cPo(D:kA):Prop:=
 0<=649028598+(-2346)*(D.n0:ℤ)+(-2346)*(D.n1:ℤ)+4704*(D.n3:ℤ)+(-2650)*((sY.denominator (D.gj 2)).natDegree:ℤ)/\0<=(-2842852034115)+10000000*((D.W_F:ℤ)-5242874)+22044928*(D.n0:ℤ)+11020779*(D.n1:ℤ)+(-11012278)*(D.n3:ℤ)+(-1121234)*((sY.denominator (D.gj 2)).natDegree:ℤ)
def cPm(D:kA):Prop:=
 0<=641769272+(-2554)*(D.n0:ℤ)+(-2554)*(D.n1:ℤ)+5120*(D.n3:ℤ)+(-2938)*((sY.denominator (D.gj 2)).natDegree:ℤ)/\0<=(-2819965034632)+10000000*((D.W_F:ℤ)-5242874)+21515429*(D.n0:ℤ)+10756066*(D.n1:ℤ)+(-10748764)*(D.n3:ℤ)+(-1217330)*((sY.denominator (D.gj 2)).natDegree:ℤ)
def cPp(D:kA):Prop:=
 0<=668369656+(-2342)*(D.n0:ℤ)+(-2342)*(D.n1:ℤ)+4696*(D.n3:ℤ)+(-2646)*((sY.denominator (D.gj 2)).natDegree:ℤ)/\0<=(-2859776467813)+10000000*((D.W_F:ℤ)-5242874)+22452546*(D.n0:ℤ)+11224681*(D.n1:ℤ)+(-11215955)*(D.n3:ℤ)+(-1057454)*((sY.denominator (D.gj 2)).natDegree:ℤ)
def cPn(D:kA):Prop:=
 0<=657824990+(-2620)*(D.n0:ℤ)+(-2620)*(D.n1:ℤ)+6508*(D.n3:ℤ)+(-2992)*((sY.denominator (D.gj 2)).natDegree:ℤ)/\0<=(-2824159980829)+10000000*((D.W_F:ℤ)-5242874)+21552439*(D.n0:ℤ)+10774626*(D.n1:ℤ)+(-10555341)*(D.n3:ℤ)+(-1199167)*((sY.denominator (D.gj 2)).natDegree:ℤ)
def ecC(D:kA):Prop:=
 0<=1301186054-1*((D.W_F:ℤ)-5242874)-2330*(D.n0:ℤ)-2330*(D.n1:ℤ)-504*(D.n3:ℤ)-1674*(Ef.HV D:ℤ)-2622*((sY.denominator (D.gj 2)).natDegree:ℤ)/\1<=-290601564504560+1000000000*((D.W_F:ℤ)-5242874)+2320632483*(D.n0:ℤ)+1160179016*(D.n1:ℤ)-1101088056*(D.n3:ℤ)+19823068*(Ef.HV D:ℤ)-90825385*((sY.denominator (D.gj 2)).natDegree:ℤ)
def epx(D:kA):Prop:=
 (0<=(-900385874)+5031*((D.W_F:ℤ)-5242874)+2644*(D.n3:ℤ)+4042*(Ef.HV D:ℤ)\/0<=(-6037201)+4042*(Ef.HV D:ℤ)\/0<=288913282089961-1000000000*((D.W_F:ℤ)-5242874)-2337121664*(D.n0:ℤ)-1168479172*(D.n1:ℤ)+1139983169*(D.n3:ℤ)+113296026*(Ef.HV D:ℤ)+102698115*((sY.denominator (D.gj 2)).natDegree:ℤ))
def epy(D:kA):Prop:=
 (0<=(-1155390593)+3280*((D.W_F:ℤ)-5242874)+5404*(D.n3:ℤ)+126*(Ef.HV D:ℤ)\/0<=(-20061409)+126*(Ef.HV D:ℤ)\/0<=306618607974773-1000000000*((D.W_F:ℤ)-5242874)-2515587737*(D.n0:ℤ)-1257721869*(D.n1:ℤ)+1097925405*(D.n3:ℤ)-7185745*(Ef.HV D:ℤ)+59042735*((sY.denominator (D.gj 2)).natDegree:ℤ))
def dt1(D:kA):Prop:=
 0<=977008065+(-1)*((D.W_F:ℤ)-5242874)+(-2436)*(D.n0:ℤ)+(-2436)*(D.n1:ℤ)+(-2258)*(D.n3:ℤ)+(-2380)*(Ef.HV D:ℤ)+(-3157)*((sY.denominator (D.gj 2)).natDegree:ℤ)/\0<=-274323443949975+1000000000*((D.W_F:ℤ)-5242874)+1950552863*(D.n0:ℤ)+975076301*(D.n1:ℤ)+(-974036704)*(D.n3:ℤ)+215508*(Ef.HV D:ℤ)+(-164736147)*((sY.denominator (D.gj 2)).natDegree:ℤ)
def dtY(D:kA):Prop:=
 0<=616021679+(-1)*((D.W_F:ℤ)-5242874)+(-2118)*(D.n0:ℤ)+(-2118)*(D.n1:ℤ)+(-212)*(D.n3:ℤ)+(-1532)*(Ef.HV D:ℤ)+(-2983)*((sY.denominator (D.gj 2)).natDegree:ℤ)/\0<=-289674825700991+1000000000*((D.W_F:ℤ)-5242874)+2338121353*(D.n0:ℤ)+1168950990*(D.n1:ℤ)+(-1125027497)*(D.n3:ℤ)+14279069*(Ef.HV D:ℤ)+(-95513410)*((sY.denominator (D.gj 2)).natDegree:ℤ)
def dtV(D:kA):Prop:=
 0<=1305294097+(-1)*((D.W_F:ℤ)-5242874)+(-2592)*(D.n0:ℤ)+(-2592)*(D.n1:ℤ)+200*(D.n3:ℤ)+(-1650)*(Ef.HV D:ℤ)+(-3385)*((sY.denominator (D.gj 2)).natDegree:ℤ)/\0<=-293018401297997+1000000000*((D.W_F:ℤ)-5242874)+2399704450*(D.n0:ℤ)+1199765389*(D.n1:ℤ)+(-1151716762)*(D.n3:ℤ)+15768989*(Ef.HV D:ℤ)+(-89533873)*((sY.denominator (D.gj 2)).natDegree:ℤ)/\0<=89027+(-1)*(Ef.HV D:ℤ)
def ecB(D:kA):Prop:=
 0<=1241436140-1*((D.W_F:ℤ)-5242874)-2238*(D.n0:ℤ)-2238*(D.n1:ℤ)-530*(D.n3:ℤ)-1576*(Ef.HV D:ℤ)-2510*((sY.denominator (D.gj 2)).natDegree:ℤ)/\1<=-290366629674787+1000000000*((D.W_F:ℤ)-5242874)+2312719386*(D.n0:ℤ)+1156215107*(D.n1:ℤ)-1097861693*(D.n3:ℤ)+19751674*(Ef.HV D:ℤ)-91522917*((sY.denominator (D.gj 2)).natDegree:ℤ)
def u9r(D:kA):Prop:=
 291073285076<=1000000*((D.W_F:ℤ)-5242874)+2308008*(D.n0:ℤ)+1153875*(D.n1:ℤ)-
  1087569*(D.n3:ℤ)-89769*((sY.denominator (D.gj 2)).natDegree:ℤ)
def dgS(D:kA):Prop:=
 2388*((D.n0:ℤ)+(D.n1:ℤ))+2796*((sY.denominator (D.gj 2)).natDegree:ℤ)<=620156320 /\
 284860000000<=1000000*((D.W_F:ℤ)-5242874)+2221727*(D.n0:ℤ)+1110712*(D.n1:ℤ)-
  1106960*(D.n3:ℤ)-110208*((sY.denominator (D.gj 2)).natDegree:ℤ)
def cbN(D:kA):Prop:=
 2372*((D.n0:ℤ)+(D.n1:ℤ))+2770*((sY.denominator (D.gj 2)).natDegree:ℤ)<=566522774 /\
 (280498535467<=1000000*((D.W_F:ℤ)-5242874)+2110680*(D.n0:ℤ)+1055170*(D.n1:ℤ)-
  1040835*(D.n3:ℤ)-129311*((sY.denominator (D.gj 2)).natDegree:ℤ) \/
 280342528755<=1000000*((D.W_F:ℤ)-5242874)+2112604*(D.n0:ℤ)+1056116*(D.n1:ℤ)-
  1042144*(D.n3:ℤ)-129445*((sY.denominator (D.gj 2)).natDegree:ℤ))
def aLp(D:kA):Prop:=2864771466851823<=10000000000*((D.W_F:ℤ)-5242874)+22495389151*(D.n0:ℤ)+11246434167*(D.n1:ℤ)-10897119515*(D.n3:ℤ)-1038770340*((sY.denominator (D.gj 2)).natDegree:ℤ)
def aDA(D:kA):Prop:=2827672250839610<=10000000000*((D.W_F:ℤ)-5242874)+21717438114*(D.n0:ℤ)+10857219896*(D.n1:ℤ)-10632218325*(D.n3:ℤ)-1183803623*((sY.denominator (D.gj 2)).natDegree:ℤ)
def blH(D:kA):Prop:=2821928137547275<=10000000000*((D.W_F:ℤ)-5242874)+21599000954*(D.n0:ℤ)+10797971822*(D.n1:ℤ)-10706072649*(D.n3:ℤ)-1208963402*((sY.denominator (D.gj 2)).natDegree:ℤ)
def bhL(D:kA):Prop:=2876833306775149<=10000000000*((D.W_F:ℤ)-5242874)+22717846530*(D.n0:ℤ)+11357723139*(D.n1:ℤ)-10918747538*(D.n3:ℤ)-997281687*((sY.denominator (D.gj 2)).natDegree:ℤ)
def bOo(D:kA):Prop:=2905247204545030<=10000000000*((D.W_F:ℤ)-5242874)+23306997069*(D.n0:ℤ)+11652427132*(D.n1:ℤ)-11164245188*(D.n3:ℤ)-910702535*((sY.denominator (D.gj 2)).natDegree:ℤ)
def aq6(D:kA):Prop:=2889909166264155<=10000000000*((D.W_F:ℤ)-5242874)+22944587252*(D.n0:ℤ)+11471152239*(D.n1:ℤ)-11814834638*(D.n3:ℤ)-955120296*((sY.denominator (D.gj 2)).natDegree:ℤ)
def apT(D:kA):Prop:=2892422686318839<=10000000000*((D.W_F:ℤ)-5242874)+22875290228*(D.n0:ℤ)+11436508793*(D.n1:ℤ)-10887592326*(D.n3:ℤ)-948449367*((sY.denominator (D.gj 2)).natDegree:ℤ)
def aBO(D:kA):Prop:=2889901176972169<=10000000000*((D.W_F:ℤ)-5242874)+22942470997*(D.n0:ℤ)+11470099399*(D.n1:ℤ)-10952439546*(D.n3:ℤ)-955141136*((sY.denominator (D.gj 2)).natDegree:ℤ)
def aM3(D:kA):Prop:=2889203149960363<=10000000000*((D.W_F:ℤ)-5242874)+22930607267*(D.n0:ℤ)+11464163865*(D.n1:ℤ)-10950274254*(D.n3:ℤ)-957321446*((sY.denominator (D.gj 2)).natDegree:ℤ)
def a2c(D:kA):Prop:=2888807475053811<=10000000000*((D.W_F:ℤ)-5242874)+22924173411*(D.n0:ℤ)+11460943321*(D.n1:ℤ)-11639164033*(D.n3:ℤ)-958561619*((sY.denominator (D.gj 2)).natDegree:ℤ)
def aJN(D:kA):Prop:=2908862078434779<=10000000000*((D.W_F:ℤ)-5242874)+23380852263*(D.n0:ℤ)+11689368399*(D.n1:ℤ)-11610818743*(D.n3:ℤ)-900927837*((sY.denominator (D.gj 2)).natDegree:ℤ)
def aF6(D:kA):Prop:=2890509400896012<=10000000000*((D.W_F:ℤ)-5242874)+22953260936*(D.n0:ℤ)+11475496631*(D.n1:ℤ)-11045649783*(D.n3:ℤ)-953248277*((sY.denominator (D.gj 2)).natDegree:ℤ)
def bsj(D:kA):Prop:=2890666644221810<=10000000000*((D.W_F:ℤ)-5242874)+22956995178*(D.n0:ℤ)+11477362217*(D.n1:ℤ)-11101025204*(D.n3:ℤ)-952761753*((sY.denominator (D.gj 2)).natDegree:ℤ)
def Line60(D:kA):Prop:=
 296128*1000000<=1000000*((D.W_F:ℤ)-5242874)+2377302*(D.n0:ℤ)+1188543*(D.n1:ℤ)-
  1089606*(D.n3:ℤ)-77161*((sY.denominator (D.gj 2)).natDegree:ℤ)
theorem lPj{D:kA}{s:pX D}
  {p q:K[X]}{R T:E}(A:CQ s p q R T)
  (p0:s.P0≠0)(qn:q≠0)(r:K[X])
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative)(r2:r^2=(D.gj 1*D.gj 0).derivative)
  (Tn:T≠0)(norm:(D.f1.map ji).eval (Ec s)/ji (D.gj 2)=
   (ji jF)^3*R^4+(ji jF)^4*T^4)
  (gateI:1000*((D.W_F:ℤ)-5242874)+1360*((D.n0+D.n1:ℕ):ℤ)<337685001+1053*(D.n3:ℤ))
  (u1B:1000*((D.W_F:ℤ)-5242874)+1300*(2*(D.n0:ℤ)+(D.n1:ℤ))<=320796000+1197*(D.n3:ℤ))
  (cn:A.aAP≠0)(cap: ∀ i,D.k i<=3)
  (aij: ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<537681)
  (On:Hj (St D)≠0)
  (noNq79:¬crQ D)(noPair79:¬cbx D):
  280613*1000000<=1000000*((D.W_F:ℤ)-5242874)+2137647*(D.n0:ℤ)+1068663*(D.n1:ℤ)-1070781*(D.n3:ℤ)-129025*((sY.denominator (D.gj 2)).natDegree:ℤ) \/
  285150*1000000<=1000000*((D.W_F:ℤ)-5242874)+2244772*(D.n0:ℤ)+1122289*(D.n1:ℤ)-1101832*(D.n3:ℤ)-109671*((sY.denominator (D.gj 2)).natDegree:ℤ) \/
  290883*1000000<=1000000*((D.W_F:ℤ)-5242874)+2325379*(D.n0:ℤ)+1162566*(D.n1:ℤ)-1100485*(D.n3:ℤ)-89951*((sY.denominator (D.gj 2)).natDegree:ℤ):=by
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
 let dp:=jO A.P
 let fo:=jO (Hj A.lU.next)
 let dc:=jO A.aAP
 have bn:D.gj 1≠0:=fun z=>p0 (egZ s z)
 have nRs:=utm bn q qn q2 width On
 have uN:=ukT s p0 q r q2 r2
 have kN:Kd≠0:=ukF s p q r p2 q2 r2
 have EN:E₀≠0:=mul_ne_zero (nz _ qn) uN
 have phiCap:2*φ+ε+3<=2*t:=by
  have u:=u2V s 2 1 q qn q2
  change 2*(q.natDegree:ℤ)+ε<=2*(D.W_F:ℤ)+1-2*(2:ℤ)*wY-2*(1:ℤ)*wY-2*wY at u
  change (q.natDegree:ℤ)=1048576+φ at nRs
  have w:(wY:ℤ)=1048575:=by decide
  unfold t;omega
 have kcap:k+ε+5<=2*t:=by
  have h:=u4z s kN p2 q2 r2
  change k+ε+5<=2*((D.W_F:ℤ)+1-5242875) at h
  unfold t;omega
 have gOj:φ=d₁+2*dy:=by
  have eq:=congrArg jO A.lU.odd_eq
  have dn:=nz _ A.lU.abU
  rw[EU A.lU.next_ne (pow_ne_zero _ dn),El dn,spatialDegree_algebraMap] at eq
  exact eq
 have aCap:a<=t:=by
  have e:=D.uh3 2
  change (D.gj 2).natDegree<=D.W_F+1-5242875 at e
  have w0:5242874<=D.W_F:=by have h:=D.hWF_lo;change 5242875<=D.W_F+1 at h;omega
  unfold a t;omega
 have hCap:h+2<=t:=by
  have e:=D.uh3 1
  change (D.gj 1).natDegree<=D.W_F+1-3145725 at e
  have w0:5242874<=D.W_F:=by have h:=D.hWF_lo;change 5242875<=D.W_F+1 at h;omega
  unfold h t;omega
 have⟨Rn,Rlo⟩:=ft4 s p0 bn p q r qn p2 q2 r2 R T Tn norm cap gateI
 obtain⟨fin10,fin2,fin3⟩:=lPe A p0 bn qn r p2 q2 r2 Rn Tn norm cn cap aij width On
 have Pcap:2*dp<=a+h-d₁-1:=by
  have hh:=A.fre bn (A.cN6 cn)
  change 2*dp<=((D.gj 2).natDegree:ℤ)+((D.gj 1).natDegree:ℤ)-2097152-d₁-1 at hh
  unfold a h;linarith only[hh]
 have Fcap:2*fo+1<=d₁:=u5M _ A.nextOdd_ne
 have Ccap:4*dc<=d₁+2*fo:=A.lvS cn
 have OU:e<=φ+t-4\/e<=2*φ+2*ε-2:=by
  have rcap:=djf s r r2
  exact djh s q r qn uN nRs rcap
 let bPol:=ji (C (jF.coeff 1))*(ji (D.gj 2))^2*R^4
 have cnPol:=nz _ (C_ne_zero.mpr ue4.2.1)
 have anPol:=nz _ D.GV
 have relPol:E₀=Kd+bPol:=utn s p q r p2 q2 r2 R T norm
 have bdegPol:jO bPol=2*a+4*ρ:=by
  unfold bPol
  rw[EU (mul_ne_zero cnPol (pow_ne_zero _ anPol)) (pow_ne_zero _ Rn),
   EU cnPol (pow_ne_zero _ anPol),El anPol,El Rn,
   spatialDegree_algebraMap,spatialDegree_algebraMap,natDegree_C]
  push_cast;simp only[a,ρ,zero_add]
 have polar:e<=k\/e<=2*a+4*ρ:=by
  have hd:=ukm (relPol ▸ EN)
  rw[<- relPol,bdegPol] at hd
  exact le_max_iff.mp hd
 have plane:2*(dp+ρ)<=2*dy+t-4\/4*(dp+ρ)<=4*dy+2*(h+t-φ)-ε-7:=
  A.frf bn qn (A.cN6 cn) Rn p2 q2 width On
 have zCap:((sY.denominator (D.gj 2)).natDegree:ℤ)<=a:=by
  obtain⟨g,gn,_,fact⟩:=VE.u6m (D.gj 2) D.GV
  have hdn:sY.denominator (D.gj 2)≠0:=
   fun h=>D.GV (by simpa [h] using fact.symm)
  have hd:=congrArg Polynomial.natDegree fact
  rw[Polynomial.natDegree_mul gn hdn] at hd
  unfold a
  omega
 have row:=nTD (t:=t) (z:=((sY.denominator (D.gj 2)).natDegree:ℤ)) (l:=l) (dy:=dy) (n0:=D.n0) (n1:=D.n1) (n3:=D.n3) (by positivity) (by positivity) (by positivity) (by positivity)
  zCap (by simp[l]) gateI fin2 fin3 u1B aCap hCap (le_max_left 0 _) kcap phiCap gOj (by unfold dy;positivity)
  Pcap Fcap Ccap Rlo fin10 OU polar (A.hR5 bn qn Rn p2 q2 width) plane
  (Int.natCast_nonneg (Ef.HV D)) noNq79 noPair79
 exact row
end NativeGlobal311
end ProximityPrize.SubmissionBinaryLower.ujB
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial lY lY.kA Hv
open Fl ubl
open ucb ucZ
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxRecDepth 5400
set_option maxHeartbeats 1950000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation (priority:=high) "X" => Polynomial.X
private theorem nUB{D:kA}(S:pX D)(n d:K[X])
  (dn:d≠0)(rep:Ec S=ji n/ji d):
  (D.Az.card:ℤ)<=(d.natDegree:ℤ)+1048575+max 0 (jO (Ec S)-1048575)+
   ((D.a0+D.a1:ℕ):ℤ)+(u4v D n d).card:=by
 let diff:=d*D.P+n
 let low:=(Finset.univ:Finset I)\ugY D
 let highFits:=D.Az\low
 let good:=highFits\u4v D n d
 have nz (P:K[X])(pn:P≠0):ji P≠0:=fun z=>pn
  ((IsFractionRing.injective K[X] E) (by simpa using z))
 have df:diff≠0:=by
  intro z
  have nForm:n=d*D.P:=by
   unfold diff at z
   exact(eq_neg_of_add_eq_zero_right z).trans (CharTwo.neg_eq _)
  have vForm:Ec S=ji D.P:=by
   rw[rep,nForm,map_mul]
   field_simp[nz _ dn]<;>ring
  let δ:=S.p.comp (X^2)
  have δn:δ≠0:=fun e=>S.hp ((uhb _).mp e)
  change ji S.R/ji δ=ji D.P at vForm
  have Ve:=(div_eq_iff (nz _ δn)).mp vForm
  apply S.dxw
  change δ*D.P+S.R=0
  apply IsFractionRing.injective K[X] E
  rw[map_add,map_mul,map_zero,Ve]
  linear_combination CharTwo.two_eq_zero (R:=E)*ji δ*ji D.P
 have roots (i:I)(hi:i∈good):(X-C (BinaryIRSProfile.domain i))^1∣diff:=by
  obtain⟨h,nMiss⟩:=Finset.mem_sdiff.mp hi
  obtain⟨fit,notLow⟩:=Finset.mem_sdiff.mp h
  have high:i∈ugY D:=by
   by_contra h
   exact notLow (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,h⟩)
  have matched:n.eval (BinaryIRSProfile.domain i)=D.y i*d.eval (BinaryIRSProfile.domain i):=by
   by_contra neu
   exact nMiss (Finset.mem_filter.mpr ⟨high,neu⟩)
  rw[pow_one]
  apply dvd_iff_isRoot.mpr
  change diff.eval (BinaryIRSProfile.domain i)=0
  unfold diff
  rw[eval_add,eval_mul,D.hagree i fit,matched,mul_comm (d.eval (BinaryIRSProfile.domain i)),CharTwo.add_self_eq_zero]
 have rootCount:=utE good BinaryIRSProfile.domain BinaryIRSProfile.domain.injective
  diff df (fun _=>1) roots
 simp only[Finset.sum_const,Nat.nsmul_eq_mul,mul_one] at rootCount
 have lowFits:(D.Az∩low).card<=D.a0+D.a1:=by
  have sub:D.Az∩low⊆(D.Az.filter fun i=>D.k i=0) ∪
    (D.Az.filter fun i=>D.k i=1):=by
   intro i hi
   obtain⟨hit,lo⟩:=Finset.mem_inter.mp hi
   have small:D.k i<2:=by
    by_contra! h
    exact(Finset.mem_sdiff.mp lo).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
   simp only[Finset.mem_union,Finset.mem_filter,hit,true_and]
   omega
  have card₀:(D.Az.filter fun i=>D.k i=0).card=D.a0:=by
   unfold kA.a0
   congr 1
  have card₁:(D.Az.filter fun i=>D.k i=1).card=D.a1:=by
   unfold kA.a1
   congr 1
  rw[<- card₀,<- card₁]
  exact(Finset.card_le_card sub).trans (Finset.card_union_le
   (D.Az.filter fun i=>D.k i=0) (D.Az.filter fun i=>D.k i=1))
 have count₁:highFits.card+(D.Az∩low).card=D.Az.card:=
  Finset.card_sdiff_add_card_inter D.Az low
 have count₂:highFits.card<=good.card+(u4v D n d).card:=Finset.card_le_card_sdiff_add_card
 have vD:(n.natDegree:ℤ)<=(d.natDegree:ℤ)+1048575+max 0 (jO (Ec S)-1048575):=by
  by_cases nn:n=0
  ·rw[nn,natDegree_zero];omega
  have g:=congrArg jO rep
  rw[ufz (nz _ nn) (nz _ dn),spatialDegree_algebraMap,spatialDegree_algebraMap] at g
  omega
 have p:=(natDegree_add_le (d*D.P) n)
 have e:=natDegree_mul_le (p:=d) (q:=D.P)
 have cap:=D.hPdeg
 change D.P.natDegree<=1048575 at cap
 change diff.natDegree<=max (d*D.P).natDegree n.natDegree at p
 omega
theorem l5x{D:kA}(S:pX D)
  (p0:S.P0=0)(bn:D.gj 1≠0)(width:D.W_F+1-5*wY+2*(D.n0+D.n1)<537681)
  (gap:udD.G_val D.W_F D.k D.Az<86001)(few:D.Az.card<=1483004)
  (g49:428920<=D.W_F-5242874+4*D.n0+2*D.n1 ->
   udD.G_val D.W_F D.k D.Az+((D.Az.card-1476421:ℕ):ℤ)<56000)
  (p q r:K[X])(qn:q≠0)(p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative)(r2:r^2=(D.gj 1*D.gj 0).derivative)
  (ratioRoot:E)(ratio:ratioRoot^2=ji q/Hj (St D))
  (nonflat:rationalDerivative ratioRoot≠0)(small: ∀ i,D.k i<=3):False:=by
 have On:Hj (St D)≠0:=by
  intro z
  rw[z,div_zero] at ratio
  have h:=sq_eq_zero_iff.mp ratio
  apply nonflat
  rw[h]
  exact(uh9 _).mpr ⟨0,by simp⟩
 have width74:D.W_F+1-5*wY+2*(D.n0+D.n1)<537681:=by omega
 obtain⟨data⟩:=l5N S p0 bn width74 q r qn q2 r2 On ratioRoot ratio nonflat
 obtain⟨n,d,dn,XA,rep⟩:=eep (Ec S)
 have nz (P:K[X])(pn:P≠0):ji P≠0:=fun z=>pn
  ((IsFractionRing.injective K[X] E) (by simpa using z))
 have mn:jF≠0:=fun z=>by have h:=UZ;rw[z,natDegree_zero] at h;omega
 have centre:=cLO S p0 (ji q) (ji r) (ji jF) (nz _ mn)
  (by rw[<-map_pow,q2]) (by rw[<-map_pow,r2])
 have cost:=l5M S q data bn qn p r n d dn XA rep p2 q2 r2 centre small
 have count:=nUB S n d dn rep
 have fit:=D.hAz_card
 change 1476421<=D.Az.card at fit
 have lo:=D.hWF_lo
 change 5242875<=D.W_F+1 at lo
 change D.W_F+1-5242875+2*(D.n0+D.n1)<537681 at width
 rw[cbV] at gap g49
 have sum:=D.u9z
 obtain⟨a0,a1,_,a3⟩:=D.cxh
 by_cases aIp:428920<=D.W_F-5242874+4*D.n0+2*D.n1
 ·have g:=g49 aIp
  omega
 ·omega
theorem l5z{D:kA}(S:pX D)
  (p0:S.P0=0)(bn:D.gj 1≠0)
  (high:utS D)
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<537681)
  (gap:udD.G_val D.W_F D.k D.Az<86001)(few:D.Az.card<=1483004)
  (g49:428920<=D.W_F-5242874+4*D.n0+2*D.n1 ->
   udD.G_val D.W_F D.k D.Az+((D.Az.card-1476421:ℕ):ℤ)<56000)
  (p q r:K[X])(qn:q≠0)(p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative)(r2:r^2=(D.gj 1*D.gj 0).derivative)
  (small: ∀ i,D.k i<=3):(∃ u:E,St D=u^2)\/Nonempty (alJ S p q r):=by
 have width74:D.W_F+1-5*wY+2*(D.n0+D.n1)<537681:=by omega
 rcases l5w S p0 bn high width74 p q r p2 q2 r2 with sq|⟨L,eq,nf⟩|data
 ·exact Or.inl sq
 ·exact(l5x S p0 bn width gap few g49 p q r qn p2 q2 r2 L eq nf small).elim
 ·exact Or.inr data
private theorem nRe(x n:ℕ):(44400-((min 8300 x:ℕ):ℤ)-(n:ℤ)/204)-(n:ℤ)/3<=56000:=by omega
private theorem nRg(x n:ℕ):(56000-(n:ℤ)/40-((min 16800 x:ℕ):ℤ))-(n:ℤ)/3<=56000:=by omega
theorem l2b{u₀ u₁:I->K}{seedPower:ℕ}{f:Model u₀ u₁ seedPower}
  {z:K}{P:K[X]}{Az:Finset I}(native:Hz f z P Az)
  (low:ami native)(iMX:ujF.aUK f)
  (plane6410:f.WF-5242874+2*(ucg.count f.k 0+ucg.count f.k 1)<537681)
  (gap:udD.G_val f.WF f.k Az<86001)(window:Xo f)
  (gap49:428920<=f.WF-5242874+4*ucg.count f.k 0+2*ucg.count f.k 1 ->
   udD.G_val f.WF f.k Az+((Az.card-1476421:ℕ):ℤ)<((if 541200<=f.WF-5242874+4*ucg.count f.k 0+2*ucg.count f.k 1 then (44400-((min 8300 (3*((f.WF-5242874+4*ucg.count f.k 0+2*ucg.count f.k 1)-541200)/10):ℕ):ℤ)-(ucg.count f.k 3:ℤ)/204) else (56000-(ucg.count f.k 3:ℤ)/40-((min 16800 (((f.WF-5242874+4*ucg.count f.k 0+2*ucg.count f.k 1)-428920)/5):ℕ):ℤ)))-(ucg.count f.k 3:ℤ)/3))
  (S:pX native.D)(p0:S.P0=0)(bn:native.D.gj 1≠0)
  (ab7:ubQ.upf native.D):
  let D:=native.D
  ∃ p q r:K[X],q≠0/\p^2=(D.gj 2*D.gj 0).derivative /\
   q^2=(D.gj 2*D.gj 1).derivative/\r^2=(D.gj 1*D.gj 0).derivative /\
   ((∃ u:E,St D=u^2)\/Nonempty (alJ S p q r)):=by
 obtain⟨high,width74⟩:=djg native ⟨low.gapLo,low.degreeHi,low.orderCap⟩ iMX
 specialize high ab7
 have width:native.D.W_F+1-5*wY+2*(native.D.n0+native.D.n1)<537681:=by
  have tight:=iMX.plane6408
  have cap (i:I):f.k i<=3:=native.orders ▸ low.orderCap i
  have hs:=ucg.ueQ native cap
  rw[native.weight,hs.1,hs.2.1]
  norm_num[wY]
  omega
 have gapD:udD.G_val native.D.W_F native.D.k native.D.Az<86001:=by
  rw[native.weight,native.orders,native.fitSet]
  exact gap
 have g49:428920<=native.D.W_F-5242874+4*native.D.n0+2*native.D.n1 ->
   udD.G_val native.D.W_F native.D.k native.D.Az+((native.D.Az.card-1476421:ℕ):ℤ)<56000:=by
  have cap (i:I):f.k i<=3:=native.orders ▸ low.orderCap i
  have hs:=ucg.ueQ native cap
  rw[native.weight,hs.1,hs.2.1,native.orders,native.fitSet]
  intro aIp
  refine lt_of_lt_of_le (gap49 aIp) ?_
  split_ifs
  ·exact nRe _ _
  ·exact nRg _ _
 obtain⟨p,q,r,qn,p2,q2,r2⟩:=cLN bn width74
 exact⟨p,q,r,qn,p2,q2,r2,l5z S p0 bn high width gapD low.shell g49 p q r qn p2 q2 r2 low.orderCap⟩
end ProximityPrize.SubmissionBinaryLower.ubQ
namespace ProximityPrize.SubmissionBinaryLower.ucl
open Polynomial ubl lY Fl ubQ
open jZ u50 BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] jF
set_option maxHeartbeats 1400000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:kA}{s:pX D}{p q r:K[X]}{R T:E}
variable {A:CQ s p q R T}
variable {B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q}
set_option maxHeartbeats 1950000
theorem mHG[ProximityPrize.SubmissionBinaryLower.ucl.ExpenseProof69](input:aeF A r)(zero:A.ag5 B=0)(nb:¬T60.uoJ A B r)
  (e8gate:uqt (pU A B r) ((sY.denominator (D.gj 2)).natDegree:ℚ))
  (gate:Xu (pU A B r)
    ((sY.denominator (D.gj 2)).natDegree:ℚ))
  (base:bP7 (pU A B r)
    ((sY.denominator (D.gj 2)).natDegree:ℚ)):
  aku (pU A B r) ((sY.denominator (D.gj 2)).natDegree:ℚ) /\
  (aei (pU A B r) ((sY.denominator (D.gj 2)).natDegree:ℚ)\/T60.u9Z A B r):=by
 have no:¬a8B (pU A B r)
   ((sY.denominator (D.gj 2)).natDegree:ℚ):=by
  rintro(t|t|t)
  ·exact(not_le.mpr base.op3) t
  ·exact(not_le.mpr base.op2) t
  exact(not_le.mpr base.op1) t
 have hs:1000*((D.W_F:ℤ)-5242874)+1300*(2*(D.n0:ℤ)+(D.n1:ℤ))<=320796000+1197*(D.n3:ℤ):=by
  have h:=base.short39
  simp only[pU] at h
  apply(Int.cast_le (R:=ℚ)).mp
  push_cast at h ⊢
  exact h
 have ht:1000*((D.W_F:ℤ)-5242874)+1317*((D.n0:ℤ)+(D.n1:ℤ))<=324779000+1145*(D.n3:ℤ):=by
  have h:=base.tight42
  simp only[pU] at h
  apply(Int.cast_le (R:=ℚ)).mp
  push_cast at h ⊢
  exact h
 have free (d:A.OR B r):um0 d 1 1 1:=by
  intro x m kind site pr
  left
  simp[ji]
 obtain⟨_,proof⟩:=(hTH 1 1 1 one_ne_zero one_ne_zero one_ne_zero
  free input zero nb hs ht gate e8gate).resolve_left no
 rcases proof with proof|FL
 ·simp only[natDegree_one,Nat.cast_zero,ubQ.ukG,Nat.zero_sub,mul_zero] at proof
  have fit:=mHJ base (dsu input zero) gate proof
  exact⟨fit.hTS base.uii.n3,.inl fit⟩
 have ws:=FL.2.2 1 1 1 one_ne_zero one_ne_zero one_ne_zero free
 dsimp only at ws
 simp only[natDegree_one,Nat.cast_zero,ubQ.ukG,Nat.zero_sub,mul_zero] at ws
 exact⟨lkK (P:=128) (by decide) (by unfold jZ.jY.uwV;decide) (dsu input zero) gate base.uii FL.1 FL.2.1 rfl ws,.inr FL⟩
theorem mHI[ProximityPrize.SubmissionBinaryLower.T60.MoveProof69](hp:T60.uoJ A B r)
  (gate:Xu (pU A B r)
    ((sY.denominator (D.gj 2)).natDegree:ℚ))
  (base:axw (pU A B r)
    ((sY.denominator (D.gj 2)).natDegree:ℚ)):
  aku (pU A B r) ((sY.denominator (D.gj 2)).natDegree:ℚ):=by
 have free (d:A.OR B r):um0 d 1 1 1:=by
  intro x m kind site pr
  left
  simp[ji]
 have pay:=hp 1 1 1 one_ne_zero one_ne_zero one_ne_zero free
 simp only[natDegree_one,Nat.cast_zero] at pay
 exact T60.MoveProof69.fit base gate pay
end ProximityPrize.SubmissionBinaryLower.ucl
section
namespace ProximityPrize.SubmissionBinaryLower.ucb
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY jF)
open ubi ubw ucZ ucK lY
open udD (G_val)
open ucg (count)
open Hv LG sY
open ujF ubQ Fl
open scoped Classical BigOperators
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
set_option maxHeartbeats 1950000
set_option maxRecDepth 12400
def fAt:Prop:=
 ∀ {u₀ u₁:I->K}{q:ℕ},q=1\/q=2 -> ∀ f:Model u₀ u₁ q,
  Xo f->aUK f->aJI f ->
  (f.WF-5242874+2*(count f.k 0+count f.k 1)<=537680) ->
  ∀ (S:Finset K)(P:K->K[X])(Az:K->Finset I),
   (∀ z∈S,Nonempty (Hz f z (P z) (Az z))) ->
   (∀ z∈S,G_val f.WF f.k (Az z)<86001) ->
   ∀ z∈S,∀ d:Hz f z (P z) (Az z),ami d ->
    ∀ s:pX d.D,s.P0=0->d.D.gj 1≠0 ->
     rationalDerivative (St d.D)=0->upf d.D ->
     ∀ den:K[X][X],IsReduced ((f.F.coeff 1).coeff 4) den ->
     (denominator (d.D.gj 2)).natDegree=den.natDegree ->
     PC u₀ u₁ q S P Az (uhT q)
open ubQ.ub2 VE uee uea
open lY.pX
private theorem nTJ(wf n m z v:ℕ)
 (part:n+m+z+v=2097152)
 (QZ: ¬7*wf+2097152+8<8*(z+2*v)+3*v+23*1048575):
 2097163+11*v<=7*(wf+1-5*1048575)+8*(n+m):=by omega
private theorem nTL{D:kA}{s:pX D}(ng: ¬ u1W s):
  ¬7*D.W_F+2097152+8<8*(D.n2+2*D.n3)+3*D.n3+23*wY:=by
 intro num
 exact ng (l7X s (l5G s num))
private theorem nTK{D:kA}{s:pX D}(ng: ¬ u1W s):
  2097163+11*D.n3<=7*cost D+8*(D.n0+D.n1):=
 nTJ _ _ _ _ _ D.asJ (nTL ng)
private theorem nTM{D:kA}(ab7:upf D){s:pX D}
  (p0:s.P0≠0)(mid:D.gj 1≠0)(ng: ¬ u1W s)
  (wronskians:D.gj 1≠0 -> ∃ p qWr r:K[X],qWr≠0 /\
    p^2=(D.gj 2*D.gj 0).derivative/\qWr^2=(D.gj 2*D.gj 1).derivative /\
    r^2=(D.gj 1*D.gj 0).derivative)
  (obj: ¬ ujH D)(sm:(ac7 D).card<=299639)
  (sh:1000*cost D+1300*(2*D.n0+D.n1)<=320796000+1197*D.n3)
  (sh41b:1000*cost D+1278*(2*D.n0+D.n1)<=319555000+1210*D.n3)
  (wr72:1000*cost D+1275*(2*D.n0+D.n1)<=319678000+1200*D.n3)
  (sh63:1000*cost D+1266*(2*D.n0+D.n1)<=319953000+1186*D.n3):flT s:=by
 obtain⟨κ,kd,mh⟩:=u7l
 obtain⟨p,Q,r,qn,p2,q2,r2⟩:=wronskians mid
 obtain⟨aQL⟩:=gb0 ab7 s p Q r κ p0 p2 q2 r2 mid qn (by omega) (by omega) (by omega) mh kd
  (fun h=>ng ⟨κ,kd,mh,h⟩)
 exact⟨aQL,obj,nTK ng,sh,mid,sh41b⟩
private theorem nTH{u₀ u₁:I->K}{q:ℕ}{f:Model u₀ u₁ q}
  {z:K}{P:K[X]}{Az:Finset I}
  (window:Xo f)(gates:aUK f)
  (d:Hz f z P Az)(low:ami d)(s:pX d.D)
  (wronskians:d.D.gj 1≠0 -> ∃ p qWr r:K[X],qWr≠0 /\
    p^2=(d.D.gj 2*d.D.gj 0).derivative/\qWr^2=(d.D.gj 2*d.D.gj 1).derivative /\
    r^2=(d.D.gj 1*d.D.gj 0).derivative)
  (obj: ¬ ujH d.D)(ab7:upf d.D):
  u1W s\/flT s:=by
 rcases gates.GW d low.orderCap ab7 s with gate|⟨p0,_,mid,ng⟩
 ·exact Or.inl gate
 ·right
  have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
  have hs:=ucg.ueQ d cap
  have sh:1000*cost d.D+1300*(2*d.D.n0+d.D.n1)<=320796000+1197*d.D.n3:=by
   rw[cost,d.weight,hs.1,hs.2.1,hs.2.2.2]
   norm_num[wY]
   have sh:=gates.short39
   clear*-sh
   omega
  have sh41b:1000*cost d.D+1278*(2*d.D.n0+d.D.n1)<=319555000+1210*d.D.n3:=by
   rw[cost,d.weight,hs.1,hs.2.1,hs.2.2.2]
   norm_num[wY]
   have sh:=gates.short41b
   clear*-sh
   omega
  have wr72:1000*cost d.D+1275*(2*d.D.n0+d.D.n1)<=319678000+1200*d.D.n3:=by
   rw[cost,d.weight,hs.1,hs.2.1,hs.2.2.2]
   norm_num[wY]
   have sh:=gates.wr72
   clear*-sh
   omega
  have sh63:1000*cost d.D+1266*(2*d.D.n0+d.D.n1)<=319953000+1186*d.D.n3:=by
   rw[cost,d.weight,hs.1,hs.2.1,hs.2.2.2]
   norm_num[wY]
   have sh:=gates.short63
   clear*-sh
   omega
  exact nTM ab7 p0 mid ng wronskians obj (iB9 d low.orderCap window.charge) sh sh41b wr72 sh63
open ucg udj ujF Ef BE in
private theorem nUA{u₀ u₁:I->K}{q:ℕ}{f:Model u₀ u₁ q}
  {S:Finset K}{P:K->K[X]}{Az:K->Finset I}{z:K}(hq:q=1\/q=2)(window:Xo f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=537680)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=324779000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
  (d:Hz f z (P z) (Az z))(low:ami d)
  (den:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (btO:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (untame: ¬dFD d.D):
  PC u₀ u₁ q S P Az (uhT q):=by
 have ev:=uqZ window
 have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
 have afE:=ucg.ueQ d cap
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<=f.WF at w
 have upper:=window.weightCap
 have threeCount:(udj.three f).card=count f.k 3:=rfl
 have wl:=window.lower
 unfold dFD at untame
 rw[d.weight,afE.1,afE.2.1,afE.2.2.2,btO,<-uss d] at untame
 have row:297493*1000000<=1000000*((f.WF:ℤ)-5242874)+2416768*(count f.k 0:ℤ)+1208279*(count f.k 1:ℤ)
   -1107703*(count f.k 3:ℤ)-74453*(den.natDegree:ℤ)+33295*(tM f:ℤ):=by omega
 rcases ecn hq window plane tight42 native gap cap den red with paid|saved
 ·exact paid
 have pass:=u51.abt q hq _ _ _ _ (tM f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) saved row
 obtain⟨E',n,parts,OZ,sub,cov,tickets,tot⟩:=
  u51.Tr hq f window cap upper (by omega) den red S P Az native gap pass
 refine⟨E',n,parts,OZ,sub,cov,tickets,tot.trans ?_⟩
 unfold uhT acI acH
 omega
open ucg udj ujF Ef BE in
private theorem nvo{u₀ u₁:I->K}{q:ℕ}{f:Model u₀ u₁ q}
  {S:Finset K}{P:K->K[X]}{Az:K->Finset I}{z:K}(hq:q=1\/q=2)(window:Xo f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=537680)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=324779000+1145*count f.k 3)
  (short:1000*(f.WF-5242874)+1278*(2*count f.k 0+count f.k 1)<=319555000+1210*count f.k 3)
  (native: ∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
  (d:Hz f z (P z) (Az z))(low:ami d)
  (den:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (btO:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (row:ujB.aLp d.D):
  PC u₀ u₁ q S P Az (uhT q):=by
 have ev:=uqZ window
 have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
 have afE:=ucg.ueQ d cap
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<=f.WF at w
 have upper:=window.weightCap
 have threeCount:(udj.three f).card=count f.k 3:=rfl
 have wl:=window.lower
 unfold ujB.aLp at row
 rw[d.weight,afE.1,afE.2.1,afE.2.2.2,btO] at row
 have pass:=ek9.abt q hq _ _ _ _ (tM f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) row
 obtain⟨E',n,parts,OZ,sub,cov,tickets,tot⟩:=
  ek9.Tr hq f window cap upper (by omega) den red S P Az native gap pass
 refine⟨E',n,parts,OZ,sub,cov,tickets,tot.trans ?_⟩
 unfold uhT acI acH
 omega
open ucg udj ujF Ef BE in
private theorem nvp{u₀ u₁:I->K}{q:ℕ}{f:Model u₀ u₁ q}
  {S:Finset K}{P:K->K[X]}{Az:K->Finset I}{z:K}(hq:q=1\/q=2)(window:Xo f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=537680)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=324779000+1145*count f.k 3)
  (short:1000*(f.WF-5242874)+1278*(2*count f.k 0+count f.k 1)<=319555000+1210*count f.k 3)
  (native: ∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
  (d:Hz f z (P z) (Az z))(low:ami d)
  (den:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (btO:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (row:ujB.aDA d.D):
  PC u₀ u₁ q S P Az (uhT q):=by
 have ev:=uqZ window
 have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
 have afE:=ucg.ueQ d cap
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<=f.WF at w
 have upper:=window.weightCap
 have threeCount:(udj.three f).card=count f.k 3:=rfl
 have wl:=window.lower
 unfold ujB.aDA at row
 rw[d.weight,afE.1,afE.2.1,afE.2.2.2,btO] at row
 have pass:=ela.abt q hq _ _ _ _ (tM f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) row
 obtain⟨E',n,parts,OZ,sub,cov,tickets,tot⟩:=
  ela.Tr hq f window cap upper (by omega) den red S P Az native gap pass
 refine⟨E',n,parts,OZ,sub,cov,tickets,tot.trans ?_⟩
 unfold uhT acI acH
 omega
open ucg udj ujF Ef BE in
private theorem nvq{u₀ u₁:I->K}{q:ℕ}{f:Model u₀ u₁ q}
  {S:Finset K}{P:K->K[X]}{Az:K->Finset I}{z:K}(hq:q=1\/q=2)(window:Xo f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=537680)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=324779000+1145*count f.k 3)
  (short:1000*(f.WF-5242874)+1278*(2*count f.k 0+count f.k 1)<=319555000+1210*count f.k 3)
  (native: ∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
  (d:Hz f z (P z) (Az z))(low:ami d)
  (den:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (btO:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (row:ujB.blH d.D):
  PC u₀ u₁ q S P Az (uhT q):=by
 have ev:=uqZ window
 have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
 have afE:=ucg.ueQ d cap
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<=f.WF at w
 have upper:=window.weightCap
 have threeCount:(udj.three f).card=count f.k 3:=rfl
 have wl:=window.lower
 unfold ujB.blH at row
 rw[d.weight,afE.1,afE.2.1,afE.2.2.2,btO] at row
 have pass:=elb.abt q hq _ _ _ _ (tM f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) row
 obtain⟨E',n,parts,OZ,sub,cov,tickets,tot⟩:=
  elb.Tr hq f window cap upper (by omega) den red S P Az native gap pass
 refine⟨E',n,parts,OZ,sub,cov,tickets,tot.trans ?_⟩
 unfold uhT acI acH
 omega
open ucg udj ujF Ef BE in
private theorem nvr{u₀ u₁:I->K}{q:ℕ}{f:Model u₀ u₁ q}
  {S:Finset K}{P:K->K[X]}{Az:K->Finset I}{z:K}(hq:q=1\/q=2)(window:Xo f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=537680)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=324779000+1145*count f.k 3)
  (short:1000*(f.WF-5242874)+1278*(2*count f.k 0+count f.k 1)<=319555000+1210*count f.k 3)
  (native: ∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
  (d:Hz f z (P z) (Az z))(low:ami d)
  (den:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (btO:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (row:ujB.bhL d.D):
  PC u₀ u₁ q S P Az (uhT q):=by
 have ev:=uqZ window
 have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
 have afE:=ucg.ueQ d cap
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<=f.WF at w
 have upper:=window.weightCap
 have threeCount:(udj.three f).card=count f.k 3:=rfl
 have wl:=window.lower
 unfold ujB.bhL at row
 rw[d.weight,afE.1,afE.2.1,afE.2.2.2,btO] at row
 have pass:=elc.abt q hq _ _ _ _ (tM f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) row
 obtain⟨E',n,parts,OZ,sub,cov,tickets,tot⟩:=
  elc.Tr hq f window cap upper (by omega) den red S P Az native gap pass
 refine⟨E',n,parts,OZ,sub,cov,tickets,tot.trans ?_⟩
 unfold uhT acI acH
 omega
open ucg udj ujF Ef BE in
private theorem nvs{u₀ u₁:I->K}{q:ℕ}{f:Model u₀ u₁ q}
  {S:Finset K}{P:K->K[X]}{Az:K->Finset I}{z:K}(hq:q=1\/q=2)(window:Xo f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=537680)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=324779000+1145*count f.k 3)
  (short:1000*(f.WF-5242874)+1278*(2*count f.k 0+count f.k 1)<=319555000+1210*count f.k 3)
  (native: ∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
  (d:Hz f z (P z) (Az z))(low:ami d)
  (den:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (btO:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (row:ujB.bOo d.D):
  PC u₀ u₁ q S P Az (uhT q):=by
 have ev:=uqZ window
 have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
 have afE:=ucg.ueQ d cap
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<=f.WF at w
 have upper:=window.weightCap
 have threeCount:(udj.three f).card=count f.k 3:=rfl
 have wl:=window.lower
 unfold ujB.bOo at row
 rw[d.weight,afE.1,afE.2.1,afE.2.2.2,btO] at row
 have pass:=eld.abt q hq _ _ _ _ (tM f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) row
 obtain⟨E',n,parts,OZ,sub,cov,tickets,tot⟩:=
  eld.Tr hq f window cap upper (by omega) den red S P Az native gap pass
 refine⟨E',n,parts,OZ,sub,cov,tickets,tot.trans ?_⟩
 unfold uhT acI acH
 omega
open ucg udj ujF Ef BE in
private theorem nvt{u₀ u₁:I->K}{q:ℕ}{f:Model u₀ u₁ q}
  {S:Finset K}{P:K->K[X]}{Az:K->Finset I}{z:K}(hq:q=1\/q=2)(window:Xo f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=537680)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=324779000+1145*count f.k 3)
  (short:1000*(f.WF-5242874)+1278*(2*count f.k 0+count f.k 1)<=319555000+1210*count f.k 3)
  (native: ∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
  (d:Hz f z (P z) (Az z))(low:ami d)
  (den:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (btO:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (row:ujB.aq6 d.D):
  PC u₀ u₁ q S P Az (uhT q):=by
 have ev:=uqZ window
 have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
 have afE:=ucg.ueQ d cap
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<=f.WF at w
 have upper:=window.weightCap
 have threeCount:(udj.three f).card=count f.k 3:=rfl
 have wl:=window.lower
 unfold ujB.aq6 at row
 rw[d.weight,afE.1,afE.2.1,afE.2.2.2,btO] at row
 have pass:=ele.abt q hq _ _ _ _ (tM f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) row
 obtain⟨E',n,parts,OZ,sub,cov,tickets,tot⟩:=
  ele.Tr hq f window cap upper (by omega) den red S P Az native gap pass
 refine⟨E',n,parts,OZ,sub,cov,tickets,tot.trans ?_⟩
 unfold uhT acI acH
 omega
open ucg udj ujF Ef BE in
private theorem nvu{u₀ u₁:I->K}{q:ℕ}{f:Model u₀ u₁ q}
  {S:Finset K}{P:K->K[X]}{Az:K->Finset I}{z:K}(hq:q=1\/q=2)(window:Xo f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=537680)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=324779000+1145*count f.k 3)
  (short:1000*(f.WF-5242874)+1278*(2*count f.k 0+count f.k 1)<=319555000+1210*count f.k 3)
  (native: ∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
  (d:Hz f z (P z) (Az z))(low:ami d)
  (den:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (btO:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (row:ujB.apT d.D):
  PC u₀ u₁ q S P Az (uhT q):=by
 have ev:=uqZ window
 have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
 have afE:=ucg.ueQ d cap
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<=f.WF at w
 have upper:=window.weightCap
 have threeCount:(udj.three f).card=count f.k 3:=rfl
 have wl:=window.lower
 unfold ujB.apT at row
 rw[d.weight,afE.1,afE.2.1,afE.2.2.2,btO] at row
 have pass:=elf.abt q hq _ _ _ _ (tM f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) row
 obtain⟨E',n,parts,OZ,sub,cov,tickets,tot⟩:=
  elf.Tr hq f window cap upper (by omega) den red S P Az native gap pass
 refine⟨E',n,parts,OZ,sub,cov,tickets,tot.trans ?_⟩
 unfold uhT acI acH
 omega
open ucg udj ujF Ef BE in
private theorem nvv{u₀ u₁:I->K}{q:ℕ}{f:Model u₀ u₁ q}
  {S:Finset K}{P:K->K[X]}{Az:K->Finset I}{z:K}(hq:q=1\/q=2)(window:Xo f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=537680)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=324779000+1145*count f.k 3)
  (short:1000*(f.WF-5242874)+1278*(2*count f.k 0+count f.k 1)<=319555000+1210*count f.k 3)
  (native: ∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
  (d:Hz f z (P z) (Az z))(low:ami d)
  (den:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (btO:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (row:ujB.aBO d.D):
  PC u₀ u₁ q S P Az (uhT q):=by
 have ev:=uqZ window
 have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
 have afE:=ucg.ueQ d cap
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<=f.WF at w
 have upper:=window.weightCap
 have threeCount:(udj.three f).card=count f.k 3:=rfl
 have wl:=window.lower
 unfold ujB.aBO at row
 rw[d.weight,afE.1,afE.2.1,afE.2.2.2,btO] at row
 have pass:=elg.abt q hq _ _ _ _ (tM f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) row
 obtain⟨E',n,parts,OZ,sub,cov,tickets,tot⟩:=
  elg.Tr hq f window cap upper (by omega) den red S P Az native gap pass
 refine⟨E',n,parts,OZ,sub,cov,tickets,tot.trans ?_⟩
 unfold uhT acI acH
 omega
open ucg udj ujF Ef BE in
private theorem nvw{u₀ u₁:I->K}{q:ℕ}{f:Model u₀ u₁ q}
  {S:Finset K}{P:K->K[X]}{Az:K->Finset I}{z:K}(hq:q=1\/q=2)(window:Xo f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=537680)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=324779000+1145*count f.k 3)
  (short:1000*(f.WF-5242874)+1278*(2*count f.k 0+count f.k 1)<=319555000+1210*count f.k 3)
  (native: ∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
  (d:Hz f z (P z) (Az z))(low:ami d)
  (den:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (btO:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (row:ujB.aM3 d.D):
  PC u₀ u₁ q S P Az (uhT q):=by
 have ev:=uqZ window
 have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
 have afE:=ucg.ueQ d cap
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<=f.WF at w
 have upper:=window.weightCap
 have threeCount:(udj.three f).card=count f.k 3:=rfl
 have wl:=window.lower
 unfold ujB.aM3 at row
 rw[d.weight,afE.1,afE.2.1,afE.2.2.2,btO] at row
 have pass:=elh.abt q hq _ _ _ _ (tM f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) row
 obtain⟨E',n,parts,OZ,sub,cov,tickets,tot⟩:=
  elh.Tr hq f window cap upper (by omega) den red S P Az native gap pass
 refine⟨E',n,parts,OZ,sub,cov,tickets,tot.trans ?_⟩
 unfold uhT acI acH
 omega
open ucg udj ujF Ef BE in
private theorem nvx{u₀ u₁:I->K}{q:ℕ}{f:Model u₀ u₁ q}
  {S:Finset K}{P:K->K[X]}{Az:K->Finset I}{z:K}(hq:q=1\/q=2)(window:Xo f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=537680)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=324779000+1145*count f.k 3)
  (short:1000*(f.WF-5242874)+1278*(2*count f.k 0+count f.k 1)<=319555000+1210*count f.k 3)
  (native: ∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
  (d:Hz f z (P z) (Az z))(low:ami d)
  (den:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (btO:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (row:ujB.a2c d.D):
  PC u₀ u₁ q S P Az (uhT q):=by
 have ev:=uqZ window
 have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
 have afE:=ucg.ueQ d cap
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<=f.WF at w
 have upper:=window.weightCap
 have threeCount:(udj.three f).card=count f.k 3:=rfl
 have wl:=window.lower
 unfold ujB.a2c at row
 rw[d.weight,afE.1,afE.2.1,afE.2.2.2,btO] at row
 have pass:=eli.abt q hq _ _ _ _ (tM f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) row
 obtain⟨E',n,parts,OZ,sub,cov,tickets,tot⟩:=
  eli.Tr hq f window cap upper (by omega) den red S P Az native gap pass
 refine⟨E',n,parts,OZ,sub,cov,tickets,tot.trans ?_⟩
 unfold uhT acI acH
 omega
open ucg udj ujF Ef BE in
private theorem nvy{u₀ u₁:I->K}{q:ℕ}{f:Model u₀ u₁ q}
  {S:Finset K}{P:K->K[X]}{Az:K->Finset I}{z:K}(hq:q=1\/q=2)(window:Xo f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=537680)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=324779000+1145*count f.k 3)
  (short:1000*(f.WF-5242874)+1278*(2*count f.k 0+count f.k 1)<=319555000+1210*count f.k 3)
  (native: ∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
  (d:Hz f z (P z) (Az z))(low:ami d)
  (den:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (btO:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (row:ujB.aJN d.D):
  PC u₀ u₁ q S P Az (uhT q):=by
 have ev:=uqZ window
 have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
 have afE:=ucg.ueQ d cap
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<=f.WF at w
 have upper:=window.weightCap
 have threeCount:(udj.three f).card=count f.k 3:=rfl
 have wl:=window.lower
 unfold ujB.aJN at row
 rw[d.weight,afE.1,afE.2.1,afE.2.2.2,btO] at row
 have pass:=elj.abt q hq _ _ _ _ (tM f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) row
 obtain⟨E',n,parts,OZ,sub,cov,tickets,tot⟩:=
  elj.Tr hq f window cap upper (by omega) den red S P Az native gap pass
 refine⟨E',n,parts,OZ,sub,cov,tickets,tot.trans ?_⟩
 unfold uhT acI acH
 omega
open ucg udj ujF Ef BE in
private theorem nvz{u₀ u₁:I->K}{q:ℕ}{f:Model u₀ u₁ q}
  {S:Finset K}{P:K->K[X]}{Az:K->Finset I}{z:K}(hq:q=1\/q=2)(window:Xo f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=537680)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=324779000+1145*count f.k 3)
  (short:1000*(f.WF-5242874)+1278*(2*count f.k 0+count f.k 1)<=319555000+1210*count f.k 3)
  (native: ∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
  (d:Hz f z (P z) (Az z))(low:ami d)
  (den:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (btO:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (row:ujB.aF6 d.D):
  PC u₀ u₁ q S P Az (uhT q):=by
 have ev:=uqZ window
 have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
 have afE:=ucg.ueQ d cap
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<=f.WF at w
 have upper:=window.weightCap
 have threeCount:(udj.three f).card=count f.k 3:=rfl
 have wl:=window.lower
 unfold ujB.aF6 at row
 rw[d.weight,afE.1,afE.2.1,afE.2.2.2,btO] at row
 have pass:=elk.abt q hq _ _ _ _ (tM f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) row
 obtain⟨E',n,parts,OZ,sub,cov,tickets,tot⟩:=
  elk.Tr hq f window cap upper (by omega) den red S P Az native gap pass
 refine⟨E',n,parts,OZ,sub,cov,tickets,tot.trans ?_⟩
 unfold uhT acI acH
 omega
open ucg udj ujF Ef BE in
private theorem nvA{u₀ u₁:I->K}{q:ℕ}{f:Model u₀ u₁ q}
  {S:Finset K}{P:K->K[X]}{Az:K->Finset I}{z:K}(hq:q=1\/q=2)(window:Xo f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=537680)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=324779000+1145*count f.k 3)
  (short:1000*(f.WF-5242874)+1278*(2*count f.k 0+count f.k 1)<=319555000+1210*count f.k 3)
  (native: ∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
  (d:Hz f z (P z) (Az z))(low:ami d)
  (den:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (btO:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (row:ujB.bsj d.D):
  PC u₀ u₁ q S P Az (uhT q):=by
 have ev:=uqZ window
 have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
 have afE:=ucg.ueQ d cap
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<=f.WF at w
 have upper:=window.weightCap
 have threeCount:(udj.three f).card=count f.k 3:=rfl
 have wl:=window.lower
 unfold ujB.bsj at row
 rw[d.weight,afE.1,afE.2.1,afE.2.2.2,btO] at row
 have pass:=fAf.abt q hq _ _ _ _ (tM f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) row
 obtain⟨E',n,parts,OZ,sub,cov,tickets,tot⟩:=
  fAf.Tr hq f window cap upper (by omega) den red S P Az native gap pass
 refine⟨E',n,parts,OZ,sub,cov,tickets,tot.trans ?_⟩
 unfold uhT acI acH
 omega
open ucg udj ujF Ef BE in
private theorem nUp{u₀ u₁:I->K}{q:ℕ}{f:Model u₀ u₁ q}
  {S:Finset K}{P:K->K[X]}{Az:K->Finset I}{z:K}(hq:q=1\/q=2)(window:Xo f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=537680)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=324779000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
  (d:Hz f z (P z) (Az z))(low:ami d)
  (den:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (btO:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (row:ujB.Line60 d.D):
  PC u₀ u₁ q S P Az (uhT q):=by
 have ev:=uqZ window
 have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
 have afE:=ucg.ueQ d cap
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<=f.WF at w
 have upper:=window.weightCap
 have threeCount:(udj.three f).card=count f.k 3:=rfl
 have wl:=window.lower
 unfold ujB.Line60 at row
 rw[d.weight,afE.1,afE.2.1,afE.2.2.2,btO] at row
 rcases ecn hq window plane tight42 native gap cap den red with paid|saved
 ·exact paid
 have pass:=hCO.abt q hq _ _ _ _ (tM f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) saved row
 obtain⟨E',n,parts,OZ,sub,cov,tickets,tot⟩:=
  hCO.Tr hq f window cap upper (by omega) den red S P Az native gap pass
 refine⟨E',n,parts,OZ,sub,cov,tickets,tot.trans ?_⟩
 unfold uhT acI acH
 omega
open ucg udj ujF Ef BE in
private theorem ntO{u₀ u₁:I->K}{q:ℕ}{f:Model u₀ u₁ q}
  {S:Finset K}{P:K->K[X]}{Az:K->Finset I}{z:K}(hq:q=1\/q=2)(window:Xo f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=537680)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=324779000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
  (d:Hz f z (P z) (Az z))(low:ami d)
  (den:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (btO:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (row:ujB.enr d.D):
  PC u₀ u₁ q S P Az (uhT q):=by
 have ev:=uqZ window
 have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
 have afE:=ucg.ueQ d cap
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<=f.WF at w
 have upper:=window.weightCap
 have threeCount:(udj.three f).card=count f.k 3:=rfl
 have wl:=window.lower
 unfold ujB.enr at row
 rw[d.weight,afE.1,afE.2.1,afE.2.2.2,btO,<- Ef.uss d] at row
 have en:=Int.natCast_nonneg (tM f)
 have pass:=cV5.abt q hq ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1)
   (count f.k 3) (tM f) den.natDegree
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) en (Int.natCast_nonneg _)
   (by clear*-plane wl;omega) (by clear*-ev threeCount;omega)
   (by clear*-tight42 wl;omega) (by clear*-upper;omega) (by clear*-w;omega)
   row
 obtain⟨E',n,parts,OZ,sub,cov,tickets,tot⟩:=
  cV5.Tr hq f window cap (upper.trans (by decide)) (by omega) den red S P Az native gap pass
 refine⟨E',n,parts,OZ,sub,cov,tickets,tot.trans ?_⟩
 unfold uhT acI acH
 omega
open ucg udj ujF Ef BE in
private theorem ntN{u₀ u₁:I->K}{q:ℕ}{f:Model u₀ u₁ q}
  {S:Finset K}{P:K->K[X]}{Az:K->Finset I}{z:K}(hq:q=1\/q=2)(window:Xo f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=537680)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=324779000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
  (d:Hz f z (P z) (Az z))(low:ami d)
  (den:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (btO:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (row:ujB.eno d.D):
  PC u₀ u₁ q S P Az (uhT q):=by
 have ev:=uqZ window
 have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
 have afE:=ucg.ueQ d cap
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<=f.WF at w
 have upper:=window.weightCap
 have threeCount:(udj.three f).card=count f.k 3:=rfl
 have wl:=window.lower
 unfold ujB.eno at row
 rw[d.weight,afE.1,afE.2.1,afE.2.2.2,btO,<- Ef.uss d] at row
 have en:=Int.natCast_nonneg (tM f)
 have pass:=cQr.abt q hq ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1)
   (count f.k 3) (tM f) den.natDegree
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) en (Int.natCast_nonneg _)
   (by clear*-plane wl;omega) (by clear*-ev threeCount;omega)
   (by clear*-tight42 wl;omega) (by clear*-upper;omega) (by clear*-w;omega)
   row
 obtain⟨E',n,parts,OZ,sub,cov,tickets,tot⟩:=
  cQr.Tr hq f window cap upper (by omega) den red S P Az native gap pass
 refine⟨E',n,parts,OZ,sub,cov,tickets,tot.trans ?_⟩
 unfold uhT acI acH
 omega
open ucg udj ujF Ef BE in
private theorem nr3{u₀ u₁:I->K}{q:ℕ}{f:Model u₀ u₁ q}
  {S:Finset K}{P:K->K[X]}{Az:K->Finset I}{z:K}(hq:q=1\/q=2)(window:Xo f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=537680)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=324779000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
  (d:Hz f z (P z) (Az z))(low:ami d)
  (den:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (btO:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (row:ujB.elR d.D):
  PC u₀ u₁ q S P Az (uhT q):=by
 have ev:=uqZ window
 have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
 have afE:=ucg.ueQ d cap
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<=f.WF at w
 have upper:=window.weightCap
 have threeCount:(udj.three f).card=count f.k 3:=rfl
 have wl:=window.lower
 unfold ujB.elR at row
 rw[d.weight,afE.1,afE.2.1,afE.2.2.2,btO,<- Ef.uss d] at row
 have en:=Int.natCast_nonneg (tM f)
 have pass:=cfk.ibH q hq ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1)
   (count f.k 3) (tM f) den.natDegree
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) en (Int.natCast_nonneg _)
   (by clear*-plane wl;omega) (by clear*-ev threeCount;omega)
   (by clear*-tight42 wl;omega) (by clear*-upper;omega) (by clear*-w;omega)
   row
 obtain⟨E',n,parts,OZ,sub,cov,tickets,tot⟩:=
  cfk.Tr hq f window cap upper (by omega) den red S P Az native gap pass
 refine⟨E',n,parts,OZ,sub,cov,tickets,tot.trans ?_⟩
 unfold uhT acI acH
 omega
open ucg udj ujF Ef BE in
private theorem nUn{u₀ u₁:I->K}{q:ℕ}{f:Model u₀ u₁ q}
  {S:Finset K}{P:K->K[X]}{Az:K->Finset I}{z:K}(hq:q=1\/q=2)(window:Xo f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=537680)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=324779000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
  (d:Hz f z (P z) (Az z))(low:ami d)
  (den:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (btO:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (row:ujB.fml d.D):
  PC u₀ u₁ q S P Az (uhT q):=by
 have ev:=uqZ window
 have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
 have afE:=ucg.ueQ d cap
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<=f.WF at w
 have upper:=window.weightCap
 have threeCount:(udj.three f).card=count f.k 3:=rfl
 have wl:=window.lower
 unfold ujB.fml at row
 rw[d.weight,afE.1,afE.2.1,afE.2.2.2,btO] at row
 have en:=Int.natCast_nonneg (tM f)
 have pass:=cfk.abt q hq ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1)
   (count f.k 3) (tM f) den.natDegree
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) en (Int.natCast_nonneg _)
   (by clear*-plane wl;omega) (by clear*-ev threeCount;omega)
   (by clear*-tight42 wl;omega) (by clear*-upper;omega) (by clear*-w;omega)
   row
 obtain⟨E',n,parts,OZ,sub,cov,tickets,tot⟩:=
  cfk.Tr hq f window cap upper (by omega) den red S P Az native gap pass
 refine⟨E',n,parts,OZ,sub,cov,tickets,tot.trans ?_⟩
 unfold uhT acI acH
 omega
open ucg udj ujF Ef BE in
private theorem nUz{u₀ u₁:I->K}{q:ℕ}{f:Model u₀ u₁ q}
  {S:Finset K}{P:K->K[X]}{Az:K->Finset I}{z:K}(hq:q=1\/q=2)(window:Xo f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=537680)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=324779000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
  (d:Hz f z (P z) (Az z))(low:ami d)
  (den:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (btO:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (row:ujB.fmB d.D):
  PC u₀ u₁ q S P Az (uhT q):=by
 have ev:=uqZ window
 have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
 have afE:=ucg.ueQ d cap
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<=f.WF at w
 have upper:=window.weightCap
 have threeCount:(udj.three f).card=count f.k 3:=rfl
 have wl:=window.lower
 unfold ujB.fmB at row
 rw[d.weight,afE.1,afE.2.1,afE.2.2.2,btO] at row
 have en:=Int.natCast_nonneg (tM f)
 have pass:=dIg.abt q hq ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1)
   (count f.k 3) (tM f) den.natDegree
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) en (Int.natCast_nonneg _)
   (by clear*-plane wl;omega) (by clear*-ev threeCount;omega)
   (by clear*-tight42 wl;omega) (by clear*-upper;omega) (by clear*-w;omega)
   row
 obtain⟨E',n,parts,OZ,sub,cov,tickets,tot⟩:=
  dIg.Tr hq f window cap upper (by omega) den red S P Az native gap pass
 refine⟨E',n,parts,OZ,sub,cov,tickets,tot.trans ?_⟩
 unfold uhT acI acH
 omega
open ucg udj ujF Ef BE in
private theorem nUq{u₀ u₁:I->K}{q:ℕ}{f:Model u₀ u₁ q}
  {S:Finset K}{P:K->K[X]}{Az:K->Finset I}{z:K}(hq:q=1\/q=2)(window:Xo f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=537680)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=324779000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
  (d:Hz f z (P z) (Az z))(low:ami d)
  (den:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (btO:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (row:ujB.dg9 d.D):
  PC u₀ u₁ q S P Az (uhT q):=by
 have ev:=uqZ window
 have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
 have afE:=ucg.ueQ d cap
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<=f.WF at w
 have upper:=window.weightCap
 have threeCount:(udj.three f).card=count f.k 3:=rfl
 have wl:=window.lower
 unfold ujB.dg9 at row
 rw[d.weight,afE.1,afE.2.1,afE.2.2.2,btO] at row
 have en:=Int.natCast_nonneg (tM f)
 have pass:=ecU.abt q hq ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1)
   (count f.k 3) (tM f) den.natDegree
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) en (Int.natCast_nonneg _)
   (by clear*-plane wl;omega) (by clear*-ev threeCount;omega)
   (by clear*-tight42 wl;omega) (by clear*-upper;omega) (by clear*-w;omega)
   row
 obtain⟨E',n,parts,OZ,sub,cov,tickets,tot⟩:=
  ecU.Tr hq f window cap upper (by omega) den red S P Az native gap pass
 refine⟨E',n,parts,OZ,sub,cov,tickets,tot.trans ?_⟩
 unfold uhT acI acH
 omega
open ucg udj ujF Ef BE in
open ucg udj ujF Ef BE in
open ucg udj ujF Ef BE in
private theorem nUt{u₀ u₁:I->K}{q:ℕ}{f:Model u₀ u₁ q}
  {S:Finset K}{P:K->K[X]}{Az:K->Finset I}{z:K}(hq:q=1\/q=2)(window:Xo f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=537680)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=324779000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
  (d:Hz f z (P z) (Az z))(low:ami d)
  (den:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (btO:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (row:ujB.ecC d.D):
  PC u₀ u₁ q S P Az (uhT q):=by
 have ev:=uqZ window
 have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
 have afE:=ucg.ueQ d cap
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<=f.WF at w
 have upper:=window.weightCap
 have threeCount:(udj.three f).card=count f.k 3:=rfl
 have wl:=window.lower
 unfold ujB.ecC at row
 rw[d.weight,afE.1,afE.2.1,afE.2.2.2,btO,<-uss d] at row
 have en:=Int.natCast_nonneg (tM f)
 have pass:=ecA.abt q hq ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1)
   (count f.k 3) (tM f) den.natDegree
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) en (Int.natCast_nonneg _)
   (by clear*-plane wl;omega) (by clear*-ev threeCount;omega)
   (by clear*-tight42 wl;omega) (by clear*-upper;omega) (by clear*-w;omega)
   row.1 row.2
 obtain⟨E',n,parts,OZ,sub,cov,tickets,tot⟩:=
  ecA.Tr hq f window cap upper (by omega) den red S P Az native gap pass
 refine⟨E',n,parts,OZ,sub,cov,tickets,tot.trans ?_⟩
 unfold uhT acI acH
 omega
open ucg udj ujF Ef BE in
private theorem nq8{u₀ u₁:I->K}{q:ℕ}{f:Model u₀ u₁ q}
  {S:Finset K}{P:K->K[X]}{Az:K->Finset I}{z:K}(hq:q=1\/q=2)(window:Xo f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=537680)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=324779000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
  (d:Hz f z (P z) (Az z))(low:ami d)
  (den:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (btO:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (row:¬ ujB.epx d.D):
  PC u₀ u₁ q S P Az (uhT q):=by
 have ev:=uqZ window
 have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
 have afE:=ucg.ueQ d cap
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<=f.WF at w
 have upper:=window.weightCap
 have threeCount:(udj.three f).card=count f.k 3:=rfl
 have wl:=window.lower
 unfold ujB.epx at row
 rw[d.weight,afE.1,afE.2.1,afE.2.2.2,btO,<-uss d] at row
 have en:=Int.natCast_nonneg (tM f)
 have pass:=enR.abt q hq ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1)
   (count f.k 3) (tM f) den.natDegree
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) en (Int.natCast_nonneg _)
   (by clear*-plane wl;omega) (by clear*-ev threeCount;omega)
   (by clear*-tight42 wl;omega) (by clear*-upper;omega) (by clear*-w;omega)
   row
 obtain⟨E',n,parts,OZ,sub,cov,tickets,tot⟩:=
  enR.Tr hq f window cap upper (by omega) den red S P Az native gap row pass
 refine⟨E',n,parts,OZ,sub,cov,tickets,tot.trans ?_⟩
 unfold uhT acI acH
 omega
open ucg udj ujF Ef BE in
private theorem nq9{u₀ u₁:I->K}{q:ℕ}{f:Model u₀ u₁ q}
  {S:Finset K}{P:K->K[X]}{Az:K->Finset I}{z:K}(hq:q=1\/q=2)(window:Xo f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=537680)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=324779000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
  (d:Hz f z (P z) (Az z))(low:ami d)
  (den:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (btO:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (row:¬ ujB.epy d.D):
  PC u₀ u₁ q S P Az (uhT q):=by
 have ev:=uqZ window
 have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
 have afE:=ucg.ueQ d cap
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<=f.WF at w
 have upper:=window.weightCap
 have threeCount:(udj.three f).card=count f.k 3:=rfl
 have wl:=window.lower
 unfold ujB.epy at row
 rw[d.weight,afE.1,afE.2.1,afE.2.2.2,btO,<-uss d] at row
 have en:=Int.natCast_nonneg (tM f)
 have pass:=fHX.abt q hq ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1)
   (count f.k 3) (tM f) den.natDegree
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) en (Int.natCast_nonneg _)
   (by clear*-plane wl;omega) (by clear*-ev threeCount;omega)
   (by clear*-tight42 wl;omega) (by clear*-upper;omega) (by clear*-w;omega)
   row
 obtain⟨E',n,parts,OZ,sub,cov,tickets,tot⟩:=
  fHX.Tr hq f window cap upper (by omega) den red S P Az native gap row pass
 refine⟨E',n,parts,OZ,sub,cov,tickets,tot.trans ?_⟩
 unfold uhT acI acH
 omega
open ucg udj ujF Ef BE in
private theorem nqY{u₀ u₁:I->K}{q:ℕ}{f:Model u₀ u₁ q}
  {S:Finset K}{P:K->K[X]}{Az:K->Finset I}{z:K}(hq:q=1\/q=2)(window:Xo f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=537680)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=324779000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
  (d:Hz f z (P z) (Az z))(low:ami d)
  (den:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (btO:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (row:ujB.dt1 d.D):
  PC u₀ u₁ q S P Az (uhT q):=by
 have ev:=uqZ window
 have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
 have afE:=ucg.ueQ d cap
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<=f.WF at w
 have upper:=window.weightCap
 have threeCount:(udj.three f).card=count f.k 3:=rfl
 have wl:=window.lower
 unfold ujB.dt1 at row
 rw[d.weight,afE.1,afE.2.1,afE.2.2.2,btO,<-uss d] at row
 have en:=Int.natCast_nonneg (tM f)
 have pass:=cOY.abt q hq ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1)
   (count f.k 3) (tM f) den.natDegree
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) en (Int.natCast_nonneg _)
   (by clear*-plane wl;omega) (by clear*-ev threeCount;omega)
   (by clear*-tight42 wl;omega) (by clear*-upper;omega) (by clear*-w;omega)
   row.1 row.2
 obtain⟨E',n,parts,OZ,sub,cov,tickets,tot⟩:=
  cOY.Tr hq f window cap upper (by omega) den red S P Az native gap pass
 refine⟨E',n,parts,OZ,sub,cov,tickets,tot.trans ?_⟩
 unfold uhT acI acH
 omega
open ucg udj ujF Ef BE in
private theorem nqT{u₀ u₁:I->K}{q:ℕ}{f:Model u₀ u₁ q}
  {S:Finset K}{P:K->K[X]}{Az:K->Finset I}{z:K}(hq:q=1\/q=2)(window:Xo f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=537680)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=324779000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
  (d:Hz f z (P z) (Az z))(low:ami d)
  (den:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (btO:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (row:ujB.dtY d.D):
  PC u₀ u₁ q S P Az (uhT q):=by
 have ev:=uqZ window
 have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
 have afE:=ucg.ueQ d cap
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<=f.WF at w
 have upper:=window.weightCap
 have threeCount:(udj.three f).card=count f.k 3:=rfl
 have wl:=window.lower
 unfold ujB.dtY at row
 rw[d.weight,afE.1,afE.2.1,afE.2.2.2,btO,<-uss d] at row
 have en:=Int.natCast_nonneg (tM f)
 have pass:=cOq.abt q hq ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1)
   (count f.k 3) (tM f) den.natDegree
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) en (Int.natCast_nonneg _)
   (by clear*-plane wl;omega) (by clear*-ev threeCount;omega)
   (by clear*-tight42 wl;omega) (by clear*-upper;omega) (by clear*-w;omega)
   row.1 row.2
 obtain⟨E',n,parts,OZ,sub,cov,tickets,tot⟩:=
  cOq.Tr hq f window cap upper (by omega) den red S P Az native gap pass
 refine⟨E',n,parts,OZ,sub,cov,tickets,tot.trans ?_⟩
 unfold uhT acI acH
 omega
open ucg udj ujF Ef BE in
private theorem nqS{u₀ u₁:I->K}{q:ℕ}{f:Model u₀ u₁ q}
  {S:Finset K}{P:K->K[X]}{Az:K->Finset I}{z:K}(hq:q=1\/q=2)(window:Xo f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=537680)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=324779000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
  (d:Hz f z (P z) (Az z))(low:ami d)
  (den:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (btO:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (row:ujB.dtV d.D):
  PC u₀ u₁ q S P Az (uhT q):=by
 have ev:=uqZ window
 have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
 have afE:=ucg.ueQ d cap
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<=f.WF at w
 have upper:=window.weightCap
 have threeCount:(udj.three f).card=count f.k 3:=rfl
 have wl:=window.lower
 unfold ujB.dtV at row
 rw[d.weight,afE.1,afE.2.1,afE.2.2.2,btO,<-uss d] at row
 have en:=Int.natCast_nonneg (tM f)
 have pass:=dud.abt q hq ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1)
   (count f.k 3) (tM f) den.natDegree
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) en (Int.natCast_nonneg _)
   (by clear*-plane wl;omega) (by clear*-ev threeCount;omega)
   (by clear*-tight42 wl;omega) (by clear*-upper;omega) (by clear*-w;omega)
   row.1 row.2.1
 have aux78 (w:K)(hw:w∈S):942*(tM f:ℤ)+3386*G_val f.WF f.k (Az w)<=375059582:=by
  have hs:=gap w hw
  have hr:=row.2.2
  clear*-hs hr
  omega
 obtain⟨E',n,parts,OZ,sub,cov,tickets,tot⟩:=
  dud.Tr hq f window cap upper (by omega) den red S P Az native aux78 pass
 refine⟨E',n,parts,OZ,sub,cov,tickets,tot.trans ?_⟩
 unfold uhT acI acH
 omega
open ucg udj ujF Ef BE in
private theorem nUs{u₀ u₁:I->K}{q:ℕ}{f:Model u₀ u₁ q}
  {S:Finset K}{P:K->K[X]}{Az:K->Finset I}{z:K}(hq:q=1\/q=2)(window:Xo f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=537680)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=324779000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
  (d:Hz f z (P z) (Az z))(low:ami d)
  (den:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (btO:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (row:ujB.ecB d.D):
  PC u₀ u₁ q S P Az (uhT q):=by
 have ev:=uqZ window
 have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
 have afE:=ucg.ueQ d cap
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<=f.WF at w
 have upper:=window.weightCap
 have threeCount:(udj.three f).card=count f.k 3:=rfl
 have wl:=window.lower
 unfold ujB.ecB at row
 rw[d.weight,afE.1,afE.2.1,afE.2.2.2,btO,<-uss d] at row
 have en:=Int.natCast_nonneg (tM f)
 have pass:=drF.abt q hq ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1)
   (count f.k 3) (tM f) den.natDegree
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) en (Int.natCast_nonneg _)
   (by clear*-plane wl;omega) (by clear*-ev threeCount;omega)
   (by clear*-tight42 wl;omega) (by clear*-upper;omega) (by clear*-w;omega)
   row.1 row.2
 obtain⟨E',n,parts,OZ,sub,cov,tickets,tot⟩:=
  drF.Tr hq f window cap upper (by omega) den red S P Az native gap pass
 refine⟨E',n,parts,OZ,sub,cov,tickets,tot.trans ?_⟩
 unfold uhT acI acH
 omega
open ucg udj ujF Ef BE in
private theorem ntS{u₀ u₁:I->K}{q:ℕ}{f:Model u₀ u₁ q}
  {S:Finset K}{P:K->K[X]}{Az:K->Finset I}{z:K}(hq:q=1\/q=2)(window:Xo f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=537680)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=324779000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
  (d:Hz f z (P z) (Az z))(low:ami d)
  (den:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (btO:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (row:ujB.crQ d.D):
  PC u₀ u₁ q S P Az (uhT q):=by
 have ev:=uqZ window
 have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
 have afE:=ucg.ueQ d cap
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<=f.WF at w
 have upper:=window.weightCap
 have threeCount:(udj.three f).card=count f.k 3:=rfl
 have wl:=window.lower
 unfold ujB.crQ at row
 rw[d.weight,afE.1,afE.2.1,afE.2.2.2,btO,<- Ef.uss d] at row
 have en:=Int.natCast_nonneg (tM f)
 have pass:=b9W.enY q hq ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1)
   (count f.k 3) (tM f) den.natDegree
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) en (Int.natCast_nonneg _)
   (by clear*-plane wl;omega) (by clear*-ev threeCount;omega)
   (by clear*-tight42 wl;omega) (by clear*-upper;omega) (by clear*-w;omega)
   row
 obtain⟨E',n,parts,OZ,sub,cov,tickets,tot⟩:=
  b9W.F78.Tr hq f window cap upper (by omega) den red S P Az native gap pass
 refine⟨E',n,parts,OZ,sub,cov,tickets,tot.trans ?_⟩
 unfold uhT acI acH
 omega
open ucg udj ujF Ef BE in
private theorem nUr{u₀ u₁:I->K}{q:ℕ}{f:Model u₀ u₁ q}
  {S:Finset K}{P:K->K[X]}{Az:K->Finset I}{z:K}(hq:q=1\/q=2)(window:Xo f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=537680)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=324779000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
  (d:Hz f z (P z) (Az z))(low:ami d)
  (den:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (btO:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (row:ujB.dha d.D):
  PC u₀ u₁ q S P Az (uhT q):=by
 have ev:=uqZ window
 have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
 have afE:=ucg.ueQ d cap
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<=f.WF at w
 have upper:=window.weightCap
 have threeCount:(udj.three f).card=count f.k 3:=rfl
 have wl:=window.lower
 unfold ujB.dha at row
 rw[d.weight,afE.1,afE.2.1,afE.2.2.2,btO] at row
 have en:=Int.natCast_nonneg (tM f)
 have pass:=b9W.abt q hq ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1)
   (count f.k 3) (tM f) den.natDegree
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) en (Int.natCast_nonneg _)
   (by clear*-plane wl;omega) (by clear*-ev threeCount;omega)
   (by clear*-tight42 wl;omega) (by clear*-upper;omega) (by clear*-w;omega)
   row
 obtain⟨E',n,parts,OZ,sub,cov,tickets,tot⟩:=
  b9W.Tr hq f window cap upper (by omega) den red S P Az native gap pass
 refine⟨E',n,parts,OZ,sub,cov,tickets,tot.trans ?_⟩
 unfold uhT acI acH
 omega
open ucg udj ujF Ef BE in
private theorem nUo{u₀ u₁:I->K}{q:ℕ}{f:Model u₀ u₁ q}
  {S:Finset K}{P:K->K[X]}{Az:K->Finset I}{z:K}(hq:q=1\/q=2)(window:Xo f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=537680)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=324779000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
  (d:Hz f z (P z) (Az z))(low:ami d)
  (den:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (btO:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (row:ujB.b9R d.D):
  PC u₀ u₁ q S P Az (uhT q):=by
 have ev:=uqZ window
 have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
 have afE:=ucg.ueQ d cap
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<=f.WF at w
 have upper:=window.weightCap
 have threeCount:(udj.three f).card=count f.k 3:=rfl
 have wl:=window.lower
 unfold ujB.b9R at row
 rw[d.weight,afE.1,afE.2.1,afE.2.2.2,btO] at row
 have en:=Int.natCast_nonneg (tM f)
 have pass:=drN.abt q hq ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1)
   (count f.k 3) (tM f) den.natDegree
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) en (Int.natCast_nonneg _)
   (by clear*-plane wl;omega) (by clear*-ev threeCount;omega)
   (by clear*-tight42 wl;omega) (by clear*-upper;omega) (by clear*-w;omega)
   row
 obtain⟨E',n,parts,OZ,sub,cov,tickets,tot⟩:=
  drN.Tr hq f window cap upper (by omega) den red S P Az native gap pass
 refine⟨E',n,parts,OZ,sub,cov,tickets,tot.trans ?_⟩
 unfold uhT acI acH
 omega
open ucg udj ujF Ef BE in
private theorem nvl{u₀ u₁:I->K}{q:ℕ}{f:Model u₀ u₁ q}
  {S:Finset K}{P:K->K[X]}{Az:K->Finset I}{z:K}(hq:q=1\/q=2)(window:Xo f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=537680)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=324779000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
  (d:Hz f z (P z) (Az z))(low:ami d)
  (den:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (btO:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (row:ujB.cxL d.D):
  PC u₀ u₁ q S P Az (uhT q):=by
 have ev:=uqZ window
 have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
 have afE:=ucg.ueQ d cap
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<=f.WF at w
 have upper:=window.weightCap
 have threeCount:(udj.three f).card=count f.k 3:=rfl
 have wl:=window.lower
 unfold ujB.cxL at row
 rw[d.weight,afE.1,afE.2.1,afE.2.2.2,btO] at row
 have en:=Int.natCast_nonneg (tM f)
 have pass:=cPu.abt q hq ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1)
   (count f.k 3) (tM f) den.natDegree
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) en (Int.natCast_nonneg _)
   (by clear*-plane wl;omega) (by clear*-ev threeCount;omega)
   (by clear*-tight42 wl;omega) (by clear*-upper;omega) (by clear*-w;omega)
   row
 obtain⟨E',n,parts,OZ,sub,cov,tickets,tot⟩:=
  cPu.Tr hq f window cap upper (by omega) den red S P Az native gap pass
 refine⟨E',n,parts,OZ,sub,cov,tickets,tot.trans ?_⟩
 unfold uhT acI acH
 omega
open ucg udj ujF Ef BE in
private theorem nq5{u₀ u₁:I->K}{q:ℕ}{f:Model u₀ u₁ q}
  {S:Finset K}{P:K->K[X]}{Az:K->Finset I}{z:K}(hq:q=1\/q=2)(window:Xo f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=537680)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=324779000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
  (d:Hz f z (P z) (Az z))(low:ami d)
  (den:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (btO:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (row:ujB.cPn d.D):
  PC u₀ u₁ q S P Az (uhT q):=by
 have ev:=uqZ window
 have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
 have afE:=ucg.ueQ d cap
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<=f.WF at w
 have upper:=window.weightCap
 have threeCount:(udj.three f).card=count f.k 3:=rfl
 have wl:=window.lower
 unfold ujB.cPn at row
 rw[d.weight,afE.1,afE.2.1,afE.2.2.2,btO] at row
 have en:=Int.natCast_nonneg (tM f)
 have pass:=cOt.abt q hq ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1)
   (count f.k 3) (tM f) den.natDegree
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) en (Int.natCast_nonneg _)
   (by clear*-plane wl;omega) (by clear*-ev threeCount;omega)
   (by clear*-tight42 wl;omega) (by clear*-upper;omega) (by clear*-w;omega)
   row
 obtain⟨E',n,parts,OZ,sub,cov,tickets,tot⟩:=
  cOt.Tr hq f window cap upper (by omega) den red S P Az native gap pass
 refine⟨E',n,parts,OZ,sub,cov,tickets,tot.trans ?_⟩
 unfold uhT acI acH
 omega
open ucg udj ujF Ef BE in
private theorem nq7{u₀ u₁:I->K}{q:ℕ}{f:Model u₀ u₁ q}
  {S:Finset K}{P:K->K[X]}{Az:K->Finset I}{z:K}(hq:q=1\/q=2)(window:Xo f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=537680)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=324779000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
  (d:Hz f z (P z) (Az z))(low:ami d)
  (den:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (btO:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (row:ujB.cPp d.D):
  PC u₀ u₁ q S P Az (uhT q):=by
 have ev:=uqZ window
 have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
 have afE:=ucg.ueQ d cap
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<=f.WF at w
 have upper:=window.weightCap
 have threeCount:(udj.three f).card=count f.k 3:=rfl
 have wl:=window.lower
 unfold ujB.cPp at row
 rw[d.weight,afE.1,afE.2.1,afE.2.2.2,btO] at row
 have en:=Int.natCast_nonneg (tM f)
 have pass:=cOv.abt q hq ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1)
   (count f.k 3) (tM f) den.natDegree
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) en (Int.natCast_nonneg _)
   (by clear*-plane wl;omega) (by clear*-ev threeCount;omega)
   (by clear*-tight42 wl;omega) (by clear*-upper;omega) (by clear*-w;omega)
   row
 obtain⟨E',n,parts,OZ,sub,cov,tickets,tot⟩:=
  cOv.Tr hq f window cap upper (by omega) den red S P Az native gap pass
 refine⟨E',n,parts,OZ,sub,cov,tickets,tot.trans ?_⟩
 unfold uhT acI acH
 omega
open ucg udj ujF Ef BE in
private theorem nq3{u₀ u₁:I->K}{q:ℕ}{f:Model u₀ u₁ q}
  {S:Finset K}{P:K->K[X]}{Az:K->Finset I}{z:K}(hq:q=1\/q=2)(window:Xo f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=537680)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=324779000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
  (d:Hz f z (P z) (Az z))(low:ami d)
  (den:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (btO:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (row:ujB.cPm d.D):
  PC u₀ u₁ q S P Az (uhT q):=by
 have ev:=uqZ window
 have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
 have afE:=ucg.ueQ d cap
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<=f.WF at w
 have upper:=window.weightCap
 have threeCount:(udj.three f).card=count f.k 3:=rfl
 have wl:=window.lower
 unfold ujB.cPm at row
 rw[d.weight,afE.1,afE.2.1,afE.2.2.2,btO] at row
 have en:=Int.natCast_nonneg (tM f)
 have pass:=cOr.abt q hq ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1)
   (count f.k 3) (tM f) den.natDegree
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) en (Int.natCast_nonneg _)
   (by clear*-plane wl;omega) (by clear*-ev threeCount;omega)
   (by clear*-tight42 wl;omega) (by clear*-upper;omega) (by clear*-w;omega)
   row
 obtain⟨E',n,parts,OZ,sub,cov,tickets,tot⟩:=
  cOr.Tr hq f window cap upper (by omega) den red S P Az native gap pass
 refine⟨E',n,parts,OZ,sub,cov,tickets,tot.trans ?_⟩
 unfold uhT acI acH
 omega
open ucg udj ujF Ef BE in
private theorem nq6{u₀ u₁:I->K}{q:ℕ}{f:Model u₀ u₁ q}
  {S:Finset K}{P:K->K[X]}{Az:K->Finset I}{z:K}(hq:q=1\/q=2)(window:Xo f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=537680)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=324779000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
  (d:Hz f z (P z) (Az z))(low:ami d)
  (den:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (btO:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (row:ujB.cPo d.D):
  PC u₀ u₁ q S P Az (uhT q):=by
 have ev:=uqZ window
 have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
 have afE:=ucg.ueQ d cap
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<=f.WF at w
 have upper:=window.weightCap
 have threeCount:(udj.three f).card=count f.k 3:=rfl
 have wl:=window.lower
 unfold ujB.cPo at row
 rw[d.weight,afE.1,afE.2.1,afE.2.2.2,btO] at row
 have en:=Int.natCast_nonneg (tM f)
 have pass:=cOu.abt q hq ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1)
   (count f.k 3) (tM f) den.natDegree
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) en (Int.natCast_nonneg _)
   (by clear*-plane wl;omega) (by clear*-ev threeCount;omega)
   (by clear*-tight42 wl;omega) (by clear*-upper;omega) (by clear*-w;omega)
   row
 obtain⟨E',n,parts,OZ,sub,cov,tickets,tot⟩:=
  cOu.Tr hq f window cap upper (by omega) den red S P Az native gap pass
 refine⟨E',n,parts,OZ,sub,cov,tickets,tot.trans ?_⟩
 unfold uhT acI acH
 omega
open ucg udj ujF Ef BE in
private theorem nq4{u₀ u₁:I->K}{q:ℕ}{f:Model u₀ u₁ q}
  {S:Finset K}{P:K->K[X]}{Az:K->Finset I}{z:K}(hq:q=1\/q=2)(window:Xo f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=537680)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=324779000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
  (d:Hz f z (P z) (Az z))(low:ami d)
  (den:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (btO:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (row:ujB.cbx d.D):
  PC u₀ u₁ q S P Az (uhT q):=by
 have ev:=uqZ window
 have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
 have afE:=ucg.ueQ d cap
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<=f.WF at w
 have upper:=window.weightCap
 have threeCount:(udj.three f).card=count f.k 3:=rfl
 have wl:=window.lower
 unfold ujB.cbx at row
 rw[d.weight,afE.1,afE.2.1,afE.2.2.2,btO] at row
 have en:=Int.natCast_nonneg (tM f)
 have pass:=cOs.abt q hq ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1)
   (count f.k 3) (tM f) den.natDegree
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) en (Int.natCast_nonneg _)
   (by clear*-plane wl;omega) (by clear*-ev threeCount;omega)
   (by clear*-tight42 wl;omega) (by clear*-upper;omega) (by clear*-w;omega)
   row
 obtain⟨E',n,parts,OZ,sub,cov,tickets,tot⟩:=
  cOs.Tr hq f window cap upper (by omega) den red S P Az native gap pass
 refine⟨E',n,parts,OZ,sub,cov,tickets,tot.trans ?_⟩
 unfold uhT acI acH
 omega
open ucg udj ujF Ef BE in
private theorem nvh{u₀ u₁:I->K}{q:ℕ}{f:Model u₀ u₁ q}
  {S:Finset K}{P:K->K[X]}{Az:K->Finset I}{z:K}(hq:q=1\/q=2)(window:Xo f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=537680)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=324779000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
  (d:Hz f z (P z) (Az z))(low:ami d)
  (den:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (btO:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (row:ujB.cbN d.D):
  PC u₀ u₁ q S P Az (uhT q):=by
 have ev:=uqZ window
 have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
 have afE:=ucg.ueQ d cap
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<=f.WF at w
 have upper:=window.weightCap
 have threeCount:(udj.three f).card=count f.k 3:=rfl
 have wl:=window.lower
 unfold ujB.cbN at row
 rw[d.weight,afE.1,afE.2.1,afE.2.2.2,btO] at row
 have en:=Int.natCast_nonneg (tM f)
 have pass:=dAf.abt q hq ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1)
   (count f.k 3) (tM f) den.natDegree
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) en (Int.natCast_nonneg _)
   (by clear*-plane wl;omega) (by clear*-ev threeCount;omega)
   (by clear*-tight42 wl;omega) (by clear*-upper;omega) (by clear*-w;omega)
   row
 obtain⟨E',n,parts,OZ,sub,cov,tickets,tot⟩:=
  dAf.Tr hq f window cap upper (by omega) den red S P Az native gap pass
 refine⟨E',n,parts,OZ,sub,cov,tickets,tot.trans ?_⟩
 unfold uhT acI acH
 omega
open ucg udj ujF Ef BE in
private theorem nUu{u₀ u₁:I->K}{q:ℕ}{f:Model u₀ u₁ q}
  {S:Finset K}{P:K->K[X]}{Az:K->Finset I}{z:K}(hq:q=1\/q=2)(window:Xo f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=537680)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=324779000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
  (d:Hz f z (P z) (Az z))(low:ami d)
  (den:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (btO:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (row:ujB.u9r d.D):
  PC u₀ u₁ q S P Az (uhT q):=by
 have ev:=uqZ window
 have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
 have afE:=ucg.ueQ d cap
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<=f.WF at w
 have upper:=window.weightCap
 have threeCount:(udj.three f).card=count f.k 3:=rfl
 have wl:=window.lower
 unfold ujB.u9r at row
 rw[d.weight,afE.1,afE.2.1,afE.2.2.2,btO] at row
 have en:=Int.natCast_nonneg (tM f)
 have pass:=ecV.abt q hq ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1)
   (count f.k 3) (tM f) den.natDegree
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) en (Int.natCast_nonneg _)
   (by clear*-plane wl;omega) (by clear*-ev threeCount;omega)
   (by clear*-tight42 wl;omega) (by clear*-upper;omega) (by clear*-w;omega)
   row
 obtain⟨E',n,parts,OZ,sub,cov,tickets,tot⟩:=
  ecV.Tr hq f window cap upper (by omega) den red S P Az native gap pass
 refine⟨E',n,parts,OZ,sub,cov,tickets,tot.trans ?_⟩
 unfold uhT acI acH
 omega
open ucg udj ujF Ef BE in
private theorem nrn{u₀ u₁:I->K}{q:ℕ}{f:Model u₀ u₁ q}
  {S:Finset K}{P:K->K[X]}{Az:K->Finset I}{z:K}(hq:q=1\/q=2)(window:Xo f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=537680)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=324779000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
  (d:Hz f z (P z) (Az z))(low:ami d)
  (den:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (btO:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (row:ujB.duc d.D):
  PC u₀ u₁ q S P Az (uhT q):=by
 have ev:=uqZ window
 have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
 have afE:=ucg.ueQ d cap
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<=f.WF at w
 have upper:=window.weightCap
 have threeCount:(udj.three f).card=count f.k 3:=rfl
 have wl:=window.lower
 unfold ujB.duc at row
 rw[d.weight,afE.1,afE.2.1,afE.2.2.2,btO,<- Ef.uss d] at row
 have en:=Int.natCast_nonneg (tM f)
 have pass:=bNe.enY q hq ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1)
   (count f.k 3) (tM f) den.natDegree
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) en (Int.natCast_nonneg _)
   (by clear*-plane wl;omega) (by clear*-ev threeCount;omega)
   (by clear*-tight42 wl;omega) (by clear*-upper;omega) (by clear*-w;omega)
   (by unfold bNe.OO;linarith only[row.1])
   (by unfold bNe.OO;linarith only[row.2.1]) row.2.2
 obtain⟨E',n,parts,OZ,sub,cov,tickets,tot⟩:=
  bNe.Tr hq f window cap upper (by omega) den red S P Az native gap pass
 refine⟨E',n,parts,OZ,sub,cov,tickets,tot.trans ?_⟩
 unfold uhT acI acH
 omega
open ucg udj ujF Ef BE in
private theorem nUy{u₀ u₁:I->K}{q:ℕ}{f:Model u₀ u₁ q}
  {S:Finset K}{P:K->K[X]}{Az:K->Finset I}{z:K}(hq:q=1\/q=2)(window:Xo f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=537680)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=324779000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (Hz f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<86001)
  (d:Hz f z (P z) (Az z))(low:ami d)
  (den:K[X][X])(red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (btO:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (row:ujB.dgS d.D):
  PC u₀ u₁ q S P Az (uhT q):=by
 have ev:=uqZ window
 have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
 have afE:=ucg.ueQ d cap
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<=f.WF at w
 have upper:=window.weightCap
 have threeCount:(udj.three f).card=count f.k 3:=rfl
 have wl:=window.lower
 unfold ujB.dgS at row
 rw[d.weight,afE.1,afE.2.1,afE.2.2.2,btO] at row
 have en:=Int.natCast_nonneg (tM f)
 have pass:=bNe.abt q hq ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1)
   (count f.k 3) (tM f) den.natDegree
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) en (Int.natCast_nonneg _)
   (by clear*-plane wl;omega) (by clear*-ev threeCount;omega)
   (by clear*-tight42 wl;omega) (by clear*-upper;omega) (by clear*-w;omega)
   row.1 (by linarith only[row.2,en])
 obtain⟨E',n,parts,OZ,sub,cov,tickets,tot⟩:=
  bNe.Tr hq f window cap upper (by omega) den red S P Az native gap pass
 refine⟨E',n,parts,OZ,sub,cov,tickets,tot.trans ?_⟩
 unfold uhT acI acH
 omega
theorem l5m[ProximityPrize.SubmissionBinaryLower.ucl.ExpenseProof69] [ProximityPrize.SubmissionBinaryLower.T60.MoveProof69](MS:ujy.ec2 (AlgebraicClosure K))
  (pureCase:fAt):hDA:=by
 intro u₀ u₁ q hq f window gates derivativeGate plane S P Az native gap gap49 b02 z hz d low s
  wronskians den red btO clean middle outerReady
 have abl:=btO z hz d
 by_cases hitNqFour76:ujB.crQ d.D
 ·exact Or.inl (ntS hq window (Nat.le_of_lt_succ gates.plane6408) gates.tight42
    native gap d low den red abl hitNqFour76)
 by_cases hitNqNonflat76:ujB.duc d.D
 ·exact Or.inl (nrn hq window (Nat.le_of_lt_succ gates.plane6408) gates.tight42
    native gap d low den red abl hitNqNonflat76)
 by_cases hitHaRoot76:ujB.enr d.D
 ·exact Or.inl (ntO hq window (Nat.le_of_lt_succ gates.plane6408) gates.tight42
    native gap d low den red abl hitHaRoot76)
 by_cases hitEighthEF76:ujB.elR d.D
 ·exact Or.inl (nr3 hq window (Nat.le_of_lt_succ gates.plane6408) gates.tight42
    native gap d low den red abl hitEighthEF76)
 by_cases hitEighth76:ujB.eno d.D
 ·exact Or.inl (ntN hq window (Nat.le_of_lt_succ gates.plane6408) gates.tight42
    native gap d low den red abl hitEighth76)
 by_cases hit67:ujB.dgS d.D
 ·exact Or.inl (nUy hq window (Nat.le_of_lt_succ gates.plane6408) gates.tight42
    native gap d low den red abl hit67)
 by_cases hitEF:ujB.fml d.D
 ·exact Or.inl (nUn hq window (Nat.le_of_lt_succ gates.plane6408) gates.tight42
    native gap d low den red abl hitEF)
 by_cases hitQA:ujB.fmB d.D
 ·exact Or.inl (nUz hq window (Nat.le_of_lt_succ gates.plane6408) gates.tight42
    native gap d low den red abl hitQA)
 by_cases hitF68:ujB.dg9 d.D
 ·exact Or.inl (nUq hq window (Nat.le_of_lt_succ gates.plane6408) gates.tight42
    native gap d low den red abl hitF68)
 by_cases hitF73:ujB.dha d.D
 ·exact Or.inl (nUr hq window (Nat.le_of_lt_succ gates.plane6408) gates.tight42
    native gap d low den red abl hitF73)
 by_cases hitP6x7:ujB.ecC d.D
 ·exact Or.inl (nUt hq window (Nat.le_of_lt_succ gates.plane6408) gates.tight42
    native gap d low den red abl hitP6x7)
 by_cases hSP9001:ujB.epx d.D
 case neg=>exact Or.inl (nq8 hq window (Nat.le_of_lt_succ gates.plane6408) gates.tight42 native gap d low den red abl hSP9001)
 by_cases hSP9002:ujB.epy d.D
 case neg=>exact Or.inl (nq9 hq window (Nat.le_of_lt_succ gates.plane6408) gates.tight42 native gap d low den red abl hSP9002)
 by_cases hitCompanion77x7:ujB.dt1 d.D
 ·exact Or.inl (nqY hq window (Nat.le_of_lt_succ gates.plane6408) gates.tight42
    native gap d low den red abl hitCompanion77x7)
 by_cases hitCompanion77x68:ujB.dtY d.D
 ·exact Or.inl (nqT hq window (Nat.le_of_lt_succ gates.plane6408) gates.tight42
    native gap d low den red abl hitCompanion77x68)
 by_cases hitCompanion77x249:ujB.dtV d.D
 ·exact Or.inl (nqS hq window (Nat.le_of_lt_succ gates.plane6408) gates.tight42
    native gap d low den red abl hitCompanion77x249)
 by_cases hitP6x2:ujB.ecB d.D
 ·exact Or.inl (nUs hq window (Nat.le_of_lt_succ gates.plane6408) gates.tight42
    native gap d low den red abl hitP6x2)
 by_cases hitE73:ujB.b9R d.D
 ·exact Or.inl (nUo hq window (Nat.le_of_lt_succ gates.plane6408) gates.tight42
    native gap d low den red abl hitE73)
 by_cases hitRear77:ujB.cxL d.D
 ·exact Or.inl (nvl hq window (Nat.le_of_lt_succ gates.plane6408) gates.tight42
    native gap d low den red abl hitRear77)
 by_cases hitPaired145014:ujB.cPn d.D
 ·exact Or.inl (nq5 hq window (Nat.le_of_lt_succ gates.plane6408) gates.tight42
    native gap d low den red abl hitPaired145014)
 by_cases hitPaired145030:ujB.cPp d.D
 ·exact Or.inl (nq7 hq window (Nat.le_of_lt_succ gates.plane6408) gates.tight42
    native gap d low den red abl hitPaired145030)
 by_cases hitPaired145000:ujB.cPm d.D
 ·exact Or.inl (nq3 hq window (Nat.le_of_lt_succ gates.plane6408) gates.tight42
    native gap d low den red abl hitPaired145000)
 by_cases hitPaired145024:ujB.cPo d.D
 ·exact Or.inl (nq6 hq window (Nat.le_of_lt_succ gates.plane6408) gates.tight42
    native gap d low den red abl hitPaired145024)
 by_cases hitPaired145002:ujB.cbx d.D
 ·exact Or.inl (nq4 hq window (Nat.le_of_lt_succ gates.plane6408) gates.tight42
    native gap d low den red abl hitPaired145002)
 by_cases hitE75:ujB.cbN d.D
 ·exact Or.inl (nvh hq window (Nat.le_of_lt_succ gates.plane6408) gates.tight42
    native gap d low den red abl hitE75)
 by_cases pay6800000:ujB.aLp d.D
 ·exact Or.inl (nvo hq window (Nat.le_of_lt_succ gates.plane6408) gates.tight42
    gates.short41b native gap d low den red abl pay6800000)
 by_cases pay6800001:ujB.aDA d.D
 ·exact Or.inl (nvp hq window (Nat.le_of_lt_succ gates.plane6408) gates.tight42
    gates.short41b native gap d low den red abl pay6800001)
 by_cases pay6800003:ujB.blH d.D
 ·exact Or.inl (nvq hq window (Nat.le_of_lt_succ gates.plane6408) gates.tight42
    gates.short41b native gap d low den red abl pay6800003)
 by_cases pay6800004:ujB.bhL d.D
 ·exact Or.inl (nvr hq window (Nat.le_of_lt_succ gates.plane6408) gates.tight42
    gates.short41b native gap d low den red abl pay6800004)
 by_cases pay6800005:ujB.bOo d.D
 ·exact Or.inl (nvs hq window (Nat.le_of_lt_succ gates.plane6408) gates.tight42
    gates.short41b native gap d low den red abl pay6800005)
 by_cases pay6800006:ujB.aq6 d.D
 ·exact Or.inl (nvt hq window (Nat.le_of_lt_succ gates.plane6408) gates.tight42
    gates.short41b native gap d low den red abl pay6800006)
 by_cases pay6800008:ujB.apT d.D
 ·exact Or.inl (nvu hq window (Nat.le_of_lt_succ gates.plane6408) gates.tight42
    gates.short41b native gap d low den red abl pay6800008)
 by_cases pay6800010:ujB.aBO d.D
 ·exact Or.inl (nvv hq window (Nat.le_of_lt_succ gates.plane6408) gates.tight42
    gates.short41b native gap d low den red abl pay6800010)
 by_cases pay6800011:ujB.aM3 d.D
 ·exact Or.inl (nvw hq window (Nat.le_of_lt_succ gates.plane6408) gates.tight42
    gates.short41b native gap d low den red abl pay6800011)
 by_cases pay6800012:ujB.a2c d.D
 ·exact Or.inl (nvx hq window (Nat.le_of_lt_succ gates.plane6408) gates.tight42
    gates.short41b native gap d low den red abl pay6800012)
 by_cases pay6800014:ujB.aJN d.D
 ·exact Or.inl (nvy hq window (Nat.le_of_lt_succ gates.plane6408) gates.tight42
    gates.short41b native gap d low den red abl pay6800014)
 by_cases pay6800015:ujB.aF6 d.D
 ·exact Or.inl (nvz hq window (Nat.le_of_lt_succ gates.plane6408) gates.tight42
    gates.short41b native gap d low den red abl pay6800015)
 by_cases pay6800016:ujB.bsj d.D
 ·exact Or.inl (nvA hq window (Nat.le_of_lt_succ gates.plane6408) gates.tight42
    gates.short41b native gap d low den red abl pay6800016)
 by_cases hitPlus73:ujB.u9r d.D
 ·exact Or.inl (nUu hq window (Nat.le_of_lt_succ gates.plane6408) gates.tight42
    native gap d low den red abl hitPlus73)
 have pay:=maU hq window derivativeGate (Nat.le_of_lt_succ gates.plane6408)
  gates.tight42 native gap d low den red abl clean outerReady hz
 by_cases e81hit:ucb.e81Guard d.D
 ·exact Or.inl (ucb.e81Payment hq window (Nat.le_of_lt_succ gates.plane6408) gates.tight42
    native gap d low den red abl outerReady hz e81hit)
 by_cases mixHit81:ucb.mixGuard81 d.D
 ·exact Or.inl (ucb.mixPayment81 hq window
    native gap d low den red outerReady hz mixHit81)
 by_cases obj:ujH d.D
 ·exact Or.inl (pay obj)
 have ab7:upf d.D:=by
  have hw:5242874<=d.D.W_F:=by rw[d.weight];exact window.lower
  have Tj:=(not_or.mp obj).2
  have Tj:=(not_or.mp Tj).2
  have Tj:=(not_or.mp Tj).2
  have Tj:=(not_or.mp Tj).2
  have Tj:=(not_or.mp Tj).2
  have Tj:=(not_or.mp Tj).2
  have Tj:=(not_or.mp Tj).2
  have Tj:=(not_or.mp Tj).2
  have Tj:=(not_or.mp Tj).2
  have Tj:=(not_or.mp Tj).2
  have Tj:=(not_or.mp Tj).2
  have Tj:=(not_or.mp Tj).2
  have a22:=(not_or.mp Tj).1
  have ur:=Int.natCast_nonneg (ucl.urW d.D).card
  unfold upf
  clear*-hw a22 ur
  omega
 rcases nTH window gates d low s wronskians obj ab7 with ⟨κ,kd,mh,kill⟩|ab
 case inr=>
  rcases maW hq window (Nat.le_of_lt_succ gates.plane6408) gates.tight42
    native gap d low den red abl s ab with yes|thin
  ·exact Or.inl yes
  exact Or.inr (Or.inr thin)
 obtain⟨R,T,normal⟩:=hBZ s κ kd mh kill
 by_cases middle0:d.D.gj 1=0
 ·left;exact maX MS hq window gates derivativeGate plane native gap hz d low s middle0 middle
   R T normal den red abl
 by_cases pn:s.P0=0
 ·left
  obtain⟨p,Q,r,qn,p2,q2,r2,branches⟩:=
   l2b d low gates (by omega) (gap z hz) window (fun h=>gap49 h z hz) s pn middle0 ab7
  rcases branches with ⟨u,hu⟩|flatCase
  ·exact pureCase hq f window gates derivativeGate plane S P Az native gap z hz d low s pn middle0
    (by rw[hu,uhJ]) ab7 den red abl
  ·obtain⟨data⟩:=flatCase
   exact mad hq window derivativeGate gates.short41b (Nat.le_of_lt_succ gates.plane6408) gates.tight42 native gap d low s pn data
    ⟨middle0,qn,p2,q2,r2⟩ den red abl (by
     intro alt
     apply obj
     unfold ujH
     right;right;right;right;right;left
     unfold ufn.Nq.other ufn.aEP at alt
     exact le_trans alt (le_add_of_nonneg_right (by positivity)))
 obtain⟨high,width⟩:=djg d ⟨low.gapLo,low.degreeHi,low.orderCap⟩ gates
 obtain⟨p,Q,r,qn,p2,q2,r2⟩:=wronskians middle0
 by_cases aIM:rationalDerivative (St d.D)=0
 ·left
  obtain⟨data⟩:=l5P s pn (high ab7) p Q r p2 q2 r2 aIM
  rcases uxZ.l6P data pn middle0 qn p2 q2 r2
    low.orderCap (by
     have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
     rw[f.fw] at w
     change den.natDegree+4*1048575+(1048575-1)<=f.WF at w
     rw[abl,d.weight]
     omega) d.primitiveFibre (by
     have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
     have hs:=ucg.ueQ d cap
     rw[d.weight,hs.1,hs.2.1]
     norm_num[wY]
     omega) (by rw[d.weight];exact window.weightCap) (lt_of_not_ge hitEF) with x|beta
  ·exact pay x
  ·exact maV hq window (Nat.le_of_lt_succ gates.plane6408) gates.short39 native gap d low den red abl beta
 by_cases hit:ujB.Line60 d.D
 ·exact Or.inl (nUp hq window (Nat.le_of_lt_succ gates.plane6408)
   gates.tight42 native gap d low den red abl hit)
 by_cases tame:dFD d.D
 case neg=>exact Or.inl (nUA hq window (Nat.le_of_lt_succ gates.plane6408)
  gates.tight42 native gap d low den red abl tame)
 right;left
 refine⟨?_,tame⟩
 let D:=d.D
 have On:Hj (St D)≠0:=by
  intro zero
  apply aIM
  change (Hj (St D))^2=0
  rw[zero,zero_pow (by decide:(2:ℕ)≠0)]
 have loD:5242874<=D.W_F:=by rw[show D.W_F=f.WF from d.weight];exact window.lower
 have gateI:1000*((D.W_F:ℤ)-5242874)+1360*((D.n0+D.n1:ℕ):ℤ)<337685001+1053*(D.n3:ℤ):=by
  have bound:=l51 d ⟨low.gapLo,low.degreeHi,low.orderCap⟩ derivativeGate
  have asI:((1000*(D.W_F-5242874)+1360*(D.n0+D.n1):ℕ):ℤ)<337685001+1053*(D.n3:ℤ):=by exact_mod_cast bound
  simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub loD,Nat.cast_ofNat] using asI
 have short39:1000*((D.W_F:ℤ)-5242874)+1300*(2*(D.n0:ℤ)+(D.n1:ℤ))<=320796000+1197*(D.n3:ℤ):=by
  have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
  have hs:=ucg.ueQ d cap
  have b:=gates.short39
  unfold D
  rw[d.weight,hs.1,hs.2.1,hs.2.2.2]
  omega
 have tight42:1000*((D.W_F:ℤ)-5242874)+1317*((D.n0:ℤ)+(D.n1:ℤ))<=324779000+1145*(D.n3:ℤ):=by
  have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
  have hs:=ucg.ueQ d cap
  have b:=gates.tight42
  unfold D
  rw[d.weight,hs.1,hs.2.1,hs.2.2.2]
  omega
 have Tn:T≠0:=by
  intro zero
  have eq:=normal
  rw[zero,zero_pow (by decide:(4:ℕ)≠0),mul_zero,add_zero] at eq
  exact l5O s middle0 p Q r qn p2 q2 r2 R eq On low.orderCap width gateI
 have flat:umN D Q=0:=by
  by_contra ne
  exact l4x s pn middle0 p Q r qn p2 q2 r2 R T normal
   low.orderCap width gateI Tn ne
 by_cases qd:Q.derivative=0
 ·exfalso;apply obj
  exact lPK s pn p Q r qn p2 q2 r2 On qd flat R T Tn normal width gateI short39
   low.orderCap d.primitiveFibre
 obtain⟨A,_,first⟩:=l49 s p Q p2 q2 On flat qd R T normal
 rcases first with ⟨Cn,_⟩ | ⟨B,_,_⟩
 ·exfalso;apply obj
  rcases ujB.lPj A pn qn r p2 q2 r2 Tn normal gateI short39 Cn
   low.orderCap d.primitiveFibre width On hitNqFour76 hitPaired145002 with paid|paid|paid
  ·unfold ujH
   iterate 9 right
   left
   iterate 2 right
   left
   exact le_trans paid (le_add_of_nonneg_right (by positivity))
  ·unfold ujH
   iterate 3 right
   left
   exact le_trans paid (le_add_of_nonneg_right (by positivity))
  ·unfold ujH
   iterate 9 right
   left
   iterate 8 right
   left
   exact le_trans paid (le_add_of_nonneg_right (by positivity))
 ·have input:ucl.aeF A r:=⟨pn,middle0,qn,p2,q2,r2,Tn,normal,width,low.orderCap,d.primitiveFibre⟩
  have extra65:ucl.Xu (ucl.pU A B r) ((sY.denominator (D.gj 2)).natDegree:ℚ):=by
   constructor
   · have key:1000*((D.W_F:ℤ)-5242874)+1278*(2*(D.n0:ℤ)+(D.n1:ℤ))<=319555000+1210*(D.n3:ℤ):=by
      have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
      have hs:=ucg.ueQ d cap
      have b:=gates.short41b
      unfold D
      rw[d.weight,hs.1,hs.2.1,hs.2.2.2]
      omega
     have cast:=(Int.cast_le (R:=ℚ)).mpr key
     simp only[ucl.pU]
     push_cast at cast ⊢
     exact cast
   · have key:1000*((D.W_F:ℤ)-5242874)+1275*(2*(D.n0:ℤ)+(D.n1:ℤ))<=319678000+1200*(D.n3:ℤ):=by
      have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
      have hs:=ucg.ueQ d cap
      have b:=gates.wr72
      unfold D
      rw[d.weight,hs.1,hs.2.1,hs.2.2.2]
      omega
     have cast:=(Int.cast_le (R:=ℚ)).mpr key
     simp only[ucl.pU]
     push_cast at cast ⊢
     exact cast
   · have key:1000*((D.W_F:ℤ)-5242874)+1240*(2*(D.n0:ℤ)+(D.n1:ℤ))<=320619000+1170*(D.n3:ℤ):=by
      have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
      have hs:=ucg.ueQ d cap
      have b:=gates.highPeak72
      unfold D
      rw[d.weight,hs.1,hs.2.1,hs.2.2.2]
      omega
     have cast:=(Int.cast_le (R:=ℚ)).mpr key
     simp only[ucl.pU]
     push_cast at cast ⊢
     exact cast
   · have key:1000*((D.W_F:ℤ)-5242874)+1266*(2*(D.n0:ℤ)+(D.n1:ℤ))<=319953000+1186*(D.n3:ℤ):=by
      have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
      have hs:=ucg.ueQ d cap
      have b:=gates.short63
      unfold D
      rw[d.weight,hs.1,hs.2.1,hs.2.2.2]
      omega
     have cast:=(Int.cast_le (R:=ℚ)).mpr key
     simp only[ucl.pU]
     push_cast at cast ⊢
     exact cast
   · have key:1000000*((D.W_F:ℤ)-5242874)+2244772*(D.n0:ℤ)+1122289*(D.n1:ℤ)-1101832*(D.n3:ℤ)-109671*((sY.denominator (D.gj 2)).natDegree:ℤ)<285150000000:=by
      have en:=Int.natCast_nonneg (Ef.HV D)
      apply lt_of_not_ge
      intro paid
      apply obj
      unfold ujH
      iterate 3 right
      left
      unfold D at paid en
      clear*-paid en
      omega
     have cast:=(Int.cast_lt (R:=ℚ)).mpr key
     simp only[ucl.pU]
     push_cast at cast ⊢
     exact cast
   · have key:1000000*((D.W_F:ℤ)-5242874)+2409906*(D.n0:ℤ)+1204858*(D.n1:ℤ)-1123419*(D.n3:ℤ)-78860*((sY.denominator (D.gj 2)).natDegree:ℤ)<295460000000:=by
      have en:=Int.natCast_nonneg (Ef.HV D)
      apply lt_of_not_ge
      intro paid
      apply obj
      unfold ujH
      iterate 9 right
      left
      iterate 4 right
      left
      unfold D at paid en
      clear*-paid en
      omega
     have cast:=(Int.cast_lt (R:=ℚ)).mpr key
     simp only[ucl.pU]
     push_cast at cast ⊢
     exact cast
   · have key:1000000*((D.W_F:ℤ)-5242874)+2350477*(D.n0:ℤ)+1175133*(D.n1:ℤ)-1103560*(D.n3:ℤ)-85519*((sY.denominator (D.gj 2)).natDegree:ℤ)<292512000000:=by
      have en:=Int.natCast_nonneg (Ef.HV D)
      apply lt_of_not_ge
      intro paid
      apply obj
      unfold ujH
      iterate 9 right
      left
      iterate 6 right
      left
      unfold D at paid en
      clear*-paid en
      omega
     have cast:=(Int.cast_lt (R:=ℚ)).mpr key
     simp only[ucl.pU]
     push_cast at cast ⊢
     exact cast
   · have key:1000000*((D.W_F:ℤ)-5242874)+2378381*(D.n0:ℤ)+1189100*(D.n1:ℤ)-1098466*(D.n3:ℤ)-78933*((sY.denominator (D.gj 2)).natDegree:ℤ)<295279000000:=by
      have en:=Int.natCast_nonneg (Ef.HV D)
      apply lt_of_not_ge
      intro paid
      apply obj
      unfold ujH
      iterate 11 right
      left
      unfold D at paid en
      clear*-paid en
      omega
     have cast:=(Int.cast_lt (R:=ℚ)).mpr key
     simp only[ucl.pU]
     push_cast at cast ⊢
     exact cast
   · change ¬ujB.dgS D at hit67
     unfold ujB.dgS at hit67
     rcases not_and_or.mp hit67 with h|h
     · left
       have cast:=(Int.cast_lt (R:=ℚ)).mpr (lt_of_not_ge h)
       simp only[ucl.pU]
       push_cast at cast ⊢
       exact cast
     · right
       have cast:=(Int.cast_lt (R:=ℚ)).mpr (lt_of_not_ge h)
       simp only[ucl.pU]
       push_cast at cast ⊢
       exact cast
   · change ¬ujB.dg9 D at hitF68
     unfold ujB.dg9 at hitF68
     have cast:=(Int.cast_lt (R:=ℚ)).mpr (lt_of_not_ge hitF68)
     simp only[ucl.pU]
     push_cast at cast ⊢
     exact cast
   · change ¬ujB.crQ D at hitNqFour76
     unfold ujB.crQ at hitNqFour76
     have key:1000000*((D.W_F:ℤ)-5242874)+2282276*(D.n0:ℤ)+1140995*(D.n1:ℤ)-
        1098913*(D.n3:ℤ)-99221*((sY.denominator (D.gj 2)).natDegree:ℤ)<287865304889:=by
      have strict:=lt_of_not_ge hitNqFour76
      have en:=Int.natCast_nonneg (Ef.HV D)
      linarith only[strict,en]
     have cast:=(Int.cast_lt (R:=ℚ)).mpr key
     simp only[ucl.pU]
     push_cast at cast ⊢
     exact cast
   · have ex8:ucl.uqt (ucl.pU A B r) ((sY.denominator (D.gj 2)).natDegree:ℚ):=by
      by_contra h
      exact obj (eeE A B r h)
     unfold ucl.uqt at ex8
     have n8:0<=ucl.pU A B r 20:=by
      simp only[ucl.pU]
      positivity
     linarith only[ex8,n8]
   · change ¬ujB.dha D at hitF73
     unfold ujB.dha at hitF73
     have cast:=(Int.cast_lt (R:=ℚ)).mpr (lt_of_not_ge hitF73)
     simp only[ucl.pU]
     push_cast at cast ⊢
     exact cast
   · change ¬ujB.b9R D at hitE73
     unfold ujB.b9R at hitE73
     have cast:=(Int.cast_lt (R:=ℚ)).mpr (lt_of_not_ge (not_or.mp hitE73).1)
     simp only[ucl.pU]
     push_cast at cast ⊢
     exact cast
   · change ¬ujB.b9R D at hitE73
     unfold ujB.b9R at hitE73
     have cast:=(Int.cast_lt (R:=ℚ)).mpr (lt_of_not_ge (not_or.mp hitE73).2)
     simp only[ucl.pU]
     push_cast at cast ⊢
     exact cast
   · change ¬ujB.cxL D at hitRear77
     unfold ujB.cxL at hitRear77
     have cast:=(Int.cast_lt (R:=ℚ)).mpr (lt_of_not_ge hitRear77)
     simp only[ucl.pU]
     push_cast at cast ⊢
     exact cast
   · change ¬ujB.cbx D at hitPaired145002
     unfold ujB.cbx at hitPaired145002
     rcases not_and_or.mp hitPaired145002 with h|h
     · left
       have cast:=(Int.cast_lt (R:=ℚ)).mpr (lt_of_not_ge h)
       simp only[ucl.pU]
       push_cast at cast ⊢
       exact cast
     · right
       have cast:=(Int.cast_lt (R:=ℚ)).mpr (lt_of_not_ge h)
       simp only[ucl.pU]
       push_cast at cast ⊢
       exact cast
   · change ¬ujB.cPo D at hitPaired145024
     unfold ujB.cPo at hitPaired145024
     rcases not_and_or.mp hitPaired145024 with h|h
     · left
       have cast:=(Int.cast_lt (R:=ℚ)).mpr (lt_of_not_ge h)
       simp only[ucl.pU]
       push_cast at cast ⊢
       exact cast
     · right
       have cast:=(Int.cast_lt (R:=ℚ)).mpr (lt_of_not_ge h)
       simp only[ucl.pU]
       push_cast at cast ⊢
       exact cast
   · change ¬ujB.cPm D at hitPaired145000
     unfold ujB.cPm at hitPaired145000
     rcases not_and_or.mp hitPaired145000 with h|h
     · left
       have cast:=(Int.cast_lt (R:=ℚ)).mpr (lt_of_not_ge h)
       simp only[ucl.pU]
       push_cast at cast ⊢
       exact cast
     · right
       have cast:=(Int.cast_lt (R:=ℚ)).mpr (lt_of_not_ge h)
       simp only[ucl.pU]
       push_cast at cast ⊢
       exact cast
   · change ¬ujB.cPp D at hitPaired145030
     unfold ujB.cPp at hitPaired145030
     rcases not_and_or.mp hitPaired145030 with h|h
     · left
       have cast:=(Int.cast_lt (R:=ℚ)).mpr (lt_of_not_ge h)
       simp only[ucl.pU]
       push_cast at cast ⊢
       exact cast
     · right
       have cast:=(Int.cast_lt (R:=ℚ)).mpr (lt_of_not_ge h)
       simp only[ucl.pU]
       push_cast at cast ⊢
       exact cast
   · change ¬ujB.cPn D at hitPaired145014
     unfold ujB.cPn at hitPaired145014
     rcases not_and_or.mp hitPaired145014 with h|h
     · left
       have cast:=(Int.cast_lt (R:=ℚ)).mpr (lt_of_not_ge h)
       simp only[ucl.pU]
       push_cast at cast ⊢
       exact cast
     · right
       have cast:=(Int.cast_lt (R:=ℚ)).mpr (lt_of_not_ge h)
       simp only[ucl.pU]
       push_cast at cast ⊢
       exact cast
   · change ¬ujB.u9r D at hitPlus73
     unfold ujB.u9r at hitPlus73
     have cast:=(Int.cast_lt (R:=ℚ)).mpr (lt_of_not_ge hitPlus73)
     simp only[ucl.pU]
     push_cast at cast ⊢
     exact cast
   · change ¬ujB.cbN D at hitE75
     unfold ujB.cbN at hitE75
     rcases not_and_or.mp hitE75 with h|h
     · left
       have cast:=(Int.cast_lt (R:=ℚ)).mpr (lt_of_not_ge h)
       simp only[ucl.pU]
       push_cast at cast ⊢
       exact cast
     · right
       have cast:=(Int.cast_lt (R:=ℚ)).mpr (lt_of_not_ge (not_or.mp h).1)
       simp only[ucl.pU]
       push_cast at cast ⊢
       exact cast
   · change ¬ujB.cbN D at hitE75
     unfold ujB.cbN at hitE75
     rcases not_and_or.mp hitE75 with h|h
     · left
       have cast:=(Int.cast_lt (R:=ℚ)).mpr (lt_of_not_ge h)
       simp only[ucl.pU]
       push_cast at cast ⊢
       exact cast
     · right
       have cast:=(Int.cast_lt (R:=ℚ)).mpr (lt_of_not_ge (not_or.mp h).2)
       simp only[ucl.pU]
       push_cast at cast ⊢
       exact cast
   · change ¬ujB.aLp D at pay6800000
     unfold ujB.aLp at pay6800000
     have cast:=(Int.cast_lt (R:=ℚ)).mpr (lt_of_not_ge pay6800000)
     simp only[ucl.pU]
     push_cast at cast ⊢
     exact cast
   · change ¬ujB.aDA D at pay6800001
     unfold ujB.aDA at pay6800001
     have cast:=(Int.cast_lt (R:=ℚ)).mpr (lt_of_not_ge pay6800001)
     simp only[ucl.pU]
     push_cast at cast ⊢
     exact cast
   · change ¬ujB.blH D at pay6800003
     unfold ujB.blH at pay6800003
     have cast:=(Int.cast_lt (R:=ℚ)).mpr (lt_of_not_ge pay6800003)
     simp only[ucl.pU]
     push_cast at cast ⊢
     exact cast
   · change ¬ujB.bhL D at pay6800004
     unfold ujB.bhL at pay6800004
     have cast:=(Int.cast_lt (R:=ℚ)).mpr (lt_of_not_ge pay6800004)
     simp only[ucl.pU]
     push_cast at cast ⊢
     exact cast
   · change ¬ujB.bOo D at pay6800005
     unfold ujB.bOo at pay6800005
     have cast:=(Int.cast_lt (R:=ℚ)).mpr (lt_of_not_ge pay6800005)
     simp only[ucl.pU]
     push_cast at cast ⊢
     exact cast
   · change ¬ujB.aq6 D at pay6800006
     unfold ujB.aq6 at pay6800006
     have cast:=(Int.cast_lt (R:=ℚ)).mpr (lt_of_not_ge pay6800006)
     simp only[ucl.pU]
     push_cast at cast ⊢
     exact cast
   · change ¬ujB.apT D at pay6800008
     unfold ujB.apT at pay6800008
     have cast:=(Int.cast_lt (R:=ℚ)).mpr (lt_of_not_ge pay6800008)
     simp only[ucl.pU]
     push_cast at cast ⊢
     exact cast
   · change ¬ujB.aBO D at pay6800010
     unfold ujB.aBO at pay6800010
     have cast:=(Int.cast_lt (R:=ℚ)).mpr (lt_of_not_ge pay6800010)
     simp only[ucl.pU]
     push_cast at cast ⊢
     exact cast
   · change ¬ujB.aM3 D at pay6800011
     unfold ujB.aM3 at pay6800011
     have cast:=(Int.cast_lt (R:=ℚ)).mpr (lt_of_not_ge pay6800011)
     simp only[ucl.pU]
     push_cast at cast ⊢
     exact cast
   · change ¬ujB.a2c D at pay6800012
     unfold ujB.a2c at pay6800012
     have cast:=(Int.cast_lt (R:=ℚ)).mpr (lt_of_not_ge pay6800012)
     simp only[ucl.pU]
     push_cast at cast ⊢
     exact cast
   · change ¬ujB.aJN D at pay6800014
     unfold ujB.aJN at pay6800014
     have cast:=(Int.cast_lt (R:=ℚ)).mpr (lt_of_not_ge pay6800014)
     simp only[ucl.pU]
     push_cast at cast ⊢
     exact cast
   · change ¬ujB.aF6 D at pay6800015
     unfold ujB.aF6 at pay6800015
     have cast:=(Int.cast_lt (R:=ℚ)).mpr (lt_of_not_ge pay6800015)
     simp only[ucl.pU]
     push_cast at cast ⊢
     exact cast
   · change ¬ujB.bsj D at pay6800016
     unfold ujB.bsj at pay6800016
     have cast:=(Int.cast_lt (R:=ℚ)).mpr (lt_of_not_ge pay6800016)
     simp only[ucl.pU]
     push_cast at cast ⊢
     exact cast
   · change ¬ucb.e81Guard D at e81hit
     unfold ucb.e81Guard at e81hit
     clear * - e81hit
     simp only[ucl.pU]
     by_contra! bad81
     apply e81hit
     obtain⟨a,b,c,d⟩:=bad81
     refine ⟨?_,?_,?_,?_⟩
     ·apply (Int.cast_le (R:=ℚ)).mp
      push_cast at a ⊢
      exact a
     ·apply (Int.cast_le (R:=ℚ)).mp
      push_cast at b ⊢
      exact b
     ·apply (Int.cast_le (R:=ℚ)).mp
      push_cast at c ⊢
      exact c
     ·apply (Int.cast_le (R:=ℚ)).mp
      push_cast at d ⊢
      exact d
   · change ¬ucb.mixGuard81 D at mixHit81
     unfold ucb.mixGuard81 at mixHit81
     clear * - mixHit81
     simp only[ucl.pU]
     by_contra! bad81
     apply mixHit81
     obtain⟨a,b,c,d,e⟩:=bad81
     refine ⟨?_,?_,?_,?_,?_⟩
     ·apply (Int.cast_le (R:=ℚ)).mp
      push_cast at a ⊢
      exact a
     ·apply (Int.cast_le (R:=ℚ)).mp
      push_cast at b ⊢
      exact b
     ·apply (Int.cast_le (R:=ℚ)).mp
      push_cast at c ⊢
      exact c
     ·apply (Int.cast_le (R:=ℚ)).mp
      push_cast at d ⊢
      exact d
     ·apply (Int.cast_le (R:=ℚ)).mp
      push_cast at e ⊢
      exact e
  obtain⟨zero,base⟩:=(mmg A B r input On gateI short39 extra65 (lt_of_not_ge hitEF) (lt_of_not_ge hitQA) tight42
   (by unfold ujB.cxL at hitRear77;clear*-hitRear77;omega)
   (by unfold ujB.b9R at hitE73;clear*-hitE73;omega)
   (by have h:d.D.W_F<=5677590:=by rw[show d.D.W_F=f.WF from d.weight];exact window.weightCap
       clear*-h;omega)
   (by have t:=tight42;try unfold D at t;clear*-t;omega)
   (by unfold ujB.cbx at hitPaired145002;clear*-hitPaired145002;omega)
   (by have ev:=uqZ window
       have threeCount:(udj.three f).card=count f.k 3:=rfl
       have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
       have hs:=ucg.ueQ d cap
       try unfold D
       rw[hs.2.2.2,<-Ef.uss d]
       clear*-ev threeCount;omega)
   hSP9001 hSP9002
   (by unfold ujB.dt1 at hitCompanion77x7;clear*-hitCompanion77x7;omega)
   (by unfold ujB.dtY at hitCompanion77x68;clear*-hitCompanion77x68;omega)
   (by unfold ujB.dtV at hitCompanion77x249;clear*-hitCompanion77x249;omega)
   (by unfold ujB.ecB at hitP6x2;clear*-hitP6x2;omega)
   (by unfold ujB.ecC at hitP6x7;clear*-hitP6x7;omega)
   (lt_of_not_ge hitEighth76) (lt_of_not_ge hitEighthEF76)
   (lt_of_not_ge hitNqFour76)
   (by unfold ujB.duc at hitNqNonflat76;clear*-hitNqNonflat76;omega)
   (lt_of_not_ge hitHaRoot76)
   (by unfold ujB.u9r at hitPlus73;clear*-hitPlus73;omega)).resolve_left obj
  refine⟨p,Q,r,R,T,A,B,input,On,gateI,short39,tight42,obj,zero,extra65,?_⟩
  rcases base with ⟨core,nb⟩|⟨aOn,hp⟩
  ·have fit:=ucl.mHG input zero nb (by by_contra h;exact obj (eeE A B r h)) extra65 core
   exact⟨fit.1,.inl ⟨fit.2,nb⟩⟩
  ·exact⟨ucl.mHI hp extra65 aOn,.inr hp⟩
end ProximityPrize.SubmissionBinaryLower.ucb
end
namespace ProximityPrize.SubmissionBinaryLower.ucb
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY jF)
open lY Hv sY
open ubQ Fl
open scoped Classical BigOperators
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000
theorem mg6:fAt:=by
 intro u₀ u₁ q hq f window geom gate plane S P Az native gap z hz d low s p0 bn flat ab7 den red btO
 apply mae hq window (Nat.le_of_lt_succ geom.plane6408) geom.short39 native gap d low den red btO
 exact uxZ.mg3 d low geom s p0 bn flat ab7
theorem uCaX[ProximityPrize.SubmissionBinaryLower.ucl.ExpenseProof69] [ProximityPrize.SubmissionBinaryLower.T60.MoveProof69]
 (close:uAQj):JetStabilizedPricing:=⟨l5m (ujy.lZo _) mg6,close⟩
