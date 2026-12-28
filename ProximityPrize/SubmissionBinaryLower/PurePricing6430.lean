import ProximityPrize.SubmissionBinaryLower.GateRows75
import ProximityPrize.SubmissionBinaryLower.ExtraCross75x359
import ProximityPrize.SubmissionBinaryLower.ExtraCross75x376
import ProximityPrize.SubmissionBinaryLower.ExtraCross75x400
import ProximityPrize.SubmissionBinaryLower.P6Cross74x7
import ProximityPrize.SubmissionBinaryLower.P6Cross74x2
import ProximityPrize.SubmissionBinaryLower.CrossPlus73
import ProximityPrize.SubmissionBinaryLower.CrossEven73
import ProximityPrize.SubmissionBinaryLower.CrossEF71
import ProximityPrize.SubmissionBinaryLower.CrossQA71
import ProximityPrize.SubmissionBinaryLower.LateTerminalMove71
import ProximityPrize.SubmissionBinaryLower.PayBypass69
import ProximityPrize.SubmissionBinaryLower.CrossFour68
import ProximityPrize.SubmissionBinaryLower.CrossFour73
import ProximityPrize.SubmissionBinaryLower.NativePlaceNonflatRatioCost6407
import ProximityPrize.SubmissionBinaryLower.FirstPlaces6430
import ProximityPrize.SubmissionBinaryLower.ScoreJoin60
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthCloseCost47
import ProximityPrize.SubmissionBinaryLower.FirstPlan60
import ProximityPrize.SubmissionBinaryLower.GroupOfSquarePayment6430
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ujB
open Polynomial ubl ubY ubQ ucb
open ucB ucP ucZ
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
attribute [local irreducible] Ndom
private theorem nz (p:K[X]) (pn:p≠0):planeMap p≠0:=
 fun z=> pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
private noncomputable def a7 (u:G):Finset L:=
 (ratModel u).num.roots.toFinset ∪ (ratModel u).denom.roots.toFinset
private theorem aj (u:E) (un:u≠0) (s:Finset L) (h:a7 (ext u) ⊆ s):
  (∑ x∈s,ord x (ext u))=xdc u:=by
 rw[ujp _ _ (Finset.subset_union_left.trans h) (Finset.subset_union_right.trans h)]
 exact uec jK u un
theorem jts {D:ubN} {s:ubh D}
  {p q:K[X]} {R T:E} (A:NativeAlphaData s p q R T)
  (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0) (r:K[X])
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (Rn:R≠0) (Tn:T≠0) (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (Cn:A.discriminant≠0) (cap: ∀ i,D.k i<=3)
  (primitive: ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0\/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<525067)
  (On:xvp (udN D)≠0):
  4*(1048576+xdc (xvp (udN D))) +
   xdc A.layer.next+((uby.denominator (D.gj 2)).natDegree:ℤ)<=
   4*xdc (planeMap q*ud5 s q r) +
   4*xdc (udG p q r)+2*xdc A.P +
    4*xdc A.discriminant+17*((D.n0+D.n1:ℕ):ℤ)-16*(D.n3:ℤ) +
     ((D.gj 2).natDegree:ℤ)/\
  19*(1048576+xdc (xvp (udN D))) +
   11*xdc A.layer.next+7*((uby.denominator (D.gj 2)).natDegree:ℤ)<=
   19*xdc (planeMap q*ud5 s q r) +
   19*xdc (udG p q r)+5*xdc A.P +
    28*xdc A.discriminant+87*((D.n0+D.n1:ℕ):ℤ)-8*(D.n1:ℤ)-76*(D.n3:ℤ) +
     7*((D.gj 2).natDegree:ℤ)/\
  4*(1048576+xdc (xvp (udN D))) +
   2*xdc A.layer.next+((uby.denominator (D.gj 2)).natDegree:ℤ)<=
   4*xdc (planeMap q*ud5 s q r) +
   4*xdc (udG p q r)+xdc A.P +
    6*xdc A.discriminant+18*((D.n0+D.n1:ℕ):ℤ)-(D.n1:ℤ)-17*(D.n3:ℤ) +
     ((D.gj 2).natDegree:ℤ):=by
 let a:=planeMap (D.gj 2)
 let lead:=((D.gj 2).map jK).roots.toFinset
 let u:=ud5 s q r
 let k:=udG p q r
 let aN:=((a7 (ext u) ∪ a7 (ext k)) ∪
  (a7 (ext A.P) ∪ a7 (ext A.discriminant))) ∪ ((uil D ∪ lead) ∪ (a7 (ext a) ∪ a7 (ext A.layer.next)))
 let set:=aN ∪ ui8 D
 have one:ui8 D ⊆ set:=Finset.subset_union_right
 have uw:a7 (ext u) ⊆ set:=
  Finset.subset_union_left.trans ((Finset.subset_union_left.trans Finset.subset_union_left).trans Finset.subset_union_left)
 have kw:a7 (ext k) ⊆ set:=
  Finset.subset_union_right.trans ((Finset.subset_union_left.trans Finset.subset_union_left).trans Finset.subset_union_left)
 have pw:a7 (ext A.P) ⊆ set:=
  Finset.subset_union_left.trans ((Finset.subset_union_right.trans Finset.subset_union_left).trans Finset.subset_union_left)
 have cw:a7 (ext A.discriminant) ⊆ set:=
  Finset.subset_union_right.trans ((Finset.subset_union_right.trans Finset.subset_union_left).trans Finset.subset_union_left)
 have tw:uil D ⊆ set:=Finset.subset_union_left.trans
  ((Finset.subset_union_left.trans Finset.subset_union_right).trans Finset.subset_union_left)
 have lc:lead ⊆ set:=Finset.subset_union_right.trans
  ((Finset.subset_union_left.trans Finset.subset_union_right).trans Finset.subset_union_left)
 have ca:a7 (ext a) ⊆ set:=Finset.subset_union_left.trans
  ((Finset.subset_union_right.trans Finset.subset_union_right).trans Finset.subset_union_left)
 have cf:a7 (ext A.layer.next) ⊆ set:=Finset.subset_union_right.trans
  ((Finset.subset_union_right.trans Finset.subset_union_right).trans Finset.subset_union_left)
 have xs:=aj A.layer.next A.layer.next_ne set cf
 have asum:=aj a (nz _ D.ucc) set ca
 have asum':(∑ x∈set,ord x (ext a))=((D.gj 2).natDegree:ℤ):=by
  dsimp only[a] at asum
  rw[spatialDegree_algebraMap] at asum
  exact asum
 let z:ℤ:=(uby.denominator (D.gj 2)).natDegree
 let odd (x:L):=ord x (ext a)%2
 have osum:(∑ x∈set,odd x)=z:=by
  have h:=unq jK (D.gj 2) D.ucc set
   lc
  unfold z
  rw[h,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  dsimp only[odd,a]
  rw[ucj];omega
 have row (x:L):=KdM A p0 bn qn r p2 q2 r2 Rn Tn norm Cn cap primitive x
 have h:=Finset.sum_le_sum (s:=set) (fun x _=> (row x).1)
 have h₂:=Finset.sum_le_sum (s:=set) (fun x _=> (row x).2.1)
 have h₃:=Finset.sum_le_sum (s:=set) (fun x _=> (row x).2.2)
 change (∑ x∈set,(-19*ord x (ext u)+11*ord x (ext A.layer.next)+7*odd x))<=
   ∑ x∈set,(19*ord x (ext k)+5*ord x (ext A.P)+28*ord x (ext A.discriminant) +
    87*ucY D x-8*uem D x-76*udQ D x+7*ord x (ext a)) at h₂
 simp only[Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,osum,xs,asum'] at h₂
 change (∑ x∈set,(-4*ord x (ext u)+2*ord x (ext A.layer.next)+odd x))<=
   ∑ x∈set,(4*ord x (ext k)+ord x (ext A.P)+6*ord x (ext A.discriminant) +
    18*ucY D x-uem D x-17*udQ D x+ord x (ext a)) at h₃
 simp only[Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,osum,xs,asum'] at h₃
 change (∑ x∈set,(-4*ord x (ext u)+ord x (ext A.layer.next)+odd x))<=
   ∑ x∈set,(4*ord x (ext k)+2*ord x (ext A.P)+4*ord x (ext A.discriminant) +
    17*ucY D x-16*udQ D x+ord x (ext a)) at h
 simp only[Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,osum,xs,asum'] at h
 rw[aj u (ukT s p0 q r q2 r2) set uw,
  aj k (ukF s p q r p2 q2 r2) set kw,
  aj A.P (A.P_ne_of_discriminant_ne Cn) set pw,
  aj A.discriminant Cn set cw,
  uo9 D cap set tw] at h h₂ h₃
 rw[urE D set one] at h₂ h₃
 have aM:=umP D set
 have un:=ukT s p0 q r q2 r2
 rw[uc8 (nz _ qn) un,spatialDegree_algebraMap,
  utm bn q qn q2 width On]
 refine ⟨?_,?_,?_⟩
 ·unfold z at h
  linarith only[h,aM]
 ·unfold z at h₂
  linarith only[h₂,aM]
 ·unfold z at h₃
  linarith only[h₃,aM]
private theorem ak {t l n0 n1 n3 z a h k e eps phi rho d1 dy dp fo dc:ℤ}
  (aV:0<=n0) (aW:0<=n1) (aT:0<=n3) (hz:0<=z)
  (hzCap:z<=a) (hl:l=n0+n1)
  (gateI:1000*t+1360*l<332187001+1053*n3)
  (aU:1000*t+1317*l<=320563000+1145*n3) (aO:n3<=93013)
  (h2:19*(1048576+phi)+11*d1+7*z<=19*e+19*k+5*dp+28*dc+87*l-8*n1-76*n3+7*a)
  (h3:4*(1048576+phi)+2*d1+z<=4*e+4*k+dp+6*dc+18*l-n1-17*n3+a)
  (u1B:1000*t+1300*(2*n0+n1)<=317102000+1197*n3)
  (ha:a<=t) (hh:h+2<=t) (aP:0<=eps)
  (hk:k+eps+5<=2*t) (aN:2*phi+eps+3<=2*t)
  (aM:phi=d1+2*dy) (aS:0<=dy)
  (hP:2*dp<=a+h-d1-1) (hF:2*fo+1<=d1) (hC:4*dc<=d1+2*fo)
  (hR:524288+4*n3<=rho+k+3*l)
  (h10:4*(1048576+phi)+d1+z<=4*e+4*k+2*dp+4*dc+17*l-16*n3+a)
  (aR:e<=phi+t-4\/e<=2*phi+2*eps-2)
  (aQ:e<=k\/e<=2*a+4*rho)
  (aY:2*(a+rho+fo-d1-dy)<=t-2\/4*(a+rho+fo-d1-dy)<=2*(a+t-phi)-eps-7)
  (aX:2*(dp+rho)<=2*dy+t-4\/4*(dp+rho)<=4*dy+2*(h+t-phi)-eps-7):
  282447*1000000<=1000000*t+2244772*n0+1122289*n1-1101832*n3-109671*z:=by
 rcases aR with hc|hc
 ·linarith only[aU,aO,aV,aW,aT,hl,h2,h3,u1B,gateI,ha,hh,aP,hk,aN,aM,aS,hP,hF,hC,hc]
 have ax:e+eps+7+2*a+4*fo<=4*t+2*d1:=by
  rcases aQ with hp|hp
  ·linarith only[hp,hk,ha,hF]
  rcases aY with hs|hs
  ·linarith only[hp,hs,aM,aN]
  ·linarith only[hp,hs,aM,ha]
 have ay:e+eps+11+2*d1+4*dp<=4*t+2*a:=by
  rcases aQ with hp|hp
  ·linarith only[hp,hk,hh,hP]
  rcases aX with hf|hf
  ·linarith only[hp,hf,aM,aN]
  ·linarith only[hp,hf,aM,hh]
 linarith only[aU,aO,aV,aW,aT,hl,h2,h3,u1B,gateI,ha,aP,hk,aN,aM,aS,hh,hP,hC,ax,ay,hc]
def jtp (D:ubN):Prop:=
 273235000000<=1000000*((D.W_F:ℤ)-5242874)+1970753*(D.n0:ℤ)+985132*(D.n1:ℤ)-984249*(D.n3:ℤ)-163073*((uby.denominator (D.gj 2)).natDegree:ℤ)
def jtq (D:ubN):Prop:=
 281878000000<=1000000*((D.W_F:ℤ)-5242874)+2231880*(D.n0:ℤ)+1115773*(D.n1:ℤ)-1113741*(D.n3:ℤ)-115585*((uby.denominator (D.gj 2)).natDegree:ℤ)
def jrV (D:ubN):Prop:=
 285933000000<=1000000*((D.W_F:ℤ)-5242874)+2294668*(D.n0:ℤ)+1147192*(D.n1:ℤ)-
  1103801*(D.n3:ℤ)-96674*((uby.denominator (D.gj 2)).natDegree:ℤ)
def jrW (D:ubN):Prop:=
 285218250227<=1000000*((D.W_F:ℤ)-5242874)+2277384*(D.n0:ℤ)+1138549*(D.n1:ℤ)-
  1095446*(D.n3:ℤ)-99008*((uby.denominator (D.gj 2)).natDegree:ℤ)
def jtl (D:ubN):Prop:=
 279323275305<=1000000*((D.W_F:ℤ)-5242874)+2143824*(D.n0:ℤ)+1071734*(D.n1:ℤ)-
  1075335*(D.n3:ℤ)-123822*((uby.denominator (D.gj 2)).natDegree:ℤ)
def jtn (D:ubN):Prop:=
 0<=1326327426-1*((D.W_F:ℤ)-5242874)-2726*(D.n0:ℤ)-2726*(D.n1:ℤ)-1954*(D.n3:ℤ)-2722*(ucu.nativeExceptional D:ℤ)-3384*((uby.denominator (D.gj 2)).natDegree:ℤ)/\1<= -0xf7caf89d4373+1000000000*((D.W_F:ℤ)-5242874)+1965775620*(D.n0:ℤ)+982725655*(D.n1:ℤ)-986565722*(D.n3:ℤ)+82757*(ucu.nativeExceptional D:ℤ)-163585566*((uby.denominator (D.gj 2)).natDegree:ℤ)
def jto (D:ubN):Prop:=
 0<=1242905900-1*((D.W_F:ℤ)-5242874)-2238*(D.n0:ℤ)-2238*(D.n1:ℤ)-530*(D.n3:ℤ)-1576*(ucu.nativeExceptional D:ℤ)-2510*((uby.denominator (D.gj 2)).natDegree:ℤ)/\1<= -287342001897968+1000000000*((D.W_F:ℤ)-5242874)+2312719502*(D.n0:ℤ)+1156215172*(D.n1:ℤ)-1097861733*(D.n3:ℤ)+19751316*(ucu.nativeExceptional D:ℤ)-91522952*((uby.denominator (D.gj 2)).natDegree:ℤ)
def u9r (D:ubN):Prop:=
 288139319423<=1000000*((D.W_F:ℤ)-5242874)+2308008*(D.n0:ℤ)+1153875*(D.n1:ℤ)-
  1087569*(D.n3:ℤ)-89769*((uby.denominator (D.gj 2)).natDegree:ℤ)
def jrR (D:ubN):Prop:=
 287311432531<=1000000*((D.W_F:ℤ)-5242874)+2299761*(D.n0:ℤ)+1149761*(D.n1:ℤ)-
  1088114*(D.n3:ℤ)-91745*((uby.denominator (D.gj 2)).natDegree:ℤ)
def jrS (D:ubN):Prop:=
 288537220689<=1000000*((D.W_F:ℤ)-5242874)+2349902*(D.n0:ℤ)+1174834*(D.n1:ℤ)-
  1111694*(D.n3:ℤ)-87947*((uby.denominator (D.gj 2)).natDegree:ℤ)
def jrT (D:ubN):Prop:=
 279713205503<=1000000*((D.W_F:ℤ)-5242874)+2159187*(D.n0:ℤ)+1079440*(D.n1:ℤ)-
  1059328*(D.n3:ℤ)-120508*((uby.denominator (D.gj 2)).natDegree:ℤ)
def jtm (D:ubN):Prop:=
 2388*((D.n0:ℤ)+(D.n1:ℤ))+2796*((uby.denominator (D.gj 2)).natDegree:ℤ)<=620832000/\
 282487000000<=1000000*((D.W_F:ℤ)-5242874)+2221727*(D.n0:ℤ)+1110712*(D.n1:ℤ)-
  1106960*(D.n3:ℤ)-110208*((uby.denominator (D.gj 2)).natDegree:ℤ)
def Line60 (D:ubN):Prop:=
 293041*1000000<=1000000*((D.W_F:ℤ)-5242874)+2377302*(D.n0:ℤ)+1188543*(D.n1:ℤ)-
  1089606*(D.n3:ℤ)-77161*((uby.denominator (D.gj 2)).natDegree:ℤ)
theorem jtt {D:ubN} {s:ubh D}
  {p q:K[X]} {R T:E} (A:NativeAlphaData s p q R T)
  (p0:s.P0≠0) (qn:q≠0) (r:K[X])
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (Tn:T≠0) (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (gateI:1000*((D.W_F:ℤ)-5242874)+1360*((D.n0+D.n1:ℕ):ℤ)<332187001+1053*(D.n3:ℤ))
  (u1B:1000*((D.W_F:ℤ)-5242874)+1300*(2*(D.n0:ℤ)+(D.n1:ℤ))<=317102000+1197*(D.n3:ℤ))
  (aR:1000*((D.W_F:ℤ)-5242874)+1317*((D.n0:ℤ)+(D.n1:ℤ))<=320563000+1145*(D.n3:ℤ))
  (aN:D.n3<=93013)
  (cn:A.discriminant≠0) (cap: ∀ i,D.k i<=3)
  (primitive: ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0\/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<525067)
  (On:xvp (udN D)≠0):
  282447*1000000<=1000000*((D.W_F:ℤ)-5242874)+2244772*(D.n0:ℤ)+1122289*(D.n1:ℤ)-
   1101832*(D.n3:ℤ)-109671*((uby.denominator (D.gj 2)).natDegree:ℤ):=by
 let t:ℤ:=(D.W_F:ℤ)-5242874
 let l:ℤ:=(D.n0+D.n1:ℕ)
 let a:ℤ:=(D.gj 2).natDegree
 let h:ℤ:=((D.gj 1).natDegree:ℤ)-2097152
 let Kd:=udG p q r
 let k:=xdc Kd
 let E₀:=planeMap q*ud5 s q r
 let e:=xdc E₀
 let ε:=max 0 (xdc (planeValue s)-wY)
 let φ:=xdc (xvp (udN D))
 let ρ:=xdc R
 let d₁:=xdc A.layer.next
 let dy:ℤ:=A.layer.den.natDegree
 let dp:=xdc A.P
 let fo:=xdc (xvp A.layer.next)
 let dc:=xdc A.discriminant
 have bn:D.gj 1≠0:=fun z=> p0 (ksc s z)
 have qdeg:=utm bn q qn q2 width On
 have uN:=ukT s p0 q r q2 r2
 have kN:Kd≠0:=ukF s p q r p2 q2 r2
 have EN:E₀≠0:=mul_ne_zero (nz _ qn) uN
 have phiCap:2*φ+ε+3<=2*t:=by
  have u:=u2V s 2 1 q qn q2
  change 2*(q.natDegree:ℤ)+ε<=2*(D.W_F:ℤ)+1-2*(2:ℤ)*wY-2*(1:ℤ)*wY-2*wY at u
  change (q.natDegree:ℤ)=1048576+φ at qdeg
  have w:(wY:ℤ)=1048575:=by decide
  unfold t;omega
 have kcap:k+ε+5<=2*t:=by
  have h:=u4z s kN p2 q2 r2
  change k+ε+5<=2*((D.W_F:ℤ)+1-5242875) at h
  unfold t;omega
 have fdeg:φ=d₁+2*dy:=by
  have eq:=congrArg xdc A.layer.odd_eq
  have dn:=nz _ A.layer.den_ne
  rw[uc8 A.layer.next_ne (pow_ne_zero _ dn),udA dn,spatialDegree_algebraMap] at eq
  exact eq
 have aCap:a<=t:=by
  have e:=D.uh3 2
  change (D.gj 2).natDegree<=D.W_F+1-5242875 at e
  have w0:5242874<=D.W_F:=by have h:=D.hWF_lo;change 5242875<=D.W_F+1 at h;omega
  unfold a t;omega
 have aQ:h+2<=t:=by
  have e:=D.uh3 1
  change (D.gj 1).natDegree<=D.W_F+1-3145725 at e
  have w0:5242874<=D.W_F:=by have h:=D.hWF_lo;change 5242875<=D.W_F+1 at h;omega
  unfold h t;omega
 have ⟨Rn,Rlo⟩:=kqr s p0 bn p q r qn p2 q2 r2 R T Tn norm cap gateI
 obtain ⟨aM,aO,aP⟩:=jts A p0 bn qn r p2 q2 r2 Rn Tn norm cn cap primitive width On
 have Pcap:2*dp<=a+h-d₁-1:=by
  have hh:=A.uAeb bn (A.P_ne_of_discriminant_ne cn)
  change 2*dp<=((D.gj 2).natDegree:ℤ)+((D.gj 1).natDegree:ℤ)-2097152-d₁-1 at hh
  unfold a h;linarith only[hh]
 have Fcap:2*fo+1<=d₁:=u5M _ A.nextOdd_ne
 have Ccap:4*dc<=d₁+2*fo:=A.uBlw cn
 have companion:e<=φ+t-4\/e<=2*φ+2*ε-2:=by
  have rcap:=kHJ s r r2
  exact kHI s q r qn uN qdeg rcap
 let bPol:=planeMap (C (Ndom.coeff 1))*(planeMap (D.gj 2))^2*R^4
 have cnPol:=nz _ (C_ne_zero.mpr ue4.2.1)
 have anPol:=nz _ D.ucc
 have relPol:E₀=Kd+bPol:=utn s p q r p2 q2 r2 R T norm
 have bdegPol:xdc bPol=2*a+4*ρ:=by
  unfold bPol
  rw[uc8 (mul_ne_zero cnPol (pow_ne_zero _ anPol)) (pow_ne_zero _ Rn),
   uc8 cnPol (pow_ne_zero _ anPol),udA anPol,udA Rn,
   spatialDegree_algebraMap,spatialDegree_algebraMap,natDegree_C]
  push_cast;simp only[a,ρ,zero_add]
 have polar:e<=k\/e<=2*a+4*ρ:=by
  have hd:=ukm (relPol ▸ EN)
  rw[← relPol,bdegPol] at hd
  exact le_max_iff.mp hd
 have plane:2*(dp+ρ)<=2*dy+t-4\/4*(dp+ρ)<=4*dy+2*(h+t-φ)-ε-7:=
  A.uAec bn qn (A.P_ne_of_discriminant_ne cn) Rn p2 q2 width On
 have zCap:((uby.denominator (D.gj 2)).natDegree:ℤ)<=a:=by
  obtain ⟨g,gn,_,fact⟩:=udk.u6m (D.gj 2) D.ucc
  have aS:uby.denominator (D.gj 2)≠0:=
   fun h=> D.ucc (by simpa [h] using fact.symm)
  have hd:=congrArg Polynomial.natDegree fact
  rw[Polynomial.natDegree_mul gn aS] at hd
  unfold a
  omega
 have row:=ak (t:=t) (z:=((uby.denominator (D.gj 2)).natDegree:ℤ)) (l:=l) (dy:=dy) (n0:=D.n0) (n1:=D.n1) (n3:=D.n3) (by positivity) (by positivity) (by positivity) (by positivity)
  zCap (by simp[l]) gateI (by unfold l t;push_cast;exact aR) (by exact_mod_cast aN) aO aP u1B aCap aQ (le_max_left 0 _) kcap phiCap fdeg (by unfold dy;positivity)
  Pcap Fcap Ccap Rlo aM companion polar (A.uBFg bn qn Rn p2 q2 width) plane
 exact row
end NativeGlobal311
end ProximityPrize.SubmissionBinaryLower.ujB
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubY ubY.ubN ucP
open ucB ubl
open ucb ucZ
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxRecDepth 5400
set_option maxHeartbeats 1950000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation (priority:=high) "X" => Polynomial.X
private theorem al {D:ubN} (S:ubh D) (n d:K[X])
  (dn:d≠0) (rep:planeValue S=planeMap n/planeMap d):
  (D.Az.card:ℤ)<=(d.natDegree:ℤ)+1048575+max 0 (xdc (planeValue S)-1048575)+
   ((D.a0+D.a1:ℕ):ℤ)+(u4v D n d).card:=by
 let diff:=d*D.P+n
 let low:=(Finset.univ:Finset I)\ugY D
 let aM:=D.Az\low
 let good:=aM\u4v D n d
 have nz (P:K[X]) (pn:P≠0):planeMap P≠0:=fun z=> pn
  ((IsFractionRing.injective K[X] E) (by simpa using z))
 have df:diff≠0:=by
  intro z
  have nForm:n=d*D.P:=by
   unfold diff at z
   exact (eq_neg_of_add_eq_zero_right z).trans (CharTwo.neg_eq _)
  have vForm:planeValue S=planeMap D.P:=by
   rw[rep,nForm,map_mul]
   field_simp[nz _ dn]<;>ring
  let δ:=S.p.comp (X^2)
  have δn:δ≠0:=fun e=> S.hp ((uhb _).mp e)
  change planeMap S.R/planeMap δ=planeMap D.P at vForm
  have Ve:=(div_eq_iff (nz _ δn)).mp vForm
  apply S.UP_ne_zero
  change δ*D.P+S.R=0
  apply IsFractionRing.injective K[X] E
  rw[map_add,map_mul,map_zero,Ve]
  linear_combination CharTwo.two_eq_zero (R:=E)*planeMap δ*planeMap D.P
 have roots (i:I) (hi:i∈good):(X-C (BinaryIRSProfile.domain i))^1∣diff:=by
  obtain ⟨h,nMiss⟩:=Finset.mem_sdiff.mp hi
  obtain ⟨fit,notLow⟩:=Finset.mem_sdiff.mp h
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
  diff df (fun _=> 1) roots
 simp only[Finset.sum_const,Nat.nsmul_eq_mul,mul_one] at rootCount
 have lowFits:(D.Az ∩ low).card<=D.a0+D.a1:=by
  have sub:D.Az ∩ low ⊆ (D.Az.filter fun i=> D.k i=0) ∪
    (D.Az.filter fun i=> D.k i=1):=by
   intro i hi
   obtain ⟨hit,lo⟩:=Finset.mem_inter.mp hi
   have small:D.k i<2:=by
    by_contra! h
    exact (Finset.mem_sdiff.mp lo).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
   simp only[Finset.mem_union,Finset.mem_filter,hit,true_and]
   omega
  have card₀:(D.Az.filter fun i=> D.k i=0).card=D.a0:=by
   unfold ubN.a0
   congr 1
  have card₁:(D.Az.filter fun i=> D.k i=1).card=D.a1:=by
   unfold ubN.a1
   congr 1
  rw[← card₀,← card₁]
  exact (Finset.card_le_card sub).trans (Finset.card_union_le
   (D.Az.filter fun i=> D.k i=0) (D.Az.filter fun i=> D.k i=1))
 have count₁:aM.card+(D.Az ∩ low).card=D.Az.card:=
  Finset.card_sdiff_add_card_inter D.Az low
 have count₂:aM.card<=good.card+(u4v D n d).card:=Finset.card_le_card_sdiff_add_card
 have vD:(n.natDegree:ℤ)<=(d.natDegree:ℤ)+1048575+max 0 (xdc (planeValue S)-1048575):=by
  by_cases nn:n=0
  ·rw[nn,natDegree_zero];omega
  have g:=congrArg xdc rep
  rw[ufz (nz _ nn) (nz _ dn),spatialDegree_algebraMap,spatialDegree_algebraMap] at g
  omega
 have p:=(natDegree_add_le (d*D.P) n)
 have e:=natDegree_mul_le (p:=d) (q:=D.P)
 have cap:=D.hPdeg
 change D.P.natDegree<=1048575 at cap
 change diff.natDegree<=max (d*D.P).natDegree n.natDegree at p
 omega
theorem jtR {D:ubN} (S:ubh D)
  (p0:S.P0=0) (bn:D.gj 1≠0) (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<525067)
  (gap:udD.G_val D.W_F D.k D.Az<80501) (few:D.Az.card<=1483004)
  (p q r:K[X]) (qn:q≠0) (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (ratioRoot:E) (ratio:ratioRoot^2=planeMap q/xvp (udN D))
  (nonflat:xmE ratioRoot≠0) (small: ∀ i,D.k i<=3):False:=by
 have On:xvp (udN D)≠0:=by
  intro z
  rw[z,div_zero] at ratio
  have h:=sq_eq_zero_iff.mp ratio
  apply nonflat
  rw[h]
  exact (uh9 _).mpr ⟨0,by simp⟩
 have aM:D.W_F+1-5*wY+2*(D.n0+D.n1)<525067:=by omega
 obtain ⟨data⟩:=K6H S p0 bn aM q r qn q2 r2 On ratioRoot ratio nonflat
 obtain ⟨n,d,dn,cop,rep⟩:=Jkd (planeValue S)
 have nz (P:K[X]) (pn:P≠0):planeMap P≠0:=fun z=> pn
  ((IsFractionRing.injective K[X] E) (by simpa using z))
 have mn:Ndom≠0:=fun z=> by have h:=udu;rw[z,natDegree_zero] at h;omega
 have centre:=kNS S p0 (planeMap q) (planeMap r) (planeMap Ndom) (nz _ mn)
  (by rw[←map_pow,q2]) (by rw[←map_pow,r2])
 have cost:=K6I S q data bn qn p r n d dn cop rep p2 q2 r2 centre small
 have count:=al S n d dn rep
 have fit:=D.hAz_card
 change 1476900<=D.Az.card at fit
 have lo:=D.hWF_lo
 change 5242875<=D.W_F+1 at lo
 change D.W_F+1-5242875+2*(D.n0+D.n1)<525067 at width
 rw[gap_native] at gap
 have sum:=D.u9z
 obtain ⟨a0,a1,_,a3⟩:=D.a_le_n
 omega
theorem jtS {D:ubN} (S:ubh D)
  (p0:S.P0=0) (bn:D.gj 1≠0)
  (high:utS D)
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<525067)
  (gap:udD.G_val D.W_F D.k D.Az<80501) (few:D.Az.card<=1483004)
  (p q r:K[X]) (qn:q≠0) (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (small: ∀ i,D.k i<=3):(∃ u:E,udN D=u^2)\/Nonempty (NativeFlatBetaData S p q r):=by
 have aM:D.W_F+1-5*wY+2*(D.n0+D.n1)<525067:=by omega
 rcases kOg S p0 bn high aM p q r p2 q2 r2 with sq|⟨L,eq,nf⟩|data
 ·exact Or.inl sq
 ·exact (jtR S p0 bn width gap few p q r qn p2 q2 r2 L eq nf small).elim
 ·exact Or.inr data
theorem jtT {u₀ u₁:I->K} {seedPower:ℕ} {f:Model u₀ u₁ seedPower}
  {z:K} {P:K[X]} {Az:Finset I} (native:NativeAt f z P Az)
  (low:LowRepresentative native) (geometry:ujF.Geometry f)
  (plane6410:f.WF-5242874+2*(ucg.count f.k 0+ucg.count f.k 1)<525067)
  (gap:udD.G_val f.WF f.k Az<80501) (window:ResidualWindow f)
  (gap49:428600<=f.WF-5242874+4*ucg.count f.k 0+2*ucg.count f.k 1 →
   udD.G_val f.WF f.k Az+((Az.card-1476900:ℕ):ℤ)<((if 540000<=f.WF-5242874+4*ucg.count f.k 0+2*ucg.count f.k 1 then (41600-((min 8300 (3*((f.WF-5242874+4*ucg.count f.k 0+2*ucg.count f.k 1)-540000)/10):ℕ):ℤ)-(ucg.count f.k 3:ℤ)/204) else (54600-(ucg.count f.k 3:ℤ)/40-((min 16800 (((f.WF-5242874+4*ucg.count f.k 0+2*ucg.count f.k 1)-428600)/5):ℕ):ℤ)))-(ucg.count f.k 3:ℤ)/3))
  (S:ubh native.D) (p0:S.P0=0) (bn:native.D.gj 1≠0)
  (cross:ubQ.upf native.D):
  let D:=native.D
  ∃ p q r:K[X],q≠0/\p^2=(D.gj 2*D.gj 0).derivative/\
   q^2=(D.gj 2*D.gj 1).derivative/\r^2=(D.gj 1*D.gj 0).derivative/\
   ((∃ u:E,udN D=u^2)\/Nonempty (NativeFlatBetaData S p q r)):=by
 obtain ⟨high,aM⟩:=kHH native ⟨low.gapLo,low.degreeHi,low.orderCap⟩ geometry
 specialize high cross
 have width:native.D.W_F+1-5*wY+2*(native.D.n0+native.D.n1)<525067:=by
  have tight:=geometry.plane6408
  have cap (i:I):f.k i<=3:=native.orders ▸ low.orderCap i
  have hs:=ucg.ueQ native cap
  rw[native.weight,hs.1,hs.2.1]
  norm_num[wY]
  omega
 have gapD:udD.G_val native.D.W_F native.D.k native.D.Az<80501:=by
  rw[native.weight,native.orders,native.fitSet]
  exact gap
 obtain ⟨p,q,r,qn,p2,q2,r2⟩:=ks8 bn aM
 exact ⟨p,q,r,qn,p2,q2,r2,jtS S p0 bn high width gapD low.shell p q r qn p2 q2 r2 low.orderCap⟩
end ProximityPrize.SubmissionBinaryLower.ubQ
namespace ProximityPrize.SubmissionBinaryLower.ucl
open Polynomial ubl ubY ucB ubQ
open ube u50 BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 1400000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
set_option maxHeartbeats 1950000
theorem juw [ProximityPrize.SubmissionBinaryLower.ucl.ExpenseProof69] (input:NativeInputs A r) (zero:A.secondPhi B=0) (nb:¬T60.uoJ A B r)
  (aM:kOY (yR2 A B r) ((uby.denominator (D.gj 2)).natDegree:ℚ))
  (gate:StableGuard63 (yR2 A B r)
    ((uby.denominator (D.gj 2)).natDegree:ℚ))
  (base:Core48 (yR2 A B r)
    ((uby.denominator (D.gj 2)).natDegree:ℚ)):
  FitsBare69 (yR2 A B r) ((uby.denominator (D.gj 2)).natDegree:ℚ)/\
  (Fits60 (yR2 A B r) ((uby.denominator (D.gj 2)).natDegree:ℚ)\/T60.u9Z A B r):=by
 have no:¬Jao (yR2 A B r)
   ((uby.denominator (D.gj 2)).natDegree:ℚ):=by
  rintro (t|t|t)
  ·exact (not_le.mpr base.op3) t
  ·exact (not_le.mpr base.op2) t
  exact (not_le.mpr base.op1) t
 have hs:1000*((D.W_F:ℤ)-5242874)+1300*(2*(D.n0:ℤ)+(D.n1:ℤ))<=317102000+1197*(D.n3:ℤ):=by
  have h:=base.short39
  simp only[yR2] at h
  apply (Int.cast_le (R:=ℚ)).mp
  push_cast at h ⊢
  exact h
 have ht:1000*((D.W_F:ℤ)-5242874)+1317*((D.n0:ℤ)+(D.n1:ℤ))<=320563000+1145*(D.n3:ℤ):=by
  have h:=base.tight42
  simp only[yR2] at h
  apply (Int.cast_le (R:=ℚ)).mp
  push_cast at h ⊢
  exact h
 have free (d:A.TerminalData B r):um0 d 1 1 1:=by
  intro x m kind site pr
  left
  simp[planeMap]
 obtain ⟨_,proof⟩:=(K3V 1 1 1 one_ne_zero one_ne_zero one_ne_zero
  free input zero nb hs ht gate aM).resolve_left no
 rcases proof with proof|route
 ·simp only[natDegree_one,Nat.cast_zero,ubQ.ukG,Nat.zero_sub,mul_zero] at proof
  have fit:=K9Q base (Kab input zero) gate proof
  exact ⟨fit.uBPO,.inl fit⟩
 rcases route with route|paid
 swap
 ·exact ⟨paid.1.uBPO,.inl paid.1⟩
 have ws:=route.2.2 1 1 1 one_ne_zero one_ne_zero one_ne_zero free
 dsimp only at ws
 simp only[natDegree_one,Nat.cast_zero,ubQ.ukG,Nat.zero_sub,mul_zero] at ws
 exact ⟨K9S (P:=128) (by decide) (by unfold ube.ubf.uwV;decide) (Kab input zero) gate base.uii route.1 route.2.1 rfl ws,.inr route⟩
theorem jux [ProximityPrize.SubmissionBinaryLower.T60.MoveProof69] (hp:T60.uoJ A B r)
  (gate:StableGuard63 (yR2 A B r)
   ((uby.denominator (D.gj 2)).natDegree:ℚ))
  (base:BareCore69 (yR2 A B r)
   ((uby.denominator (D.gj 2)).natDegree:ℚ)):
  FitsBare69 (yR2 A B r) ((uby.denominator (D.gj 2)).natDegree:ℚ):=by
 have free (d:A.TerminalData B r):um0 d 1 1 1:=by
  intro x m kind site pr
  left
  simp[planeMap]
 have pay:=hp 1 1 1 one_ne_zero one_ne_zero one_ne_zero free
 simp only[natDegree_one,Nat.cast_zero] at pay
 exact T60.MoveProof69.fit base gate pay
end ProximityPrize.SubmissionBinaryLower.ucl
section
namespace ProximityPrize.SubmissionBinaryLower.ucb
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY Ndom)
open ubi ubw ucZ ucK ubY
open udD (G_val)
open ucg (count)
open ucP udR uby
open ujF ubQ ucB
open scoped Classical BigOperators
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
set_option maxHeartbeats 1950000
set_option maxRecDepth 12400
def jrU:Prop:=
 ∀ {u₀ u₁:I->K} {q:ℕ},q=1\/q=2-> ∀ f:Model u₀ u₁ q,
  ResidualWindow f->Geometry f->DerivativeGate f →
  (f.WF-5242874+2*(count f.k 0+count f.k 1)<=525066) →
  ∀ (S:Finset K) (P:K->K[X]) (Az:K->Finset I),
   (∀ z∈S,Nonempty (NativeAt f z (P z) (Az z))) →
   (∀ z∈S,G_val f.WF f.k (Az z)<80501) →
   ∀ z∈S,∀ d:NativeAt f z (P z) (Az z),LowRepresentative d →
    ∀ s:ubh d.D,s.P0=0->d.D.gj 1≠0 →
     xmE (udN d.D)=0->upf d.D →
     ∀ den:K[X][X],YNG ((f.F.coeff 1).coeff 4) den →
     (denominator (d.D.gj 2)).natDegree=den.natDegree →
     YNB u₀ u₁ q S P Az (uhT q)
open ubQ.ub2 udk uee uea
open ubY.ubh
private theorem am (wf n m z v:ℕ)
 (part:n+m+z+v=2097152)
 (old: ¬7*wf+2097152+8<8*(z+2*v)+3*v+23*1048575):
 2097163+11*v<=7*(wf+1-5*1048575)+8*(n+m):=by omega
private theorem ao {D:ubN} {s:ubh D} (ng: ¬ u1W s):
  ¬7*D.W_F+2097152+8<8*(D.n2+2*D.n3)+3*D.n3+23*wY:=by
 intro num
 exact ng (kID s (kOf s num))
private theorem ap {D:ubN} {s:ubh D} (ng: ¬ u1W s):
  2097163+11*D.n3<=7*cost D+8*(D.n0+D.n1):=
 am _ _ _ _ _ D.n_sum_eq_N (ao ng)
private theorem aq {D:ubN} (cross:upf D) {s:ubh D}
  (p0:s.P0≠0) (mid:D.gj 1≠0) (ng: ¬ u1W s)
  (wronskians:D.gj 1≠0-> ∃ p qWr r:K[X],qWr≠0/\
   p^2=(D.gj 2*D.gj 0).derivative/\qWr^2=(D.gj 2*D.gj 1).derivative/\
   r^2=(D.gj 1*D.gj 0).derivative)
  (obj: ¬ ujH D) (sm:(YP9 D).card<=279038)
  (sh:1000*cost D+1300*(2*D.n0+D.n1)<=317102000+1197*D.n3)
  (aM:1000*cost D+1278*(2*D.n0+D.n1)<=316179000+1210*D.n3)
  (wr72:1000*cost D+1275*(2*D.n0+D.n1)<=316277000+1200*D.n3)
  (sh63:1000*cost D+1266*(2*D.n0+D.n1)<=316571000+1186*D.n3):K6C s:=by
 obtain ⟨κ,kd,mh⟩:=u7l
 obtain ⟨p,Q,r,qn,p2,q2,r2⟩:=wronskians mid
 obtain ⟨twin⟩:=YPD cross s p Q r κ p0 p2 q2 r2 mid qn (by omega) (by omega) (by omega) mh kd
  (fun h=> ng ⟨κ,kd,mh,h⟩)
 exact ⟨twin,obj,ap ng,sh,mid,aM⟩
private theorem av {u₀ u₁:I->K} {q:ℕ} {f:Model u₀ u₁ q}
  {z:K} {P:K[X]} {Az:Finset I}
  (window:ResidualWindow f) (gates:Geometry f)
  (d:NativeAt f z P Az) (low:LowRepresentative d) (s:ubh d.D)
  (wronskians:d.D.gj 1≠0-> ∃ p qWr r:K[X],qWr≠0/\
    p^2=(d.D.gj 2*d.D.gj 0).derivative/\qWr^2=(d.D.gj 2*d.D.gj 1).derivative/\
    r^2=(d.D.gj 1*d.D.gj 0).derivative)
  (obj: ¬ ujH d.D) (cross:upf d.D):
  u1W s\/K6C s:=by
 rcases gates.fourth d low.orderCap cross s with gate|⟨p0,_,mid,ng⟩
 ·exact Or.inl gate
 ·right
  have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
  have hs:=ucg.ueQ d cap
  have sh:1000*cost d.D+1300*(2*d.D.n0+d.D.n1)<=317102000+1197*d.D.n3:=by
   rw[cost,d.weight,hs.1,hs.2.1,hs.2.2.2]
   norm_num[wY]
   have sh:=gates.short39
   clear * - sh
   omega
  have aM:1000*cost d.D+1278*(2*d.D.n0+d.D.n1)<=316179000+1210*d.D.n3:=by
   rw[cost,d.weight,hs.1,hs.2.1,hs.2.2.2]
   norm_num[wY]
   have sh:=gates.short41b
   clear * - sh
   omega
  have wr72:1000*cost d.D+1275*(2*d.D.n0+d.D.n1)<=316277000+1200*d.D.n3:=by
   rw[cost,d.weight,hs.1,hs.2.1,hs.2.2.2]
   norm_num[wY]
   have sh:=gates.wr72
   clear * - sh
   omega
  have aN:1000*cost d.D+1266*(2*d.D.n0+d.D.n1)<=316571000+1186*d.D.n3:=by
   rw[cost,d.weight,hs.1,hs.2.1,hs.2.2.2]
   norm_num[wY]
   have sh:=gates.short63
   clear * - sh
   omega
  exact aq cross p0 mid ng wronskians obj (tags_small d low.orderCap window.charge) sh aM wr72 aN
open ucg udj ujF ucu ucF in
private theorem aw {u₀ u₁:I->K} {q:ℕ} {f:Model u₀ u₁ q}
  {S:Finset K} {P:K->K[X]} {Az:K->Finset I} {z:K} (hq:q=1\/q=2) (window:ResidualWindow f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=525066)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=320563000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<80501)
  (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
  (den:K[X][X]) (red:YNG ((f.F.coeff 1).coeff 4) den)
  (stable:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (untame: ¬kEd d.D):
  YNB u₀ u₁ q S P Az (uhT q):=by
 have ev:=uqZ window
 have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
 have counts:=ucg.ueQ d cap
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<=f.WF at w
 have upper:=window.weightCap
 have threeCount:(udj.three f).card=count f.k 3:=rfl
 have wl:=window.lower
 unfold kEd at untame
 rw[d.weight,counts.1,counts.2.1,counts.2.2.2,stable,←uss d] at untame
 have row:294127*1000000<=1000000*((f.WF:ℤ)-5242874)+2416768*(count f.k 0:ℤ)+1208279*(count f.k 1:ℤ)
   -1107703*(count f.k 3:ℤ)-74453*(den.natDegree:ℤ)+33295*(exceptionalCount f:ℤ):=by omega
 rcases K7D hq window plane tight42 native gap cap den red with paid|saved
 ·exact paid
 have pass:=u51.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) saved row
 obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
  u51.ugZ hq f window cap upper (by omega) den red S P Az native gap pass
 refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans ?_⟩
 unfold uhT VSY YQG
 omega
open ucg udj ujF ucu ucF in
private theorem aB {u₀ u₁:I->K} {q:ℕ} {f:Model u₀ u₁ q}
  {S:Finset K} {P:K->K[X]} {Az:K->Finset I} {z:K} (hq:q=1\/q=2) (window:ResidualWindow f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=525066)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=320563000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<80501)
  (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
  (den:K[X][X]) (red:YNG ((f.F.coeff 1).coeff 4) den)
  (stable:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (row:ujB.Line60 d.D):
  YNB u₀ u₁ q S P Az (uhT q):=by
 have ev:=uqZ window
 have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
 have counts:=ucg.ueQ d cap
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<=f.WF at w
 have upper:=window.weightCap
 have threeCount:(udj.three f).card=count f.k 3:=rfl
 have wl:=window.lower
 unfold ujB.Line60 at row
 rw[d.weight,counts.1,counts.2.1,counts.2.2.2,stable] at row
 rcases K7D hq window plane tight42 native gap cap den red with paid|saved
 ·exact paid
 have pass:=uAYl.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) saved row
 obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
  uAYl.ugZ hq f window cap upper (by omega) den red S P Az native gap pass
 refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans ?_⟩
 unfold uhT VSY YQG
 omega
open ucg udj ujF ucu ucF in
private theorem aC {u₀ u₁:I->K} {q:ℕ} {f:Model u₀ u₁ q}
  {S:Finset K} {P:K->K[X]} {Az:K->Finset I} {z:K} (hq:q=1\/q=2) (window:ResidualWindow f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=525066)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=320563000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<80501)
  (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
  (den:K[X][X]) (red:YNG ((f.F.coeff 1).coeff 4) den)
  (stable:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (row:ujB.jtp d.D):
  YNB u₀ u₁ q S P Az (uhT q):=by
 have ev:=uqZ window
 have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
 have counts:=ucg.ueQ d cap
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<=f.WF at w
 have upper:=window.weightCap
 have threeCount:(udj.three f).card=count f.k 3:=rfl
 have wl:=window.lower
 unfold ujB.jtp at row
 rw[d.weight,counts.1,counts.2.1,counts.2.2.2,stable] at row
 have en:=Int.natCast_nonneg (exceptionalCount f)
 have pass:=B71EF.cross_pass q hq ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1)
   (count f.k 3) (exceptionalCount f) den.natDegree
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) en (Int.natCast_nonneg _)
   (by clear * - plane wl;omega) (by clear * - ev threeCount;omega)
   (by clear * - tight42 wl;omega) (by clear * - upper;omega) (by clear * - w;omega)
   row
 obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
  B71EF.ugZ hq f window cap upper (by omega) den red S P Az native gap pass
 refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans ?_⟩
 unfold uhT VSY YQG
 omega
open ucg udj ujF ucu ucF in
private theorem aD {u₀ u₁:I->K} {q:ℕ} {f:Model u₀ u₁ q}
  {S:Finset K} {P:K->K[X]} {Az:K->Finset I} {z:K} (hq:q=1\/q=2) (window:ResidualWindow f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=525066)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=320563000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<80501)
  (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
  (den:K[X][X]) (red:YNG ((f.F.coeff 1).coeff 4) den)
  (stable:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (row:ujB.jtq d.D):
  YNB u₀ u₁ q S P Az (uhT q):=by
 have ev:=uqZ window
 have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
 have counts:=ucg.ueQ d cap
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<=f.WF at w
 have upper:=window.weightCap
 have threeCount:(udj.three f).card=count f.k 3:=rfl
 have wl:=window.lower
 unfold ujB.jtq at row
 rw[d.weight,counts.1,counts.2.1,counts.2.2.2,stable] at row
 have en:=Int.natCast_nonneg (exceptionalCount f)
 have pass:=B71QA.cross_pass q hq ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1)
   (count f.k 3) (exceptionalCount f) den.natDegree
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) en (Int.natCast_nonneg _)
   (by clear * - plane wl;omega) (by clear * - ev threeCount;omega)
   (by clear * - tight42 wl;omega) (by clear * - upper;omega) (by clear * - w;omega)
   row
 obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
  B71QA.ugZ hq f window cap upper (by omega) den red S P Az native gap pass
 refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans ?_⟩
 unfold uhT VSY YQG
 omega
open ucg udj ujF ucu ucF in
private theorem aF {u₀ u₁:I->K} {q:ℕ} {f:Model u₀ u₁ q}
  {S:Finset K} {P:K->K[X]} {Az:K->Finset I} {z:K} (hq:q=1\/q=2) (window:ResidualWindow f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=525066)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=320563000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<80501)
  (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
  (den:K[X][X]) (red:YNG ((f.F.coeff 1).coeff 4) den)
  (stable:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (row:ujB.jrV d.D):
  YNB u₀ u₁ q S P Az (uhT q):=by
 have ev:=uqZ window
 have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
 have counts:=ucg.ueQ d cap
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<=f.WF at w
 have upper:=window.weightCap
 have threeCount:(udj.three f).card=count f.k 3:=rfl
 have wl:=window.lower
 unfold ujB.jrV at row
 rw[d.weight,counts.1,counts.2.1,counts.2.2.2,stable] at row
 have en:=Int.natCast_nonneg (exceptionalCount f)
 have pass:=uAQf.cross_pass q hq ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1)
   (count f.k 3) (exceptionalCount f) den.natDegree
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) en (Int.natCast_nonneg _)
   (by clear * - plane wl;omega) (by clear * - ev threeCount;omega)
   (by clear * - tight42 wl;omega) (by clear * - upper;omega) (by clear * - w;omega)
   row
 obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
  uAQf.ugZ hq f window cap upper (by omega) den red S P Az native gap pass
 refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans ?_⟩
 unfold uhT VSY YQG
 omega
open ucg udj ujF ucu ucF in
open ucg udj ujF ucu ucF in
open ucg udj ujF ucu ucF in
private theorem aG {u₀ u₁:I->K} {q:ℕ} {f:Model u₀ u₁ q}
  {S:Finset K} {P:K->K[X]} {Az:K->Finset I} {z:K} (hq:q=1\/q=2) (window:ResidualWindow f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=525066)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=320563000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<80501)
  (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
  (den:K[X][X]) (red:YNG ((f.F.coeff 1).coeff 4) den)
  (stable:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (row:ujB.jtn d.D):
  YNB u₀ u₁ q S P Az (uhT q):=by
 have ev:=uqZ window
 have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
 have counts:=ucg.ueQ d cap
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<=f.WF at w
 have upper:=window.weightCap
 have threeCount:(udj.three f).card=count f.k 3:=rfl
 have wl:=window.lower
 unfold ujB.jtn at row
 rw[d.weight,counts.1,counts.2.1,counts.2.2.2,stable,←uss d] at row
 have en:=Int.natCast_nonneg (exceptionalCount f)
 have pass:=uAQ5.cross_pass q hq ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1)
   (count f.k 3) (exceptionalCount f) den.natDegree
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) en (Int.natCast_nonneg _)
   (by clear * - plane wl;omega) (by clear * - ev threeCount;omega)
   (by clear * - tight42 wl;omega) (by clear * - upper;omega) (by clear * - w;omega)
   row.1 row.2
 obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
  uAQ5.ugZ hq f window cap upper (by omega) den red S P Az native gap pass
 refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans ?_⟩
 unfold uhT VSY YQG
 omega
open ucg udj ujF ucu ucF in
private theorem aH {u₀ u₁:I->K} {q:ℕ} {f:Model u₀ u₁ q}
  {S:Finset K} {P:K->K[X]} {Az:K->Finset I} {z:K} (hq:q=1\/q=2) (window:ResidualWindow f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=525066)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=320563000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<80501)
  (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
  (den:K[X][X]) (red:YNG ((f.F.coeff 1).coeff 4) den)
  (stable:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (row:ujB.jto d.D):
  YNB u₀ u₁ q S P Az (uhT q):=by
 have ev:=uqZ window
 have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
 have counts:=ucg.ueQ d cap
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<=f.WF at w
 have upper:=window.weightCap
 have threeCount:(udj.three f).card=count f.k 3:=rfl
 have wl:=window.lower
 unfold ujB.jto at row
 rw[d.weight,counts.1,counts.2.1,counts.2.2.2,stable,←uss d] at row
 have en:=Int.natCast_nonneg (exceptionalCount f)
 have pass:=uAQ4.cross_pass q hq ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1)
   (count f.k 3) (exceptionalCount f) den.natDegree
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) en (Int.natCast_nonneg _)
   (by clear * - plane wl;omega) (by clear * - ev threeCount;omega)
   (by clear * - tight42 wl;omega) (by clear * - upper;omega) (by clear * - w;omega)
   row.1 row.2
 obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
  uAQ4.ugZ hq f window cap upper (by omega) den red S P Az native gap pass
 refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans ?_⟩
 unfold uhT VSY YQG
 omega
open ucg udj ujF ucu ucF in
private theorem aI {u₀ u₁:I->K} {q:ℕ} {f:Model u₀ u₁ q}
  {S:Finset K} {P:K->K[X]} {Az:K->Finset I} {z:K} (hq:q=1\/q=2) (window:ResidualWindow f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=525066)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=320563000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<80501)
  (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
  (den:K[X][X]) (red:YNG ((f.F.coeff 1).coeff 4) den)
  (stable:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (row:ujB.jrW d.D):
  YNB u₀ u₁ q S P Az (uhT q):=by
 have ev:=uqZ window
 have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
 have counts:=ucg.ueQ d cap
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<=f.WF at w
 have upper:=window.weightCap
 have threeCount:(udj.three f).card=count f.k 3:=rfl
 have wl:=window.lower
 unfold ujB.jrW at row
 rw[d.weight,counts.1,counts.2.1,counts.2.2.2,stable] at row
 have en:=Int.natCast_nonneg (exceptionalCount f)
 have pass:=uAQh.cross_pass q hq ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1)
   (count f.k 3) (exceptionalCount f) den.natDegree
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) en (Int.natCast_nonneg _)
   (by clear * - plane wl;omega) (by clear * - ev threeCount;omega)
   (by clear * - tight42 wl;omega) (by clear * - upper;omega) (by clear * - w;omega)
   row
 obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
  uAQh.ugZ hq f window cap upper (by omega) den red S P Az native gap pass
 refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans ?_⟩
 unfold uhT VSY YQG
 omega
open ucg udj ujF ucu ucF in
private theorem aJ {u₀ u₁:I->K} {q:ℕ} {f:Model u₀ u₁ q}
  {S:Finset K} {P:K->K[X]} {Az:K->Finset I} {z:K} (hq:q=1\/q=2) (window:ResidualWindow f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=525066)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=320563000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<80501)
  (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
  (den:K[X][X]) (red:YNG ((f.F.coeff 1).coeff 4) den)
  (stable:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (row:ujB.jtl d.D):
  YNB u₀ u₁ q S P Az (uhT q):=by
 have ev:=uqZ window
 have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
 have counts:=ucg.ueQ d cap
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<=f.WF at w
 have upper:=window.weightCap
 have threeCount:(udj.three f).card=count f.k 3:=rfl
 have wl:=window.lower
 unfold ujB.jtl at row
 rw[d.weight,counts.1,counts.2.1,counts.2.2.2,stable] at row
 have en:=Int.natCast_nonneg (exceptionalCount f)
 have pass:=uAQg.cross_pass q hq ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1)
   (count f.k 3) (exceptionalCount f) den.natDegree
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) en (Int.natCast_nonneg _)
   (by clear * - plane wl;omega) (by clear * - ev threeCount;omega)
   (by clear * - tight42 wl;omega) (by clear * - upper;omega) (by clear * - w;omega)
   row
 obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
  uAQg.ugZ hq f window cap upper (by omega) den red S P Az native gap pass
 refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans ?_⟩
 unfold uhT VSY YQG
 omega
open ucg udj ujF ucu ucF in
private theorem aK {u₀ u₁:I->K} {q:ℕ} {f:Model u₀ u₁ q}
  {S:Finset K} {P:K->K[X]} {Az:K->Finset I} {z:K} (hq:q=1\/q=2) (window:ResidualWindow f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=525066)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=320563000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<80501)
  (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
  (den:K[X][X]) (red:YNG ((f.F.coeff 1).coeff 4) den)
  (stable:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (row:ujB.u9r d.D):
  YNB u₀ u₁ q S P Az (uhT q):=by
 have ev:=uqZ window
 have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
 have counts:=ucg.ueQ d cap
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<=f.WF at w
 have upper:=window.weightCap
 have threeCount:(udj.three f).card=count f.k 3:=rfl
 have wl:=window.lower
 unfold ujB.u9r at row
 rw[d.weight,counts.1,counts.2.1,counts.2.2.2,stable] at row
 have en:=Int.natCast_nonneg (exceptionalCount f)
 have pass:=uAQi.cross_pass q hq ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1)
   (count f.k 3) (exceptionalCount f) den.natDegree
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) en (Int.natCast_nonneg _)
   (by clear * - plane wl;omega) (by clear * - ev threeCount;omega)
   (by clear * - tight42 wl;omega) (by clear * - upper;omega) (by clear * - w;omega)
   row
 obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
  uAQi.ugZ hq f window cap upper (by omega) den red S P Az native gap pass
 refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans ?_⟩
 unfold uhT VSY YQG
 omega
open ucg udj ujF ucu ucF in
private theorem a8 {u₀ u₁:I->K} {q:ℕ} {f:Model u₀ u₁ q}
  {S:Finset K} {P:K->K[X]} {Az:K->Finset I} {z:K} (hq:q=1\/q=2) (window:ResidualWindow f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=525066)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=320563000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<80501)
  (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
  (den:K[X][X]) (red:YNG ((f.F.coeff 1).coeff 4) den)
  (stable:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (row:ujB.jrR d.D):
  YNB u₀ u₁ q S P Az (uhT q):=by
 have ev:=uqZ window
 have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
 have counts:=ucg.ueQ d cap
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<=f.WF at w
 have upper:=window.weightCap
 have threeCount:(udj.three f).card=count f.k 3:=rfl
 have wl:=window.lower
 unfold ujB.jrR at row
 rw[d.weight,counts.1,counts.2.1,counts.2.2.2,stable] at row
 have en:=Int.natCast_nonneg (exceptionalCount f)
 have pass:=PlusCase75x359.cross_pass q hq ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1)
   (count f.k 3) (exceptionalCount f) den.natDegree
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) en (Int.natCast_nonneg _)
   (by clear * - plane wl;omega) (by clear * - ev threeCount;omega)
   (by clear * - tight42 wl;omega) (by clear * - upper;omega) (by clear * - w;omega)
   row
 obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
  PlusCase75x359.ugZ hq f window cap upper (by omega) den red S P Az native gap pass
 refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans ?_⟩
 unfold uhT VSY YQG
 omega
open ucg udj ujF ucu ucF in
private theorem a9 {u₀ u₁:I->K} {q:ℕ} {f:Model u₀ u₁ q}
  {S:Finset K} {P:K->K[X]} {Az:K->Finset I} {z:K} (hq:q=1\/q=2) (window:ResidualWindow f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=525066)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=320563000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<80501)
  (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
  (den:K[X][X]) (red:YNG ((f.F.coeff 1).coeff 4) den)
  (stable:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (row:ujB.jrS d.D):
  YNB u₀ u₁ q S P Az (uhT q):=by
 have ev:=uqZ window
 have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
 have counts:=ucg.ueQ d cap
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<=f.WF at w
 have upper:=window.weightCap
 have threeCount:(udj.three f).card=count f.k 3:=rfl
 have wl:=window.lower
 unfold ujB.jrS at row
 rw[d.weight,counts.1,counts.2.1,counts.2.2.2,stable] at row
 have en:=Int.natCast_nonneg (exceptionalCount f)
 have pass:=PlusCase75x376.cross_pass q hq ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1)
   (count f.k 3) (exceptionalCount f) den.natDegree
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) en (Int.natCast_nonneg _)
   (by clear * - plane wl;omega) (by clear * - ev threeCount;omega)
   (by clear * - tight42 wl;omega) (by clear * - upper;omega) (by clear * - w;omega)
   row
 obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
  PlusCase75x376.ugZ hq f window cap upper (by omega) den red S P Az native gap pass
 refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans ?_⟩
 unfold uhT VSY YQG
 omega
open ucg udj ujF ucu ucF in
private theorem ai {u₀ u₁:I->K} {q:ℕ} {f:Model u₀ u₁ q}
  {S:Finset K} {P:K->K[X]} {Az:K->Finset I} {z:K} (hq:q=1\/q=2) (window:ResidualWindow f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=525066)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=320563000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<80501)
  (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
  (den:K[X][X]) (red:YNG ((f.F.coeff 1).coeff 4) den)
  (stable:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (row:ujB.jrT d.D):
  YNB u₀ u₁ q S P Az (uhT q):=by
 have ev:=uqZ window
 have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
 have counts:=ucg.ueQ d cap
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<=f.WF at w
 have upper:=window.weightCap
 have threeCount:(udj.three f).card=count f.k 3:=rfl
 have wl:=window.lower
 unfold ujB.jrT at row
 rw[d.weight,counts.1,counts.2.1,counts.2.2.2,stable] at row
 have en:=Int.natCast_nonneg (exceptionalCount f)
 have pass:=PlusCase75x400.cross_pass q hq ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1)
   (count f.k 3) (exceptionalCount f) den.natDegree
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) en (Int.natCast_nonneg _)
   (by clear * - plane wl;omega) (by clear * - ev threeCount;omega)
   (by clear * - tight42 wl;omega) (by clear * - upper;omega) (by clear * - w;omega)
   row
 obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
  PlusCase75x400.ugZ hq f window cap upper (by omega) den red S P Az native gap pass
 refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans ?_⟩
 unfold uhT VSY YQG
 omega
open ucg udj ujF ucu ucF in
private theorem aL {u₀ u₁:I->K} {q:ℕ} {f:Model u₀ u₁ q}
  {S:Finset K} {P:K->K[X]} {Az:K->Finset I} {z:K} (hq:q=1\/q=2) (window:ResidualWindow f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)<=525066)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)<=320563000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<80501)
  (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
  (den:K[X][X]) (red:YNG ((f.F.coeff 1).coeff 4) den)
  (stable:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (row:ujB.jtm d.D):
  YNB u₀ u₁ q S P Az (uhT q):=by
 have ev:=uqZ window
 have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
 have counts:=ucg.ueQ d cap
 have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)<=f.WF at w
 have upper:=window.weightCap
 have threeCount:(udj.three f).card=count f.k 3:=rfl
 have wl:=window.lower
 unfold ujB.jtm at row
 rw[d.weight,counts.1,counts.2.1,counts.2.2.2,stable] at row
 have en:=Int.natCast_nonneg (exceptionalCount f)
 have pass:=uAC3.cross_pass q hq ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1)
   (count f.k 3) (exceptionalCount f) den.natDegree
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) en (Int.natCast_nonneg _)
   (by clear * - plane wl;omega) (by clear * - ev threeCount;omega)
   (by clear * - tight42 wl;omega) (by clear * - upper;omega) (by clear * - w;omega)
   row.1 (by linarith only [row.2,en])
 obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
  uAC3.ugZ hq f window cap upper (by omega) den red S P Az native gap pass
 refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans ?_⟩
 unfold uhT VSY YQG
 omega
theorem juA [ProximityPrize.SubmissionBinaryLower.ucl.ExpenseProof69] [ProximityPrize.SubmissionBinaryLower.T60.MoveProof69] (price:ujy.kPI (AlgebraicClosure K))
  (pureCase:jrU):kEh:=by
 intro u₀ u₁ q hq f window gates derivativeGate plane S P Az native gap gap49 density z hz d low s
  wronskians den red stable clean middle outerReady
 have same:=stable z hz d
 by_cases hit67:ujB.jtm d.D
 ·exact Or.inl (aL hq window (Nat.le_of_lt_succ gates.plane6408) gates.tight42
    native gap d low den red same hit67)
 by_cases hitEF:ujB.jtp d.D
 ·exact Or.inl (aC hq window (Nat.le_of_lt_succ gates.plane6408) gates.tight42
    native gap d low den red same hitEF)
 by_cases hitQA:ujB.jtq d.D
 ·exact Or.inl (aD hq window (Nat.le_of_lt_succ gates.plane6408) gates.tight42
    native gap d low den red same hitQA)
 by_cases hitF68:ujB.jrV d.D
 ·exact Or.inl (aF hq window (Nat.le_of_lt_succ gates.plane6408) gates.tight42
    native gap d low den red same hitF68)
 by_cases hitF73:ujB.jrW d.D
 ·exact Or.inl (aI hq window (Nat.le_of_lt_succ gates.plane6408) gates.tight42
    native gap d low den red same hitF73)
 by_cases hitP6x7:ujB.jtn d.D
 ·exact Or.inl (aG hq window (Nat.le_of_lt_succ gates.plane6408) gates.tight42
    native gap d low den red same hitP6x7)
 by_cases hitP6x2:ujB.jto d.D
 ·exact Or.inl (aH hq window (Nat.le_of_lt_succ gates.plane6408) gates.tight42
    native gap d low den red same hitP6x2)
 by_cases hitE73:ujB.jtl d.D
 ·exact Or.inl (aJ hq window (Nat.le_of_lt_succ gates.plane6408) gates.tight42
    native gap d low den red same hitE73)
 by_cases hitPlus73:ujB.u9r d.D
 ·exact Or.inl (aK hq window (Nat.le_of_lt_succ gates.plane6408) gates.tight42
    native gap d low den red same hitPlus73)
 by_cases hplus75x359:ujB.jrR d.D
 ·exact Or.inl (a8 hq window (Nat.le_of_lt_succ gates.plane6408) gates.tight42
    native gap d low den red same hplus75x359)
 by_cases hplus75x376:ujB.jrS d.D
 ·exact Or.inl (a9 hq window (Nat.le_of_lt_succ gates.plane6408) gates.tight42
    native gap d low den red same hplus75x376)
 by_cases hplus75x400:ujB.jrT d.D
 ·exact Or.inl (ai hq window (Nat.le_of_lt_succ gates.plane6408) gates.tight42
    native gap d low den red same hplus75x400)
 have pay:=K4J hq window derivativeGate (Nat.le_of_lt_succ gates.plane6408)
  gates.tight42 native gap d low den red same clean outerReady hz
 by_cases obj:ujH d.D
 ·exact Or.inl (pay obj)
 have cross:upf d.D:=by
  have h:=not_or.mp obj |>.1
  have hw:5242874<=d.D.W_F:=by rw[d.weight];exact window.lower
  unfold upf
  have h2:=not_or.mp (not_or.mp obj).2 |>.2
  have u:=(not_or.mp h2).1
  have ex:=Int.natCast_nonneg (ucu.nativeExceptional d.D)
  clear * - h hw u ex
  omega
 rcases av window gates d low s wronskians obj cross with ⟨κ,kd,mh,kill⟩|ab
 case inr=>
  rcases K6E hq window (Nat.le_of_lt_succ gates.plane6408) gates.tight42
    native gap d low den red same s ab with yes|thin
  ·exact Or.inl yes
  exact Or.inr (Or.inr thin)
 obtain ⟨R,T,normal⟩:=kOe s κ kd mh kill
 by_cases middle0:d.D.gj 1=0
 ·left;exact kob price hq window gates derivativeGate plane native gap hz d low s middle0 middle
   R T normal den red same
 by_cases pn:s.P0=0
 ·left
  obtain ⟨p,Q,r,qn,p2,q2,r2,branches⟩:=
   jtT d low gates (by omega) (gap z hz) window (fun h=> gap49 h z hz) s pn middle0 cross
  rcases branches with ⟨u,hu⟩|flatCase
  ·exact pureCase hq f window gates derivativeGate plane S P Az native gap z hz d low s pn middle0
    (by rw[hu,uhJ]) cross den red same
  ·obtain ⟨data⟩:=flatCase
   exact K4I hq window derivativeGate gates.short41b (Nat.le_of_lt_succ gates.plane6408) gates.tight42 native gap d low s pn data
    ⟨middle0,qn,p2,q2,r2⟩ den red same (by
     intro alt
     apply obj
     unfold ujH
     right;right;right;right;right;left
     unfold ufn.J60.other ufn.kHr at alt
     exact le_trans alt (le_add_of_nonneg_right (by positivity)))
 obtain ⟨high,width⟩:=kHH d ⟨low.gapLo,low.degreeHi,low.orderCap⟩ gates
 obtain ⟨p,Q,r,qn,p2,q2,r2⟩:=wronskians middle0
 by_cases square:xmE (udN d.D)=0
 ·left
  obtain ⟨data⟩:=kAN s pn (high cross) p Q r p2 q2 r2 square
  rcases uxZ.K4H data pn middle0 qn p2 q2 r2 (d.weight ▸ window.weightCap)
    low.orderCap (by
     have w:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
     rw[f.fw] at w
     change den.natDegree+4*1048575+(1048575-1)<=f.WF at w
     rw[same,d.weight]
     omega) d.primitiveFibre (by
     have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
     have hs:=ucg.ueQ d cap
     rw[d.weight,hs.1,hs.2.1]
     norm_num[wY]
     omega) with x|beta
  ·exact pay x
  ·exact K4K hq window (Nat.le_of_lt_succ gates.plane6408) gates.short39 native gap d low den red same beta
 by_cases hit:ujB.Line60 d.D
 ·exact Or.inl (aB hq window (Nat.le_of_lt_succ gates.plane6408)
   gates.tight42 native gap d low den red same hit)
 by_cases tame:kEd d.D
 case neg=> exact Or.inl (aw hq window (Nat.le_of_lt_succ gates.plane6408)
  gates.tight42 native gap d low den red same tame)
 right;left
 refine ⟨?_,tame⟩
 let D:=d.D
 have On:xvp (udN D)≠0:=by
  intro zero
  apply square
  change (xvp (udN D))^2=0
  rw[zero,zero_pow (by decide:(2:ℕ)≠0)]
 have loD:5242874<=D.W_F:=by rw[show D.W_F=f.WF from d.weight];exact window.lower
 have gateI:1000*((D.W_F:ℤ)-5242874)+1360*((D.n0+D.n1:ℕ):ℤ)<332187001+1053*(D.n3:ℤ):=by
  have bound:=kHR d ⟨low.gapLo,low.degreeHi,low.orderCap⟩ derivativeGate
  have asI:((1000*(D.W_F-5242874)+1360*(D.n0+D.n1):ℕ):ℤ)<332187001+1053*(D.n3:ℤ):=by exact_mod_cast bound
  simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub loD,Nat.cast_ofNat] using asI
 have short39:1000*((D.W_F:ℤ)-5242874)+1300*(2*(D.n0:ℤ)+(D.n1:ℤ))<=317102000+1197*(D.n3:ℤ):=by
  have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
  have hs:=ucg.ueQ d cap
  have b:=gates.short39
  unfold D
  rw[d.weight,hs.1,hs.2.1,hs.2.2.2]
  omega
 have tight42:1000*((D.W_F:ℤ)-5242874)+1317*((D.n0:ℤ)+(D.n1:ℤ))<=320563000+1145*(D.n3:ℤ):=by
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
  exact K4G s middle0 p Q r qn p2 q2 r2 R eq On low.orderCap width gateI
 have flat:umN D Q=0:=by
  by_contra ne
  exact kHS s pn middle0 p Q r qn p2 q2 r2 R T normal
   low.orderCap width gateI Tn ne
 by_cases qd:Q.derivative=0
 ·exfalso;apply obj
  exact K8k s pn p Q r qn p2 q2 r2 On qd flat R T Tn normal width gateI short39
   low.orderCap d.primitiveFibre
 obtain ⟨A,_,first⟩:=k3A s p Q p2 q2 On flat qd R T normal
 rcases first with ⟨Cn,_⟩|⟨B,_,_⟩
 ·exfalso;apply obj
  unfold ujH
  iterate 3 right
  left
  apply le_trans _ (le_add_of_nonneg_right (by positivity))
  exact ujB.jtt A pn qn r p2 q2 r2 Tn normal gateI short39 tight42 (by
    have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
    have ev:=uqZ window
    have he:(udj.three f).card=ucg.count f.k 3:=rfl
    rw[(ucg.ueQ d cap).2.2.2];clear * - ev he;omega) Cn
   low.orderCap d.primitiveFibre width On
 ·have input:ucl.NativeInputs A r:=⟨pn,middle0,qn,p2,q2,r2,Tn,normal,width,low.orderCap,d.primitiveFibre⟩
  have aM:ucl.StableGuard63 (ucl.yR2 A B r) ((uby.denominator (D.gj 2)).natDegree:ℚ):=by
   constructor
   · have key:1000*((D.W_F:ℤ)-5242874)+1278*(2*(D.n0:ℤ)+(D.n1:ℤ))<=316179000+1210*(D.n3:ℤ):=by
      have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
      have hs:=ucg.ueQ d cap
      have b:=gates.short41b
      unfold D
      rw[d.weight,hs.1,hs.2.1,hs.2.2.2]
      omega
     have cast:=(Int.cast_le (R:=ℚ)).mpr key
     simp only[ucl.yR2]
     push_cast at cast ⊢
     exact cast
   · have key:1000000*((D.W_F:ℤ)-5242874)+2533044*(D.n0:ℤ)+1266429*(D.n1:ℤ)<=316263486080+1198065*(D.n3:ℤ):=by
      have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
      have hs:=ucg.ueQ d cap
      have b:=gates.extra533
      unfold D
      rw[d.weight,hs.1,hs.2.1,hs.2.2.2]
      omega
     have cast:=(Int.cast_le (R:=ℚ)).mpr key
     simp only[ucl.yR2]
     push_cast at cast ⊢
     exact cast
   · have key:1000000*((D.W_F:ℤ)-5242874)+2546147*(D.n0:ℤ)+1272982*(D.n1:ℤ)<=316149223844+1212220*(D.n3:ℤ):=by
      have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
      have hs:=ucg.ueQ d cap
      have b:=gates.extra534
      unfold D
      rw[d.weight,hs.1,hs.2.1,hs.2.2.2]
      omega
     have cast:=(Int.cast_le (R:=ℚ)).mpr key
     simp only[ucl.yR2]
     push_cast at cast ⊢
     exact cast
   · have key:1000*((D.W_F:ℤ)-5242874)+1275*(2*(D.n0:ℤ)+(D.n1:ℤ))<=316277000+1200*(D.n3:ℤ):=by
      have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
      have hs:=ucg.ueQ d cap
      have b:=gates.wr72
      unfold D
      rw[d.weight,hs.1,hs.2.1,hs.2.2.2]
      omega
     have cast:=(Int.cast_le (R:=ℚ)).mpr key
     simp only[ucl.yR2]
     push_cast at cast ⊢
     exact cast
   · have key:1000*((D.W_F:ℤ)-5242874)+1240*(2*(D.n0:ℤ)+(D.n1:ℤ))<=317195000+1170*(D.n3:ℤ):=by
      have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
      have hs:=ucg.ueQ d cap
      have b:=gates.highPeak72
      unfold D
      rw[d.weight,hs.1,hs.2.1,hs.2.2.2]
      omega
     have cast:=(Int.cast_le (R:=ℚ)).mpr key
     simp only[ucl.yR2]
     push_cast at cast ⊢
     exact cast
   · have key:1000*((D.W_F:ℤ)-5242874)+1266*(2*(D.n0:ℤ)+(D.n1:ℤ))<=316571000+1186*(D.n3:ℤ):=by
      have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
      have hs:=ucg.ueQ d cap
      have b:=gates.short63
      unfold D
      rw[d.weight,hs.1,hs.2.1,hs.2.2.2]
      omega
     have cast:=(Int.cast_le (R:=ℚ)).mpr key
     simp only[ucl.yR2]
     push_cast at cast ⊢
     exact cast
   · have key:1000000*((D.W_F:ℤ)-5242874)+2244772*(D.n0:ℤ)+1122289*(D.n1:ℤ)-1101832*(D.n3:ℤ)-109671*((uby.denominator (D.gj 2)).natDegree:ℤ)<282447000000:=by
      have en:=Int.natCast_nonneg (ucu.nativeExceptional D)
      apply lt_of_not_ge
      intro paid
      apply obj
      unfold ujH
      iterate 3 right
      left
      unfold D at paid en
      clear * - paid en
      omega
     have cast:=(Int.cast_lt (R:=ℚ)).mpr key
     simp only[ucl.yR2]
     push_cast at cast ⊢
     exact cast
   · have key:1000000*((D.W_F:ℤ)-5242874)+2409906*(D.n0:ℤ)+1204858*(D.n1:ℤ)-1123419*(D.n3:ℤ)-78860*((uby.denominator (D.gj 2)).natDegree:ℤ)<292653000000:=by
      have en:=Int.natCast_nonneg (ucu.nativeExceptional D)
      apply lt_of_not_ge
      intro paid
      apply obj
      unfold ujH
      iterate 9 right
      left
      iterate 4 right
      left
      unfold D at paid en
      clear * - paid en
      omega
     have cast:=(Int.cast_lt (R:=ℚ)).mpr key
     simp only[ucl.yR2]
     push_cast at cast ⊢
     exact cast
   · have key:1000000*((D.W_F:ℤ)-5242874)+2350477*(D.n0:ℤ)+1175133*(D.n1:ℤ)-1103560*(D.n3:ℤ)-85519*((uby.denominator (D.gj 2)).natDegree:ℤ)<289730000000:=by
      have en:=Int.natCast_nonneg (ucu.nativeExceptional D)
      apply lt_of_not_ge
      intro paid
      apply obj
      unfold ujH
      iterate 9 right
      left
      iterate 6 right
      left
      unfold D at paid en
      clear * - paid en
      omega
     have cast:=(Int.cast_lt (R:=ℚ)).mpr key
     simp only[ucl.yR2]
     push_cast at cast ⊢
     exact cast
   · have key:1000000*((D.W_F:ℤ)-5242874)+2378381*(D.n0:ℤ)+1189100*(D.n1:ℤ)-1098466*(D.n3:ℤ)-78933*((uby.denominator (D.gj 2)).natDegree:ℤ)<292463000000:=by
      have en:=Int.natCast_nonneg (ucu.nativeExceptional D)
      apply lt_of_not_ge
      intro paid
      apply obj
      unfold ujH
      iterate 11 right
      left
      unfold D at paid en
      clear * - paid en
      omega
     have cast:=(Int.cast_lt (R:=ℚ)).mpr key
     simp only[ucl.yR2]
     push_cast at cast ⊢
     exact cast
   · change ¬ujB.jtm D at hit67
     unfold ujB.jtm at hit67
     rcases not_and_or.mp hit67 with h|h
     · left
       have cast:=(Int.cast_lt (R:=ℚ)).mpr (lt_of_not_ge h)
       simp only[ucl.yR2]
       push_cast at cast ⊢
       exact cast
     · right
       have cast:=(Int.cast_lt (R:=ℚ)).mpr (lt_of_not_ge h)
       simp only[ucl.yR2]
       push_cast at cast ⊢
       exact cast
   · change ¬ujB.jrV D at hitF68
     unfold ujB.jrV at hitF68
     have cast:=(Int.cast_lt (R:=ℚ)).mpr (lt_of_not_ge hitF68)
     simp only[ucl.yR2]
     push_cast at cast ⊢
     exact cast
   · have aO:ucl.kOY (ucl.yR2 A B r) ((uby.denominator (D.gj 2)).natDegree:ℚ):=by
      by_contra h
      exact obj (K3T A B r h)
     unfold ucl.kOY at aO
     have n8:0<=ucl.yR2 A B r 20:=by
      simp only [ucl.yR2]
      positivity
     linarith only [aO,n8]
   · change ¬ujB.jrW D at hitF73
     unfold ujB.jrW at hitF73
     have cast:=(Int.cast_lt (R:=ℚ)).mpr (lt_of_not_ge hitF73)
     simp only[ucl.yR2]
     push_cast at cast ⊢
     exact cast
   · change ¬ujB.jtl D at hitE73
     unfold ujB.jtl at hitE73
     have cast:=(Int.cast_lt (R:=ℚ)).mpr (lt_of_not_ge hitE73)
     simp only[ucl.yR2]
     push_cast at cast ⊢
     exact cast
   · change ¬ujB.u9r D at hitPlus73
     unfold ujB.u9r at hitPlus73
     have cast:=(Int.cast_lt (R:=ℚ)).mpr (lt_of_not_ge hitPlus73)
     simp only[ucl.yR2]
     push_cast at cast ⊢
     exact cast
   · change ¬ujB.jrR D at hplus75x359
     unfold ujB.jrR at hplus75x359
     have cast:=(Int.cast_lt (R:=ℚ)).mpr (lt_of_not_ge hplus75x359)
     simp only[ucl.yR2]
     push_cast at cast ⊢
     exact le_of_lt cast
   · change ¬ujB.jrS D at hplus75x376
     unfold ujB.jrS at hplus75x376
     have cast:=(Int.cast_lt (R:=ℚ)).mpr (lt_of_not_ge hplus75x376)
     simp only[ucl.yR2]
     push_cast at cast ⊢
     exact le_of_lt cast
   · change ¬ujB.jrT D at hplus75x400
     unfold ujB.jrT at hplus75x400
     have cast:=(Int.cast_lt (R:=ℚ)).mpr (lt_of_not_ge hplus75x400)
     simp only[ucl.yR2]
     push_cast at cast ⊢
     exact le_of_lt cast
  have aN:1000000*((D.W_F:ℤ)-5242874)+2546147*(D.n0:ℤ)+1272982*(D.n1:ℤ)<=316149223844+1212220*(D.n3:ℤ):=by
      have cap (i:I):f.k i<=3:=d.orders ▸ low.orderCap i
      have hs:=ucg.ueQ d cap
      have b:=gates.extra534
      unfold D
      rw[d.weight,hs.1,hs.2.1,hs.2.2.2]
      omega
  obtain ⟨zero,base⟩:=(K3W A B r input On gateI short39 aM (lt_of_not_ge hitEF) (lt_of_not_ge hitQA) tight42
   (by unfold ujB.jto at hitP6x2;clear * - hitP6x2;omega)
   (by clear * - aN;unfold D at aN;omega)
   (by unfold ujB.jtn at hitP6x7;clear * - hitP6x7;omega)).resolve_left obj
  refine ⟨p,Q,r,R,T,A,B,input,On,gateI,short39,tight42,obj,zero,aM,?_⟩
  rcases base with ⟨core,nb⟩|⟨bare,hp⟩
  ·have fit:=ucl.juw input zero nb (by by_contra h;exact obj (K3T A B r h)) aM core
   exact ⟨fit.1,.inl ⟨fit.2,nb⟩⟩
  ·exact ⟨ucl.jux hp aM bare,.inr hp⟩
end ProximityPrize.SubmissionBinaryLower.ucb
end
namespace ProximityPrize.SubmissionBinaryLower.ucb
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY Ndom)
open ubY ucP uby
open ubQ ucB
open scoped Classical BigOperators
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000
theorem jva:jrU:=by
 intro u₀ u₁ q hq f window geom gate plane S P Az native gap z hz d low s p0 bn flat cross den red stable
 apply K4L hq window (Nat.le_of_lt_succ geom.plane6408) geom.short39 native gap d low den red stable
 exact uxZ.K4D d low geom s p0 bn flat cross
theorem Kaf [ProximityPrize.SubmissionBinaryLower.ucl.ExpenseProof69] [ProximityPrize.SubmissionBinaryLower.T60.MoveProof69]
 (close:kEe):kEc:=⟨juA (ujy.kPT _) jva,close⟩
