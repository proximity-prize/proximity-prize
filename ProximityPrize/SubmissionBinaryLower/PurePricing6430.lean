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
namespace ProximityPrize.SubmissionBinaryLower.FirstDiscriminant6430
open Polynomial B6401Params B6407Table4Common B6407NativePlace B6407NativeLabelAssembly
open B6407TerminalResultant B6407ExteriorNative B6402HardFactor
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
local notation (priority := high) "X" => Polynomial.X
attribute [local irreducible] Ndom
private theorem nz (p:K[X]) (pn:p≠0):planeMap p≠0:=
 fun z=> pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
private noncomputable def support311 (u:G):Finset L:=
 (ratModel u).num.roots.toFinset ∪ (ratModel u).denom.roots.toFinset
private theorem sum_extension311 (u:E) (un:u≠0) (s:Finset L) (h:support311 (ext u) ⊆ s):
  (∑ x∈s,ord x (ext u))=spatialDegree u:=by
 rw[sum_ord_eq_intDegree _ _ (Finset.subset_union_left.trans h) (Finset.subset_union_right.trans h)]
 exact spatialDegree_extend jK u un
theorem first_finite6430 {D:KerD45Data} {s:KerD45Syzygy D}
  {p q:K[X]} {R T:E} (A:NativeAlphaData s p q R T)
  (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0) (r:K[X])
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (Rn:R≠0) (Tn:T≠0) (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (Cn:A.discriminant≠0) (cap: ∀ i,D.k i≤3)
  (primitive: ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<520856)
  (On:rationalOdd (nativeBetaCoefficient D)≠0):
  4*(1048576+spatialDegree (rationalOdd (nativeBetaCoefficient D))) +
   spatialDegree A.layer.next+((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ) ≤
   4*spatialDegree (planeMap q*nativeShiftedQuotient s q r) +
   4*spatialDegree (nativeDeterminantValue p q r)+2*spatialDegree A.P +
    4*spatialDegree A.discriminant+17*((D.n0+D.n1:ℕ):ℤ)-16*(D.n3:ℤ) +
     ((D.gj 2).natDegree:ℤ) ∧
  19*(1048576+spatialDegree (rationalOdd (nativeBetaCoefficient D))) +
   11*spatialDegree A.layer.next+7*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ) ≤
   19*spatialDegree (planeMap q*nativeShiftedQuotient s q r) +
   19*spatialDegree (nativeDeterminantValue p q r)+5*spatialDegree A.P +
    28*spatialDegree A.discriminant+87*((D.n0+D.n1:ℕ):ℤ)-8*(D.n1:ℤ)-76*(D.n3:ℤ) +
     7*((D.gj 2).natDegree:ℤ) ∧
  4*(1048576+spatialDegree (rationalOdd (nativeBetaCoefficient D))) +
   2*spatialDegree A.layer.next+((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ) ≤
   4*spatialDegree (planeMap q*nativeShiftedQuotient s q r) +
   4*spatialDegree (nativeDeterminantValue p q r)+spatialDegree A.P +
    6*spatialDegree A.discriminant+18*((D.n0+D.n1:ℕ):ℤ)-(D.n1:ℤ)-17*(D.n3:ℤ) +
     ((D.gj 2).natDegree:ℤ):=by
 let a:=planeMap (D.gj 2)
 let lead:=((D.gj 2).map jK).roots.toFinset
 let u:=nativeShiftedQuotient s q r
 let k:=nativeDeterminantValue p q r
 let set0:=((support311 (ext u) ∪ support311 (ext k)) ∪
  (support311 (ext A.P) ∪ support311 (ext A.discriminant))) ∪ ((alphaThreeSites D ∪ lead) ∪ (support311 (ext a) ∪ support311 (ext A.layer.next)))
 let set:=set0 ∪ orderOneSites D
 have one:orderOneSites D ⊆ set:=Finset.subset_union_right
 have uw:support311 (ext u) ⊆ set:=
  Finset.subset_union_left.trans ((Finset.subset_union_left.trans Finset.subset_union_left).trans Finset.subset_union_left)
 have kw:support311 (ext k) ⊆ set:=
  Finset.subset_union_right.trans ((Finset.subset_union_left.trans Finset.subset_union_left).trans Finset.subset_union_left)
 have pw:support311 (ext A.P) ⊆ set:=
  Finset.subset_union_left.trans ((Finset.subset_union_right.trans Finset.subset_union_left).trans Finset.subset_union_left)
 have cw:support311 (ext A.discriminant) ⊆ set:=
  Finset.subset_union_right.trans ((Finset.subset_union_right.trans Finset.subset_union_left).trans Finset.subset_union_left)
 have tw:alphaThreeSites D ⊆ set:=Finset.subset_union_left.trans
  ((Finset.subset_union_left.trans Finset.subset_union_right).trans Finset.subset_union_left)
 have lc:lead ⊆ set:=Finset.subset_union_right.trans
  ((Finset.subset_union_left.trans Finset.subset_union_right).trans Finset.subset_union_left)
 have ca:support311 (ext a) ⊆ set:=Finset.subset_union_left.trans
  ((Finset.subset_union_right.trans Finset.subset_union_right).trans Finset.subset_union_left)
 have cf:support311 (ext A.layer.next) ⊆ set:=Finset.subset_union_right.trans
  ((Finset.subset_union_right.trans Finset.subset_union_right).trans Finset.subset_union_left)
 have xs:=sum_extension311 A.layer.next A.layer.next_ne set cf
 have asum:=sum_extension311 a (nz _ D.g2_ne_zero) set ca
 have asum':(∑ x∈set,ord x (ext a))=((D.gj 2).natDegree:ℤ):=by
  dsimp only[a] at asum
  rw[spatialDegree_algebraMap] at asum
  exact asum
 let z:ℤ:=(B6407ScaledShearPullback.denominator (D.gj 2)).natDegree
 let odd (x:L):=ord x (ext a)%2
 have osum:(∑ x∈set,odd x)=z:=by
  have h:=reduced_leading_degree_eq_odd_sum jK (D.gj 2) D.g2_ne_zero set
   lc
  unfold z
  rw[h,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  dsimp only[odd,a]
  rw[extended_polynomial_order];omega
 have row (x:L):=first_places6430 A p0 bn qn r p2 q2 r2 Rn Tn norm Cn cap primitive x
 have h:=Finset.sum_le_sum (s:=set) (fun x _=> (row x).1)
 have h₂:=Finset.sum_le_sum (s:=set) (fun x _=> (row x).2.1)
 have h₃:=Finset.sum_le_sum (s:=set) (fun x _=> (row x).2.2)
 change (∑ x∈set,(-19*ord x (ext u)+11*ord x (ext A.layer.next)+7*odd x)) ≤
   ∑ x∈set,(19*ord x (ext k)+5*ord x (ext A.P)+28*ord x (ext A.discriminant) +
    87*squarePolarAllowance D x-8*orderOneCredit D x-76*alphaThreeCredit D x+7*ord x (ext a)) at h₂
 simp only[Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,osum,xs,asum'] at h₂
 change (∑ x∈set,(-4*ord x (ext u)+2*ord x (ext A.layer.next)+odd x)) ≤
   ∑ x∈set,(4*ord x (ext k)+ord x (ext A.P)+6*ord x (ext A.discriminant) +
    18*squarePolarAllowance D x-orderOneCredit D x-17*alphaThreeCredit D x+ord x (ext a)) at h₃
 simp only[Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,osum,xs,asum'] at h₃
 change (∑ x∈set,(-4*ord x (ext u)+ord x (ext A.layer.next)+odd x)) ≤
   ∑ x∈set,(4*ord x (ext k)+2*ord x (ext A.P)+4*ord x (ext A.discriminant) +
    17*squarePolarAllowance D x-16*alphaThreeCredit D x+ord x (ext a)) at h
 simp only[Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,osum,xs,asum'] at h
 rw[sum_extension311 u (native_shifted_quotient_nonzero s p0 q r q2 r2) set uw,
  sum_extension311 k (native_determinant_nonzero s p q r p2 q2 r2) set kw,
  sum_extension311 A.P (A.P_ne_of_discriminant_ne Cn) set pw,
  sum_extension311 A.discriminant Cn set cw,
  sum_three_credit D cap set tw] at h h₂ h₃
 rw[sum_one_credit D set one] at h₂ h₃
 have hlow:=sum_allowance_le D set
 have un:=native_shifted_quotient_nonzero s p0 q r q2 r2
 rw[spatialDegree_mul (nz _ qn) un,spatialDegree_algebraMap,
  native_nonsquare_q_degree bn q qn q2 width On]
 refine ⟨?_,?_,?_⟩
 ·unfold z at h
  linarith only[h,hlow]
 ·unfold z at h₂
  linarith only[h₂,hlow]
 ·unfold z at h₃
  linarith only[h₃,hlow]
private theorem first_project {t l n0 n1 n3 z a h k e eps phi rho d1 dy dp fo dc:ℤ}
  (hn0:0≤n0) (hn1:0≤n1) (hn3:0≤n3) (hz:0≤z)
  (hzCap:z≤a) (hl:l=n0+n1)
  (h2:19*(1048576+phi)+11*d1+7*z≤19*e+19*k+5*dp+28*dc+87*l-8*n1-76*n3+7*a)
  (h3:4*(1048576+phi)+2*d1+z≤4*e+4*k+dp+6*dc+18*l-n1-17*n3+a)
  (short46:1000*t+1300*(2*n0+n1)≤315865000+1197*n3)
  (ha:a≤t) (hh:h+2≤t) (heps:0≤eps)
  (hk:k+eps+5≤2*t) (hphi:2*phi+eps+3≤2*t)
  (hfdeg:phi=d1+2*dy) (hdy:0≤dy)
  (hP:2*dp≤a+h-d1-1) (hF:2*fo+1≤d1) (hC:4*dc≤d1+2*fo)
  (hR:524288+4*n3≤rho+k+3*l)
  (h10:4*(1048576+phi)+d1+z≤4*e+4*k+2*dp+4*dc+17*l-16*n3+a)
  (hcomp:e≤phi+t-4∨e≤2*phi+2*eps-2)
  (hpol:e≤k∨e≤2*a+4*rho)
  (hsp:2*(a+rho+fo-d1-dy)≤t-2∨4*(a+rho+fo-d1-dy)≤2*(a+t-phi)-eps-7)
  (hfp:2*(dp+rho)≤2*dy+t-4∨4*(dp+rho)≤4*dy+2*(h+t-phi)-eps-7):
  281528*1000000≤1000000*t+2244772*n0+1122289*n1-1101832*n3-109671*z:=by
 -- The two companion bounds suffice. Eliminate the polar degree separately
 -- before combining the two place inequalities.
 rcases hcomp with hc | hc
 ·linarith only[hn0,hn1,hn3,hl,h2,h3,short46,ha,hh,heps,hk,hphi,hfdeg,hdy,hP,hF,hC,hc]
 have ax:e+eps+7+2*a+4*fo≤4*t+2*d1:=by
  rcases hpol with hp | hp
  ·linarith only[hp,hk,ha,hF]
  rcases hsp with hs | hs
  ·linarith only[hp,hs,hfdeg,hphi]
  ·linarith only[hp,hs,hfdeg,ha]
 have ay:e+eps+11+2*d1+4*dp≤4*t+2*a:=by
  rcases hpol with hp | hp
  ·linarith only[hp,hk,hh,hP]
  rcases hfp with hf | hf
  ·linarith only[hp,hf,hfdeg,hphi]
  ·linarith only[hp,hf,hfdeg,hh]
 linarith only[hn0,hn1,hn3,hl,h2,h3,short46,ha,heps,hk,hphi,hfdeg,hdy,hC,ax,ay,hc]
def EFPaid71 (D:KerD45Data):Prop:=
 272034000000≤1000000*((D.W_F:ℤ)-5242874)+1970753*(D.n0:ℤ)+985132*(D.n1:ℤ)-984249*(D.n3:ℤ)-163073*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ)
def QAPaid71 (D:KerD45Data):Prop:=
 280647000000≤1000000*((D.W_F:ℤ)-5242874)+2231880*(D.n0:ℤ)+1115773*(D.n1:ℤ)-1113741*(D.n3:ℤ)-115585*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ)
def FourPaid68 (D:KerD45Data):Prop:=
 284728000000≤1000000*((D.W_F:ℤ)-5242874)+2294668*(D.n0:ℤ)+1147192*(D.n1:ℤ)-
  1103801*(D.n3:ℤ)-96674*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ)
def FourPaid73 (D:KerD45Data):Prop:=
 284048318548≤1000000*((D.W_F:ℤ)-5242874)+2277384*(D.n0:ℤ)+1138549*(D.n1:ℤ)-
  1095446*(D.n3:ℤ)-99008*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ)
def EvenPaid73 (D:KerD45Data):Prop:=
 278163159959≤1000000*((D.W_F:ℤ)-5242874)+2143824*(D.n0:ℤ)+1071734*(D.n1:ℤ)-
  1075335*(D.n3:ℤ)-123822*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ)
def PlusPaid73 (D:KerD45Data):Prop:=
 286971664732≤1000000*((D.W_F:ℤ)-5242874)+2308008*(D.n0:ℤ)+1153875*(D.n1:ℤ)-
  1087569*(D.n3:ℤ)-89769*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ)
def CubicPaid67 (D:KerD45Data):Prop:=
 2388*((D.n0:ℤ)+(D.n1:ℤ))+2796*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ)≤620832000 ∧
 281316000000≤1000000*((D.W_F:ℤ)-5242874)+2221727*(D.n0:ℤ)+1110712*(D.n1:ℤ)-
  1106960*(D.n3:ℤ)-110208*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ)
def Line60 (D:KerD45Data):Prop:=
 291642*1000000≤1000000*((D.W_F:ℤ)-5242874)+2377302*(D.n0:ℤ)+1188543*(D.n1:ℤ)-
  1089606*(D.n3:ℤ)-77161*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ)
theorem first_objective6430 {D:KerD45Data} {s:KerD45Syzygy D}
  {p q:K[X]} {R T:E} (A:NativeAlphaData s p q R T)
  (p0:s.P0≠0) (qn:q≠0) (r:K[X])
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (Tn:T≠0) (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (gateI:1000*((D.W_F:ℤ)-5242874)+1360*((D.n0+D.n1:ℕ):ℤ)<330350001+1053*(D.n3:ℤ))
  (short46:1000*((D.W_F:ℤ)-5242874)+1300*(2*(D.n0:ℤ)+(D.n1:ℤ))≤315865000+1197*(D.n3:ℤ))
  (cn:A.discriminant≠0) (cap: ∀ i,D.k i≤3)
  (primitive: ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<520856)
  (On:rationalOdd (nativeBetaCoefficient D)≠0):
  281528*1000000≤1000000*((D.W_F:ℤ)-5242874)+2244772*(D.n0:ℤ)+1122289*(D.n1:ℤ)-
   1101832*(D.n3:ℤ)-109671*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ):=by
 let t:ℤ:=(D.W_F:ℤ)-5242874
 let l:ℤ:=(D.n0+D.n1:ℕ)
 let a:ℤ:=(D.gj 2).natDegree
 let h:ℤ:=((D.gj 1).natDegree:ℤ)-2097152
 let Kd:=nativeDeterminantValue p q r
 let k:=spatialDegree Kd
 let E₀:=planeMap q*nativeShiftedQuotient s q r
 let e:=spatialDegree E₀
 let ε:=max 0 (spatialDegree (planeValue s)-wY)
 let φ:=spatialDegree (rationalOdd (nativeBetaCoefficient D))
 let ρ:=spatialDegree R
 let d₁:=spatialDegree A.layer.next
 let dy:ℤ:=A.layer.den.natDegree
 let dp:=spatialDegree A.P
 let fo:=spatialDegree (rationalOdd A.layer.next)
 let dc:=spatialDegree A.discriminant
 have bn:D.gj 1≠0:=fun z=> p0 (native_P0_zero_of_middle_zero s z)
 have qdeg:=native_nonsquare_q_degree bn q qn q2 width On
 have uN:=native_shifted_quotient_nonzero s p0 q r q2 r2
 have kN:Kd≠0:=native_determinant_nonzero s p q r p2 q2 r2
 have EN:E₀≠0:=mul_ne_zero (nz _ qn) uN
 have phiCap:2*φ+ε+3≤2*t:=by
  have u:=native_wronskian_cap_with_excess s 2 1 q qn q2
  change 2*(q.natDegree:ℤ)+ε≤2*(D.W_F:ℤ)+1-2*(2:ℤ)*wY-2*(1:ℤ)*wY-2*wY at u
  change (q.natDegree:ℤ)=1048576+φ at qdeg
  have w:(wY:ℤ)=1048575:=by decide
  unfold t;omega
 have kcap:k+ε+5≤2*t:=by
  have h:=native_wronskian_quotient_cap s kN p2 q2 r2
  change k+ε+5≤2*((D.W_F:ℤ)+1-5242875) at h
  unfold t;omega
 have fdeg:φ=d₁+2*dy:=by
  have eq:=congrArg spatialDegree A.layer.odd_eq
  have dn:=nz _ A.layer.den_ne
  rw[spatialDegree_mul A.layer.next_ne (pow_ne_zero _ dn),spatialDegree_pow dn,spatialDegree_algebraMap] at eq
  exact eq
 have aCap:a≤t:=by
  have e:=D.natDegree_gj_le 2
  change (D.gj 2).natDegree≤D.W_F+1-5242875 at e
  have w0:5242874≤D.W_F:=by have h:=D.hWF_lo;change 5242875≤D.W_F+1 at h;omega
  unfold a t;omega
 have hCap:h+2≤t:=by
  have e:=D.natDegree_gj_le 1
  change (D.gj 1).natDegree≤D.W_F+1-3145725 at e
  have w0:5242874≤D.W_F:=by have h:=D.hWF_lo;change 5242875≤D.W_F+1 at h;omega
  unfold h t;omega
 have ⟨Rn,Rlo⟩:=native_R_degree_lower_no_a_three s p0 bn p q r qn p2 q2 r2 R T Tn norm cap gateI
 obtain ⟨fin10,fin2,fin3⟩:=first_finite6430 A p0 bn qn r p2 q2 r2 Rn Tn norm cn cap primitive width On
 have Pcap:2*dp≤a+h-d₁-1:=by
  have hh:=A.first_cross_degree bn (A.P_ne_of_discriminant_ne cn)
  change 2*dp≤((D.gj 2).natDegree:ℤ)+((D.gj 1).natDegree:ℤ)-2097152-d₁-1 at hh
  unfold a h;linarith only[hh]
 have Fcap:2*fo+1≤d₁:=rationalOdd_spatial_cap _ A.nextOdd_ne
 have Ccap:4*dc≤d₁+2*fo:=A.discriminant_degree_cap cn
 have companion:e≤φ+t-4∨e≤2*φ+2*ε-2:=by
  have rcap:=native_r_wronskian_degree_cap s r r2
  exact native_shifted_degree_max s q r qn uN qdeg rcap
 let bPol:=planeMap (C (Ndom.coeff 1))*(planeMap (D.gj 2))^2*R^4
 have cnPol:=nz _ (C_ne_zero.mpr locator_structure.2.1)
 have anPol:=nz _ D.g2_ne_zero
 have relPol:E₀=Kd+bPol:=native_shifted_main_polar_relation s p q r p2 q2 r2 R T norm
 have bdegPol:spatialDegree bPol=2*a+4*ρ:=by
  unfold bPol
  rw[spatialDegree_mul (mul_ne_zero cnPol (pow_ne_zero _ anPol)) (pow_ne_zero _ Rn),
   spatialDegree_mul cnPol (pow_ne_zero _ anPol),spatialDegree_pow anPol,spatialDegree_pow Rn,
   spatialDegree_algebraMap,spatialDegree_algebraMap,natDegree_C]
  push_cast;simp only[a,ρ,zero_add]
 have polar:e≤k∨e≤2*a+4*ρ:=by
  have hd:=spatialDegree_add_le (relPol ▸ EN)
  rw[← relPol,bdegPol] at hd
  exact le_max_iff.mp hd
 have plane:2*(dp+ρ)≤2*dy+t-4∨4*(dp+ρ)≤4*dy+2*(h+t-φ)-ε-7:=
  A.first_plane_degree_cap bn qn (A.P_ne_of_discriminant_ne cn) Rn p2 q2 width On
 have zCap:((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ)≤a:=by
  obtain ⟨g,gn,_,fact⟩:=B6407ExteriorHasse.denominator_factor (D.gj 2) D.g2_ne_zero
  have hdn:B6407ScaledShearPullback.denominator (D.gj 2)≠0:=
   fun h=> D.g2_ne_zero (by simpa [h] using fact.symm)
  have hd:=congrArg Polynomial.natDegree fact
  rw[Polynomial.natDegree_mul gn hdn] at hd
  unfold a
  omega
 have row:=first_project (t:=t) (z:=((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ)) (l:=l) (dy:=dy) (n0:=D.n0) (n1:=D.n1) (n3:=D.n3) (by positivity) (by positivity) (by positivity) (by positivity)
  zCap (by simp[l]) fin2 fin3 short46 aCap hCap (le_max_left 0 _) kcap phiCap fdeg (by unfold dy;positivity)
  Pcap Fcap Ccap Rlo fin10 companion polar (A.second_plane_degree_cap bn qn Rn p2 q2 width) plane
 exact row
end NativeGlobal311
end ProximityPrize.SubmissionBinaryLower.FirstDiscriminant6430
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open Polynomial B6407Table4Common B6407Table4Common.KerD45Data B6407ExteriorNative
open B6407TerminalResultant B6401Params
open B6407NativeLabelAssembly B6402HardFactor
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxRecDepth 5400
set_option maxHeartbeats 1950000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation (priority := high) "X" => Polynomial.X
private theorem plane_agreement_count {D:KerD45Data} (S:KerD45Syzygy D) (n d:K[X])
  (dn:d≠0) (rep:planeValue S=planeMap n/planeMap d):
  (D.Az.card:ℤ)≤(d.natDegree:ℤ)+1048575+max 0 (spatialDegree (planeValue S)-1048575)+
   ((D.a0+D.a1:ℕ):ℤ)+(nativeHighMiss D n d).card:=by
 let diff:=d*D.P+n
 let low:=(Finset.univ:Finset I)\nativeHighSites D
 let highFits:=D.Az\low
 let good:=highFits\nativeHighMiss D n d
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
  have δn:δ≠0:=fun e=> S.hp ((comp_X_sq_eq_zero_iff _).mp e)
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
  have high:i∈nativeHighSites D:=by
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
 have rootCount:=sum_ord_le_natDegree_of_dvd good BinaryIRSProfile.domain BinaryIRSProfile.domain.injective
  diff df (fun _=> 1) roots
 simp only[Finset.sum_const,Nat.nsmul_eq_mul,mul_one] at rootCount
 have lowFits:(D.Az ∩ low).card≤D.a0+D.a1:=by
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
   unfold KerD45Data.a0
   congr 1
  have card₁:(D.Az.filter fun i=> D.k i=1).card=D.a1:=by
   unfold KerD45Data.a1
   congr 1
  rw[← card₀,← card₁]
  exact (Finset.card_le_card sub).trans (Finset.card_union_le
   (D.Az.filter fun i=> D.k i=0) (D.Az.filter fun i=> D.k i=1))
 have count₁:highFits.card+(D.Az ∩ low).card=D.Az.card:=
  Finset.card_sdiff_add_card_inter D.Az low
 have count₂:highFits.card≤ good.card+(nativeHighMiss D n d).card:=Finset.card_le_card_sdiff_add_card
 have vD:(n.natDegree:ℤ)≤(d.natDegree:ℤ)+1048575+max 0 (spatialDegree (planeValue S)-1048575):=by
  by_cases nn:n=0
  ·rw[nn,natDegree_zero];omega
  have g:=congrArg spatialDegree rep
  rw[spatialDegree_div (nz _ nn) (nz _ dn),spatialDegree_algebraMap,spatialDegree_algebraMap] at g
  omega
 have p:=(natDegree_add_le (d*D.P) n)
 have e:=natDegree_mul_le (p:=d) (q:=D.P)
 have cap:=D.hPdeg
 change D.P.natDegree≤1048575 at cap
 change diff.natDegree≤ max (d*D.P).natDegree n.natDegree at p
 omega
theorem native_zero_P0_nonflat_ratio_impossible {D:KerD45Data} (S:KerD45Syzygy D)
  (p0:S.P0=0) (bn:D.gj 1≠0) (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<520856)
  (gap:B6401FactorBound.G_val D.W_F D.k D.Az<80501) (few:D.Az.card≤1483004)
  (p q r:K[X]) (qn:q≠0) (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (ratioRoot:E) (ratio:ratioRoot^2=planeMap q/rationalOdd (nativeBetaCoefficient D))
  (nonflat:rationalDerivative ratioRoot≠0) (small: ∀ i,D.k i≤3):False:=by
 have On:rationalOdd (nativeBetaCoefficient D)≠0:=by
  intro z
  rw[z,div_zero] at ratio
  have h:=sq_eq_zero_iff.mp ratio
  apply nonflat
  rw[h]
  exact (rational_derivative_eq_zero_iff_square _).mpr ⟨0,by simp⟩
 have width74:D.W_F+1-5*wY+2*(D.n0+D.n1)<520856:=by omega
 obtain ⟨data⟩:=native_nonflat_ratio_data S p0 bn width74 q r qn q2 r2 On ratioRoot ratio nonflat
 obtain ⟨n,d,dn,cop,rep⟩:=common_fraction_representation (planeValue S)
 have nz (P:K[X]) (pn:P≠0):planeMap P≠0:=fun z=> pn
  ((IsFractionRing.injective K[X] E) (by simpa using z))
 have mn:Ndom≠0:=fun z=> by have h:=locator_degree;rw[z,natDegree_zero] at h;omega
 have centre:=native_zero_P0_centre S p0 (planeMap q) (planeMap r) (planeMap Ndom) (nz _ mn)
  (by rw[←map_pow,q2]) (by rw[←map_pow,r2])
 have cost:=native_nonflat_plane_cost S q data bn qn p r n d dn cop rep p2 q2 r2 centre small
 have count:=plane_agreement_count S n d dn rep
 have fit:=D.hAz_card
 change 1477060≤ D.Az.card at fit
 have lo:=D.hWF_lo
 change 5242875≤ D.W_F+1 at lo
 change D.W_F+1-5242875+2*(D.n0+D.n1)<520856 at width
 rw[gap_native] at gap
 have sum:=D.a_sum_eq_card
 obtain ⟨a0,a1,_,a3⟩:=D.a_le_n
 omega
theorem native_zero_P0_square_or_flat_beta {D:KerD45Data} (S:KerD45Syzygy D)
  (p0:S.P0=0) (bn:D.gj 1≠0)
  (high:FourthForm47 D)
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<520856)
  (gap:B6401FactorBound.G_val D.W_F D.k D.Az<80501) (few:D.Az.card≤1483004)
  (p q r:K[X]) (qn:q≠0) (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (small: ∀ i,D.k i≤3):(∃ u:E,nativeBetaCoefficient D=u^2)∨Nonempty (NativeFlatBetaData S p q r):=by
 have width74:D.W_F+1-5*wY+2*(D.n0+D.n1)<520856:=by omega
 rcases native_zero_P0_beta_trichotomy S p0 bn high width74 p q r p2 q2 r2 with sq|⟨L,eq,nf⟩|data
 ·exact Or.inl sq
 ·exact (native_zero_P0_nonflat_ratio_impossible S p0 bn width gap few p q r qn p2 q2 r2 L eq nf small).elim
 ·exact Or.inr data
theorem low_representative_square_or_flat_beta {u₀ u₁:I→ K} {seedPower:ℕ} {f:Model u₀ u₁ seedPower}
  {z:K} {P:K[X]} {Az:Finset I} (native:NativeAt f z P Az)
  (low:LowRepresentative native) (geometry:B6407SmallGateOrdinary.Geometry f)
  (plane6410:f.WF-5242874+2*(B6407GateOrdinary.count f.k 0+B6407GateOrdinary.count f.k 1)<520856)
  (gap:B6401FactorBound.G_val f.WF f.k Az<80501) (window:ResidualWindow f)
  (gap49:428600≤f.WF-5242874+4*B6407GateOrdinary.count f.k 0+2*B6407GateOrdinary.count f.k 1 →
   B6401FactorBound.G_val f.WF f.k Az+((Az.card-1477060:ℕ):ℤ)<((if 540000≤f.WF-5242874+4*B6407GateOrdinary.count f.k 0+2*B6407GateOrdinary.count f.k 1 then (41000-((min 8300 (3*((f.WF-5242874+4*B6407GateOrdinary.count f.k 0+2*B6407GateOrdinary.count f.k 1)-540000)/10):ℕ):ℤ)-(B6407GateOrdinary.count f.k 3:ℤ)/204) else (54600-(B6407GateOrdinary.count f.k 3:ℤ)/40-((min 16800 (((f.WF-5242874+4*B6407GateOrdinary.count f.k 0+2*B6407GateOrdinary.count f.k 1)-428600)/5):ℕ):ℤ)))-(B6407GateOrdinary.count f.k 3:ℤ)/3))
  (S:KerD45Syzygy native.D) (p0:S.P0=0) (bn:native.D.gj 1≠0)
  (cross:B6407NativePlace.ShortCross64 native.D):
  let D:=native.D
  ∃ p q r:K[X],q≠0∧p^2=(D.gj 2*D.gj 0).derivative ∧
   q^2=(D.gj 2*D.gj 1).derivative∧r^2=(D.gj 1*D.gj 0).derivative ∧
   ((∃ u:E,nativeBetaCoefficient D=u^2)∨Nonempty (NativeFlatBetaData S p q r)):=by
 obtain ⟨high,width74⟩:=native_representative_beta_gates native ⟨low.gapLo,low.degreeHi,low.orderCap⟩ geometry
 specialize high cross
 have width:native.D.W_F+1-5*wY+2*(native.D.n0+native.D.n1)<520856:=by
  have tight:=geometry.plane6408
  have cap (i:I):f.k i≤3:=native.orders ▸ low.orderCap i
  have hs:=B6407GateOrdinary.same_counts native cap
  rw[native.weight,hs.1,hs.2.1]
  norm_num[wY]
  omega
 have gapD:B6401FactorBound.G_val native.D.W_F native.D.k native.D.Az<80501:=by
  rw[native.weight,native.orders,native.fitSet]
  exact gap
 obtain ⟨p,q,r,qn,p2,q2,r2⟩:=native_wronskian_square_roots bn width74
 exact ⟨p,q,r,qn,p2,q2,r2,native_zero_P0_square_or_flat_beta S p0 bn high width gapD low.shell p q r qn p2 q2 r2 low.orderCap⟩
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1R B6430Wall1Cuts BetaKernel.Table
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
variable {D:KerD45Data} {s:KerD45Syzygy D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
set_option maxHeartbeats 1950000
theorem stationary60 [ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430.ExpenseProof69] (input:NativeInputs A r) (zero:A.secondPhi B=0) (nb:¬T60.Bypass69 A B r)
  (e8gate:eighthGuard64 (terminalCoordinates A B r) ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ))
  (gate:StableGuard63 (terminalCoordinates A B r)
    ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ))
  (base:Core48 (terminalCoordinates A B r)
    ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ)):
  FitsBare69 (terminalCoordinates A B r) ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ) ∧
  (Fits60 (terminalCoordinates A B r) ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ) ∨ T60.FastRoute73 A B r):=by
 have no:¬terminalPrices (terminalCoordinates A B r)
   ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ):=by
  rintro (t|t|t)
  ·exact (not_le.mpr base.op3) t
  ·exact (not_le.mpr base.op2) t
  exact (not_le.mpr base.op1) t
 have hs:1000*((D.W_F:ℤ)-5242874)+1300*(2*(D.n0:ℤ)+(D.n1:ℤ))≤315865000+1197*(D.n3:ℤ):=by
  have h:=base.short39
  simp only[terminalCoordinates] at h
  apply (Int.cast_le (R:=ℚ)).mp
  push_cast at h ⊢
  exact h
 have ht:1000*((D.W_F:ℤ)-5242874)+1317*((D.n0:ℤ)+(D.n1:ℤ))≤319150000+1145*(D.n3:ℤ):=by
  have h:=base.tight42
  simp only[terminalCoordinates] at h
  apply (Int.cast_le (R:=ℚ)).mp
  push_cast at h ⊢
  exact h
 have free (d:A.TerminalData B r):TSupport51 d 1 1 1:=by
  intro x m kind site pr
  left
  simp[planeMap]
 obtain ⟨_,proof⟩:=(terminal_move_reduction47 1 1 1 one_ne_zero one_ne_zero one_ne_zero
  free input zero nb hs ht gate e8gate).resolve_left no
 rcases proof with proof|route
 ·simp only[natDegree_one,Nat.cast_zero,B6407NativePlace.poleBoost72,Nat.zero_sub,mul_zero] at proof
  have fit:=stationaryCases60 base gate proof
  exact ⟨fit.toBare69,.inl fit⟩
 have ws:=route.2.2 1 1 1 one_ne_zero one_ne_zero one_ne_zero free
 dsimp only at ws
 simp only[natDegree_one,Nat.cast_zero,B6407NativePlace.poleBoost72,Nat.zero_sub,mul_zero] at ws
 exact ⟨caseF128Sp73 (P:=128) (by decide) (by unfold B6430Wall1R.Point39.Levels53;decide) gate base.plain53 route.1 route.2.1 rfl ws,.inr route⟩

theorem stationaryBypass69 [ProximityPrize.SubmissionBinaryLower.T60.MoveProof69] (hp:T60.Bypass69 A B r)
  (gate:StableGuard63 (terminalCoordinates A B r)
    ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ))
  (base:BareCore69 (terminalCoordinates A B r)
    ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ)):
  FitsBare69 (terminalCoordinates A B r) ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ):=by
 have free (d:A.TerminalData B r):TSupport51 d 1 1 1:=by
  intro x m kind site pr
  left
  simp[planeMap]
 have pay:=hp 1 1 1 one_ne_zero one_ne_zero one_ne_zero free
 simp only[natDegree_one,Nat.cast_zero] at pay
 exact T60.MoveProof69.fit base gate pay
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
section
/- Case split adapted from the native positive-band and beta assemblies.
  The payer is selected separately for each determinant and discriminant branch. -/
namespace ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY Ndom)
open B6401ContactKerD B6401QuotInterp B6402HardFactor B6402MixedDegree B6407Table4Common
open B6401FactorBound (G_val)
open B6407GateOrdinary (count)
open B6407ExteriorNative B6407GradedShear B6407ScaledShearPullback
open B6407SmallGateOrdinary B6407NativePlace B6407TerminalResultant
open scoped Classical BigOperators
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
set_option maxHeartbeats 1950000
set_option maxRecDepth 12400
def PureSquarePricing:Prop:=
 ∀ {u₀ u₁:I→ K} {q:ℕ},q=1∨q=2 → ∀ f:Model u₀ u₁ q,
  ResidualWindow f→Geometry f→DerivativeGate f →
  (f.WF-5242874+2*(count f.k 0+count f.k 1)≤520855) →
  ∀ (S:Finset K) (P:K→ K[X]) (Az:K→ Finset I),
   (∀ z∈S,Nonempty (NativeAt f z (P z) (Az z))) →
   (∀ z∈S,G_val f.WF f.k (Az z)<80501) →
   ∀ z∈S,∀ d:NativeAt f z (P z) (Az z),LowRepresentative d →
    ∀ s:KerD45Syzygy d.D,s.P0=0→d.D.gj 1≠0 →
     rationalDerivative (nativeBetaCoefficient d.D)=0 → ShortCross64 d.D →
     ∀ den:K[X][X],IsReduced ((f.F.coeff 1).coeff 4) den →
     (denominator (d.D.gj 2)).natDegree=den.natDegree →
     FamilyPayment u₀ u₁ q S P Az (coreBudget6430 q)
open B6407NativePlace.Fourth47 B6407ExteriorHasse B6407HasseEliminant B6407P0Profile
open B6407Table4Common.KerD45Syzygy
private theorem fourth_ab_arith (wf n m z v:ℕ)
  (part:n+m+z+v=2097152)
  (old: ¬7*wf+2097152+8<8*(z+2*v)+3*v+23*1048575):
  2097163+11*v≤7*(wf+1-5*1048575)+8*(n+m):=by omega
private theorem fourth_ab_low {D:KerD45Data} {s:KerD45Syzygy D} (ng: ¬ FourthGate47 s):
  ¬7*D.W_F+2097152+8<8*(D.n2+2*D.n3)+3*D.n3+23*wY:=by
 intro num
 exact ng (order46_profile s (native_hasse_budget_of_profile s num))
private theorem fourth_ab_bound47 {D:KerD45Data} {s:KerD45Syzygy D} (ng: ¬ FourthGate47 s):
  2097163+11*D.n3≤7*cost D+8*(D.n0+D.n1):=
 fourth_ab_arith _ _ _ _ _ D.n_sum_eq_N (fourth_ab_low ng)
private theorem fourth_ab_make47 {D:KerD45Data} (cross:ShortCross64 D) {s:KerD45Syzygy D}
  (p0:s.P0≠0) (mid:D.gj 1≠0) (ng: ¬ FourthGate47 s)
  (wronskians:D.gj 1≠0 → ∃ p qWr r:K[X],qWr≠0 ∧
    p^2=(D.gj 2*D.gj 0).derivative∧qWr^2=(D.gj 2*D.gj 1).derivative ∧
    r^2=(D.gj 1*D.gj 0).derivative)
  (obj: ¬ CrossObjective6430 D) (sm:(tags47 D).card≤272093)
  (sh:1000*cost D+1300*(2*D.n0+D.n1)≤315865000+1197*D.n3)
  (sh41b:1000*cost D+1278*(2*D.n0+D.n1)≤315050000+1210*D.n3)
  (wr72:1000*cost D+1275*(2*D.n0+D.n1)≤315140000+1200*D.n3)
  (sh63:1000*cost D+1266*(2*D.n0+D.n1)≤315435000+1186*D.n3):AbProto48 s:=by
 obtain ⟨κ,kd,mh⟩:=locator_operator_coefficient
 obtain ⟨p,Q,r,qn,p2,q2,r2⟩:=wronskians mid
 obtain ⟨twin⟩:=twin47 cross s p Q r κ p0 p2 q2 r2 mid qn (by omega) (by omega) (by omega) mh kd
  (fun h=> ng ⟨κ,kd,mh,h⟩)
 exact ⟨twin,obj,fourth_ab_bound47 ng,sh,mid,sh41b⟩
private theorem formOrAb47 {u₀ u₁:I→ K} {q:ℕ} {f:Model u₀ u₁ q}
  {z:K} {P:K[X]} {Az:Finset I}
  (window:ResidualWindow f) (gates:Geometry f)
  (d:NativeAt f z P Az) (low:LowRepresentative d) (s:KerD45Syzygy d.D)
  (wronskians:d.D.gj 1≠0 → ∃ p qWr r:K[X],qWr≠0 ∧
    p^2=(d.D.gj 2*d.D.gj 0).derivative∧qWr^2=(d.D.gj 2*d.D.gj 1).derivative ∧
    r^2=(d.D.gj 1*d.D.gj 0).derivative)
  (obj: ¬ CrossObjective6430 d.D) (cross:ShortCross64 d.D):
  FourthGate47 s∨AbProto48 s:=by
 rcases gates.fourth d low.orderCap cross s with gate|⟨p0,_,mid,ng⟩
 ·exact Or.inl gate
 ·right
  have cap (i:I):f.k i≤3:=d.orders ▸ low.orderCap i
  have hs:=B6407GateOrdinary.same_counts d cap
  have sh:1000*cost d.D+1300*(2*d.D.n0+d.D.n1)≤315865000+1197*d.D.n3:=by
   rw[cost,d.weight,hs.1,hs.2.1,hs.2.2.2]
   norm_num[wY]
   have sh:=gates.short39
   clear * - sh
   omega
  have sh41b:1000*cost d.D+1278*(2*d.D.n0+d.D.n1)≤315050000+1210*d.D.n3:=by
   rw[cost,d.weight,hs.1,hs.2.1,hs.2.2.2]
   norm_num[wY]
   have sh:=gates.short41b
   clear * - sh
   omega
  have wr72:1000*cost d.D+1275*(2*d.D.n0+d.D.n1)≤315140000+1200*d.D.n3:=by
   rw[cost,d.weight,hs.1,hs.2.1,hs.2.2.2]
   norm_num[wY]
   have sh:=gates.wr72
   clear * - sh
   omega
  have sh63:1000*cost d.D+1266*(2*d.D.n0+d.D.n1)≤315435000+1186*d.D.n3:=by
   rw[cost,d.weight,hs.1,hs.2.1,hs.2.2.2]
   norm_num[wY]
   have sh:=gates.short63
   clear * - sh
   omega
  exact fourth_ab_make47 cross p0 mid ng wronskians obj (tags_small d low.orderCap window.charge) sh sh41b wr72 sh63
open B6407GateOrdinary B6407MixedTotal B6407SmallGateOrdinary B6407H16Total B6407HomogeneousShear in
private theorem payment_of_untame47 {u₀ u₁:I→ K} {q:ℕ} {f:Model u₀ u₁ q}
  {S:Finset K} {P:K→ K[X]} {Az:K→ Finset I} {z:K} (hq:q=1∨q=2) (window:ResidualWindow f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)≤520855)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)≤319150000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<80501)
  (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (stable:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (untame: ¬Tame47 d.D):
  FamilyPayment u₀ u₁ q S P Az (coreBudget6430 q):=by
 have ev:=window_charge6430 window
 have cap (i:I):f.k i≤3:=d.orders ▸ low.orderCap i
 have counts:=same_counts d cap
 have w:=(factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)≤ f.WF at w
 have upper:=window.weightCap
 have threeCount:(three f).card=count f.k 3:=rfl
 have wl:=window.lower
 unfold Tame47 at untame
 rw[d.weight,counts.1,counts.2.1,counts.2.2.2,stable,←exceptional_eq_native d] at untame
 have row:292812*1000000≤1000000*((f.WF:ℤ)-5242874)+2416768*(count f.k 0:ℤ)+1208279*(count f.k 1:ℤ)
   -1107703*(count f.k 3:ℤ)-74453*(den.natDegree:ℤ)+33295*(exceptionalCount f:ℤ):=by omega
 rcases freshSplit64 hq window plane tight42 native gap cap den red with paid|saved
 ·exact paid
 have pass:=B6447Tail.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) saved row
 obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
  B6447Tail.payment_of_affine_H41 hq f window cap upper (by omega) den red S P Az native gap pass
 refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans ?_⟩
 unfold coreBudget6430 escapeReserve denominatorReserve
 omega
open B6407GateOrdinary B6407MixedTotal B6407SmallGateOrdinary B6407H16Total B6407HomogeneousShear in
private theorem payment_of_first60 {u₀ u₁:I→ K} {q:ℕ} {f:Model u₀ u₁ q}
  {S:Finset K} {P:K→ K[X]} {Az:K→ Finset I} {z:K} (hq:q=1∨q=2) (window:ResidualWindow f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)≤520855)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)≤319150000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<80501)
  (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (stable:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (row:FirstDiscriminant6430.Line60 d.D):
  FamilyPayment u₀ u₁ q S P Az (coreBudget6430 q):=by
 have ev:=window_charge6430 window
 have cap (i:I):f.k i≤3:=d.orders ▸ low.orderCap i
 have counts:=same_counts d cap
 have w:=(factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)≤ f.WF at w
 have upper:=window.weightCap
 have threeCount:(three f).card=count f.k 3:=rfl
 have wl:=window.lower
 unfold FirstDiscriminant6430.Line60 at row
 rw[d.weight,counts.1,counts.2.1,counts.2.2.2,stable] at row
 rcases freshSplit64 hq window plane tight42 native gap cap den red with paid|saved
 ·exact paid
 have pass:=FirstPlan60.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) saved row
 obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
  FirstPlan60.payment_of_affine_H41 hq f window cap upper (by omega) den red S P Az native gap pass
 refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans ?_⟩
 unfold coreBudget6430 escapeReserve denominatorReserve
 omega
open B6407GateOrdinary B6407MixedTotal B6407SmallGateOrdinary B6407H16Total B6407HomogeneousShear in
private theorem payment_of_eft71 {u₀ u₁:I→ K} {q:ℕ} {f:Model u₀ u₁ q}
  {S:Finset K} {P:K→ K[X]} {Az:K→ Finset I} {z:K} (hq:q=1∨q=2) (window:ResidualWindow f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)≤520855)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)≤319150000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<80501)
  (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (stable:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (row:FirstDiscriminant6430.EFPaid71 d.D):
  FamilyPayment u₀ u₁ q S P Az (coreBudget6430 q):=by
 have ev:=window_charge6430 window
 have cap (i:I):f.k i≤3:=d.orders ▸ low.orderCap i
 have counts:=same_counts d cap
 have w:=(factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)≤ f.WF at w
 have upper:=window.weightCap
 have threeCount:(three f).card=count f.k 3:=rfl
 have wl:=window.lower
 unfold FirstDiscriminant6430.EFPaid71 at row
 rw[d.weight,counts.1,counts.2.1,counts.2.2.2,stable] at row
 have en:=Int.natCast_nonneg (exceptionalCount f)
 have pass:=B71EF.cross_pass q hq ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1)
   (count f.k 3) (exceptionalCount f) den.natDegree
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) en (Int.natCast_nonneg _)
   (by clear * - plane wl;omega) (by clear * - ev threeCount;omega)
   (by clear * - tight42 wl;omega) (by clear * - upper;omega) (by clear * - w;omega)
   row
 obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
  B71EF.payment_of_affine_H41 hq f window cap upper (by omega) den red S P Az native gap pass
 refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans ?_⟩
 unfold coreBudget6430 escapeReserve denominatorReserve
 omega
open B6407GateOrdinary B6407MixedTotal B6407SmallGateOrdinary B6407H16Total B6407HomogeneousShear in
private theorem payment_of_qat71 {u₀ u₁:I→ K} {q:ℕ} {f:Model u₀ u₁ q}
  {S:Finset K} {P:K→ K[X]} {Az:K→ Finset I} {z:K} (hq:q=1∨q=2) (window:ResidualWindow f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)≤520855)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)≤319150000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<80501)
  (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (stable:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (row:FirstDiscriminant6430.QAPaid71 d.D):
  FamilyPayment u₀ u₁ q S P Az (coreBudget6430 q):=by
 have ev:=window_charge6430 window
 have cap (i:I):f.k i≤3:=d.orders ▸ low.orderCap i
 have counts:=same_counts d cap
 have w:=(factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)≤ f.WF at w
 have upper:=window.weightCap
 have threeCount:(three f).card=count f.k 3:=rfl
 have wl:=window.lower
 unfold FirstDiscriminant6430.QAPaid71 at row
 rw[d.weight,counts.1,counts.2.1,counts.2.2.2,stable] at row
 have en:=Int.natCast_nonneg (exceptionalCount f)
 have pass:=B71QA.cross_pass q hq ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1)
   (count f.k 3) (exceptionalCount f) den.natDegree
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) en (Int.natCast_nonneg _)
   (by clear * - plane wl;omega) (by clear * - ev threeCount;omega)
   (by clear * - tight42 wl;omega) (by clear * - upper;omega) (by clear * - w;omega)
   row
 obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
  B71QA.payment_of_affine_H41 hq f window cap upper (by omega) den red S P Az native gap pass
 refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans ?_⟩
 unfold coreBudget6430 escapeReserve denominatorReserve
 omega
open B6407GateOrdinary B6407MixedTotal B6407SmallGateOrdinary B6407H16Total B6407HomogeneousShear in
private theorem payment_of_four68 {u₀ u₁:I→ K} {q:ℕ} {f:Model u₀ u₁ q}
  {S:Finset K} {P:K→ K[X]} {Az:K→ Finset I} {z:K} (hq:q=1∨q=2) (window:ResidualWindow f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)≤520855)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)≤319150000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<80501)
  (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (stable:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (row:FirstDiscriminant6430.FourPaid68 d.D):
  FamilyPayment u₀ u₁ q S P Az (coreBudget6430 q):=by
 have ev:=window_charge6430 window
 have cap (i:I):f.k i≤3:=d.orders ▸ low.orderCap i
 have counts:=same_counts d cap
 have w:=(factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)≤ f.WF at w
 have upper:=window.weightCap
 have threeCount:(three f).card=count f.k 3:=rfl
 have wl:=window.lower
 unfold FirstDiscriminant6430.FourPaid68 at row
 rw[d.weight,counts.1,counts.2.1,counts.2.2.2,stable] at row
 have en:=Int.natCast_nonneg (exceptionalCount f)
 have pass:=B68CrossFour.cross_pass q hq ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1)
   (count f.k 3) (exceptionalCount f) den.natDegree
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) en (Int.natCast_nonneg _)
   (by clear * - plane wl;omega) (by clear * - ev threeCount;omega)
   (by clear * - tight42 wl;omega) (by clear * - upper;omega) (by clear * - w;omega)
   row
 obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
  B68CrossFour.payment_of_affine_H41 hq f window cap upper (by omega) den red S P Az native gap pass
 refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans ?_⟩
 unfold coreBudget6430 escapeReserve denominatorReserve
 omega
open B6407GateOrdinary B6407MixedTotal B6407SmallGateOrdinary B6407H16Total B6407HomogeneousShear in
open B6407GateOrdinary B6407MixedTotal B6407SmallGateOrdinary B6407H16Total B6407HomogeneousShear in
private theorem payment_of_four73 {u₀ u₁:I→ K} {q:ℕ} {f:Model u₀ u₁ q}
  {S:Finset K} {P:K→ K[X]} {Az:K→ Finset I} {z:K} (hq:q=1∨q=2) (window:ResidualWindow f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)≤520855)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)≤319150000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<80501)
  (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (stable:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (row:FirstDiscriminant6430.FourPaid73 d.D):
  FamilyPayment u₀ u₁ q S P Az (coreBudget6430 q):=by
 have ev:=window_charge6430 window
 have cap (i:I):f.k i≤3:=d.orders ▸ low.orderCap i
 have counts:=same_counts d cap
 have w:=(factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)≤ f.WF at w
 have upper:=window.weightCap
 have threeCount:(three f).card=count f.k 3:=rfl
 have wl:=window.lower
 unfold FirstDiscriminant6430.FourPaid73 at row
 rw[d.weight,counts.1,counts.2.1,counts.2.2.2,stable] at row
 have en:=Int.natCast_nonneg (exceptionalCount f)
 have pass:=B73CrossFour.cross_pass q hq ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1)
   (count f.k 3) (exceptionalCount f) den.natDegree
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) en (Int.natCast_nonneg _)
   (by clear * - plane wl;omega) (by clear * - ev threeCount;omega)
   (by clear * - tight42 wl;omega) (by clear * - upper;omega) (by clear * - w;omega)
   row
 obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
  B73CrossFour.payment_of_affine_H41 hq f window cap upper (by omega) den red S P Az native gap pass
 refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans ?_⟩
 unfold coreBudget6430 escapeReserve denominatorReserve
 omega
open B6407GateOrdinary B6407MixedTotal B6407SmallGateOrdinary B6407H16Total B6407HomogeneousShear in
private theorem payment_of_even73 {u₀ u₁:I→ K} {q:ℕ} {f:Model u₀ u₁ q}
  {S:Finset K} {P:K→ K[X]} {Az:K→ Finset I} {z:K} (hq:q=1∨q=2) (window:ResidualWindow f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)≤520855)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)≤319150000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<80501)
  (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (stable:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (row:FirstDiscriminant6430.EvenPaid73 d.D):
  FamilyPayment u₀ u₁ q S P Az (coreBudget6430 q):=by
 have ev:=window_charge6430 window
 have cap (i:I):f.k i≤3:=d.orders ▸ low.orderCap i
 have counts:=same_counts d cap
 have w:=(factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)≤ f.WF at w
 have upper:=window.weightCap
 have threeCount:(three f).card=count f.k 3:=rfl
 have wl:=window.lower
 unfold FirstDiscriminant6430.EvenPaid73 at row
 rw[d.weight,counts.1,counts.2.1,counts.2.2.2,stable] at row
 have en:=Int.natCast_nonneg (exceptionalCount f)
 have pass:=B73CrossEven.cross_pass q hq ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1)
   (count f.k 3) (exceptionalCount f) den.natDegree
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) en (Int.natCast_nonneg _)
   (by clear * - plane wl;omega) (by clear * - ev threeCount;omega)
   (by clear * - tight42 wl;omega) (by clear * - upper;omega) (by clear * - w;omega)
   row
 obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
  B73CrossEven.payment_of_affine_H41 hq f window cap upper (by omega) den red S P Az native gap pass
 refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans ?_⟩
 unfold coreBudget6430 escapeReserve denominatorReserve
 omega
open B6407GateOrdinary B6407MixedTotal B6407SmallGateOrdinary B6407H16Total B6407HomogeneousShear in
private theorem payment_of_plus73 {u₀ u₁:I→ K} {q:ℕ} {f:Model u₀ u₁ q}
  {S:Finset K} {P:K→ K[X]} {Az:K→ Finset I} {z:K} (hq:q=1∨q=2) (window:ResidualWindow f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)≤520855)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)≤319150000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<80501)
  (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (stable:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (row:FirstDiscriminant6430.PlusPaid73 d.D):
  FamilyPayment u₀ u₁ q S P Az (coreBudget6430 q):=by
 have ev:=window_charge6430 window
 have cap (i:I):f.k i≤3:=d.orders ▸ low.orderCap i
 have counts:=same_counts d cap
 have w:=(factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)≤ f.WF at w
 have upper:=window.weightCap
 have threeCount:(three f).card=count f.k 3:=rfl
 have wl:=window.lower
 unfold FirstDiscriminant6430.PlusPaid73 at row
 rw[d.weight,counts.1,counts.2.1,counts.2.2.2,stable] at row
 have en:=Int.natCast_nonneg (exceptionalCount f)
 have pass:=B73CrossPlus.cross_pass q hq ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1)
   (count f.k 3) (exceptionalCount f) den.natDegree
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) en (Int.natCast_nonneg _)
   (by clear * - plane wl;omega) (by clear * - ev threeCount;omega)
   (by clear * - tight42 wl;omega) (by clear * - upper;omega) (by clear * - w;omega)
   row
 obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
  B73CrossPlus.payment_of_affine_H41 hq f window cap upper (by omega) den red S P Az native gap pass
 refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans ?_⟩
 unfold coreBudget6430 escapeReserve denominatorReserve
 omega
open B6407GateOrdinary B6407MixedTotal B6407SmallGateOrdinary B6407H16Total B6407HomogeneousShear in
private theorem payment_of_cubic67 {u₀ u₁:I→ K} {q:ℕ} {f:Model u₀ u₁ q}
  {S:Finset K} {P:K→ K[X]} {Az:K→ Finset I} {z:K} (hq:q=1∨q=2) (window:ResidualWindow f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)≤520855)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)≤319150000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<80501)
  (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (stable:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (row:FirstDiscriminant6430.CubicPaid67 d.D):
  FamilyPayment u₀ u₁ q S P Az (coreBudget6430 q):=by
 have ev:=window_charge6430 window
 have cap (i:I):f.k i≤3:=d.orders ▸ low.orderCap i
 have counts:=same_counts d cap
 have w:=(factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)≤ f.WF at w
 have upper:=window.weightCap
 have threeCount:(three f).card=count f.k 3:=rfl
 have wl:=window.lower
 unfold FirstDiscriminant6430.CubicPaid67 at row
 rw[d.weight,counts.1,counts.2.1,counts.2.2.2,stable] at row
 have en:=Int.natCast_nonneg (exceptionalCount f)
 have pass:=B67CrossCubic.cross_pass q hq ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1)
   (count f.k 3) (exceptionalCount f) den.natDegree
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) en (Int.natCast_nonneg _)
   (by clear * - plane wl;omega) (by clear * - ev threeCount;omega)
   (by clear * - tight42 wl;omega) (by clear * - upper;omega) (by clear * - w;omega)
   row.1 (by linarith only [row.2,en])
 obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
  B67CrossCubic.payment_of_affine_H41 hq f window cap upper (by omega) den red S P Az native gap pass
 refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans ?_⟩
 unfold coreBudget6430 escapeReserve denominatorReserve
 omega
theorem native_cases6430 [ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430.ExpenseProof69] [ProximityPrize.SubmissionBinaryLower.T60.MoveProof69] (price:B6445Zero.JointPrice62 (AlgebraicClosure K))
  (pureCase:PureSquarePricing):JetLabel47:=by
 intro u₀ u₁ q hq f window gates derivativeGate plane S P Az native gap gap49 density z hz d low s
  wronskians den red stable clean middle outerReady
 have same:=stable z hz d
 by_cases hit67:FirstDiscriminant6430.CubicPaid67 d.D
 ·exact Or.inl (payment_of_cubic67 hq window (Nat.le_of_lt_succ gates.plane6408) gates.tight42
    native gap d low den red same hit67)
 by_cases hitEF:FirstDiscriminant6430.EFPaid71 d.D
 ·exact Or.inl (payment_of_eft71 hq window (Nat.le_of_lt_succ gates.plane6408) gates.tight42
    native gap d low den red same hitEF)
 by_cases hitQA:FirstDiscriminant6430.QAPaid71 d.D
 ·exact Or.inl (payment_of_qat71 hq window (Nat.le_of_lt_succ gates.plane6408) gates.tight42
    native gap d low den red same hitQA)
 by_cases hitF68:FirstDiscriminant6430.FourPaid68 d.D
 ·exact Or.inl (payment_of_four68 hq window (Nat.le_of_lt_succ gates.plane6408) gates.tight42
    native gap d low den red same hitF68)
 by_cases hitF73:FirstDiscriminant6430.FourPaid73 d.D
 ·exact Or.inl (payment_of_four73 hq window (Nat.le_of_lt_succ gates.plane6408) gates.tight42
    native gap d low den red same hitF73)
 by_cases hitE73:FirstDiscriminant6430.EvenPaid73 d.D
 ·exact Or.inl (payment_of_even73 hq window (Nat.le_of_lt_succ gates.plane6408) gates.tight42
    native gap d low den red same hitE73)
 by_cases hitPlus73:FirstDiscriminant6430.PlusPaid73 d.D
 ·exact Or.inl (payment_of_plus73 hq window (Nat.le_of_lt_succ gates.plane6408) gates.tight42
    native gap d low den red same hitPlus73)
 have pay:=payment_of_cross6430 hq window derivativeGate (Nat.le_of_lt_succ gates.plane6408)
  gates.tight42 native gap d low den red same clean outerReady hz
 by_cases obj:CrossObjective6430 d.D
 ·exact Or.inl (pay obj)
 have cross:ShortCross64 d.D:=by
  have h:=not_or.mp obj |>.1
  have hw:5242874≤d.D.W_F:=by rw[d.weight];exact window.lower
  unfold ShortCross64
  have h2:=not_or.mp (not_or.mp obj).2 |>.2
  have u:=(not_or.mp h2).1
  have ex:=Int.natCast_nonneg (B6407H16Total.nativeExceptional d.D)
  clear * - h hw u ex
  omega
 rcases formOrAb47 window gates d low s wronskians obj cross with ⟨κ,kd,mh,kill⟩|ab
 case inr=>
  rcases payment_of_tail47 hq window (Nat.le_of_lt_succ gates.plane6408) gates.tight42
    native gap d low den red same s ab with yes|thin
  ·exact Or.inl yes
  exact Or.inr (Or.inr thin)
 obtain ⟨R,T,normal⟩:=native_fourth_normal_form_of_hasse_gate s κ kd mh kill
 by_cases middle0:d.D.gj 1=0
 ·left;exact payment_of_zero_middle6430 price hq window gates derivativeGate plane native gap hz d low s middle0 middle
   R T normal den red same
 by_cases pn:s.P0=0
 ·left
  obtain ⟨p,Q,r,qn,p2,q2,r2,branches⟩:=
   low_representative_square_or_flat_beta d low gates (by omega) (gap z hz) window (fun h=> gap49 h z hz) s pn middle0 cross
  rcases branches with ⟨u,hu⟩|flatCase
  ·exact pureCase hq f window gates derivativeGate plane S P Az native gap z hz d low s pn middle0
    (by rw[hu,rationalDerivative_square]) cross den red same
  ·obtain ⟨data⟩:=flatCase
   exact payment_of_flat_beta6430 hq window derivativeGate gates.short41b (Nat.le_of_lt_succ gates.plane6408) gates.tight42 native gap d low s pn data
    ⟨middle0,qn,p2,q2,r2⟩ den red same (by
     intro alt
     apply obj
     unfold CrossObjective6430
     right;right;right;right;right;left
     unfold BetaDirect6430.J60.other BetaDirect6430.betaWeight at alt
     exact le_trans alt (le_add_of_nonneg_right (by positivity)))
 obtain ⟨high,width⟩:=native_representative_beta_gates d ⟨low.gapLo,low.degreeHi,low.orderCap⟩ gates
 obtain ⟨p,Q,r,qn,p2,q2,r2⟩:=wronskians middle0
 by_cases square:rationalDerivative (nativeBetaCoefficient d.D)=0
 ·left
  obtain ⟨data⟩:=native_nonzero_square_data s pn (high cross) p Q r p2 q2 r2 square
  rcases Square6430.nonzero_square_objective data pn middle0 qn p2 q2 r2
    low.orderCap (by
     have w:=(factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
     rw[f.fw] at w
     change den.natDegree+4*1048575+(1048575-1)≤ f.WF at w
     rw[same,d.weight]
     omega) d.primitiveFibre (by
     have cap (i:I):f.k i≤3:=d.orders ▸ low.orderCap i
     have hs:=B6407GateOrdinary.same_counts d cap
     rw[d.weight,hs.1,hs.2.1]
     norm_num[wY]
     omega) with x|beta
  ·exact pay x
  ·exact payment_of_square_beta6430 hq window (Nat.le_of_lt_succ gates.plane6408) gates.short39 native gap d low den red same beta
 by_cases hit:FirstDiscriminant6430.Line60 d.D
 ·exact Or.inl (payment_of_first60 hq window (Nat.le_of_lt_succ gates.plane6408)
   gates.tight42 native gap d low den red same hit)
 by_cases tame:Tame47 d.D
 case neg=> exact Or.inl (payment_of_untame47 hq window (Nat.le_of_lt_succ gates.plane6408)
  gates.tight42 native gap d low den red same tame)
 right;left
 refine ⟨?_,tame⟩
 let D:=d.D
 have On:rationalOdd (nativeBetaCoefficient D)≠0:=by
  intro zero
  apply square
  change (rationalOdd (nativeBetaCoefficient D))^2=0
  rw[zero,zero_pow (by decide:(2:ℕ)≠0)]
 have loD:5242874≤ D.W_F:=by rw[show D.W_F=f.WF from d.weight];exact window.lower
 have gateI:1000*((D.W_F:ℤ)-5242874)+1360*((D.n0+D.n1:ℕ):ℤ)<330350001+1053*(D.n3:ℤ):=by
  have bound:=native_pure_square_derivative_gate d ⟨low.gapLo,low.degreeHi,low.orderCap⟩ derivativeGate
  have asI:((1000*(D.W_F-5242874)+1360*(D.n0+D.n1):ℕ):ℤ)<330350001+1053*(D.n3:ℤ):=by exact_mod_cast bound
  simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub loD,Nat.cast_ofNat] using asI
 have short39:1000*((D.W_F:ℤ)-5242874)+1300*(2*(D.n0:ℤ)+(D.n1:ℤ))≤315865000+1197*(D.n3:ℤ):=by
  have cap (i:I):f.k i≤3:=d.orders ▸ low.orderCap i
  have hs:=B6407GateOrdinary.same_counts d cap
  have b:=gates.short39
  unfold D
  rw[d.weight,hs.1,hs.2.1,hs.2.2.2]
  omega
 have tight42:1000*((D.W_F:ℤ)-5242874)+1317*((D.n0:ℤ)+(D.n1:ℤ))≤319150000+1145*(D.n3:ℤ):=by
  have cap (i:I):f.k i≤3:=d.orders ▸ low.orderCap i
  have hs:=B6407GateOrdinary.same_counts d cap
  have b:=gates.tight42
  unfold D
  rw[d.weight,hs.1,hs.2.1,hs.2.2.2]
  omega
 have Tn:T≠0:=by
  intro zero
  have eq:=normal
  rw[zero,zero_pow (by decide:(4:ℕ)≠0),mul_zero,add_zero] at eq
  exact native_nonsquare_Tzero_excluded s middle0 p Q r qn p2 q2 r2 R eq On low.orderCap width gateI
 have flat:nativeDifferentiatedProduct D Q=0:=by
  by_contra ne
  exact native_differentiated_branch_excluded s pn middle0 p Q r qn p2 q2 r2 R T normal
   low.orderCap width gateI Tn ne
 by_cases qd:Q.derivative=0
 ·exfalso;apply obj
  exact flat_objective6430 s pn p Q r qn p2 q2 r2 On qd flat R T Tn normal width gateI short39
   low.orderCap d.primitiveFibre
 obtain ⟨A,_,first⟩:=native_alpha_discriminant_split s p Q p2 q2 On flat qd R T normal
 rcases first with ⟨Cn,_⟩ | ⟨B,_,_⟩
 ·exfalso;apply obj
  unfold CrossObjective6430
  iterate 3 right
  left
  apply le_trans _ (le_add_of_nonneg_right (by positivity))
  exact FirstDiscriminant6430.first_objective6430 A pn qn r p2 q2 r2 Tn normal gateI short39 Cn
   low.orderCap d.primitiveFibre width On
 ·have input:AlphaTerminalLog6430.NativeInputs A r:=⟨pn,middle0,qn,p2,q2,r2,Tn,normal,width,low.orderCap,d.primitiveFibre⟩
  have extra65:AlphaTerminalLog6430.StableGuard63 (AlphaTerminalLog6430.terminalCoordinates A B r) ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ):=by
   constructor
   · have key:1000*((D.W_F:ℤ)-5242874)+1278*(2*(D.n0:ℤ)+(D.n1:ℤ))≤315050000+1210*(D.n3:ℤ):=by
      have cap (i:I):f.k i≤3:=d.orders ▸ low.orderCap i
      have hs:=B6407GateOrdinary.same_counts d cap
      have b:=gates.short41b
      unfold D
      rw[d.weight,hs.1,hs.2.1,hs.2.2.2]
      omega
     have cast:=(Int.cast_le (R:=ℚ)).mpr key
     simp only[AlphaTerminalLog6430.terminalCoordinates]
     push_cast at cast ⊢
     exact cast
   · have key:1000*((D.W_F:ℤ)-5242874)+1275*(2*(D.n0:ℤ)+(D.n1:ℤ))≤315140000+1200*(D.n3:ℤ):=by
      have cap (i:I):f.k i≤3:=d.orders ▸ low.orderCap i
      have hs:=B6407GateOrdinary.same_counts d cap
      have b:=gates.wr72
      unfold D
      rw[d.weight,hs.1,hs.2.1,hs.2.2.2]
      omega
     have cast:=(Int.cast_le (R:=ℚ)).mpr key
     simp only[AlphaTerminalLog6430.terminalCoordinates]
     push_cast at cast ⊢
     exact cast
   · have key:1000*((D.W_F:ℤ)-5242874)+1240*(2*(D.n0:ℤ)+(D.n1:ℤ))≤316060000+1170*(D.n3:ℤ):=by
      have cap (i:I):f.k i≤3:=d.orders ▸ low.orderCap i
      have hs:=B6407GateOrdinary.same_counts d cap
      have b:=gates.highPeak72
      unfold D
      rw[d.weight,hs.1,hs.2.1,hs.2.2.2]
      omega
     have cast:=(Int.cast_le (R:=ℚ)).mpr key
     simp only[AlphaTerminalLog6430.terminalCoordinates]
     push_cast at cast ⊢
     exact cast
   · have key:1000*((D.W_F:ℤ)-5242874)+1266*(2*(D.n0:ℤ)+(D.n1:ℤ))≤315435000+1186*(D.n3:ℤ):=by
      have cap (i:I):f.k i≤3:=d.orders ▸ low.orderCap i
      have hs:=B6407GateOrdinary.same_counts d cap
      have b:=gates.short63
      unfold D
      rw[d.weight,hs.1,hs.2.1,hs.2.2.2]
      omega
     have cast:=(Int.cast_le (R:=ℚ)).mpr key
     simp only[AlphaTerminalLog6430.terminalCoordinates]
     push_cast at cast ⊢
     exact cast
   · have key:1000000*((D.W_F:ℤ)-5242874)+2244772*(D.n0:ℤ)+1122289*(D.n1:ℤ)-1101832*(D.n3:ℤ)-109671*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ)<281528000000:=by
      have en:=Int.natCast_nonneg (B6407H16Total.nativeExceptional D)
      apply lt_of_not_ge
      intro paid
      apply obj
      unfold CrossObjective6430
      iterate 3 right
      left
      unfold D at paid en
      clear * - paid en
      omega
     have cast:=(Int.cast_lt (R:=ℚ)).mpr key
     simp only[AlphaTerminalLog6430.terminalCoordinates]
     push_cast at cast ⊢
     exact cast
   · have key:1000000*((D.W_F:ℤ)-5242874)+2409906*(D.n0:ℤ)+1204858*(D.n1:ℤ)-1123419*(D.n3:ℤ)-78860*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ)<291088000000:=by
      have en:=Int.natCast_nonneg (B6407H16Total.nativeExceptional D)
      apply lt_of_not_ge
      intro paid
      apply obj
      unfold CrossObjective6430
      iterate 9 right
      left
      iterate 4 right
      left
      unfold D at paid en
      clear * - paid en
      omega
     have cast:=(Int.cast_lt (R:=ℚ)).mpr key
     simp only[AlphaTerminalLog6430.terminalCoordinates]
     push_cast at cast ⊢
     exact cast
   · have key:1000000*((D.W_F:ℤ)-5242874)+2350477*(D.n0:ℤ)+1175133*(D.n1:ℤ)-1103560*(D.n3:ℤ)-85519*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ)<288293000000:=by
      have en:=Int.natCast_nonneg (B6407H16Total.nativeExceptional D)
      apply lt_of_not_ge
      intro paid
      apply obj
      unfold CrossObjective6430
      iterate 9 right
      left
      iterate 6 right
      left
      unfold D at paid en
      clear * - paid en
      omega
     have cast:=(Int.cast_lt (R:=ℚ)).mpr key
     simp only[AlphaTerminalLog6430.terminalCoordinates]
     push_cast at cast ⊢
     exact cast
   · have key:1000000*((D.W_F:ℤ)-5242874)+2378381*(D.n0:ℤ)+1189100*(D.n1:ℤ)-1098466*(D.n3:ℤ)-78933*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ)<291089000000:=by
      have en:=Int.natCast_nonneg (B6407H16Total.nativeExceptional D)
      apply lt_of_not_ge
      intro paid
      apply obj
      unfold CrossObjective6430
      iterate 11 right
      left
      unfold D at paid en
      clear * - paid en
      omega
     have cast:=(Int.cast_lt (R:=ℚ)).mpr key
     simp only[AlphaTerminalLog6430.terminalCoordinates]
     push_cast at cast ⊢
     exact cast
   · change ¬FirstDiscriminant6430.CubicPaid67 D at hit67
     unfold FirstDiscriminant6430.CubicPaid67 at hit67
     rcases not_and_or.mp hit67 with h|h
     · left
       have cast:=(Int.cast_lt (R:=ℚ)).mpr (lt_of_not_ge h)
       simp only[AlphaTerminalLog6430.terminalCoordinates]
       push_cast at cast ⊢
       exact cast
     · right
       have cast:=(Int.cast_lt (R:=ℚ)).mpr (lt_of_not_ge h)
       simp only[AlphaTerminalLog6430.terminalCoordinates]
       push_cast at cast ⊢
       exact cast
   · change ¬FirstDiscriminant6430.FourPaid68 D at hitF68
     unfold FirstDiscriminant6430.FourPaid68 at hitF68
     have cast:=(Int.cast_lt (R:=ℚ)).mpr (lt_of_not_ge hitF68)
     simp only[AlphaTerminalLog6430.terminalCoordinates]
     push_cast at cast ⊢
     exact cast
   · have ex8:AlphaTerminalLog6430.eighthGuard64 (AlphaTerminalLog6430.terminalCoordinates A B r) ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ):=by
      by_contra h
      exact obj (eighth_or_paid64 A B r h)
     unfold AlphaTerminalLog6430.eighthGuard64 at ex8
     have n8 : 0 ≤ AlphaTerminalLog6430.terminalCoordinates A B r 20 := by
      simp only [AlphaTerminalLog6430.terminalCoordinates]
      positivity
     linarith only [ex8,n8]
   · change ¬FirstDiscriminant6430.FourPaid73 D at hitF73
     unfold FirstDiscriminant6430.FourPaid73 at hitF73
     have cast:=(Int.cast_lt (R:=ℚ)).mpr (lt_of_not_ge hitF73)
     simp only[AlphaTerminalLog6430.terminalCoordinates]
     push_cast at cast ⊢
     exact cast
   · change ¬FirstDiscriminant6430.EvenPaid73 D at hitE73
     unfold FirstDiscriminant6430.EvenPaid73 at hitE73
     have cast:=(Int.cast_lt (R:=ℚ)).mpr (lt_of_not_ge hitE73)
     simp only[AlphaTerminalLog6430.terminalCoordinates]
     push_cast at cast ⊢
     exact cast
   · change ¬FirstDiscriminant6430.PlusPaid73 D at hitPlus73
     unfold FirstDiscriminant6430.PlusPaid73 at hitPlus73
     have cast:=(Int.cast_lt (R:=ℚ)).mpr (lt_of_not_ge hitPlus73)
     simp only[AlphaTerminalLog6430.terminalCoordinates]
     push_cast at cast ⊢
     exact cast
  obtain ⟨zero,base⟩:=(second_objective_or_cap_6430 A B r input On gateI short39 extra65 (lt_of_not_ge hitEF) (lt_of_not_ge hitQA) tight42).resolve_left obj
  refine ⟨p,Q,r,R,T,A,B,input,On,gateI,short39,tight42,obj,zero,extra65,?_⟩
  rcases base with ⟨core,nb⟩|⟨bare,hp⟩
  ·have fit:=AlphaTerminalLog6430.stationary60 input zero nb (by by_contra h;exact obj (eighth_or_paid64 A B r h)) extra65 core
   exact ⟨fit.1,.inl ⟨fit.2,nb⟩⟩
  ·exact ⟨AlphaTerminalLog6430.stationaryBypass69 hp extra65 bare,.inr hp⟩

end ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly
end
namespace ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY Ndom)
open B6407Table4Common B6407ExteriorNative B6407ScaledShearPullback
open B6407NativePlace B6407TerminalResultant
open scoped Classical BigOperators
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000
theorem pure_pricing6430:PureSquarePricing:=by
 intro u₀ u₁ q hq f window geom gate plane S P Az native gap z hz d low s p0 bn flat cross den red stable
 apply payment_of_pure_beta64 hq window (Nat.le_of_lt_succ geom.plane6408) geom.short39 native gap d low den red stable
 exact Square6430.pure_objective65 d low geom s p0 bn flat cross
theorem native_pricing6430 [ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430.ExpenseProof69] [ProximityPrize.SubmissionBinaryLower.T60.MoveProof69]
  (close:Close47):JetStabilizedPricing:=⟨native_cases6430 (B6445Zero.jointPrice62 _) pure_pricing6430,close⟩
