import ProximityPrize.SubmissionBinaryLower.Projection68
import ProximityPrize.SubmissionBinaryLower.CompanionGather63
import ProximityPrize.SubmissionBinaryLower.NativeCompanionFinite6432
import ProximityPrize.SubmissionBinaryLower.NativeCompanionFinite6435
import ProximityPrize.SubmissionBinaryLower.PackOfFourthVAB47

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
section
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w:ℤ}
def grade62 (c:Tag) (k l s a d o z i b yy P R H T v w:ℤ):ℤ:=match c with
 | .tilt => k-l+2*a+2*d-4*z+7*i+w
 | .eb => 2*k-s+a-d+o+6*i+2*v
 | .four => 3*k-2*s+a+d+z+8*i+v
 | .eight => 10*k-6*l+3*a+4*d-6*o-11*z+49*i-21*b+2*R+9*H
 | .ha => 12*k-17*s+6*a-d+7*o-11*z+49*i-2*b+22*yy-R+2*H+2*T+11*v+2*w
 | .hb => 2*k-l-s+a-2*z+8*i-2*b+2*yy+v
 | .qa => 2*k+d+z+7*i-2*b+2*T
 | .nq => 12*k-4*l-10*s+a+4*d-z+49*i-8*b+4*P-2*R+T+2*w
 | .nr => 83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v
 | _ => grade c k l s a d o z i b yy P R H T v w

theorem charge62 {c:Tag} (r:Cell c o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)
    (p:Prior c k l s a d o i b yy P R H T v):
    0 ≤ grade62 c k l s a d o (a%2) i b yy P R H T v w := by
  cases c with
  | tilt => exact row62h r p
  | eb => exact row62g r p
  | four => exact row62k r p
  | eight => exact row62l r p
  | ha => exact row62i r p
  | hb => exact row62j r p
  | qa => exact row62c r p
  | nq => exact row62q r p
  | nr => exact row62r r p
  | _ => exact charge r p

end

section
open scoped Classical BigOperators
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative Companion32
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 1800000
set_option maxRecDepth 6400

theorem grade62_total {F:Type} (c:Tag) (set:Finset F) (k l s a d o z i b yy P R H T v w:F→ℤ):
    (∑ x∈set,grade62 c (k x) (l x) (s x) (a x) (d x) (o x) (z x) (i x) (b x) (yy x) (P x) (R x) (H x) (T x) (v x) (w x))=
    grade62 c (∑ x∈set,k x) (∑ x∈set,l x) (∑ x∈set,s x) (∑ x∈set,a x) (∑ x∈set,d x) (∑ x∈set,o x) (∑ x∈set,z x)
     (∑ x∈set,i x) (∑ x∈set,b x) (∑ x∈set,yy x) (∑ x∈set,P x) (∑ x∈set,R x) (∑ x∈set,H x) (∑ x∈set,T x)
     (∑ x∈set,v x) (∑ x∈set,w x):=by
  cases c<;>simp only[grade62,grade,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum]

theorem grade62_raise (c:Tag) (k l s a d o z i b yy P R H T v w j V₀ W₀:ℤ)
    (r:0≤grade62 c k l s a d o z i b yy P R H T v w) (ij:i≤j) (vv:v≤V₀) (ww:w≤W₀):
    0≤grade62 c k l s a d o z j b yy P R H T V₀ W₀:=by
  cases c<;>simp only[grade62,grade] at *<;>omega

set_option maxHeartbeats 58000000 in
theorem pay63 (c:Tag) (flag active flat pure fine even:Bool) (k l s a d j z p b y R v B u e o h P T m D E nn V:ℤ)
    (first:0≤grade c k l s a d j z p b y P R v T
     (c.route.cap ((B-2097152)/2+2*T) m R) (c.limit B D m))
    (snd:0≤grade61 c k l s a d j z p b y P R v T
     (c.route.cap ((B-2097152)/2+2*T) m R) (c.limit B D m))
    (payoff:0≤grade62 c k l s a d j z p b y P R v T
     (c.route.cap ((B-2097152)/2+2*T) m R) (c.limit B D m))
    (bonus:0≤grade63 c flag k l s a d j z p b y P R v T
     V (c.limit B D m) (cap63 c flag B D))
    (bonus64:0≤grade64 c flag active k l s a d j z p b y P R v T
     V (c.limit B D m) (cap63 c flag B D) E)
    (bonus65:0≤grade65 c flag active k l s a d j z p b y P R v T
     V (c.limit B D m) (cap63 c flag B D) E)
    (bonus66:0≤grade66 c flag active k l s a d j z p b y P R v T
     V (c.limit B D m) (cap63 c flag B D) E)
    (bonus66b:0≤grade66b c flag active k l s a d j z p b y P R v T
     V (c.limit B D m) (cap63 c flag B D) E)
    (bonus67:0≤grade67 c flag flat k l s a d j z p b y P R v T
     V (c.limit B D m) (cap63 c flag B D) ((B-2097152-4*T)/4))
    (bonus68:0≤grade68 c flag flat pure k l s a d j z p b y P R v T
     V (c.limit B D m) (cap63 c flag B D) ((B-2097152-4*T)/4))
    (bonus69:0≤grade69 c flag flat pure fine even k l s a d j z p b y P R v T
     V (c.limit B D m) (cap63 c flag B D) ((B-2097152-4*T)/4) E (2*u))
    (bonus70:0≤grade70 c flag flat pure fine even k l s a d j z p b y P R v T
     V (c.limit B D m) (cap63 c flag B D) ((B-2097152-4*T)/4) E (2*u))
    (bonus71:∀ alt plus72, 0≤grade71 c flag flat pure fine even alt plus72 k l s a d j z p b y P R v T
     V (c.limit B D m) (cap63 c flag B D) ((B-2097152-4*T)/4) E (2*u) nn)
    (bonus67b:0≤grade67b c flag active k l s a d j z p b y P R v T
     V (c.limit B D m) (cap63 c flag B D) E)
    (vc:V≤c.route.cap ((B-2097152)/2+2*T) m R)
    (strong:c=.pb→2*V≤4*T+max (k+4*v-2*o-2*R) (2*m))
    (zero:c.zero=true→m=u-y) (cap:4*(m+y)≤a+h-2*j) (tr:R=T+524288) (de:2*D=e-2*o):
    (c.zero=true→supplement63 c.route k l s a d j z p b y R v B u e o nn) ∧
    (c.zero=false→persist63 k l s a d j z p b y R v B h P E u nn):=by
  have low71:=bonus71 false false
  cases c
  case' ns => have plus72:=bonus71 false true
  case' qa => have plus72:=bonus71 false true
  case' nq =>
    have plus72:=bonus71 false true
    have more72:=bonus71 true true
  case' nr => have plus72:=bonus71 false true
  case' ha =>
    have high71:=bonus71 true false
    have plus72:=bonus71 false true
  case' pb =>
    have high71:=bonus71 true false
    have plus72:=bonus71 false true
  case' four => have high71:=bonus71 true false
  all_goals
    clear bonus71
    simp only[Tag.zero,Tag.route,Bool.true_eq_false,Bool.false_eq_true,supplement63,persist63,
      false_implies,true_implies,and_true,true_and]
  case' ea => left
  case' eb => right
  case' hb => right
  case' pb => right
  case' qb => right
  case' np => left
  case' ns => right;right;right
  case' four => cases flag
  case' ha => left;cases flag
  case' eight =>
    cases active
    case' true => cases flag
  case' qa => left;cases flat
  case' pa => left;cases flag
  case' nr =>
    right;right;left
    cases flat
    case' true =>
      cases pure
      case' true => cases fine
  case' nq =>
    right;left
    cases flat
    case' true =>
      cases pure
      case' true =>
        cases fine
        case' false => cases even
  all_goals
    simp only[grade71,grade70,grade69,grade68,grade67b,grade67,grade66b,grade66,grade65,grade64,grade63,cap63,
      ite_false,ite_true,Tag.zero,Tag.route,Tag.limit,grade62,grade61,grade,Route.cap,
      Bool.true_eq_false,Bool.false_eq_true,supplement63,supplement,persist63,
      false_implies,true_implies,and_true,true_and] at *
    omega

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
attribute [local irreducible] Ndom

private theorem nz62 (p:K[X]) (pn:p≠0):planeMap p≠0:=
  fun z=> pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
private noncomputable def support62 (u:G):Finset L:=
  (ratModel u).num.roots.toFinset∪(ratModel u).denom.roots.toFinset
private theorem sum_extension62 (u:E) (un:u≠0) (s:Finset L) (h:support62 (ext u)⊆s):
    (∑ x∈s,ord x (ext u))=spatialDegree u:=by
  rw[sum_ord_eq_intDegree _ _ (Finset.subset_union_left.trans h) (Finset.subset_union_right.trans h)]
  exact spatialDegree_extend jK u un

theorem collect62 {D:KerD45Data} {s:KerD45Syzygy D}
    {p q:K[X]} {R T:E} (A:NativeAlphaData s p q R T)
    (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0) (r:K[X])
    (p2:p^2=(D.gj 2*D.gj 0).derivative)
    (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
    (Rn:R≠0) (Tn:T≠0) (Φn:A.secondPhi B≠0)
    (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
     (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
    (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<518826)
    (cap: ∀ i,D.k i≤3)
    (primitive: ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
     D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
    {c:Tag} {v w:G} (j:Pass A r c v w):
    let k:=spatialDegree (nativeDeterminantValue p q r)-4*(D.n3:ℤ)
    let l:= -spatialDegree (nativeShiftedQuotient s q r)
    let pole:ℤ:=A.secondPhiPoleDegree B
    let i:ℤ:=(D.n0+D.n1:ℕ)
    let a:ℤ:=(D.gj 2).natDegree
    let d:=spatialDegree B.next
    let o:=spatialDegree A.layer.next
    let b:ℤ:=D.n1
    let z:ℤ:=(B6407ScaledShearPullback.denominator (D.gj 2)).natDegree
    let y:ℤ:=A.layer.den.natDegree
    0≤grade62 c k l pole a d o z i b y (spatialDegree A.P) (spatialDegree R) D.n3 (spatialDegree T)
     (c.route.cap ((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T) (height A) (spatialDegree R))
     (c.limit (NativeAlphaData.bound4 D s) (distance A) (height A)):=by
  let k:=nativeDeterminantValue p q r
  let u:=nativeShiftedQuotient s q r
  let a:=planeMap (D.gj 2)
  let Φ:=ext (A.secondPhi B)
  let pΦ:=(ratModel Φ).denom.roots.toFinset
  let S₁:=support62 (ext k)∪support62 (ext u)
  let S₂:=support62 (ext B.next)∪(support62 (ext A.P)∪support62 (ext a))
  let lead:=((D.gj 2).map jK).roots.toFinset
  let S₃:=(pΦ∪alphaThreeSites D)∪((orderOneSites D∪lead)∪support62 (ext A.layer.next))
  let den:=planeMap A.layer.den
  let S₄:=support62 (ext den)∪(support62 v∪((support62 (ext R)∪support62 (ext T))∪support62 w))
  let set:=(S₁∪S₂)∪(S₃∪S₄)
  have ck:support62 (ext k)⊆set:=
   Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left)
  have cu:support62 (ext u)⊆set:=
   Finset.subset_union_right.trans (Finset.subset_union_left.trans Finset.subset_union_left)
  have cf:support62 (ext B.next)⊆set:=
   Finset.subset_union_left.trans (Finset.subset_union_right.trans Finset.subset_union_left)
  have cp:support62 (ext A.P)⊆set:=Finset.subset_union_left.trans
   (Finset.subset_union_right.trans (Finset.subset_union_right.trans Finset.subset_union_left))
  have ca:support62 (ext a)⊆set:=Finset.subset_union_right.trans
   (Finset.subset_union_right.trans (Finset.subset_union_right.trans Finset.subset_union_left))
  have c₃:S₃⊆set:=Finset.subset_union_left.trans Finset.subset_union_right; have c₄:S₄⊆set:=Finset.subset_union_right.trans Finset.subset_union_right; have cd:support62 (ext den)⊆set:=Finset.subset_union_left.trans c₄; have cv:support62 v⊆set:=Finset.subset_union_left.trans (Finset.subset_union_right.trans c₄)
  have crt:support62 (ext R)∪support62 (ext T)⊆set:=
   Finset.subset_union_left.trans (Finset.subset_union_right.trans (Finset.subset_union_right.trans c₄))
  have cw:support62 w⊆set:=
   Finset.subset_union_right.trans (Finset.subset_union_right.trans (Finset.subset_union_right.trans c₄))
  have cr:support62 (ext R)⊆set:=Finset.subset_union_left.trans crt; have tsT:=sum_extension62 T Tn set (Finset.subset_union_right.trans crt); have rs:=sum_extension62 R Rn set cr; have ct:pΦ⊆set:=Finset.subset_union_left.trans (Finset.subset_union_left.trans c₃)
  have cc:alphaThreeSites D⊆set:=Finset.subset_union_right.trans (Finset.subset_union_left.trans c₃); have co:orderOneSites D∪lead⊆set:=Finset.subset_union_left.trans (Finset.subset_union_right.trans c₃); have cl:support62 (ext A.layer.next)⊆set:=Finset.subset_union_right.trans (Finset.subset_union_right.trans c₃); have ks:=sum_extension62 k (native_determinant_nonzero s p q r p2 q2 r2) set ck
  have us:=sum_extension62 u (native_shifted_quotient_nonzero s p0 q r q2 r2) set cu; have fs:=sum_extension62 B.next B.next_ne set cf; have ts:=sum_neg_ord_eq_denom_degree Φ set ct; have three:=sum_three_credit D cap set cc
  have slots:=sum_allowance_le D set; have asum:=sum_extension62 a (nz62 _ D.g2_ne_zero) set ca
  have asum':(∑ x∈set,ord x (ext a))=((D.gj 2).natDegree:ℤ):=by
   dsimp only[a] at asum
   rw[spatialDegree_algebraMap] at asum
   exact asum
  let z:ℤ:=(B6407ScaledShearPullback.denominator (D.gj 2)).natDegree
  let odd (x:L):=ord x (ext a)%2
  have osum:(∑ x∈set,odd x)=z:=by
   have h:=reduced_leading_degree_eq_odd_sum jK (D.gj 2) D.g2_ne_zero set
    (Finset.subset_union_right.trans co)
   unfold z
   rw[h,Nat.cast_sum]
   apply Finset.sum_congr rfl
   intro x _
   dsimp only[odd,a]
   rw[extended_polynomial_order];omega
  let b:=orderOneCredit D
  have bs:(∑ x∈set,b x)=(D.n1:ℤ):=sum_one_credit D set (Finset.subset_union_left.trans co); have ls:=sum_extension62 A.layer.next A.layer.next_ne _ cl
  let pole (x:L):=((-ord x Φ).toNat:ℤ)
  have zs:(∑ x∈set,pole x)=((A.secondPhiPoleDegree B):ℤ):=by
   dsimp only[pole]
   rw[← Nat.cast_sum,ts]
   rfl
  have pn (x:L):pole x=max 0 (-ord x Φ):=by dsimp only[pole];omega
  let val (x:L):=ord x (ext k)-4*alphaThreeCredit D x
  have vs:(∑ x∈set,val x)=spatialDegree k-4*(D.n3:ℤ):=by
   dsimp only[val]
   rw[Finset.sum_sub_distrib,← Finset.mul_sum,ks,three]
  have ds:(∑ x∈set,ord x (ext den))=(A.layer.den.natDegree:ℤ):=by
   have h:=sum_extension62 den (nz62 _ A.layer.den_ne) set cd
   dsimp only[den] at h
   rwa [spatialDegree_algebraMap] at h
  have dv:(∑ x∈set,ord x v)=spatialDegree v:=
   sum_ord_eq_intDegree v set (Finset.subset_union_left.trans cv) (Finset.subset_union_right.trans cv)
  have dw:(∑ x∈set,ord x w)=spatialDegree w:=
   sum_ord_eq_intDegree w set (Finset.subset_union_left.trans cw) (Finset.subset_union_right.trans cw)
  have ps:(∑ x∈set,ord x (ext A.P))=spatialDegree A.P:=by
   by_cases h:A.P=0
   ·rw[sum_ord_eq_intDegree _ _ (Finset.subset_union_left.trans cp) (Finset.subset_union_right.trans cp),
      h,map_zero]
    simp[spatialDegree]
   exact sum_extension62 A.P h set cp
  have row (x:L) (_:x∈set):
    0≤grade62 c (val x) (-ord x (ext u)) (pole x) (ord x (ext a)) (ord x (ext B.next))
     (ord x (ext A.layer.next)) (odd x) (squarePolarAllowance D x) (b x) (ord x (ext den))
     (ord x (ext A.P)) (ord x (ext R)) (alphaThreeCredit D x) (ord x (ext T)) (ord x v) (ord x w):=by
   obtain ⟨e,m,π₀,rw₀⟩:=site A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap primitive x j
   rw[pn]
   exact charge62 rw₀ (prior A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap primitive x j)
  have cost:=Finset.sum_nonneg row; have form:=grade62_total c set val (fun x=> -ord x (ext u)) pole (fun x=> ord x (ext a))
     (fun x=>ord x (ext B.next)) (fun x=>ord x (ext A.layer.next)) odd (squarePolarAllowance D) b
     (fun x=>ord x (ext den)) (fun x=>ord x (ext A.P)) (fun x=>ord x (ext R)) (alphaThreeCredit D)
     (fun x=>ord x (ext T)) (fun x=>ord x v) (fun x=>ord x w)
  rw[form,vs,Finset.sum_neg_distrib,us,zs,asum',fs,ls,osum,bs,ds,ps,rs,three,tsT,dv,dw] at cost
  exact grade62_raise _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cost slots j.vc j.lc

end

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.NativeAlphaData
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 850000
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
variable {D:KerD45Data} {s:KerD45Syzygy D} {p q:K[X]} {R T:E}
private theorem map_ne48 (v:K[X]) (vn:v≠0):planeMap v≠0:=
 fun z=> vn ((IsFractionRing.injective K[X] E) (by simpa using z))
theorem source_balance48 (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (bn:D.gj 1≠0) (hp:A.P=0):
  ((D.gj 2).natDegree:ℤ)+((D.gj 1).natDegree-2097152:ℤ)=
   3*spatialDegree A.layer.next-2*spatialDegree B.next:=by
 obtain ⟨k,kn,_,_,_,hy,_⟩:=A.cross_zero_proportional B hp
 have mn:Ndom≠0:=by
  intro z;have h:=locator_degree;rw[z,natDegree_zero] at h;omega
 have yn:planeMap A.Y≠0:=
  map_ne48 _ (alphaY_separable (c:=C A.eta) A.layer.coprime).ne_zero
 have fn:nativeBetaCoefficient D=A.layer.next^2*planeMap A.Y:=A.layer.factor
 have degree:=congrArg spatialDegree fn
 unfold nativeBetaCoefficient at degree
 rw[spatialDegree_div (map_ne48 _ (mul_ne_zero D.g2_ne_zero bn)) (map_ne48 _ mn),
   spatialDegree_mul (pow_ne_zero 2 A.layer.next_ne) yn,spatialDegree_pow A.layer.next_ne,
   spatialDegree_algebraMap,natDegree_mul D.g2_ne_zero bn,spatialDegree_algebraMap,locator_degree] at degree
 have snd:=B.factor
 rw[hy,map_mul,map_pow] at snd
 have sec:=congrArg spatialDegree snd
 have cn:=map_ne48 _ (C_ne_zero.mpr kn)
 rw[spatialDegree_mul (pow_ne_zero 2 B.next_ne) (mul_ne_zero (pow_ne_zero 4 cn) yn),
  spatialDegree_mul (pow_ne_zero 4 cn) yn,spatialDegree_pow B.next_ne,
  spatialDegree_pow cn,spatialDegree_algebraMap,natDegree_C] at sec
 omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.NativeAlphaData
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
section
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative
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
theorem native_companion_bound6430 {D:KerD45Data}
  (s:KerD45Syzygy D) (p0:s.P0≠0)
  (p q r:K[X]) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (On:rationalOdd (nativeBetaCoefficient D)≠0)
  (R T:E) (Tn:T≠0) (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (Φn:A.secondPhi B≠0)
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<518826)
  (gateI:1000*((D.W_F:ℤ)-5242874)+1360*((D.n0+D.n1:ℕ):ℤ)<329792001+1053*(D.n3:ℤ))
  (short46:1000*((D.W_F:ℤ)-5242874)+1302*(2*(D.n0:ℤ)+(D.n1:ℤ))≤315373000+1197*(D.n3:ℤ))
  (a4:1000000*((D.W_F:ℤ)-5242874)+2294668*(D.n0:ℤ)+1147192*(D.n1:ℤ)-1103801*(D.n3:ℤ)-96674*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ)<284233892416)
  (eft:1000000*((D.W_F:ℤ)-5242874)+1970753*(D.n0:ℤ)+985132*(D.n1:ℤ)-984249*(D.n3:ℤ)-163073*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ)<271527122073)
  (qat:1000000*((D.W_F:ℤ)-5242874)+2231880*(D.n0:ℤ)+1115773*(D.n1:ℤ)-1113741*(D.n3:ℤ)-115585*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ)<280130035736)
  (pb72:10000000*((D.W_F:ℤ)-5242874)+24279283*(D.n0:ℤ)+12138407*(D.n1:ℤ)-11476975*(D.n3:ℤ)-820877*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ)+1269*(B6407H16Total.nativeExceptional D:ℤ)<2903428107340)
  (nq72:10000000*((D.W_F:ℤ)-5242874)+23210598*(D.n0:ℤ)+11603837*(D.n1:ℤ)-11598137*(D.n3:ℤ)-910757*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ)+1331*(B6407H16Total.nativeExceptional D:ℤ)<2859298972382)
  (o22n:1000000*((D.W_F:ℤ)-5242874)+2355321*(D.n0:ℤ)+1177491*(D.n1:ℤ)-1093916*(D.n3:ℤ)-82106*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ)+146691*((AlphaTerminalLog6430.narrowSites65 D).card:ℤ)<289189282984)
  (sh:1000*((D.W_F:ℤ)-5242874)+1280*(2*(D.n0:ℤ)+(D.n1:ℤ))≤314511000+1210*(D.n3:ℤ))
  (cap: ∀ i,D.k i≤3)
  (primitive: ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0):
 295515923869≤1000000*((D.W_F:ℤ)-5242874)+2436490*(D.n0:ℤ)+1218181*(D.n1:ℤ)-
   1087331*(D.n3:ℤ)-67688*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ) ∨
 297835248260≤1000000*((D.W_F:ℤ)-5242874)+2490636*(D.n0:ℤ)+1245221*(D.n1:ℤ)-
   1108016*(D.n3:ℤ)-63613*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ) ∨
 277311366975≤1000000*((D.W_F:ℤ)-5242874)+2157363*(D.n0:ℤ)+1078506*(D.n1:ℤ)-
   1072975*(D.n3:ℤ)-131578*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ)+63*(B6407H16Total.nativeExceptional D:ℤ) ∨
 281065840378≤1000000*((D.W_F:ℤ)-5242874)+2244772*(D.n0:ℤ)+1122289*(D.n1:ℤ)-
   1101832*(D.n3:ℤ)-109671*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ)+128*(B6407H16Total.nativeExceptional D:ℤ) ∨
 282040325851≤1000000*((D.W_F:ℤ)-5242874)+2280921*(D.n0:ℤ)+1140374*(D.n1:ℤ)-
   1126357*(D.n3:ℤ)-109203*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ)+126*(B6407H16Total.nativeExceptional D:ℤ) ∨
 282206014689≤1000000*((D.W_F:ℤ)-5242874)+2284487*(D.n0:ℤ)+1142110*(D.n1:ℤ)-
   1125920*(D.n3:ℤ)-108072*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ)+117*(B6407H16Total.nativeExceptional D:ℤ) ∨
 284116574502≤1000000*((D.W_F:ℤ)-5242874)+2316888*(D.n0:ℤ)+1158323*(D.n1:ℤ)-
   1124016*(D.n3:ℤ)-98910*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ)+129*(B6407H16Total.nativeExceptional D:ℤ) ∨
 294233993343≤1000000*((D.W_F:ℤ)-5242874)+2476003*(D.n0:ℤ)+1237926*(D.n1:ℤ)-
   1146104*(D.n3:ℤ)-72630*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ)+149*(B6407H16Total.nativeExceptional D:ℤ) ∨
 282259722475≤1000000*((D.W_F:ℤ)-5242874)+2276421*(D.n0:ℤ)+1138094*(D.n1:ℤ)-
   1113172*(D.n3:ℤ)-105408*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ)+125*(B6407H16Total.nativeExceptional D:ℤ) ∨
 294412191820≤1000000*((D.W_F:ℤ)-5242874)+2478426*(D.n0:ℤ)+1239127*(D.n1:ℤ)-
   1147673*(D.n3:ℤ)-72576*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ)+22780*(B6407H16Total.nativeExceptional D:ℤ) ∨
 292299319637≤1000000*((D.W_F:ℤ)-5242874)+2434298*(D.n0:ℤ)+1217079*(D.n1:ℤ)-
   1122903*(D.n3:ℤ)-74742*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ)+31034*(B6407H16Total.nativeExceptional D:ℤ) ∨
 276885728852≤1000000*((D.W_F:ℤ)-5242874)+2137647*(D.n0:ℤ)+1068663*(D.n1:ℤ)-
   1070781*(D.n3:ℤ)-129025*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ)+104*(B6407H16Total.nativeExceptional D:ℤ) ∨
 298085990513≤1000000*((D.W_F:ℤ)-5242874)+2521551*(D.n0:ℤ)+1260696*(D.n1:ℤ)-
   1162101*(D.n3:ℤ)-67279*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ)+146*(B6407H16Total.nativeExceptional D:ℤ) ∨
 290662395493≤1000000*((D.W_F:ℤ)-5242874)+2409906*(D.n0:ℤ)+1204858*(D.n1:ℤ)-
   1123419*(D.n3:ℤ)-78860*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ)+147*(B6407H16Total.nativeExceptional D:ℤ) ∨
 287150154791≤1000000*((D.W_F:ℤ)-5242874)+2355789*(D.n0:ℤ)+1177788*(D.n1:ℤ)-
   1116839*(D.n3:ℤ)-87874*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ)+139*(B6407H16Total.nativeExceptional D:ℤ) ∨
 287864040764≤1000000*((D.W_F:ℤ)-5242874)+2350477*(D.n0:ℤ)+1175133*(D.n1:ℤ)-
   1103560*(D.n3:ℤ)-85519*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ)+146*(B6407H16Total.nativeExceptional D:ℤ) ∨
 292510424962≤1000000*((D.W_F:ℤ)-5242874)+2446384*(D.n0:ℤ)+1223102*(D.n1:ℤ)-
   1143624*(D.n3:ℤ)-74742*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ)+147*(B6407H16Total.nativeExceptional D:ℤ) ∨
 286519128303≤1000000*((D.W_F:ℤ)-5242874)+2325379*(D.n0:ℤ)+1162566*(D.n1:ℤ)-
   1100485*(D.n3:ℤ)-89951*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ)+135*(B6407H16Total.nativeExceptional D:ℤ) ∨
 291539703843≤1000000*((D.W_F:ℤ)-5242874)+2418879*(D.n0:ℤ)+1209322*(D.n1:ℤ)-
   1118652*(D.n3:ℤ)-76475*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ)+30003*(B6407H16Total.nativeExceptional D:ℤ) ∨
 286205864369≤1000000*((D.W_F:ℤ)-5242874)+2336795*(D.n0:ℤ)+1168273*(D.n1:ℤ)-
   1114047*(D.n3:ℤ)-90374*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ)+119*(B6407H16Total.nativeExceptional D:ℤ):=by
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
 let dz:ℤ:=max B.num.natDegree B.den.natDegree
 let d₂:=spatialDegree B.next
 let dp:=spatialDegree A.P
 let fo:=spatialDegree (rationalOdd A.layer.next)
 let pole:ℤ:=A.secondPhiPoleDegree B
 let z:ℤ:=(B6407ScaledShearPullback.denominator (D.gj 2)).natDegree
 have bn:D.gj 1≠0:=fun z=> p0 (native_P0_zero_of_middle_zero s z)
 have w0:5242874≤ D.W_F:=by
  have h:=D.hWF_lo
  change 5242875≤ D.W_F+1 at h
  omega
 have w:(wY:ℤ)=1048575:=by decide
 have qdeg:=native_nonsquare_q_degree bn q qn q2 width On
 have uN:=native_shifted_quotient_nonzero s p0 q r q2 r2
 have kN:Kd≠0:=native_determinant_nonzero s p q r p2 q2 r2
 have EN:E₀≠0:=mul_ne_zero (nz _ qn) uN
 have phiCap:2*φ+ε+3≤2*t:=by
  have u:=native_wronskian_cap_with_excess s 2 1 q qn q2
  change 2*(q.natDegree:ℤ)+ε≤2*(D.W_F:ℤ)+1-2*(2:ℤ)*wY-2*(1:ℤ)*wY-2*wY at u
  change (q.natDegree:ℤ)=1048576+φ at qdeg
  unfold t
  omega
 have kcap:k+ε+5≤2*t:=by
  have h:=native_wronskian_quotient_cap s kN p2 q2 r2
  change k+ε+5≤2*((D.W_F:ℤ)+1-5242875) at h
  unfold t
  omega
 have fdeg:φ=d₁+2*dy:=by
  have eq:=congrArg spatialDegree A.layer.odd_eq
  have dn:=nz _ A.layer.den_ne
  rw[spatialDegree_mul A.layer.next_ne (pow_ne_zero _ dn),spatialDegree_pow dn,spatialDegree_algebraMap] at eq
  exact eq
 have aCap:a≤ t:=by
  have e:=D.natDegree_gj_le 2
  change (D.gj 2).natDegree≤ D.W_F+1-5242875 at e
  unfold a t
  omega
 have hCap:h+2≤ t:=by
  have e:=D.natDegree_gj_le 1
  change (D.gj 1).natDegree≤ D.W_F+1-3145725 at e
  unfold h t
  omega
 have ⟨Rn,Rlo⟩:=native_R_degree_lower_no_a_three s p0 bn p q r qn p2 q2 r2 R T Tn norm cap gateI
 have Rlo':524288+4*(D.n3:ℤ)≤ρ+k+3*l:=Rlo
 have poleLower: -spatialDegree (A.secondPhi B)≤ pole:=by
  let Φ:=extend (algebraMap K (AlgebraicClosure K)) (A.secondPhi B)
  rw[←spatialDegree_extend (algebraMap K (AlgebraicClosure K)) _ Φn]
  change -(((ratModel Φ).num.natDegree:ℤ)-(ratModel Φ).denom.natDegree)≤
   ((ratModel Φ).denom.natDegree:ℤ)
  have n0:0≤((ratModel Φ).num.natDegree:ℤ):=by positivity
  linarith only[n0]
 have poleBudget:2097152-NativeAlphaData.bound4 D s-4*dz≤4*pole:=by
  have h:=A.second_phi_infinity B Tn Φn norm
  change 2097152-NativeAlphaData.bound4 D s-4*dz≤ -4*spatialDegree (A.secondPhi B) at h
  linarith only[h,poleLower]
 have degreeBudget:4*dz+2*d₂≤ d₁:=A.second_layer_degree_lower B
 have loss:(1048576+φ)-e= -spatialDegree (nativeShiftedQuotient s q r):=by
  unfold e E₀
  rw[spatialDegree_mul (nz _ qn) uN,spatialDegree_algebraMap,qdeg]
  ring
 have finite:=native_alpha_nonzero_phi_signed_bounds6430 A B p0 bn qn r p2 q2 r2 Rn Tn Φn
  norm width cap primitive
 have polar:(e≤k∨e≤2*a+4*ρ)∧(2*a+4*ρ≤ k∨2*a+4*ρ≤ e):=by
  let b:=planeMap (C (Ndom.coeff 1))*(planeMap (D.gj 2))^2*R^4
  have cn':=nz _ (C_ne_zero.mpr locator_structure.2.1)
  have an:=nz _ D.g2_ne_zero
  have rel:E₀=Kd+b:=native_shifted_main_polar_relation s p q r p2 q2 r2 R T norm
  have bdeg:spatialDegree b=2*a+4*ρ:=by
   unfold b
   rw[spatialDegree_mul (mul_ne_zero cn' (pow_ne_zero _ an)) (pow_ne_zero _ Rn),
    spatialDegree_mul cn' (pow_ne_zero _ an),spatialDegree_pow an,spatialDegree_pow Rn,
    spatialDegree_algebraMap,spatialDegree_algebraMap,natDegree_C]
   push_cast
   simp only[a,ρ,zero_add]
  have hd:=spatialDegree_add_le (rel ▸ EN)
  rw[←rel,bdeg] at hd
  have bn':b≠0:=mul_ne_zero (mul_ne_zero cn' (pow_ne_zero 2 an)) (pow_ne_zero 4 Rn)
  have rev:b=E₀+Kd:=by
   rw[rel,add_comm Kd b,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have hr:=spatialDegree_add_le (rev ▸ bn')
  rw[←rev,bdeg] at hr
  exact ⟨le_max_iff.mp hd,(le_max_iff.mp hr).symm⟩
 have comp:=native_shifted_degree_max s q r qn uN qdeg (native_r_wronskian_degree_cap s r r2)
 have zCap:z≤a:=by
  obtain ⟨g,gn,_,fact⟩:=B6407ExteriorHasse.denominator_factor (D.gj 2) D.g2_ne_zero
  have hdn:B6407ScaledShearPullback.denominator (D.gj 2)≠0:=
   fun h=> D.g2_ne_zero (by simpa [h] using fact.symm)
  have hd:=congrArg Polynomial.natDegree fact
  rw[Polynomial.natDegree_mul gn hdn] at hd
  unfold z
  unfold a
  omega
 have qcap:2*φ+1≤ a+h:=by
  have dep:(D.gj 2*D.gj 1).derivative≠0:=by rw[←q2];exact pow_ne_zero _ qn
  have deg:=natDegree_derivative_lt (fun z=> dep (derivative_of_natDegree_zero z))
  rw[←q2,natDegree_pow,natDegree_mul D.g2_ne_zero bn] at deg
  change (q.natDegree:ℤ)=1048576+φ at qdeg
  unfold a h
  omega
 have extra:(1048576+φ)-e+2*pole+d₁-2*d₂≤3*k+10*l-12*(D.n3:ℤ)+a-z:=by
  rw[loss]
  exact finite.2.1
 have od:=congrArg spatialDegree B.odd_eq
 have dn:=nz _ B.den_ne
 rw[spatialDegree_mul B.next_ne (pow_ne_zero _ dn),spatialDegree_pow dn,spatialDegree_algebraMap] at od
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
  change 1000*t+1360*l<329792001+1053*(D.n3:ℤ) at gateI
  have t0:0≤t:=by unfold t;clear * - w0;omega
  clear * - kcap Rlo' gateI an ln en v0 hCap t0
  omega
 obtain ⟨ts,ru⟩:=A.companion_T_degree39 B Rn Tn Φn norm large
 have tr:=Cp60.exactT A Rn Tn norm large ts
 obtain ⟨c,V,W,cp⟩:=Cp60.native A p0 qn r p2 q2 r2 Rn Tn norm tr bn width
 have total:=Companion32.total A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap primitive c.route V (cp.old B)
 have bill:=Cp60.collect A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap primitive cp
 have bill61:=Cp60.collect61 A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap primitive cp
 have bill62:=Cp60.collect62 A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap primitive cp
 obtain ⟨flag,active,bill63,bill64,bill65,bill66,bill66b,bill67b,flat,pure,fine,even,bill67,bill68,bill69,bill70,bill71⟩:=Cp60.collect63 A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap primitive cp
 have eqd:=Cp60.distance_eq A p0 qn r p2 q2 r2 norm φ fdeg qdeg
 have plus:=Cp60.pay63 c flag active flat pure fine even (k-4*(D.n3:ℤ)) (-spatialDegree (nativeShiftedQuotient s q r)) pole a d₂ d₁ z l D.n1 dy ρ D.n3 (NativeAlphaData.bound4 D s) dz e φ h dp (spatialDegree T) (Cp60.height A) (Cp60.distance A) (B6407H16Total.nativeExceptional D:ℤ) ((AlphaTerminalLog6430.narrowSites65 D).card:ℤ)
   (spatialDegree V) bill bill61 bill62 bill63 bill64 bill65 bill66 bill66b bill67 bill68 bill69 bill70 bill71 bill67b cp.vc (by
    intro hv
    have step:=cp.pb hv
    change 2*spatialDegree V≤4*spatialDegree T+max (k-2*(d₁+2*dy)-2*ρ) (2*Cp60.height A) at step
    rw[←fdeg] at step
    clear * - step
    omega) (fun g=>Cp60.height_zero B (cp.same.mp g)) (Cp60.height_bound A bn) tr eqd
 refine companion_projection6430 t l D.n3 z D.n0 D.n1 a h k e ε φ ρ d₁ dy dz d₂ dp fo
  (NativeAlphaData.bound4 D s) pole (B6407H16Total.nativeExceptional D) ((AlphaTerminalLog6430.narrowSites65 D).card:ℤ) (by positivity) (by unfold z;positivity) (zCap.trans aCap) zCap qcap (by positivity) (by positivity)
  (by positivity) (by simp[l]) (by unfold dz;positivity) (by unfold dy;positivity)
  aCap hCap (le_max_left _ _)
  kcap phiCap fdeg poleBudget degreeBudget comp polar.1 polar.2 rfl
  (A.second_plane_degree_cap bn qn Rn p2 q2 width) Rlo' extra den ru short46 a4 eft qat pb72 nq72 sh o22n ?_
 by_cases Pzero:A.P=0
 ·left
  have inf:=A.second_phi_cross_zero_infinity B Pzero Φn bn qn r p2 q2 r2 width norm
  change -2*spatialDegree (A.secondPhi B)=2*(524288+d₁+dy)-e at inf
  refine ⟨A.source_balance48 B bn Pzero,(A.second_phi_cross_zero B Pzero Φn).2.2.2,by linarith only[inf,poleLower],?_,?_,(total.2 Pzero).2.1,?_⟩
  ·have f: -3*spatialDegree (nativeShiftedQuotient s q r)+18*pole+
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
    change 0≤10*(k-4*(D.n3:ℤ))-2*(-spatialDegree (nativeShiftedQuotient s q r))-7*pole+3*a+
     5*d₂-3*d₁-2*z+33*l-4*(D.n1:ℤ)+2*dy+(((NativeAlphaData.bound4 D s-2097152)/2+
     2*spatialDegree T)/2+7)+ρ+2*(D.n3:ℤ) at row
    change 0≤8*(k-4*(D.n3:ℤ))-(-spatialDegree (nativeShiftedQuotient s q r))-4*pole+4*a+4*d₂-3*d₁-2*z+26*l-8*(D.n1:ℤ)+2*dy+2*ρ+2*(((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T)/2+7) at fresh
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
    ·change 0≤4*(k-4*(D.n3:ℤ))-2*(-spatialDegree (nativeShiftedQuotient s q r))+a-z+14*l+dy+
      2*(((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T)/4) at add43
     linarith only[add43,lo]
    ·change 0≤10*(k-4*(D.n3:ℤ))-3*(-spatialDegree (nativeShiftedQuotient s q r))+6*a+2*d₂-4*z+36*l-13*(D.n1:ℤ)+5*dy+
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
    change 0≤9*(k-4*(D.n3:ℤ))-(-spatialDegree (nativeShiftedQuotient s q r))-2*pole+3*a+3*d₂-2*d₁-z+33*l-5*(D.n1:ℤ)+dy+
     8*(((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T)/4) at aux40
    change 0≤6*(k-4*(D.n3:ℤ))-pole+2*a+23*l-5*(D.n1:ℤ)+
     7*(((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T)/4)+((B6407H16Total.nativeExceptional D:ℤ)+D.n3) at row
    change 0≤6*(k-4*(D.n3:ℤ))-3*pole+2*a+d₂+22*l-4*(D.n1:ℤ)+
     5*(((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T)/4) at add45
    change 0≤27*(k-4*(D.n3:ℤ))-(-spatialDegree (nativeShiftedQuotient s q r))-6*pole+9*a+6*d₂-3*d₁-5*z+86*l+28*(((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T)/4) at fresh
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
    change 0≤12*(k-4*(D.n3:ℤ))-(-spatialDegree (nativeShiftedQuotient s q r))-6*pole+4*a-d₁-z+40*l-3*(D.n1:ℤ)+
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
    simp only[Companion32.extra53,ite_true,Companion32.secondCap53,Companion32.Route.cap] at fresh
    linarith only[fresh,lo]
   | logarithm=> exact Or.inr (Or.inr (Or.inr ⟨newCost,row⟩))
 ·right
  have degP:2*dp+d₁+1≤ a+h:=by
   have hb:=A.first_cross_degree bn Pzero
   unfold a h dp d₁
   linarith only[hb]
  have cross38:=A.cross_degree_split6438 B bn Pzero
  have odd:d₂≤fo:=by
   change fo=d₂+2*(B.den.natDegree:ℤ) at od
   omega
  refine ⟨degP,?_,odd,?_,cross38,A.first_plane_degree_cap bn qn Pzero Rn p2 q2 width On,?_,?_⟩
  ·have f: -2*spatialDegree (nativeShiftedQuotient s q r)+2*pole ≤
     4*k+dp+d₂+14*l-16*(D.n3:ℤ):=finite.1 Pzero
   linarith only[loss,f]
  ·rw[loss]
   exact total.1 Pzero
  ·have split:=A.split_infinity_6434 B Rn Tn Φn norm large
   change fo=d₂+2*(B.den.natDegree:ℤ) at od
   rcases split with left|right
   ·exact Or.inl (by linarith only[poleLower,od,left])
   ·exact Or.inr (by linarith only[poleLower,right])
  ·obtain ⟨route,prod39,paid,paidB⟩:=Companion35.total A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width
    cap primitive Pzero
   rw[loss]
   exact ⟨paidB,paid,plus.2 (by cases g:c.zero;exact rfl;exact False.elim (Pzero (cp.same.mp g)))⟩
end
end
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
