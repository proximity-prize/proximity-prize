import ProximityPrize.SubmissionBinaryLower.NativeAlphaCompanionFinite6407
import ProximityPrize.SubmissionBinaryLower.NativeCompanionQuotient6435
set_option Elab.async false

set_option linter.all false

section
set_option maxHeartbeats 1000000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion35
variable {o g a h y m k Q l R T θ G j d «Z» π₀ zd i e P:ℤ}
local notation "Rows" => AlphaCompanionOrderRows o g a h y m k Q l R T θ G j d «Z» π₀ zd i e
section
theorem pole_far48 (gp:0≤ G) (g0:0≤ g)
  (hm:0≤ m) (mt:m≤2*θ) (wk:θ=o+2*g)
  (hi:0≤ i∧i≤ e∧e≤1) (ha:0≤ a) (hh: -i≤ h) (hj:j=0∨j=1)
  (ho:o=2*d+j) (hk:2*((m+1)/2)-2*i≤ k)
  (hZ:«Z»≤-G-T) (ht:T+k+3*i≥0)
  (cl:l≤2*m-θ+2*i)
  (ps:0≤ P+d) (pd:d≤ P)
  (pp:g-i-R-(max 0 (θ-(m+1)/2-h-i)+1)/2≤P)
  (fct:2*o≤ a+h∧a+h≤2*o+1) (pq:(P+d)%2=0) (par:l%2=j)
  (polar:θ-m-i-a=2*R)
  (pa:o+g-a-R-(max 0 (θ-(m+1)/2-a)+1)/2≤d+2*G)
  (sharp:0< g→m+i-e≤ a+2*(d+2*G))
  (fact:a+h=2*o+y) (nd:e=1→y=(if 0< g then 1 else 0)∧j=(if 0< G then 1 else 0))
  (active:θ-m<(m+1)/2):
  0≤4*k-l-4*«Z»+a+d-a%2+14*i+P:=by
 by_contra! loss
 have force:4*G+P+d+a-a%2<2*m-θ:=by clear * - loss hZ ht cl;omega
 have apr:a%2≤ a:=by clear * - ha;omega
 let δ:=θ-(m+1)/2
 let L:=(max 0 (δ-a)+1)/2
 let M:=(max 0 (δ-h-i)+1)/2
 have d0:0≤δ:=by unfold δ;clear * - mt;omega
 have base:m+i+j-a-2*L≤4*G:=by
  unfold L δ;clear * - pa wk ho polar;omega
 have alt:m+a-i-j-2*M≤2*P+2*d:=by
  unfold M δ;clear * - pp wk ho polar;omega
 have lim:2*M≤δ+1∧2*M≤2*δ:=by unfold M;clear * - hh d0;omega
 have bal:4*d≤a+h-2*j:=by clear * - fct ho;omega
 have ev:(m+i+j-a)%2=0:=by clear * - polar wk ho;omega
 have div:θ=(m+1)/2+δ:=by unfold δ;omega
 have tighten:m+i-e≤a+2*d+4*G∨g=0:=by
  by_cases zero:g=0
  ·exact .inr zero
  ·have h:=sharp (by omega)
   left;clear * - h;omega
 clear pa pp sharp
 by_cases big:δ≤ a
 ·have l0:L=0:=by unfold L;clear * - big;omega
  clear * - l0 div force ev hi hj base alt d0 lim apr pq ha
  grind (liaSteps:=1800) -ring
 ·have l0:2*L≤δ-a+1:=by unfold L;clear * - big;omega
  by_cases zero:g=0
  ·clear * - big wk ho zero force g0 base l0 pd apr div hi ha
   omega
  have ndg:0< g:=by clear * - g0 zero;omega
  have f1:m+i-e≤ a+2*d+4*G:=tighten.resolve_right zero
  have mh:2*M≤δ-h-i+1∨M=0:=by unfold M;clear * - δ h i;omega
  rcases mh with pos|none
  ·have td:m+2*δ≤2*θ:=by clear * - div;omega
   have h1:e=1:=by
    have gap:2*i+j+δ+1≤2*e+2*(a%2):=by
     linarith only[f1,force,alt,pos,bal,td]
    clear * - gap hi big ha hj;omega
   obtain ⟨y1,j1⟩:=nd h1
   rw[if_pos ndg] at y1
   have bal1:4*d+1=a+h-2*j:=by clear * - ho y1 fact;omega
   have v:j=0∧a=1∧δ=2∧m%2=0∧i=0:=by
    have gap:2*i+j+2*θ-m-δ+2≤2*e+2*(a%2):=by
     linarith only[f1,force,alt,pos,bal1]
    clear * - gap hi big div ha hj h1;omega
   have z0:G=0:=by clear * - v j1 gp;split at j1<;>omega
   clear * - v l0 base z0 active div
   omega
  ·have ce:a=0∧i=0∧j=0∧m%2=0∧2*L=δ+1∧2*(P+d)=m:=by
    clear * - l0 div force hi hj base alt d0 apr pq ha none
    omega
   clear * - ce ho wk div pq
   omega
end
section
theorem pole_near48 (lo:a≤2*o+1+i) (ha:0≤ a) (hm:0≤ m) (hi:0≤ i∧i≤ e∧e≤1)
  (tq:m≤2*θ) (wk:θ=o+2*g) (g0:0≤ g) (hd:o=2*d+j)
  (hj:j=0∨j=1) (hk:2*((m+1)/2)-2*i≤ k)
  (pl:min ((m+1)/2) (θ-m)-i≤a+2*R)
  (ps:d≤ P) (cl:l≤max 0 (2*m-θ)+2*i)
  (cap:4*«Z»≤4*m+4*i∨4*«Z»≤2*m+a+3*i+1-j) (ps0:0≤ P+d)
  (nr:«Z»≤-R) (hh: -i≤ h) (pp:g-i-R-(max 0 (θ-(m+1)/2-h-i)+1)/2≤P) (pq:(P+d)%2=0) (par:l%2=j) (pos:0< «Z»):
  0≤4*k-l-4*«Z»+a+d-a%2+14*i+P:=by
 by_contra! loss
 have apr:a%2≤ a:=by clear * - ha;omega
 have z:a+2*R≤ a-2*«Z»:=by clear * - nr;omega
 have nr0:=nr
 have w:(m+1)/2-i≤ a-2*«Z»∨θ-m-i≤ a-2*«Z»:=by clear * - pl z;omega
 clear pl z
 have weak:0≤2*m-θ∨l≤2*i:=by clear * - cl;omega
 have act:0≤2*m-θ∧l≤2*m-θ+2*i:=by
  rcases weak with sc|sc
  ·clear * - sc cl;omega
  ·by_cases s:0≤2*m-θ
   ·clear * - s cl;omega
   exfalso
   clear * - loss cap tq apr ps0 hk hm cl hi hj hd lo ps par pos sc s wk g0
   rcases cap with q|q<;>omega
 clear cl weak
 rcases cap with cap|cap
 ·have gain:a+d+P-a%2<2*m-θ:=by clear * - loss act hk cap;omega
  rcases w with w|w
  ·clear * - loss act hk gain w hm tq hi ps0 apr;omega
  ·have dd:θ=1∧i=0∧P+d=0∧a=3∧g=0:=by
    clear * - loss act hk w lo hd hj hi wk g0 ps0 hm tq gain apr
    omega
   have root:P≤0∧2≤ «Z»:=by
    clear * - dd hm tq wk hd hj loss act hk;omega
   clear * - root pp dd hh hm w tq gain nr0
   omega
 ·clear * - loss cap tq apr ps0 hk hm act hi hj hd lo ps par pos wk g0
  omega
end
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion35
end
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion35
variable {o g a h y m k Q l R T θ G j d «Z» π₀ zd i e P:ℤ}
local notation "Rows" => AlphaCompanionOrderRows o g a h y m k Q l R T θ G j d «Z» π₀ zd i e
theorem location48 (p:Rows) (g0:0≤ g) (gp:0≤ G)
  (te:T+k+3*i≥0) (pd:d≤ P) (ps:0≤ P+d) (pq:(P+d)%2=0)
  (pp:g-i-R-(max 0 (θ-(m+1)/2-h-i)+1)/2≤P)
  (par:l%2=j) (nd:e=1→y=(if 0< g then 1 else 0)∧j=(if 0< G then 1 else 0)) (sharp:0< g→m+i-e≤ a+2*Q):
  0≤4*k-l-4*«Z»+a+d-a%2+14*i+P:=by
 have hk:=p.determinant
 have cl:=p.companion
 have hm:=p.plane
 have mt:=p.plane_upper
 have hj:=p.second_source
 have hh:=p.middle
 have hi:0≤ i∧i≤ e∧e≤1:=by have:=p.site;omega
 have wk:=p.wronskian
 have hd:=p.second_factor
 have lo:a≤2*o+1+i:=by have:=p.factor;have hy:=p.source;omega
 have ha:=p.leading
 have apr:a%2≤ a:=by clear * - ha;omega
 by_cases z:«Z»≤0
 ·clear * - hk cl hm mt hi z ps apr;omega
 have cap:4*«Z»≤4*m+4*i∨4*«Z»≤2*m+a+3*i+1-j:=by
  have q:=(p.second_companion (by omega)).2
  have qt:=p.quartic
  have den:=p.denominator
  have tt:=p.fourth
  have hs:=p.site
  clear * - q qt den tt hs hj hm hh
  omega
 by_cases nr:«Z»≤-R
 ·exact pole_near48 lo ha hm hi mt wk g0 hd hj hk p.polar_lower pd cl cap ps nr hh pp pq par (by omega)
 have far0:«Z»≤-G-T:=by
  have q:=(p.second_companion (by omega)).1
  have den:=p.denominator
  clear * - q nr den
  omega
 by_cases sm:l≤2*i
 ·clear * - far0 gp ps sm te apr;omega
 have act:l≤2*m-θ+2*i:=by clear * - sm cl;omega
 have pa:=p.leading_odd
 rw[p.second_wronskian] at pa sharp
 by_cases active:θ-m<(m+1)/2
 swap
 ·by_contra! loss
  have force:4*G+P+d+a-a%2<2*m-θ:=by clear * - loss far0 te act;omega
  have pos:0< g:=by clear * - force wk hd hj active g0 pd gp apr hm sm act;omega
  have r:=sharp pos
  have hit:e=1∧i=0∧j=1∧G=0:=by
   clear * - force r wk hd hj active ha pos pd gp apr hm sm act hi ps pq
   omega
  have n:=(nd hit.1).2
  clear * - hit n;split at n<;>omega
 exact pole_far48 gp g0 hm mt wk hi ha hh hj hd hk far0 te (by omega)
  ps pd pp (by have:=p.factor;have hy:=p.source;omega) pq par (p.polar active) pa sharp p.factor nd active
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion35
end
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion35
section
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 1600000
set_option maxRecDepth 6400
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
local notation "∂" => rationalDerivative
local notation "deg" => spatialDegree
attribute [local irreducible] Ndom
def score (_route:Case) (k l pole₀ a d _o z i _b P _V:ℤ):ℤ:=
 6*k-2*l-6*pole₀+a+3*d-z+22*i+3*P
def scoreB (route:Case) (k l pole₀ a d o z i b P V:ℤ):ℤ:=
 4*k-l-4*pole₀+a+3*d-o-z+14*i+P
private theorem add54 {o g a h y m k Q l R T θ g₁ j d z₀ π₀ zd i e P:ℤ}
  (p:AlphaCompanionOrderRows o g a h y m k Q l R T θ g₁ j d z₀ π₀ zd i e)
  (g0:0≤ g) (gp:0≤ g₁)
  (te:T+k+3*i≥0) (pd:d≤ P) (ps:0≤ P+d)
  (pp:g-i-R-(max 0 (θ-(m+1)/2-h-i)+1)/2≤P)
  (par:l%2=j) (sharp:0< g→m+i-e≤ a+2*Q):
  0≤2*k-l-2*z₀+o+8*i+2*P:=by
 have hk:=p.determinant
 have cl:=p.companion
 have hm:=p.plane
 have mt:=p.plane_upper
 have hj:=p.second_source
 have hh:=p.middle
 have hi:0≤ i∧i≤ e∧e≤1:=by have:=p.site;omega
 have wk:=p.wronskian
 have hd:=p.second_factor
 have ha:=p.leading
 have hy:=p.source
 have hf:=p.factor
 by_cases z:z₀≤0
 ·clear * - hk cl hm mt hi z ps hd hj;omega
 by_cases nr:z₀≤-R
 ·by_cases sm:l≤2*i
  ·have b:=p.polar_lower
   clear * - hh hf hm mt hk hy hd b par pd nr sm hi;omega
  clear * - hk cl hm mt hy hj hd ha hh hf wk pp ps pd hi nr sm
  omega
 have far:z₀≤-g₁-T:=by
  have q:=(p.second_companion (by omega)).1
  have den:=p.denominator
  clear * - q nr den;omega
 by_cases sm:l≤2*i
 ·clear * - far gp ps sm te hd hj;omega
 have act:l≤2*m-θ+2*i:=by clear * - sm cl;omega
 have sh:g≤0∨m+i-e≤a+2*Q:=or_iff_not_imp_left.mpr fun h=>sharp (lt_of_not_ge h)
 have hp:=p.second_wronskian
 by_cases active:θ-m<(m+1)/2
 ·have rr:=p.polar active
  have odd:=p.leading_odd
  clear * - far hi ha hh hf wk mt act hy hj hd hp rr odd te sh pp active
  omega
 clear * - far hi hh hf wk act hy hp gp te sh pd ps active g0 ha hi
 omega
private theorem sourceParity53 {k l r a d i P j o:ℤ}
  (gain:0≤4*k-l-4*r+a+d-a%2+14*i+P)
  (pe:(P+d)%2=0) (par:l%2=j) (fact:o=2*d+j):
  0≤4*k-l-4*r+a+3*d-o-a%2+14*i+P:=by
 omega
theorem site {D:KerD45Data} {s:KerD45Syzygy D}
  {p q:K[X]} {R T:E} (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0) (r:K[X])
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (Rn:R≠0) (Tn:T≠0) (Φn:A.secondPhi B≠0)
  (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<518751)
  (cap: ∀ i,D.k i≤3)
  (primitive: ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) (Pn:A.P≠0) (x:L):
  let k:=ord x (ext (nativeDeterminantValue p q r))-4*alphaThreeCredit D x
  let l:= -ord x (ext (nativeShiftedQuotient s q r))
  let pole₀:=max 0 (-ord x (ext (A.secondPhi B)))
  let i:=squarePolarAllowance D x
  let a:=ord x (ext (planeMap (D.gj 2)))
  let d:=ord x (ext B.next)
  let o:=ord x (ext A.layer.next)
  let b:=orderOneCredit D x
  let g:=ord x (ext (planeMap A.G))
  let θ:=ord x (ext (planeMap q))
  ∀ (t:Case) (v:ℤ),k%2=0 →
   t.point k θ a g (ord x (ext R)) (ord x (ext T)) v →
   0≤score t k l pole₀ a d o (a%2) i b (ord x (ext A.P)) v ∧
   0≤scoreB t k l pole₀ a d o (a%2) i b (ord x (ext A.P)) v:=by
 obtain ⟨e,m,piBound,data,_,_,sharp41,_,pay,node,boost⟩:=native_alpha_companion_order_rows40 A B p0 bn qn r p2 q2 r2
  Rn Tn Φn norm width cap primitive x
 have phin:=(_root_.map_ne_zero ext).mpr (A.phi_ne r p0 p2 q2 r2 norm)
 have ueq:=congrArg ext (A.shifted_eq r p2 q2 r2 norm)
 rw[map_mul,map_pow] at ueq
 have uord:=congrArg (ord x) ueq
 rw[ord_mul x ((_root_.map_ne_zero ext).mpr A.layer.next_ne) (pow_ne_zero 2 phin),ord_pow x phin] at uord
 have bs:=one_allowance6430 D x
 have fact:=data.second_factor
 have src:=data.second_source
 have g0:0≤ord x (ext (planeMap A.G)):=by rw[extended_polynomial_order];positivity
 have par:(-ord x (ext (nativeShiftedQuotient s q r)))%2 =
   ord x (ext (planeMap (alphaY (C A.eta) B.num B.den))):=by
  clear * - fact src uord
  omega
 have cross:=A.cross_eq B
 have Wn:ext (planeMap (A.cross B))≠0:=by
  intro z
  have aux:=congrArg ext cross
  simp only[map_mul,map_pow,z,zero_pow (by decide:(2:ℕ)≠0),mul_zero] at aux
  exact (_root_.map_ne_zero ext).mpr Pn aux
 have order:ord x (ext A.P)=ord x (ext B.next)+2*ord x (ext (planeMap (A.cross B))):=by
  have h:=congrArg ext cross
  simp only[map_mul,map_pow] at h
  rw[h,ord_mul x ((_root_.map_ne_zero ext).mpr B.next_ne) (pow_ne_zero _ Wn),ord_pow x Wn]
  rfl
 have pos:0≤ord x (ext (planeMap (A.cross B))):=by rw[extended_polynomial_order];positivity
 have g1:0≤ord x (ext (planeMap (A.secondG B))):=by
  rw[extended_polynomial_order];positivity
 have nn:=A.cross_order_nonnegative bn x Pn
 have f0:=(A.factor_orders bn x).1
 have te:ord x (ext T)+(ord x (ext (nativeDeterminantValue p q r))-4*alphaThreeCredit D x)+
   3*squarePolarAllowance D x≥0:=by
  have low:=native_general_T_place_no_a_three s p0 bn p q r qn p2 q2 r2 R T Tn norm cap x
  change max 0 (-ord x (ext T))+4*alphaThreeCredit D x ≤
   ord x (ext (nativeDeterminantValue p q r))+3*squarePolarAllowance D x at low
  clear * - low
  omega
 dsimp only
 intro t v ke pt
 have pe:(ord x (ext A.P)+ord x (ext B.next))%2=0:=by clear * - order;omega
 have ps:0≤ord x (ext A.P)+ord x (ext B.next):=by
  have low:0≤squarePolarAllowance D x∧squarePolarAllowance D x≤1:=by
   unfold squarePolarAllowance;split<;>omega
  clear * - fact f0 nn src pe low
  omega
 have pd:ord x (ext B.next)≤ord x (ext A.P):=by clear * - order pos;omega
 have gain:=location48 data g0 g1 te pd ps pe (pay Pn) par node sharp41
 have gB:=sourceParity53 gain pe par fact
 have up:=add54 data g0 g1 te pd ps (pay Pn) par sharp41
 refine ⟨?_,gB⟩
 unfold score
 linarith only[gB,up]
end
section
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 4900
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
private theorem nz (p:K[X]) (pn:p≠0):planeMap p≠0 :=
 fun z => pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
attribute [local irreducible] Ndom
private noncomputable def support (u:G):Finset L :=
 (ratModel u).num.roots.toFinset∪(ratModel u).denom.roots.toFinset
private theorem sum_extension (u:E) (un:u≠0) (s:Finset L) (h:support (ext u)⊆s) :
  (∑ x∈s,ord x (ext u))=spatialDegree u:=by
 rw[sum_ord_eq_intDegree _ _ (Finset.subset_union_left.trans h) (Finset.subset_union_right.trans h)]
 exact spatialDegree_extend jK u un
theorem total {D:KerD45Data} {s:KerD45Syzygy D}
  {p q:K[X]} {R T:E} (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0) (r:K[X])
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (Rn:R≠0) (Tn:T≠0) (Φn:A.secondPhi B≠0)
  (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<518751)
  (cap:∀ i,D.k i≤3)
  (primitive:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) (Pn:A.P≠0) :
  let k:=spatialDegree (nativeDeterminantValue p q r)-4*(D.n3:ℤ)
  let l := -spatialDegree (nativeShiftedQuotient s q r)
  let pole:ℤ:=A.secondPhiPoleDegree B
  let i:ℤ:=(D.n0+D.n1:ℕ)
  let a:ℤ:=(D.gj 2).natDegree
  let d:=spatialDegree B.next
  let o:=spatialDegree A.layer.next
  let b:ℤ:=D.n1
  let z:ℤ:=(B6407ScaledShearPullback.denominator (D.gj 2)).natDegree
  ∃ t:Case,(t=.logarithm → rationalDerivative (ext R*ext T)=0)∧0 ≤ score t k l pole a d o z i b (spatialDegree A.P)
   (t.cap (NativeAlphaData.bound4 D s-2097152)) ∧
   0 ≤ scoreB t k l pole a d o z i b (spatialDegree A.P)
   (t.cap (NativeAlphaData.bound4 D s-2097152)):=by
 obtain ⟨t,v,vn,prod,bound,vpoint⟩:=normalized35 A p0 qn r p2 q2 r2 Rn Tn norm
 let k:=nativeDeterminantValue p q r
 let u:=nativeShiftedQuotient s q r
 let a:=planeMap (D.gj 2)
 let Φ:=ext (A.secondPhi B)
 let pΦ:=(ratModel Φ).denom.roots.toFinset
 let S₁:=support (ext k)∪support (ext u)
 let S₂:=support (ext B.next)∪(support (ext A.P)∪support (ext a))
 let lead:=((D.gj 2).map jK).roots.toFinset
 let S₃:=(pΦ∪alphaThreeSites D)∪((orderOneSites D∪lead)∪support (ext A.layer.next))
 let S₄:=support v
 let set:=(S₁∪S₂)∪(S₃∪S₄)
 have ck:support (ext k)⊆set :=
  Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left)
 have cu:support (ext u)⊆set :=
  Finset.subset_union_right.trans (Finset.subset_union_left.trans Finset.subset_union_left)
 have cf:support (ext B.next)⊆set :=
  Finset.subset_union_left.trans (Finset.subset_union_right.trans Finset.subset_union_left)
 have cp:support (ext A.P)⊆set:=Finset.subset_union_left.trans
  (Finset.subset_union_right.trans (Finset.subset_union_right.trans Finset.subset_union_left))
 have ca:support (ext a)⊆set:=Finset.subset_union_right.trans
  (Finset.subset_union_right.trans (Finset.subset_union_right.trans Finset.subset_union_left))
 have c₃:S₃⊆set:=Finset.subset_union_left.trans Finset.subset_union_right
 have c₄:S₄⊆set:=Finset.subset_union_right.trans Finset.subset_union_right
 have cv:support v⊆set:=c₄
 have ct:pΦ⊆set:=Finset.subset_union_left.trans (Finset.subset_union_left.trans c₃)
 have cc:alphaThreeSites D⊆set:=Finset.subset_union_right.trans (Finset.subset_union_left.trans c₃)
 have co:orderOneSites D∪lead⊆set:=Finset.subset_union_left.trans (Finset.subset_union_right.trans c₃)
 have cl:support (ext A.layer.next)⊆set:=Finset.subset_union_right.trans (Finset.subset_union_right.trans c₃)
 have ks:=sum_extension k (native_determinant_nonzero s p q r p2 q2 r2) set ck
 have us:=sum_extension u (native_shifted_quotient_nonzero s p0 q r q2 r2) set cu
 have fs:=sum_extension B.next B.next_ne set cf
 have ts:=sum_neg_ord_eq_denom_degree Φ set ct
 have three:=sum_three_credit D cap set cc
 have slots:=sum_allowance_le D set
 have point (x:L):=site A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap primitive Pn x
 have asum:=sum_extension a (nz _ D.g2_ne_zero) set ca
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
  rw[extended_polynomial_order]; omega
 let b:=orderOneCredit D
 have bs:(∑ x∈set,b x)=(D.n1:ℤ):=sum_one_credit D set (Finset.subset_union_left.trans co)
 have ls:=sum_extension A.layer.next A.layer.next_ne _ cl
 let pole (x:L):=((-ord x Φ).toNat:ℤ)
 have zs:(∑ x∈set,pole x)=((A.secondPhiPoleDegree B):ℤ):=by
  dsimp only[pole]
  rw[← Nat.cast_sum,ts]
  rfl
 have pn (x:L):pole x=max 0 (-ord x Φ):=by dsimp only[pole]; omega
 let val (x:L):=ord x (ext k)-4*alphaThreeCredit D x
 have vs:(∑ x∈set,val x)=spatialDegree k-4*(D.n3:ℤ):=by
  dsimp only[val]
  rw[Finset.sum_sub_distrib,← Finset.mul_sum,ks,three]
 refine ⟨t,prod,?_⟩
 have ps:=sum_extension A.P Pn _ cp
 have dv:(∑ x∈set,ord x v)=spatialDegree v :=
  sum_ord_eq_intDegree v set (Finset.subset_union_left.trans cv) (Finset.subset_union_right.trans cv)
 have row (x:L) (_:x∈set) :
   0 ≤ score t (val x) (-ord x (ext u)) (pole x) (ord x (ext a)) (ord x (ext B.next))
    (ord x (ext A.layer.next)) (odd x) (squarePolarAllowance D x) (b x)
    (ord x (ext A.P)) (ord x v) ∧
   0 ≤ scoreB t (val x) (-ord x (ext u)) (pole x) (ord x (ext a)) (ord x (ext B.next))
    (ord x (ext A.layer.next)) (odd x) (squarePolarAllowance D x) (b x)
    (ord x (ext A.P)) (ord x v):=by
  obtain ⟨ke,pt⟩:=vpoint x
  rw[pn]
  exact point x t _ ke pt
 have total:=Finset.sum_nonneg (fun x hx => (row x hx).1)
 have totalB:=Finset.sum_nonneg (fun x hx => (row x hx).2)
 change 0 ≤ score t (spatialDegree k-4*(D.n3:ℤ)) (-spatialDegree u) (A.secondPhiPoleDegree B)
  (D.gj 2).natDegree (spatialDegree B.next) (spatialDegree A.layer.next) z
  ((D.n0+D.n1:ℕ):ℤ) (D.n1:ℤ) (spatialDegree A.P)
  (t.cap (NativeAlphaData.bound4 D s-2097152)) ∧
   0 ≤ scoreB t (spatialDegree k-4*(D.n3:ℤ)) (-spatialDegree u) (A.secondPhiPoleDegree B)
  (D.gj 2).natDegree (spatialDegree B.next) (spatialDegree A.layer.next) z
  ((D.n0+D.n1:ℕ):ℤ) (D.n1:ℤ) (spatialDegree A.P)
  (t.cap (NativeAlphaData.bound4 D s-2097152))
 cases t <;>
  simp only[score,scoreB,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_neg_distrib,
   ← Finset.mul_sum,vs,us,zs,asum',fs,ls,osum,bs,ps,dv] at total totalB ⊢ <;>
  constructor<;>linarith only[total,totalB,slots,bound]
