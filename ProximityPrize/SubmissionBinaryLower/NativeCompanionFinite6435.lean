import ProximityPrize.SubmissionBinaryLower.NativeAlphaCompanionFinite6407
import ProximityPrize.SubmissionBinaryLower.NativeCompanionQuotient6435
local notation "OB" a:arg => (by clear * - a;omega)
local notation "OC" a:arg b:arg => (by clear * - a b;omega)
set_option Elab.async false
set_option linter.all false
section
set_option maxHeartbeats 1000000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.ubQ.u9S
variable {o g a h y m k Q l R T θ G j d «Z» KZ zd i e P:ℤ}
local notation "Rows" => BL7 o g a h y m k Q l R T θ G j d «Z» KZ zd i e
section
theorem R9p (gp:0<=G) (g0:0<=g)
  (hm:0<=m) (mt:m<=2*θ) (wk:θ=o+2*g)
  (hi:0<=i/\i<=e/\e<=1) (ha:0<=a) (hh: -i<=h) (hj:j=0\/j=1)
  (ho:o=2*d+j) (hk:2*((m+1)/2)-2*i<=k)
  (hZ:«Z»<=-G-T) (ht:T+k+3*i>=0)
  (cl:l<=2*m-θ+2*i)
  (ps:0<=P+d) (pd:d<=P)
  (pp:g-i-R-(max 0 (θ-(m+1)/2-h-i)+1)/2<=P)
  (fct:2*o<=a+h/\a+h<=2*o+1) (pq:(P+d)%2=0) (par:l%2=j)
  (polar:θ-m-i-a=2*R)
  (pa:o+g-a-R-(max 0 (θ-(m+1)/2-a)+1)/2<=d+2*G)
  (WW:0<g→m+i-e<=a+2*(d+2*G))
  (fact:a+h=2*o+y) (nd:e=1->y=(if 0<g then 1 else 0)/\j=(if 0<G then 1 else 0))
  (active:θ-m<(m+1)/2):
  0<=4*k-l-4*«Z»+a+d-a%2+14*i+P:=by
 by_contra! XC
 have force:4*G+P+d+a-a%2<2*m-θ:=by clear * - XC hZ ht cl;omega
 have apr:a%2<=a:=OB ha
 let δ:=θ-(m+1)/2
 let L:=(max 0 (δ-a)+1)/2
 let M:=(max 0 (δ-h-i)+1)/2
 have d0:0<=δ:=by unfold δ;clear * - mt;omega
 have base:m+i+j-a-2*L<=4*G:=by
  unfold L δ;clear * - pa wk ho polar;omega
 have alt:m+a-i-j-2*M<=2*P+2*d:=by
  unfold M δ;clear * - pp wk ho polar;omega
 have lim:2*M<=δ+1/\2*M<=2*δ:=by unfold M;clear * - hh d0;omega
 have bal:4*d<=a+h-2*j:=OC fct ho
 have ev:(m+i+j-a)%2=0:=by clear * - polar wk ho;omega
 have div:θ=(m+1)/2+δ:=by unfold δ;omega
 have K4:m+i-e<=a+2*d+4*G\/g=0:=by
  by_cases zero:g=0
  .exact .inr zero
  .have h:=WW (by omega)
   left;clear * - h;omega
 clear pa pp WW
 by_cases Qm:δ<=a
 .have l0:L=0:=by unfold L;clear * - Qm;omega
  clear * - l0 div force ev hi hj base alt d0 lim apr pq ha
  grind (liaSteps:=1800) -ring
 .have l0:2*L<=δ-a+1:=by unfold L;clear * - Qm;omega
  by_cases zero:g=0
  .clear * - Qm wk ho zero force g0 base l0 pd apr div hi ha
   omega
  have K8:0<g:=OC g0 zero
  have f1:m+i-e<=a+2*d+4*G:=K4.resolve_right zero
  have mh:2*M<=δ-h-i+1\/M=0:=by unfold M;clear * - δ h i;omega
  rcases mh with pos|none
  .have td:m+2*δ<=2*θ:=OB div
   have h1:e=1:=by
    have O1:2*i+j+δ+1<=2*e+2*(a%2):=by
     linarith only[f1,force,alt,pos,bal,td]
    clear * - O1 hi Qm ha hj;omega
   obtain ⟨y1,j1⟩:=nd h1
   rw[if_pos K8] at y1
   have K6:4*d+1=a+h-2*j:=by clear * - ho y1 fact;omega
   have v:j=0/\a=1/\δ=2/\m%2=0/\i=0:=by
    have O1:2*i+j+2*θ-m-δ+2<=2*e+2*(a%2):=by
     linarith only[f1,force,alt,pos,K6]
    clear * - O1 hi Qm div ha hj h1;omega
   have z0:G=0:=by clear * - v j1 gp;split at j1<;>omega
   clear * - v l0 base z0 active div
   omega
  .have ce:a=0/\i=0/\j=0/\m%2=0/\2*L=δ+1/\2*(P+d)=m:=by
    clear * - l0 div force hi hj base alt d0 apr pq ha none
    omega
   clear * - ce ho wk div pq
   omega
end
section
theorem R9q (lo:a<=2*o+1+i) (ha:0<=a) (hm:0<=m) (hi:0<=i/\i<=e/\e<=1)
  (tq:m<=2*θ) (wk:θ=o+2*g) (g0:0<=g) (hd:o=2*d+j)
  (hj:j=0\/j=1) (hk:2*((m+1)/2)-2*i<=k)
  (pl:min ((m+1)/2) (θ-m)-i<=a+2*R)
  (ps:d<=P) (cl:l<=max 0 (2*m-θ)+2*i)
  (Kw:4*«Z»<=4*m+4*i\/4*«Z»<=2*m+a+3*i+1-j) (K2:0<=P+d)
  (nr:«Z»<=-R) (hh: -i<=h) (pp:g-i-R-(max 0 (θ-(m+1)/2-h-i)+1)/2<=P) (pq:(P+d)%2=0) (par:l%2=j) (pos:0<«Z»):
  0<=4*k-l-4*«Z»+a+d-a%2+14*i+P:=by
 by_contra! XC
 have apr:a%2<=a:=OB ha
 have z:a+2*R<=a-2*«Z»:=OB nr
 have K9:=nr
 have w:(m+1)/2-i<=a-2*«Z»\/θ-m-i<=a-2*«Z»:=OC pl z
 clear pl z
 have AHd:0<=2*m-θ\/l<=2*i:=OB cl
 have act:0<=2*m-θ/\l<=2*m-θ+2*i:=by
  rcases AHd with sc|sc
  .exact OC sc cl
  .by_cases s:0<=2*m-θ
   .exact OC s cl
   exfalso
   clear * - XC Kw tq apr K2 hk hm cl hi hj hd lo ps par pos sc s wk g0
   rcases Kw with q|q<;>omega
 clear cl AHd
 rcases Kw with Kw|Kw
 .have APy:a+d+P-a%2<2*m-θ:=by clear * - XC act hk Kw;omega
  rcases w with w|w
  .clear * - XC act hk APy w hm tq hi K2 apr;omega
  .have dd:θ=1/\i=0/\P+d=0/\a=3/\g=0:=by
    clear * - XC act hk w lo hd hj hi wk g0 K2 hm tq APy apr
    omega
   have root:P<=0/\2<=«Z»:=by
    clear * - dd hm tq wk hd hj XC act hk;omega
   clear * - root pp dd hh hm w tq APy K9
   omega
 .clear * - XC Kw tq apr K2 hk hm act hi hj hd lo ps par pos wk g0
  omega
end
end ProximityPrize.SubmissionBinaryLower.ubQ.u9S
end
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.ubQ.u9S
variable {o g a h y m k Q l R T θ G j d «Z» KZ zd i e P:ℤ}
local notation "Rows" => BL7 o g a h y m k Q l R T θ G j d «Z» KZ zd i e
theorem SO1 (p:Rows) (g0:0<=g) (gp:0<=G)
  (te:T+k+3*i>=0) (pd:d<=P) (ps:0<=P+d) (pq:(P+d)%2=0)
  (pp:g-i-R-(max 0 (θ-(m+1)/2-h-i)+1)/2<=P)
  (par:l%2=j) (nd:e=1->y=(if 0<g then 1 else 0)/\j=(if 0<G then 1 else 0)) (WW:0<g→m+i-e<=a+2*Q):
  0<=4*k-l-4*«Z»+a+d-a%2+14*i+P:=by
 have hk:=p.oA
 have cl:=p.ADp
 have hm:=p.Sk
 have mt:=p.AD6
 have hj:=p.ABq
 have hh:=p.middle
 have hi:0<=i/\i<=e/\e<=1:=by have:=p.site;omega
 have wk:=p.tX
 have hd:=p.Zd
 have lo:a<=2*o+1+i:=by have:=p.factor;have hy:=p.source;omega
 have ha:=p.leading
 have apr:a%2<=a:=OB ha
 by_cases z:«Z»<=0
 .clear * - hk cl hm mt hi z ps apr;omega
 have Kw:4*«Z»<=4*m+4*i\/4*«Z»<=2*m+a+3*i+1-j:=by
  have q:=(p.AFy (by omega)).2
  have qt:=p.Uu
  have den:=p.Px
  have tt:=p.mX
  have hs:=p.site
  clear * - q qt den tt hs hj hm hh
  omega
 by_cases nr:«Z»<=-R
 .exact R9q lo ha hm hi mt wk g0 hd hj hk p.AEc pd cl Kw ps nr hh pp pq par (by omega)
 have Ed1:«Z»<=-G-T:=by
  have q:=(p.AFy (by omega)).1
  have den:=p.Px
  clear * - q nr den
  omega
 by_cases sm:l<=2*i
 .clear * - Ed1 gp ps sm te apr;omega
 have act:l<=2*m-θ+2*i:=OC sm cl
 have pa:=p.AJY
 rw[p.ADu] at pa WW
 by_cases active:θ-m<(m+1)/2
 swap
 .by_contra! XC
  have force:4*G+P+d+a-a%2<2*m-θ:=by clear * - XC Ed1 te act;omega
  have pos:0< g:=by clear * - force wk hd hj active g0 pd gp apr hm sm act;omega
  have r:=WW pos
  have UZ:e=1/\i=0/\j=1/\G=0:=by
   clear * - force r wk hd hj active ha pos pd gp apr hm sm act hi ps pq
   omega
  have n:=(nd UZ.1).2
  clear * - UZ n;split at n<;>omega
 exact R9p gp g0 hm mt wk hi ha hh hj hd hk Ed1 te (by omega)
  ps pd pp (by have:=p.factor;have hy:=p.source;omega) pq par (p.polar active) pa WW p.factor nd active
end ProximityPrize.SubmissionBinaryLower.ubQ.u9S
end
namespace ProximityPrize.SubmissionBinaryLower.ubQ.u9S
section
open Polynomial ubl ubY ucB ucP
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
local notation "∂" => Ou
local notation "deg" => Mb
attribute [local irreducible] LY
def score (Kj:Case) (k l ANn a d _o z i _b P _V:ℤ):ℤ:=
 6*k-2*l-6*ANn+a+3*d-z+22*i+3*P
def GZD (kM:Case) (k l ANn a d o z i b P V:ℤ):ℤ:=
 4*k-l-4*ANn+a+3*d-o-z+14*i+P
private theorem K5 {o g a h y m k Q l R T θ KI j d AF7 KZ zd i e P:ℤ}
  (p:BL7 o g a h y m k Q l R T θ KI j d AF7 KZ zd i e)
  (g0:0<=g) (gp:0<=KI)
  (te:T+k+3*i>=0) (pd:d<=P) (ps:0<=P+d)
  (pp:g-i-R-(max 0 (θ-(m+1)/2-h-i)+1)/2<=P)
  (par:l%2=j) (WW:0<g→m+i-e<=a+2*Q):
  0<=2*k-l-2*AF7+o+8*i+2*P:=by
 have hk:=p.oA
 have cl:=p.ADp
 have hm:=p.Sk
 have mt:=p.AD6
 have hj:=p.ABq
 have hh:=p.middle
 have hi:0<=i/\i<=e/\e<=1:=by have:=p.site;omega
 have wk:=p.tX
 have hd:=p.Zd
 have ha:=p.leading
 have hy:=p.source
 have hf:=p.factor
 by_cases z:AF7<=0
 .clear * - hk cl hm mt hi z ps hd hj;omega
 by_cases nr:AF7<=-R
 .by_cases sm:l<=2*i
  .have b:=p.AEc
   clear * - hh hf hm mt hk hy hd b par pd nr sm hi;omega
  clear * - hk cl hm mt hy hj hd ha hh hf wk pp ps pd hi nr sm
  omega
 have X4:AF7<=-KI-T:=by
  have q:=(p.AFy (by omega)).1
  have den:=p.Px
  clear * - q nr den;omega
 by_cases sm:l<=2*i
 .clear * - X4 gp ps sm te hd hj;omega
 have act:l<=2*m-θ+2*i:=OC sm cl
 have sh:g<=0\/m+i-e<=a+2*Q:=or_iff_not_imp_left.mpr fun h=>WW (lt_of_not_ge h)
 have hp:=p.ADu
 by_cases active:θ-m<(m+1)/2
 .have rr:=p.polar active
  have odd:=p.AJY
  clear * - X4 hi ha hh hf wk mt act hy hj hd hp rr odd te sh pp active
  omega
 clear * - X4 hi hh hf wk act hy hp gp te sh pd ps active g0 ha hi
 omega
private theorem K7 {k l r a d i P j o:ℤ}
  (APy:0<=4*k-l-4*r+a+d-a%2+14*i+P)
  (pe:(P+d)%2=0) (par:l%2=j) (fact:o=2*d+j):
  0<=4*k-l-4*r+a+3*d-o-a%2+14*i+P:=by
 omega
theorem site {D:Mt} {s:Ra D}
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
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) (Pn:A.P≠0) (x:L):
  let k:=ord x (ext (udG p q r))-4*udQ D x
  let l:= -ord x (ext (ud5 s q r))
  let ANn:=max 0 (-ord x (ext (A.Akq B)))
  let i:=oM D x
  let a:=ord x (ext (KT (D.gj 2)))
  let d:=ord x (ext B.next)
  let o:=ord x (ext A.Ow.next)
  let b:=uem D x
  let g:=ord x (ext (KT A.G))
  let θ:=ord x (ext (KT q))
  ∀ (t:Case) (v:ℤ),k%2=0 ->
   t.jJ k θ a g (ord x (ext R)) (ord x (ext T)) v ->
   0<=score t k l ANn a d o (a%2) i b (ord x (ext A.P)) v/\
   0<=GZD t k l ANn a d o (a%2) i b (ord x (ext A.P)) v:=by
 obtain ⟨e,m,A2Q,data,_,_,Fnd,_,KX,node,Ov⟩:=Jpe A B p0 bn qn r p2 q2 r2
  Rn Tn Φn norm width Kw ADn x
 have Cmi:=(_root_.map_ne_zero ext).mpr (A.EYc r p0 p2 q2 r2 norm)
 have ueq:=congrArg ext (A.Dzf r p2 q2 r2 norm)
 rw[map_mul,map_pow] at ueq
 have A6w:=congrArg (ord x) ueq
 rw[Tp x ((_root_.map_ne_zero ext).mpr A.Ow.next_ne) (pow_ne_zero 2 Cmi),Vj x Cmi] at A6w
 have bs:=u0v D x
 have fact:=data.Zd
 have src:=data.ABq
 have g0:0<=ord x (ext (KT A.G)):=by rw[ucj];positivity
 have par:(-ord x (ext (ud5 s q r)))%2=
   ord x (ext (KT (ACN (C A.eta) B.num B.den))):=by
  clear * - fact src A6w
  omega
 have AFX:=A.B07 B
 have Wn:ext (KT (A.AFX B))≠0:=by
  intro z
  have aux:=congrArg ext AFX
  simp only[map_mul,map_pow,z,zero_pow (by decide:(2:ℕ)≠0),mul_zero] at aux
  exact (_root_.map_ne_zero ext).mpr Pn aux
 have order:ord x (ext A.P)=ord x (ext B.next)+2*ord x (ext (KT (A.AFX B))):=by
  have h:=congrArg ext AFX
  simp only[map_mul,map_pow] at h
  rw[h,Tp x ((_root_.map_ne_zero ext).mpr B.next_ne) (pow_ne_zero _ Wn),Vj x Wn]
  rfl
 have pos:0<=ord x (ext (KT (A.AFX B))):=by rw[ucj];positivity
 have g1:0<=ord x (ext (KT (A.WT B))):=by
  rw[ucj];positivity
 have nn:=A.G1w bn x Pn
 have f0:=(A.u15 bn x).1
 have te:ord x (ext T)+(ord x (ext (udG p q r))-4*udQ D x)+
   3*oM D x>=0:=by
  have low:=u7t s p0 bn p q r qn p2 q2 r2 R T Tn norm Kw x
  change max 0 (-ord x (ext T))+4*udQ D x<=
   ord x (ext (udG p q r))+3*oM D x at low
  clear * - low
  omega
 dsimp only
 intro t v ke pt
 have pe:(ord x (ext A.P)+ord x (ext B.next))%2=0:=OB order
 have ps:0<=ord x (ext A.P)+ord x (ext B.next):=by
  have low:0<=oM D x/\oM D x<=1:=by
   unfold oM;split<;>omega
  clear * - fact f0 nn src pe low
  omega
 have pd:ord x (ext B.next)<=ord x (ext A.P):=OC order pos
 have APy:=SO1 data g0 g1 te pd ps pe (KX Pn) par node Fnd
 have gB:=K7 APy pe par fact
 have up:=K5 data g0 g1 te pd ps (KX Pn) par Fnd
 refine ⟨?_,gB⟩
 unfold score
 linarith only[gB,up]
end
section
open Polynomial ubl ubY ucB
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
private theorem nz (p:K[X]) (pn:p≠0):KT p≠0:=
 fun z=>pn ((IsFractionRing.injective K[X] E) (by simpa [KT] using z))
attribute [local irreducible] LY
private noncomputable def support (u:G):Finset L:=
 (ratModel u).num.roots.toFinset∪(ratModel u).denom.roots.toFinset
private theorem ujZ (u:E) (un:u≠0) (s:Finset L) (h:support (ext u)⊆s):
  (∑ x∈s,ord x (ext u))=Mb u:=by
 rw[ujp _ _ (Finset.subset_union_left.trans h) (Finset.subset_union_right.trans h)]
 exact uec jK u un
theorem total {D:Mt} {s:Ra D}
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
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) (Pn:A.P≠0):
  let k:=Mb (udG p q r)-4*(D.n3:ℤ)
  let l:= -Mb (ud5 s q r)
  let Qw:ℤ:=A.secondPhiPoleDegree B
  let i:ℤ:=(D.n0+D.n1:ℕ)
  let a:ℤ:=(D.gj 2).natDegree
  let d:=Mb B.next
  let o:=Mb A.Ow.next
  let b:ℤ:=D.n1
  let z:ℤ:=(uby.Px (D.gj 2)).natDegree
  ∃ t:Case,(t=.logarithm ->Ou (ext R*ext T)=0)/\0<=score t k l Qw a d o z i b (Mb A.P)
   (t.Kw (Ym.Aaa D s-2097152))/\
   0<=GZD t k l Qw a d o z i b (Mb A.P)
   (t.Kw (Ym.Aaa D s-2097152)):=by
 obtain ⟨t,v,vn,prod,bound,vpoint⟩:=STo A p0 qn r p2 q2 r2 Rn Tn norm
 let k:=udG p q r
 let u:=ud5 s q r
 let a:=KT (D.gj 2)
 let Φ:=ext (A.Akq B)
 let pΦ:=(ratModel Φ).denom.roots.toFinset
 let Ay0:=support (ext k)∪support (ext u)
 let BB2:=support (ext B.next)∪(support (ext A.P)∪support (ext a))
 let ADK:=((D.gj 2).map jK).roots.toFinset
 let CNN:=(pΦ∪uil D)∪((ui8 D∪ADK)∪support (ext A.Ow.next))
 let Cdi:=support v
 let set:=(Ay0∪BB2)∪(CNN∪Cdi)
 have ck:support (ext k)⊆set:=
  Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left)
 have cu:support (ext u)⊆set:=
  Finset.subset_union_right.trans (Finset.subset_union_left.trans Finset.subset_union_left)
 have cf:support (ext B.next)⊆set:=
  Finset.subset_union_left.trans (Finset.subset_union_right.trans Finset.subset_union_left)
 have cp:support (ext A.P)⊆set:=Finset.subset_union_left.trans
  (Finset.subset_union_right.trans (Finset.subset_union_right.trans Finset.subset_union_left))
 have ca:support (ext a)⊆set:=Finset.subset_union_right.trans
  (Finset.subset_union_right.trans (Finset.subset_union_right.trans Finset.subset_union_left))
 have AtV:CNN⊆set:=Finset.subset_union_left.trans Finset.subset_union_right
 have BgG:Cdi⊆set:=Finset.subset_union_right.trans Finset.subset_union_right
 have cv:support v⊆set:=BgG
 have ct:pΦ⊆set:=Finset.subset_union_left.trans (Finset.subset_union_left.trans AtV)
 have cc:uil D⊆set:=Finset.subset_union_right.trans (Finset.subset_union_left.trans AtV)
 have co:ui8 D∪ADK⊆set:=Finset.subset_union_left.trans (Finset.subset_union_right.trans AtV)
 have cl:support (ext A.Ow.next)⊆set:=Finset.subset_union_right.trans (Finset.subset_union_right.trans AtV)
 have ks:=ujZ k (ukF s p q r p2 q2 r2) set ck
 have us:=ujZ u (ukT s p0 q r q2 r2) set cu
 have fs:=ujZ B.next B.next_ne set cf
 have ts:=uxK Φ set ct
 have three:=uo9 D Kw set cc
 have slots:=umP D set
 have jJ (x:L):=site A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width Kw ADn Pn x
 have Ay7:=ujZ a (nz _ D.ucc) set ca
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
 have bs:(∑ x∈set,b x)=(D.n1:ℤ):=urE D set (Finset.subset_union_left.trans co)
 have ls:=ujZ A.Ow.next A.Ow.next_ne _ cl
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
 refine ⟨t,prod,?_⟩
 have ps:=ujZ A.P Pn _ cp
 have dv:(∑ x∈set,ord x v)=Mb v:=
  ujp v set (Finset.subset_union_left.trans cv) (Finset.subset_union_right.trans cv)
 have row (x:L) (_:x∈set):
   0<=score t (val x) (-ord x (ext u)) (Qw x) (ord x (ext a)) (ord x (ext B.next))
    (ord x (ext A.Ow.next)) (odd x) (oM D x) (b x)
    (ord x (ext A.P)) (ord x v)/\
   0<=GZD t (val x) (-ord x (ext u)) (Qw x) (ord x (ext a)) (ord x (ext B.next))
    (ord x (ext A.Ow.next)) (odd x) (oM D x) (b x)
    (ord x (ext A.P)) (ord x v):=by
  obtain ⟨ke,pt⟩:=vpoint x
  rw[pn]
  exact jJ x t _ ke pt
 have total:=Finset.sum_nonneg (fun x hx=>(row x hx).1)
 have K3:=Finset.sum_nonneg (fun x hx=>(row x hx).2)
 change 0<=score t (Mb k-4*(D.n3:ℤ)) (-Mb u) (A.secondPhiPoleDegree B)
  (D.gj 2).natDegree (Mb B.next) (Mb A.Ow.next) z
  ((D.n0+D.n1:ℕ):ℤ) (D.n1:ℤ) (Mb A.P)
  (t.Kw (Ym.Aaa D s-2097152))/\
   0<=GZD t (Mb k-4*(D.n3:ℤ)) (-Mb u) (A.secondPhiPoleDegree B)
  (D.gj 2).natDegree (Mb B.next) (Mb A.Ow.next) z
  ((D.n0+D.n1:ℕ):ℤ) (D.n1:ℤ) (Mb A.P)
  (t.Kw (Ym.Aaa D s-2097152))
 cases t<;>
  simp only[score,GZD,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_neg_distrib,
   <-Finset.mul_sum,vs,us,zs,BbB,fs,ls,Ar7,bs,ps,dv] at total K3 ⊢<;>
  constructor<;>linarith only[total,K3,slots,bound]
