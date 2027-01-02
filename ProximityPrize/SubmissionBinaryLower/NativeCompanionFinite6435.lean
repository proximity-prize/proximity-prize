import ProximityPrize.SubmissionBinaryLower.NativeAlphaCompanionFinite6407
import ProximityPrize.SubmissionBinaryLower.NativeCompanionQuotient6435
set_option linter.all false

set_option Elab.async false

local notation:max "Q0" h:max => (by clear * - h;omega)
local notation:max "Q1" h:max g:max => (by clear * - h g;omega)
set_option Elab.async false
set_option linter.all false
section
set_option maxHeartbeats 1000000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.ubQ.u9S
variable {o g a h y m k Q l R T θ G j d «Z» π₀ zd i e P:ℤ}
local notation "Rows" => asK o g a h y m k Q l R T θ G j d «Z» π₀ zd i e
section
lemma lKs(gp:0<=G)(g0:0<=g)
  (hm:0<=m)(mt:m<=2*θ)(wk:θ=o+2*g)
  (hi:0<=i/\i<=e/\e<=1)(ha:0<=a)(hh: -i<=h)(hj:j=0\/j=1)
  (ho:o=2*d+j)(hk:2*((m+1)/2)-2*i<=k)
  (hZ:«Z»<=-G-T)(ht:T+k+3*i>=0)
  (cl:l<=2*m-θ+2*i)
  (ps:0<=P+d)(pd:d<=P)
  (pp:g-i-R-(max 0 (θ-(m+1)/2-h-i)+1)/2<=P)
  (fct:2*o<=a+h/\a+h<=2*o+1)(pq:(P+d)%2=0)(par:l%2=j)
  (polar:θ-m-i-a=2*R)
  (pa:o+g-a-R-(max 0 (θ-(m+1)/2-a)+1)/2<=d+2*G)
  (sharp:0< g->m+i-e<=a+2*(d+2*G))
  (fact:a+h=2*o+y)(nd:e=1->y=(if 0< g then 1 else 0)/\j=(if 0< G then 1 else 0))
  (active:θ-m<(m+1)/2):
  0<=4*k-l-4*«Z»+a+d-a%2+14*i+P:=by
 by_contra! Di
 have force:4*G+P+d+a-a%2<2*m-θ:=by clear*-Di hZ ht cl;omega
 have apr:a%2<=a:=Q0 ha
 let δ:=θ-(m+1)/2
 let L:=(max 0 (δ-a)+1)/2
 let M:=(max 0 (δ-h-i)+1)/2
 have d0:0<=δ:=by unfold δ;clear*-mt;omega
 have base:m+i+j-a-2*L<=4*G:=by
  unfold L δ;clear*-pa wk ho polar;omega
 have alt:m+a-i-j-2*M<=2*P+2*d:=by
  unfold M δ;clear*-pp wk ho polar;omega
 have lim:2*M<=δ+1/\2*M<=2*δ:=by unfold M;clear*-hh d0;omega
 have bal:4*d<=a+h-2*j:=Q1 fct ho
 have ev:(m+i+j-a)%2=0:=by clear*-polar wk ho;omega
 have div:θ=(m+1)/2+δ:=by unfold δ;omega
 have tighten:m+i-e<=a+2*d+4*G\/g=0:=by
  by_cases zero:g=0
  ·exact .inr zero
  ·have h:=sharp (by omega)
   left;clear*-h;omega
 clear pa pp sharp
 by_cases EV:δ<=a
 ·have l0:L=0:=by unfold L;clear*-EV;omega
  clear*-l0 div force ev hi hj base alt d0 lim apr pq ha
  grind (liaSteps:=1800) -ring
 ·have l0:2*L<=δ-a+1:=by unfold L;clear*-EV;omega
  by_cases zero:g=0
  ·clear*-EV wk ho zero force g0 base l0 pd apr div hi ha
   omega
  have ndg:0< g:=Q1 g0 zero
  have f1:m+i-e<=a+2*d+4*G:=tighten.resolve_right zero
  have mh:2*M<=δ-h-i+1\/M=0:=by unfold M;clear*-δ h i;omega
  rcases mh with pos|none
  ·have td:m+2*δ<=2*θ:=Q0 div
   have h1:e=1:=by
    have gap:2*i+j+δ+1<=2*e+2*(a%2):=by
     linarith only[f1,force,alt,pos,bal,td]
    clear*-gap hi EV ha hj;omega
   obtain⟨y1,j1⟩:=nd h1
   rw[if_pos ndg] at y1
   have bal1:4*d+1=a+h-2*j:=by clear*-ho y1 fact;omega
   have v:j=0/\a=1/\δ=2/\m%2=0/\i=0:=by
    have gap:2*i+j+2*θ-m-δ+2<=2*e+2*(a%2):=by
     linarith only[f1,force,alt,pos,bal1]
    clear*-gap hi EV div ha hj h1;omega
   have z0:G=0:=by clear*-v j1 gp;split at j1<;>omega
   clear*-v l0 base z0 active div
   omega
  ·have ce:a=0/\i=0/\j=0/\m%2=0/\2*L=δ+1/\2*(P+d)=m:=by
    clear*-l0 div force hi hj base alt d0 apr pq ha none
    omega
   clear*-ce ho wk div pq
   omega
end
section
lemma lKt(lo:a<=2*o+1+i)(ha:0<=a)(hm:0<=m)(hi:0<=i/\i<=e/\e<=1)
  (tq:m<=2*θ)(wk:θ=o+2*g)(g0:0<=g)(hd:o=2*d+j)
  (hj:j=0\/j=1)(hk:2*((m+1)/2)-2*i<=k)
  (pl:min ((m+1)/2) (θ-m)-i<=a+2*R)
  (ps:d<=P)(cl:l<=max 0 (2*m-θ)+2*i)
  (cap:4*«Z»<=4*m+4*i\/4*«Z»<=2*m+a+3*i+1-j)(ps0:0<=P+d)
  (nr:«Z»<=-R)(hh: -i<=h)(pp:g-i-R-(max 0 (θ-(m+1)/2-h-i)+1)/2<=P)(pq:(P+d)%2=0)(par:l%2=j)(pos:0< «Z»):
  0<=4*k-l-4*«Z»+a+d-a%2+14*i+P:=by
 by_contra! Di
 have apr:a%2<=a:=Q0 ha
 have z:a+2*R<=a-2*«Z»:=Q0 nr
 have nr0:=nr
 have w:(m+1)/2-i<=a-2*«Z»\/θ-m-i<=a-2*«Z»:=Q1 pl z
 clear pl z
 have aeE:0<=2*m-θ\/l<=2*i:=Q0 cl
 have act:0<=2*m-θ/\l<=2*m-θ+2*i:=by
  rcases aeE with sc|sc
  ·clear*-sc cl;omega
  ·by_cases s:0<=2*m-θ
   ·clear*-s cl;omega
   exfalso
   clear*-Di cap tq apr ps0 hk hm cl hi hj hd lo ps par pos sc s wk g0
   rcases cap with q|q<;>omega
 clear cl aeE
 rcases cap with cap|cap
 ·have axe:a+d+P-a%2<2*m-θ:=by clear*-Di act hk cap;omega
  rcases w with w|w
  ·clear*-Di act hk axe w hm tq hi ps0 apr;omega
  ·have dd:θ=1/\i=0/\P+d=0/\a=3/\g=0:=by
    clear*-Di act hk w lo hd hj hi wk g0 ps0 hm tq axe apr
    omega
   have root:P<=0/\2<= «Z»:=by
    clear*-dd hm tq wk hd hj Di act hk;omega
   clear*-root pp dd hh hm w tq axe nr0
   omega
 ·clear*-Di cap tq apr ps0 hk hm act hi hj hd lo ps par pos wk g0
  omega
end
end ProximityPrize.SubmissionBinaryLower.ubQ.u9S
end
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower.ubQ.u9S
variable {o g a h y m k Q l R T θ G j d «Z» π₀ zd i e P:ℤ}
local notation "Rows" => asK o g a h y m k Q l R T θ G j d «Z» π₀ zd i e
lemma l1j(p:Rows)(g0:0<=g)(gp:0<=G)
  (te:T+k+3*i>=0)(pd:d<=P)(ps:0<=P+d)(pq:(P+d)%2=0)
  (pp:g-i-R-(max 0 (θ-(m+1)/2-h-i)+1)/2<=P)
  (par:l%2=j)(nd:e=1->y=(if 0< g then 1 else 0)/\j=(if 0< G then 1 else 0))(sharp:0< g->m+i-e<=a+2*Q):
  0<=4*k-l-4*«Z»+a+d-a%2+14*i+P:=by
 have hk:=p.determinant
 have cl:=p.OU
 have hm:=p.plane
 have mt:=p.plane_upper
 have hj:=p.second_source
 have hh:=p.middle
 have hi:0<=i/\i<=e/\e<=1:=by have:=p.site;omega
 have wk:=p.wronskian
 have hd:=p.second_factor
 have lo:a<=2*o+1+i:=by have:=p.factor;have hy:=p.source;omega
 have ha:=p.leading
 have apr:a%2<=a:=Q0 ha
 by_cases z:«Z»<=0
 ·clear*-hk cl hm mt hi z ps apr;omega
 have cap:4*«Z»<=4*m+4*i\/4*«Z»<=2*m+a+3*i+1-j:=by
  have q:=(p.second_companion (by omega)).2
  have qt:=p.quartic
  have den:=p.denominator
  have tt:=p.GW
  have hs:=p.site
  clear*-q qt den tt hs hj hm hh
  omega
 by_cases nr:«Z»<=-R
 ·exact lKt lo ha hm hi mt wk g0 hd hj hk p.polar_lower pd cl cap ps nr hh pp pq par (by omega)
 have far0:«Z»<=-G-T:=by
  have q:=(p.second_companion (by omega)).1
  have den:=p.denominator
  clear*-q nr den
  omega
 by_cases sm:l<=2*i
 ·clear*-far0 gp ps sm te apr;omega
 have act:l<=2*m-θ+2*i:=Q1 sm cl
 have pa:=p.leading_odd
 rw[p.second_wronskian] at pa sharp
 by_cases active:θ-m<(m+1)/2
 swap
 ·by_contra! Di
  have force:4*G+P+d+a-a%2<2*m-θ:=by clear*-Di far0 te act;omega
  have pos:0< g:=by clear*-force wk hd hj active g0 pd gp apr hm sm act;omega
  have r:=sharp pos
  have hit:e=1/\i=0/\j=1/\G=0:=by
   clear*-force r wk hd hj active ha pos pd gp apr hm sm act hi ps pq
   omega
  have n:=(nd hit.1).2
  clear*-hit n;split at n<;>omega
 exact lKs gp g0 hm mt wk hi ha hh hj hd hk far0 te (by omega)
  ps pd pp (by have:=p.factor;have hy:=p.source;omega) pq par (p.polar active) pa sharp p.factor nd active
end ProximityPrize.SubmissionBinaryLower.ubQ.u9S
end
namespace ProximityPrize.SubmissionBinaryLower.ubQ.u9S
section
open Polynomial ubl lY Fl Hv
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
local notation "deg" => jO
attribute [local irreducible] jF
def score(_route:Case)(k l pole₀ a d _o z i _b P _V:ℤ):ℤ:=
 6*k-2*l-6*pole₀+a+3*d-z+22*i+3*P
def cVQ(c:Case)(k l pole₀ a d o z i b P V:ℤ):ℤ:=
 4*k-l-4*pole₀+a+3*d-o-z+14*i+P
private lemma jjq{o g a h y m k Q l R T θ g₁ j d f π₀ zd i e P:ℤ}
  (p:asK o g a h y m k Q l R T θ g₁ j d f π₀ zd i e)
  (g0:0<=g)(gp:0<=g₁)
  (F:T+k+3*i>=0)(W:d<=P)(D:0<=P+d)
  (pp:g-i-R-(max 0 (θ-(m+1)/2-h-i)+1)/2<=P)
  (V:l%2=j)(r:0< g->m+i-e<=a+2*Q):
  0<=2*k-l-2*f+o+8*i+2*P:=by
 have N:=p.determinant
 have H:=p.OU
 have O:=p.plane
 have C:=p.plane_upper
 have A:=p.second_source
 have x:=p.middle
 have s:0<=i/\i<=e/\e<=1:=by have:=p.site;omega
 have wk:=p.wronskian
 have u:=p.second_factor
 have M:=p.leading
 have B:=p.source
 have w:=p.factor
 by_cases z:f<=0
 ·clear*-N H O C s z D u A;omega
 by_cases S:f<=-R
 ·by_cases v:l<=2*i
  ·have b:=p.polar_lower
   clear*-x w O C N B u b V W S v s;omega
  clear*-N H O C B A u M x w wk pp D W s S v
  omega
 have n:f<=-g₁-T:=by
  have q:=(p.second_companion (by omega)).1
  have J:=p.denominator
  clear*-q S J;omega
 by_cases v:l<=2*i
 ·clear*-n gp D v F u A;omega
 have t:l<=2*m-θ+2*i:=Q1 v H
 have sh:g<=0\/m+i-e<=a+2*Q:=or_iff_not_imp_left.mpr fun h=>r (lt_of_not_ge h)
 have hp:=p.second_wronskian
 by_cases c:θ-m<(m+1)/2
 ·have rr:=p.polar c
  have U:=p.leading_odd
  clear*-n s M x w wk C t B A u hp rr U F sh pp c
  omega
 clear*-n s x w wk t B hp gp F sh W D c g0 M s
 omega
private lemma mGl{k l r a d i P j o:ℤ}
  (c:0<=4*k-l-4*r+a+d-a%2+14*i+P)
  (f:(P+d)%2=0)(e:l%2=j)(b:o=2*d+j):
  0<=4*k-l-4*r+a+3*d-o-a%2+14*i+P:=by
 omega
lemma site{D:kA}{s:pX D}
  {p q:K[X]}{R T:E}(A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
  (p0:s.P0≠0)(U:D.gj 1≠0)(qn:q≠0)(r:K[X])
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (V:q^2=(D.gj 2*D.gj 1).derivative)(W:r^2=(D.gj 1*D.gj 0).derivative)
  (Rn:R≠0)(Tn:T≠0)(Φn:A.ag5 B≠0)
  (norm:(D.f1.map ji).eval (Ec s)/ji (D.gj 2)=
   (ji jF)^3*R^4+(ji jF)^4*T^4)
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<537681)
  (cap: ∀ i,D.k i<=3)
  (f: ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)(S:A.P≠0)(x:L):
  let k:=ord x (ext (PE p q r))-4*PA D x
  let l:= -ord x (ext (Uy s q r))
  let c:=max 0 (-ord x (ext (A.ag5 B)))
  let i:=Fb D x
  let a:=ord x (ext (ji (D.gj 2)))
  let d:=ord x (ext B.next)
  let o:=ord x (ext A.lU.next)
  let b:=TN D x
  let g:=ord x (ext (ji A.G))
  let θ:=ord x (ext (ji q))
  ∀ (t:Case)(v:ℤ),k%2=0 ->
   t.DJ k θ a g (ord x (ext R)) (ord x (ext T)) v ->
   0<=score t k l c a d o (a%2) i b (ord x (ext A.P)) v /\
   0<=cVQ t k l c a d o (a%2) i b (ord x (ext A.P)) v:=by
 obtain⟨e,m,piBound,data,_,_,sharp41,_,pay,node,lI⟩:=ft5 A B p0 U qn r p2 V W
  Rn Tn Φn norm width cap f x
 have w:=(_root_.map_ne_zero ext).mpr (A.bQE r p0 p2 V W norm)
 have O:=congrArg ext (A.bsm r p2 V W norm)
 rw[map_mul,map_pow] at O
 have y:=congrArg (ord x) O
 rw[sC x ((_root_.map_ne_zero ext).mpr A.lU.next_ne) (pow_ne_zero 2 w),tI x w] at y
 have bs:=u0v D x
 have j:=data.second_factor
 have N:=data.second_source
 have g0:0<=ord x (ext (ji A.G)):=by rw[LD];positivity
 have H:(-ord x (ext (Uy s q r)))%2 =
   ord x (ext (ji (Kr (C A.eta) B.num B.den))):=by
  clear*-j N y
  omega
 have ab7:=A.aIC B
 have Wn:ext (ji (A.ab7 B))≠0:=by
  intro z
  have J:=congrArg ext ab7
  simp only[map_mul,map_pow,z,zero_pow (by decide:(2:ℕ)≠0),mul_zero] at J
  exact(_root_.map_ne_zero ext).mpr S J
 have n:ord x (ext A.P)=ord x (ext B.next)+2*ord x (ext (ji (A.ab7 B))):=by
  have h:=congrArg ext ab7
  simp only[map_mul,map_pow] at h
  rw[h,sC x ((_root_.map_ne_zero ext).mpr B.next_ne) (pow_ne_zero _ Wn),tI x Wn]
  rfl
 have wa:0<=ord x (ext (ji (A.ab7 B))):=by rw[LD];positivity
 have g1:0<=ord x (ext (ji (A.tA B))):=by
  rw[LD];positivity
 have nn:=A.dhO U x S
 have f0:=(A.u15 U x).1
 have te:ord x (ext T)+(ord x (ext (PE p q r))-4*PA D x)+
   3*Fb D x>=0:=by
  have u:=u7t s p0 U p q r qn p2 V W R T Tn norm cap x
  change max 0 (-ord x (ext T))+4*PA D x <=
   ord x (ext (PE p q r))+3*Fb D x at u
  clear*-u
  omega
 dsimp only
 intro t v ke pt
 have F:(ord x (ext A.P)+ord x (ext B.next))%2=0:=Q0 n
 have ps:0<=ord x (ext A.P)+ord x (ext B.next):=by
  have u:0<=Fb D x/\Fb D x<=1:=by
   unfold Fb;split<;>omega
  clear*-j f0 nn N F u
  omega
 have pd:ord x (ext B.next)<=ord x (ext A.P):=Q1 n wa
 have M:=l1j data g0 g1 te pd ps F (pay S) H node sharp41
 have gB:=mGl M F H j
 have up:=jjq data g0 g1 te pd ps (pay S) H sharp41
 refine⟨?_,gB⟩
 unfold score
 linarith only[gB,up]
end
section
open Polynomial ubl lY Fl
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
private lemma nz(p:K[X])(a:p≠0):ji p≠0:=
 fun z=>a ((IsFractionRing.injective K[X] E) (by simpa [ji] using z))
attribute [local irreducible] jF
private noncomputable def support (u:G):Finset L:=
 (ratModel u).num.roots.toFinset∪(ratModel u).denom.roots.toFinset
private lemma ujZ(u:E)(a:u≠0)(s:Finset L)(h:support (ext u)⊆s):
  (∑ x∈s,ord x (ext u))=jO u:=by
 rw[ujp _ _ (Finset.subset_union_left.trans h) (Finset.subset_union_right.trans h)]
 exact uec jK u a
lemma total{D:kA}{s:pX D}
  {p q:K[X]}{R T:E}(A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
  (p0:s.P0≠0)(bn:D.gj 1≠0)(qn:q≠0)(r:K[X])
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative)(r2:r^2=(D.gj 1*D.gj 0).derivative)
  (Rn:R≠0)(Tn:T≠0)(Φn:A.ag5 B≠0)
  (norm:(D.f1.map ji).eval (Ec s)/ji (D.gj 2)=
   (ji jF)^3*R^4+(ji jF)^4*T^4)
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<537681)
  (cap:∀ i,D.k i<=3)
  (e:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)(Pn:A.P≠0):
  let k:=jO (PE p q r)-4*(D.n3:ℤ)
  let l:= -jO (Uy s q r)
  let c:ℤ:=A.aUw B
  let i:ℤ:=(D.n0+D.n1:ℕ)
  let a:ℤ:=(D.gj 2).natDegree
  let d:=jO B.next
  let o:=jO A.lU.next
  let b:ℤ:=D.n1
  let z:ℤ:=(sY.denominator (D.gj 2)).natDegree
  ∃ t:Case,(t=.a8j->rationalDerivative (ext R*ext T)=0)/\0<=score t k l c a d o z i b (jO A.P)
   (t.cap (CQ.aea D s-2097152)) /\
   0<=cVQ t k l c a d o z i b (jO A.P)
   (t.cap (CQ.aea D s-2097152)):=by
 obtain⟨t,v,vn,prod,bound,vpoint⟩:=l61 A p0 qn r p2 q2 r2 Rn Tn norm
 let k:=PE p q r
 let u:=Uy s q r
 let a:=ji (D.gj 2)
 let Φ:=ext (A.ag5 B)
 let F:=(ratModel Φ).denom.roots.toFinset
 let S:=support (ext k)∪support (ext u)
 let U:=support (ext B.next)∪(support (ext A.P)∪support (ext a))
 let H:=((D.gj 2).map jK).roots.toFinset
 let w:=(F∪uil D)∪((ui8 D∪H)∪support (ext A.lU.next))
 let y:=support v
 let set:=(S∪U)∪(w∪y)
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
 have f:w⊆set:=Finset.subset_union_left.trans Finset.subset_union_right
 have V:y⊆set:=Finset.subset_union_right.trans Finset.subset_union_right
 have cv:support v⊆set:=V
 have ct:F⊆set:=Finset.subset_union_left.trans (Finset.subset_union_left.trans f)
 have cc:uil D⊆set:=Finset.subset_union_right.trans (Finset.subset_union_left.trans f)
 have co:ui8 D∪H⊆set:=Finset.subset_union_left.trans (Finset.subset_union_right.trans f)
 have cl:support (ext A.lU.next)⊆set:=Finset.subset_union_right.trans (Finset.subset_union_right.trans f)
 have ks:=ujZ k (ukF s p q r p2 q2 r2) set ck
 have us:=ujZ u (ukT s p0 q r q2 r2) set cu
 have fs:=ujZ B.next B.next_ne set cf
 have ts:=uxK Φ set ct
 have O:=uo9 D cap set cc
 have N:=umP D set
 have M (x:L):=site A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap e Pn x
 have j:=ujZ a (nz _ D.GV) set ca
 have J:(∑ x∈set,ord x (ext a))=((D.gj 2).natDegree:ℤ):=by
  dsimp only[a] at j
  rw[spatialDegree_algebraMap] at j
  exact j
 let z:ℤ:=(sY.denominator (D.gj 2)).natDegree
 let m (x:L):=ord x (ext a)%2
 have W:(∑ x∈set,m x)=z:=by
  have h:=unq jK (D.gj 2) D.GV set
   (Finset.subset_union_right.trans co)
  unfold z
  rw[h,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  dsimp only[m,a]
  rw[LD];omega
 let b:=TN D
 have bs:(∑ x∈set,b x)=(D.n1:ℤ):=urE D set (Finset.subset_union_left.trans co)
 have ls:=ujZ A.lU.next A.lU.next_ne _ cl
 let c (x:L):=((-ord x Φ).toNat:ℤ)
 have zs:(∑ x∈set,c x)=((A.aUw B):ℤ):=by
  dsimp only[c]
  rw[<- Nat.cast_sum,ts]
  rfl
 have pn (x:L):c x=max 0 (-ord x Φ):=by dsimp only[c];omega
 let n (x:L):=ord x (ext k)-4*PA D x
 have vs:(∑ x∈set,n x)=jO k-4*(D.n3:ℤ):=by
  dsimp only[n]
  rw[Finset.sum_sub_distrib,<- Finset.mul_sum,ks,O]
 refine⟨t,prod,?_⟩
 have ps:=ujZ A.P Pn _ cp
 have dv:(∑ x∈set,ord x v)=jO v:=
  ujp v set (Finset.subset_union_left.trans cv) (Finset.subset_union_right.trans cv)
 have wa (x:L)(_:x∈set):
   0<=score t (n x) (-ord x (ext u)) (c x) (ord x (ext a)) (ord x (ext B.next))
    (ord x (ext A.lU.next)) (m x) (Fb D x) (b x)
    (ord x (ext A.P)) (ord x v) /\
   0<=cVQ t (n x) (-ord x (ext u)) (c x) (ord x (ext a)) (ord x (ext B.next))
    (ord x (ext A.lU.next)) (m x) (Fb D x) (b x)
    (ord x (ext A.P)) (ord x v):=by
  obtain⟨ke,pt⟩:=vpoint x
  rw[pn]
  exact M x t _ ke pt
 have total:=Finset.sum_nonneg (fun x hx=>(wa x hx).1)
 have g:=Finset.sum_nonneg (fun x hx=>(wa x hx).2)
 change 0<=score t (jO k-4*(D.n3:ℤ)) (-jO u) (A.aUw B)
  (D.gj 2).natDegree (jO B.next) (jO A.lU.next) z
  ((D.n0+D.n1:ℕ):ℤ) (D.n1:ℤ) (jO A.P)
  (t.cap (CQ.aea D s-2097152)) /\
   0<=cVQ t (jO k-4*(D.n3:ℤ)) (-jO u) (A.aUw B)
  (D.gj 2).natDegree (jO B.next) (jO A.lU.next) z
  ((D.n0+D.n1:ℕ):ℤ) (D.n1:ℤ) (jO A.P)
  (t.cap (CQ.aea D s-2097152))
 cases t<;>
  simp only[score,cVQ,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_neg_distrib,
   <- Finset.mul_sum,vs,us,zs,J,fs,ls,W,bs,ps,dv] at total g ⊢<;>
  constructor<;>linarith only[total,g,N,bound]
