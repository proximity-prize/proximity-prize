import ProximityPrize.SubmissionBinaryLower.JGrid53
import ProximityPrize.SubmissionBinaryLower.TZH4New66
set_option Elab.async false
set_option linter.all false
section ProofsTLongCaps68
section UnitTSourceMin67
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
open Polynomial ubl lY Fl ubQ
section
open jZ
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] jF
set_option maxHeartbeats 1000000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:kA}{s:pX D}{p q r:K[X]}{R T:E}
variable {A:CQ s p q R T}
variable {B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q}
open Fq
local notation "emb" => (algebraMap BF64 K)
lemma u26(data:A.OR B r)(a:aeF A r)(x:L):
 ord x (ext (ji (A.tA B)))=0 ->
 (Fb D x=1\/PA D x=1) ->
 ord x (ext (A.Rq B))=0:=by
 obtain⟨kind,Sp⟩:=ujT D a.cap x
 obtain⟨m,pr⟩:=data.alx a.p0 a.bn a.qn a.p2 a.q2 a.r2
  a.Tn a.norm a.width a.cap a.aij x Sp
 rw[Sp.aiF.2.1,Sp.aiF.2.2]
 intro b h
 have d:kind.isNode=1:=by
  clear*-h
  cases kind<;>norm_num[oY.qW,oY.RO,oY.isNode] at *
 have c:=pr.originY1 d
 change (data.Em x m).secondNumerator=0 at b
 rw[b,if_neg (by decide)] at c
 exact c
end
end ProximityPrize.SubmissionBinaryLower.T60
end UnitTSourceMin67
section UnitTLongCaps68
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
open Polynomial ubl lY Fl ubQ
section
open jZ
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] jF
set_option maxHeartbeats 1000000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:kA}{s:pX D}{p q r:K[X]}{R T:E}
variable {A:CQ s p q R T}
variable {B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q}
open Fq
local notation "emb" => (algebraMap BF64 K)
end
end ProximityPrize.SubmissionBinaryLower.T60
end UnitTLongCaps68
end ProofsTLongCaps68
section ProofsTSharp68
section UnitTPolar67
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
open Polynomial ubl lY Fl ubQ
section
open jZ
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] jF
set_option maxHeartbeats 1000000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:kA}{s:pX D}{p q r:K[X]}{R T:E}
variable {A:CQ s p q R T}
variable {B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q}
lemma bEP{a:oY}{n:TerminalPointNumbers}
 (p:aaH a n)(g:n.secondNumerator=0):
 n.secondNumerator-n.firstDirection<=0\/1<=a.qW\/2<=n.leading:=by
 by_cases b:1<=a.qW
 ·exact .inr (.inl b)
 have s:a.qW=0:=by clear*-b;cases a<;>norm_num[oY.qW] at *
 have t:n.secondNumerator-n.firstDirection<=
  2*n.terminalDenominator+n.finalSource+a.qW:=(ul6 p g).2.2.2.1
 have j:=p.uiX
 have q:=p.first_numerator_nonneg
 have l:=p.cross_polynomial_nonneg
 have r:=p.second_factor
 have o:=p.D_eq
 have c:=p.polar_triangle
 have e:=p.polar_eq
 have f:=p.amv
 have h:=p.w_eq
 have m:=p.effective_pole_nonneg
 have d:=p.determinant_lower
 unfold TerminalPointNumbers.GP at d
 have k:=p.det_eq
 clear p
 omega
lemma bNn(data:A.OR B r)(a:aeF A r)(x:L):
 ord x (ext (ji (A.tA B)))=0 ->
 ord x (ext (ji (A.tA B)))-ord x (ext R)<=0 \/
  1<=Fb D x\/2<=ord x (ext (ji (D.gj 2))):=by
 obtain⟨kind,Sp⟩:=ujT D a.cap x
 obtain⟨m,pr⟩:=data.alx a.p0 a.bn a.qn a.p2 a.q2 a.r2
  a.Tn a.norm a.width a.cap a.aij x Sp
 rw[Sp.aiF.2.1]
 exact bEP pr
end
end ProximityPrize.SubmissionBinaryLower.T60
end UnitTPolar67
section UnitTSharp68
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
open Polynomial ubl lY Fl ubQ
section
open jZ Hv
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] jF
set_option maxHeartbeats 1000000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:kA}{s:pX D}{p q r:K[X]}{R T:E}
variable {A:CQ s p q R T}
variable {B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q}
private lemma jT8(A:CQ s p q R T):
  IsCoprime A.G A.lU.den:=by
 obtain⟨u,v,h⟩:=A.lU.coprime
 let a:=C A.gamma⁻¹
 have b:a*C A.gamma=1:=by
  unfold a
  rw[<-C_mul,inv_mul_cancel₀ A.gamma_ne,map_one]
 refine⟨u*a,v-u*a*A.nu,?_⟩
 unfold CQ.G aDT
 calc
  _=u*(a*C A.gamma)*A.lU.num+v*A.lU.den:=by ring
  _=_:=by rw[b,mul_one,h]
local notation "jK" => (algebraMap K L)
private lemma lNS(A:CQ s p q R T)(x:L):
  ord x (ext (ji jF))=0 ->
  0<ord x (ext (ji A.G)) ->
  ord x (ext (ji A.Y))=0:=by
 let a:=A.G.map jK
 let b:=A.lU.den.map jK
 let c:=A.Y.map jK
 let γ:=(jK) A.gamma
 let M:=jF.map jK
 intro l f
 simp only[LD] at l f ⊢
 change 0<(a.rootMultiplicity x:ℤ) at f
 change (M.rootMultiplicity x:ℤ)=0 at l
 change (c.rootMultiplicity x:ℤ)=0
 have o:a≠0:=by intro h;simp[h] at f
 have m:M≠0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr (fun z=>by
  have h:=UZ
  rw[z,natDegree_zero] at h
  omega)
 have r:IsCoprime a b:=(jT8 A).map (Polynomial.mapRingHom jK)
 have d (e:a.eval x=0):b.eval x≠0:=by
  intro t
  obtain⟨u,v,h⟩:=r
  have g:=congrArg (eval x) h
  simp only[eval_add,eval_mul,eval_one,e,t,mul_zero,add_zero] at g
  exact zero_ne_one g
 have j:M.eval x*(b.eval x)^4=γ^4*c.eval x+(a.eval x)^4:=by
  have e:=congrArg (fun p:K[X]=>(p.map jK).eval x) A.lU.amW
  simpa only[M,a,b,c,γ,CQ.G,CQ.Y,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_add,Polynomial.map_C,
   eval_mul,eval_pow,eval_add,eval_C] using e
 have w:M.eval x≠0:=by
  intro n
  have u:=(rootMultiplicity_pos m).mpr n
  omega
 have k:a.eval x=0:=(rootMultiplicity_pos o).mp (by exact_mod_cast f)
 rw[rootMultiplicity_eq_zero,Nat.cast_zero]
 intro y
 rw[k,y,zero_pow (by decide:(4:ℕ)≠0),mul_zero,add_zero] at j
 exact mul_ne_zero w (pow_ne_zero 4 (d k)) j
private lemma l23(s:pX D)(x:L)(y:K)
  (c:D.gj 1≠0)(d:ext (Ec s+ji (C y))≠0)
  (e:ord x (ext (Ec s+ji (C y)))= -1):
  1<=ord x (ext (ji (D.gj 1))):=by
 have b:ext (ji (D.gj 1))≠0:=agx (adZ c)
 have a:0<=ord x (ext (ji (D.gj 1))):=by rw[LD];positivity
 apply eg6 x b d a (by decide:(0:ℤ)<1) (by decide) e
 right
 rw[<-map_mul,uh8,mul_add,<-map_mul,ufR,
  us8,ufU,<-map_add,LD]
 positivity
private lemma mF9{a:oY}{n:TerminalPointNumbers}
 (p:aaH a n)(A:a.isNode=0)
 (j:0<n.firstNumerator->n.initialSource=0)
 (I:1<n.determinantRoot)(r:2*n.terminalDenominator+n.finalSource=1)
 (g:n.secondNumerator=0)(w:n.secondNumerator-n.firstDirection=1):
 n.leading=2/\n.middle=0/\n.wronskianOrder=1:=by
 have H:a.qW=0:=by
  clear*-A
  cases a<;>norm_num[oY.qW,oY.isNode] at *
 have C:=bEP p g
 have b:=p.middle_lower
 have c:=p.uiX
 have d:=p.D_eq
 have f:=p.first_factor
 have y:=p.first_source_simple
 have o:=p.second_factor
 have e:=p.second_source_simple
 have z:=p.cross_polynomial_nonneg
 have D:=p.first_numerator_nonneg
 have u:=p.polar_eq
 have v:=p.w_eq
 have t:=p.amv
 have x:=p.polar_triangle
 have J:=p.shift_triangle
 have q:=p.wronskian
 have m:=p.effective_pole_nonneg
 have B:=p.effective_pole_cap
 have l:=p.polar_exact
 unfold TerminalPointNumbers.GP at l
 have k:=p.quartic_limit
 have h:=p.quartic_first
 clear p
 obtain⟨ha,hG⟩:n.leading=2/\n.firstNumerator=0:=by
  clear k h l m B
  omega
 have s:0<n.effectivePole:=by omega
 have G:=h s
 omega
lemma uAB1(data:A.OR B r)(c:aeF A r)(x:L):
 let g:=ord x (ext (ji (A.tA B)))
 let w:=g-ord x (ext R)
 let u:=2*ord x (ext (A.aeo B))+ord x (ext (A.Rq B))
 g=0->u=1->w=1->ord x (ext A.adO)<=1:=by
 intro g w u J P v
 by_contra! hk
 obtain⟨kind,site⟩:=ujT D c.cap x
 obtain⟨m,t⟩:=data.alx c.p0 c.bn c.qn c.p2 c.q2 c.r2
  c.Tn c.norm c.width c.cap c.aij x site
 let n:=data.Em x m
 change n.secondNumerator=0 at J
 change 2*n.terminalDenominator+n.finalSource=1 at P
 change n.secondNumerator-n.firstDirection=1 at v
 change 1<n.determinantRoot at hk
 have ho:kind.isNode=0:=by
  have he:kind.isNode=0\/kind.isNode=1:=by cases kind<;>decide
  rcases he with h|h
  ·exact h
  have S:=t.originY1 h
  change n.finalSource=(if 0<n.secondNumerator then 1 else 0) at S
  rw[if_neg (by clear*-J;omega)] at S
  clear*-P S
  omega
 have I:=site.aiF.1.trans ho
 obtain⟨a,b,q1⟩:=mF9 t ho (lNS A x I) hk P J v
 change ord x (ext (ji (D.gj 2)))=2 at a
 change ord x (ext (ji (D.gj 1)))-ord x (ext (ji jF))=0 at b
 change ord x (ext (ji q))=1 at q1
 have rr:ord x (ext R)= -1:=by
  change n.secondNumerator-ord x (ext R)=1 at v
  clear*-v J
  omega
 have ye:ord x (ext (ji (Kr (C A.eta) B.num B.den)))=1:=by
  have e:=t.second_source_simple
  change n.finalSource=0\/n.finalSource=1 at e
  change n.finalSource=1
  clear*-P e
  omega
 obtain⟨y,d,M,st,me,_,_,_,_,_,mp,mq,_,_,_,pos,_,_,_,_,polar,_,_,wl,_,_⟩:=
  ft7 A B c.p0 c.bn c.qn r c.p2 c.q2 c.r2
   data.am0 c.Tn data c.norm c.width c.cap c.aij x
 have U:Fb D x=0:=by clear*-st me I;omega
 let f:=ext (ji (D.gj 2))
 let H:=ext ((D.f1.map ji).eval (Ec s))
 let N:=ext (ji jF)
 let j:=ext R
 let k:=ext T
 let W:=j^4+N*k^4
 have Q:f≠0:=agx (adZ D.GV)
 have V:N≠0:=agx (adZ (fun z=>by have h:=UZ;rw[z,natDegree_zero] at h;omega))
 have G:ord x N=kind.isNode:=site.aiF.1
 obtain⟨Hn,hSlope⟩:=data.cLB x
 change H≠0 at Hn
 change ord x H=n.leading+3*ord x N+n.finalSource+4*(n.firstDirection-n.secondNumerator) at hSlope
 have o:ord x H=n.leading+3*kind.isNode+n.finalSource+
   4*(n.firstDirection-n.secondNumerator):=by rwa [G] at hSlope
 have l:H=(f*N^3)*W:=by
  have eq:H/f=N^3*j^4+N^4*k^4:=by
   simpa only[H,f,N,j,k,map_mul,map_pow,map_add,map_div₀] using congrArg ext c.norm
  have O:=(div_eq_iff Q).mp eq
  unfold W
  rw[O]
  ring
 have Wn:W≠0:=fun h=>Hn (by rw[l,h,mul_zero])
 have p:ord x W=n.finalSource+4*(n.firstDirection-n.secondNumerator):=by
  have i:=congrArg (ord x) l
  rw[sC x (mul_ne_zero Q (pow_ne_zero 3 V)) Wn,sC x Q (pow_ne_zero 3 V),
   tI x V,G] at i
  change ord x H=n.leading+3*kind.isNode+ord x W at i
  linarith only[o,i]
 have v3:ord x W= -3:=by
  have F:n.finalSource=1:=ye
  rw[p,F]
  clear*-v
  omega
 change -(max (ord x f+3*Fb D x)
   (max (4*M+4*Fb D x-d)
    (2*M+ord x f+2*Fb D x-(ord x (ext (ji (D.gj 1)))-d))))<=ord x W at wl
 change ord x f=2 at a
 rw[v3,U,a] at wl
 have O:M=1:=by
  change (M+1)/2>ord x (ext (ji q))-M ->
    ord x (ext (ji q))-M-Fb D x-ord x f=2*ord x (ext R) at polar
  clear*-wl b me I U q1 mq mp polar a rr
  omega
 obtain⟨vn,vo⟩:=pos (by rw[O];decide)
 have bp:=l23 s x y c.bn vn (by rw[vo,U,O,<-me,I];decide)
 clear*-bp I b
 omega
