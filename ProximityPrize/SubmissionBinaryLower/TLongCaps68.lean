import ProximityPrize.SubmissionBinaryLower.JGrid53
import ProximityPrize.SubmissionBinaryLower.TZH4New66
set_option Elab.async false
set_option linter.all false
section ProofsTLongCaps68
section UnitTSourceMin67
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
open Polynomial ubl ubY ucB ubQ
section
open ube
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 1000000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
open ucw
local notation "emb" => (algebraMap BF64 K)
lemma u26 (data:A.TerminalData B r)(a:NativeInputs A r)(x:L) :
 ord x (ext (planeMap (A.secondG B)))=0 ->
 (ucY D x=1 \/ udQ D x=1) ->
 ord x (ext (A.terminalY B))=0:=by
 obtain ⟨kind,atSite⟩:=ujT D a.cap x
 obtain ⟨m,pr⟩:=data.point_rows a.p0 a.bn a.qn a.p2 a.q2 a.r2
  a.Tn a.norm a.width a.cap a.primitive x atSite
 rw[atSite.site_values.2.1,atSite.site_values.2.2];intro b h
 have d:kind.isNode=1:=by
  clear*-h
  cases kind <;> norm_num [TerminalSiteKind.lowAllowance,TerminalSiteKind.threeCredit,TerminalSiteKind.isNode] at *
 have c:=pr.originY1 d;change (data.pointNumbers x m).secondNumerator=0 at b;rw[b,if_neg (by decide)] at c
 exact c
end
end ProximityPrize.SubmissionBinaryLower.T60
end UnitTSourceMin67
section UnitTLongCaps68
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
open Polynomial ubl ubY ucB ubQ
section
open ube
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 1000000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
open ucw
local notation "emb" => (algebraMap BF64 K)
end
end ProximityPrize.SubmissionBinaryLower.T60
end UnitTLongCaps68
end ProofsTLongCaps68
section ProofsTSharp68
section UnitTPolar67
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
open Polynomial ubl ubY ucB ubQ
section
open ube
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 1000000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
lemma uAkI {a:TerminalSiteKind} {n:TerminalPointNumbers}(p:TerminalPointRows a n)(g:n.secondNumerator=0) :
 n.secondNumerator-n.firstDirection<=0 \/ 1<=a.lowAllowance \/ 2<=n.leading:=by
 by_cases b:1<=a.lowAllowance
 .exact .inr (.inl b)
 have h0:a.lowAllowance=0:=by clear*-b;cases a <;>norm_num [TerminalSiteKind.lowAllowance] at *
 have wi: n.secondNumerator-n.firstDirection<=
    2*n.terminalDenominator+n.finalSource+a.lowAllowance:=(ul6 p g).2.2.2.1
 have i:=p.uiX;have l:=p.first_numerator_nonneg;have j:=p.cross_polynomial_nonneg;have r:=p.second_factor;have dt:=p.D_eq;have c:=p.polar_triangle;have e:=p.polar_eq;have f:=p.phi_eq;have h:=p.w_eq;have m:=p.effective_pole_nonneg;have d:=p.determinant_lower;unfold TerminalPointNumbers.halfPole at d;have k:=p.det_eq;clear p;omega
lemma uBBw (data:A.TerminalData B r)(a:NativeInputs A r)(x:L) :
 ord x (ext (planeMap (A.secondG B)))=0 ->
 ord x (ext (planeMap (A.secondG B)))-ord x (ext R)<=0 \/
  1<=ucY D x \/ 2<=ord x (ext (planeMap (D.gj 2))):=by
 obtain ⟨kind,atSite⟩:=ujT D a.cap x
 obtain ⟨m,pr⟩:=data.point_rows a.p0 a.bn a.qn a.p2 a.q2 a.r2
  a.Tn a.norm a.width a.cap a.primitive x atSite
 rw [atSite.site_values.2.1];exact uAkI pr
end
end ProximityPrize.SubmissionBinaryLower.T60
end UnitTPolar67
section UnitTSharp68
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
open Polynomial ubl ubY ucB ubQ
section
open ube ucP
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 1000000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
private lemma red68 (A:NativeAlphaData s p q R T) :
  IsCoprime A.G A.layer.den:=by
 obtain ⟨u,v,h⟩:=A.layer.coprime
 let a:=C A.gamma⁻¹
 have unit:a*C A.gamma=1:=by
  unfold a
  rw[<-C_mul,inv_mul_cancel₀ A.gamma_ne,map_one]
 refine ⟨u*a,v-u*a*A.nu,?_⟩
 unfold NativeAlphaData.G alphaG
 calc
  _=u*(a*C A.gamma)*A.layer.num+v*A.layer.den:=by ring
  _=_:=by rw[unit,mul_one,h]
local notation "jK" => (algebraMap K L)
private lemma uCCD (A:NativeAlphaData s p q R T)(x:L) :
  ord x (ext (planeMap Ndom))=0 ->
  0<ord x (ext (planeMap A.G)) ->
  ord x (ext (planeMap A.Y))=0:=by
 let a:=A.G.map jK;let b:=A.layer.den.map jK;let source:=A.Y.map jK;let γ:=(jK) A.gamma;let M:=Ndom.map jK;intro f pos;simp only[ucj] at f pos ⊢;change 0<(a.rootMultiplicity x:ℤ) at pos;change (M.rootMultiplicity x:ℤ)=0 at f;change (source.rootMultiplicity x:ℤ)=0;have an:a≠0:=by intro h;simp [h] at pos
 have i:M≠0:=(Polynomial.map_ne_zero_iff (jK).injective).mpr (fun z=> by
  have h:=udu;rw[z,natDegree_zero] at h;omega)
 have k:IsCoprime a b:=(red68 A).map (Polynomial.mapRingHom jK)
 have g (e:a.eval x=0):b.eval x≠0:=by
  intro en;obtain ⟨u,v,h⟩:=k;have c:=congrArg (eval x) h;simp only[eval_add,eval_mul,eval_one,e,en,mul_zero,add_zero] at c;exact zero_ne_one c
 have d:M.eval x*(b.eval x)^4=γ^4*source.eval x+(a.eval x)^4:=by
  have e:=congrArg (fun p:K[X]=> (p.map jK).eval x) A.layer.locator
  simpa only [M,a,b,source,γ,NativeAlphaData.G,NativeAlphaData.Y,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_add,Polynomial.map_C,
   eval_mul,eval_pow,eval_add,eval_C] using e
 have me:M.eval x≠0:=by
  intro j;have u:=(rootMultiplicity_pos i).mpr j;omega
 have ge:a.eval x=0:=(rootMultiplicity_pos an).mp (by exact_mod_cast pos)
 rw[rootMultiplicity_eq_zero,Nat.cast_zero];intro l;rw[ge,l,zero_pow (by decide:(4:ℕ)≠0),mul_zero,add_zero] at d
 exact mul_ne_zero me (pow_ne_zero 4 (g ge)) d
private lemma uCXN (s:ubh D)(x:L)(y:K)(c:D.gj 1≠0)(d:ext (planeValue s+planeMap (C y))≠0)(e:ord x (ext (planeValue s+planeMap (C y)))= -1) :
  1<=ord x (ext (planeMap (D.gj 1))):=by
 have b:ext (planeMap (D.gj 1))≠0:=extend_ne (plane_ne c);have a:0<=ord x (ext (planeMap (D.gj 1))):=by rw[ucj];positivity
 apply uAVu x b d a (by decide : (0:ℤ)<1) (by decide) e
 right
 rw[<-map_mul,uh8,mul_add,<-map_mul,ufR,
  us8,ufU,<-map_add,ucj]
 positivity
private lemma uDbF {a:TerminalSiteKind} {n:TerminalPointNumbers}(p:TerminalPointRows a n)(j:a.isNode=0)(l:0<n.firstNumerator -> n.initialSource=0)(kg:1<n.determinantRoot)(r:2*n.terminalDenominator+n.finalSource=1)(g:n.secondNumerator=0)(w:n.secondNumerator-n.firstDirection=1) :
 n.leading=2 /\ n.middle=0 /\ n.wronskianOrder=1:=by
 have hi:a.lowAllowance=0:=by
  clear*-j
  cases a<;>norm_num[TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode] at *
 have al:=uAkI p g;have b:=p.middle_lower;have c:=p.uiX;have d:=p.D_eq;have f:=p.first_factor;have y:=p.first_source_simple;have o:=p.second_factor;have e:=p.second_source_simple;have z:=p.cross_polynomial_nonneg;have s:=p.first_numerator_nonneg;have u:=p.polar_eq;have v:=p.w_eq;have t:=p.phi_eq;have x:=p.polar_triangle;have x':=p.shift_triangle;have q:=p.wronskian;have m:=p.effective_pole_nonneg;have k:=p.effective_pole_cap;have h:=p.polar_exact;unfold TerminalPointNumbers.halfPole at h;have low:=p.quartic_limit;have lead:=p.quartic_first;clear p
 obtain ⟨ha,hG⟩:n.leading=2/\n.firstNumerator=0:=by
  clear low lead h m k;omega
 have i:0<n.effectivePole:=by omega
 have he:=lead i;omega
lemma uAB1 (data:A.TerminalData B r)(c:NativeInputs A r)(x:L) :
 let g:=ord x (ext (planeMap (A.secondG B)));let w:=g-ord x (ext R);let u:=2*ord x (ext (A.terminalD B))+ord x (ext (A.terminalY B))
 g=0 -> u=1 -> w=1 -> ord x (ext A.terminalK)<=1:=by
 intro g w u hg hu hw
 by_contra! hk
 obtain ⟨kind,site⟩:=ujT D c.cap x
 obtain ⟨m,t⟩:=data.point_rows c.p0 c.bn c.qn c.p2 c.q2 c.r2
  c.Tn c.norm c.width c.cap c.primitive x site
 let n:=data.pointNumbers x m;change n.secondNumerator=0 at hg;change 2*n.terminalDenominator+n.finalSource=1 at hu;change n.secondNumerator-n.firstDirection=1 at hw;change 1<n.determinantRoot at hk
 have ho:kind.isNode=0:=by
  have he:kind.isNode=0\/kind.isNode=1:=by cases kind<;>decide
  rcases he with h|h
  .exact h
  have j:=t.originY1 h;change n.finalSource=(if 0<n.secondNumerator then 1 else 0) at j;rw[if_neg (by clear*-hg;omega)] at j
  clear*-hu j;omega
 have om:=site.site_values.1.trans ho;obtain ⟨a,b,q1⟩:=uDbF t ho (uCCD A x om) hk hu hg hw;change ord x (ext (planeMap (D.gj 2)))=2 at a;change ord x (ext (planeMap (D.gj 1)))-ord x (ext (planeMap Ndom))=0 at b;change ord x (ext (planeMap q))=1 at q1
 have rr:ord x (ext R)= -1:=by
  change n.secondNumerator-ord x (ext R)=1 at hw;clear*-hw hg;omega
 have ye:ord x (ext (planeMap (alphaY (C A.eta) B.num B.den)))=1:=by
  have e:=t.second_source_simple;change n.finalSource=0\/n.finalSource=1 at e;change n.finalSource=1;clear*-hu e;omega
 obtain ⟨y,d,M,st,me,_,_,_,_,_,mp,mq,_,_,_,pos,_,_,_,_,polar,_,_,wl,_,_⟩:=
  uAil A B c.p0 c.bn c.qn r c.p2 c.q2 c.r2
   data.R_ne c.Tn data c.norm c.width c.cap c.primitive x
 have k:ucY D x=0:=by clear*-st me om;omega
 let f:=ext (planeMap (D.gj 2));let H:=ext ((D.f1.map planeMap).eval (planeValue s));let N:=ext (planeMap Ndom);let R₀:=ext R;let T₀:=ext T;let W:=R₀^4+N*T₀^4;have an:f≠0:=extend_ne (plane_ne D.ucc);have l:N≠0:=extend_ne (plane_ne (fun z=> by have h:=udu;rw[z,natDegree_zero] at h;omega))
 have v:ord x N=kind.isNode:=site.site_values.1;obtain ⟨Hn,hSlope⟩:=data.uAB7 x;change H≠0 at Hn;change ord x H=n.leading+3*ord x N+n.finalSource+4*(n.firstDirection-n.secondNumerator) at hSlope
 have aa:ord x H=n.leading+3*kind.isNode+n.finalSource+
   4*(n.firstDirection-n.secondNumerator):=by rwa [v] at hSlope
 have p:H=(f*N^3)*W:=by
  have eq:H/f=N^3*R₀^4+N^4*T₀^4:=by
   simpa only [H,f,N,R₀,T₀,map_mul,map_pow,map_add,map_div₀] using congrArg ext c.norm
  have i:=(div_eq_iff an).mp eq;unfold W;rw[i];ring
 have Wn:W≠0:=fun h=> Hn (by rw[p,h,mul_zero])
 have ab:ord x W=n.finalSource+4*(n.firstDirection-n.secondNumerator):=by
  have o:=congrArg (ord x) p
  rw[ord_mul x (mul_ne_zero an (pow_ne_zero 3 l)) Wn,ord_mul x an (pow_ne_zero 3 l),
   ord_pow x l,v] at o
  change ord x H=n.leading+3*kind.isNode+ord x W at o;linarith only[aa,o]
 have v3:ord x W= -3:=by
  have ac:n.finalSource=1:=ye;rw[ab,ac];clear*-hw;omega
 change -(max (ord x f + 3*ucY D x)
   (max (4*M+4*ucY D x-d)
    (2*M+ord x f+2*ucY D x-(ord x (ext (planeMap (D.gj 1)))-d))))<=ord x W at wl
 change ord x f=2 at a;rw[v3,k,a] at wl
 have i:M=1:=by
  change (M+1)/2>ord x (ext (planeMap q))-M ->
    ord x (ext (planeMap q))-M-ucY D x-ord x f=2*ord x (ext R) at polar
  clear*-wl b me om k q1 mq mp polar a rr;omega
 obtain ⟨vn,vo⟩:=pos (by rw[i];decide)
 have bp:=uCXN s x y c.bn vn (by rw[vo,k,i,<-me,om];decide)
 clear*-bp om b;omega
end
end ProximityPrize.SubmissionBinaryLower.T60
end UnitTSharp68
end ProofsTSharp68
