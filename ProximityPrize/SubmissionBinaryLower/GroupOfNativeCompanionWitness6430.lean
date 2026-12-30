import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalSSpecial6407
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ
section
open Polynomial ubl ubY ucB ucP uACv
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 180000
set_option maxRecDepth 4200
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
attribute [local irreducible] Ndom
private lemma nz (p:K[X])(a:p≠0):planeMap p≠0:=
 fun z=> a ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
private lemma Mn:Ndom≠0:=fun z=> by
 have h:=udu;rw[z,natDegree_zero] at h;omega
private lemma u8r {D:ubN}(s:ubh D)(y:K):
  let v:=planeValue s+planeMap (C y)
  (D.f1.map planeMap).eval (planeValue s)=planeMap (D.gj 2)*v^4+
   planeMap (D.gj 1)*v^2+planeMap (D.f1.eval (C y)):=by
 rw[(unF s).1,uuk];simp only[quartic,eval_add,eval_mul,eval_pow,eval_X,eval_C,map_add,map_mul,map_pow];exact (u5G _ _ _ _ _).symm
private lemma uDiG (a e i p:ℤ)(c:0<= a)(b:(e=0/\i=0)\/(e=1/\i=0)\/(e=1/\i=1))(bound:(a+3*(e-i))/2<= p):a/2+2*(e-i)<=2*p:=by rcases b with s|s|s<;>omega
private lemma uDiH (m i c k:ℤ)(a:0<= c)(bound:2*((m+1)/2)-2*i+4*c<= k):m<= k+2*i:=by omega
lemma NativeAlphaData.TerminalData.ordinary_S_order {D:ubN} {s:ubh D}
  {p q:K[X]} {R T:E}(A:NativeAlphaData s p q R T)(B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  {r:K[X]}(data:A.TerminalData B r)(p0:s.P0≠0)(bn:D.gj 1≠0)(qn:q≠0)(p2:p^2=(D.gj 2*D.gj 0).derivative)(q2:q^2=(D.gj 2*D.gj 1).derivative)(r2:r^2=(D.gj 1*D.gj 0).derivative)(Tn:T≠0)(norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)(cap: ∀ i,D.k i<=3)(ad: ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)(x:L):
  -3*ucY D x<= ord x (ext data.S):=by
 let a:=ext (planeMap (D.gj 2));let b:=ext (planeMap (D.gj 1));let j:=ext (planeMap q);let M:=ext (planeMap Ndom);let H:=ext ((D.f1.map planeMap).eval (planeValue s));let g:=ext (planeMap A.G);let an:=ext (planeMap (A.secondG B));let yf:=ext (planeMap A.Y);let d:=ext (planeMap (alphaY (C A.eta) B.num B.den));let ao:=ext A.layer.next;let ap:=ext B.next;let α:=ord x a;let i:=ucY D x;let c:=udQ D x;let γ:=ext (planeMap (C A.gamma));let R₀:=ext R;let T₀:=ext T;let W:=R₀^4+M*T₀^4;let zd:=ext (planeMap B.den);let U:=ext data.direction;let l:=ext (udG p q r);have n:a≠0:=(_root_.map_ne_zero ext).mpr (nz _ D.ucc);have bN:b≠0:=(_root_.map_ne_zero ext).mpr (nz _ bn);have o:M≠0:=(_root_.map_ne_zero ext).mpr (nz _ Mn);have aa:j≠0:=(_root_.map_ne_zero ext).mpr (nz _ qn);have γN:γ≠0:=(_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr A.gamma_ne));have γ0:ord x γ=0:=uiZ x _;have aj:T₀≠0:=(_root_.map_ne_zero ext).mpr Tn;have t:U≠0:=(_root_.map_ne_zero ext).mpr data.direction_ne;have dn:l≠0:=(_root_.map_ne_zero ext).mpr data.det_ne;have ac:(alphaY (C A.eta) B.num B.den).Separable:=uic B.coprime;have ab:d≠0:=(_root_.map_ne_zero ext).mpr (nz _ ac.ne_zero)
 have z1:ord x d<=1:=by
  change ord x (ext (planeMap (alphaY _ _ _)))<=1;rw[ucj];exact_mod_cast rootMultiplicity_le_one_of_separable (ac.map (f:=jK)) x
 have md:rationalDerivative M=ext (planeMap (C (Ndom.coeff 1))):=by
  dsimp only[M];rw[uh8,ufU,ue4.1]
 have Md:rationalDerivative M≠0:=md.symm ▸
  (_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr ue4.2.1))
 have ai:ord x (rationalDerivative M)=0:=by rw[md,uiZ]
 have w:H/a=M^3*R₀^4+M^4*T₀^4:=by
  simpa only [H,a,M,R₀,T₀,map_div₀,map_add,map_mul,map_pow] using congrArg ext norm
 have ag:H=γ^4*a*M^3*d*U^4:=by
  simpa only [H,γ,a,M,d,U,map_mul,map_pow] using congrArg ext data.slope_eq
 have am:W=γ^4*d*U^4:=by
  apply mul_left_cancel₀ (mul_ne_zero n (pow_ne_zero 3 o));have hv:=(div_eq_iff n).mp w;unfold W;linear_combination -hv+ag
 have ah:ord x W=ord x d+4*ord x U:=by
  rw[am,ord_mul x (mul_ne_zero (pow_ne_zero 4 γN) ab) (pow_ne_zero 4 t),
   ord_mul x (pow_ne_zero 4 γN) ab,ord_pow x γN,ord_pow x t,γ0]
  ring
 obtain ⟨y,e,m,site,me,bh,m0,mθ,kC,uC,vO,pO,positive,aD,bD,cO⟩:=
  uAik s p0 bn p q r qn p2 q2 r2 cap ad x
 let V:=ext (planeValue s+planeMap (C y));let P:=ext (planeMap (p+q*C y));let J:=ext (planeMap (r+q*(C y)^2));let cY:=ext (planeMap (D.f1.eval (C y)));let h:=ord x b-e
 have ae:H=a*V^4+b*V^2+cY:=by
  simpa only [H,a,V,b,cY,map_add,map_mul,map_pow] using congrArg ext (u8r s y)
 obtain ⟨_,Wl,_⟩:=uARi (a:=a) (b:=b) (c:=cY) (V:=V) (H:=H)
  (M:=M) (R:=R₀) (T:=T₀) x n bN o aj Md ai w ae e i m me vO cO
 change (e=0/\i=0)\/(e=1/\i=0)\/(e=1/\i=1) at site;have e0:0<= e:=by rcases site with s|s|s<;>rw[s.1]<;>decide
 have i0:i=0\/i=1:=by
  rcases site with s|s|s
  .exact Or.inl s.2
  .exact Or.inl s.2
  .exact Or.inr s.2
 have ie:i<= e:=by rcases site with s|s|s<;>rw[s.1,s.2]<;>decide
 have c0:0<= c:=by unfold c udQ;split<;>decide
 have α0:0<=α:=by unfold α a;rw[ucj];positivity
 have ⟨pd,qd,rd⟩:=uBGE p q r (C y) p2 q2 r2;change rationalDerivative (a*cY)=P^2 at pd;change rationalDerivative (a*b)=j^2 at qd;change rationalDerivative (b*cY)=J^2 at rd
 have pC:P=0\/(α+3*(e-i))/2<= ord x P:=by
  apply u85 x pd
  by_cases z:cY=0
  .exact Or.inl (by rw[z,mul_zero])
  rw[ord_mul x n z];have v:=cO.resolve_left z;exact Or.inr (by change _<=α+_;linarith only[v])
 have qC:(α+e-i)/2<= ord x j:=
  (u85 x qd (α+e-i)
   (Or.inr (by rw[ord_mul x n bN];change _<=α+_;linarith only[bh]))).resolve_left aa
 have rC:J=0\/2*(e-i)<= ord x J:=by
  have ak:=u85 x rd (4*(e-i)) (by
   by_cases z:cY=0
   .exact Or.inl (by rw[z,mul_zero])
   rw[ord_mul x bN z];have v:=cO.resolve_left z;exact Or.inr (by linarith only[v,bh]))
  simpa only [show (4*(e-i))/2=2*(e-i) by omega] using ak
 have al:M^2*l=P^2+j*J:=uAGq p q r (C y)
 have kL:=uAPx x aa o dn al (α/2+2*(e-i))
  (pC.imp_right (uDiG α e i _ α0 site))
  (rC.imp_right (fun rO=> by
   have le:α<=α+e-i:=by linarith only[ie]
   have qb:α/2<= ord x j:=(Int.ediv_le_ediv (by decide:(0:ℤ)<2) le).trans qC
   linarith only[qb,rO]))
 rw[me] at kL;change 2*((m+1)/2)-2*i+4*c<= ord x l at kC;rw[ah] at Wl
 have af:=uDiA α h m (ord x l) (ord x U) (ord x d) e i
  i0 e0 m0 bh (uDiH m i c (ord x l) c0 kC) (by linarith only[kL]) z1 Wl
 change -3*i<= ord x (ext ((udG p q r)*data.direction));rw[map_mul,ord_mul x dn t];exact af
end
section
open Polynomial
set_option maxHeartbeats 2900000
set_option maxRecDepth 6600
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
private lemma half_lower (b a:ℤ):
  b-(max 0 (-a)+1)/2<=(2*b+a)/2:=by
 obtain h|h:=le_total 0 (-a)
 .rw[max_eq_right h]
  omega
 .rw[max_eq_left h]
  omega
private lemma uAVv (x:F) {a p q:E}(c:a≠0)(e:q≠0) {v:ℤ}(d:p=0\/v<= ord x p):
  rationalOdd (a*p/q)=0\/(ord x a+v-ord x q)/2<= ord x (rationalOdd (a*p/q)):=by
 apply uAo6
 by_cases b:p=0
 .exact Or.inl (by rw[b,mul_zero,zero_div])
 rw[ord_div x (mul_ne_zero c b) e,ord_mul x c b];exact Or.inr (by have h:=d.resolve_left b;omega)
private lemma uAVs (x:F)(u:E)(h:ℤ)(a:rationalDerivative u=0\/2*h<= ord x (rationalDerivative u)):
  rationalOdd u=0\/h<= ord x (rationalOdd u):=by
 by_cases z:rationalOdd u=0
 .exact Or.inl z
 have b:rationalDerivative u≠0:=pow_ne_zero _ z;have e:=a.resolve_left b;change 2*h<= ord x ((rationalOdd u)^2) at e;rw[ord_pow x z] at e;change 2*h<=2*ord x (rationalOdd u) at e;exact Or.inr (by omega)
lemma uARh (x:F) {b p q v M g R gamma P:E}(bn:b≠0)(qn:q≠0)(c:M≠0)(j:g≠0)(γn:gamma≠0)(f:R≠0)(l:P≠0)(γ0:ord x gamma=0)(w:rationalOdd (b*v)=rationalOdd (b*p/q)+gamma*M*R/g*P)(e i m:ℤ)(me:ord x M=e)(t:p=0\/(m+1)/2+(e-i)<= ord x p)(z:rationalDerivative (b*v)=0\/2*(e-i)<= ord x (rationalDerivative (b*v))):
  ord x g-i-ord x R-(max 0 (ord x q-(m+1)/2-(ord x b-e)-i)+1)/2<= ord x P:=by
 let a:=gamma*M*R/g*P
 have o:a≠0:=mul_ne_zero
  (div_ne_zero (mul_ne_zero (mul_ne_zero γn c) f) j) l
 let d:=(max 0 (ord x q-(m+1)/2-(ord x b-e)-i)+1)/2
 have d0:0<= d:=by unfold d;have h:=le_max_left (0:ℤ) (ord x q-(m+1)/2-(ord x b-e)-i);omega
 have left:=uAVs x (b*v) (e-i) z
 have n:=uAVv x bn qn t
 have y:(e-i)-d<=(ord x b+((m+1)/2+(e-i))-ord x q)/2:=by
  have h:=half_lower (e-i) (ord x b-e+i+(m+1)/2-ord x q)
  rw[show -(ord x b-e+i+(m+1)/2-ord x q)=ord x q-(m+1)/2-(ord x b-e)-i by ring,
   show 2*(e-i)+(ord x b-e+i+(m+1)/2-ord x q)=ord x b+((m+1)/2+(e-i))-ord x q by ring] at h
  exact h
 have r:rationalOdd (b*v)=0\/(e-i)-d<= ord x (rationalOdd (b*v)):=
  left.imp_right (by omega)
 have s:=n.imp_right (y.trans ·)
 have k:a=rationalOdd (b*v)+rationalOdd (b*p/q):=by
  have bb:rationalOdd (b*v)=rationalOdd (b*p/q)+a:=w
  rw[bb,add_comm (rationalOdd (b*p/q)) a,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have L:=uhn x (k ▸ o) r s
 rw[min_self,<-k] at L
 unfold a at L
 rw[ord_mul x (div_ne_zero (mul_ne_zero (mul_ne_zero γn c) f) j) l,
  ord_div x (mul_ne_zero (mul_ne_zero γn c) f) j,
  ord_mul x (mul_ne_zero γn c) f,ord_mul x γn c,γ0,zero_add,me] at L
 change ord x g-i-ord x R-d<= ord x P
 omega
lemma uADk (x:F) {a p q v g R gamma f Q:E}(b:a≠0)(qn:q≠0)(l:g≠0)(γn:gamma≠0)(k:f≠0)(j:R≠0)(o:Q≠0)(γ0:ord x gamma=0)(t:rationalOdd (a*v)=rationalOdd (a*p/q)+gamma*a*R/(f*g)*Q)(e i m:ℤ)(ab:i<= e)(s:p=0\/(m+1)/2+(e-i)<= ord x p)(z:rationalDerivative (a*v)=0\/0<= ord x (rationalDerivative (a*v))):
  ord x f+ord x g-ord x a-ord x R-(max 0 (ord x q-(m+1)/2-ord x a)+1)/2<= ord x Q:=by
 let c:=gamma*a*R/(f*g)*Q
 have r:c≠0:=mul_ne_zero
  (div_ne_zero (mul_ne_zero (mul_ne_zero γn b) j) (mul_ne_zero k l)) o
 let d:=(max 0 (ord x q-(m+1)/2-ord x a)+1)/2
 have d0:0<= d:=by unfold d;have h:=le_max_left (0:ℤ) (ord x q-(m+1)/2-ord x a);omega
 have left:rationalOdd (a*v)=0 \/ -d<= ord x (rationalOdd (a*v)):=by
  have w:rationalDerivative (a*v)=0\/2*(0:ℤ)<= ord x (rationalDerivative (a*v)):=by simpa using z
  exact (uAVs x (a*v) 0 w).imp_right (by omega)
 have pi:p=0\/(m+1)/2<= ord x p:=s.imp_right (by omega)
 have right:=uAVv x b qn pi
 have y: -d<=(ord x a+(m+1)/2-ord x q)/2:=by
  have h:=half_lower 0 (ord x a+(m+1)/2-ord x q)
  rw[show -(ord x a+(m+1)/2-ord x q)=ord x q-(m+1)/2-ord x a by ring,
   mul_zero,zero_add,zero_sub] at h
  exact h
 have n:c=rationalOdd (a*v)+rationalOdd (a*p/q):=by
  have aa:rationalOdd (a*v)=rationalOdd (a*p/q)+c:=t
  rw[aa,add_comm (rationalOdd (a*p/q)) c,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have L:=uhn x (n ▸ r) left (right.imp_right (y.trans ·))
 rw[min_self,<-n] at L
 unfold c at L
 rw[ord_mul x (div_ne_zero (mul_ne_zero (mul_ne_zero γn b) j) (mul_ne_zero k l)) o,
  ord_div x (mul_ne_zero (mul_ne_zero γn b) j) (mul_ne_zero k l),
  ord_mul x (mul_ne_zero γn b) j,ord_mul x γn b,ord_mul x k l,γ0,zero_add] at L
 change ord x f+ord x g-ord x a-ord x R-d<= ord x Q
 omega
lemma uBTc (x:F) {a b p q v M g R gamma f P Q:E}(j:a≠0)(bn:b≠0)(d:q≠0)(vn:v≠0)(n:M≠0)(k:g≠0)(γn:gamma≠0)(fn:f≠0)(pn:P≠0)(y:Q≠0)(γ0:ord x gamma=0)(s:q*v+p=M*a*(gamma*R)^2)(w:rationalOdd (b*v)=rationalOdd (b*p/q)+gamma*M*R/g*P)(t:rationalOdd (a*v)=rationalOdd (a*p/q)+gamma*a*R/(f*g)*Q)(e i m:ℤ)(l:ord x M=e)(r:i<= e)(m0:0<= m)(h:ord x v=e-i-m)(aa:ord x q< m)(c:p=0\/(m+1)/2+(e-i)<= ord x p)(bD:rationalDerivative (b*v)=0\/2*(e-i)<= ord x (rationalDerivative (b*v)))(z:rationalDerivative (a*v)=0\/0<= ord x (rationalDerivative (a*v))):
  2*ord x R=ord x q-m-i-ord x a /\
   ord x g-i-ord x R-
    (max 0 (ord x q-(m+1)/2-(ord x b-e)-i)+1)/2<= ord x P /\
   ord x f+ord x g-ord x a-ord x R-
    (max 0 (ord x q-(m+1)/2-ord x a)+1)/2<= ord x Q:=by
 have o:p=0\/ord x q+ord x v< ord x p:=c.imp_right (by rw[h];omega)
 obtain ⟨Rn,rO⟩:=uAAp x d vn n j γn γ0 s o;rw[l,h] at rO;refine ⟨by omega,?_,?_⟩
 .exact uARh x bn d n k γn Rn pn γ0 w e i m l c bD
 .exact uADk x j d k γn fn Rn y γ0 t e i m r c z
end
section
open Polynomial ubl ubY ucB
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1900000
set_option maxRecDepth 4900
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
lemma uo9 (D:ubN)(cap: ∀ i,D.k i<=3)(s:Finset L)(h:uil D⊆s):
  (∑ x∈s,udQ D x)=(D.n3:ℤ):=by
 unfold udQ
 rw[<-Finset.sum_filter]
 have b:s.filter (·∈uil D)=uil D:=by
  ext x
  simp only[Finset.mem_filter]
  exact ⟨fun a=> a.2,fun a=> ⟨h a,a⟩⟩
 rw[b,Finset.sum_const,nsmul_eq_mul,mul_one,uBTV D cap]
end
section
open scoped Classical
open Polynomial ubl ubY ucB ucP uACv
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 400000
set_option maxRecDepth 4200
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
attribute [local irreducible] Ndom
noncomputable def ui8 (D:ubN):Finset L:=
 (Finset.univ.filter fun i:I=> D.k i=1).map
  (⟨fun i=> jK (BinaryIRSProfile.domain i),
   (jK).injective.comp BinaryIRSProfile.domain.injective⟩)
noncomputable def uem (D:ubN)(x:L):ℤ:=
 if x∈ui8 D then 1 else 0
lemma urE (D:ubN)(s:Finset L)(h:ui8 D⊆s):
  (∑ x∈s,uem D x)=(D.n1:ℤ):=by
 unfold uem
 rw[<-Finset.sum_filter]
 have b:s.filter (·∈ui8 D)=ui8 D:=by
  ext x
  simp only[Finset.mem_filter]
  exact ⟨fun a=> a.2,fun a=> ⟨h a,a⟩⟩
 rw[b,Finset.sum_const,nsmul_eq_mul,mul_one]
 unfold ui8 ubN.n1
 rw[Finset.card_map]
private lemma uBjJ (D:ubN)(j:I)(x:L)(ix:x=jK (BinaryIRSProfile.domain j)):
  uem D x=(if D.k j=1 then 1 else 0):=by
 unfold uem ui8
 have b:x∈Finset.map (⟨fun i:I=> jK (BinaryIRSProfile.domain i),
   (jK).injective.comp BinaryIRSProfile.domain.injective⟩)
   (Finset.univ.filter fun i:I=> D.k i=1)↔D.k j=1:=by
  rw[Finset.mem_map];constructor
  .rintro ⟨a,ha,hx⟩
   change jK (BinaryIRSProfile.domain a)=x at hx;rw[ix] at hx;have c:=BinaryIRSProfile.domain.injective ((jK).injective hx);subst a;exact (Finset.mem_filter.mp ha).2
  .intro k
   exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,k⟩,ix.symm⟩
 simp only[b]
lemma NativeAlphaData.TerminalData.S_order_lower {D:ubN} {s:ubh D}
  {p q:K[X]} {R T:E}(A:NativeAlphaData s p q R T)(B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  {r:K[X]}(data:A.TerminalData B r)(p0:s.P0≠0)(g:D.gj 1≠0)(l:q≠0)(p2:p^2=(D.gj 2*D.gj 0).derivative)(d:q^2=(D.gj 2*D.gj 1).derivative)(e:r^2=(D.gj 1*D.gj 0).derivative)(n:T≠0)(norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)(cap: ∀ i,D.k i<=3)(f: ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)(x:L):
  4*udQ D x-3*ucY D x+uem D x<= ord x (ext data.S):=by
 have lower:=data.ordinary_S_order A B p0 g l p2 d e n norm cap f x
 by_cases b: ∃ j:I,x=jK (BinaryIRSProfile.domain j)
 .obtain ⟨j,ix⟩:=b
  rw[upg D j x ix,uBjJ D j x ix]
  by_cases a:D.k j=3
  .have lower:=data.order_three_S_order A B p2 d e j a (f j) x ix
   have o:0<= ucY D x:=by unfold ucY;split<;>omega
   simp only[a,show (3:ℕ)≠1 by decide,ite_true,ite_false]
   omega
  by_cases c:D.k j=1
  .have lower:=data.order_one_S_order A B g l p2 d e j c x ix
   have al:ucY D x=1:=by
    unfold ucY;apply if_pos;exact Finset.mem_map.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩,ix.symm⟩
   simp only[c,show (1:ℕ)≠3 by decide,ite_true,ite_false,al]
   omega
  simp only[a,c,ite_false];omega
 .rw[u6F D x b]
  have m:uem D x=0:=by
   unfold uem ui8;apply if_neg;intro h;obtain ⟨j,_,h⟩:=Finset.mem_map.mp h;exact b ⟨j,h.symm⟩
  rw[m];omega
lemma NativeAlphaData.TerminalData.S_degree_lower {D:ubN} {s:ubh D}
  {p q:K[X]} {R T:E}(A:NativeAlphaData s p q R T)(B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  {r:K[X]}(data:A.TerminalData B r)(p0:s.P0≠0)(j:D.gj 1≠0)(m:q≠0)(p2:p^2=(D.gj 2*D.gj 0).derivative)(l:q^2=(D.gj 2*D.gj 1).derivative)(n:r^2=(D.gj 1*D.gj 0).derivative)(g:T≠0)(norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)(cap: ∀ i,D.k i<=3)(d: ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0):
  4*(D.n3:ℤ)-2*(D.n1:ℤ)-3*(D.n0:ℤ)<= spatialDegree data.S:=by
 classical
 let u:=ext data.S;let a:=(ratModel u).num.roots.toFinset∪(ratModel u).denom.roots.toFinset;let s:=a∪(uil D∪ui8 D);have b:a⊆s:=Finset.subset_union_left;have e:ui8 D⊆s:=Finset.subset_union_right.trans Finset.subset_union_right;have f:uil D⊆s:=Finset.subset_union_left.trans Finset.subset_union_right;have ord:=ujp u s (Finset.subset_union_left.trans b) (Finset.subset_union_right.trans b);change (∑ x∈s,ubQ.ord x (ext data.S))=spatialDegree (ext data.S) at ord;rw[uec jK data.S data.S_ne] at ord;have h:=Finset.sum_le_sum (s:=s) (fun x _=> data.S_order_lower A B p0 j m p2 l n g norm cap d x)
 rw[Finset.sum_add_distrib,Finset.sum_sub_distrib,<-Finset.mul_sum,<-Finset.mul_sum,
  ord,uo9 D cap s f,urE D s e] at h
 have c:=umP D s
 push_cast at c
 omega
end
section
open Polynomial ubl ubY ucB ucP
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 4800
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
local notation (priority := high) "X" => Polynomial.X
attribute [local irreducible] Ndom
private lemma uyd (p:K[X])(a:p≠0):ext (planeMap p)≠0:=
 (_root_.map_ne_zero ext).mpr (fun z=>
  a ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z)))
lemma u0v (D:ubN)(x:L):
  0<=uem D x/\uem D x<=ucY D x:=by
 unfold uem ucY
 split
 .rename_i hx
  obtain ⟨j,hj,ix⟩:=Finset.mem_map.mp hx;have a:=(Finset.mem_filter.mp hj).2
  have mem:x∈uxJ D:=
   Finset.mem_map.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩,ix⟩
  rw[if_pos mem];decide
 .split<;>decide
private lemma uBbp (v:E)(x:L)(y z:K)(m:ℤ)(d:0 < m)(b:ext (v+planeMap (C y))≠0)(a:ord x (ext (v+planeMap (C y))) = -m):
  ext (v+planeMap (C z))≠0/\ord x (ext (v+planeMap (C z))) = -m:=by
 have c:ext (v+planeMap (C z))=ext (v+planeMap (C y))+ext (planeMap (C (z-y))):=by
  rw[map_sub,map_sub,map_sub,map_add,map_add];ring
 rw[c]
 by_cases h:ext (planeMap (C (z-y)))=0
 .rw[h,add_zero];exact ⟨b,a⟩
 obtain ⟨n,o⟩:=uiJ x b h (by rw[a,uiZ];omega)
 exact ⟨n,o.trans a⟩
private lemma uAt0 (x:L)(u:K)(ix:x=jK u)(a c w:K[X])(e:(X-C u)^2∣c)(f:w^2=(a*c).derivative):
  ext (planeMap w)=0\/1<=ord x (ext (planeMap w)):=by
 obtain ⟨d,hd⟩:=e
 have b:w.eval u=0:=by
  have he:=congrArg (Polynomial.eval u) f
  rw[hd,eval_pow,show a*((X-C u)^2*d)=(X-C u)^2*(a*d) by ring,
   derivative_mul,derivative_pow] at he
  simpa using he
 by_cases wz:w=0
 .left;rw[wz,map_zero,map_zero]
 right
 rw[ix,ucj,<-eq_rootMultiplicity_map (jK).injective];have g:0<w.rootMultiplicity u:=(rootMultiplicity_pos wz).mpr b;omega
private lemma uAS8 (x:L) {p q r M k:FractionRing L[X]}(g:q≠0)(a:M≠0)(c:k≠0)(b:M^2*k=p^2+q*r)(s:ℤ)(d:p=0\/s<=2*ord x p)(rB:r=0\/s<= ord x q+ord x r):
  s-2*ord x M<= ord x k:=by
 have e:p^2=0\/s<= ord x (p^2):=by
  by_cases z:p=0
  .exact Or.inl (by rw[z,zero_pow (by decide:(2:ℕ)≠0)])
  rw[ord_pow x z];exact Or.inr (by simpa only [Nat.cast_ofNat] using d.resolve_left z)
 have f:q*r=0\/s<= ord x (q*r):=by
  by_cases z:r=0
  .exact Or.inl (by rw[z,mul_zero])
  rw[ord_mul x g z];exact Or.inr (rB.resolve_left z)
 have m:=uhn x (b ▸ mul_ne_zero (pow_ne_zero _ a) c) e f;rw[min_self,<-b,ord_mul x (pow_ne_zero _ a) c,ord_pow x a] at m;omega
lemma uAjD {D:ubN}(s:ubh D)(p q r:K[X])(qn:q≠0)(p2:p^2=(D.gj 2*D.gj 0).derivative)(d:q^2=(D.gj 2*D.gj 1).derivative)(f:r^2=(D.gj 1*D.gj 0).derivative)(R T:E)(norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)(x:L)(y:K)(e m:ℤ)(me:ord x (ext (planeMap Ndom))=e)(m0:0<= m)(mq:m<=2*ord x (ext (planeMap q)))(o:0 < m->ext (planeValue s+planeMap (C y))≠0 /\
   ord x (ext (planeValue s+planeMap (C y)))=e-ucY D x-m)(b:uem D x=1)(t:ord x (ext (planeMap (D.gj 2)))=0\/0< m):
  m+1<=ord x (ext (udG p q r))-4*udQ D x+
   2*ucY D x:=by
 have w:x∈ui8 D:=by
  by_contra h
  rw[uem,if_neg h] at b;omega
 obtain ⟨j,hj,hx⟩:=Finset.mem_map.mp w;have ix:x=jK (BinaryIRSProfile.domain j):=hx.symm;have l:D.k j=1:=(Finset.mem_filter.mp hj).2
 have n:ucY D x=1:=if_pos
  (Finset.mem_map.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩,ix.symm⟩)
 have cc:udQ D x=0:=(upg D j x ix).trans (if_neg (by omega))
 have v:ord x (ext (planeMap Ndom))=1:=ulo x ⟨j,ix⟩
 have mn:ext (planeMap Ndom)≠0:=uyd _ (fun h=> by
  have hd:=udu;rw[h,natDegree_zero] at hd;omega)
 have kn:=(_root_.map_ne_zero ext).mpr (ukF s p q r p2 d f);let z:=C (D.y j);let P:=ext (planeMap (p+q*z));let J:=ext (planeMap (r+q*z^2))
 have g:(P=0\/m+1<=2*ord x P) /\
   (J=0\/m+1<= ord x (ext (planeMap q))+ord x J):=by
  by_cases c:0< m
  .obtain ⟨vn,vo⟩:=o c
   have ee:e=1:=me.symm.trans v;rw[ee,n,sub_self,zero_sub] at vo;obtain ⟨vn',vo'⟩:=uBbp (planeValue s) x y (D.y j) m c vn vo;obtain ⟨hp,hr⟩:=uAVf s j l p q r p2 d f x ix vn';rw[vo'] at hp hr;dsimp only[P,J,z];exact ⟨hp.imp_right (by omega),hr.imp_right (by omega)⟩
  .have a:=t.resolve_right c
   have aa:(D.gj 2).eval (BinaryIRSProfile.domain j)≠0:=by
    rw[ix,ucj,<-eq_rootMultiplicity_map (jK).injective] at a;intro h
    have ab:0<(D.gj 2).rootMultiplicity (BinaryIRSProfile.domain j):=
     (rootMultiplicity_pos D.ucc).mpr h
    omega
   have i:=uAYP.uCdC s j l aa R T norm;obtain ⟨pp,rr⟩:=urZ p q r z p2 d f;have hp:=uAt0 x _ ix _ _ _ i pp;have hr:=uAt0 x _ ix _ _ _ i rr;dsimp only[P,J];exact ⟨hp.imp_right (by omega),hr.imp_right (by omega)⟩
 have bound:=uAS8 x (uyd _ qn) mn kn
  (uAGq p q r z) (m+1) g.1 g.2
 rw[cc,n];omega
lemma uAVx {D:ubN} {s:ubh D} {p q:K[X]} {R T:E}(A:NativeAlphaData s p q R T)(o:q≠0)(r:K[X])(p2:p^2=(D.gj 2*D.gj 0).derivative)(f:q^2=(D.gj 2*D.gj 1).derivative)(g:r^2=(D.gj 1*D.gj 0).derivative)(Rn:R≠0)(x:L)(b:uem D x=1)(a:ord x (ext (planeMap (D.gj 2)))=1)(k:ord x (ext (udG p q r))-4*udQ D x= -2):
  0<=ord x (ext R):=by
 have aa:x∈ui8 D:=by
  by_contra h
  rw[uem,if_neg h] at b;omega
 obtain ⟨j,hj,hx⟩:=Finset.mem_map.mp aa;have ix:x=jK (BinaryIRSProfile.domain j):=hx.symm;have l:D.k j=1:=(Finset.mem_filter.mp hj).2;have cc:udQ D x=0:=(upg D j x ix).trans (if_neg (by omega))
 have i:ord x (ext (planeMap Ndom))=1:=ulo x ⟨j,ix⟩
 have d:ext (planeMap Ndom)≠0:=uyd _ (fun h=> by
  have hd:=udu;rw[h,natDegree_zero] at hd;omega)
 have kn:=(_root_.map_ne_zero ext).mpr (ukF s p q r p2 f g);let z:=C (D.y j);let P:=ext (planeMap (p+q*z));let V:=ext (planeValue s+planeMap z);let Q:=ext (planeMap q);have q0:0<=ord x Q:=by unfold Q;rw[ucj];positivity
 have m:=uyd _ o
 have v:Q*V=0\/1<= ord x (Q*V):=by
  by_cases zero:V=0
  .left;rw[zero,mul_zero]
  right
  rw[ord_mul x m zero];change 1<=ord x Q+ord x V
  by_contra! low
  obtain ⟨hp,hr⟩:=uAVf s j l p q r p2 f g x ix zero;change P=0\/1<=2*ord x P+ord x V at hp;change _=0\/1<=2*ord x (ext (planeMap (r+q*z^2)))+ord x V at hr
  have h:=uAS8 x m d kn (uAGq p q r z)
   1 (hp.imp_right (by intro w;change 1<=2*ord x P;omega))
   (hr.imp_right (by intro w;change 1<= ord x Q+ord x (ext (planeMap (r+q*z^2)));omega))
  clear*-h k cc i;omega
 have ph:P=0\/1<= ord x P:=by
  by_cases zero:p+q*z=0
  .left;unfold P;rw[zero,map_zero,map_zero]
  right
  have va:(D.gj 2).eval (BinaryIRSProfile.domain j)=0:=by
   rw[ix,ucj,<-eq_rootMultiplicity_map (jK).injective] at a;exact (rootMultiplicity_pos D.ucc).mp (by omega)
  have vc:(D.f1.eval z).eval (BinaryIRSProfile.domain j)=0:=by
   have n:(X-C (BinaryIRSProfile.domain j))^(2*D.k j-1)∣D.f1.eval z:=uqS j;rw[l,show 2*(1:ℕ)-1=1 by decide,pow_one] at n
   exact dvd_iff_isRoot.mp n
  have t:(p+q*z).eval (BinaryIRSProfile.domain j)=0:=by
   have h:=congrArg (Polynomial.eval (BinaryIRSProfile.domain j))
    (urZ p q r z p2 f g).1
   rw[eval_pow,derivative_mul] at h;simpa [eval_add,eval_mul,va,vc] using h
  have h:=(rootMultiplicity_pos zero).mpr t;unfold P;rw[ix,ucj,<-eq_rootMultiplicity_map (jK).injective];omega
 let γ:=ext (planeMap (C A.gamma));have c:γ≠0:=uyd _ (C_ne_zero.mpr A.gamma_ne);have go:ord x γ=0:=uiZ x _;have e:=(_root_.map_ne_zero ext).mpr Rn;have an:=uyd _ D.ucc
 have eq:Q*V+P=ext (planeMap Ndom)*ext (planeMap (D.gj 2))*(γ*ext R)^2:=by
  simpa only [Q,V,P,z,γ,map_add,map_mul,map_pow] using congrArg ext (A.shifted_odd_plane_equations o (D.y j)).1
 have w:=uhn x (eq.symm ▸ mul_ne_zero (mul_ne_zero d an) (pow_ne_zero 2 (mul_ne_zero c e))) v ph
 rw[eq,ord_mul x (mul_ne_zero d an) (pow_ne_zero 2 (mul_ne_zero c e)),ord_mul x d an,
  ord_pow x (mul_ne_zero c e),ord_mul x c e] at w
 clear*-w a go i;omega
