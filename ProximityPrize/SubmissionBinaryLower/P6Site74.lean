import ProximityPrize.SubmissionBinaryLower.CpNative60
import ProximityPrize.SubmissionBinaryLower.NativeCompanionSite6432
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ubQ
section
open Polynomial ubl ubY ucB ucP
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1300000
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "G" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
local notation "∂" => rationalDerivative
attribute [local irreducible] Ndom
private lemma uAkJ (a b c M γ R T q p V g y d f:G)(l:a≠0)(k:a*b=M*(f^2*y))(e:M*d^4=γ^4*y+g^4)(wr:q=f*g^2)(norm:(a*V^4+b*V^2+c)/a=M^3*R^4+M^4*T^4)(i:q*V+p=M*a*(γ*R)^2) :
  (γ^2*a*(V+M*T)^2+(M*f)*d^2*V)^2=γ^4*a*c+M*p^2:=by
 have h:=(div_eq_iff l).mp norm
 have sh:(V+M*T)^4=V^4+(M*T)^4:=add_pow_char_pow V (M*T) 2 2
 have pr:q^2*V^2+p^2=M^2*a^2*(γ*R)^4:=by
  have r:=congrArg (fun w:G=>w^2) i
  rw[add_pow_char _ _ 2,mul_pow,mul_pow,mul_pow,<-pow_mul] at r
  exact r
 have m:(M*f)^2*d^4=γ^4*a*b+M*q^2:=by
  rw[mul_assoc (γ^4) a b,k,wr]
  linear_combination M*f^2*e
 have j:γ^4*a^2*(V^4+(M*T)^4)+((M*f)^2*d^4)*V^2 =
   γ^4*a*c+M*p^2:=by
  rw[m]
  linear_combination γ^4*a*h+M*pr+(γ^4*a^2*M^4*T^4+γ^4*a^2*M^3*R^4-
   γ^4*a*c-M*p^2)*CharTwo.two_eq_zero (R:=G)
 rw[add_pow_char _ _ 2]
 calc
  _=γ^4*a^2*(V+M*T)^4+((M*f)^2*d^4)*V^2:=by ring
  _=_:=by rw[sh];exact j
lemma uC8I (x:L)(a b c M γ R T q p V g y d f Q:G)(l:a≠0)(o:M≠0)(z:f≠0)(n:d≠0)(v:Q≠0)(ab:a*b=M*(f^2*y))(ac:M*d^4=γ^4*y+g^4)(wr:q=f*g^2)(norm:(a*V^4+b*V^2+c)/a=M^3*R^4+M^4*T^4)(ag:q*V+p=M*a*(γ*R)^2)(dq : ∂ (M*f)=Q^2)(a0:0<= ord x a)(m0:0<= ord x M)(g0:0<= ord x γ)(aj:0<= ord x M+ord x f)(da:0<= ord x (∂ (a*V)))(vn:V≠0)(e i m:ℤ)(vo:ord x V=e-i-m)(me:ord x M=e)(aa:(e=0/\i=0)\/(e=1/\i=0)\/(e=1/\i=1))(mp:0<m)(po:p=0 \/ (m+1)/2+(e-i)<=ord x p)(co:c=0 \/ 3*(e-i)<=ord x c) :
   min (max 0 (ord x a + min ((ord x a+3*(e-i)+1)/2) ((m+1)/2+e-i+e) - 1))
     (e+ord x f+2*ord x d) <= 2*ord x Q+2*ord x d+ord x a+e-i-m:=by
 let j:=γ^2*a*(V+M*T)^2+(M*f)*d^2*V;let k:=M*f*d^2;have eq:j^2=γ^4*a*c+M*p^2:=uAkJ a b c M γ R T q p V g y d f l ab ac wr norm ag;let lo:=min ((ord x a+3*(e-i)+1)/2) ((m+1)/2+e-i+e)
 have bound (rn:j≠0):lo<=ord x j:=by
  have x1:γ^4*a*c=0 \/ ord x a+3*(e-i)<=ord x (γ^4*a*c):=by
   by_cases r:γ=0
   .left;rw[r,zero_pow (by decide:(4:ℕ)≠0),zero_mul,zero_mul]
   by_cases w:c=0
   .left;rw[w,mul_zero]
   right
   rw[ord_mul x (mul_ne_zero (pow_ne_zero _ r) l) w,ord_mul x (pow_ne_zero _ r) l,ord_pow x r];have h:=co.resolve_left w;clear*-g0 h;omega
  have x2:M*p^2=0 \/ e+2*((m+1)/2+(e-i))<=ord x (M*p^2):=by
   by_cases s:p=0
   .left;rw[s,zero_pow (by decide:(2:ℕ)≠0),mul_zero]
   right
   rw[ord_mul x o (pow_ne_zero _ s),ord_pow x s,me];have h:=po.resolve_left s;clear*-h;omega
  have ah:γ^4*a*c+M*p^2≠0:=by rw[<-eq];exact pow_ne_zero _ rn
  have u:=uhn x ah x1 x2;rw[<-eq,ord_pow x rn] at u;unfold lo;clear*-u aa;omega
 have du : ∂ k=Q^2*d^2:=by
  dsimp only[k];rw[ugO,uhJ,mul_zero,add_zero,dq]
 have ad:a*j=(γ*a*(V+M*T))^2+k*(a*V):=by
  dsimp only[j,k];ring
 have id:Q^2*d^2*(a*V)=∂ (a*j)+k*∂ (a*V):=by
  rw[ad,ufR,uhJ,zero_add,ugO,
   du,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have ae:∂ (a*j)=0 \/ max 0 (ord x a+lo-1)<=ord x (∂ (a*j)):=by
  by_cases rn:j=0
  .left;rw[rn,mul_zero,umm]
  by_cases zn:∂ (a*j)=0
  .exact .inl zn
  have t:=ugV x (mul_ne_zero l rn) zn;rw[ord_mul x l rn] at t;have h:=bound rn;have l0:0<=lo:=by unfold lo;clear*-aa mp a0;omega
  right
  clear*-h l0 t a0;omega
 have ai:k*∂ (a*V)=0 \/ e+ord x f+2*ord x d<=ord x (k*∂ (a*V)):=by
  by_cases h:∂ (a*V)=0
  .left;rw[h,mul_zero]
  right
  have un:k≠0:=mul_ne_zero (mul_ne_zero o z) (pow_ne_zero _ n);rw[ord_mul x un h];dsimp only[k];rw[ord_mul _ (mul_ne_zero o z) (pow_ne_zero _ n),ord_mul _ o z,ord_pow _ n,me];clear*-da;omega
 have af:∂ (a*j)+k*∂ (a*V)≠0:=by
  rw[<-id];exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ v) (pow_ne_zero _ n)) (mul_ne_zero l vn)
 have h:=uhn x af ae ai
 rw[<- id,ord_mul _ (mul_ne_zero (pow_ne_zero _ v) (pow_ne_zero _ n)) (mul_ne_zero l vn),
  ord_mul _ (pow_ne_zero _ v) (pow_ne_zero _ n),ord_pow _ v,ord_pow _ n,ord_mul _ l vn,vo] at h
 change min (max 0 (ord x a+lo-1)) _ <= _;clear*-h;omega
end
end ProximityPrize.SubmissionBinaryLower.ubQ
namespace ProximityPrize.SubmissionBinaryLower.ubQ
section
open Polynomial ubl ubY ucB ucP
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 1700000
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
private lemma u41 (x:L)(γ:K)(γn:γ≠0)(d source a:K[X])(g:source.Separable)(n:a≠0)(m:Ndom*d^4=(C γ)^4*source+a^4)(c:ord x (ext (planeMap Ndom))=1):
  ord x (ext (planeMap source))=(if 0<ord x (ext (planeMap a)) then 1 else 0):=by
 let μ:=jK γ;let yy:=(source.map jK).eval x;let i:=(a.map jK).eval x;have μn:μ≠0:=(_root_.map_ne_zero jK).mpr γn
 have s:(Ndom.map jK).rootMultiplicity x=1:=by
  rw[ucj] at c;exact_mod_cast c
 have j:(Ndom.map jK).eval x=0:=
  (rootMultiplicity_pos ((Polynomial.map_ne_zero_iff (jK).injective).mpr Mn)).mp (by omega)
 have h:=congrArg (fun p:K[X]=> (p.map jK).eval x) m
 simp only[Polynomial.map_mul,Polynomial.map_add,Polynomial.map_pow,Polynomial.map_C,
  eval_mul,eval_add,eval_pow,eval_C,j,zero_mul] at h
 change 0=μ^4*yy+i^4 at h;have r:=rootMultiplicity_le_one_of_separable (g.map (f:=jK)) x;have o:=(g.map (f:=jK)).ne_zero;have k:=(Polynomial.map_ne_zero_iff (jK).injective).mpr n;rw[ucj,ucj]
 by_cases z:i=0
 .have b:yy=0:=(mul_eq_zero.mp (by simpa only [z,zero_pow (by decide:(4:ℕ)≠0),add_zero] using h.symm)).resolve_left
   (pow_ne_zero _ μn)
  have q:=(rootMultiplicity_pos o).mpr b;have l:=(rootMultiplicity_pos k).mpr z;rw[if_pos (by exact_mod_cast l)]
  omega
 .have b:yy≠0:=fun e=> pow_ne_zero 4 z (by rw[e,mul_zero,zero_add] at h;exact h.symm)
  rw[rootMultiplicity_eq_zero b,rootMultiplicity_eq_zero z,Nat.cast_zero,if_neg (by decide)]
private lemma u8r {D:ubN}(s:ubh D)(y:K):
  let v:=planeValue s+planeMap (C y)
  (D.f1.map planeMap).eval (planeValue s)=planeMap (D.gj 2)*v^4+
   planeMap (D.gj 1)*v^2+planeMap (D.f1.eval (C y)):=by
 rw[(unF s).1,uuk];simp only[quartic,eval_add,eval_mul,eval_pow,eval_X,eval_C,map_add,map_mul,map_pow];exact (u5G _ _ _ _ _).symm
private lemma uAl2 (x:L) {a b c V H M R T:G} {m j:ℤ}(e:a≠0)(p:b≠0)(f:M≠0)(g:R≠0)(k:V≠0)(nm:H/a=M^3*R^4+M^4*T^4)(v:H=a*V^4+b*V^2+c)(r:ord x a=1)(ob:ord x b=1+4*j)(om:ord x M=1)(ov:ord x V=1-m)(oc:c=0\/3<=ord x c)(z:2*j<m)(n:(2-m)%2=0):False:=by
 have i:ord x (b*V^2)=1+4*j+2*(1-m):=by
  rw[ord_mul x p (pow_ne_zero _ k),ord_pow x k,ob,ov] <;>
  rfl
 have d:ord x (b*V^2+c)=1+4*j+2*(1-m):=by
  by_cases l:c=0
  .rw[l,add_zero,i]
  have t:=oc.resolve_left l
  exact (uiJ x (mul_ne_zero p (pow_ne_zero _ k)) l (by clear*-t i z;omega)).2.trans i
 have w:b*V^2+c=a*(M^3*R^4)+a*(M*T+V)^4:=by
  have y:H=(M^3*R^4+M^4*T^4)*a:=(div_eq_iff e).mp nm
  calc
   b*V^2+c = H+a*V^4:=by
    rw[v,add_assoc (a*V^4) (b*V^2) c,add_comm (a*V^4) (b*V^2+c),add_assoc,CharTwo.add_self_eq_zero,add_zero]
   _ = _:=by
    rw[y,show (M*T+V)^4=(M*T)^4+V^4 from add_pow_char_pow _ _ 2 2,mul_pow]
    ring
 rw[w] at d
 have q:=mul_ne_zero e (mul_ne_zero (pow_ne_zero 3 f) (pow_ne_zero 4 g))
 have h:ord x (a*(M^3*R^4))=4+4*ord x R:=by
  rw[ord_mul x e (mul_ne_zero (pow_ne_zero _ f) (pow_ne_zero _ g)),
   ord_mul x (pow_ne_zero _ f) (pow_ne_zero _ g),ord_pow x f,ord_pow x g,r,om]
  norm_num <;> ring
 by_cases zero:M*T+V=0
 .rw[zero,zero_pow (by decide:(4:ℕ)≠0),mul_zero,add_zero,h] at d
  clear*-d n;omega
 have s:=mul_ne_zero e (pow_ne_zero 4 zero)
 have o:ord x (a*(M*T+V)^4)=1+4*ord x (M*T+V):=by
  rw[ord_mul x e (pow_ne_zero _ zero),ord_pow x zero,r] <;>
  rfl
 obtain lt|ge:=lt_or_ge (ord x (a*(M^3*R^4))) (ord x (a*(M*T+V)^4))
 .rw[(uiJ x q s lt).2,h] at d
  clear*-d n;omega
 have lt:ord x (a*(M*T+V)^4)<ord x (a*(M^3*R^4)):=by
  clear*-ge h o;omega
 rw[add_comm (a*(M^3*R^4)),(uiJ x s q lt).2,o] at d
 clear*-d n;omega
private lemma uAjV (x:L) {a b c V H M R T:G} {m j α h:ℤ}(e:a≠0)(r:b≠0)(f:M≠0)(g:R≠0)(n:V≠0)(nm:H/a=M^3*R^4+M^4*T^4)(y:H=a*V^4+b*V^2+c)(t:ord x a=α)(ob:ord x b=1+h)(om:ord x M=1)(ov:ord x V=1-m)(oc:c=0\/3<=ord x c)(hm:h<2*m)(p:(α+1-m)%2=0)(k:α+h=4*j\/α+h=4*j+1):False:=by
 have l:ord x (b*V^2)=1+h+2*(1-m):=by
  rw[ord_mul x r (pow_ne_zero _ n),ord_pow x n,ob,ov] <;>
  rfl
 have d:ord x (b*V^2+c)=1+h+2*(1-m):=by
  by_cases o:c=0
  .rw[o,add_zero,l]
  have w:=oc.resolve_left o
  exact (uiJ x (mul_ne_zero r (pow_ne_zero _ n)) o (by clear*-w l hm;omega)).2.trans l
 have z:b*V^2+c=a*(M^3*R^4)+a*(M*T+V)^4:=by
  have hh:H=(M^3*R^4+M^4*T^4)*a:=(div_eq_iff e).mp nm
  calc
   b*V^2+c = H+a*V^4:=by
    rw[y,add_assoc (a*V^4) (b*V^2) c,add_comm (a*V^4) (b*V^2+c),add_assoc,CharTwo.add_self_eq_zero,add_zero]
   _ = _:=by
    rw[hh,show (M*T+V)^4=(M*T)^4+V^4 from add_pow_char_pow _ _ 2 2,mul_pow]
    ring
 rw[z] at d
 have s:=mul_ne_zero e (mul_ne_zero (pow_ne_zero 3 f) (pow_ne_zero 4 g))
 have i:ord x (a*(M^3*R^4))=α+3+4*ord x R:=by
  rw[ord_mul x e (mul_ne_zero (pow_ne_zero _ f) (pow_ne_zero _ g)),
   ord_mul x (pow_ne_zero _ f) (pow_ne_zero _ g),ord_pow x f,ord_pow x g,t,om]
  norm_num <;> ring
 by_cases zero:M*T+V=0
 .rw[zero,zero_pow (by decide:(4:ℕ)≠0),mul_zero,add_zero,i] at d
  clear*-d p k;omega
 have v:=mul_ne_zero e (pow_ne_zero 4 zero)
 have q:ord x (a*(M*T+V)^4)=α+4*ord x (M*T+V):=by
  rw[ord_mul x e (pow_ne_zero _ zero),ord_pow x zero,t] <;>
  rfl
 obtain lt|ge:=lt_or_ge (ord x (a*(M^3*R^4))) (ord x (a*(M*T+V)^4))
 .rw[(uiJ x s v lt).2,i] at d
  clear*-d p k;omega
 have lt:ord x (a*(M*T+V)^4)<ord x (a*(M^3*R^4)):=by
  clear*-ge i q;omega
 rw[add_comm (a*(M^3*R^4)),(uiJ x v s lt).2,q] at d
 clear*-d p k;omega
def uoO (a e i m o d g₁ yy zd:ℤ):Prop:=
 -i<=d+2*zd /\ 0<=e+o+2*yy /\
 (0<m->min (max 0 (a+min ((a+3*(e-i)+1)/2) ((m+1)/2+e-i+e)-1)) (e+o+2*yy)<=
   2*(d+2*g₁)+2*yy+a+e-i-m)
lemma uCZd {D:ubN} {s:ubh D}
  {p q:K[X]} {R T:E}(A:NativeAlphaData s p q R T)(B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)(p0:s.P0≠0)(bn:D.gj 1≠0)(qn:q≠0)(r:K[X])(p2:p^2=(D.gj 2*D.gj 0).derivative)(q2:q^2=(D.gj 2*D.gj 1).derivative)(r2:r^2=(D.gj 1*D.gj 0).derivative)(Rn:R≠0)(Tn:T≠0)(Φn:A.secondPhi B≠0)(norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)(aW:A.secondG B≠0)(aY:A.Q≠0)(cap: ∀ i,D.k i<=3)(aJ: ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)(x:L):
  ∃ (e m piBound:ℤ),
   let a:=ord x (ext (planeMap (D.gj 2)));let h:=ord x (ext (planeMap (D.gj 1)))-e;let g:=ord x (ext (planeMap A.G));let g₁:=ord x (ext (planeMap (A.secondG B)));let z:=ord x (ext (planeMap (alphaY (C A.eta) B.num B.den)));let y:=ord x (ext (planeMap A.Y));let i:=ucY D x;let θ:=ord x (ext (planeMap q));let ρ:=ord x (ext R);let k:=ord x (ext (udG p q r))-4*udQ D x;let aV:=max 0 (-ord x (ext (A.secondPhi B)))
   AlphaCompanionOrderRows (ord x (ext A.layer.next)) g a h y m k (ord x (ext A.Q))
    (-ord x (ext (ud5 s q r))) ρ (ord x (ext T)) θ g₁ z
    (ord x (ext B.next)) aV piBound (ord x (ext (planeMap B.den))) i e /\
   ord x (ext A.layer.next)+g-a-ρ-(max 0 (θ-(m+1)/2-a-e+i)+1)/2<=ord x (ext A.Q) /\
   (-piBound-1+e<=4*ρ) /\
   (0<g→m+i-e<= a+2*ord x (ext A.Q)) /\
   ord x (ext (planeMap Ndom))=e /\
   (A.P≠0→g-i-ρ-(max 0 (θ-(m+1)/2-h-i)+1)/2<=ord x (ext A.P)) /\
   (e=1->y=(if 0< g then 1 else 0)/\z=(if 0< g₁ then 1 else 0)) /\
   (e=1→i=0→a=1->∀ j:ℤ,h=4*j->2*j<m→m<=1) /\
   (e=1→i=0->∀ j:ℤ,ord x (ext A.layer.next)=2*j→m<=a\/2*m<=h) /\
   uoO a e i m (ord x (ext A.layer.next)) (ord x (ext B.next)) g₁
     (ord x (ext (planeMap A.layer.den))) (ord x (ext (planeMap B.den))) /\
   (uem D x=1->(a=0\/0< m)→m+1<=k+2*i):=by
 let a:=ext (planeMap (D.gj 2));let b:=ext (planeMap (D.gj 1));let t:=ext (planeMap q);let M:=ext (planeMap Ndom);let H:=ext ((D.f1.map planeMap).eval (planeValue s));let g:=ext (planeMap A.G);let ah:=ext (planeMap (A.secondG B));let o:=ext (planeMap A.Y);let ac:=ext (planeMap (alphaY (C A.eta) B.num B.den));let n:=ext A.layer.next;let ae:=ext B.next;let α:=ord x a;let i:=ucY D x;let c:=udQ D x;let γ:=ext (planeMap (C A.gamma));let R₀:=ext R;let T₀:=ext T;let W:=R₀^4+M*T₀^4;let zd:=ext (planeMap B.den);let Φ:=ext (A.secondPhi B);have aN:a≠0:=(_root_.map_ne_zero ext).mpr (nz _ D.ucc);have bN:b≠0:=(_root_.map_ne_zero ext).mpr (nz _ bn);have MN:M≠0:=(_root_.map_ne_zero ext).mpr (nz _ Mn);have am:t≠0:=(_root_.map_ne_zero ext).mpr (nz _ qn);have fN:n≠0:=(_root_.map_ne_zero ext).mpr A.layer.next_ne;have aw:ae≠0:=(_root_.map_ne_zero ext).mpr B.next_ne;have γN:γ≠0:=(_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr A.gamma_ne));have γ0:ord x γ=0:=uiZ x _;have af:R₀≠0:=(_root_.map_ne_zero ext).mpr Rn;have aA:T₀≠0:=(_root_.map_ne_zero ext).mpr Tn;have Φne:Φ≠0:=(_root_.map_ne_zero ext).mpr Φn;have a2:zd≠0:=(_root_.map_ne_zero ext).mpr (nz _ B.den_ne);have aC:=aW;have av:ah≠0:=(_root_.map_ne_zero ext).mpr (nz _ aC);have Qn:ext A.Q≠0:=(_root_.map_ne_zero ext).mpr aY;have yp:A.Y.Separable:=uic A.layer.coprime;have ar:(alphaY (C A.eta) B.num B.den).Separable:=uic B.coprime;have yn:o≠0:=(_root_.map_ne_zero ext).mpr (nz _ yp.ne_zero);have aI:ac≠0:=(_root_.map_ne_zero ext).mpr (nz _ ar.ne_zero)
 have qR:t=n*g^2:=by
  have h:planeMap q=A.layer.next*(planeMap A.G)^2:=A.layer.wronskian;simpa only [t,n,g,map_mul,map_pow] using congrArg ext h
 have gn:g≠0:=fun z=> am (by rw[qR,z,zero_pow (by decide:(2:ℕ)≠0),mul_zero])
 have az:=congrArg (ord x) qR;rw[ord_mul x fN (pow_ne_zero _ gn),ord_pow x gn] at az;change ord x t=ord x n+2*ord x g at az
 have aS:ext A.Q=ae*ah^2:=by
  have h:A.Q=B.next*(planeMap (A.secondG B))^2:=B.wronskian;simpa only [ae,ah,map_mul,map_pow] using congrArg ext h
 have aq:=congrArg (ord x) aS;rw[ord_mul x aw (pow_ne_zero _ av),ord_pow x av] at aq;change ord x (ext A.Q)=ord x ae+2*ord x ah at aq
 have aR:n=ae^2*ac:=by
  have h:=B.factor;simpa only [n,ae,ac,map_mul,map_pow] using congrArg ext h
 have ak:=congrArg (ord x) aR;rw[ord_mul x (pow_ne_zero _ aw) aI,ord_pow x aw] at ak;change ord x n=2*ord x ae+ord x ac at ak
 have ab:a*b=M*(n^2*o):=by
  have aa:planeMap (D.gj 2)*planeMap (D.gj 1)=planeMap Ndom*udN D:=by
   unfold udN;rw[mul_comm (planeMap Ndom),div_mul_cancel₀ _ (nz _ Mn),map_mul]
  rw[A.layer.factor] at aa;have h:planeMap (D.gj 2)*planeMap (D.gj 1)=planeMap Ndom*(A.layer.next^2*planeMap A.Y):=aa;simpa only [a,b,M,n,o,map_mul,map_pow] using congrArg ext h
 have ai:=congrArg (ord x) ab
 rw[ord_mul x aN bN,ord_mul x MN (mul_ne_zero (pow_ne_zero _ fN) yn),
  ord_mul x (pow_ne_zero _ fN) yn,ord_pow x fN] at ai
 change ord x a+ord x b=ord x M+(2*ord x n+ord x o) at ai
 have md:rationalDerivative M=ext (planeMap (C (Ndom.coeff 1))):=by
  dsimp only[M];rw[uh8,ufU,ue4.1]
 have Md:rationalDerivative M≠0:=md.symm ▸
  (_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr ue4.2.1))
 have aX:ord x (rationalDerivative M)=0:=by rw[md,uiZ]
 have ag:H/a=M^3*R₀^4+M^4*T₀^4:=by
  simpa only [H,a,M,R₀,T₀,map_div₀,map_add,map_mul,map_pow] using congrArg ext norm
 have φlin:Φ=zd*R₀+ah*T₀:=by
  simp only[Φ,zd,R₀,ah,T₀,NativeAlphaData.secondPhi,map_add,map_mul]
 have φfour:Φ^4+γ^4*ac*T₀^4=zd^4*W:=by
  have h:(A.secondPhi B)^4+(planeMap (C A.gamma))^4*planeMap (alphaY (C A.eta) B.num B.den)*T^4=
    (planeMap B.den)^4*(R^4+planeMap Ndom*T^4):=uAZa B.locator R T
  simpa only [Φ,γ,ac,T₀,zd,W,R₀,M,map_add,map_mul,map_pow] using congrArg ext h
 have aT:ord x (γ^4)=0:=by rw[ord_pow x γN,γ0,mul_zero]
 have z0 (p:K[X]):0<=ord x (ext (planeMap p)):=by rw[ucj];positivity
 have a0:0<=ord x a:=z0 _
 have bo (P:K[X]) (sep:P.Separable):
   ord x (ext (planeMap P))=0\/ord x (ext (planeMap P))=1:=by
  rw[ucj];have h:=rootMultiplicity_le_one_of_separable (sep.map (f:=jK)) x;clear*-h;omega
 obtain ⟨y,e,m,site,me,bh,m0,mθ,kC,uC,vO,pO,positive,aD,bD,cO⟩:=
  uAik s p0 bn p q r qn p2 q2 r2 cap aJ x
 let V:=ext (planeValue s+planeMap (C y));let P:=ext (planeMap (p+q*C y));let cY:=ext (planeMap (D.f1.eval (C y)));let h:=ord x b-e;let piBound:=max (α+3*i) (max (4*m+4*i-e) (2*m+α+2*i-h))
 have al:H=a*V^4+b*V^2+cY:=by
  simpa only [H,a,V,b,cY,map_add,map_mul,map_pow] using congrArg ext (u8r s y)
 obtain ⟨Wn,Wl,To⟩:=uARi (a:=a) (b:=b) (c:=cY) (V:=V) (H:=H)
  (M:=M) (R:=R₀) (T:=T₀) x aN bN MN aA Md aX ag al e i m me vO cO
 have cb:=uAo7 (R:=R₀) (T:=T₀) (W:=W) (d:=zd) (num:=ah)
  (source:=ac) (lam:=γ^4) (Φ:=Φ) x af aA Wn a2 av aI (pow_ne_zero 4 γN) Φne
  φlin φfour aT piBound Wl
 obtain ⟨l₀,b₀,a₀⟩:=A.shifted_odd_plane_equations qn y
 have ay:t*V+P=M*a*(γ*R₀)^2:=by
  simpa only [t,V,P,M,a,γ,R₀,map_add,map_mul,map_pow] using congrArg ext l₀
 have ap:P=0\/(m+1)/2+(e-i)<= ord x P:=by simpa only [add_sub_assoc] using pO
 have aF:=uAZc (a:=a) (p:=P) (q:=t) (v:=V) (M:=M) (gamma:=γ) (R:=R₀)
  x aN am MN γN af γ0 ay e i m me m0 (z0 q) vO ap positive
 have sh:i<=e:=by
  change (e=0/\i=0)\/(e=1/\i=0)\/(e=1/\i=1) at site;rcases site with h|h|h
  .rw[h.1,h.2]<;>decide
  .rw[h.1,h.2]<;>decide
  .rw[h.1,h.2]<;>decide
 have ad:rationalOdd (a*V)=rationalOdd (a*P/t)+γ*a*R₀/(n*g)*ext A.Q:=by
  have e:=congrArg ext a₀;simp only[map_mul,map_add,map_div₀,<-uts] at e;rw[mul_div_assoc a P t];simpa only [a,V,P,t,γ,R₀,n,g,map_add,map_mul,map_div₀] using e
 have bd:rationalOdd (b*V)=rationalOdd (b*P/t)+γ*M*R₀/g*ext A.P:=by
  have e:=congrArg ext b₀;simp only[map_mul,map_add,map_div₀,<-uts] at e;rw[mul_div_assoc b P t];simpa only [b,V,P,t,γ,M,R₀,g,map_add,map_mul,map_div₀] using e
 have pay:=uADk x aN am gn γN fN af Qn γ0 ad e i m sh ap aD
 have aG:=uADk x aN am gn γN fN af Qn γ0 ad i i (m+2*(e-i))
   le_rfl (ap.imp_right (by intro hp;clear*-hp;omega)) aD
 rw[show (m+2*(e-i)+1)/2=(m+1)/2+(e-i) by clear*-m e i;omega,
   show ord x t-((m+1)/2+(e-i))-ord x a=ord x t-(m+1)/2-ord x a-e+i by ring] at aG
 have aU (Pn:A.P≠0):=
  uARh x bN am MN gn γN af ((_root_.map_ne_zero ext).mpr Pn) γ0 bd e i m me
   ap bD
 have factor:α+h=2*ord x n+ord x o:=by
  rw[me] at ai;unfold α h;linarith only[ai]
 change 2*((m+1)/2)-2*i+4*udQ D x<=ord x (ext (udG p q r)) at kC
 have au:0 < m->α+e-i < m->(α+e-i-m)%2=0:=by
  intro pos low;obtain ⟨vn,vo⟩:=positive pos;change V≠0 at vn;change ord x V=e-i-m at vo;change rationalDerivative (a*V)=0\/0<=ord x (rationalDerivative (a*V)) at aD;have eq:ord x (a*V)=α+e-i-m:=by rw[ord_mul x aN vn,vo];unfold α;ring
  by_contra bad
  have odd:(α+e-i-m)%2=1:=by clear*-bad;omega
  have v:=uq2 x (mul_ne_zero aN vn) (by rw[eq];exact odd)
  rcases aD with h|h
  .exact v.1 h
  .rw[v.2,eq] at h
   clear*-low h;omega
 have aQ:e=1→i=0->α=1->∀ j:ℤ,h=4*j->2*j<m→m<=1:=by
  intro en iz ao j ho jm
  by_contra! large
  have hn:ord x b=1+4*j:=by unfold h at ho;clear*-en ho;omega
  obtain ⟨vn,vo⟩:=positive (by clear*-large;omega)
  change V≠0 at vn;change ord x V=e-i-m at vo
  have ax:(2-m)%2=0:=by
   by_cases mx:m=2
   .rw[mx];decide
   have hh:=au (by clear*-large;omega) (by clear*-en iz ao mx large;omega)
   clear*-en iz ao hh;omega
  refine uAl2 x (m:=m) (j:=j) aN bN MN af vn ag al ao hn
   (me.trans en) (by clear*-en iz vo;omega) ?_ jm ax
  rcases cO with cz|cg
  .exact .inl cz
  .right
   change 3*(e-i)<=ord x cY at cg;clear*-en iz cg;omega
 have aP:e=1→i=0->∀ j:ℤ,ord x n=2*j→m<=α\/2*m<=h:=by
  intro en iz j oj
  by_contra! bad
  have pos:0<m:=by change 0<=α at a0;clear*-bad a0;omega
  obtain ⟨vn,vo⟩:=positive pos;change V≠0 at vn;change ord x V=e-i-m at vo;have hn:ord x b=1+h:=by unfold h;clear*-en;omega
  have ax:(α+1-m)%2=0:=by
   by_cases aH:α+1=m
   .rw[aH,sub_self];decide
   have pa:=au pos (by clear*-en iz bad aH;omega)
   clear*-en iz pa;omega
  have pair:α+h=4*j\/α+h=4*j+1:=by
   have aZ:ord x o=0\/ord x o=1:=bo _ yp;clear*-factor oj aZ;omega
  refine uAjV x (m:=m) (j:=j) (α:=α) (h:=h) aN bN MN af vn ag al rfl hn
   (me.trans en) (by clear*-en iz vo;omega) ?_ bad.2 ax pair
  rcases cO with cz|cg
  .exact .inl cz
  .right
   change 3*(e-i)<=ord x cY at cg;clear*-en iz cg;omega
 have aK:=uBEz x M R₀ T₀ MN af aA e piBound me
  (by clear*-site;omega) Wn Wl To
 have aL:0< ord x g→m+i-e<=α+2*ord x (ext A.Q):=by
  intro gp;let d:=ext (planeMap A.layer.den);have dn:d≠0:=(_root_.map_ne_zero ext).mpr (nz _ A.layer.den_ne)
  have loc:M*d^4=γ^4*o+g^4:=by
   have l:Ndom*A.layer.den^4=(C A.gamma)^4*A.Y+A.G^4:=A.layer.locator;simpa only [M,d,γ,o,g,map_mul,map_add,map_pow] using congrArg (fun w=> ext (planeMap w)) l
  have d0:=z0 A.layer.den;have aj:=z0 Ndom;have unit:ord x d=0:=uBBx x M γ o d g MN γN yn dn gn loc aj γ0 d0 (bo _ yp) gp
  have dq:rationalDerivative (M*n)= (ext A.Q)^2:=by
   dsimp only[M,n,NativeAlphaData.Q];rw[<-map_mul,uh8,<-map_pow]
   rfl
  have an:0<= ord x M+ord x n:=by
   have hy:ord x o=0\/ord x o=1:=bo _ yp;have hb:0<= ord x b:=z0 _;have hm:0<= ord x M:=aj;change 0<= ord x a at a0;clear*-ai hy hb hm a0;omega
  by_cases mp:0< m
  .obtain ⟨vn,vo⟩:=positive mp
   change V≠0 at vn;change ord x V=e-i-m at vo
   have da:0<= ord x (rationalDerivative (a*V)):=by
    rcases aD with h|h
    .change rationalDerivative (a*V)=0 at h
     rw[h,uli]
    exact h
   rw[al] at ag
   have h:=uBBy x a b cY M γ R₀ T₀ t P V g o d n (ext A.Q)
    aN MN fN dn Qn ab loc qR ag ay dq a0 aj γ0.ge (z0 _) (z0 _) d0 an da vn
   rw[unit,vo] at h;unfold α;clear*-h;omega
  .have hq:0<=2*ord x (ext A.Q):=by
    have h:0<= ord x (rationalDerivative (M*n)):=by
     by_cases h:rationalDerivative (M*n)=0
     .rw[h,uli]
     have low:=ugV x (mul_ne_zero MN fN) h;rw[ord_mul _ MN fN] at low;clear*-low an;omega
    rw[dq,ord_pow _ Qn] at h;exact h
   clear*-mp sh a0 hq;omega
 refine ⟨e,m,piBound,⟨site,au,a0,bh,factor,az,m0,mθ,?_,uC,bo _ yp,bo _ ar,z0 _,ak,aq,
  aF.2,aF.1,pay,rfl,To,cb⟩,aG,aK,aL,me,aU,?_,aQ,aP,?_,?_⟩
 .linarith only[kC]
 .intro en
  have aE:ord x M=1:=me.trans en;have aM:Ndom*A.layer.den^4=(C A.gamma)^4*A.Y+A.G^4:=A.layer.locator;have aO:Ndom*B.den^4=(C A.gamma)^4*alphaY (C A.eta) B.num B.den+(A.secondG B)^4:=B.locator
  exact ⟨u41 x A.gamma A.gamma_ne A.layer.den A.Y A.G yp
   (fun z=> gn (by dsimp only[g];rw[z,map_zero,map_zero])) aM aE,
   u41 x A.gamma A.gamma_ne B.den _ _ ar aC aO aE⟩
 .let d:=ext (planeMap A.layer.den)
  have dn:d≠0:=(_root_.map_ne_zero ext).mpr (nz _ A.layer.den_ne)
  have loc:M*d^4=γ^4*o+g^4:=by
   have l:Ndom*A.layer.den^4=(C A.gamma)^4*A.Y+A.G^4:=A.layer.locator;simpa only [M,d,γ,o,g,map_mul,map_add,map_pow] using congrArg (fun w=> ext (planeMap w)) l
  have d0:=z0 A.layer.den;have aj:=z0 Ndom
  have dq:rationalDerivative (M*n)= (ext A.Q)^2:=by
   dsimp only[M,n,NativeAlphaData.Q];rw[<-map_mul,uh8,<-map_pow]
   rfl
  have an:0<= ord x M+ord x n:=by
   have hy:ord x o=0\/ord x o=1:=bo _ yp;have hb:0<= ord x b:=z0 _;have hm:0<= ord x M:=aj;change 0<= ord x a at a0;clear*-ai hy hb hm a0;omega
  change ord x M=e at me;change 0<=ord x a at a0
  have sd: -i<=ord x ae+2*ord x zd:=by
   have zy:=bo _ yp;have zz:=bo _ ar;have a1:0<=ord x zd:=z0 _;change -i<=ord x b-e at bh;change ord x n=2*ord x ae+ord x ac at ak;change ord x o=0\/ord x o=1 at zy;change ord x ac=0\/ord x ac=1 at zz;clear*-ai ak zy zz a0 me bh site a1;omega
  refine ⟨sd,?_,?_⟩
  .change 0<=e+ord x n+2*ord x d
   change 0<=ord x d at d0;clear*-d0 an me;omega
  .intro mp
   obtain ⟨vn,vo⟩:=positive mp;change V≠0 at vn;change ord x V=e-i-m at vo
   have da:0<= ord x (rationalDerivative (a*V)):=by
    rcases aD with h|h
    .change rationalDerivative (a*V)=0 at h
     rw[h,uli]
    exact h
   rw[al] at ag
   have aB:=uC8I x a b cY M γ R₀ T₀ t P V g o d n (ext A.Q)
    aN MN fN dn Qn ab loc qR ag ay dq a0 aj γ0.ge an da vn e i m vo me site mp ap cO
   rw[aq] at aB;exact aB
 .exact uAjD s p q r qn p2 q2 r2 R T norm x y e m me m0 mθ positive
end
end ProximityPrize.SubmissionBinaryLower.ubQ
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open Polynomial ubl ubY ucB ucP
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
open ucs
set_option maxHeartbeats 1800000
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
def ulQ (e y f g h b z P d:ℤ)(a:Prop):Prop:=
 Tri e (y-4*b) (4*(g-b)) /\
 Tri e (f-4*z) (4*(h-z)) /\
 (a -> Tri (y-4*b) (f-4*z) (2*(P-d)-4*b-4*z))
private lemma uA3V (x:L) {M γ y b g:G}(f:M≠0)(c:γ≠0)(yn:y≠0)(a:b≠0)(d:g≠0)(go:ord x γ=0)(e:M*b^4=γ^4*y+g^4):
 Tri (ord x M) (ord x y-4*ord x b) (4*(ord x g-ord x b)):=by
 have q:=triangle (mul_ne_zero (pow_ne_zero 4 c) yn) (pow_ne_zero 4 d)
   (mul_ne_zero f (pow_ne_zero 4 a)) e.symm x
 rw[ord_mul x (pow_ne_zero 4 c) yn,ord_mul x f (pow_ne_zero 4 a),
    ord_pow x c,ord_pow x a,ord_pow x d,go] at q
 unfold Tri at *;omega
private lemma uCTS (x:L) {M γ y f b z g h C:G} {P d:ℤ}(a:γ≠0)(yn:y≠0)(m:f≠0)(c:b≠0)(k:z≠0)(i:C≠0)(go:ord x γ=0)(e:M*b^4=γ^4*y+g^4)(j:M*z^4=γ^4*f+h^4)(l:C=g*z+h*b)(p:P=d+2*ord x C):
 Tri (ord x y-4*ord x b) (ord x f-4*ord x z) (2*(P-d)-4*ord x b-4*ord x z):=by
 have n:y*z^4+f*b^4=C^4 / γ^4:=by
  apply (eq_div_iff (pow_ne_zero 4 a)).2;rw[l,show (g*z+h*b)^4=(g*z)^4+(h*b)^4 from add_pow_char_pow _ _ 2 2,mul_pow,mul_pow];linear_combination -z^4*e-b^4*j+(M*b^4*z^4-g^4*z^4-h^4*b^4)*CharTwo.two_eq_zero (R:=G)
 have q:=triangle (mul_ne_zero yn (pow_ne_zero 4 k)) (mul_ne_zero m (pow_ne_zero 4 c))
   (div_ne_zero (pow_ne_zero 4 i) (pow_ne_zero 4 a)) n x
 rw[ord_mul x yn (pow_ne_zero 4 k),ord_mul x m (pow_ne_zero 4 c),
    ord_div x (pow_ne_zero 4 i) (pow_ne_zero 4 a),
    ord_pow x k,ord_pow x c,ord_pow x i,ord_pow x a,go] at q
 unfold Tri at *;omega
def uoL (o l g h y z R T P d U:ℤ):Prop:=
 Tri (2*(z+R)) (2*(h+T)) (2*U) /\
 Tri (-l-o+2*z-2*y) (2*T+P-d-2*y) (2*U) /\
 Tri (-l-o+2*h-2*g) (2*R+P-d-2*g) (2*U) /\
 Tri (P-d) (2*(g+z)) (2*(h+y))
private lemma uAm4 {u v w:G}(x:L)(un:u≠0)(a:v≠0)(b:w≠0)(e:u+v=w)(r s t q:ℤ)(ur:r+q=2*ord x u)(d:s+q=2*ord x v)(f:t+q=2*ord x w):
  Tri r s t:=by
 have c:=triangle un a b e x;unfold Tri at *;omega
private lemma uCRT (x:L) {R T g h y z C P V W:G} {d o l:ℤ}(i:R≠0)(j:T≠0)(f:g≠0)(a:h≠0)(yn:y≠0)(b:z≠0)(c:C≠0)(k:V≠0)(e:W≠0)(p:V=y*R+g*T)(n:W=z*R+h*T)(m:g*z+h*y=C)(s:ord x P=d+2*ord x C)(t: -l=o+2*ord x V):
 uoL o l (ord x g) (ord x h) (ord x y) (ord x z) (ord x R) (ord x T) (ord x P) d (ord x W):=by
 have q:z*V+C*T=y*W:=by
  rw[p,n,<-m];linear_combination (g*z*T)*CharTwo.two_eq_zero (R:=G)
 have r:h*V+C*R=g*W:=by
  rw[p,n,<-m];linear_combination (h*y*R)*CharTwo.two_eq_zero (R:=G)
 refine ⟨?_,?_,?_,?_⟩
 .apply uAm4 x (mul_ne_zero b i) (mul_ne_zero a j) e n.symm _ _ _ 0
  .rw[ord_mul x b i,add_zero]
  .rw[ord_mul x a j,add_zero]
  .rw[add_zero]
 .apply uAm4 x (mul_ne_zero b k) (mul_ne_zero c j) (mul_ne_zero yn e) q _ _ _ (2*ord x y)
  .rw[ord_mul x b k];omega
  .rw[ord_mul x c j];omega
  .rw[ord_mul x yn e];omega
 .apply uAm4 x (mul_ne_zero a k) (mul_ne_zero c i) (mul_ne_zero f e) r _ _ _ (2*ord x g)
  .rw[ord_mul x a k];omega
  .rw[ord_mul x c i];omega
  .rw[ord_mul x f e];omega
 .have u:=triangle (mul_ne_zero f b) (mul_ne_zero a yn) c m x
  rw[ord_mul x f b,ord_mul x a yn] at u;unfold Tri at *;omega
private lemma nz₂ (p:K[X])(a:p≠0):planeMap p≠0:=
 fun z=> a ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
private lemma cop {D:ubN} {s:ubh D}
 {p q:K[X]} {R T:E}(A:NativeAlphaData s p q R T):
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
private lemma uAHd (x:L)(p q:K[X])(c:p≠0)(f:q≠0)(h:IsCoprime p q):ord x (ext (planeMap p))=0\/ord x (ext (planeMap q))=0:=by
 rw[ucj,ucj]
 by_contra! bad
 have b:=(Polynomial.map_ne_zero_iff (jK).injective).mpr c;have d:=(Polynomial.map_ne_zero_iff (jK).injective).mpr f;have pr:(p.map jK).eval x=0:=(rootMultiplicity_pos b).mp (by omega)
 have g:(q.map jK).eval x=0:=(rootMultiplicity_pos d).mp (by omega)
 obtain ⟨u,v,e⟩:=h;have a:=congrArg (fun z:K[X]=>(z.map jK).eval x) e
 simp only[Polynomial.map_mul,Polynomial.map_add,Polynomial.map_one,eval_add,
  eval_mul,eval_one,pr,g,mul_zero,add_zero] at a
 exact zero_ne_one a
lemma site74 {D:ubN} {s:ubh D}
  {p q:K[X]} {R T:E}(A:NativeAlphaData s p q R T)(B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)(p0:s.P0≠0)(bn:D.gj 1≠0)(t:q≠0)(r:K[X])(p2:p^2=(D.gj 2*D.gj 0).derivative)(g:q^2=(D.gj 2*D.gj 1).derivative)(o:r^2=(D.gj 1*D.gj 0).derivative)(Rn:R≠0)(Tn:T≠0)(Φn:A.secondPhi B≠0)(norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)(aa:A.secondG B≠0)(al:A.Q≠0)(cap:∀ i,D.k i<=3)(ab:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)(x:L) {c:Tag} {v l:G}(h:Pass A r c v l):
  ∃ e m π₀:ℤ,ord x (ext (planeMap Ndom))=e/\
    (e=1->ucY D x=0-> ord x (ext (planeMap (D.gj 2)))=1->
      ∀ j:ℤ,ord x (ext (planeMap (D.gj 1)))-e=4*j->2*j<m→m<=1)/\
    (e=1->ucY D x=0->∀ j:ℤ,ord x (ext A.layer.next)=2*j->
      m<=ord x (ext (planeMap (D.gj 2)))\/2*m<=ord x (ext (planeMap (D.gj 1)))-e)/\uoO (ord x (ext (planeMap (D.gj 2)))) e (ucY D x) m
     (ord x (ext A.layer.next)) (ord x (ext B.next)) (ord x (ext (planeMap (A.secondG B))))
     (ord x (ext (planeMap A.layer.den))) (ord x (ext (planeMap B.den))) /\
    ulQ e (ord x (ext (planeMap A.Y))) (ord x (ext (planeMap (alphaY (C A.eta) B.num B.den))))
     (ord x (ext (planeMap A.G))) (ord x (ext (planeMap (A.secondG B))))
     (ord x (ext (planeMap A.layer.den))) (ord x (ext (planeMap B.den))) (ord x (ext A.P)) (ord x (ext B.next)) (A.P≠0) /\
    (A.P≠0 -> uoL (ord x (ext A.layer.next)) (-ord x (ext (ud5 s q r)))
     (ord x (ext (planeMap A.G))) (ord x (ext (planeMap (A.secondG B))))
     (ord x (ext (planeMap A.layer.den))) (ord x (ext (planeMap B.den)))
     (ord x (ext R)) (ord x (ext T)) (ord x (ext A.P)) (ord x (ext B.next)) (ord x (ext (A.secondPhi B)))) /\
    Cell c (ord x (ext A.layer.next)) (ord x (ext (planeMap A.G)))
    (ord x (ext (planeMap (D.gj 2)))) (ord x (ext (planeMap (D.gj 1)))-e)
    (ord x (ext (planeMap A.Y))) m
    (ord x (ext (udG p q r))-4*udQ D x)
    (ord x (ext A.Q)) (-ord x (ext (ud5 s q r)))
    (ord x (ext R)) (ord x (ext T)) (ord x (ext (planeMap q)))
    (ord x (ext (planeMap (A.secondG B)))) (ord x (ext (planeMap (alphaY (C A.eta) B.num B.den))))
    (ord x (ext B.next)) (max 0 (-ord x (ext (A.secondPhi B)))) π₀
    (ord x (ext (planeMap B.den))) (ucY D x) e (uem D x)
    (udQ D x) (ord x (ext (planeMap A.layer.den))) (ord x (ext A.P)) (ord x v) (ord x l):=by
 obtain ⟨e,m,piBound,data,sharp,right41,sharper,me,pay,node,pole66,pair72,pol74,boost⟩:=uCZd A B p0 bn t r p2 g o
  Rn Tn Φn norm aa al cap ab x
 have y:=(_root_.map_ne_zero ext).mpr (A.phi_ne r p0 p2 g o norm);have ueq:=congrArg ext (A.shifted_eq r p2 g o norm);rw[map_mul,map_pow] at ueq;have uord:=congrArg (ord x) ueq;rw[ord_mul x ((_root_.map_ne_zero ext).mpr A.layer.next_ne) (pow_ne_zero 2 y),ord_pow x y] at uord;have bs:=u0v D x;have ae:=data.second_factor;have ah:=data.second_source;have g0:0<=ord x (ext (planeMap A.G)):=by rw[ucj];positivity
 have ao:(-ord x (ext (ud5 s q r)))%2 =
   ord x (ext (planeMap (alphaY (C A.eta) B.num B.den))):=by
  clear*-ae ah uord;omega
 have Gn:ext (planeMap A.G)≠0:=(_root_.map_ne_zero ext).mpr (nz₂ _
  (fun z=>t ((IsFractionRing.injective K[X] E) (by
   have h:planeMap q=A.layer.next*(planeMap A.G)^2:=A.layer.wronskian;rw[h,z,map_zero,zero_pow (by decide:(2:ℕ)≠0),mul_zero]))))
 have h0:0<=udQ D x:=by unfold udQ;split<;>decide
 have te:ord x (ext T)+(ord x (ext (udG p q r))-4*udQ D x)+
   3*ucY D x>=0:=by
  have d:=u7t s p0 bn p q r t p2 g o R T Tn norm cap x
  change max 0 (-ord x (ext T))+4*udQ D x <=
   ord x (ext (udG p q r))+3*ucY D x at d
  clear*-d;omega
 have g1:0<=ord x (ext (planeMap (A.secondG B))):=by rw[ucj];positivity
 have h1:udQ D x+ucY D x<=1:=by
  unfold ucY
  split
  .rename_i d
   obtain ⟨j,hj,hx⟩:=Finset.mem_map.mp d;have l:=(Finset.mem_filter.mp hj).2;rw[upg D j x hx.symm,if_neg (by omega)]
   decide
  .unfold udQ;split<;>decide
 have he:udQ D x<=e:=by
  rw[<-me]
  by_cases n:∃ j:I,x=jK (BinaryIRSProfile.domain j)
  .rw[ulo x n]
   unfold udQ;split<;>decide
  rw[usX x n,u6F D x n]
 refine ⟨e,m,piBound,me,pole66,pair72,pol74,?_,?_,⟨data,bs,g0,g1,node,ao,le_max_left _ _,boost,h0,h1,he,
  te,right41,uAVx A t r p2 g o Rn x,sharp,sharper,
  by rw[ucj];positivity,
  uAHd x _ _ (fun z=>Gn (by rw[z,map_zero,map_zero])) A.layer.den_ne (cop A),?_,?_,?_⟩⟩
 .have Mn:Ndom≠0:=fun z=> by
   have h:=udu;rw[z,natDegree_zero] at h;omega
  have mn:=(_root_.map_ne_zero ext).mpr (nz₂ _ Mn);have b:=(_root_.map_ne_zero ext).mpr (nz₂ _ (C_ne_zero.mpr A.gamma_ne));have Yn:ext (planeMap A.Y)≠0:=(_root_.map_ne_zero ext).mpr (nz₂ _ (uic A.layer.coprime).ne_zero);have Fn:ext (planeMap (alphaY (C A.eta) B.num B.den))≠0:=(_root_.map_ne_zero ext).mpr (nz₂ _ (uic B.coprime).ne_zero);have Bn:=(_root_.map_ne_zero ext).mpr (nz₂ _ A.layer.den_ne);have Zn:=(_root_.map_ne_zero ext).mpr (nz₂ _ B.den_ne);have aj:Ndom*A.layer.den^4=(C A.gamma)^4*A.Y+A.G^4:=A.layer.locator;have ak:Ndom*B.den^4=(C A.gamma)^4*alphaY (C A.eta) B.num B.den+(A.secondG B)^4:=B.locator;have u:=congrArg ext (congrArg planeMap aj);have w:=congrArg ext (congrArg planeMap ak);simp only[map_add,map_mul,map_pow] at u w;rw[<-me]
  refine ⟨uA3V x mn b Yn Bn Gn (uiZ x A.gamma) u,
    uA3V x mn b Fn Zn ((_root_.map_ne_zero ext).mpr (nz₂ _ aa)) (uiZ x A.gamma) w,?_⟩
  intro pn;have cross:=congrArg ext (A.cross_eq B);simp only[map_mul,map_pow] at cross
  have a:ext (planeMap (A.cross B))≠0:=by
   intro am;rw[am,zero_pow (by decide:(2:ℕ)≠0),mul_zero] at cross
   exact (_root_.map_ne_zero ext).mpr pn cross
  have lc:=congrArg ext (congrArg planeMap (A.uAEZ B));simp only[map_add,map_mul] at lc;refine uCTS x b Yn Fn Bn Zn (mul_ne_zero b a) (uiZ x A.gamma) u w lc ?_
  rw[cross,ord_mul x ((_root_.map_ne_zero ext).mpr B.next_ne) (pow_ne_zero _ a),ord_pow x a,
     ord_mul x b a,uiZ x A.gamma,zero_add]
  rfl
 .intro pn
  have cross:=congrArg ext (A.cross_eq B);simp only[map_mul,map_pow] at cross
  have a:ext (planeMap (A.cross B))≠0:=by
   intro w;rw[w,zero_pow (by decide:(2:ℕ)≠0),mul_zero] at cross
   exact (_root_.map_ne_zero ext).mpr pn cross
  have b:=(_root_.map_ne_zero ext).mpr (nz₂ _ (C_ne_zero.mpr A.gamma_ne));have lc:=congrArg ext (congrArg planeMap (A.uAEZ B));simp only[map_add,map_mul] at lc
  refine uCRT x ((_root_.map_ne_zero ext).mpr Rn) ((_root_.map_ne_zero ext).mpr Tn) Gn
    ((_root_.map_ne_zero ext).mpr (nz₂ _ aa))
    ((_root_.map_ne_zero ext).mpr (nz₂ _ A.layer.den_ne))
    ((_root_.map_ne_zero ext).mpr (nz₂ _ B.den_ne)) (mul_ne_zero b a)
    y ((_root_.map_ne_zero ext).mpr Φn) ?_ ?_ lc.symm ?_ ?_
  .simp only[NativeAlphaData.phi,map_add,map_mul]
  .simp only[NativeAlphaData.secondPhi,map_add,map_mul]
  .rw[cross,ord_mul x ((_root_.map_ne_zero ext).mpr B.next_ne) (pow_ne_zero _ a),ord_pow x a,
     ord_mul x b a,uiZ x A.gamma,zero_add]
   rfl
  .clear*-uord;omega
 .intro k
  have ai:=h.same.mp k;obtain ⟨u,un,hd,_,Gprop,Yprop,phiProp⟩:=A.u1t B ai;have uN:=(_root_.map_ne_zero ext).mpr (nz₂ _ (C_ne_zero.mpr un));have u0:ord x (ext (planeMap (C u)))=0:=uiZ x u;have Yn:ext (planeMap A.Y)≠0:=(_root_.map_ne_zero ext).mpr (nz₂ _ (uic A.layer.coprime).ne_zero)
  have an:ord x (ext (planeMap A.G))=ord x (ext (planeMap (A.secondG B))):=by
   rw[Gprop,map_mul,map_mul,ord_mul x uN Gn,u0,zero_add]
  have ap:ord x (ext (planeMap A.Y))=ord x (ext (planeMap (alphaY (C A.eta) B.num B.den))):=by
   rw[Yprop,map_mul,map_mul,map_pow,map_pow,ord_mul x (pow_ne_zero _ uN) Yn,ord_pow x uN,u0,mul_zero,zero_add]
  have ad:ord x (ext (A.secondPhi B))=ord x (ext A.phi):=by
   rw[phiProp,map_mul,ord_mul x uN y,u0,zero_add]
  have ag : -ord x (ext (ud5 s q r)) <=
    2*max 0 (-ord x (ext (A.secondPhi B)))-ord x (ext A.layer.next):=by clear*-uord ad;omega
  refine ⟨an,ap,ag,?_,by intro hp;clear*-ad uord hp;omega,?_⟩
  .intro i0 m0 a3 h1 z1
   have f:=data.factor;have so:=data.source;have wr:=data.wronskian;have pol:=data.polar_lower
   apply uAXp s p0 p q r t p2 g o R T Rn norm ab x a3 <;>
    clear*-g0 i0 m0 a3 h1 z1 ag f so wr pol<;>omega
  rw[hd,map_mul,map_mul,ord_mul x uN ((_root_.map_ne_zero ext).mpr (nz₂ _ A.layer.den_ne)),u0,zero_add]
 .intro k
  have Pn:A.P≠0:=fun z=>Bool.false_ne_true (k.symm.trans (h.same.mpr z))
  have cross:=A.cross_eq B
  have Wn:ext (planeMap (A.cross B))≠0:=by
   intro z;have af:=congrArg ext cross;simp only[map_mul,map_pow,z,zero_pow (by decide:(2:ℕ)≠0),mul_zero] at af
   exact (_root_.map_ne_zero ext).mpr Pn af
  have ac:ord x (ext A.P)=ord x (ext B.next)+2*ord x (ext (planeMap (A.cross B))):=by
   have h:=congrArg ext cross;simp only[map_mul,map_pow] at h;rw[h,ord_mul x ((_root_.map_ne_zero ext).mpr B.next_ne) (pow_ne_zero _ Wn),ord_pow x Wn]
   rfl
  have pos:0<=ord x (ext (planeMap (A.cross B))):=by rw[ucj];positivity
  have nn:=A.uAEa bn x Pn;have f0:=(A.u15 bn x).1;have pe:(ord x (ext A.P)+ord x (ext B.next))%2=0:=by clear*-ac;omega
  have ps:0<=ord x (ext A.P)+ord x (ext B.next):=by
   have d:0<=ucY D x/\ucY D x<=1:=by
    unfold ucY;split<;>omega
   clear*-ae f0 nn ah pe d;omega
  have pd:ord x (ext B.next)<=ord x (ext A.P):=by clear*-ac pos;omega
  exact ⟨pd,ps,pe,pay Pn⟩
 rw[sub_add_cancel];exact h.atSite x
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
