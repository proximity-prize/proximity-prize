import ProximityPrize.SubmissionBinaryLower.CpNative60
import ProximityPrize.SubmissionBinaryLower.NativeCompanionSite6432
local notation "OD" a:arg b:arg c:arg => (by clear * - a b c;omega)
local notation "OB" a:arg => (by clear * - a;omega)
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
local notation "∂" => Ou
attribute [local irreducible] LY
private theorem Jqf (a b c M γ R T q p V g y d f:G)
  (an:a≠0)
  (ab:a*b=M*(f^2*y))
  (A1h:M*d^4=γ^4*y+g^4)
  (wr:q=f*g^2)
  (norm:(a*V^4+b*V^2+c)/a=M^3*R^4+M^4*T^4)
  (line:q*V+p=M*a*(γ*R)^2):
  (γ^2*a*(V+M*T)^2+(M*f)*d^2*V)^2=γ^4*a*c+M*p^2:=by
 have h:=(div_eq_iff an).mp norm
 have sh:(V+M*T)^4=V^4+(M*T)^4:=add_pow_char_pow V (M*T) 2 2
 have pr:q^2*V^2+p^2=M^2*a^2*(γ*R)^4:=by
  have r:=congrArg (fun w:G=>w^2) line
  rw[add_pow_char _ _ 2,mul_pow,mul_pow,mul_pow,<-pow_mul] at r
  exact r
 have ax:(M*f)^2*d^4=γ^4*a*b+M*q^2:=by
  rw[mul_assoc (γ^4) a b,ab,wr]
  linear_combination M*f^2*A1h
 have out:γ^4*a^2*(V^4+(M*T)^4)+((M*f)^2*d^4)*V^2=
   γ^4*a*c+M*p^2:=by
  rw[ax]
  linear_combination γ^4*a*h+M*pr+(γ^4*a^2*M^4*T^4+γ^4*a^2*M^3*R^4-
   γ^4*a*c-M*p^2)*CharTwo.two_eq_zero (R:=G)
 rw[add_pow_char _ _ 2]
 calc
  _=γ^4*a^2*(V+M*T)^4+((M*f)^2*d^4)*V^2:=by ring
  _=_:=by rw[sh];exact out
theorem R9j (x:L) (a b c M γ R T q p V g y d f Q:G)
  (an:a≠0) (Mn:M≠0) (fn:f≠0) (dn:d≠0) (qn:Q≠0)
  (ab:a*b=M*(f^2*y))
  (A1h:M*d^4=γ^4*y+g^4)
  (wr:q=f*g^2)
  (norm:(a*V^4+b*V^2+c)/a=M^3*R^4+M^4*T^4)
  (line:q*V+p=M*a*(γ*R)^2)
  (dq:∂ (M*f)=Q^2)
  (a0:0<=ord x a) (m0:0<=ord x M) (g0:0<=ord x γ)
  (mf0:0<=ord x M+ord x f) (da:0<=ord x (∂ (a*V))) (vn:V≠0)
  (e i m:ℤ) (vo:ord x V=e-i-m) (me:ord x M=e)
  (site:(e=0/\i=0)\/(e=1/\i=0)\/(e=1/\i=1)) (mp:0<m)
  (po:p=0 \/(m+1)/2+(e-i)<=ord x p) (co:c=0 \/3*(e-i)<=ord x c):
   min (max 0 (ord x a+min ((ord x a+3*(e-i)+1)/2) ((m+1)/2+e-i+e) -1))
     (e+ord x f+2*ord x d)<=2*ord x Q+2*ord x d+ord x a+e-i-m:=by
 let root:=γ^2*a*(V+M*T)^2+(M*f)*d^2*V
 let aux:=M*f*d^2
 have eq:root^2=γ^4*a*c+M*p^2:=Jqf a b c M γ R T q p V g y d f an ab A1h wr norm line
 let lo:=min ((ord x a+3*(e-i)+1)/2) ((m+1)/2+e-i+e)
 have bound (rn:root≠0):lo<=ord x root:=by
  have x1:γ^4*a*c=0 \/ord x a+3*(e-i)<=ord x (γ^4*a*c):=by
   by_cases gn:γ=0
   .left;rw[gn,zero_pow (by decide:(4:ℕ)≠0),zero_mul,zero_mul]
   by_cases cn:c=0
   .left;rw[cn,mul_zero]
   right
   rw[Tp x (mul_ne_zero (pow_ne_zero _ gn) an) cn,Tp x (pow_ne_zero _ gn) an,Vj x gn]
   have h:=co.resolve_left cn
   clear * - g0 h
   omega
  have x2:M*p^2=0 \/e+2*((m+1)/2+(e-i))<=ord x (M*p^2):=by
   by_cases pn:p=0
   .left;rw[pn,zero_pow (by decide:(2:ℕ)≠0),mul_zero]
   right
   rw[Tp x Mn (pow_ne_zero _ pn),Vj x pn,me]
   have h:=po.resolve_left pn
   clear * - h
   omega
  have Kj:γ^4*a*c+M*p^2≠0:=by rw[<-eq];exact pow_ne_zero _ rn
  have u:=uhn x Kj x1 x2
  rw[<-eq,Vj x rn] at u
  unfold lo
  clear * - u site
  omega
 have du:∂ aux=Q^2*d^2:=by
  dsimp only[aux]
  rw[ugO,uhJ,mul_zero,add_zero,dq]
 have ItS:a*root=(γ*a*(V+M*T))^2+aux*(a*V):=by
  dsimp only[root,aux]
  ring
 have id:Q^2*d^2*(a*V)=∂ (a*root)+aux*∂ (a*V):=by
  rw[ItS,ufR,uhJ,zero_add,ugO,
   du,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have first:∂ (a*root)=0 \/max 0 (ord x a+lo-1)<=ord x (∂ (a*root)):=by
  by_cases rn:root=0
  .left;rw[rn,mul_zero,umm]
  by_cases zn:∂ (a*root)=0
  .exact .inl zn
  have t:=ugV x (mul_ne_zero an rn) zn
  rw[Tp x an rn] at t
  have h:=bound rn
  have l0:0<=lo:=by unfold lo;clear * - site mp a0;omega
  right
  clear * - h l0 t a0
  omega
 have snd:aux*∂ (a*V)=0 \/e+ord x f+2*ord x d<=ord x (aux*∂ (a*V)):=by
  by_cases h:∂ (a*V)=0
  .left;rw[h,mul_zero]
  right
  have un:aux≠0:=mul_ne_zero (mul_ne_zero Mn fn) (pow_ne_zero _ dn)
  rw[Tp x un h]
  dsimp only[aux]
  rw[Tp _ (mul_ne_zero Mn fn) (pow_ne_zero _ dn),Tp _ Mn fn,Vj _ dn,me]
  clear * - da
  omega
 have K5:∂ (a*root)+aux*∂ (a*V)≠0:=by
  rw[<-id]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ qn) (pow_ne_zero _ dn)) (mul_ne_zero an vn)
 have h:=uhn x K5 first snd
 rw[<-id,Tp _ (mul_ne_zero (pow_ne_zero _ qn) (pow_ne_zero _ dn)) (mul_ne_zero an vn),
  Tp _ (pow_ne_zero _ qn) (pow_ne_zero _ dn),Vj _ qn,Vj _ dn,Tp _ an vn,vo] at h
 change min (max 0 (ord x a+lo-1)) _<=_
 clear * - h
 omega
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
attribute [local irreducible] LY
private theorem nz (p:K[X]) (pn:p≠0):KT p≠0:=
 fun z=>pn ((IsFractionRing.injective K[X] E) (by simpa [KT] using z))
private theorem Mn:LY≠0:=fun z=>by
 have h:=udu
 rw[z,natDegree_zero] at h
 omega
private theorem u41 (x:L) (γ:K) (γn:γ≠0) (d source BSN:K[X])
  (sep:source.Separable) (Gn:BSN≠0)
  (loc:LY*d^4=(C γ)^4*source+BSN^4) (node:ord x (ext (KT LY))=1):
  ord x (ext (KT source))=(if 0<ord x (ext (KT BSN)) then 1 else 0):=by
 let μ:=jK γ
 let yy:=(source.map jK).eval x
 let gg:=(BSN.map jK).eval x
 have μn:μ≠0:=(_root_.map_ne_zero jK).mpr γn
 have Mp:(LY.map jK).rootMultiplicity x=1:=by
  rw[ucj] at node
  exact_mod_cast node
 have CXL:(LY.map jK).eval x=0:=
  (rootMultiplicity_pos ((Polynomial.map_ne_zero_iff (jK).injective).mpr Mn)).mp (by omega)
 have h:=congrArg (fun p:K[X]=>(p.map jK).eval x) loc
 simp only[Polynomial.map_mul,Polynomial.map_add,Polynomial.map_pow,Polynomial.map_C,
  eval_mul,eval_add,eval_pow,eval_C,CXL,zero_mul] at h
 change 0=μ^4*yy+gg^4 at h
 have Yhi:=rootMultiplicity_le_one_of_separable (sep.map (f:=jK)) x
 have YN:=(sep.map (f:=jK)).ne_zero
 have GgX:=(Polynomial.map_ne_zero_iff (jK).injective).mpr Gn
 rw[ucj,ucj]
 by_cases z:gg=0
 .have yp:yy=0:=(mul_eq_zero.mp (by simpa only [z,zero_pow (by decide:(4:ℕ)≠0),add_zero] using h.symm)).resolve_left
   (pow_ne_zero _ μn)
  have M9f:=(rootMultiplicity_pos YN).mpr yp
  have Gpk:=(rootMultiplicity_pos GgX).mpr z
  rw[if_pos (by exact_mod_cast Gpk)]
  omega
 .have yp:yy≠0:=fun e=>pow_ne_zero 4 z (by rw[e,mul_zero,zero_add] at h;exact h.symm)
  rw[rootMultiplicity_eq_zero yp,rootMultiplicity_eq_zero z,Nat.cast_zero,if_neg (by decide)]
private theorem u8r {D:Mt} (s:Ra D) (y:K):
  let v:=iV s+KT (C y)
  (D.f1.map KT).eval (iV s)=KT (D.gj 2)*v^4+
   KT (D.gj 1)*v^2+KT (D.f1.eval (C y)):=by
 rw[(unF s).1,uuk]
 simp only[Uu,eval_add,eval_mul,eval_pow,eval_X,eval_C,map_add,map_mul,map_pow]
 exact (u5G _ _ _ _ _).symm
private theorem JrE (x:L) {a b c V H M R T:G} {m j:ℤ}
  (an:a≠0) (bn:b≠0) (Mn:M≠0) (Rn:R≠0) (Vn:V≠0)
  (nm:H/a=M^3*R^4+M^4*T^4) (line:H=a*V^4+b*V^2+c)
  (oa:ord x a=1) (ob:ord x b=1+4*j) (om:ord x M=1)
  (ov:ord x V=1-m) (oc:c=0\/3<=ord x c) (hm:2*j<m) (ev:(2-m)%2=0):False:=by
 have low:ord x (b*V^2)=1+4*j+2*(1-m):=by
  rw[Tp x bn (pow_ne_zero _ Vn),Vj x Vn,ob,ov]<;>
  rfl
 have left:ord x (b*V^2+c)=1+4*j+2*(1-m):=by
  by_cases cn:c=0
  .rw[cn,add_zero,low]
  have high:=oc.resolve_left cn
  exact (uiJ x (mul_ne_zero bn (pow_ne_zero _ Vn)) cn
   (OD high low hm)).2.trans low
 have eq:b*V^2+c=a*(M^3*R^4)+a*(M*T+V)^4:=by
  have hh:H=(M^3*R^4+M^4*T^4)*a:=(div_eq_iff an).mp nm
  calc
   b*V^2+c=H+a*V^4:=by
    rw[line,add_assoc (a*V^4) (b*V^2) c,add_comm (a*V^4) (b*V^2+c),add_assoc,CharTwo.add_self_eq_zero,add_zero]
   _=_:=by
    rw[hh,show (M*T+V)^4=(M*T)^4+V^4 from add_pow_char_pow _ _ 2 2,mul_pow]
    ring
 rw[eq] at left
 have fn:=mul_ne_zero an (mul_ne_zero (pow_ne_zero 3 Mn) (pow_ne_zero 4 Rn))
 have first:ord x (a*(M^3*R^4))=4+4*ord x R:=by
  rw[Tp x an (mul_ne_zero (pow_ne_zero _ Mn) (pow_ne_zero _ Rn)),
   Tp x (pow_ne_zero _ Mn) (pow_ne_zero _ Rn),Vj x Mn,Vj x Rn,oa,om]
  norm_num<;>ring
 by_cases zero:M*T+V=0
 .rw[zero,zero_pow (by decide:(4:ℕ)≠0),mul_zero,add_zero,first] at left
  clear * - left ev;omega
 have sn:=mul_ne_zero an (pow_ne_zero 4 zero)
 have second:ord x (a*(M*T+V)^4)=1+4*ord x (M*T+V):=by
  rw[Tp x an (pow_ne_zero _ zero),Vj x zero,oa]<;>
  rfl
 obtain lt|ge:=lt_or_ge (ord x (a*(M^3*R^4))) (ord x (a*(M*T+V)^4))
 .rw[(uiJ x fn sn lt).2,first] at left
  clear * - left ev;omega
 have lt:ord x (a*(M*T+V)^4)<ord x (a*(M^3*R^4)):=by
  exact OD ge first second
 rw[add_comm (a*(M^3*R^4)),(uiJ x sn fn lt).2,second] at left
 clear * - left ev;omega
private theorem JqF (x:L) {a b c V H M R T:G} {m j α h:ℤ}
  (an:a≠0) (bn:b≠0) (Mn:M≠0) (Rn:R≠0) (Vn:V≠0)
  (nm:H/a=M^3*R^4+M^4*T^4) (line:H=a*V^4+b*V^2+c)
  (oa:ord x a=α) (ob:ord x b=1+h) (om:ord x M=1)
  (ov:ord x V=1-m) (oc:c=0\/3<=ord x c) (hm:h<2*m)
  (ev:(α+1-m)%2=0) (pair:α+h=4*j\/α+h=4*j+1):False:=by
 have low:ord x (b*V^2)=1+h+2*(1-m):=by
  rw[Tp x bn (pow_ne_zero _ Vn),Vj x Vn,ob,ov]<;>
  rfl
 have left:ord x (b*V^2+c)=1+h+2*(1-m):=by
  by_cases cn:c=0
  .rw[cn,add_zero,low]
  have high:=oc.resolve_left cn
  exact (uiJ x (mul_ne_zero bn (pow_ne_zero _ Vn)) cn
   (OD high low hm)).2.trans low
 have eq:b*V^2+c=a*(M^3*R^4)+a*(M*T+V)^4:=by
  have hh:H=(M^3*R^4+M^4*T^4)*a:=(div_eq_iff an).mp nm
  calc
   b*V^2+c=H+a*V^4:=by
    rw[line,add_assoc (a*V^4) (b*V^2) c,add_comm (a*V^4) (b*V^2+c),add_assoc,CharTwo.add_self_eq_zero,add_zero]
   _=_:=by
    rw[hh,show (M*T+V)^4=(M*T)^4+V^4 from add_pow_char_pow _ _ 2 2,mul_pow]
    ring
 rw[eq] at left
 have fn:=mul_ne_zero an (mul_ne_zero (pow_ne_zero 3 Mn) (pow_ne_zero 4 Rn))
 have first:ord x (a*(M^3*R^4))=α+3+4*ord x R:=by
  rw[Tp x an (mul_ne_zero (pow_ne_zero _ Mn) (pow_ne_zero _ Rn)),
   Tp x (pow_ne_zero _ Mn) (pow_ne_zero _ Rn),Vj x Mn,Vj x Rn,oa,om]
  norm_num<;>ring
 by_cases zero:M*T+V=0
 .rw[zero,zero_pow (by decide:(4:ℕ)≠0),mul_zero,add_zero,first] at left
  exact OD left ev pair
 have sn:=mul_ne_zero an (pow_ne_zero 4 zero)
 have second:ord x (a*(M*T+V)^4)=α+4*ord x (M*T+V):=by
  rw[Tp x an (pow_ne_zero _ zero),Vj x zero,oa]<;>
  rfl
 obtain lt|ge:=lt_or_ge (ord x (a*(M^3*R^4))) (ord x (a*(M*T+V)^4))
 .rw[(uiJ x fn sn lt).2,first] at left
  exact OD left ev pair
 have lt:ord x (a*(M*T+V)^4)<ord x (a*(M^3*R^4)):=by
  exact OD ge first second
 rw[add_comm (a*(M^3*R^4)),(uiJ x sn fn lt).2,second] at left
 exact OD left ev pair
def uoO (a e i m o d KI yy zd:ℤ):Prop:=
 -i<=d+2*zd/\ 0<=e+o+2*yy/\
 (0<m->min (max 0 (a+min ((a+3*(e-i)+1)/2) ((m+1)/2+e-i+e)-1)) (e+o+2*yy)<=
   2*(d+2*KI)+2*yy+a+e-i-m)
theorem SSB {D:Mt} {s:Ra D}
  {p q:K[X]} {R T:E} (A:Ym s p q R T)
  (B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q)
  (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0) (r:K[X])
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (Rn:R≠0) (Tn:T≠0) (Φn:A.Akq B≠0)
  (norm:(D.f1.map KT).eval (iV s)/KT (D.gj 2)=
   (KT LY)^3*R^4+(KT LY)^4*T^4)
  (Gnz:A.WT B≠0) (Qnz:A.Q≠0)
  (Kw:∀ i,D.k i<=3)
  (ADn:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) (x:L):
  ∃ (e m A2Q:ℤ),
   let a:=ord x (ext (KT (D.gj 2)))
   let h:=ord x (ext (KT (D.gj 1)))-e
   let g:=ord x (ext (KT A.G))
   let KI:=ord x (ext (KT (A.WT B)))
   let z:=ord x (ext (KT (ACN (C A.eta) B.num B.den)))
   let y:=ord x (ext (KT A.Y))
   let i:=oM D x
   let θ:=ord x (ext (KT q))
   let ρ:=ord x (ext R)
   let k:=ord x (ext (udG p q r))-4*udQ D x
   let Qw:=max 0 (-ord x (ext (A.Akq B)))
   BL7 (ord x (ext A.Ow.next)) g a h y m k (ord x (ext A.Q))
    (-ord x (ext (ud5 s q r))) ρ (ord x (ext T)) θ KI z
    (ord x (ext B.next)) Qw A2Q (ord x (ext (KT B.den))) i e/\
   ord x (ext A.Ow.next)+g-a-ρ-(max 0 (θ-(m+1)/2-a-e+i)+1)/2<=ord x (ext A.Q)/\
   (-A2Q-1+e<=4*ρ)/\
   (0<g→m+i-e<=a+2*ord x (ext A.Q))/\
   ord x (ext (KT LY))=e/\
   (A.P≠0→g-i-ρ-(max 0 (θ-(m+1)/2-h-i)+1)/2<=ord x (ext A.P))/\
   (e=1->y=(if 0<g then 1 else 0)/\z=(if 0<KI then 1 else 0))/\
   (e=1→i=0→a=1->∀ j:ℤ,h=4*j->2*j<m→m<=1)/\
   (e=1→i=0->∀ j:ℤ,ord x (ext A.Ow.next)=2*j→m<=a\/2*m<=h)/\
   uoO a e i m (ord x (ext A.Ow.next)) (ord x (ext B.next)) KI
     (ord x (ext (KT A.Ow.den))) (ord x (ext (KT B.den)))/\
   (uem D x=1->(a=0\/0<m)→m+1<=k+2*i):=by
 let a:=ext (KT (D.gj 2))
 let b:=ext (KT (D.gj 1))
 let AL8:=ext (KT q)
 let M:=ext (KT LY)
 let H:=ext ((D.f1.map KT).eval (iV s))
 let g:=ext (KT A.G)
 let BbK:=ext (KT (A.WT B))
 let yf:=ext (KT A.Y)
 let ARw:=ext (KT (ACN (C A.eta) B.num B.den))
 let f₁:=ext A.Ow.next
 let f₂:=ext B.next
 let α:=ord x a
 let i:=oM D x
 let c:=udQ D x
 let γ:=ext (KT (C A.gamma))
 let AIv:=ext R
 let tP:=ext T
 let W:=AIv^4+M*tP^4
 let zd:=ext (KT B.den)
 let Φ:=ext (A.Akq B)
 have aN:a≠0:=(_root_.map_ne_zero ext).mpr (nz _ D.ucc)
 have bN:b≠0:=(_root_.map_ne_zero ext).mpr (nz _ bn)
 have MN:M≠0:=(_root_.map_ne_zero ext).mpr (nz _ Mn)
 have CXD:AL8≠0:=(_root_.map_ne_zero ext).mpr (nz _ qn)
 have fN:f₁≠0:=(_root_.map_ne_zero ext).mpr A.Ow.next_ne
 have DQO:f₂≠0:=(_root_.map_ne_zero ext).mpr B.next_ne
 have γN:γ≠0:=(_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr A.AoP))
 have γ0:ord x γ=0:=uiZ x _
 have Rne:AIv≠0:=(_root_.map_ne_zero ext).mpr Rn
 have Tne:tP≠0:=(_root_.map_ne_zero ext).mpr Tn
 have JuJ:Φ≠0:=(_root_.map_ne_zero ext).mpr Φn
 have zdN:zd≠0:=(_root_.map_ne_zero ext).mpr (nz _ B.ASI)
 have Etq:=Gnz
 have EIV:BbK≠0:=(_root_.map_ne_zero ext).mpr (nz _ Etq)
 have Qn:ext A.Q≠0:=(_root_.map_ne_zero ext).mpr Qnz
 have yp:A.Y.Separable:=uic A.Ow.coprime
 have y1p:(ACN (C A.eta) B.num B.den).Separable:=uic B.coprime
 have yn:yf≠0:=(_root_.map_ne_zero ext).mpr (nz _ yp.ne_zero)
 have y1n:ARw≠0:=(_root_.map_ne_zero ext).mpr (nz _ y1p.ne_zero)
 have qR:AL8=f₁*g^2:=by
  have h:KT q=A.Ow.next*(KT A.G)^2:=A.Ow.tX
  simpa only [AL8,f₁,g,map_mul,map_pow] using congrArg ext h
 have gn:g≠0:=fun z=>CXD (by rw[qR,z,zero_pow (by decide:(2:ℕ)≠0),mul_zero])
 have CE7:=congrArg (ord x) qR
 rw[Tp x fN (pow_ne_zero _ gn),Vj x gn] at CE7
 change ord x AL8=ord x f₁+2*ord x g at CE7
 have GeU:ext A.Q=f₂*BbK^2:=by
  have h:A.Q=B.next*(KT (A.WT B))^2:=B.tX
  simpa only [f₂,BbK,map_mul,map_pow] using congrArg ext h
 have D1W:=congrArg (ord x) GeU
 rw[Tp x DQO (pow_ne_zero _ EIV),Vj x EIV] at D1W
 change ord x (ext A.Q)=ord x f₂+2*ord x BbK at D1W
 have FJ5:f₁=f₂^2*ARw:=by
  have h:=B.factor
  simpa only [f₁,f₂,ARw,map_mul,map_pow] using congrArg ext h
 have Cxk:=congrArg (ord x) FJ5
 rw[Tp x (pow_ne_zero _ DQO) y1n,Vj x DQO] at Cxk
 change ord x f₁=2*ord x f₂+ord x ARw at Cxk
 have ab:a*b=M*(f₁^2*yf):=by
  have aa:KT (D.gj 2)*KT (D.gj 1)=KT LY*udN D:=by
   unfold udN
   rw[mul_comm (KT LY),div_mul_cancel₀ _ (nz _ Mn),map_mul]
  rw[A.Ow.factor] at aa
  have h:KT (D.gj 2)*KT (D.gj 1)=KT LY*(A.Ow.next^2*KT A.Y):=aa
  simpa only [a,b,M,f₁,yf,map_mul,map_pow] using congrArg ext h
 have abO:=congrArg (ord x) ab
 rw[Tp x aN bN,Tp x MN (mul_ne_zero (pow_ne_zero _ fN) yn),
  Tp x (pow_ne_zero _ fN) yn,Vj x fN] at abO
 change ord x a+ord x b=ord x M+(2*ord x f₁+ord x yf) at abO
 have md:Ou M=ext (KT (C (LY.coeff 1))):=by
  dsimp only[M]
  rw[uh8,ufU,ue4.1]
 have Md:Ou M≠0:=md.symm ▸
  (_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr ue4.2.1))
 have Md0:ord x (Ou M)=0:=by rw[md,uiZ]
 have CqP:H/a=M^3*AIv^4+M^4*tP^4:=by
  simpa only [H,a,M,AIv,tP,map_div₀,map_add,map_mul,map_pow] using congrArg ext norm
 have Izf:Φ=zd*AIv+BbK*tP:=by
  simp only[Φ,zd,AIv,BbK,tP,Ym.Akq,map_add,map_mul]
 have Inm:Φ^4+γ^4*ARw*tP^4=zd^4*W:=by
  have h:(A.Akq B)^4+(KT (C A.gamma))^4*KT (ACN (C A.eta) B.num B.den)*T^4=
    (KT B.den)^4*(R^4+KT LY*T^4):=Jit B.A1h R T
  simpa only [Φ,γ,ARw,tP,zd,W,AIv,M,map_add,map_mul,map_pow] using congrArg ext h
 have FVx:ord x (γ^4)=0:=by rw[Vj x γN,γ0,mul_zero]
 have z0 (p:K[X]):0<=ord x (ext (KT p)):=by rw[ucj];positivity
 have a0:0<=ord x a:=z0 _
 have bo (P:K[X]) (sep:P.Separable):
   ord x (ext (KT P))=0\/ord x (ext (KT P))=1:=by
  rw[ucj]
  have h:=rootMultiplicity_le_one_of_separable (sep.map (f:=jK)) x
  exact OB h
 obtain ⟨y,e,m,site,me,bh,m0,mθ,kC,uC,vO,pO,positive,aD,bD,cO⟩:=
  Jpf s p0 bn p q r qn p2 q2 r2 Kw ADn x
 let V:=ext (iV s+KT (C y))
 let P:=ext (KT (p+q*C y))
 let cY:=ext (KT (D.f1.eval (C y)))
 let h:=ord x b-e
 let A2Q:=max (α+3*i) (max (4*m+4*i-e) (2*m+α+2*i-h))
 have A3S:H=a*V^4+b*V^2+cY:=by
  simpa only [H,a,V,b,cY,map_add,map_mul,map_pow] using congrArg ext (u8r s y)
 obtain ⟨Wn,Wl,To⟩:=IAG (a:=a) (b:=b) (c:=cY) (V:=V) (H:=H)
  (M:=M) (R:=AIv) (T:=tP) x aN bN MN Tne Md Md0 CqP A3S e i m me vO cO
 have cb:=Ms1 (R:=AIv) (T:=tP) (W:=W) (d:=zd) (num:=BbK)
  (source:=ARw) (lam:=γ^4) (Φ:=Φ) x Rne Tne Wn zdN EIV y1n (pow_ne_zero 4 γN) JuJ
  Izf Inm FVx A2Q Wl
 obtain ⟨l₀,AVr,XY⟩:=A.shifted_odd_plane_equations qn y
 have line:AL8*V+P=M*a*(γ*AIv)^2:=by
  simpa only [AL8,V,P,M,a,γ,AIv,map_add,map_mul,map_pow] using congrArg ext l₀
 have pO':P=0\/(m+1)/2+(e-i)<=ord x P:=by simpa only [add_sub_assoc] using pO
 have polar:=Jiv (a:=a) (p:=P) (q:=AL8) (v:=V) (M:=M) (gamma:=γ) (R:=AIv)
  x aN CXD MN γN Rne γ0 line e i m me m0 (z0 q) vO pO' positive
 have sh:i<=e:=by
  change (e=0/\i=0)\/(e=1/\i=0)\/(e=1/\i=1) at site
  rcases site with h|h|h
  .rw[h.1,h.2]<;>decide
  .rw[h.1,h.2]<;>decide
  .rw[h.1,h.2]<;>decide
 have ad:ABB (a*V)=ABB (a*P/AL8)+γ*a*AIv/(f₁*g)*ext A.Q:=by
  have e:=congrArg ext XY
  simp only[map_mul,map_add,map_div₀,<-uts] at e
  rw[mul_div_assoc a P AL8]
  simpa only [a,V,P,AL8,γ,AIv,f₁,g,map_add,map_mul,map_div₀] using e
 have bd:ABB (b*V)=ABB (b*P/AL8)+γ*M*AIv/g*ext A.P:=by
  have e:=congrArg ext AVr
  simp only[map_mul,map_add,map_div₀,<-uts] at e
  rw[mul_div_assoc b P AL8]
  simpa only [b,V,P,AL8,γ,M,AIv,g,map_add,map_mul,map_div₀] using e
 have KX:=G1V x aN CXD gn γN fN Rne Qn γ0 ad e i m sh pO' aD
 have AJO:=G1V x aN CXD gn γN fN Rne Qn γ0 ad i i (m+2*(e-i))
   le_rfl (pO'.imp_right (by intro hp;clear * - hp;omega)) aD
 rw[show (m+2*(e-i)+1)/2=(m+1)/2+(e-i) by clear * - m e i; omega,
   show ord x AL8-((m+1)/2+(e-i))-ord x a=ord x AL8-(m+1)/2-ord x a-e+i by ring] at AJO
 have payB (Pn:A.P≠0):=
  IAF x bN CXD MN gn γN Rne ((_root_.map_ne_zero ext).mpr Pn) γ0 bd e i m me
   pO' bD
 have factor:α+h=2*ord x f₁+ord x yf:=by
  rw[me] at abO
  unfold α h
  linarith only[abO]
 change 2*((m+1)/2)-2*i+4*udQ D x<=ord x (ext (udG p q r)) at kC
 have ALS:0<m->α+e-i<m->(α+e-i-m)%2=0:=by
  intro pos low
  obtain ⟨vn,vo⟩:=positive pos
  change V≠0 at vn
  change ord x V=e-i-m at vo
  change Ou (a*V)=0\/0<=ord x (Ou (a*V)) at aD
  have eq:ord x (a*V)=α+e-i-m:=by rw[Tp x aN vn,vo];unfold α;ring
  by_contra KG
  have odd:(α+e-i-m)%2=1:=OB KG
  have v:=uq2 x (mul_ne_zero aN vn) (by rw[eq];exact odd)
  rcases aD with h|h
  .exact v.1 h
  .rw[v.2,eq] at h
   clear * - low h
   omega
 have Bjx:e=1→i=0->α=1->∀ j:ℤ,h=4*j->2*j<m→m<=1:=by
  intro en iz ao j ho jm
  by_contra! ZU
  have hn:ord x b=1+4*j:=by unfold h at ho;clear * - en ho;omega
  obtain ⟨vn,vo⟩:=positive (OB ZU)
  change V≠0 at vn
  change ord x V=e-i-m at vo
  have even:(2-m)%2=0:=by
   by_cases mx:m=2
   .rw[mx];decide
   have hh:=ALS (OB ZU) (by clear * - en iz ao mx ZU;omega)
   clear * - en iz ao hh;omega
  refine JrE x (m:=m) (j:=j) aN bN MN Rne vn CqP A3S ao hn
   (me.trans en) (OD en iz vo) ?_ jm even
  rcases cO with cz|cg
  .exact .inl cz
  .right
   change 3*(e-i)<=ord x cY at cg
   exact OD en iz cg
 have FH9:e=1→i=0->∀ j:ℤ,ord x f₁=2*j→m<=α\/2*m<=h:=by
  intro en iz j oj
  by_contra! KG
  have pos:0<m:=by change 0<=α at a0;clear * - KG a0;omega
  obtain ⟨vn,vo⟩:=positive pos
  change V≠0 at vn
  change ord x V=e-i-m at vo
  have hn:ord x b=1+h:=by unfold h;clear * - en;omega
  have even:(α+1-m)%2=0:=by
   by_cases stop:α+1=m
   .rw[stop,sub_self];decide
   have pa:=ALS pos (by clear * - en iz KG stop;omega)
   exact OD en iz pa
  have pair:α+h=4*j\/α+h=4*j+1:=by
   have bo2:ord x yf=0\/ord x yf=1:=bo _ yp
   exact OD factor oj bo2
  refine JqF x (m:=m) (j:=j) (α:=α) (h:=h) aN bN MN Rne vn CqP A3S rfl hn
   (me.trans en) (OD en iz vo) ?_ KG.2 even pair
  rcases cO with cz|cg
  .exact .inl cz
  .right
   change 3*(e-i)<=ord x cY at cg
   exact OD en iz cg
 have D1X:=M4V x M AIv tP MN Rne Tne e A2Q me
  (OB site) Wn Wl To
 have Fnd:0<ord x g→m+i-e<=α+2*ord x (ext A.Q):=by
  intro gp
  let d:=ext (KT A.Ow.den)
  have dn:d≠0:=(_root_.map_ne_zero ext).mpr (nz _ A.Ow.ASI)
  have loc:M*d^4=γ^4*yf+g^4:=by
   have l:LY*A.Ow.den^4=(C A.gamma)^4*A.Y+A.G^4:=A.Ow.A1h
   simpa only [M,d,γ,yf,g,map_mul,map_add,map_pow] using congrArg (fun w=>ext (KT w)) l
  have d0:=z0 A.Ow.den
  have Bk7:=z0 LY
  have unit:ord x d=0:=M2L x M γ yf d g MN γN yn dn gn loc Bk7 γ0 d0 (bo _ yp) gp
  have dq:Ou (M*f₁)=(ext A.Q)^2:=by
   dsimp only[M,f₁,Ym.Q]
   rw[<-map_mul,uh8,<-map_pow]
   rfl
  have mf0:0<=ord x M+ord x f₁:=by
   have hy:ord x yf=0\/ord x yf=1:=bo _ yp
   have hb:0<=ord x b:=z0 _
   have hm:0<=ord x M:=Bk7
   change 0<=ord x a at a0
   clear * - abO hy hb hm a0
   omega
  by_cases mp:0<m
  .obtain ⟨vn,vo⟩:=positive mp
   change V≠0 at vn
   change ord x V=e-i-m at vo
   have da:0<=ord x (Ou (a*V)):=by
    rcases aD with h|h
    .change Ou (a*V)=0 at h
     rw[h,uli]
    exact h
   rw[A3S] at CqP
   have h:=M2M x a b cY M γ AIv tP AL8 P V g yf d f₁ (ext A.Q)
    aN MN fN dn Qn ab loc qR CqP line dq a0 Bk7 γ0.ge (z0 _) (z0 _) d0 mf0 da vn
   rw[unit,vo] at h
   unfold α
   clear * - h
   omega
  .have hq:0<=2*ord x (ext A.Q):=by
    have h:0<=ord x (Ou (M*f₁)):=by
     by_cases h:Ou (M*f₁)=0
     .rw[h,uli]
     have low:=ugV x (mul_ne_zero MN fN) h
     rw[Tp _ MN fN] at low
     clear * - low mf0
     omega
    rw[dq,Vj _ Qn] at h
    exact h
   clear * - mp sh a0 hq
   omega
 refine ⟨e,m,A2Q,⟨site,ALS,a0,bh,factor,CE7,m0,mθ,?_,uC,bo _ yp,bo _ y1p,z0 _,Cxk,D1W,
  polar.2,polar.1,KX,rfl,To,cb⟩,AJO,D1X,Fnd,me,payB,?_,Bjx,FH9,?_,?_⟩
 .linarith only[kC]
 .intro en
  have order:ord x M=1:=me.trans en
  have GYs:LY*A.Ow.den^4=(C A.gamma)^4*A.Y+A.G^4:=A.Ow.A1h
  have GYt:LY*B.den^4=(C A.gamma)^4*ACN (C A.eta) B.num B.den+(A.WT B)^4:=B.A1h
  exact ⟨u41 x A.gamma A.AoP A.Ow.den A.Y A.G yp
   (fun z=>gn (by dsimp only[g];rw[z,map_zero,map_zero])) GYs order,
   u41 x A.gamma A.AoP B.den _ _ y1p Etq GYt order⟩
 .let d:=ext (KT A.Ow.den)
  have dn:d≠0:=(_root_.map_ne_zero ext).mpr (nz _ A.Ow.ASI)
  have loc:M*d^4=γ^4*yf+g^4:=by
   have l:LY*A.Ow.den^4=(C A.gamma)^4*A.Y+A.G^4:=A.Ow.A1h
   simpa only [M,d,γ,yf,g,map_mul,map_add,map_pow] using congrArg (fun w=>ext (KT w)) l
  have d0:=z0 A.Ow.den
  have Bk7:=z0 LY
  have dq:Ou (M*f₁)=(ext A.Q)^2:=by
   dsimp only[M,f₁,Ym.Q]
   rw[<-map_mul,uh8,<-map_pow]
   rfl
  have mf0:0<=ord x M+ord x f₁:=by
   have hy:ord x yf=0\/ord x yf=1:=bo _ yp
   have hb:0<=ord x b:=z0 _
   have hm:0<=ord x M:=Bk7
   change 0<=ord x a at a0
   clear * - abO hy hb hm a0
   omega
  change ord x M=e at me
  change 0<=ord x a at a0
  have sd: -i<=ord x f₂+2*ord x zd:=by
   have zy:=bo _ yp
   have zz:=bo _ y1p
   have L5:0<=ord x zd:=z0 _
   change -i<=ord x b-e at bh
   change ord x f₁=2*ord x f₂+ord x ARw at Cxk
   change ord x yf=0\/ord x yf=1 at zy
   change ord x ARw=0\/ord x ARw=1 at zz
   clear * - abO Cxk zy zz a0 me bh site L5
   omega
  refine ⟨sd,?_,?_⟩
  .change 0<=e+ord x f₁+2*ord x d
   change 0<=ord x d at d0
   clear * - d0 mf0 me
   omega
  .intro mp
   obtain ⟨vn,vo⟩:=positive mp
   change V≠0 at vn
   change ord x V=e-i-m at vo
   have da:0<=ord x (Ou (a*V)):=by
    rcases aD with h|h
    .change Ou (a*V)=0 at h
     rw[h,uli]
    exact h
   rw[A3S] at CqP
   have AA0:=R9j x a b cY M γ AIv tP AL8 P V g yf d f₁ (ext A.Q)
    aN MN fN dn Qn ab loc qR CqP line dq a0 Bk7 γ0.ge mf0 da vn e i m vo me site mp pO' cO
   rw[D1W] at AA0
   exact AA0
 .exact IEe s p q r qn p2 q2 r2 R T norm x y e m me m0 mθ positive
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
local notation "∂" => Ou
local notation "deg" => Mb
attribute [local irreducible] LY
def ulQ (e y f g h b z P d:ℤ) (nz:Prop):Prop:=
 Tri e (y-4*b) (4*(g-b))/\
 Tri e (f-4*z) (4*(h-z))/\
 (nz ->Tri (y-4*b) (f-4*z) (2*(P-d)-4*b-4*z))
private theorem K3 (x:L) {M γ y b g:G}
 (mn:M≠0) (gn:γ≠0) (yn:y≠0) (bn:b≠0) (hn:g≠0) (go:ord x γ=0)
 (e:M*b^4=γ^4*y+g^4):
 Tri (ord x M) (ord x y-4*ord x b) (4*(ord x g-ord x b)):=by
 have q:=triangle (mul_ne_zero (pow_ne_zero 4 gn) yn) (pow_ne_zero 4 hn)
   (mul_ne_zero mn (pow_ne_zero 4 bn)) e.symm x
 rw[Tp x (pow_ne_zero 4 gn) yn,Tp x mn (pow_ne_zero 4 bn),
    Vj x gn,Vj x bn,Vj x hn,go] at q
 unfold Tri at*
 omega
private theorem K7 (x:L) {M γ y f b z g h C:G} {P d:ℤ}
 (gn:γ≠0) (yn:y≠0) (fn:f≠0) (bn:b≠0) (zn:z≠0) (cn:C≠0) (go:ord x γ=0)
 (e:M*b^4=γ^4*y+g^4) (j:M*z^4=γ^4*f+h^4) (l:C=g*z+h*b) (p:P=d+2*ord x C):
 Tri (ord x y-4*ord x b) (ord x f-4*ord x z) (2*(P-d)-4*ord x b-4*ord x z):=by
 have rel:y*z^4+f*b^4=C^4/γ^4:=by
  apply (eq_div_iff (pow_ne_zero 4 gn)).2
  rw[l,show (g*z+h*b)^4=(g*z)^4+(h*b)^4 from add_pow_char_pow _ _ 2 2,mul_pow,mul_pow]
  linear_combination -z^4*e-b^4*j+(M*b^4*z^4-g^4*z^4-h^4*b^4)*CharTwo.two_eq_zero (R:=G)
 have q:=triangle (mul_ne_zero yn (pow_ne_zero 4 zn)) (mul_ne_zero fn (pow_ne_zero 4 bn))
   (div_ne_zero (pow_ne_zero 4 cn) (pow_ne_zero 4 gn)) rel x
 rw[Tp x yn (pow_ne_zero 4 zn),Tp x fn (pow_ne_zero 4 bn),
    AOi x (pow_ne_zero 4 cn) (pow_ne_zero 4 gn),
    Vj x zn,Vj x bn,Vj x cn,Vj x gn,go] at q
 unfold Tri at*
 omega
def uoL (o l g h y z R T P d U:ℤ):Prop:=
 Tri (2*(z+R)) (2*(h+T)) (2*U)/\
 Tri (-l-o+2*z-2*y) (2*T+P-d-2*y) (2*U)/\
 Tri (-l-o+2*h-2*g) (2*R+P-d-2*g) (2*U)/\
 Tri (P-d) (2*(g+z)) (2*(h+y))
private theorem K2 {u v w:G} (x:L) (un:u≠0) (vn:v≠0) (wn:w≠0) (e:u+v=w)
  (r s t q:ℤ) (ur:r+q=2*ord x u) (vs:s+q=2*ord x v) (wt:t+q=2*ord x w):
  Tri r s t:=by
 have r0:=triangle un vn wn e x
 unfold Tri at*
 omega
private theorem K6 (x:L) {R T g h y z C P V W:G} {d o l:ℤ}
 (rn:R≠0) (tn:T≠0) (gn:g≠0) (hn:h≠0) (yn:y≠0) (zn:z≠0) (cn:C≠0)
 (vn:V≠0) (wn:W≠0) (ef:V=y*R+g*T) (es:W=z*R+h*T)
 (ec:g*z+h*y=C) (ep:ord x P=d+2*ord x C) (ev: -l=o+2*ord x V):
 uoL o l (ord x g) (ord x h) (ord x y) (ord x z) (ord x R) (ord x T) (ord x P) d (ord x W):=by
 have K8:z*V+C*T=y*W:=by
  rw[ef,es,<-ec]
  linear_combination (g*z*T)*CharTwo.two_eq_zero (R:=G)
 have K9:h*V+C*R=g*W:=by
  rw[ef,es,<-ec]
  linear_combination (h*y*R)*CharTwo.two_eq_zero (R:=G)
 refine ⟨?_,?_,?_,?_⟩
 .apply K2 x (mul_ne_zero zn rn) (mul_ne_zero hn tn) wn es.symm _ _ _ 0
  .rw[Tp x zn rn,add_zero]
  .rw[Tp x hn tn,add_zero]
  .rw[add_zero]
 .apply K2 x (mul_ne_zero zn vn) (mul_ne_zero cn tn) (mul_ne_zero yn wn) K8 _ _ _ (2*ord x y)
  .rw[Tp x zn vn];omega
  .rw[Tp x cn tn];omega
  .rw[Tp x yn wn];omega
 .apply K2 x (mul_ne_zero hn vn) (mul_ne_zero cn rn) (mul_ne_zero gn wn) K9 _ _ _ (2*ord x g)
  .rw[Tp x hn vn];omega
  .rw[Tp x cn rn];omega
  .rw[Tp x gn wn];omega
 .have u:=triangle (mul_ne_zero gn zn) (mul_ne_zero hn yn) cn ec x
  rw[Tp x gn zn,Tp x hn yn] at u
  unfold Tri at*
  omega
private theorem B9Y (p:K[X]) (pn:p≠0):KT p≠0:=
 fun z=>pn ((IsFractionRing.injective K[X] E) (by simpa [KT] using z))
private theorem WU {D:Mt} {s:Ra D}
 {p q:K[X]} {R T:E} (A:Ym s p q R T):
 IsCoprime A.G A.Ow.den:=by
 obtain ⟨u,v,h⟩:=A.Ow.coprime
 let inv:=C A.gamma⁻¹
 have unit:inv*C A.gamma=1:=by
  unfold inv
  rw[<-C_mul,inv_mul_cancel₀ A.AoP,map_one]
 refine ⟨u*inv,v-u*inv*A.nu,?_⟩
 unfold Ym.G Brl
 calc
  _=u*(inv*C A.gamma)*A.Ow.num+v*A.Ow.den:=by ring
  _=_:=by rw[unit,mul_one,h]
private theorem G3y (x:L) (p q:K[X]) (pn:p≠0) (qn:q≠0)
  (h:IsCoprime p q):ord x (ext (KT p))=0\/ord x (ext (KT q))=0:=by
 rw[ucj,ucj]
 by_contra! KG
 have pm:=(Polynomial.map_ne_zero_iff (jK).injective).mpr pn
 have qm:=(Polynomial.map_ne_zero_iff (jK).injective).mpr qn
 have pr:(p.map jK).eval x=0:=(rootMultiplicity_pos pm).mp (by omega)
 have qr:(q.map jK).eval x=0:=(rootMultiplicity_pos qm).mp (by omega)
 obtain ⟨u,v,e⟩:=h
 have eq:=congrArg (fun z:K[X]=>(z.map jK).eval x) e
 simp only[Polynomial.map_mul,Polynomial.map_add,Polynomial.map_one,eval_add,
  eval_mul,eval_one,pr,qr,mul_zero,add_zero] at eq
 exact zero_ne_one eq
theorem LYa {D:Mt} {s:Ra D}
  {p q:K[X]} {R T:E} (A:Ym s p q R T)
  (B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q)
  (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0) (r:K[X])
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (Rn:R≠0) (Tn:T≠0) (Φn:A.Akq B≠0)
  (norm:(D.f1.map KT).eval (iV s)/KT (D.gj 2)=
   (KT LY)^3*R^4+(KT LY)^4*T^4)
  (Gnz:A.WT B≠0) (Qnz:A.Q≠0)
  (Kw:∀ i,D.k i<=3)
  (ADn:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) (x:L) {c:Tag} {v l:G} (h:Pass A r c v l):
  ∃ e m KZ:ℤ,ord x (ext (KT LY))=e/\
    (e=1->oM D x=0->ord x (ext (KT (D.gj 2)))=1->
      ∀ j:ℤ,ord x (ext (KT (D.gj 1)))-e=4*j->2*j<m→m<=1)/\
    (e=1->oM D x=0->∀ j:ℤ,ord x (ext A.Ow.next)=2*j->
      m<=ord x (ext (KT (D.gj 2)))\/2*m<=ord x (ext (KT (D.gj 1)))-e)/\uoO (ord x (ext (KT (D.gj 2)))) e (oM D x) m
     (ord x (ext A.Ow.next)) (ord x (ext B.next)) (ord x (ext (KT (A.WT B))))
     (ord x (ext (KT A.Ow.den))) (ord x (ext (KT B.den)))/\
    ulQ e (ord x (ext (KT A.Y))) (ord x (ext (KT (ACN (C A.eta) B.num B.den))))
     (ord x (ext (KT A.G))) (ord x (ext (KT (A.WT B))))
     (ord x (ext (KT A.Ow.den))) (ord x (ext (KT B.den))) (ord x (ext A.P)) (ord x (ext B.next)) (A.P≠0)/\
    (A.P≠0 ->uoL (ord x (ext A.Ow.next)) (-ord x (ext (ud5 s q r)))
     (ord x (ext (KT A.G))) (ord x (ext (KT (A.WT B))))
     (ord x (ext (KT A.Ow.den))) (ord x (ext (KT B.den)))
     (ord x (ext R)) (ord x (ext T)) (ord x (ext A.P)) (ord x (ext B.next)) (ord x (ext (A.Akq B))))/\
    Cell c (ord x (ext A.Ow.next)) (ord x (ext (KT A.G)))
    (ord x (ext (KT (D.gj 2)))) (ord x (ext (KT (D.gj 1)))-e)
    (ord x (ext (KT A.Y))) m
    (ord x (ext (udG p q r))-4*udQ D x)
    (ord x (ext A.Q)) (-ord x (ext (ud5 s q r)))
    (ord x (ext R)) (ord x (ext T)) (ord x (ext (KT q)))
    (ord x (ext (KT (A.WT B)))) (ord x (ext (KT (ACN (C A.eta) B.num B.den))))
    (ord x (ext B.next)) (max 0 (-ord x (ext (A.Akq B)))) KZ
    (ord x (ext (KT B.den))) (oM D x) e (uem D x)
    (udQ D x) (ord x (ext (KT A.Ow.den))) (ord x (ext A.P)) (ord x v) (ord x l):=by
 obtain ⟨e,m,A2Q,data,WW,D1X,AIl,me,KX,node,Bjx,FH9,pol74,Ov⟩:=SSB A B p0 bn qn r p2 q2 r2
  Rn Tn Φn norm Gnz Qnz Kw ADn x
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
 have Gn:ext (KT A.G)≠0:=(_root_.map_ne_zero ext).mpr (B9Y _
  (fun z=>qn ((IsFractionRing.injective K[X] E) (by
   have h:KT q=A.Ow.next*(KT A.G)^2:=A.Ow.tX
   rw[h,z,map_zero,zero_pow (by decide:(2:ℕ)≠0),mul_zero]))))
 have h0:0<=udQ D x:=by unfold udQ;split<;>decide
 have te:ord x (ext T)+(ord x (ext (udG p q r))-4*udQ D x)+
   3*oM D x>=0:=by
  have low:=u7t s p0 bn p q r qn p2 q2 r2 R T Tn norm Kw x
  change max 0 (-ord x (ext T))+4*udQ D x<=
   ord x (ext (udG p q r))+3*oM D x at low
  clear * - low
  omega
 have g1:0<=ord x (ext (KT (A.WT B))):=by rw[ucj];positivity
 have h1:udQ D x+oM D x<=1:=by
  unfold oM
  split
  .rename_i low
   obtain ⟨j,hj,hx⟩:=Finset.mem_map.mp low
   have l:=(Finset.mem_filter.mp hj).2
   rw[upg D j x hx.symm,if_neg (by omega)]
   decide
  .unfold udQ;split<;>decide
 have he:udQ D x<=e:=by
  rw[<-me]
  by_cases n:∃ j:I,x=jK (BinaryIRSProfile.domain j)
  .rw[ulo x n]
   unfold udQ;split<;>decide
  rw[usX x n,u6F D x n]
 refine ⟨e,m,A2Q,me,Bjx,FH9,pol74,?_,?_,⟨data,bs,g0,g1,node,par,le_max_left _ _,Ov,h0,h1,he,
  te,D1X,ICz A qn r p2 q2 r2 Rn x,WW,AIl,
  by rw[ucj];positivity,
  G3y x _ _ (fun z=>Gn (by rw[z,map_zero,map_zero])) A.Ow.ASI (WU A),?_,?_,?_⟩⟩
 .have Mn:LY≠0:=fun z=>by
   have h:=udu
   rw[z,natDegree_zero] at h
   omega
  have mn:=(_root_.map_ne_zero ext).mpr (B9Y _ Mn)
  have gn:=(_root_.map_ne_zero ext).mpr (B9Y _ (C_ne_zero.mpr A.AoP))
  have Yn:ext (KT A.Y)≠0:=(_root_.map_ne_zero ext).mpr (B9Y _ (uic A.Ow.coprime).ne_zero)
  have Fn:ext (KT (ACN (C A.eta) B.num B.den))≠0:=(_root_.map_ne_zero ext).mpr (B9Y _ (uic B.coprime).ne_zero)
  have Bn:=(_root_.map_ne_zero ext).mpr (B9Y _ A.Ow.ASI)
  have Zn:=(_root_.map_ne_zero ext).mpr (B9Y _ B.ASI)
  have HeS:LY*A.Ow.den^4=(C A.gamma)^4*A.Y+A.G^4:=A.Ow.A1h
  have K4:LY*B.den^4=(C A.gamma)^4*ACN (C A.eta) B.num B.den+(A.WT B)^4:=B.A1h
  have u:=congrArg ext (congrArg KT HeS)
  have w:=congrArg ext (congrArg KT K4)
  simp only[map_add,map_mul,map_pow] at u w
  rw[<-me]
  refine ⟨K3 x mn gn Yn Bn Gn (uiZ x A.gamma) u,
    K3 x mn gn Fn Zn ((_root_.map_ne_zero ext).mpr (B9Y _ Gnz)) (uiZ x A.gamma) w,?_⟩
  intro pn
  have AFX:=congrArg ext (A.B07 B)
  simp only[map_mul,map_pow] at AFX
  have cn:ext (KT (A.AFX B))≠0:=by
   intro eq0
   rw[eq0,zero_pow (by decide:(2:ℕ)≠0),mul_zero] at AFX
   exact (_root_.map_ne_zero ext).mpr pn AFX
  have lc:=congrArg ext (congrArg KT (A.G1v B))
  simp only[map_add,map_mul] at lc
  refine K7 x gn Yn Fn Bn Zn (mul_ne_zero gn cn) (uiZ x A.gamma) u w lc ?_
  rw[AFX,Tp x ((_root_.map_ne_zero ext).mpr B.next_ne) (pow_ne_zero _ cn),Vj x cn,
     Tp x gn cn,uiZ x A.gamma,zero_add]
  rfl
 .intro pn
  have AFX:=congrArg ext (A.B07 B)
  simp only[map_mul,map_pow] at AFX
  have cn:ext (KT (A.AFX B))≠0:=by
   intro w
   rw[w,zero_pow (by decide:(2:ℕ)≠0),mul_zero] at AFX
   exact (_root_.map_ne_zero ext).mpr pn AFX
  have gn:=(_root_.map_ne_zero ext).mpr (B9Y _ (C_ne_zero.mpr A.AoP))
  have lc:=congrArg ext (congrArg KT (A.G1v B))
  simp only[map_add,map_mul] at lc
  refine K6 x ((_root_.map_ne_zero ext).mpr Rn) ((_root_.map_ne_zero ext).mpr Tn) Gn
    ((_root_.map_ne_zero ext).mpr (B9Y _ Gnz))
    ((_root_.map_ne_zero ext).mpr (B9Y _ A.Ow.ASI))
    ((_root_.map_ne_zero ext).mpr (B9Y _ B.ASI)) (mul_ne_zero gn cn)
    Cmi ((_root_.map_ne_zero ext).mpr Φn) ?_ ?_ lc.symm ?_ ?_
  .simp only[Ym.phi,map_add,map_mul]
  .simp only[Ym.Akq,map_add,map_mul]
  .rw[AFX,Tp x ((_root_.map_ne_zero ext).mpr B.next_ne) (pow_ne_zero _ cn),Vj x cn,
     Tp x gn cn,uiZ x A.gamma,zero_add]
   rfl
  .exact OB A6w
 .intro k
  have Bfg:=h.oY.mp k
  obtain ⟨u,un,hd,_,Gprop,Yprop,phiProp⟩:=A.u1t B Bfg
  have uN:=(_root_.map_ne_zero ext).mpr (B9Y _ (C_ne_zero.mpr un))
  have u0:ord x (ext (KT (C u)))=0:=uiZ x u
  have Yn:ext (KT A.Y)≠0:=(_root_.map_ne_zero ext).mpr (B9Y _ (uic A.Ow.coprime).ne_zero)
  have gEq:ord x (ext (KT A.G))=ord x (ext (KT (A.WT B))):=by
   rw[Gprop,map_mul,map_mul,Tp x uN Gn,u0,zero_add]
  have yEq:ord x (ext (KT A.Y))=ord x (ext (KT (ACN (C A.eta) B.num B.den))):=by
   rw[Yprop,map_mul,map_mul,map_pow,map_pow,Tp x (pow_ne_zero _ uN) Yn,Vj x uN,u0,mul_zero,zero_add]
  have Dou:ord x (ext (A.Akq B))=ord x (ext A.phi):=by
   rw[phiProp,map_mul,Tp x uN Cmi,u0,zero_add]
  have rel: -ord x (ext (ud5 s q r))<=
    2*max 0 (-ord x (ext (A.Akq B)))-ord x (ext A.Ow.next):=by clear * - A6w Dou; omega
  refine ⟨gEq,yEq,rel,?_,by intro hp;clear * - Dou A6w hp;omega,?_⟩
  .intro i0 m0 a3 h1 z1
   have f:=data.factor
   have so:=data.source
   have wr:=data.tX
   have OJ:=data.AEc
   apply IEC s p0 p q r qn p2 q2 r2 R T Rn norm ADn x a3<;>
    clear * - g0 i0 m0 a3 h1 z1 rel f so wr OJ<;>omega
  rw[hd,map_mul,map_mul,Tp x uN ((_root_.map_ne_zero ext).mpr (B9Y _ A.Ow.ASI)),u0,zero_add]
 .intro k
  have Pn:A.P≠0:=fun z=>Bool.false_ne_true (k.symm.trans (h.oY.mpr z))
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
  have nn:=A.G1w bn x Pn
  have f0:=(A.u15 bn x).1
  have pe:(ord x (ext A.P)+ord x (ext B.next))%2=0:=OB order
  have ps:0<=ord x (ext A.P)+ord x (ext B.next):=by
   have low:0<=oM D x/\oM D x<=1:=by
    unfold oM;split<;>omega
   clear * - fact f0 nn src pe low
   omega
  have pd:ord x (ext B.next)<=ord x (ext A.P):=by clear * - order pos;omega
  exact ⟨pd,ps,pe,KX Pn⟩
 rw[sub_add_cancel];exact h.AGx x
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
