import ProximityPrize.SubmissionBinaryLower.P6Global74
import ProximityPrize.SubmissionBinaryLower.CpNative60
import ProximityPrize.SubmissionBinaryLower.NativeCompanionSite6432
set_option Elab.async false
set_option linter.all false
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ubQ
section
open Polynomial ubl ubY ucB ucP
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1300000
set_option maxRecDepth 6000
local notation "K" =>BinaryIRSProfile.Field
local notation "L" =>AlgebraicClosure K
local notation "G" =>FractionRing L[X]
local notation "jK" =>(algebraMap K L)
local notation "ext" =>(extend jK)
local notation "∂" =>rationalDerivative
attribute [local irreducible] Ndom
private theorem uAkJ (a b c M γ R T q p V g y d f:G)
 (an:a≠0)
 (ab:a*b=M*(f^2*y))
 (locator:M*d^4=γ^4*y+g^4)
 (wr:q=f*g^2)
 (norm:(a*V^4+b*V^2+c)/a=M^3*R^4+M^4*T^4)
 (line:q*V+p=M*a*(γ*R)^2):
 (γ^2*a*(V+M*T)^2+(M*f)*d^2*V)^2=γ^4*a*c+M*p^2:=by
 have h:=(div_eq_iff an).mp norm
 have sh:(V+M*T)^4=V^4+(M*T)^4:=add_pow_char_pow V (M*T) 2 2
 have pr:q^2*V^2+p^2=M^2*a^2*(γ*R)^4:=by
  have r:=congrArg (fun w:G =>w^2) line
  rw[add_pow_char _ _ 2,mul_pow,mul_pow,mul_pow,<-pow_mul] at r
  exact r
 have ax:(M*f)^2*d^4=γ^4*a*b+M*q^2:=by
  rw[mul_assoc (γ^4) a b,ab,wr]
  linear_combination M*f^2*locator
 have out:γ^4*a^2*(V^4+(M*T)^4)+((M*f)^2*d^4)*V^2=
  γ^4*a*c+M*p^2:=by
  rw[ax]
  linear_combination γ^4*a*h+M*pr+(γ^4*a^2*M^4*T^4+γ^4*a^2*M^3*R^4-
   γ^4*a*c-M*p^2)*CharTwo.two_eq_zero (R:=G)
 rw[add_pow_char _ _ 2]
 calc
  _=γ^4*a^2*(V+M*T)^4+((M*f)^2*d^4)*V^2:=by ring
  _=_:=by rw[sh];exact out
theorem uC8I (x:L) (a b c M γ R T q p V g y d f Q:G)
 (an:a≠0) (Mn:M≠0) (fn:f≠0) (dn:d≠0) (qn:Q≠0)
 (ab:a*b=M*(f^2*y))
 (locator:M*d^4=γ^4*y+g^4)
 (wr:q=f*g^2)
 (norm:(a*V^4+b*V^2+c)/a=M^3*R^4+M^4*T^4)
 (line:q*V+p=M*a*(γ*R)^2)
 (dq: ∂ (M*f)=Q^2)
 (a0:0<=ord x a) (m0:0<=ord x M) (g0:0<=ord x γ)
 (mf0:0<=ord x M+ord x f) (da:0<=ord x (∂ (a*V))) (vn:V≠0)
 (e i m:ℤ) (vo:ord x V=e-i-m) (me:ord x M=e)
 (site:(e=0/\i=0)\/(e=1/\i=0)\/(e=1/\i=1)) (mp:0<m)
 (po:p=0\/(m+1)/2+(e-i)<=ord x p) (co:c=0\/3*(e-i)<=ord x c):
  min (max 0 (ord x a+min ((ord x a+3*(e-i)+1)/2) ((m+1)/2+e-i+e)-1))
   (e+ord x f+2*ord x d)<=2*ord x Q+2*ord x d+ord x a+e-i-m:=by
 let root:=γ^2*a*(V+M*T)^2+(M*f)*d^2*V
 let aux:=M*f*d^2
 have eq:root^2=γ^4*a*c+M*p^2:=uAkJ a b c M γ R T q p V g y d f an ab locator wr norm line
 let lo:=min ((ord x a+3*(e-i)+1)/2) ((m+1)/2+e-i+e)
 have bound (rn:root≠0):lo<=ord x root:=by
  have x1:γ^4*a*c=0\/ord x a+3*(e-i)<=ord x (γ^4*a*c):=by
   by_cases gn:γ=0
   ·left;rw[gn,zero_pow (by decide:(4:ℕ)≠0),zero_mul,zero_mul]
   by_cases cn:c=0
   ·left;rw[cn,mul_zero]
   right
   rw[ord_mul x (mul_ne_zero (pow_ne_zero _ gn) an) cn,ord_mul x (pow_ne_zero _ gn) an,ord_pow x gn]
   have h:=co.resolve_left cn
   clear*-g0 h
   omega
  have x2:M*p^2=0\/e+2*((m+1)/2+(e-i))<=ord x (M*p^2):=by
   by_cases pn:p=0
   ·left;rw[pn,zero_pow (by decide:(2:ℕ)≠0),mul_zero]
   right
   rw[ord_mul x Mn (pow_ne_zero _ pn),ord_pow x pn,me]
   have h:=po.resolve_left pn
   clear*-h
   omega
  have rn2:γ^4*a*c+M*p^2≠0:=by rw[<-eq];exact pow_ne_zero _ rn
  have u:=uhn x rn2 x1 x2
  rw[<-eq,ord_pow x rn] at u
  unfold lo
  clear*-u site
  omega
 have du: ∂ aux=Q^2*d^2:=by
  dsimp only[aux]
  rw[ugO,uhJ,mul_zero,add_zero,dq]
 have auxid:a*root=(γ*a*(V+M*T))^2+aux*(a*V):=by
  dsimp only[root,aux]
  ring
 have id:Q^2*d^2*(a*V)=∂ (a*root)+aux*∂ (a*V):=by
  rw[auxid,ufR,uhJ,zero_add,ugO,
   du,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have first:∂ (a*root)=0\/max 0 (ord x a+lo-1)<=ord x (∂ (a*root)):=by
  by_cases rn:root=0
  ·left;rw[rn,mul_zero,umm]
  by_cases zn:∂ (a*root)=0
  ·exact .inl zn
  have t:=ugV x (mul_ne_zero an rn) zn
  rw[ord_mul x an rn] at t
  have h:=bound rn
  have l0:0<=lo:=by unfold lo;clear*-site mp a0;omega
  right
  clear*-h l0 t a0
  omega
 have snd:aux*∂ (a*V)=0\/e+ord x f+2*ord x d<=ord x (aux*∂ (a*V)):=by
  by_cases h:∂ (a*V)=0
  ·left;rw[h,mul_zero]
  right
  have un:aux≠0:=mul_ne_zero (mul_ne_zero Mn fn) (pow_ne_zero _ dn)
  rw[ord_mul x un h]
  dsimp only[aux]
  rw[ord_mul _ (mul_ne_zero Mn fn) (pow_ne_zero _ dn),ord_mul _ Mn fn,ord_pow _ dn,me]
  clear*-da
  omega
 have addn:∂ (a*root)+aux*∂ (a*V)≠0:=by
  rw[<-id]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ qn) (pow_ne_zero _ dn)) (mul_ne_zero an vn)
 have h:=uhn x addn first snd
 rw[<- id,ord_mul _ (mul_ne_zero (pow_ne_zero _ qn) (pow_ne_zero _ dn)) (mul_ne_zero an vn),
  ord_mul _ (pow_ne_zero _ qn) (pow_ne_zero _ dn),ord_pow _ qn,ord_pow _ dn,ord_mul _ an vn,vo] at h
 change min (max 0 (ord x a+lo-1)) _<=_
 clear*-h
 omega
end
end ProximityPrize.SubmissionBinaryLower.ubQ
namespace ProximityPrize.SubmissionBinaryLower.ubQ
section
open Polynomial ubl ubY ucB ucP
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 1700000
set_option maxRecDepth 4200
local notation "K" =>BinaryIRSProfile.Field
local notation "L" =>AlgebraicClosure K
local notation "E" =>FractionRing K[X]
local notation "G" =>FractionRing L[X]
local notation "I" =>BinaryIRSProfile.Index
local notation "jK" =>(algebraMap K L)
local notation "ext" =>(extend jK)
attribute [local irreducible] Ndom
private theorem nz (p:K[X]) (pn:p≠0):planeMap p≠0:=
 fun z=>pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
private theorem Mn:Ndom≠0:=fun z=>by
 have h:=udu
 rw[z,natDegree_zero] at h
 omega
private theorem u41 (x:L) (γ:K) (γn:γ≠0) (d source G₀:K[X])
 (sep:source.Separable) (Gn:G₀≠0)
 (loc:Ndom*d^4=(C γ)^4*source+G₀^4) (node:ord x (ext (planeMap Ndom))=1):
 ord x (ext (planeMap source))=(if 0<ord x (ext (planeMap G₀)) then 1 else 0):=by
 let μ:=jK γ
 let yy:=(source.map jK).eval x
 let gg:=(G₀.map jK).eval x
 have μn:μ≠0:=(_root_.map_ne_zero jK).mpr γn
 have Mp:(Ndom.map jK).rootMultiplicity x=1:=by
  rw[ucj] at node
  exact_mod_cast node
 have mzero:(Ndom.map jK).eval x=0:=
  (rootMultiplicity_pos ((Polynomial.map_ne_zero_iff (jK).injective).mpr Mn)).mp (by omega)
 have h:=congrArg (fun p:K[X]=>(p.map jK).eval x) loc
 simp only[Polynomial.map_mul,Polynomial.map_add,Polynomial.map_pow,Polynomial.map_C,
  eval_mul,eval_add,eval_pow,eval_C,mzero,zero_mul] at h
 change 0=μ^4*yy+gg^4 at h
 have Yhi:=rootMultiplicity_le_one_of_separable (sep.map (f:=jK)) x
 have YN:=(sep.map (f:=jK)).ne_zero
 have Gmap:=(Polynomial.map_ne_zero_iff (jK).injective).mpr Gn
 rw[ucj,ucj]
 by_cases z:gg=0
 ·have yp:yy=0:=(mul_eq_zero.mp (by simpa only [z,zero_pow (by decide:(4:ℕ)≠0),add_zero] using h.symm)).resolve_left
   (pow_ne_zero _ μn)
  have yval:=(rootMultiplicity_pos YN).mpr yp
  have gval:=(rootMultiplicity_pos Gmap).mpr z
  rw[if_pos (by exact_mod_cast gval)]
  omega
 ·have yp:yy≠0:=fun e=>pow_ne_zero 4 z (by rw[e,mul_zero,zero_add] at h;exact h.symm)
  rw[rootMultiplicity_eq_zero yp,rootMultiplicity_eq_zero z,Nat.cast_zero,if_neg (by decide)]
private theorem u8r {D:ubN} (s:ubh D) (y:K):
 let v:=planeValue s+planeMap (C y)
 (D.f1.map planeMap).eval (planeValue s)=planeMap (D.gj 2)*v^4+
  planeMap (D.gj 1)*v^2+planeMap (D.f1.eval (C y)):=by
 rw[(unF s).1,uuk]
 simp only[quartic,eval_add,eval_mul,eval_pow,eval_X,eval_C,map_add,map_mul,map_pow]
 exact (u5G _ _ _ _ _).symm
private theorem uAl2 (x:L) {a b c V H M R T:G} {m j:ℤ}
 (an:a≠0) (bn:b≠0) (Mn:M≠0) (Rn:R≠0) (Vn:V≠0)
 (nm:H/a=M^3*R^4+M^4*T^4) (line:H=a*V^4+b*V^2+c)
 (oa:ord x a=1) (ob:ord x b=1+4*j) (om:ord x M=1)
 (ov:ord x V=1-m) (oc:c=0\/3<=ord x c) (hm:2*j<m) (ev:(2-m)%2=0):False:=by
 have low:ord x (b*V^2)=1+4*j+2*(1-m):=by
  rw[ord_mul x bn (pow_ne_zero _ Vn),ord_pow x Vn,ob,ov] <;>
  rfl
 have left:ord x (b*V^2+c)=1+4*j+2*(1-m):=by
  by_cases cn:c=0
  ·rw[cn,add_zero,low]
  have high:=oc.resolve_left cn
  exact (uiJ x (mul_ne_zero bn (pow_ne_zero _ Vn)) cn
   (by clear*-high low hm;omega)).2.trans low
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
  rw[ord_mul x an (mul_ne_zero (pow_ne_zero _ Mn) (pow_ne_zero _ Rn)),
   ord_mul x (pow_ne_zero _ Mn) (pow_ne_zero _ Rn),ord_pow x Mn,ord_pow x Rn,oa,om]
  norm_num<;>ring
 by_cases zero:M*T+V=0
 ·rw[zero,zero_pow (by decide:(4:ℕ)≠0),mul_zero,add_zero,first] at left
  clear*-left ev;omega
 have sn:=mul_ne_zero an (pow_ne_zero 4 zero)
 have second:ord x (a*(M*T+V)^4)=1+4*ord x (M*T+V):=by
  rw[ord_mul x an (pow_ne_zero _ zero),ord_pow x zero,oa] <;>
  rfl
 obtain lt|ge:=lt_or_ge (ord x (a*(M^3*R^4))) (ord x (a*(M*T+V)^4))
 ·rw[(uiJ x fn sn lt).2,first] at left
  clear*-left ev;omega
 have lt:ord x (a*(M*T+V)^4)<ord x (a*(M^3*R^4)):=by
  clear*-ge first second;omega
 rw[add_comm (a*(M^3*R^4)),(uiJ x sn fn lt).2,second] at left
 clear*-left ev;omega
private theorem uAjV (x:L) {a b c V H M R T:G} {m j α h:ℤ}
 (an:a≠0) (bn:b≠0) (Mn:M≠0) (Rn:R≠0) (Vn:V≠0)
 (nm:H/a=M^3*R^4+M^4*T^4) (line:H=a*V^4+b*V^2+c)
 (oa:ord x a=α) (ob:ord x b=1+h) (om:ord x M=1)
 (ov:ord x V=1-m) (oc:c=0\/3<=ord x c) (hm:h<2*m)
 (ev:(α+1-m)%2=0) (pair:α+h=4*j\/α+h=4*j+1):False:=by
 have low:ord x (b*V^2)=1+h+2*(1-m):=by
  rw[ord_mul x bn (pow_ne_zero _ Vn),ord_pow x Vn,ob,ov] <;>
  rfl
 have left:ord x (b*V^2+c)=1+h+2*(1-m):=by
  by_cases cn:c=0
  ·rw[cn,add_zero,low]
  have high:=oc.resolve_left cn
  exact (uiJ x (mul_ne_zero bn (pow_ne_zero _ Vn)) cn
   (by clear*-high low hm;omega)).2.trans low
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
  rw[ord_mul x an (mul_ne_zero (pow_ne_zero _ Mn) (pow_ne_zero _ Rn)),
   ord_mul x (pow_ne_zero _ Mn) (pow_ne_zero _ Rn),ord_pow x Mn,ord_pow x Rn,oa,om]
  norm_num<;>ring
 by_cases zero:M*T+V=0
 ·rw[zero,zero_pow (by decide:(4:ℕ)≠0),mul_zero,add_zero,first] at left
  clear*-left ev pair;omega
 have sn:=mul_ne_zero an (pow_ne_zero 4 zero)
 have second:ord x (a*(M*T+V)^4)=α+4*ord x (M*T+V):=by
  rw[ord_mul x an (pow_ne_zero _ zero),ord_pow x zero,oa] <;>
  rfl
 obtain lt|ge:=lt_or_ge (ord x (a*(M^3*R^4))) (ord x (a*(M*T+V)^4))
 ·rw[(uiJ x fn sn lt).2,first] at left
  clear*-left ev pair;omega
 have lt:ord x (a*(M*T+V)^4)<ord x (a*(M^3*R^4)):=by
  clear*-ge first second;omega
 rw[add_comm (a*(M^3*R^4)),(uiJ x sn fn lt).2,second] at left
 clear*-left ev pair;omega
def uoO (a e i m o d g₁ yy zd:ℤ):Prop:=
 -i<=d+2*zd/\0<=e+o+2*yy/\
 (0<m->min (max 0 (a+min ((a+3*(e-i)+1)/2) ((m+1)/2+e-i+e)-1)) (e+o+2*yy)<=
  2*(d+2*g₁)+2*yy+a+e-i-m)
theorem uCZd {D:ubN} {s:ubh D}
 {p q:K[X]} {R T:E} (A:NativeAlphaData s p q R T)
 (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
 (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0) (r:K[X])
 (p2:p^2=(D.gj 2*D.gj 0).derivative)
 (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
 (Rn:R≠0) (Tn:T≠0) (Φn:A.secondPhi B≠0)
 (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
  (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
 (Gnz:A.secondG B≠0) (Qnz:A.Q≠0)
 (cap: ∀ i,D.k i<=3)
 (primitive: ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0\/
  D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) (x:L):
 ∃ (e m piBound:ℤ),
  let a:=ord x (ext (planeMap (D.gj 2)))
  let h:=ord x (ext (planeMap (D.gj 1)))-e
  let g:=ord x (ext (planeMap A.G))
  let g₁:=ord x (ext (planeMap (A.secondG B)))
  let z:=ord x (ext (planeMap (alphaY (C A.eta) B.num B.den)))
  let y:=ord x (ext (planeMap A.Y))
  let i:=ucY D x
  let θ:=ord x (ext (planeMap q))
  let ρ:=ord x (ext R)
  let k:=ord x (ext (udG p q r))-4*udQ D x
  let pole:=max 0 (-ord x (ext (A.secondPhi B)))
  AlphaCompanionOrderRows (ord x (ext A.layer.next)) g a h y m k (ord x (ext A.Q))
   (-ord x (ext (ud5 s q r))) ρ (ord x (ext T)) θ g₁ z
   (ord x (ext B.next)) pole piBound (ord x (ext (planeMap B.den))) i e/\
  ord x (ext A.layer.next)+g-a-ρ-(max 0 (θ-(m+1)/2-a-e+i)+1)/2<=ord x (ext A.Q)/\
  (-piBound-1+e<=4*ρ)/\
  (0<g->m+i-e<=a+2*ord x (ext A.Q))/\
  ord x (ext (planeMap Ndom))=e/\
  (A.P≠0->g-i-ρ-(max 0 (θ-(m+1)/2-h-i)+1)/2<=ord x (ext A.P))/\
  (e=1->y=(if 0< g then 1 else 0)/\z=(if 0< g₁ then 1 else 0))/\
  (e=1->i=0->a=1->∀ j:ℤ,h=4*j->2*j<m->m<=1)/\
  (e=1->i=0->∀ j:ℤ,ord x (ext A.layer.next)=2*j->m<=a\/2*m<=h)/\
  uoO a e i m (ord x (ext A.layer.next)) (ord x (ext B.next)) g₁
   (ord x (ext (planeMap A.layer.den))) (ord x (ext (planeMap B.den)))/\
  (uem D x=1->(a=0\/0< m)->m+1<=k+2*i):=by
 let a:=ext (planeMap (D.gj 2))
 let b:=ext (planeMap (D.gj 1))
 let Q₀:=ext (planeMap q)
 let M:=ext (planeMap Ndom)
 let H:=ext ((D.f1.map planeMap).eval (planeValue s))
 let g:=ext (planeMap A.G)
 let G₁:=ext (planeMap (A.secondG B))
 let yf:=ext (planeMap A.Y)
 let Y₁:=ext (planeMap (alphaY (C A.eta) B.num B.den))
 let f₁:=ext A.layer.next
 let f₂:=ext B.next
 let α:=ord x a
 let i:=ucY D x
 let c:=udQ D x
 let γ:=ext (planeMap (C A.gamma))
 let R₀:=ext R
 let T₀:=ext T
 let W:=R₀^4+M*T₀^4
 let zd:=ext (planeMap B.den)
 let Φ:=ext (A.secondPhi B)
 have aN:a≠0:=(_root_.map_ne_zero ext).mpr (nz _ D.ucc)
 have bN:b≠0:=(_root_.map_ne_zero ext).mpr (nz _ bn)
 have MN:M≠0:=(_root_.map_ne_zero ext).mpr (nz _ Mn)
 have Q₀n:Q₀≠0:=(_root_.map_ne_zero ext).mpr (nz _ qn)
 have fN:f₁≠0:=(_root_.map_ne_zero ext).mpr A.layer.next_ne
 have f₂n:f₂≠0:=(_root_.map_ne_zero ext).mpr B.next_ne
 have γN:γ≠0:=(_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr A.gamma_ne))
 have γ0:ord x γ=0:=uiZ x _
 have Rne:R₀≠0:=(_root_.map_ne_zero ext).mpr Rn
 have Tne:T₀≠0:=(_root_.map_ne_zero ext).mpr Tn
 have Φne:Φ≠0:=(_root_.map_ne_zero ext).mpr Φn
 have zdN:zd≠0:=(_root_.map_ne_zero ext).mpr (nz _ B.den_ne)
 have g₁n:=Gnz
 have G₁n:G₁≠0:=(_root_.map_ne_zero ext).mpr (nz _ g₁n)
 have Qn:ext A.Q≠0:=(_root_.map_ne_zero ext).mpr Qnz
 have yp:A.Y.Separable:=uic A.layer.coprime
 have y1p:(alphaY (C A.eta) B.num B.den).Separable:=uic B.coprime
 have yn:yf≠0:=(_root_.map_ne_zero ext).mpr (nz _ yp.ne_zero)
 have y1n:Y₁≠0:=(_root_.map_ne_zero ext).mpr (nz _ y1p.ne_zero)
 have qR:Q₀=f₁*g^2:=by
  have h:planeMap q=A.layer.next*(planeMap A.G)^2:=A.layer.wronskian
  simpa only [Q₀,f₁,g,map_mul,map_pow] using congrArg ext h
 have gn:g≠0:=fun z=>Q₀n (by rw[qR,z,zero_pow (by decide:(2:ℕ)≠0),mul_zero])
 have qOrd:=congrArg (ord x) qR
 rw[ord_mul x fN (pow_ne_zero _ gn),ord_pow x gn] at qOrd
 change ord x Q₀=ord x f₁+2*ord x g at qOrd
 have q₁R:ext A.Q=f₂*G₁^2:=by
  have h:A.Q=B.next*(planeMap (A.secondG B))^2:=B.wronskian
  simpa only [f₂,G₁,map_mul,map_pow] using congrArg ext h
 have q₁Ord:=congrArg (ord x) q₁R
 rw[ord_mul x f₂n (pow_ne_zero _ G₁n),ord_pow x G₁n] at q₁Ord
 change ord x (ext A.Q)=ord x f₂+2*ord x G₁ at q₁Ord
 have f₂R:f₁=f₂^2*Y₁:=by
  have h:=B.factor
  simpa only [f₁,f₂,Y₁,map_mul,map_pow] using congrArg ext h
 have f₂Ord:=congrArg (ord x) f₂R
 rw[ord_mul x (pow_ne_zero _ f₂n) y1n,ord_pow x f₂n] at f₂Ord
 change ord x f₁=2*ord x f₂+ord x Y₁ at f₂Ord
 have ab:a*b=M*(f₁^2*yf):=by
  have aa:planeMap (D.gj 2)*planeMap (D.gj 1)=planeMap Ndom*udN D:=by
   unfold udN
   rw[mul_comm (planeMap Ndom),div_mul_cancel₀ _ (nz _ Mn),map_mul]
  rw[A.layer.factor] at aa
  have h:planeMap (D.gj 2)*planeMap (D.gj 1)=planeMap Ndom*(A.layer.next^2*planeMap A.Y):=aa
  simpa only [a,b,M,f₁,yf,map_mul,map_pow] using congrArg ext h
 have abO:=congrArg (ord x) ab
 rw[ord_mul x aN bN,ord_mul x MN (mul_ne_zero (pow_ne_zero _ fN) yn),
  ord_mul x (pow_ne_zero _ fN) yn,ord_pow x fN] at abO
 change ord x a+ord x b=ord x M+(2*ord x f₁+ord x yf) at abO
 have md:rationalDerivative M=ext (planeMap (C (Ndom.coeff 1))):=by
  dsimp only[M]
  rw[uh8,ufU,ue4.1]
 have Md:rationalDerivative M≠0:=md.symm ▸
  (_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr ue4.2.1))
 have Md0:ord x (rationalDerivative M)=0:=by rw[md,uiZ]
 have Hnorm:H/a=M^3*R₀^4+M^4*T₀^4:=by
  simpa only [H,a,M,R₀,T₀,map_div₀,map_add,map_mul,map_pow] using congrArg ext norm
 have φlin:Φ=zd*R₀+G₁*T₀:=by
  simp only[Φ,zd,R₀,G₁,T₀,NativeAlphaData.secondPhi,map_add,map_mul]
 have φfour:Φ^4+γ^4*Y₁*T₀^4=zd^4*W:=by
  have h:(A.secondPhi B)^4+(planeMap (C A.gamma))^4*planeMap (alphaY (C A.eta) B.num B.den)*T^4=
   (planeMap B.den)^4*(R^4+planeMap Ndom*T^4):=uAZa B.locator R T
  simpa only [Φ,γ,Y₁,T₀,zd,W,R₀,M,map_add,map_mul,map_pow] using congrArg ext h
 have lam0:ord x (γ^4)=0:=by rw[ord_pow x γN,γ0,mul_zero]
 have z0 (p:K[X]):0<=ord x (ext (planeMap p)):=by rw[ucj];positivity
 have a0:0<=ord x a:=z0 _
 have bo (P:K[X]) (sep:P.Separable):
  ord x (ext (planeMap P))=0\/ord x (ext (planeMap P))=1:=by
  rw[ucj]
  have h:=rootMultiplicity_le_one_of_separable (sep.map (f:=jK)) x
  clear*-h;omega
 obtain ⟨y,e,m,site,me,bh,m0,mθ,kC,uC,vO,pO,positive,aD,bD,cO⟩:=
  uAik s p0 bn p q r qn p2 q2 r2 cap primitive x
 let V:=ext (planeValue s+planeMap (C y))
 let P:=ext (planeMap (p+q*C y))
 let cY:=ext (planeMap (D.f1.eval (C y)))
 let h:=ord x b-e
 let piBound:=max (α+3*i) (max (4*m+4*i-e) (2*m+α+2*i-h))
 have Hform:H=a*V^4+b*V^2+cY:=by
  simpa only [H,a,V,b,cY,map_add,map_mul,map_pow] using congrArg ext (u8r s y)
 obtain ⟨Wn,Wl,To⟩:=uARi (a:=a) (b:=b) (c:=cY) (V:=V) (H:=H)
  (M:=M) (R:=R₀) (T:=T₀) x aN bN MN Tne Md Md0 Hnorm Hform e i m me vO cO
 have cb:=uAo7 (R:=R₀) (T:=T₀) (W:=W) (d:=zd) (num:=G₁)
  (source:=Y₁) (lam:=γ^4) (Φ:=Φ) x Rne Tne Wn zdN G₁n y1n (pow_ne_zero 4 γN) Φne
  φlin φfour lam0 piBound Wl
 obtain ⟨l₀,b₀,a₀⟩:=A.shifted_odd_plane_equations qn y
 have line:Q₀*V+P=M*a*(γ*R₀)^2:=by
  simpa only [Q₀,V,P,M,a,γ,R₀,map_add,map_mul,map_pow] using congrArg ext l₀
 have pO':P=0\/(m+1)/2+(e-i)<=ord x P:=by simpa only [add_sub_assoc] using pO
 have polar:=uAZc (a:=a) (p:=P) (q:=Q₀) (v:=V) (M:=M) (gamma:=γ) (R:=R₀)
  x aN Q₀n MN γN Rne γ0 line e i m me m0 (z0 q) vO pO' positive
 have sh:i<=e:=by
  change (e=0/\i=0)\/(e=1/\i=0)\/(e=1/\i=1) at site
  rcases site with h|h|h
  ·rw[h.1,h.2]<;>decide
  ·rw[h.1,h.2]<;>decide
  ·rw[h.1,h.2]<;>decide
 have ad:rationalOdd (a*V)=rationalOdd (a*P/Q₀)+γ*a*R₀/(f₁*g)*ext A.Q:=by
  have e:=congrArg ext a₀
  simp only[map_mul,map_add,map_div₀,<-uts] at e
  rw[mul_div_assoc a P Q₀]
  simpa only [a,V,P,Q₀,γ,R₀,f₁,g,map_add,map_mul,map_div₀] using e
 have bd:rationalOdd (b*V)=rationalOdd (b*P/Q₀)+γ*M*R₀/g*ext A.P:=by
  have e:=congrArg ext b₀
  simp only[map_mul,map_add,map_div₀,<-uts] at e
  rw[mul_div_assoc b P Q₀]
  simpa only [b,V,P,Q₀,γ,M,R₀,g,map_add,map_mul,map_div₀] using e
 have pay:=uADk x aN Q₀n gn γN fN Rne Qn γ0 ad e i m sh pO' aD
 have hard:=uADk x aN Q₀n gn γN fN Rne Qn γ0 ad i i (m+2*(e-i))
  le_rfl (pO'.imp_right (by intro hp;clear*-hp;omega)) aD
 rw[show (m+2*(e-i)+1)/2=(m+1)/2+(e-i) by clear*-m e i;omega,
  show ord x Q₀-((m+1)/2+(e-i))-ord x a=ord x Q₀-(m+1)/2-ord x a-e+i by ring] at hard
 have payB (Pn:A.P≠0):=
  uARh x bN Q₀n MN gn γN Rne ((_root_.map_ne_zero ext).mpr Pn) γ0 bd e i m me
   pO' bD
 have factor:α+h=2*ord x f₁+ord x yf:=by
  rw[me] at abO
  unfold α h
  linarith only[abO]
 change 2*((m+1)/2)-2*i+4*udQ D x<=ord x (ext (udG p q r)) at kC
 have parity37:0 < m->α+e-i < m->(α+e-i-m)%2=0:=by
  intro pos low
  obtain ⟨vn,vo⟩:=positive pos
  change V≠0 at vn
  change ord x V=e-i-m at vo
  change rationalDerivative (a*V)=0\/0<=ord x (rationalDerivative (a*V)) at aD
  have eq:ord x (a*V)=α+e-i-m:=by rw[ord_mul x aN vn,vo];unfold α;ring
  by_contra bad
  have odd:(α+e-i-m)%2=1:=by clear*-bad;omega
  have v:=uq2 x (mul_ne_zero aN vn) (by rw[eq];exact odd)
  rcases aD with h|h
  ·exact v.1 h
  ·rw[v.2,eq] at h
   clear*-low h
   omega
 have pole66:e=1->i=0->α=1->∀ j:ℤ,h=4*j->2*j<m->m<=1:=by
  intro en iz ao j ho jm
  by_contra! large
  have hn:ord x b=1+4*j:=by unfold h at ho;clear*-en ho;omega
  obtain ⟨vn,vo⟩:=positive (by clear*-large;omega)
  change V≠0 at vn
  change ord x V=e-i-m at vo
  have even:(2-m)%2=0:=by
   by_cases mx:m=2
   ·rw[mx];decide
   have hh:=parity37 (by clear*-large;omega) (by clear*-en iz ao mx large;omega)
   clear*-en iz ao hh;omega
  refine uAl2 x (m:=m) (j:=j) aN bN MN Rne vn Hnorm Hform ao hn
   (me.trans en) (by clear*-en iz vo;omega) ?_ jm even
  rcases cO with cz|cg
  ·exact .inl cz
  ·right
   change 3*(e-i)<=ord x cY at cg
   clear*-en iz cg;omega
 have pair72:e=1->i=0->∀ j:ℤ,ord x f₁=2*j->m<=α\/2*m<=h:=by
  intro en iz j oj
  by_contra! bad
  have pos:0<m:=by change 0<=α at a0;clear*-bad a0;omega
  obtain ⟨vn,vo⟩:=positive pos
  change V≠0 at vn
  change ord x V=e-i-m at vo
  have hn:ord x b=1+h:=by unfold h;clear*-en;omega
  have even:(α+1-m)%2=0:=by
   by_cases stop:α+1=m
   ·rw[stop,sub_self];decide
   have pa:=parity37 pos (by clear*-en iz bad stop;omega)
   clear*-en iz pa;omega
  have pair:α+h=4*j\/α+h=4*j+1:=by
   have bo2:ord x yf=0\/ord x yf=1:=bo _ yp
   clear*-factor oj bo2;omega
  refine uAjV x (m:=m) (j:=j) (α:=α) (h:=h) aN bN MN Rne vn Hnorm Hform rfl hn
   (me.trans en) (by clear*-en iz vo;omega) ?_ bad.2 even pair
  rcases cO with cz|cg
  ·exact .inl cz
  ·right
   change 3*(e-i)<=ord x cY at cg
   clear*-en iz cg;omega
 have right41:=uBEz x M R₀ T₀ MN Rne Tne e piBound me
  (by clear*-site;omega) Wn Wl To
 have sharp41:0< ord x g->m+i-e<=α+2*ord x (ext A.Q):=by
  intro gp
  let d:=ext (planeMap A.layer.den)
  have dn:d≠0:=(_root_.map_ne_zero ext).mpr (nz _ A.layer.den_ne)
  have loc:M*d^4=γ^4*yf+g^4:=by
   have l:Ndom*A.layer.den^4=(C A.gamma)^4*A.Y+A.G^4:=A.layer.locator
   simpa only [M,d,γ,yf,g,map_mul,map_add,map_pow] using congrArg (fun w=>ext (planeMap w)) l
  have d0:=z0 A.layer.den
  have mpos:=z0 Ndom
  have unit:ord x d=0:=uBBx x M γ yf d g MN γN yn dn gn loc mpos γ0 d0 (bo _ yp) gp
  have dq:rationalDerivative (M*f₁)=(ext A.Q)^2:=by
   dsimp only[M,f₁,NativeAlphaData.Q]
   rw[<-map_mul,uh8,<-map_pow]
   rfl
  have mf0:0<=ord x M+ord x f₁:=by
   have hy:ord x yf=0\/ord x yf=1:=bo _ yp
   have hb:0<=ord x b:=z0 _
   have hm:0<=ord x M:=mpos
   change 0<=ord x a at a0
   clear*-abO hy hb hm a0
   omega
  by_cases mp:0< m
  ·obtain ⟨vn,vo⟩:=positive mp
   change V≠0 at vn
   change ord x V=e-i-m at vo
   have da:0<=ord x (rationalDerivative (a*V)):=by
    rcases aD with h|h
    ·change rationalDerivative (a*V)=0 at h
     rw[h,uli]
    exact h
   rw[Hform] at Hnorm
   have h:=uBBy x a b cY M γ R₀ T₀ Q₀ P V g yf d f₁ (ext A.Q)
    aN MN fN dn Qn ab loc qR Hnorm line dq a0 mpos γ0.ge (z0 _) (z0 _) d0 mf0 da vn
   rw[unit,vo] at h
   unfold α
   clear*-h
   omega
  ·have hq:0<=2*ord x (ext A.Q):=by
    have h:0<=ord x (rationalDerivative (M*f₁)):=by
     by_cases h:rationalDerivative (M*f₁)=0
     ·rw[h,uli]
     have low:=ugV x (mul_ne_zero MN fN) h
     rw[ord_mul _ MN fN] at low
     clear*-low mf0
     omega
    rw[dq,ord_pow _ Qn] at h
    exact h
   clear*-mp sh a0 hq
   omega
 refine ⟨e,m,piBound,⟨site,parity37,a0,bh,factor,qOrd,m0,mθ,?_,uC,bo _ yp,bo _ y1p,z0 _,f₂Ord,q₁Ord,
  polar.2,polar.1,pay,rfl,To,cb⟩,hard,right41,sharp41,me,payB,?_,pole66,pair72,?_,?_⟩
 ·linarith only[kC]
 ·intro en
  have order:ord x M=1:=me.trans en
  have loc₀:Ndom*A.layer.den^4=(C A.gamma)^4*A.Y+A.G^4:=A.layer.locator
  have loc₁:Ndom*B.den^4=(C A.gamma)^4*alphaY (C A.eta) B.num B.den+(A.secondG B)^4:=B.locator
  exact ⟨u41 x A.gamma A.gamma_ne A.layer.den A.Y A.G yp
   (fun z=>gn (by dsimp only[g];rw[z,map_zero,map_zero])) loc₀ order,
   u41 x A.gamma A.gamma_ne B.den _ _ y1p g₁n loc₁ order⟩
 ·let d:=ext (planeMap A.layer.den)
  have dn:d≠0:=(_root_.map_ne_zero ext).mpr (nz _ A.layer.den_ne)
  have loc:M*d^4=γ^4*yf+g^4:=by
   have l:Ndom*A.layer.den^4=(C A.gamma)^4*A.Y+A.G^4:=A.layer.locator
   simpa only [M,d,γ,yf,g,map_mul,map_add,map_pow] using congrArg (fun w=>ext (planeMap w)) l
  have d0:=z0 A.layer.den
  have mpos:=z0 Ndom
  have dq:rationalDerivative (M*f₁)=(ext A.Q)^2:=by
   dsimp only[M,f₁,NativeAlphaData.Q]
   rw[<-map_mul,uh8,<-map_pow]
   rfl
  have mf0:0<=ord x M+ord x f₁:=by
   have hy:ord x yf=0\/ord x yf=1:=bo _ yp
   have hb:0<=ord x b:=z0 _
   have hm:0<=ord x M:=mpos
   change 0<=ord x a at a0
   clear*-abO hy hb hm a0
   omega
  change ord x M=e at me
  change 0<=ord x a at a0
  have sd: -i<=ord x f₂+2*ord x zd:=by
   have zy:=bo _ yp
   have zz:=bo _ y1p
   have z0d:0<=ord x zd:=z0 _
   change -i<=ord x b-e at bh
   change ord x f₁=2*ord x f₂+ord x Y₁ at f₂Ord
   change ord x yf=0\/ord x yf=1 at zy
   change ord x Y₁=0\/ord x Y₁=1 at zz
   clear*-abO f₂Ord zy zz a0 me bh site z0d
   omega
  refine ⟨sd,?_,?_⟩
  ·change 0<=e+ord x f₁+2*ord x d
   change 0<=ord x d at d0
   clear*-d0 mf0 me
   omega
  ·intro mp
   obtain ⟨vn,vo⟩:=positive mp
   change V≠0 at vn
   change ord x V=e-i-m at vo
   have da:0<=ord x (rationalDerivative (a*V)):=by
    rcases aD with h|h
    ·change rationalDerivative (a*V)=0 at h
     rw[h,uli]
    exact h
   rw[Hform] at Hnorm
   have strong:=uC8I x a b cY M γ R₀ T₀ Q₀ P V g yf d f₁ (ext A.Q)
    aN MN fN dn Qn ab loc qR Hnorm line dq a0 mpos γ0.ge mf0 da vn e i m vo me site mp pO' cO
   rw[q₁Ord] at strong
   exact strong
 ·exact uAjD s p q r qn p2 q2 r2 R T norm x y e m me m0 mθ positive
end
end ProximityPrize.SubmissionBinaryLower.ubQ
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open Polynomial ubl ubY ucB ucP
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
open ucs
set_option maxHeartbeats 1800000
set_option maxRecDepth 6400
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "L" =>AlgebraicClosure K
local notation "E" =>FractionRing K[X]
local notation "G" =>FractionRing L[X]
local notation "jK" =>(algebraMap K L)
local notation "ext" =>(extend jK)
local notation "∂" =>rationalDerivative
local notation "deg" =>spatialDegree
attribute [local irreducible] Ndom
def ulQ (e y f g h b z P d:ℤ) (nz:Prop):Prop:=
 Tri e (y-4*b) (4*(g-b))/\
 Tri e (f-4*z) (4*(h-z))/\
 (nz->Tri (y-4*b) (f-4*z) (2*(P-d)-4*b-4*z))
private theorem uA3V (x:L) {M γ y b g:G}
 (mn:M≠0) (gn:γ≠0) (yn:y≠0) (bn:b≠0) (hn:g≠0) (go:ord x γ=0)
 (e:M*b^4=γ^4*y+g^4):
 Tri (ord x M) (ord x y-4*ord x b) (4*(ord x g-ord x b)):=by
 have q:=triangle (mul_ne_zero (pow_ne_zero 4 gn) yn) (pow_ne_zero 4 hn)
  (mul_ne_zero mn (pow_ne_zero 4 bn)) e.symm x
 rw[ord_mul x (pow_ne_zero 4 gn) yn,ord_mul x mn (pow_ne_zero 4 bn),
  ord_pow x gn,ord_pow x bn,ord_pow x hn,go] at q
 unfold Tri at *
 omega
private theorem uCTS (x:L) {M γ y f b z g h C:G} {P d:ℤ}
 (gn:γ≠0) (yn:y≠0) (fn:f≠0) (bn:b≠0) (zn:z≠0) (cn:C≠0) (go:ord x γ=0)
 (e:M*b^4=γ^4*y+g^4) (j:M*z^4=γ^4*f+h^4) (l:C=g*z+h*b) (p:P=d+2*ord x C):
 Tri (ord x y-4*ord x b) (ord x f-4*ord x z) (2*(P-d)-4*ord x b-4*ord x z):=by
 have rel:y*z^4+f*b^4=C^4 / γ^4:=by
  apply (eq_div_iff (pow_ne_zero 4 gn)).2
  rw[l,show (g*z+h*b)^4=(g*z)^4+(h*b)^4 from add_pow_char_pow _ _ 2 2,mul_pow,mul_pow]
  linear_combination -z^4*e-b^4*j+(M*b^4*z^4-g^4*z^4-h^4*b^4)*CharTwo.two_eq_zero (R:=G)
 have q:=triangle (mul_ne_zero yn (pow_ne_zero 4 zn)) (mul_ne_zero fn (pow_ne_zero 4 bn))
  (div_ne_zero (pow_ne_zero 4 cn) (pow_ne_zero 4 gn)) rel x
 rw[ord_mul x yn (pow_ne_zero 4 zn),ord_mul x fn (pow_ne_zero 4 bn),
  ord_div x (pow_ne_zero 4 cn) (pow_ne_zero 4 gn),
  ord_pow x zn,ord_pow x bn,ord_pow x cn,ord_pow x gn,go] at q
 unfold Tri at *
 omega
def uoL (o l g h y z R T P d U:ℤ):Prop:=
 Tri (2*(z+R)) (2*(h+T)) (2*U)/\
 Tri (-l-o+2*z-2*y) (2*T+P-d-2*y) (2*U)/\
 Tri (-l-o+2*h-2*g) (2*R+P-d-2*g) (2*U)/\
 Tri (P-d) (2*(g+z)) (2*(h+y))
private theorem uAm4 {u v w:G} (x:L) (un:u≠0) (vn:v≠0) (wn:w≠0) (e:u+v=w)
 (r s t q:ℤ) (ur:r+q=2*ord x u) (vs:s+q=2*ord x v) (wt:t+q=2*ord x w):
 Tri r s t:=by
 have r0:=triangle un vn wn e x
 unfold Tri at *
 omega
private theorem uCRT (x:L) {R T g h y z C P V W:G} {d o l:ℤ}
 (rn:R≠0) (tn:T≠0) (gn:g≠0) (hn:h≠0) (yn:y≠0) (zn:z≠0) (cn:C≠0)
 (vn:V≠0) (wn:W≠0) (ef:V=y*R+g*T) (es:W=z*R+h*T)
 (ec:g*z+h*y=C) (ep:ord x P=d+2*ord x C) (ev: -l=o+2*ord x V):
 uoL o l (ord x g) (ord x h) (ord x y) (ord x z) (ord x R) (ord x T) (ord x P) d (ord x W):=by
 have ev1:z*V+C*T=y*W:=by
  rw[ef,es,<-ec]
  linear_combination (g*z*T)*CharTwo.two_eq_zero (R:=G)
 have ev2:h*V+C*R=g*W:=by
  rw[ef,es,<-ec]
  linear_combination (h*y*R)*CharTwo.two_eq_zero (R:=G)
 refine ⟨?_,?_,?_,?_⟩
 ·apply uAm4 x (mul_ne_zero zn rn) (mul_ne_zero hn tn) wn es.symm _ _ _ 0
  ·rw[ord_mul x zn rn,add_zero]
  ·rw[ord_mul x hn tn,add_zero]
  ·rw[add_zero]
 ·apply uAm4 x (mul_ne_zero zn vn) (mul_ne_zero cn tn) (mul_ne_zero yn wn) ev1 _ _ _ (2*ord x y)
  ·rw[ord_mul x zn vn];omega
  ·rw[ord_mul x cn tn];omega
  ·rw[ord_mul x yn wn];omega
 ·apply uAm4 x (mul_ne_zero hn vn) (mul_ne_zero cn rn) (mul_ne_zero gn wn) ev2 _ _ _ (2*ord x g)
  ·rw[ord_mul x hn vn];omega
  ·rw[ord_mul x cn rn];omega
  ·rw[ord_mul x gn wn];omega
 ·have u:=triangle (mul_ne_zero gn zn) (mul_ne_zero hn yn) cn ec x
  rw[ord_mul x gn zn,ord_mul x hn yn] at u
  unfold Tri at *
  omega
private theorem nz₂ (p:K[X]) (pn:p≠0):planeMap p≠0:=
 fun z=>pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
private theorem cop {D:ubN} {s:ubh D}
 {p q:K[X]} {R T:E} (A:NativeAlphaData s p q R T):
 IsCoprime A.G A.layer.den:=by
 obtain ⟨u,v,h⟩:=A.layer.coprime
 let inv:=C A.gamma⁻¹
 have unit:inv*C A.gamma=1:=by
  unfold inv
  rw[<-C_mul,inv_mul_cancel₀ A.gamma_ne,map_one]
 refine ⟨u*inv,v-u*inv*A.nu,?_⟩
 unfold NativeAlphaData.G alphaG
 calc
  _=u*(inv*C A.gamma)*A.layer.num+v*A.layer.den:=by ring
  _=_:=by rw[unit,mul_one,h]
private theorem Fwu (x:L) (p q:K[X]) (pn:p≠0) (qn:q≠0)
 (h:IsCoprime p q):ord x (ext (planeMap p))=0\/ord x (ext (planeMap q))=0:=by
 rw[ucj,ucj]
 by_contra! bad
 have pm:=(Polynomial.map_ne_zero_iff (jK).injective).mpr pn
 have qm:=(Polynomial.map_ne_zero_iff (jK).injective).mpr qn
 have pr:(p.map jK).eval x=0:=(rootMultiplicity_pos pm).mp (by omega)
 have qr:(q.map jK).eval x=0:=(rootMultiplicity_pos qm).mp (by omega)
 obtain ⟨u,v,e⟩:=h
 have eq:=congrArg (fun z:K[X] =>(z.map jK).eval x) e
 simp only[Polynomial.map_mul,Polynomial.map_add,Polynomial.map_one,eval_add,
  eval_mul,eval_one,pr,qr,mul_zero,add_zero] at eq
 exact zero_ne_one eq
theorem VgJ {D:ubN} {s:ubh D}
 {p q:K[X]} {R T:E} (A:NativeAlphaData s p q R T)
 (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
 (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0) (r:K[X])
 (p2:p^2=(D.gj 2*D.gj 0).derivative)
 (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
 (Rn:R≠0) (Tn:T≠0) (Φn:A.secondPhi B≠0)
 (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
  (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
 (Gnz:A.secondG B≠0) (Qnz:A.Q≠0)
 (cap:∀ i,D.k i<=3)
 (primitive:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0\/
  D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) (x:L) {c:Tag} {v l:G} (h:Pass A r c v l):
 ∃ e m π₀:ℤ,ord x (ext (planeMap Ndom))=e/\
  (e=1->ucY D x=0->ord x (ext (planeMap (D.gj 2)))=1->
   ∀ j:ℤ,ord x (ext (planeMap (D.gj 1)))-e=4*j->2*j<m->m<=1)/\
  (e=1->ucY D x=0->∀ j:ℤ,ord x (ext A.layer.next)=2*j->
   m<=ord x (ext (planeMap (D.gj 2)))\/2*m<=ord x (ext (planeMap (D.gj 1)))-e)/\uoO (ord x (ext (planeMap (D.gj 2)))) e (ucY D x) m
   (ord x (ext A.layer.next)) (ord x (ext B.next)) (ord x (ext (planeMap (A.secondG B))))
   (ord x (ext (planeMap A.layer.den))) (ord x (ext (planeMap B.den)))/\
  ulQ e (ord x (ext (planeMap A.Y))) (ord x (ext (planeMap (alphaY (C A.eta) B.num B.den))))
   (ord x (ext (planeMap A.G))) (ord x (ext (planeMap (A.secondG B))))
   (ord x (ext (planeMap A.layer.den))) (ord x (ext (planeMap B.den))) (ord x (ext A.P)) (ord x (ext B.next)) (A.P≠0)/\
  (A.P≠0->uoL (ord x (ext A.layer.next)) (-ord x (ext (ud5 s q r)))
   (ord x (ext (planeMap A.G))) (ord x (ext (planeMap (A.secondG B))))
   (ord x (ext (planeMap A.layer.den))) (ord x (ext (planeMap B.den)))
   (ord x (ext R)) (ord x (ext T)) (ord x (ext A.P)) (ord x (ext B.next)) (ord x (ext (A.secondPhi B))))/\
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
 obtain ⟨e,m,piBound,data,sharp,right41,sharper,me,pay,node,pole66,pair72,pol74,boost⟩:=uCZd A B p0 bn qn r p2 q2 r2
  Rn Tn Φn norm Gnz Qnz cap primitive x
 have phin:=(_root_.map_ne_zero ext).mpr (A.phi_ne r p0 p2 q2 r2 norm)
 have ueq:=congrArg ext (A.shifted_eq r p2 q2 r2 norm)
 rw[map_mul,map_pow] at ueq
 have uord:=congrArg (ord x) ueq
 rw[ord_mul x ((_root_.map_ne_zero ext).mpr A.layer.next_ne) (pow_ne_zero 2 phin),ord_pow x phin] at uord
 have bs:=u0v D x
 have fact:=data.second_factor
 have src:=data.second_source
 have g0:0<=ord x (ext (planeMap A.G)):=by rw[ucj];positivity
 have par:(-ord x (ext (ud5 s q r)))%2=
  ord x (ext (planeMap (alphaY (C A.eta) B.num B.den))):=by
  clear*-fact src uord
  omega
 have Gn:ext (planeMap A.G)≠0:=(_root_.map_ne_zero ext).mpr (nz₂ _
  (fun z =>qn ((IsFractionRing.injective K[X] E) (by
   have h:planeMap q=A.layer.next*(planeMap A.G)^2:=A.layer.wronskian
   rw[h,z,map_zero,zero_pow (by decide:(2:ℕ)≠0),mul_zero]))))
 have h0:0<=udQ D x:=by unfold udQ;split<;>decide
 have te:ord x (ext T)+(ord x (ext (udG p q r))-4*udQ D x)+
  3*ucY D x>=0:=by
  have low:=u7t s p0 bn p q r qn p2 q2 r2 R T Tn norm cap x
  change max 0 (-ord x (ext T))+4*udQ D x<=
   ord x (ext (udG p q r))+3*ucY D x at low
  clear*-low
  omega
 have g1:0<=ord x (ext (planeMap (A.secondG B))):=by rw[ucj];positivity
 have h1:udQ D x+ucY D x<=1:=by
  unfold ucY
  split
  ·rename_i low
   obtain ⟨j,hj,hx⟩:=Finset.mem_map.mp low
   have l:=(Finset.mem_filter.mp hj).2
   rw[upg D j x hx.symm,if_neg (by omega)]
   decide
  ·unfold udQ;split<;>decide
 have he:udQ D x<=e:=by
  rw[<-me]
  by_cases n:∃ j:I,x=jK (BinaryIRSProfile.domain j)
  ·rw[ulo x n]
   unfold udQ;split<;>decide
  rw[usX x n,u6F D x n]
 refine ⟨e,m,piBound,me,pole66,pair72,pol74,?_,?_,⟨data,bs,g0,g1,node,par,le_max_left _ _,boost,h0,h1,he,
  te,right41,uAVx A qn r p2 q2 r2 Rn x,sharp,sharper,
  by rw[ucj];positivity,
  Fwu x _ _ (fun z=>Gn (by rw[z,map_zero,map_zero])) A.layer.den_ne (cop A),?_,?_,?_⟩⟩
 ·have Mn:Ndom≠0:=fun z=>by
   have h:=udu
   rw[z,natDegree_zero] at h
   omega
  have mn:=(_root_.map_ne_zero ext).mpr (nz₂ _ Mn)
  have gn:=(_root_.map_ne_zero ext).mpr (nz₂ _ (C_ne_zero.mpr A.gamma_ne))
  have Yn:ext (planeMap A.Y)≠0:=(_root_.map_ne_zero ext).mpr (nz₂ _ (uic A.layer.coprime).ne_zero)
  have Fn:ext (planeMap (alphaY (C A.eta) B.num B.den))≠0:=(_root_.map_ne_zero ext).mpr (nz₂ _ (uic B.coprime).ne_zero)
  have Bn:=(_root_.map_ne_zero ext).mpr (nz₂ _ A.layer.den_ne)
  have Zn:=(_root_.map_ne_zero ext).mpr (nz₂ _ B.den_ne)
  have eq₁:Ndom*A.layer.den^4=(C A.gamma)^4*A.Y+A.G^4:=A.layer.locator
  have eq₂:Ndom*B.den^4=(C A.gamma)^4*alphaY (C A.eta) B.num B.den+(A.secondG B)^4:=B.locator
  have u:=congrArg ext (congrArg planeMap eq₁)
  have w:=congrArg ext (congrArg planeMap eq₂)
  simp only[map_add,map_mul,map_pow] at u w
  rw[<-me]
  refine ⟨uA3V x mn gn Yn Bn Gn (uiZ x A.gamma) u,
   uA3V x mn gn Fn Zn ((_root_.map_ne_zero ext).mpr (nz₂ _ Gnz)) (uiZ x A.gamma) w,?_⟩
  intro pn
  have cross:=congrArg ext (A.cross_eq B)
  simp only[map_mul,map_pow] at cross
  have cn:ext (planeMap (A.cross B))≠0:=by
   intro eq0
   rw[eq0,zero_pow (by decide:(2:ℕ)≠0),mul_zero] at cross
   exact (_root_.map_ne_zero ext).mpr pn cross
  have lc:=congrArg ext (congrArg planeMap (A.uAEZ B))
  simp only[map_add,map_mul] at lc
  refine uCTS x gn Yn Fn Bn Zn (mul_ne_zero gn cn) (uiZ x A.gamma) u w lc ?_
  rw[cross,ord_mul x ((_root_.map_ne_zero ext).mpr B.next_ne) (pow_ne_zero _ cn),ord_pow x cn,
   ord_mul x gn cn,uiZ x A.gamma,zero_add]
  rfl
 ·intro pn
  have cross:=congrArg ext (A.cross_eq B)
  simp only[map_mul,map_pow] at cross
  have cn:ext (planeMap (A.cross B))≠0:=by
   intro w
   rw[w,zero_pow (by decide:(2:ℕ)≠0),mul_zero] at cross
   exact (_root_.map_ne_zero ext).mpr pn cross
  have gn:=(_root_.map_ne_zero ext).mpr (nz₂ _ (C_ne_zero.mpr A.gamma_ne))
  have lc:=congrArg ext (congrArg planeMap (A.uAEZ B))
  simp only[map_add,map_mul] at lc
  refine uCRT x ((_root_.map_ne_zero ext).mpr Rn) ((_root_.map_ne_zero ext).mpr Tn) Gn
   ((_root_.map_ne_zero ext).mpr (nz₂ _ Gnz))
   ((_root_.map_ne_zero ext).mpr (nz₂ _ A.layer.den_ne))
   ((_root_.map_ne_zero ext).mpr (nz₂ _ B.den_ne)) (mul_ne_zero gn cn)
   phin ((_root_.map_ne_zero ext).mpr Φn) ?_ ?_ lc.symm ?_ ?_
  ·simp only[NativeAlphaData.phi,map_add,map_mul]
  ·simp only[NativeAlphaData.secondPhi,map_add,map_mul]
  ·rw[cross,ord_mul x ((_root_.map_ne_zero ext).mpr B.next_ne) (pow_ne_zero _ cn),ord_pow x cn,
    ord_mul x gn cn,uiZ x A.gamma,zero_add]
   rfl
  ·clear*-uord;omega
 ·intro k
  have Pzero:=h.same.mp k
  obtain ⟨u,un,hd,_,Gprop,Yprop,phiProp⟩:=A.u1t B Pzero
  have uN:=(_root_.map_ne_zero ext).mpr (nz₂ _ (C_ne_zero.mpr un))
  have u0:ord x (ext (planeMap (C u)))=0:=uiZ x u
  have Yn:ext (planeMap A.Y)≠0:=(_root_.map_ne_zero ext).mpr (nz₂ _ (uic A.layer.coprime).ne_zero)
  have gEq:ord x (ext (planeMap A.G))=ord x (ext (planeMap (A.secondG B))):=by
   rw[Gprop,map_mul,map_mul,ord_mul x uN Gn,u0,zero_add]
  have yEq:ord x (ext (planeMap A.Y))=ord x (ext (planeMap (alphaY (C A.eta) B.num B.den))):=by
   rw[Yprop,map_mul,map_mul,map_pow,map_pow,ord_mul x (pow_ne_zero _ uN) Yn,ord_pow x uN,u0,mul_zero,zero_add]
  have phiEq:ord x (ext (A.secondPhi B))=ord x (ext A.phi):=by
   rw[phiProp,map_mul,ord_mul x uN phin,u0,zero_add]
  have rel: -ord x (ext (ud5 s q r))<=
   2*max 0 (-ord x (ext (A.secondPhi B)))-ord x (ext A.layer.next):=by clear*-uord phiEq;omega
  refine ⟨gEq,yEq,rel,?_,by intro hp;clear*-phiEq uord hp;omega,?_⟩
  ·intro i0 m0 a3 h1 z1
   have f:=data.factor
   have so:=data.source
   have wr:=data.wronskian
   have pol:=data.polar_lower
   apply uAXp s p0 p q r qn p2 q2 r2 R T Rn norm primitive x a3 <;>
    clear*-g0 i0 m0 a3 h1 z1 rel f so wr pol<;>omega
  rw[hd,map_mul,map_mul,ord_mul x uN ((_root_.map_ne_zero ext).mpr (nz₂ _ A.layer.den_ne)),u0,zero_add]
 ·intro k
  have Pn:A.P≠0:=fun z=>Bool.false_ne_true (k.symm.trans (h.same.mpr z))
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
  have pos:0<=ord x (ext (planeMap (A.cross B))):=by rw[ucj];positivity
  have nn:=A.uAEa bn x Pn
  have f0:=(A.u15 bn x).1
  have pe:(ord x (ext A.P)+ord x (ext B.next))%2=0:=by clear*-order;omega
  have ps:0<=ord x (ext A.P)+ord x (ext B.next):=by
   have low:0<=ucY D x/\ucY D x<=1:=by
    unfold ucY;split<;>omega
   clear*-fact f0 nn src pe low
   omega
  have pd:ord x (ext B.next)<=ord x (ext A.P):=by clear*-order pos;omega
  exact ⟨pd,ps,pe,pay Pn⟩
 rw[sub_add_cancel];exact h.atSite x
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
set_option Elab.async false
set_option linter.all false
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60.Wall77
open CutSumF ubP.Trace75
set_option autoImplicit false
set_option maxHeartbeats 15000000
set_option maxRecDepth 32000
structure Site where
 C:ℤ
 E:ℤ
 G:ℤ
 H:ℤ
 K:ℤ
 L:ℤ
 Pay:ℤ
 R:ℤ
 S:ℤ
 T:ℤ
 U:ℤ
 yVal:ℤ
 a:ℤ
 aa:ℤ
 b:ℤ
 bb:ℤ
 d:ℤ
 e:ℤ
 f:ℤ
 fee:ℤ
 g:ℤ
 h:ℤ
 i:ℤ
 j:ℤ
 ly:ℤ
 m:ℤ
 sec:ℤ
 v:ℤ
 w:ℤ
theorem cl0 {s:Site} (h:((((((((((((((((((0+(68*(2*s.K)))+((-265)*s.H))+266*s.i)+((-13)*s.b))+((-11)*s.L))+((-40)*(s.a%2)))+168*s.aa)+3*s.T)+84*s.v)+((-103)*s.S))+((-3)*s.R))+6*s.w)+5*s.j)+88*s.d)+48*s.a)+(1*(if ((s.e=0)/\(s.a=1)/\(s.h > 0)) then 1 else 0:ℤ)))+(1*(if ((s.E=1)/\(((s.a ≠ 1))\/((s.h ≠ 0)))) then 1 else 0:ℤ))) < 0)):0<=((-1)+(((-266)*s.i)+(13*s.b+(265*s.H+(((-8)*s.a)+(((-168)*s.aa)+(((-5)*s.j)+(((-88)*s.d)+(((-136)*s.K)+(11*s.L+(3*s.R+(((-3)*s.T)+(103*s.S+(((-80)*(s.a/2))+(((-84)*s.v)+(((-6)*s.w)+(((-1)*(if ((s.e=0)/\(s.a=1)/\(s.h > 0)) then 1 else 0:ℤ))+((-1)*(if ((s.E=1)/\(((s.a ≠ 1))\/((s.h ≠ 0)))) then 1 else 0:ℤ)))))))))))))))))))\/False:=by split_ifs at * <;> omega
theorem cl1 (s:Site):((-1)+s.a) < 0\/(1+((-1)*s.a)) < 0\/s.h < 0\/((-1)*s.h) < 0\/0<=(if ((s.E=1)/\(((s.a ≠ 1))\/((s.h ≠ 0)))) then 1 else 0:ℤ)\/False:=by split_ifs at * <;> omega
theorem cl2 (s:Site):0<=((-1)*s.E)\/0<=((-2)+s.E)\/0<=((-1)*s.h)\/0<=((-1)+(if ((s.E=1)/\(((s.a ≠ 1))\/((s.h ≠ 0)))) then 1 else 0:ℤ))\/False:=by split_ifs at * <;> omega
theorem cl3 (s:Site):0<=((-1)*s.E)\/0<=((-2)+s.E)\/0<=(1+((-1)*s.a))\/0<=((-1)+(if ((s.E=1)/\(((s.a ≠ 1))\/((s.h ≠ 0)))) then 1 else 0:ℤ))\/False:=by split_ifs at * <;> omega
theorem cl4 (s:Site):((-1)*s.E) < 0\/0<=(if ((s.E=1)/\(((s.a ≠ 1))\/((s.h ≠ 0)))) then 1 else 0:ℤ)\/False:=by split_ifs at * <;> omega
theorem cl5 (s:Site):((-2)+s.E) < 0\/0<=(if ((s.E=1)/\(((s.a ≠ 1))\/((s.h ≠ 0)))) then 1 else 0:ℤ)\/False:=by split_ifs at * <;> omega
theorem cl6 (s:Site):0<=((-1)+((-1)*s.e))\/((-1)*s.e) < 0\/((-1)+s.a) < 0\/(1+((-1)*s.a)) < 0\/0<=((-1)*s.h)\/0<=((-1)+(if ((s.e=0)/\(s.a=1)/\(s.h > 0)) then 1 else 0:ℤ))\/False:=by split_ifs at * <;> omega
theorem cl7 (s:Site):0<=(1+((-1)*s.a))\/0<=(if ((s.e=0)/\(s.a=1)/\(s.h > 0)) then 1 else 0:ℤ)\/False:=by split_ifs at * <;> omega
theorem cl8 (s:Site):0<=((-1)+s.a)\/0<=(if ((s.e=0)/\(s.a=1)/\(s.h > 0)) then 1 else 0:ℤ)\/False:=by split_ifs at * <;> omega
theorem cl9 (s:Site):0<=((-1)*s.e)\/0<=(if ((s.e=0)/\(s.a=1)/\(s.h > 0)) then 1 else 0:ℤ)\/False:=by split_ifs at * <;> omega
theorem cl10 (s:Site):((-1)*s.h) < 0\/0<=(if ((s.e=0)/\(s.a=1)/\(s.h > 0)) then 1 else 0:ℤ)\/False:=by split_ifs at * <;> omega
theorem cl11 (s:Site):((-1)+((-1)*s.e)) < 0\/0<=(if ((s.e=0)/\(s.a=1)/\(s.h > 0)) then 1 else 0:ℤ)\/False:=by split_ifs at * <;> omega
theorem cl12 {s:Site} (h:((((((((((25*(2*s.K-(4*s.H)))-(50*s.S))+23*s.a)+42*s.d)+4*s.j)-(23*(s.a%2)))+100*s.i)+74*s.aa)+37*s.v)>=0)):0<=(100*s.i+(((-100)*s.H)+(74*s.aa+(4*s.j+(42*s.d+(50*s.K+(((-50)*s.S)+((46*(s.a/2))+37*s.v))))))))\/False:=by omega
theorem cl13 {s:Site} (h:((((((((((0+(2*(2*s.K-(4*s.H))))+((-1)*s.L))+((-1)*s.S))+(1*(s.a%2)))+7*s.i)+((-2)*s.b))+((-1)*s.R))+2*s.H)+2*s.w)>=0)):0<=(7*s.i+(((-2)*s.b)+(((-6)*s.H)+(s.a+(4*s.K+(((-1)*s.L)+(((-1)*s.R)+(((-1)*s.S)+(((-2)*(s.a/2))+2*s.w)))))))))\/False:=by omega
theorem cl14 {s:Site} (h:((((((((((((((3*(2*s.K-(4*s.H)))-(5*s.S))+3*s.a)+6*s.d)-(1*s.j))-(4*(s.a%2)))+15*s.i)-(3*s.b))+5*s.aa)-(1*s.R))+7*s.H)+2*s.v)+2*s.w)>=0)):0<=(15*s.i+(((-3)*s.b)+(((-5)*s.H)+(((-1)*s.a)+(5*s.aa+(((-1)*s.j)+(6*s.d+(6*s.K+(((-1)*s.R)+(((-5)*s.S)+((8*(s.a/2))+(2*s.v+2*s.w))))))))))))\/False:=by omega
theorem cl15 {s:Site} (h:(((((((((3*(2*s.K-(4*s.H)))-(1*s.L))-(3*s.S))+1*s.a)+2*s.d)+10*s.i)+4*s.aa)+2*s.v)>=0)):0<=(10*s.i+(((-12)*s.H)+(s.a+(4*s.aa+(2*s.d+(6*s.K+(((-1)*s.L)+(((-3)*s.S)+2*s.v))))))))\/False:=by omega
theorem cl16 {s:Site} (h:(((((((((2*(2*s.K-(4*s.H)))-(1*s.L))+(1*(s.a%2)))+8*s.i)-(1*s.b))+4*s.aa)+1*s.T)+2*s.v)>=0)):0<=(8*s.i+(((-1)*s.b)+(((-8)*s.H)+(s.a+(4*s.aa+(4*s.K+(((-1)*s.L)+(s.T+(((-2)*(s.a/2))+2*s.v)))))))))\/False:=by omega
theorem cl17 {s:Site} (h:((((((((((2*s.K-(4*s.H))-s.L)+s.a)+2*s.d)-s.j)-(s.a%2))+4*s.i)+4*s.aa)+2*s.v)>=0)):0<=(4*s.i+(((-4)*s.H)+(4*s.aa+(((-1)*s.j)+(2*s.d+(2*s.K+(((-1)*s.L)+((2*(s.a/2))+2*s.v))))))))\/False:=by omega
theorem cl18 {s:Site} (h:((((((((((((((46*(2*s.K-(4*s.H)))-(28*s.L))-(20*s.S))+20*s.a)+40*s.d)-(20*s.j))-(8*(s.a%2)))+148*s.i)+74*s.aa)-(8*s.R))+16*s.H)+37*s.v)+16*s.w)>=0)):0<=(148*s.i+(((-168)*s.H)+(12*s.a+(74*s.aa+(((-20)*s.j)+(40*s.d+(92*s.K+(((-28)*s.L)+(((-8)*s.R)+(((-20)*s.S)+((16*(s.a/2))+(37*s.v+16*s.w))))))))))))\/False:=by omega
theorem cl19 {s:Site} (h:(((((((((((((((21*(2*s.K-(4*s.H)))-(13*s.L))-(6*s.S))+11*s.a)+24*s.d)-(13*s.j))-(7*(s.a%2)))+70*s.i)+36*s.aa)-(2*s.R))+4*s.H)+2*s.T)+18*s.v)+4*s.w)>=0)):0<=(70*s.i+(((-80)*s.H)+(4*s.a+(36*s.aa+(((-13)*s.j)+(24*s.d+(42*s.K+(((-13)*s.L)+(((-2)*s.R)+(2*s.T+(((-6)*s.S)+((14*(s.a/2))+(18*s.v+4*s.w)))))))))))))\/False:=by omega
theorem cl20 {s:Site} (h:(((s.g-s.aa)-(2*((((((s.j+s.g)+s.aa)-s.a)-s.R)/2)%2)))<=s.v)):0<=(((-1)*s.g)+(s.aa+(s.v+((2*(((((s.j+s.g)+s.aa)-s.a)-s.R)/2))+((-4)*((((((s.j+s.g)+s.aa)-s.a)-s.R)/2)/2))))))\/False:=by omega
theorem cl21 (s:Site):0<=(1+(((-1)*(((((s.j+s.g)+s.aa)-s.a)-s.R)/2))+(2*((((((s.j+s.g)+s.aa)-s.a)-s.R)/2)/2))))\/False:=by omega
theorem cl22 {s:Site} (h:(((((s.g-s.aa)-((((s.j+s.g)+s.aa)-s.a)-s.R))+((s.K-s.a)-(2*s.R)))-(2*((((s.K-s.a)-(2*s.R))/2)%2)))<=s.v)):0<=(2*s.aa+(s.j+(((-1)*s.K)+(s.R+(s.v+((2*(((s.K-s.a)-(2*s.R))/2))+((-4)*((((s.K-s.a)-(2*s.R))/2)/2))))))))\/False:=by omega
theorem cl23 {s:Site} (h:((-(((((s.K-s.a)-(2*s.R))/2)+(((((s.j+2*s.g)+s.T)-s.a)-(2*s.R))/2))%2))<=s.w)):0<=((((s.K-s.a)-(2*s.R))/2)+((((((s.j+2*s.g)+s.T)-s.a)-(2*s.R))/2)+(((-2)*(((((s.K-s.a)-(2*s.R))/2)+(((((s.j+2*s.g)+s.T)-s.a)-(2*s.R))/2))/2))+s.w)))\/False:=by omega
theorem cl24 (s:Site):0<=(1+(((-1)*(((s.K-s.a)-(2*s.R))/2))+(2*((((s.K-s.a)-(2*s.R))/2)/2))))\/False:=by omega
theorem cl25 (s:Site):0<=(1+(((-1)*(((s.K-s.a)-(2*s.R))/2))+(((-1)*(((((s.j+2*s.g)+s.T)-s.a)-(2*s.R))/2))+(2*(((((s.K-s.a)-(2*s.R))/2)+(((((s.j+2*s.g)+s.T)-s.a)-(2*s.R))/2))/2)))))\/False:=by omega
theorem cl26 {s:Site} (h:(((s.g-s.aa)-((s.g-s.aa)%4))<=s.v)):0<=(((-4)*((s.g-s.aa)/4))+s.v)\/False:=by omega
theorem cl27 (s:Site):0<=(3+(((-1)*s.g)+(s.aa+(4*((s.g-s.aa)/4)))))\/False:=by omega
theorem cl28 {s:Site} (h:(((((((((15*(2*s.K-(4*s.H)))-(20*s.S))+3*s.a)+6*s.d)+2*s.j)-(s.a%2))+50*s.i)-(2*s.b))>=0)):0<=(25*s.i+(((-1)*s.b)+(((-30)*s.H)+(s.a+(s.j+(3*s.d+(15*s.K+(((-10)*s.S)+(s.a/2)))))))))\/False:=by omega
theorem cl29 (s:Site):0<=(1+(((-1)*s.a)+(2*(s.a/2))))\/False:=by omega
theorem cl30 (s:Site):0<=(s.a+((-2)*(s.a/2)))\/False:=by omega
theorem cl31 {s:Site} (h:((s.S > 0)->(s.L=(2*s.S-s.j)))):0<=((-1)*s.S)\/0<=(s.j+(s.L+((-2)*s.S)))\/False:=by omega
theorem cl32 {s:Site} (h:(s.L<=(2*s.S-s.j))):0<=(((-1)*s.j)+(((-1)*s.L)+2*s.S))\/False:=by omega
theorem cl33 {s:Site} (h:(s.yVal=s.f)):0<=(((-1)*s.yVal)+s.f)\/False:=by omega
theorem cl34 {s:Site} (h:(s.yVal=s.f)):0<=(s.yVal+((-1)*s.f))\/False:=by omega
theorem cl35 {s:Site} (h:(s.g=s.G)):0<=(s.g+((-1)*s.G))\/False:=by omega
theorem cl36 {s:Site} (h:(((((((s.j+2*s.g)+s.T)-s.a)-(2*s.R))=((((s.j+s.g)+s.aa)-s.a)-s.R))/\(((((s.j+2*s.g)+s.T)-s.a)-(2*s.R))<=s.ly))\/((((((s.j+s.g)+s.aa)-s.a)-s.R)=s.ly)/\(((((s.j+s.g)+s.aa)-s.a)-s.R)<=((((s.j+2*s.g)+s.T)-s.a)-(2*s.R))))\/((((((s.j+2*s.g)+s.T)-s.a)-(2*s.R))=s.ly)/\(((((s.j+2*s.g)+s.T)-s.a)-(2*s.R))<=((((s.j+s.g)+s.aa)-s.a)-s.R))))):0<=(s.a+(((-2)*s.g)+(((-1)*s.j)+(2*s.R+(((-1)*s.T)+s.ly)))))\/0<=(s.a+(((-1)*s.g)+(((-1)*s.aa)+(((-1)*s.j)+(s.R+s.ly)))))\/False:=by omega
theorem cl37 {s:Site} (h:(((((((s.j+2*s.g)+s.T)-s.a)-(2*s.R))=((((s.j+s.g)+s.aa)-s.a)-s.R))/\(((((s.j+2*s.g)+s.T)-s.a)-(2*s.R))<=s.ly))\/((((((s.j+s.g)+s.aa)-s.a)-s.R)=s.ly)/\(((((s.j+s.g)+s.aa)-s.a)-s.R)<=((((s.j+2*s.g)+s.T)-s.a)-(2*s.R))))\/((((((s.j+2*s.g)+s.T)-s.a)-(2*s.R))=s.ly)/\(((((s.j+2*s.g)+s.T)-s.a)-(2*s.R))<=((((s.j+s.g)+s.aa)-s.a)-s.R))))):0<=(s.g+(((-1)*s.aa)+(((-1)*s.R)+s.T)))\/0<=(((-1)*s.a)+(2*s.g+(s.j+(((-2)*s.R)+(s.T+((-1)*s.ly))))))\/False:=by omega
theorem cl38 {s:Site} (h:(((((s.K-s.a)-(2*s.R))=s.ly)/\(((s.K-s.a)-(2*s.R))<=0))\/((s.ly=0)/\(s.ly<=((s.K-s.a)-(2*s.R))))\/((((s.K-s.a)-(2*s.R))=0)/\(((s.K-s.a)-(2*s.R))<=s.ly)))):0<=(s.a+(((-1)*s.K)+(2*s.R+s.ly)))\/0<=s.ly\/False:=by omega
theorem cl39 {s:Site} (h:(2*s.ly=((((s.j+2*s.g)-s.L)-(2*s.a))-(4*s.R)))):0<=(((-2)*s.a)+(2*s.g+(s.j+(((-1)*s.L)+(((-4)*s.R)+((-2)*s.ly))))))\/False:=by omega
theorem cl40 {s:Site} (h:(2*s.ly=((((s.j+2*s.g)-s.L)-(2*s.a))-(4*s.R)))):0<=(2*s.a+(((-2)*s.g)+(((-1)*s.j)+(s.L+(4*s.R+2*s.ly)))))\/False:=by omega
theorem cl41 {s:Site} (h:(((s.T+(2*s.K-(4*s.H)))+3*s.i)>=0)):0<=(3*s.i+(((-4)*s.H)+(2*s.K+s.T)))\/False:=by omega
theorem cl42 {s:Site} (h:(((s.b=1)/\((s.a=0)\/(s.m > 0)))->((s.m+1)<=((2*s.K-(4*s.H))+2*s.i)))):0<=((-1)*s.b)\/0<=((-2)+s.b)\/s.a < 0\/0<=((-1)+s.a)\/0<=((-1)+(2*s.i+(((-4)*s.H)+(((-1)*s.m)+2*s.K))))\/False:=by omega
theorem cl43 {s:Site} (h:(((s.b=1)/\((s.a=0)\/(s.m > 0)))->((s.m+1)<=((2*s.K-(4*s.H))+2*s.i)))):0<=((-1)*s.b)\/0<=((-2)+s.b)\/0<=((-1)*s.m)\/0<=((-1)+(2*s.i+(((-4)*s.H)+(((-1)*s.m)+2*s.K))))\/False:=by omega
theorem cl44 {s:Site} (h:((s.g > 0)->(((s.m+s.i)-s.e)<=(s.a+(2*(s.d+2*s.G)))))):0<=((-1)*s.g)\/0<=(((-1)*s.i)+(s.e+(s.a+(4*s.G+(2*s.d+((-1)*s.m))))))\/False:=by omega
theorem cl45 {s:Site} (h:(((((s.j+s.g)-s.a)-s.R)-(((if ((((((s.j+2*s.g)-((s.m+1)/2))-s.a)-s.e)+s.i)<=0) then 0 else (((((s.j+2*s.g)-((s.m+1)/2))-s.a)-s.e)+s.i):ℤ)+1)/2))<=(s.d+2*s.G))):0<=(s.a+(((-1)*s.g)+(2*s.G+(((-1)*s.j)+(s.d+(s.R+(((if ((((((s.j+2*s.g)-((s.m+1)/2))-s.a)-s.e)+s.i)<=0) then 0 else (((((s.j+2*s.g)-((s.m+1)/2))-s.a)-s.e)+s.i):ℤ)+1)/2)))))))\/False:=by split_ifs at * <;> omega
theorem cl46 (s:Site):0<=(1+((if ((((((s.j+2*s.g)-((s.m+1)/2))-s.a)-s.e)+s.i)<=0) then 0 else (((((s.j+2*s.g)-((s.m+1)/2))-s.a)-s.e)+s.i):ℤ)+((-2)*(((if ((((((s.j+2*s.g)-((s.m+1)/2))-s.a)-s.e)+s.i)<=0) then 0 else (((((s.j+2*s.g)-((s.m+1)/2))-s.a)-s.e)+s.i):ℤ)+1)/2))))\/False:=by split_ifs at * <;> omega
theorem cl47 (s:Site):0<=((-1)+(s.i+(((-1)*s.e)+(((-1)*s.a)+(2*s.g+(s.j+((-1)*((s.m+1)/2))))))))\/0<=((-1)*(if ((((((s.j+2*s.g)-((s.m+1)/2))-s.a)-s.e)+s.i)<=0) then 0 else (((((s.j+2*s.g)-((s.m+1)/2))-s.a)-s.e)+s.i):ℤ))\/False:=by split_ifs at * <;> omega
theorem cl48 (s:Site):((-1)+(s.i+(((-1)*s.e)+(((-1)*s.a)+(2*s.g+(s.j+((-1)*((s.m+1)/2)))))))) < 0\/0<=(s.i+(((-1)*s.e)+(((-1)*s.a)+(2*s.g+(s.j+(((-1)*((s.m+1)/2))+((-1)*(if ((((((s.j+2*s.g)-((s.m+1)/2))-s.a)-s.e)+s.i)<=0) then 0 else (((((s.j+2*s.g)-((s.m+1)/2))-s.a)-s.e)+s.i):ℤ))))))))\/False:=by split_ifs at * <;> omega
theorem cl49 {s:Site} (h:(4*s.T>=((-(max (s.a+3*s.i) (max ((4*s.m+4*s.i)-s.e) (((2*s.m+s.a)+2*s.i)-s.h))))-1))):0<=(1+(4*s.T+(max (s.a+3*s.i) (max ((4*s.m+4*s.i)-s.e) (((2*s.m+s.a)+2*s.i)-s.h)))))\/False:=by omega
theorem cl50 (s:Site):0<=(3*s.i+(s.a+((-1)*(max (s.a+3*s.i) (max ((4*s.m+4*s.i)-s.e) (((2*s.m+s.a)+2*s.i)-s.h))))))\/0<=((max ((4*s.m+4*s.i)-s.e) (((2*s.m+s.a)+2*s.i)-s.h))+((-1)*(max (s.a+3*s.i) (max ((4*s.m+4*s.i)-s.e) (((2*s.m+s.a)+2*s.i)-s.h)))))\/False:=by omega
theorem cl51 (s:Site):0<=(4*s.i+(((-1)*s.e)+(4*s.m+((-1)*(max ((4*s.m+4*s.i)-s.e) (((2*s.m+s.a)+2*s.i)-s.h))))))\/0<=(2*s.i+(s.a+(((-1)*s.h)+(2*s.m+((-1)*(max ((4*s.m+4*s.i)-s.e) (((2*s.m+s.a)+2*s.i)-s.h)))))))\/False:=by omega
theorem cl52 (s:Site):0<=(((-4)*s.i)+(s.e+(((-4)*s.m)+(max ((4*s.m+4*s.i)-s.e) (((2*s.m+s.a)+2*s.i)-s.h)))))\/False:=by omega
theorem cl53 {s:Site} (h:(((s.e=(s.yVal-(4*s.aa)))/\(s.e<=(4*(s.g-s.aa))))\/(((s.yVal-(4*s.aa))=(4*(s.g-s.aa)))/\((s.yVal-(4*s.aa))<=s.e))\/((s.e=(4*(s.g-s.aa)))/\(s.e<=(s.yVal-(4*s.aa)))))):0<=(((-1)*s.e)+(((-4)*s.aa)+s.yVal))\/0<=(((-4)*s.g)+s.yVal)\/False:=by omega
theorem cl54 {s:Site} (h:((s.E=1)->(s.a>=1))):0<=((-1)*s.E)\/0<=((-2)+s.E)\/0<=((-1)+s.a)\/False:=by omega
theorem cl55 {s:Site} (h:((s.e=1)->((s.yVal=(if (s.g > 0) then 1 else 0:ℤ))/\(s.f=(if (s.G > 0) then 1 else 0:ℤ))))):0<=((-1)*s.e)\/(1+((-1)*s.e)) < 0\/0<=(s.yVal+((-1)*(if (s.g > 0) then 1 else 0:ℤ)))\/False:=by split_ifs at * <;> omega
theorem cl56 (s:Site):0<=((-1)*s.g)\/0<=((-1)+(if (s.g > 0) then 1 else 0:ℤ))\/False:=by split_ifs at * <;> omega
theorem cl57 {s:Site} (h:(((min ((s.m+1)/2) ((s.j+2*s.g)-s.m))-s.i)<=(s.a+2*s.R))):0<=(s.i+(s.a+(2*s.R+((-1)*(min ((s.m+1)/2) ((s.j+2*s.g)-s.m))))))\/False:=by omega
theorem cl58 (s:Site):0<=(((-1)*((s.m+1)/2))+(min ((s.m+1)/2) ((s.j+2*s.g)-s.m)))\/0<=(((-2)*s.g)+(((-1)*s.j)+(s.m+(min ((s.m+1)/2) ((s.j+2*s.g)-s.m)))))\/False:=by omega
theorem cl59 {s:Site} (h:((((s.j+2*s.g)-s.m) < ((s.m+1)/2))->(((((s.j+2*s.g)-s.m)-s.i)-s.a)=2*s.R))):0<=(2*s.g+(s.j+(((-1)*s.m)+((-1)*((s.m+1)/2)))))\/0<=(s.i+(s.a+(((-2)*s.g)+(((-1)*s.j)+(s.m+2*s.R)))))\/False:=by omega
theorem cl60 {s:Site} (h:((((s.j+2*s.g)-s.m) < ((s.m+1)/2))->(((((s.j+2*s.g)-s.m)-s.i)-s.a)=2*s.R))):0<=(2*s.g+(s.j+(((-1)*s.m)+((-1)*((s.m+1)/2)))))\/0<=(((-1)*s.i)+(((-1)*s.a)+(2*s.g+(s.j+(((-1)*s.m)+((-2)*s.R))))))\/False:=by omega
theorem cl61 {s:Site} (h:(s.L<=((if ((2*s.m-(s.j+2*s.g))<=0) then 0 else (2*s.m-(s.j+2*s.g)):ℤ)+2*s.i))):0<=(2*s.i+(((-1)*s.L)+(if ((2*s.m-(s.j+2*s.g))<=0) then 0 else (2*s.m-(s.j+2*s.g)):ℤ)))\/False:=by split_ifs at * <;> omega
theorem cl62 (s:Site):0<=((-1)+(((-2)*s.g)+(((-1)*s.j)+2*s.m)))\/0<=((-1)*(if ((2*s.m-(s.j+2*s.g))<=0) then 0 else (2*s.m-(s.j+2*s.g)):ℤ))\/False:=by split_ifs at * <;> omega
theorem cl63 (s:Site):((-1)+(((-2)*s.g)+(((-1)*s.j)+2*s.m))) < 0\/0<=(((-2)*s.g)+(((-1)*s.j)+(2*s.m+((-1)*(if ((2*s.m-(s.j+2*s.g))<=0) then 0 else (2*s.m-(s.j+2*s.g)):ℤ)))))\/False:=by split_ifs at * <;> omega
theorem cl64 {s:Site} (h:(((2*((s.m+1)/2))-(2*s.i))<=2*s.K)):0<=(s.i+(((-1)*((s.m+1)/2))+s.K))\/False:=by omega
theorem cl65 (s:Site):0<=(((-1)*s.m)+(2*((s.m+1)/2)))\/False:=by omega
theorem cl66 {s:Site} (h:(s.m<=(2*(s.j+2*s.g)))):0<=(4*s.g+(2*s.j+((-1)*s.m)))\/False:=by omega
theorem cl67 {s:Site} (h:(s.m>=0)):0<=s.m\/False:=by omega
theorem cl68 {s:Site} (h:(s.j=(2*s.d+s.f))):0<=(s.f+(((-1)*s.j)+2*s.d))\/False:=by omega
theorem cl69 {s:Site} (h:(s.j=(2*s.d+s.f))):0<=(((-1)*s.f)+(s.j+((-2)*s.d)))\/False:=by omega
theorem cl70 {s:Site} (h:((s.a+s.h)=(2*s.j+s.yVal))):0<=(((-1)*s.a)+(((-1)*s.h)+(s.yVal+2*s.j)))\/False:=by omega
theorem cl71 {s:Site} (h:((s.a+s.h)=(2*s.j+s.yVal))):0<=(s.a+(s.h+(((-1)*s.yVal)+((-2)*s.j))))\/False:=by omega
theorem cl72 {s:Site} (h:(s.yVal<=1)):0<=(1+((-1)*s.yVal))\/False:=by omega
theorem cl73 {s:Site} (h:(s.yVal>=0)):0<=s.yVal\/False:=by omega
theorem cl74 {s:Site} (h:(s.aa>=0)):0<=s.aa\/False:=by omega
theorem cl75 {s:Site} (h:(s.g>=0)):0<=s.g\/False:=by omega
theorem cl76 {s:Site} (h:(s.h>=(-s.i))):0<=(s.i+s.h)\/False:=by omega
theorem cl77 {s:Site} (h:(s.a>=0)):0<=s.a\/False:=by omega
theorem cl78 {s:Site} (h:(s.e<=1)):0<=(1+((-1)*s.e))\/False:=by omega
theorem cl79 {s:Site} (h:(((s.i+s.H)+s.E)<=s.e)):0<=(((-1)*s.i)+(((-1)*s.H)+(((-1)*s.E)+s.e)))\/False:=by omega
theorem cl80 {s:Site} (h:(s.E>=0)):0<=s.E\/False:=by omega
theorem cl81 {s:Site} (h:(s.H>=0)):0<=s.H\/False:=by omega
theorem cl82 {s:Site} (h:(s.b<=s.i)):0<=(s.i+((-1)*s.b))\/False:=by omega
theorem cl83 {s:Site} (h:((((((((((((((((((((0+((-25)*s.h))+(1354*(2*s.K)))+((-5242)*s.H))+5438*s.i)+((-222)*s.b))+((-123)*s.L))+((-2400)*s.S))+((-1084)*(s.a%2)))+((-50)*s.R))+100*s.w)+1150*s.a)+2244*s.d)+95*s.j)+3837*s.aa)+1823*s.v)+((-50)*s.E))+(74*(if ((s.E=1)/\(((s.a ≠ 1))\/((s.h ≠ 0)))) then 1 else 0:ℤ)))+(48*(if ((s.e=0)/\(s.a=1)/\(s.h > 0)) then 1 else 0:ℤ)))+50*s.bb) < 0)):0<=((-1)+(((-5438)*s.i)+(222*s.b+(5242*s.H+(50*s.E+(((-66)*s.a)+(25*s.h+(((-3837)*s.aa)+(((-50)*s.bb)+(((-95)*s.j)+(((-2244)*s.d)+(((-2708)*s.K)+(123*s.L+(50*s.R+(2400*s.S+(((-2168)*(s.a/2))+(((-1823)*s.v)+(((-100)*s.w)+(((-74)*(if ((s.E=1)/\(((s.a ≠ 1))\/((s.h ≠ 0)))) then 1 else 0:ℤ))+((-48)*(if ((s.e=0)/\(s.a=1)/\(s.h > 0)) then 1 else 0:ℤ)))))))))))))))))))))\/False:=by split_ifs at * <;> omega
theorem cl84 (s:Site):0<=((-1)+s.a)\/((-1)+(if ((s.e=0)/\(s.a=1)/\(s.h > 0)) then 1 else 0:ℤ)) < 0\/False:=by split_ifs at * <;> omega
theorem cl85 (s:Site):((-1)*s.E) < 0\/((-1)+(if ((s.E=1)/\(((s.a ≠ 1))\/((s.h ≠ 0)))) then 1 else 0:ℤ)) < 0\/False:=by split_ifs at * <;> omega
theorem cl86 (s:Site):((-2)+s.E) < 0\/((-1)+(if ((s.E=1)/\(((s.a ≠ 1))\/((s.h ≠ 0)))) then 1 else 0:ℤ)) < 0\/False:=by split_ifs at * <;> omega
theorem cl87 {s:Site} (h:((((((((((13*(2*s.K-(4*s.H)))-(20*s.S))+6*s.a)+12*s.d)-(4*(s.a%2)))+52*s.i)-(8*s.b))+16*s.bb)+8*s.v)>=0)):0<=(26*s.i+(((-4)*s.b)+(((-26)*s.H)+(s.a+(8*s.bb+(6*s.d+(13*s.K+(((-10)*s.S)+((4*(s.a/2))+4*s.v)))))))))\/False:=by omega
theorem cl88 {s:Site} (h:(((((((((((3*(2*s.K-(4*s.H)))-s.L)-(3*s.S))+2*s.a)+2*s.d)-(3*(s.a%2)))+13*s.i)-s.b)+6*s.bb)+3*s.v)>=0)):0<=(13*s.i+(((-1)*s.b)+(((-12)*s.H)+(((-1)*s.a)+(6*s.bb+(2*s.d+(6*s.K+(((-1)*s.L)+(((-3)*s.S)+((6*(s.a/2))+3*s.v))))))))))\/False:=by omega
theorem cl89 {s:Site} (h:((((((((((((10*(2*s.K-(4*s.H)))-(7*s.L))-s.S)+4*s.a)+9*s.d)-(7*s.j))-(2*(s.a%2)))+39*s.i)-(6*s.b))+10*s.bb)+5*s.v)>=0)):0<=(39*s.i+(((-6)*s.b)+(((-40)*s.H)+(2*s.a+(10*s.bb+(((-7)*s.j)+(9*s.d+(20*s.K+(((-7)*s.L)+(((-1)*s.S)+((4*(s.a/2))+5*s.v)))))))))))\/False:=by omega
theorem cl90 {s:Site} (h:(((((((((((((10*(2*s.K-(4*s.H)))-(2*s.L))-(10*s.S))+3*s.a)+6*s.d)-(2*s.j))-(s.a%2))+34*s.i)-(2*s.b))+4*s.bb)+2*s.v)+s.H)>=0)):0<=(34*s.i+(((-2)*s.b)+(((-39)*s.H)+(2*s.a+(4*s.bb+(((-2)*s.j)+(6*s.d+(20*s.K+(((-2)*s.L)+(((-10)*s.S)+((2*(s.a/2))+2*s.v)))))))))))\/False:=by omega
theorem cl91 {s:Site} (h:(((((((((3*(2*s.K-(4*s.H)))-(5*s.S))+1*s.a)+3*s.d)+1*s.j)+12*s.i)+2*s.aa)+1*s.v)>=0)):0<=(12*s.i+(((-12)*s.H)+(s.a+(2*s.aa+(s.j+(3*s.d+(6*s.K+(((-5)*s.S)+s.v))))))))\/False:=by omega
theorem cl92 {s:Site} (h:(((((((((1*(2*s.K-(4*s.H)))-(1*s.L))+1*s.a)+6*s.d)-(2*s.j))+7*s.i)+2*s.aa)+1*s.v)>=0)):0<=(7*s.i+(((-4)*s.H)+(s.a+(2*s.aa+(((-2)*s.j)+(6*s.d+(2*s.K+(((-1)*s.L)+s.v))))))))\/False:=by omega
theorem cl93 {s:Site} (h:(((((s.g-s.aa)-((((s.j+s.g)+s.aa)-s.a)-s.R))+s.ly)-(2*((s.ly/2)%2)))<=s.v)):0<=(((-1)*s.a)+(2*s.aa+(s.j+(((-1)*s.R)+(((-1)*s.ly)+(s.v+((2*(s.ly/2))+((-4)*((s.ly/2)/2)))))))))\/False:=by omega
theorem cl94 {s:Site} (h:((((-(((((s.K-s.a)-(2*s.R))/2)+(((((s.j+2*s.g)+s.T)-s.a)-(2*s.R))/2))%2))<=s.w)\/((((((((s.j+s.g)+s.aa)-s.a)-s.R)/2)-(s.ly/2))-(((s.R-s.T)/2)%2))<=s.w))/\((((-((((s.K-s.a)-(2*s.R))/2)%2))-(s.ly/2))<=s.w)\/((((((((s.j+s.g)+s.aa)-s.a)-s.R)/2)-(s.ly/2))-(((s.g-s.aa)/2)%2))<=s.w))/\((((-((s.ly/2)%2))-(((s.K-s.a)-(2*s.R))/2))<=s.w)\/((((((((s.j+s.g)+s.aa)-s.a)-s.R)/2)-(s.ly/2))-(((s.g-s.aa)/2)%2))<=s.w))/\(((-((((((s.K-s.a)-(2*s.R))/2)+(((((s.j+2*s.g)+s.T)-s.a)-(2*s.R))/2))+((s.R-s.T)/2))%2))<=s.w)\/((((((((s.j+2*s.g)+s.T)-s.a)-(2*s.R))/2)-(s.ly/2))-(((s.R-s.T)/2)%2))<=s.w))/\(((-((((((s.K-s.a)-(2*s.R))/2)+(s.ly/2))+((s.g-s.aa)/2))%2))<=s.w)\/((((((((s.j+2*s.g)+s.T)-s.a)-(2*s.R))/2)-(s.ly/2))-(((s.g-s.aa)/2)%2))<=s.w)))):0<=((((s.K-s.a)-(2*s.R))/2)+((s.ly/2)+(s.w+((-2)*((((s.K-s.a)-(2*s.R))/2)/2)))))\/0<=(((s.g-s.aa)/2)+((s.ly/2)+(((-1)*(((((s.j+s.g)+s.aa)-s.a)-s.R)/2))+(s.w+((-2)*(((s.g-s.aa)/2)/2))))))\/False:=by omega
theorem cl95 (s:Site):0<=(1+(((-1)*(s.ly/2))+(2*((s.ly/2)/2))))\/False:=by omega
theorem cl96 (s:Site):0<=(1+(((-1)*((s.g-s.aa)/2))+(2*(((s.g-s.aa)/2)/2))))\/False:=by omega
theorem cl97 (s:Site):0<=(((s.g-s.aa)/2)+((-2)*(((s.g-s.aa)/2)/2)))\/False:=by omega
theorem cl98 (s:Site):0<=((((s.K-s.a)-(2*s.R))/2)+((-2)*((((s.K-s.a)-(2*s.R))/2)/2)))\/False:=by omega
theorem cl99 {s:Site} (h:((((((s.j+s.g)+s.aa)-s.a)-s.R)%2)=0)):0<=(s.a+(((-1)*s.g)+(((-1)*s.aa)+(((-1)*s.j)+(s.R+(2*(((((s.j+s.g)+s.aa)-s.a)-s.R)/2)))))))\/False:=by omega
theorem cl100 (s:Site):0<=(((-1)*s.a)+(s.g+(s.aa+(s.j+(((-1)*s.R)+((-2)*(((((s.j+s.g)+s.aa)-s.a)-s.R)/2)))))))\/False:=by omega
theorem cl101 {s:Site} (h:((((((s.j+2*s.g)+s.T)-s.a)-(2*s.R))%2)=0)):0<=(s.a+(((-2)*s.g)+(((-1)*s.j)+(2*s.R+(((-1)*s.T)+(2*(((((s.j+2*s.g)+s.T)-s.a)-(2*s.R))/2)))))))\/False:=by omega
theorem cl102 (s:Site):0<=(((-1)*s.a)+(2*s.g+(s.j+(((-2)*s.R)+(s.T+((-2)*(((((s.j+2*s.g)+s.T)-s.a)-(2*s.R))/2)))))))\/False:=by omega
theorem cl103 {s:Site} (h:((s.ly%2)=0)):0<=(((-1)*s.ly)+(2*(s.ly/2)))\/False:=by omega
theorem cl104 (s:Site):0<=(s.ly+((-2)*(s.ly/2)))\/False:=by omega
theorem cl105 {s:Site} (h:((((s.K-s.a)-(2*s.R))%2)=0)):0<=(s.a+(((-1)*s.K)+(2*s.R+(2*(((s.K-s.a)-(2*s.R))/2)))))\/False:=by omega
theorem cl106 (s:Site):0<=(((-1)*s.a)+(s.K+(((-2)*s.R)+((-2)*(((s.K-s.a)-(2*s.R))/2)))))\/False:=by omega
theorem cl107 {s:Site} (h:(((s.g-s.aa)%2)=0)):0<=(((-1)*s.g)+(s.aa+(2*((s.g-s.aa)/2))))\/False:=by omega
theorem cl108 (s:Site):0<=(s.g+(((-1)*s.aa)+((-2)*((s.g-s.aa)/2))))\/False:=by omega
theorem cl109 {s:Site} (h:(((s.R-s.T)%4)=0)):0<=(((-1)*s.R)+(s.T+(4*((s.R-s.T)/4))))\/False:=by omega
theorem cl110 (s:Site):0<=(s.R+(((-1)*s.T)+((-4)*((s.R-s.T)/4))))\/False:=by omega
theorem cl111 {s:Site} (h:(s.aa=s.bb)):0<=(((-1)*s.aa)+s.bb)\/False:=by omega
theorem cl112 {s:Site} (h:(s.aa=s.bb)):0<=(s.aa+((-1)*s.bb))\/False:=by omega
theorem cl113 {s:Site} (h:(s.g=s.G)):0<=(((-1)*s.g)+s.G)\/False:=by omega
theorem cl114 {s:Site} (h:(((((((s.j+2*s.g)+s.T)-s.a)-(2*s.R))=((((s.j+s.g)+s.aa)-s.a)-s.R))/\(((((s.j+2*s.g)+s.T)-s.a)-(2*s.R))<=s.ly))\/((((((s.j+s.g)+s.aa)-s.a)-s.R)=s.ly)/\(((((s.j+s.g)+s.aa)-s.a)-s.R)<=((((s.j+2*s.g)+s.T)-s.a)-(2*s.R))))\/((((((s.j+2*s.g)+s.T)-s.a)-(2*s.R))=s.ly)/\(((((s.j+2*s.g)+s.T)-s.a)-(2*s.R))<=((((s.j+s.g)+s.aa)-s.a)-s.R))))):0<=(s.g+(((-1)*s.aa)+(((-1)*s.R)+s.T)))\/0<=(s.a+(((-1)*s.g)+(((-1)*s.aa)+(((-1)*s.j)+(s.R+s.ly)))))\/0<=(((-1)*s.a)+(2*s.g+(s.j+(((-2)*s.R)+(s.T+((-1)*s.ly))))))\/False:=by omega
theorem cl115 {s:Site} (h:(((((s.K-s.a)-(2*s.R))=s.ly)/\(((s.K-s.a)-(2*s.R))<=0))\/((s.ly=0)/\(s.ly<=((s.K-s.a)-(2*s.R))))\/((((s.K-s.a)-(2*s.R))=0)/\(((s.K-s.a)-(2*s.R))<=s.ly)))):0<=(s.a+(((-1)*s.K)+2*s.R))\/0<=((-1)*s.ly)\/False:=by omega
theorem cl116 {s:Site} (h:(((((s.K-s.a)-(2*s.R))=s.ly)/\(((s.K-s.a)-(2*s.R))<=0))\/((s.ly=0)/\(s.ly<=((s.K-s.a)-(2*s.R))))\/((((s.K-s.a)-(2*s.R))=0)/\(((s.K-s.a)-(2*s.R))<=s.ly)))):0<=(s.a+(((-1)*s.K)+2*s.R))\/0<=s.ly\/False:=by omega
theorem cl117 {s:Site} (h:(((((s.K-s.a)-(2*s.R))=s.ly)/\(((s.K-s.a)-(2*s.R))<=0))\/((s.ly=0)/\(s.ly<=((s.K-s.a)-(2*s.R))))\/((((s.K-s.a)-(2*s.R))=0)/\(((s.K-s.a)-(2*s.R))<=s.ly)))):0<=(s.a+(((-1)*s.K)+(2*s.R+s.ly)))\/0<=((-1)*s.ly)\/False:=by omega
theorem cl118 {s:Site} (h:(((((s.K-s.a)-(2*s.R))=s.ly)/\(((s.K-s.a)-(2*s.R))<=0))\/((s.ly=0)/\(s.ly<=((s.K-s.a)-(2*s.R))))\/((((s.K-s.a)-(2*s.R))=0)/\(((s.K-s.a)-(2*s.R))<=s.ly)))):0<=(((-1)*s.a)+(s.K+(((-2)*s.R)+((-1)*s.ly))))\/0<=(((-1)*s.a)+(s.K+((-2)*s.R)))\/False:=by omega
theorem cl119 {s:Site} (h:(((((s.K-s.a)-(2*s.R))=s.ly)/\(((s.K-s.a)-(2*s.R))<=0))\/((s.ly=0)/\(s.ly<=((s.K-s.a)-(2*s.R))))\/((((s.K-s.a)-(2*s.R))=0)/\(((s.K-s.a)-(2*s.R))<=s.ly)))):0<=(((-1)*s.a)+(s.K+(((-2)*s.R)+((-1)*s.ly))))\/0<=(s.a+(((-1)*s.K)+2*s.R))\/False:=by omega
theorem cl120 {s:Site} (h:(((((s.K-s.a)-(2*s.R))=s.ly)/\(((s.K-s.a)-(2*s.R))<=0))\/((s.ly=0)/\(s.ly<=((s.K-s.a)-(2*s.R))))\/((((s.K-s.a)-(2*s.R))=0)/\(((s.K-s.a)-(2*s.R))<=s.ly)))):0<=(((-1)*s.a)+(s.K+(((-2)*s.R)+((-1)*s.ly))))\/0<=(s.a+(((-1)*s.K)+(2*s.R+s.ly)))\/False:=by omega
theorem cl121 {s:Site} (h:((s.m > 0)->((min (if (((s.a+(min (((s.a+(3*(s.e-s.i)))+1)/2) (((((s.m+1)/2)+s.e)-s.i)+s.e)))-1)<=0) then 0 else ((s.a+(min (((s.a+(3*(s.e-s.i)))+1)/2) (((((s.m+1)/2)+s.e)-s.i)+s.e)))-1):ℤ) ((s.e+s.j)+2*s.aa))<=((((((2*(s.d+2*s.G))+2*s.aa)+s.a)+s.e)-s.i)-s.m)))):0<=((-1)*s.m)\/0<=(((-1)*s.i)+(s.e+(s.a+(4*s.G+(2*s.aa+(2*s.d+(((-1)*s.m)+((-1)*(min (if (((s.a+(min (((s.a+(3*(s.e-s.i)))+1)/2) (((((s.m+1)/2)+s.e)-s.i)+s.e)))-1)<=0) then 0 else ((s.a+(min (((s.a+(3*(s.e-s.i)))+1)/2) (((((s.m+1)/2)+s.e)-s.i)+s.e)))-1):ℤ) ((s.e+s.j)+2*s.aa))))))))))\/False:=by split_ifs at * <;> omega
theorem cl122 (s:Site):0<=(((-1)*(if (((s.a+(min (((s.a+(3*(s.e-s.i)))+1)/2) (((((s.m+1)/2)+s.e)-s.i)+s.e)))-1)<=0) then 0 else ((s.a+(min (((s.a+(3*(s.e-s.i)))+1)/2) (((((s.m+1)/2)+s.e)-s.i)+s.e)))-1):ℤ))+(min (if (((s.a+(min (((s.a+(3*(s.e-s.i)))+1)/2) (((((s.m+1)/2)+s.e)-s.i)+s.e)))-1)<=0) then 0 else ((s.a+(min (((s.a+(3*(s.e-s.i)))+1)/2) (((((s.m+1)/2)+s.e)-s.i)+s.e)))-1):ℤ) ((s.e+s.j)+2*s.aa)))\/0<=(((-1)*s.e)+(((-2)*s.aa)+(((-1)*s.j)+(min (if (((s.a+(min (((s.a+(3*(s.e-s.i)))+1)/2) (((((s.m+1)/2)+s.e)-s.i)+s.e)))-1)<=0) then 0 else ((s.a+(min (((s.a+(3*(s.e-s.i)))+1)/2) (((((s.m+1)/2)+s.e)-s.i)+s.e)))-1):ℤ) ((s.e+s.j)+2*s.aa)))))\/False:=by split_ifs at * <;> omega
theorem cl123 (s:Site):0<=((if (((s.a+(min (((s.a+(3*(s.e-s.i)))+1)/2) (((((s.m+1)/2)+s.e)-s.i)+s.e)))-1)<=0) then 0 else ((s.a+(min (((s.a+(3*(s.e-s.i)))+1)/2) (((((s.m+1)/2)+s.e)-s.i)+s.e)))-1):ℤ)+((-1)*(min (if (((s.a+(min (((s.a+(3*(s.e-s.i)))+1)/2) (((((s.m+1)/2)+s.e)-s.i)+s.e)))-1)<=0) then 0 else ((s.a+(min (((s.a+(3*(s.e-s.i)))+1)/2) (((((s.m+1)/2)+s.e)-s.i)+s.e)))-1):ℤ) ((s.e+s.j)+2*s.aa))))\/False:=by split_ifs at * <;> omega
theorem cl124 (s:Site):0<=((-2)+(s.a+(min (((s.a+(3*(s.e-s.i)))+1)/2) (((((s.m+1)/2)+s.e)-s.i)+s.e))))\/0<=((-1)*(if (((s.a+(min (((s.a+(3*(s.e-s.i)))+1)/2) (((((s.m+1)/2)+s.e)-s.i)+s.e)))-1)<=0) then 0 else ((s.a+(min (((s.a+(3*(s.e-s.i)))+1)/2) (((((s.m+1)/2)+s.e)-s.i)+s.e)))-1):ℤ))\/False:=by split_ifs at * <;> omega
theorem cl125 (s:Site):0<=((-2)+(s.a+(min (((s.a+(3*(s.e-s.i)))+1)/2) (((((s.m+1)/2)+s.e)-s.i)+s.e))))\/0<=(if (((s.a+(min (((s.a+(3*(s.e-s.i)))+1)/2) (((((s.m+1)/2)+s.e)-s.i)+s.e)))-1)<=0) then 0 else ((s.a+(min (((s.a+(3*(s.e-s.i)))+1)/2) (((((s.m+1)/2)+s.e)-s.i)+s.e)))-1):ℤ)\/False:=by split_ifs at * <;> omega
theorem cl126 (s:Site):((-2)+(s.a+(min (((s.a+(3*(s.e-s.i)))+1)/2) (((((s.m+1)/2)+s.e)-s.i)+s.e)))) < 0\/0<=((-1)+(s.a+((min (((s.a+(3*(s.e-s.i)))+1)/2) (((((s.m+1)/2)+s.e)-s.i)+s.e))+((-1)*(if (((s.a+(min (((s.a+(3*(s.e-s.i)))+1)/2) (((((s.m+1)/2)+s.e)-s.i)+s.e)))-1)<=0) then 0 else ((s.a+(min (((s.a+(3*(s.e-s.i)))+1)/2) (((((s.m+1)/2)+s.e)-s.i)+s.e)))-1):ℤ)))))\/False:=by split_ifs at * <;> omega
theorem cl127 (s:Site):((-2)+(s.a+(min (((s.a+(3*(s.e-s.i)))+1)/2) (((((s.m+1)/2)+s.e)-s.i)+s.e)))) < 0\/0<=(1+(((-1)*s.a)+(((-1)*(min (((s.a+(3*(s.e-s.i)))+1)/2) (((((s.m+1)/2)+s.e)-s.i)+s.e)))+(if (((s.a+(min (((s.a+(3*(s.e-s.i)))+1)/2) (((((s.m+1)/2)+s.e)-s.i)+s.e)))-1)<=0) then 0 else ((s.a+(min (((s.a+(3*(s.e-s.i)))+1)/2) (((((s.m+1)/2)+s.e)-s.i)+s.e)))-1):ℤ))))\/False:=by split_ifs at * <;> omega
theorem cl128 (s:Site):0<=(((-1)*(((s.a+(3*(s.e-s.i)))+1)/2))+(min (((s.a+(3*(s.e-s.i)))+1)/2) (((((s.m+1)/2)+s.e)-s.i)+s.e)))\/0<=(s.i+(((-2)*s.e)+(((-1)*((s.m+1)/2))+(min (((s.a+(3*(s.e-s.i)))+1)/2) (((((s.m+1)/2)+s.e)-s.i)+s.e)))))\/False:=by omega
theorem cl129 (s:Site):0<=((((s.a+(3*(s.e-s.i)))+1)/2)+((-1)*(min (((s.a+(3*(s.e-s.i)))+1)/2) (((((s.m+1)/2)+s.e)-s.i)+s.e))))\/False:=by omega
theorem cl130 (s:Site):0<=(3*s.i+(((-3)*s.e)+(((-1)*s.a)+(2*(((s.a+(3*(s.e-s.i)))+1)/2)))))\/False:=by omega
theorem cl131 (s:Site):0<=(1+(((-3)*s.i)+(3*s.e+(s.a+((-2)*(((s.a+(3*(s.e-s.i)))+1)/2))))))\/False:=by omega
theorem cl132 {s:Site} (h:((-s.i)<=(s.d+2*s.bb))):0<=(s.i+(2*s.bb+s.d))\/False:=by omega
theorem cl133 (s:Site):0<=((-1)+(s.i+(((-1)*s.e)+(((-1)*s.a)+(2*s.g+(s.j+((-1)*((s.m+1)/2))))))))\/0<=(if ((((((s.j+2*s.g)-((s.m+1)/2))-s.a)-s.e)+s.i)<=0) then 0 else (((((s.j+2*s.g)-((s.m+1)/2))-s.a)-s.e)+s.i):ℤ)\/False:=by split_ifs at * <;> omega
theorem cl134 (s:Site):((-1)+(s.i+(((-1)*s.e)+(((-1)*s.a)+(2*s.g+(s.j+((-1)*((s.m+1)/2)))))))) < 0\/0<=(((-1)*s.i)+(s.e+(s.a+(((-2)*s.g)+(((-1)*s.j)+(((s.m+1)/2)+(if ((((((s.j+2*s.g)-((s.m+1)/2))-s.a)-s.e)+s.i)<=0) then 0 else (((((s.j+2*s.g)-((s.m+1)/2))-s.a)-s.e)+s.i):ℤ)))))))\/False:=by split_ifs at * <;> omega
theorem cl135 {s:Site} (h:(((((s.j+s.g)-s.a)-s.R)-(((if ((((s.j+2*s.g)-((s.m+1)/2))-s.a)<=0) then 0 else (((s.j+2*s.g)-((s.m+1)/2))-s.a):ℤ)+1)/2))<=(s.d+2*s.G))):0<=(s.a+(((-1)*s.g)+(2*s.G+(((-1)*s.j)+(s.d+(s.R+(((if ((((s.j+2*s.g)-((s.m+1)/2))-s.a)<=0) then 0 else (((s.j+2*s.g)-((s.m+1)/2))-s.a):ℤ)+1)/2)))))))\/False:=by split_ifs at * <;> omega
theorem cl136 (s:Site):0<=(1+((if ((((s.j+2*s.g)-((s.m+1)/2))-s.a)<=0) then 0 else (((s.j+2*s.g)-((s.m+1)/2))-s.a):ℤ)+((-2)*(((if ((((s.j+2*s.g)-((s.m+1)/2))-s.a)<=0) then 0 else (((s.j+2*s.g)-((s.m+1)/2))-s.a):ℤ)+1)/2))))\/False:=by split_ifs at * <;> omega
theorem cl137 (s:Site):0<=((-1)+(((-1)*s.a)+(2*s.g+(s.j+((-1)*((s.m+1)/2))))))\/0<=((-1)*(if ((((s.j+2*s.g)-((s.m+1)/2))-s.a)<=0) then 0 else (((s.j+2*s.g)-((s.m+1)/2))-s.a):ℤ))\/False:=by split_ifs at * <;> omega
theorem cl138 (s:Site):0<=((-1)+(((-1)*s.a)+(2*s.g+(s.j+((-1)*((s.m+1)/2))))))\/0<=(if ((((s.j+2*s.g)-((s.m+1)/2))-s.a)<=0) then 0 else (((s.j+2*s.g)-((s.m+1)/2))-s.a):ℤ)\/False:=by split_ifs at * <;> omega
theorem cl139 (s:Site):((-1)+(((-1)*s.a)+(2*s.g+(s.j+((-1)*((s.m+1)/2)))))) < 0\/0<=(((-1)*s.a)+(2*s.g+(s.j+(((-1)*((s.m+1)/2))+((-1)*(if ((((s.j+2*s.g)-((s.m+1)/2))-s.a)<=0) then 0 else (((s.j+2*s.g)-((s.m+1)/2))-s.a):ℤ))))))\/False:=by split_ifs at * <;> omega
theorem cl140 (s:Site):((-1)+(((-1)*s.a)+(2*s.g+(s.j+((-1)*((s.m+1)/2)))))) < 0\/0<=(s.a+(((-2)*s.g)+(((-1)*s.j)+(((s.m+1)/2)+(if ((((s.j+2*s.g)-((s.m+1)/2))-s.a)<=0) then 0 else (((s.j+2*s.g)-((s.m+1)/2))-s.a):ℤ)))))\/False:=by split_ifs at * <;> omega
theorem cl141 {s:Site} (h:((s.S > 0)->((s.S<=(max ((-s.bb)-s.R) ((-s.G)-s.T)))/\(4*s.S<=(max ((max (s.a+3*s.i) (max ((4*s.m+4*s.i)-s.e) (((2*s.m+s.a)+2*s.i)-s.h)))-(4*s.bb)) ((-s.f)-(4*s.T))))))):0<=((-1)*s.S)\/0<=(((-1)*s.S)+(max ((-s.bb)-s.R) ((-s.G)-s.T)))\/False:=by omega
theorem cl142 (s:Site):0<=(((-4)*s.bb)+((max (s.a+3*s.i) (max ((4*s.m+4*s.i)-s.e) (((2*s.m+s.a)+2*s.i)-s.h)))+((-1)*(max ((max (s.a+3*s.i) (max ((4*s.m+4*s.i)-s.e) (((2*s.m+s.a)+2*s.i)-s.h)))-(4*s.bb)) ((-s.f)-(4*s.T))))))\/0<=(((-1)*s.f)+(((-4)*s.T)+((-1)*(max ((max (s.a+3*s.i) (max ((4*s.m+4*s.i)-s.e) (((2*s.m+s.a)+2*s.i)-s.h)))-(4*s.bb)) ((-s.f)-(4*s.T))))))\/False:=by omega
theorem cl143 (s:Site):0<=(s.f+(4*s.T+(max ((max (s.a+3*s.i) (max ((4*s.m+4*s.i)-s.e) (((2*s.m+s.a)+2*s.i)-s.h)))-(4*s.bb)) ((-s.f)-(4*s.T)))))\/False:=by omega
theorem cl144 (s:Site):0<=(4*s.bb+(((-1)*(max (s.a+3*s.i) (max ((4*s.m+4*s.i)-s.e) (((2*s.m+s.a)+2*s.i)-s.h))))+(max ((max (s.a+3*s.i) (max ((4*s.m+4*s.i)-s.e) (((2*s.m+s.a)+2*s.i)-s.h)))-(4*s.bb)) ((-s.f)-(4*s.T)))))\/False:=by omega
theorem cl145 (s:Site):0<=(((-1)*s.bb)+(((-1)*s.R)+((-1)*(max ((-s.bb)-s.R) ((-s.G)-s.T)))))\/0<=(((-1)*s.G)+(((-1)*s.T)+((-1)*(max ((-s.bb)-s.R) ((-s.G)-s.T)))))\/False:=by omega
theorem cl146 (s:Site):0<=(s.G+(s.T+(max ((-s.bb)-s.R) ((-s.G)-s.T))))\/False:=by omega
theorem cl147 (s:Site):0<=(s.bb+(s.R+(max ((-s.bb)-s.R) ((-s.G)-s.T))))\/False:=by omega
theorem cl148 {s:Site} (h:(s.S=(if ((-s.U)<=0) then 0 else (-s.U):ℤ))):0<=(((-1)*s.S)+(if ((-s.U)<=0) then 0 else (-s.U):ℤ))\/False:=by split_ifs at * <;> omega
theorem cl149 {s:Site} (h:(s.S=(if ((-s.U)<=0) then 0 else (-s.U):ℤ))):0<=(s.S+((-1)*(if ((-s.U)<=0) then 0 else (-s.U):ℤ)))\/False:=by split_ifs at * <;> omega
theorem cl150 (s:Site):0<=((-1)+((-1)*s.U))\/0<=((-1)*(if ((-s.U)<=0) then 0 else (-s.U):ℤ))\/False:=by split_ifs at * <;> omega
theorem cl151 (s:Site):((-1)+((-1)*s.U)) < 0\/0<=(s.U+(if ((-s.U)<=0) then 0 else (-s.U):ℤ))\/False:=by split_ifs at * <;> omega
theorem cl152 (s:Site):0<=(((-1)*(max ((4*s.m+4*s.i)-s.e) (((2*s.m+s.a)+2*s.i)-s.h)))+(max (s.a+3*s.i) (max ((4*s.m+4*s.i)-s.e) (((2*s.m+s.a)+2*s.i)-s.h))))\/False:=by omega
theorem cl153 {s:Site} (h:(((2*((s.m+1)/2))-(2*s.i))<=(2*s.K-(4*s.H)))):0<=(s.i+(((-2)*s.H)+(((-1)*((s.m+1)/2))+s.K)))\/False:=by omega
theorem cl154 {s:Site} (h:(((s.e=(s.f-(4*s.bb)))/\(s.e<=(4*(s.G-s.bb))))\/(((s.f-(4*s.bb))=(4*(s.G-s.bb)))/\((s.f-(4*s.bb))<=s.e))\/((s.e=(4*(s.G-s.bb)))/\(s.e<=(s.f-(4*s.bb)))))):0<=(((-1)*s.e)+(((-4)*s.bb)+s.f))\/0<=(((-4)*s.G)+s.f)\/0<=(s.e+(((-4)*s.G)+4*s.bb))\/False:=by omega
theorem cl155 {s:Site} (h:(((s.e=(s.yVal-(4*s.aa)))/\(s.e<=(4*(s.g-s.aa))))\/(((s.yVal-(4*s.aa))=(4*(s.g-s.aa)))/\((s.yVal-(4*s.aa))<=s.e))\/((s.e=(4*(s.g-s.aa)))/\(s.e<=(s.yVal-(4*s.aa)))))):0<=(((-1)*s.e)+(((-4)*s.aa)+s.yVal))\/0<=(((-4)*s.g)+s.yVal)\/0<=(s.e+(((-4)*s.g)+4*s.aa))\/False:=by omega
theorem cl156 {s:Site} (h:(((s.e=(s.yVal-(4*s.aa)))/\(s.e<=(4*(s.g-s.aa))))\/(((s.yVal-(4*s.aa))=(4*(s.g-s.aa)))/\((s.yVal-(4*s.aa))<=s.e))\/((s.e=(4*(s.g-s.aa)))/\(s.e<=(s.yVal-(4*s.aa)))))):0<=(s.e+(4*s.aa+((-1)*s.yVal)))\/0<=(((-4)*s.g)+s.yVal)\/0<=(s.e+(((-4)*s.g)+4*s.aa))\/False:=by omega
theorem cl157 {s:Site} (h:(((s.e=(s.yVal-(4*s.aa)))/\(s.e<=(4*(s.g-s.aa))))\/(((s.yVal-(4*s.aa))=(4*(s.g-s.aa)))/\((s.yVal-(4*s.aa))<=s.e))\/((s.e=(4*(s.g-s.aa)))/\(s.e<=(s.yVal-(4*s.aa)))))):0<=(((-1)*s.e)+(((-4)*s.aa)+s.yVal))\/0<=(4*s.g+((-1)*s.yVal))\/False:=by omega
theorem cl158 {s:Site} (h:(((s.e=(s.yVal-(4*s.aa)))/\(s.e<=(4*(s.g-s.aa))))\/(((s.yVal-(4*s.aa))=(4*(s.g-s.aa)))/\((s.yVal-(4*s.aa))<=s.e))\/((s.e=(4*(s.g-s.aa)))/\(s.e<=(s.yVal-(4*s.aa)))))):0<=(s.e+(4*s.aa+((-1)*s.yVal)))\/0<=(s.e+(((-4)*s.g)+4*s.aa))\/False:=by omega
theorem cl159 {s:Site} (h:(((s.e=1)/\(s.i=0)/\(s.H=0)/\(s.E=0))->(s.a=0))):0<=((-1)*s.e)\/(1+((-1)*s.e)) < 0\/s.i < 0\/0<=((-1)+s.i)\/s.H < 0\/((-1)*s.H) < 0\/s.E < 0\/((-1)*s.E) < 0\/((-1)+s.a) < 0\/False:=by omega
theorem cl160 {s:Site} (h:((s.H=1)->((s.a=1)/\(s.h>=2)))):0<=((-1)*s.H)\/0<=((-2)+s.H)\/0<=((-2)+s.h)\/False:=by omega
theorem cl161 {s:Site} (h:((s.H=1)->((s.a=1)/\(s.h>=2)))):0<=((-1)*s.H)\/0<=((-2)+s.H)\/0<=(1+((-1)*s.a))\/False:=by omega
theorem cl162 {s:Site} (h:((s.H=1)->((s.a=1)/\(s.h>=2)))):0<=((-1)*s.H)\/0<=((-2)+s.H)\/0<=((-1)+s.a)\/False:=by omega
theorem cl163 {s:Site} (h:((s.e=1)->((s.yVal=(if (s.g > 0) then 1 else 0:ℤ))/\(s.f=(if (s.G > 0) then 1 else 0:ℤ))))):0<=((-1)*s.e)\/(1+((-1)*s.e)) < 0\/0<=(((-1)*s.f)+(if (s.G > 0) then 1 else 0:ℤ))\/False:=by split_ifs at * <;> omega
theorem cl164 {s:Site} (h:((s.e=1)->((s.yVal=(if (s.g > 0) then 1 else 0:ℤ))/\(s.f=(if (s.G > 0) then 1 else 0:ℤ))))):0<=((-1)*s.e)\/(1+((-1)*s.e)) < 0\/0<=(s.f+((-1)*(if (s.G > 0) then 1 else 0:ℤ)))\/False:=by split_ifs at * <;> omega
theorem cl165 {s:Site} (h:((s.e=1)->((s.yVal=(if (s.g > 0) then 1 else 0:ℤ))/\(s.f=(if (s.G > 0) then 1 else 0:ℤ))))):0<=((-1)*s.e)\/(1+((-1)*s.e)) < 0\/0<=(((-1)*s.yVal)+(if (s.g > 0) then 1 else 0:ℤ))\/False:=by split_ifs at * <;> omega
theorem cl166 (s:Site):0<=((-1)*s.G)\/0<=(1+((-1)*(if (s.G > 0) then 1 else 0:ℤ)))\/False:=by split_ifs at * <;> omega
theorem cl167 (s:Site):0<=((-1)*s.G)\/0<=((-1)+(if (s.G > 0) then 1 else 0:ℤ))\/False:=by split_ifs at * <;> omega
theorem cl168 (s:Site):((-1)*s.G) < 0\/0<=(if (s.G > 0) then 1 else 0:ℤ)\/False:=by split_ifs at * <;> omega
theorem cl169 (s:Site):((-1)*s.G) < 0\/((-1)+(if (s.G > 0) then 1 else 0:ℤ)) < 0\/False:=by split_ifs at * <;> omega
theorem cl170 (s:Site):0<=((-1)*s.g)\/0<=(1+((-1)*(if (s.g > 0) then 1 else 0:ℤ)))\/False:=by split_ifs at * <;> omega
theorem cl171 (s:Site):((-1)*s.g) < 0\/0<=(if (s.g > 0) then 1 else 0:ℤ)\/False:=by split_ifs at * <;> omega
theorem cl172 (s:Site):((-1)*s.g) < 0\/((-1)+(if (s.g > 0) then 1 else 0:ℤ)) < 0\/False:=by split_ifs at * <;> omega
theorem cl173 {s:Site} (h:((s.G=0)\/(s.bb=0))):0<=((-1)*s.G)\/0<=((-1)*s.bb)\/False:=by omega
theorem cl174 {s:Site} (h:((s.g=0)\/(s.aa=0))):0<=((-1)*s.g)\/0<=((-1)*s.aa)\/False:=by omega
theorem cl175 (s:Site):0<=(1+(s.m+((-2)*((s.m+1)/2))))\/False:=by omega
theorem cl176 {s:Site} (h:(s.f>=0)):0<=s.f\/False:=by omega
theorem cl177 {s:Site} (h:(s.bb>=0)):0<=s.bb\/False:=by omega
theorem cl178 {s:Site} (h:(s.G>=0)):0<=s.G\/False:=by omega
theorem cl179 {s:Site} (h:(s.b>=0)):0<=s.b\/False:=by omega
theorem cl180 {s:Site} (h:(s.i>=0)):0<=s.i\/False:=by omega
theorem cl181 {s:Site} (h:((((((((((0+16*s.i)+((-12)*s.H))+((-3)*s.a))+((-4)*s.h))+15*s.j)+((-12)*s.d))+(3*(2*s.K)))+((-7)*(s.a%2)))+((-4)*s.S)) < 0)):0<=((-1)+(((-16)*s.i)+(12*s.H+(10*s.a+(4*s.h+(((-15)*s.j)+(12*s.d+(((-6)*s.K)+(4*s.S+((-14)*(s.a/2)))))))))))\/False:=by omega
theorem cl182 {s:Site} (h:((((((((9*(2*s.K-(4*s.H)))-(12*s.S))+2*s.a)+4*s.d)-(2*(s.a%2)))+30*s.i)+2*s.H)>=0)):0<=(15*s.i+(((-17)*s.H)+(2*s.d+(9*s.K+(((-6)*s.S)+(2*(s.a/2)))))))\/False:=by omega
theorem cl183 {s:Site} (h:((((((((((9*(2*s.K-(4*s.H)))-s.L)-(10*s.S))+2*s.a)+4*s.d)-s.j)-(3*(s.a%2)))+31*s.i)+3*s.H)>=0)):0<=(31*s.i+(((-33)*s.H)+(((-1)*s.a)+(((-1)*s.j)+(4*s.d+(18*s.K+(((-1)*s.L)+(((-10)*s.S)+(6*(s.a/2))))))))))\/False:=by omega
theorem cl184 {s:Site} (h:(((((((((1*(2*s.K-(4*s.H)))-(1*s.S))+1*s.a)-(2*(s.a%2)))+5*s.i)-(4*s.b))+1*s.R)+1*s.H)>=0)):0<=(5*s.i+(((-4)*s.b)+(((-3)*s.H)+(((-1)*s.a)+(2*s.K+(s.R+(((-1)*s.S)+(4*(s.a/2)))))))))\/False:=by omega
theorem cl185 (s:Site):0<=(1+(((-1)*((s.g-s.aa)/4))+(((-1)*(((s.K-s.a)-(2*s.R))/4))+(((-1)*(s.ly/4))+(2*((((((s.K-s.a)-(2*s.R))/4)+(s.ly/4))+((s.g-s.aa)/4))/2))))))\/False:=by omega
theorem cl186 (s:Site):0<=(((s.g-s.aa)/4)+((((s.K-s.a)-(2*s.R))/4)+((s.ly/4)+((-2)*((((((s.K-s.a)-(2*s.R))/4)+(s.ly/4))+((s.g-s.aa)/4))/2)))))\/False:=by omega
theorem cl187 (s:Site):0<=(1+(((-1)*((s.R-s.T)/4))+(((-1)*(((s.K-s.a)-(2*s.R))/4))+(((-1)*(((((s.j+2*s.g)+s.T)-s.a)-(2*s.R))/4))+(2*((((((s.K-s.a)-(2*s.R))/4)+(((((s.j+2*s.g)+s.T)-s.a)-(2*s.R))/4))+((s.R-s.T)/4))/2))))))\/False:=by omega
theorem cl188 (s:Site):0<=(((s.R-s.T)/4)+((((s.K-s.a)-(2*s.R))/4)+((((((s.j+2*s.g)+s.T)-s.a)-(2*s.R))/4)+((-2)*((((((s.K-s.a)-(2*s.R))/4)+(((((s.j+2*s.g)+s.T)-s.a)-(2*s.R))/4))+((s.R-s.T)/4))/2)))))\/False:=by omega
theorem cl189 (s:Site):0<=(1+(((-1)*((s.g-s.aa)/4))+(2*(((s.g-s.aa)/4)/2))))\/False:=by omega
theorem cl190 (s:Site):0<=(((s.g-s.aa)/4)+((-2)*(((s.g-s.aa)/4)/2)))\/False:=by omega
theorem cl191 (s:Site):0<=(1+(((-1)*(((s.K-s.a)-(2*s.R))/4))+(2*((((s.K-s.a)-(2*s.R))/4)/2))))\/False:=by omega
theorem cl192 (s:Site):0<=((((s.K-s.a)-(2*s.R))/4)+((-2)*((((s.K-s.a)-(2*s.R))/4)/2)))\/False:=by omega
theorem cl193 (s:Site):0<=(1+(((-1)*((s.R-s.T)/4))+(2*(((s.R-s.T)/4)/2))))\/False:=by omega
theorem cl194 (s:Site):0<=(((s.R-s.T)/4)+((-2)*(((s.R-s.T)/4)/2)))\/False:=by omega
theorem cl195 (s:Site):0<=(7+(((-1)*s.R)+(s.T+(8*((s.R-s.T)/8)))))\/False:=by omega
theorem cl196 (s:Site):0<=(s.R+(((-1)*s.T)+((-8)*((s.R-s.T)/8))))\/False:=by omega
theorem cl197 {s:Site} (h:((((((s.j+s.g)+s.aa)-s.a)-s.R)%4)=0)):0<=(s.a+(((-1)*s.g)+(((-1)*s.aa)+(((-1)*s.j)+(s.R+(4*(((((s.j+s.g)+s.aa)-s.a)-s.R)/4)))))))\/False:=by omega
theorem cl198 (s:Site):0<=(((-1)*s.a)+(s.g+(s.aa+(s.j+(((-1)*s.R)+((-4)*(((((s.j+s.g)+s.aa)-s.a)-s.R)/4)))))))\/False:=by omega
theorem cl199 {s:Site} (h:((((((s.j+2*s.g)+s.T)-s.a)-(2*s.R))%4)=0)):0<=(s.a+(((-2)*s.g)+(((-1)*s.j)+(2*s.R+(((-1)*s.T)+(4*(((((s.j+2*s.g)+s.T)-s.a)-(2*s.R))/4)))))))\/False:=by omega
theorem cl200 (s:Site):0<=(((-1)*s.a)+(2*s.g+(s.j+(((-2)*s.R)+(s.T+((-4)*(((((s.j+2*s.g)+s.T)-s.a)-(2*s.R))/4)))))))\/False:=by omega
theorem cl201 {s:Site} (h:((s.ly%4)=0)):0<=(((-1)*s.ly)+(4*(s.ly/4)))\/False:=by omega
theorem cl202 (s:Site):0<=(s.ly+((-4)*(s.ly/4)))\/False:=by omega
theorem cl203 {s:Site} (h:((((s.K-s.a)-(2*s.R))%4)=0)):0<=(s.a+(((-1)*s.K)+(2*s.R+(4*(((s.K-s.a)-(2*s.R))/4)))))\/False:=by omega
theorem cl204 (s:Site):0<=(((-1)*s.a)+(s.K+(((-2)*s.R)+((-4)*(((s.K-s.a)-(2*s.R))/4)))))\/False:=by omega
theorem cl205 {s:Site} (h:(((s.g-s.aa)%4)=0)):0<=(((-1)*s.g)+(s.aa+(4*((s.g-s.aa)/4))))\/False:=by omega
theorem cl206 (s:Site):0<=(s.g+(((-1)*s.aa)+((-4)*((s.g-s.aa)/4))))\/False:=by omega
theorem cl207 {s:Site} (h:(((((((s.j+2*s.g)+s.T)-s.a)-(2*s.R))=((((s.j+s.g)+s.aa)-s.a)-s.R))/\(((((s.j+2*s.g)+s.T)-s.a)-(2*s.R))<=s.ly))\/((((((s.j+s.g)+s.aa)-s.a)-s.R)=s.ly)/\(((((s.j+s.g)+s.aa)-s.a)-s.R)<=((((s.j+2*s.g)+s.T)-s.a)-(2*s.R))))\/((((((s.j+2*s.g)+s.T)-s.a)-(2*s.R))=s.ly)/\(((((s.j+2*s.g)+s.T)-s.a)-(2*s.R))<=((((s.j+s.g)+s.aa)-s.a)-s.R))))):0<=(s.a+(((-2)*s.g)+(((-1)*s.j)+(2*s.R+(((-1)*s.T)+s.ly)))))\/0<=(((-1)*s.a)+(s.g+(s.aa+(s.j+(((-1)*s.R)+((-1)*s.ly))))))\/False:=by omega
theorem cl208 {s:Site} (h:(((((((s.j+2*s.g)+s.T)-s.a)-(2*s.R))=((((s.j+s.g)+s.aa)-s.a)-s.R))/\(((((s.j+2*s.g)+s.T)-s.a)-(2*s.R))<=s.ly))\/((((((s.j+s.g)+s.aa)-s.a)-s.R)=s.ly)/\(((((s.j+s.g)+s.aa)-s.a)-s.R)<=((((s.j+2*s.g)+s.T)-s.a)-(2*s.R))))\/((((((s.j+2*s.g)+s.T)-s.a)-(2*s.R))=s.ly)/\(((((s.j+2*s.g)+s.T)-s.a)-(2*s.R))<=((((s.j+s.g)+s.aa)-s.a)-s.R))))):0<=(((-1)*s.g)+(s.aa+(s.R+((-1)*s.T))))\/0<=(((-1)*s.a)+(s.g+(s.aa+(s.j+(((-1)*s.R)+((-1)*s.ly))))))\/False:=by omega
theorem cl209 {s:Site} (h:(((((((s.j+2*s.g)+s.T)-s.a)-(2*s.R))=((((s.j+s.g)+s.aa)-s.a)-s.R))/\(((((s.j+2*s.g)+s.T)-s.a)-(2*s.R))<=s.ly))\/((((((s.j+s.g)+s.aa)-s.a)-s.R)=s.ly)/\(((((s.j+s.g)+s.aa)-s.a)-s.R)<=((((s.j+2*s.g)+s.T)-s.a)-(2*s.R))))\/((((((s.j+2*s.g)+s.T)-s.a)-(2*s.R))=s.ly)/\(((((s.j+2*s.g)+s.T)-s.a)-(2*s.R))<=((((s.j+s.g)+s.aa)-s.a)-s.R))))):0<=(s.g+(((-1)*s.aa)+(((-1)*s.R)+s.T)))\/0<=(s.a+(((-2)*s.g)+(((-1)*s.j)+(2*s.R+(((-1)*s.T)+s.ly)))))\/False:=by omega
theorem cl210 (s:Site):0<=(s.e+(2*s.aa+(s.j+((-1)*(min (if (((s.a+(min (((s.a+(3*(s.e-s.i)))+1)/2) (((((s.m+1)/2)+s.e)-s.i)+s.e)))-1)<=0) then 0 else ((s.a+(min (((s.a+(3*(s.e-s.i)))+1)/2) (((((s.m+1)/2)+s.e)-s.i)+s.e)))-1):ℤ) ((s.e+s.j)+2*s.aa))))))\/False:=by split_ifs at * <;> omega
theorem cl211 (s:Site):0<=(((-1)*s.i)+(2*s.e+(((s.m+1)/2)+((-1)*(min (((s.a+(3*(s.e-s.i)))+1)/2) (((((s.m+1)/2)+s.e)-s.i)+s.e))))))\/False:=by omega
theorem cl212 (s:Site):0<=(1+(((-1)*s.h)+(2*(s.h/2))))\/False:=by omega
theorem cl213 (s:Site):0<=(s.h+((-2)*(s.h/2)))\/False:=by omega
theorem cl214 {s:Site} (h:((s.L%2)=s.f)):0<=(s.f+(((-1)*s.L)+(2*(s.L/2))))\/False:=by omega
theorem cl215 (s:Site):0<=(s.L+((-2)*(s.L/2)))\/False:=by omega
theorem cl216 (s:Site):0<=(((-1)*(if ((((((s.j+2*s.g)-((s.m+1)/2))-s.a)-s.e)+s.i)<=0) then 0 else (((((s.j+2*s.g)-((s.m+1)/2))-s.a)-s.e)+s.i):ℤ))+(2*(((if ((((((s.j+2*s.g)-((s.m+1)/2))-s.a)-s.e)+s.i)<=0) then 0 else (((((s.j+2*s.g)-((s.m+1)/2))-s.a)-s.e)+s.i):ℤ)+1)/2)))\/False:=by split_ifs at * <;> omega
theorem cl217 (s:Site):0<=(((-1)*(if ((((s.j+2*s.g)-((s.m+1)/2))-s.a)<=0) then 0 else (((s.j+2*s.g)-((s.m+1)/2))-s.a):ℤ))+(2*(((if ((((s.j+2*s.g)-((s.m+1)/2))-s.a)<=0) then 0 else (((s.j+2*s.g)-((s.m+1)/2))-s.a):ℤ)+1)/2)))\/False:=by split_ifs at * <;> omega
theorem cl218 {s:Site} (h:((s.S > 0)->((s.S<=(max ((-s.bb)-s.R) ((-s.G)-s.T)))/\(4*s.S<=(max ((max (s.a+3*s.i) (max ((4*s.m+4*s.i)-s.e) (((2*s.m+s.a)+2*s.i)-s.h)))-(4*s.bb)) ((-s.f)-(4*s.T))))))):0<=((-1)*s.S)\/0<=(((-4)*s.S)+(max ((max (s.a+3*s.i) (max ((4*s.m+4*s.i)-s.e) (((2*s.m+s.a)+2*s.i)-s.h)))-(4*s.bb)) ((-s.f)-(4*s.T))))\/False:=by omega
theorem cl219 {s:Site} (h:(4*s.R>=(((-(max (s.a+3*s.i) (max ((4*s.m+4*s.i)-s.e) (((2*s.m+s.a)+2*s.i)-s.h))))-1)+s.e))):0<=(1+(((-1)*s.e)+(4*s.R+(max (s.a+3*s.i) (max ((4*s.m+4*s.i)-s.e) (((2*s.m+s.a)+2*s.i)-s.h))))))\/False:=by omega
theorem cl220 (s:Site):0<=(((-3)*s.i)+(((-1)*s.a)+(max (s.a+3*s.i) (max ((4*s.m+4*s.i)-s.e) (((2*s.m+s.a)+2*s.i)-s.h)))))\/False:=by omega
theorem cl221 (s:Site):0<=(((-2)*s.i)+(((-1)*s.a)+(s.h+(((-2)*s.m)+(max ((4*s.m+4*s.i)-s.e) (((2*s.m+s.a)+2*s.i)-s.h))))))\/False:=by omega
theorem cl222 {s:Site} (h:(((s.m > 0)/\(((s.a+s.e)-s.i) < s.m))->(((((s.a+s.e)-s.i)-s.m)%2)=0))):0<=((-1)*s.m)\/0<=(((-1)*s.i)+(s.e+(s.a+((-1)*s.m))))\/0<=(s.i+(((-1)*s.e)+(((-1)*s.a)+(s.m+(2*((((s.a+s.e)-s.i)-s.m)/2))))))\/False:=by omega
theorem cl223 (s:Site):0<=(1+(s.i+(((-1)*s.e)+(((-1)*s.a)+(s.m+(2*((((s.a+s.e)-s.i)-s.m)/2)))))))\/False:=by omega
theorem cl224 (s:Site):0<=(((-1)*s.i)+(s.e+(s.a+(((-1)*s.m)+((-2)*((((s.a+s.e)-s.i)-s.m)/2))))))\/False:=by omega
theorem cl225 {s:Site} (h:(((s.e=(s.f-(4*s.bb)))/\(s.e<=(4*(s.G-s.bb))))\/(((s.f-(4*s.bb))=(4*(s.G-s.bb)))/\((s.f-(4*s.bb))<=s.e))\/((s.e=(4*(s.G-s.bb)))/\(s.e<=(s.f-(4*s.bb)))))):0<=(s.e+(4*s.bb+((-1)*s.f)))\/0<=(((-4)*s.G)+s.f)\/0<=(s.e+(((-4)*s.G)+4*s.bb))\/False:=by omega
theorem cl226 {s:Site} (h:(((s.e=(s.f-(4*s.bb)))/\(s.e<=(4*(s.G-s.bb))))\/(((s.f-(4*s.bb))=(4*(s.G-s.bb)))/\((s.f-(4*s.bb))<=s.e))\/((s.e=(4*(s.G-s.bb)))/\(s.e<=(s.f-(4*s.bb)))))):0<=(s.e+(4*s.bb+((-1)*s.f)))\/0<=(s.e+(((-4)*s.G)+4*s.bb))\/False:=by omega
theorem cl227 {s:Site} (h:(((s.e=(s.yVal-(4*s.aa)))/\(s.e<=(4*(s.g-s.aa))))\/(((s.yVal-(4*s.aa))=(4*(s.g-s.aa)))/\((s.yVal-(4*s.aa))<=s.e))\/((s.e=(4*(s.g-s.aa)))/\(s.e<=(s.yVal-(4*s.aa)))))):0<=(((-1)*s.e)+(4*s.g+((-4)*s.aa)))\/0<=(4*s.g+((-1)*s.yVal))\/False:=by omega
theorem cl228 {s:Site} (h:(((s.e=(s.yVal-(4*s.aa)))/\(s.e<=(4*(s.g-s.aa))))\/(((s.yVal-(4*s.aa))=(4*(s.g-s.aa)))/\((s.yVal-(4*s.aa))<=s.e))\/((s.e=(4*(s.g-s.aa)))/\(s.e<=(s.yVal-(4*s.aa)))))):0<=(s.e+(4*s.aa+((-1)*s.yVal)))\/0<=(((-1)*s.e)+(4*s.g+((-4)*s.aa)))\/False:=by omega
theorem cl229 {s:Site} (h:(((s.e=(s.yVal-(4*s.aa)))/\(s.e<=(4*(s.g-s.aa))))\/(((s.yVal-(4*s.aa))=(4*(s.g-s.aa)))/\((s.yVal-(4*s.aa))<=s.e))\/((s.e=(4*(s.g-s.aa)))/\(s.e<=(s.yVal-(4*s.aa)))))):0<=(s.e+(4*s.aa+((-1)*s.yVal)))\/0<=(((-1)*s.e)+(((-4)*s.aa)+s.yVal))\/False:=by omega
theorem cl230 (s:Site):0<=(2*s.g+(s.j+(((-1)*s.m)+((-1)*(min ((s.m+1)/2) ((s.j+2*s.g)-s.m))))))\/False:=by omega
theorem cl231 (s:Site):0<=(((s.m+1)/2)+((-1)*(min ((s.m+1)/2) ((s.j+2*s.g)-s.m))))\/False:=by omega
theorem cl232 (s:Site):0<=((-1)+(((-2)*s.g)+(((-1)*s.j)+2*s.m)))\/0<=(if ((2*s.m-(s.j+2*s.g))<=0) then 0 else (2*s.m-(s.j+2*s.g)):ℤ)\/False:=by split_ifs at * <;> omega
theorem cl233 (s:Site):((-1)+(((-2)*s.g)+(((-1)*s.j)+2*s.m))) < 0\/0<=(2*s.g+(s.j+(((-2)*s.m)+(if ((2*s.m-(s.j+2*s.g))<=0) then 0 else (2*s.m-(s.j+2*s.g)):ℤ))))\/False:=by split_ifs at * <;> omega
theorem cl234 {s:Site} (h:((((((((((((0+(16*(2*s.K)))+((-56)*s.H))+60*s.i)+((-32)*s.b))+((-2)*s.L))+((-16)*s.S))+6*s.a)+4*s.d)+((-2)*s.j))+((-10)*(s.a%2)))+4*s.R) < 0)):0<=((-1)+(((-30)*s.i)+(16*s.b+(28*s.H+(2*s.a+(s.j+(((-2)*s.d)+(((-16)*s.K)+(s.L+(((-2)*s.R)+(8*s.S+((-10)*(s.a/2)))))))))))))\/False:=by omega
theorem cl235 {s:Site} (h:(((((((((((((17*(2*s.K-(4*s.H)))-s.L)-(20*s.S))+5*s.a)+10*s.d)-(3*s.j))-(3*(s.a%2)))+56*s.i)-(8*s.b))+s.bb)+2*s.R)+4*s.H)>=0)):0<=(56*s.i+(((-8)*s.b)+(((-64)*s.H)+(2*s.a+(s.bb+(((-3)*s.j)+(10*s.d+(34*s.K+(((-1)*s.L)+(2*s.R+(((-20)*s.S)+(6*(s.a/2)))))))))))))\/False:=by omega
theorem cl236 {s:Site} (h:((((((((((((17*(2*s.K-(4*s.H)))-(3*s.L))-(16*s.S))+5*s.a)+10*s.d)-(5*s.j))-(6*(s.a%2)))+59*s.i)-(16*s.b))+2*s.R)+7*s.H)>=0)):0<=(59*s.i+(((-16)*s.b)+(((-61)*s.H)+(((-1)*s.a)+(((-5)*s.j)+(10*s.d+(34*s.K+(((-3)*s.L)+(2*s.R+(((-16)*s.S)+(12*(s.a/2))))))))))))\/False:=by omega
theorem cl237 {s:Site} (h:(((((((((((((15*(2*s.K-(4*s.H)))-(3*s.L))-(13*s.S))+5*s.a)+13*s.d)-(7*s.j))-(3*(s.a%2)))+50*s.i)-(24*s.b))+13*s.aa)+3*s.R)+23*s.H)>=0)):0<=(50*s.i+(((-24)*s.b)+(((-37)*s.H)+(2*s.a+(13*s.aa+(((-7)*s.j)+(13*s.d+(30*s.K+(((-3)*s.L)+(3*s.R+(((-13)*s.S)+(6*(s.a/2)))))))))))))\/False:=by omega
theorem cl238 {s:Site} (h:(((((((((((10*(2*s.K-(4*s.H)))-(6*s.L))+3*s.a)+4*s.d)-(6*s.j))-(11*(s.a%2)))+49*s.i)-(21*s.b))+2*s.R)+9*s.H)>=0)):0<=(49*s.i+(((-21)*s.b)+(((-31)*s.H)+(((-8)*s.a)+(((-6)*s.j)+(4*s.d+(20*s.K+(((-6)*s.L)+(2*s.R+(22*(s.a/2)))))))))))\/False:=by omega
theorem cl239 {s:Site} (h:((((((((((((7*(2*s.K-(4*s.H)))-(5*s.L))+1*s.S)+2*s.a)+3*s.d)-(5*s.j))-(4*(s.a%2)))+26*s.i)-(8*s.b))+1*s.R)+4*s.H)>=0)):0<=(26*s.i+(((-8)*s.b)+(((-24)*s.H)+(((-2)*s.a)+(((-5)*s.j)+(3*s.d+(14*s.K+(((-5)*s.L)+(s.R+(s.S+(8*(s.a/2))))))))))))\/False:=by omega
theorem cl240 {s:Site} (h:(((((((((((4*(2*s.K-(4*s.H)))-(2*s.L))-(1*s.S))+2*s.a)-(3*s.d))-(5*(s.a%2)))+17*s.i)-(8*s.b))+1*s.R)+1*s.H)>=0)):0<=(17*s.i+(((-8)*s.b)+(((-15)*s.H)+(((-3)*s.a)+(((-3)*s.d)+(8*s.K+(((-2)*s.L)+(s.R+(((-1)*s.S)+(10*(s.a/2)))))))))))\/False:=by omega
theorem cl241 {s:Site} (h:((((((((((((4*(2*s.K-(4*s.H)))-(2*s.L))-s.S)+s.a)+s.d)-s.j)-(4*(s.a%2)))+17*s.i)-(8*s.b))+s.R)+4*s.H)>=0)):0<=(17*s.i+(((-8)*s.b)+(((-12)*s.H)+(((-3)*s.a)+(((-1)*s.j)+(s.d+(8*s.K+(((-2)*s.L)+(s.R+(((-1)*s.S)+(8*(s.a/2))))))))))))\/False:=by omega
theorem cl242 {s:Site} (h:((((((((((((8*(2*s.K-(4*s.H)))-(1*s.L))-(8*s.S))+3*s.a)+9*s.d)-(4*s.j))-(5*(s.a%2)))+31*s.i)-(17*s.b))+2*s.R)+24*s.H)>=0)):0<=(31*s.i+(((-17)*s.b)+(((-8)*s.H)+(((-2)*s.a)+(((-4)*s.j)+(9*s.d+(16*s.K+(((-1)*s.L)+(2*s.R+(((-8)*s.S)+(10*(s.a/2))))))))))))\/False:=by omega
theorem cl243 {s:Site} (h:(((((s.K-s.a)-(2*s.R))+((((s.j+2*s.g)+s.T)-s.a)-(2*s.R)))%8)=0)):0<=(2*s.a+(((-2)*s.g)+(((-1)*s.j)+(((-1)*s.K)+(4*s.R+(((-1)*s.T)+(8*((((s.K-s.a)-(2*s.R))+((((s.j+2*s.g)+s.T)-s.a)-(2*s.R)))/8))))))))\/False:=by omega
theorem cl244 (s:Site):0<=(((-2)*s.a)+(2*s.g+(s.j+(s.K+(((-4)*s.R)+(s.T+((-8)*((((s.K-s.a)-(2*s.R))+((((s.j+2*s.g)+s.T)-s.a)-(2*s.R)))/8))))))))\/False:=by omega
theorem cl245 {s:Site} (h:(((s.b=1)/\(s.a=1)/\((2*s.K-(4*s.H))=(-2)))->(s.R>=0))):0<=((-1)*s.b)\/0<=((-2)+s.b)\/((-1)+s.a) < 0\/(1+((-1)*s.a)) < 0\/0<=((-2)+(2*s.H+((-1)*s.K)))\/0<=(((-2)*s.H)+s.K)\/0<=s.R\/False:=by omega
theorem cl246 {s:Site} (h:(((((((((0+(9*(2*s.K)))+108*s.H)+40*s.i)+((-12)*s.S))+2*s.a)+((-12)*s.d))+8*s.j)+((-12)*(s.a%2))) < 0)):0<=((-1)+(((-20)*s.i)+(((-54)*s.H)+(5*s.a+(((-4)*s.j)+(6*s.d+(((-9)*s.K)+(6*s.S+((-12)*(s.a/2))))))))))\/False:=by omega
theorem cl247 {s:Site} (h:(((s.R-s.T)%8)=0)):0<=(((-1)*s.R)+(s.T+(8*((s.R-s.T)/8))))\/False:=by omega
theorem cl248 {s:Site} (h:(((((1*(2*s.K-(4*s.H)))+2*s.d)+3*s.i)+1*s.T)>=0)):0<=(3*s.i+(((-4)*s.H)+(2*s.d+(2*s.K+s.T))))\/False:=by omega
theorem cl249 {s:Site} (h:(((((s.K-s.a)-(2*s.R))=s.ly)/\(((s.K-s.a)-(2*s.R))<=0))\/((s.ly=0)/\(s.ly<=((s.K-s.a)-(2*s.R))))\/((((s.K-s.a)-(2*s.R))=0)/\(((s.K-s.a)-(2*s.R))<=s.ly)))):0<=(((-1)*s.a)+(s.K+(((-2)*s.R)+((-1)*s.ly))))\/0<=((-1)*s.ly)\/0<=(((-1)*s.a)+(s.K+((-2)*s.R)))\/False:=by omega
theorem cl250 (s:Site):0<=((-1)+((-1)*s.U))\/0<=(if ((-s.U)<=0) then 0 else (-s.U):ℤ)\/False:=by split_ifs at * <;> omega
theorem cl251 {s:Site} (h:(s.f<=1)):0<=(1+((-1)*s.f))\/False:=by omega
theorem cl252 {s:Site} (h:((((((((((0+(2*(2*s.K)))+((-6)*s.H))+7*s.i)+((-2)*s.b))+((-1)*s.L))+((-1)*s.S))+(1*(s.a%2)))+((-1)*s.R))+2*s.w) < 0)):0<=((-1)+(((-7)*s.i)+(2*s.b+(6*s.H+(((-1)*s.a)+(((-4)*s.K)+(s.L+(s.R+(s.S+((2*(s.a/2))+((-2)*s.w)))))))))))\/False:=by omega
theorem cl253 {s:Site} (h:((((-(((((s.K-s.a)-(2*s.R))/2)+(((((s.j+2*s.g)+s.T)-s.a)-(2*s.R))/2))%2))<=s.w)\/((((((((s.j+s.g)+s.aa)-s.a)-s.R)/2)-(s.ly/2))-(((s.R-s.T)/2)%2))<=s.w))/\((((-((((s.K-s.a)-(2*s.R))/2)%2))-(s.ly/2))<=s.w)\/((((((((s.j+s.g)+s.aa)-s.a)-s.R)/2)-(s.ly/2))-(((s.g-s.aa)/2)%2))<=s.w))/\((((-((s.ly/2)%2))-(((s.K-s.a)-(2*s.R))/2))<=s.w)\/((((((((s.j+s.g)+s.aa)-s.a)-s.R)/2)-(s.ly/2))-(((s.g-s.aa)/2)%2))<=s.w))/\(((-((((((s.K-s.a)-(2*s.R))/2)+(((((s.j+2*s.g)+s.T)-s.a)-(2*s.R))/2))+((s.R-s.T)/2))%2))<=s.w)\/((((((((s.j+2*s.g)+s.T)-s.a)-(2*s.R))/2)-(s.ly/2))-(((s.R-s.T)/2)%2))<=s.w))/\(((-((((((s.K-s.a)-(2*s.R))/2)+(s.ly/2))+((s.g-s.aa)/2))%2))<=s.w)\/((((((((s.j+2*s.g)+s.T)-s.a)-(2*s.R))/2)-(s.ly/2))-(((s.g-s.aa)/2)%2))<=s.w)))):0<=((((s.K-s.a)-(2*s.R))/2)+((((((s.j+2*s.g)+s.T)-s.a)-(2*s.R))/2)+(s.w+(((s.R-s.T)/2)+((-2)*((((((s.K-s.a)-(2*s.R))/2)+(((((s.j+2*s.g)+s.T)-s.a)-(2*s.R))/2))+((s.R-s.T)/2))/2))))))\/0<=((s.ly/2)+(((-1)*(((((s.j+2*s.g)+s.T)-s.a)-(2*s.R))/2))+(s.w+(((s.R-s.T)/2)+((-2)*(((s.R-s.T)/2)/2))))))\/False:=by omega
theorem cl254 {s:Site} (h:((((-(((((s.K-s.a)-(2*s.R))/2)+(((((s.j+2*s.g)+s.T)-s.a)-(2*s.R))/2))%2))<=s.w)\/((((((((s.j+s.g)+s.aa)-s.a)-s.R)/2)-(s.ly/2))-(((s.R-s.T)/2)%2))<=s.w))/\((((-((((s.K-s.a)-(2*s.R))/2)%2))-(s.ly/2))<=s.w)\/((((((((s.j+s.g)+s.aa)-s.a)-s.R)/2)-(s.ly/2))-(((s.g-s.aa)/2)%2))<=s.w))/\((((-((s.ly/2)%2))-(((s.K-s.a)-(2*s.R))/2))<=s.w)\/((((((((s.j+s.g)+s.aa)-s.a)-s.R)/2)-(s.ly/2))-(((s.g-s.aa)/2)%2))<=s.w))/\(((-((((((s.K-s.a)-(2*s.R))/2)+(((((s.j+2*s.g)+s.T)-s.a)-(2*s.R))/2))+((s.R-s.T)/2))%2))<=s.w)\/((((((((s.j+2*s.g)+s.T)-s.a)-(2*s.R))/2)-(s.ly/2))-(((s.R-s.T)/2)%2))<=s.w))/\(((-((((((s.K-s.a)-(2*s.R))/2)+(s.ly/2))+((s.g-s.aa)/2))%2))<=s.w)\/((((((((s.j+2*s.g)+s.T)-s.a)-(2*s.R))/2)-(s.ly/2))-(((s.g-s.aa)/2)%2))<=s.w)))):0<=((((s.K-s.a)-(2*s.R))/2)+((s.ly/2)+(s.w+((-2)*((s.ly/2)/2)))))\/0<=(((s.g-s.aa)/2)+((s.ly/2)+(((-1)*(((((s.j+s.g)+s.aa)-s.a)-s.R)/2))+(s.w+((-2)*(((s.g-s.aa)/2)/2))))))\/False:=by omega
theorem cl255 (s:Site):0<=(1+(((-1)*(((s.K-s.a)-(2*s.R))/2))+(((-1)*(((((s.j+2*s.g)+s.T)-s.a)-(2*s.R))/2))+(((-1)*((s.R-s.T)/2))+(2*((((((s.K-s.a)-(2*s.R))/2)+(((((s.j+2*s.g)+s.T)-s.a)-(2*s.R))/2))+((s.R-s.T)/2))/2))))))\/False:=by omega
theorem cl256 (s:Site):0<=((((s.K-s.a)-(2*s.R))/2)+((((((s.j+2*s.g)+s.T)-s.a)-(2*s.R))/2)+(((s.R-s.T)/2)+((-2)*((((((s.K-s.a)-(2*s.R))/2)+(((((s.j+2*s.g)+s.T)-s.a)-(2*s.R))/2))+((s.R-s.T)/2))/2)))))\/False:=by omega
theorem cl257 (s:Site):0<=((s.ly/2)+((-2)*((s.ly/2)/2)))\/False:=by omega
theorem cl258 (s:Site):0<=(1+(((-1)*((s.R-s.T)/2))+(2*(((s.R-s.T)/2)/2))))\/False:=by omega
theorem cl259 (s:Site):0<=(((s.R-s.T)/2)+((-2)*(((s.R-s.T)/2)/2)))\/False:=by omega
theorem cl260 (s:Site):0<=(1+(((-1)*s.R)+(s.T+(2*((s.R-s.T)/2)))))\/False:=by omega
theorem cl261 (s:Site):0<=(s.R+(((-1)*s.T)+((-2)*((s.R-s.T)/2))))\/False:=by omega
theorem cl262 (s:Site):0<=(1+(s.a+(((-1)*s.g)+(((-1)*s.aa)+(((-1)*s.j)+(s.R+(2*(((((s.j+s.g)+s.aa)-s.a)-s.R)/2))))))))\/False:=by omega
theorem cl263 (s:Site):0<=(1+(s.a+(((-2)*s.g)+(((-1)*s.j)+(2*s.R+(((-1)*s.T)+(2*(((((s.j+2*s.g)+s.T)-s.a)-(2*s.R))/2))))))))\/False:=by omega
theorem cl264 (s:Site):0<=(1+(((-1)*s.ly)+(2*(s.ly/2))))\/False:=by omega
theorem cl265 (s:Site):0<=(1+(s.a+(((-1)*s.K)+(2*s.R+(2*(((s.K-s.a)-(2*s.R))/2))))))\/False:=by omega
theorem cl266 {s:Site} (h:(((((((((((((((0+32*s.i)+((-6)*s.b))+((-24)*s.H))+2*s.a)+2*s.j)+3*s.d)+((-1)*s.R))+(7*(2*s.K)))+((-2)*(s.a%2)))+(7*(s.d+2*s.C)))+8*s.T)+((-5)*s.S))+1*s.w)+3*s.Pay) < 0)):0<=((-1)+(((-32)*s.i)+(6*s.b+(24*s.H+(((-2)*s.j)+(((-10)*s.d)+(((-14)*s.K)+(s.R+(((-14)*s.C)+(((-8)*s.T)+(5*s.S+(((-4)*(s.a/2))+(((-1)*s.w)+((-3)*s.Pay))))))))))))))\/False:=by omega
theorem cl267 {s:Site} (h:(((((((((((((5*(2*s.K-(4*s.H)))-(3*s.L))-(6*s.S))+4*s.a)+3*s.j)-(4*(s.a%2)))+20*s.i)-(1*s.b))+(6*(s.d+2*s.C)))-(4*s.R))+2*s.H)+4*s.w)>=0)):0<=(20*s.i+(((-1)*s.b)+(((-18)*s.H)+(3*s.j+(6*s.d+(10*s.K+(((-3)*s.L)+(((-4)*s.R)+(12*s.C+(((-6)*s.S)+((8*(s.a/2))+4*s.w)))))))))))\/False:=by omega
theorem cl268 {s:Site} (h:(((((((((((((12*(2*s.K-(4*s.H)))-(4*s.L))-(10*s.S))+s.a)+4*s.d)-(s.a%2))+49*s.i)-(8*s.b))+(4*(s.d+2*s.C)))-(2*s.R))+s.T)+2*s.w)>=0)):0<=(49*s.i+(((-8)*s.b)+(((-48)*s.H)+(8*s.d+(24*s.K+(((-4)*s.L)+(((-2)*s.R)+(8*s.C+(s.T+(((-10)*s.S)+((2*(s.a/2))+2*s.w)))))))))))\/False:=by omega
theorem cl269 {s:Site} (h:(((((((((((((((16*(2*s.K-(4*s.H)))-(6*s.L))-(16*s.S))+4*s.a)+6*s.d)+1*s.j)-(4*(s.a%2)))+57*s.i)-(1*s.b))+(8*(s.d+2*s.C)))-(4*s.R))+1*s.H)+4*s.w)+1*s.E)>=0)):0<=(57*s.i+(((-1)*s.b)+(((-63)*s.H)+(s.E+(s.j+(14*s.d+(32*s.K+(((-6)*s.L)+(((-4)*s.R)+(16*s.C+(((-16)*s.S)+((8*(s.a/2))+4*s.w))))))))))))\/False:=by omega
theorem cl270 {s:Site} (h:(((((((((((((8*(2*s.K-(4*s.H)))-(3*s.L))-(8*s.S))+2*s.a)+2*s.d)+1*s.j)-(2*(s.a%2)))+28*s.i)+(4*(s.d+2*s.C)))-(2*s.R))+2*s.w)+2*s.E)>=0)):0<=(28*s.i+(((-32)*s.H)+(2*s.E+(s.j+(6*s.d+(16*s.K+(((-3)*s.L)+(((-2)*s.R)+(8*s.C+(((-8)*s.S)+((4*(s.a/2))+2*s.w)))))))))))\/False:=by omega
theorem cl271 {s:Site} (h:(((((((((((5*(2*s.K-(4*s.H)))-(2*s.L))-(4*s.S))+s.a)+s.j)-(s.a%2))+18*s.i)-(4*s.b))+(2*(s.d+2*s.C)))+2*s.w)>=0)):0<=(18*s.i+(((-4)*s.b)+(((-20)*s.H)+(s.j+(2*s.d+(10*s.K+(((-2)*s.L)+(4*s.C+(((-4)*s.S)+((2*(s.a/2))+2*s.w))))))))))\/False:=by omega
theorem cl272 {s:Site} (h:((((((((((((((4*(2*s.K-(4*s.H)))-(1*s.L))+2*s.a)+2*s.j)-(2*(s.a%2)))+22*s.i)-(6*s.b))+(4*(s.d+2*s.C)))-(1*s.R))+8*s.H)+6*s.T)+1*s.w)+3*s.Pay)>=0)):0<=(22*s.i+(((-6)*s.b)+(((-8)*s.H)+(2*s.j+(4*s.d+(8*s.K+(((-1)*s.L)+(((-1)*s.R)+(8*s.C+(6*s.T+((4*(s.a/2))+(s.w+3*s.Pay))))))))))))\/False:=by omega
theorem cl273 {s:Site} (h:(((((((((((7*(2*s.K-(4*s.H)))-(3*s.L))-(6*s.S))-s.d)+2*s.j)+24*s.i)+(3*(s.d+2*s.C)))-(2*s.R))+2*s.H)+2*s.w)>=0)):0<=(24*s.i+(((-26)*s.H)+(2*s.j+(2*s.d+(14*s.K+(((-3)*s.L)+(((-2)*s.R)+(6*s.C+(((-6)*s.S)+2*s.w)))))))))\/False:=by omega
theorem cl274 {s:Site} (h:(((s.R-s.T)-((s.R-s.T)%4))<=s.Pay)):0<=(((-4)*((s.R-s.T)/4))+s.Pay)\/False:=by omega
theorem cl275 (s:Site):0<=(3+(((-1)*s.R)+(s.T+(4*((s.R-s.T)/4)))))\/False:=by omega
theorem cl276 {s:Site} (h:((-((((s.K-s.a)-(2*s.R))+((((s.j+2*s.g)+s.T)-s.a)-(2*s.R)))%2))<=s.w)):0<=(((-2)*s.a)+(2*s.g+(s.j+(s.K+(((-4)*s.R)+(s.T+(((-2)*((((s.K-s.a)-(2*s.R))+((((s.j+2*s.g)+s.T)-s.a)-(2*s.R)))/2))+s.w)))))))\/False:=by omega
theorem cl277 (s:Site):0<=(1+(2*s.a+(((-2)*s.g)+(((-1)*s.j)+(((-1)*s.K)+(4*s.R+(((-1)*s.T)+(2*((((s.K-s.a)-(2*s.R))+((((s.j+2*s.g)+s.T)-s.a)-(2*s.R)))/2)))))))))\/False:=by omega
theorem cl278 {s:Site} (h:(((s.R-s.T)%2)=0)):0<=(((-1)*s.R)+(s.T+(2*((s.R-s.T)/2))))\/False:=by omega
theorem cl279 {s:Site} (h:(((((((((((6*(2*s.K-(4*s.H)))-(4*s.L))-(2*s.S))+s.a)+11*s.d)-(4*s.j))-(s.a%2))+28*s.i)-(6*s.b))+(3*(s.d+2*s.C)))>=0)):0<=(14*s.i+(((-3)*s.b)+(((-12)*s.H)+(((-2)*s.j)+(7*s.d+(6*s.K+(((-2)*s.L)+(3*s.C+(((-1)*s.S)+(s.a/2))))))))))\/False:=by omega
theorem cl280 {s:Site} (h:(((((((-s.L)-s.j)+2*s.G)-(2*s.g))=((2*s.R+2*s.C)-(2*s.g)))/\(((((-s.L)-s.j)+2*s.G)-(2*s.g))<=2*s.U))\/((((2*s.R+2*s.C)-(2*s.g))=2*s.U)/\(((2*s.R+2*s.C)-(2*s.g))<=((((-s.L)-s.j)+2*s.G)-(2*s.g))))\/((((((-s.L)-s.j)+2*s.G)-(2*s.g))=2*s.U)/\(((((-s.L)-s.j)+2*s.G)-(2*s.g))<=((2*s.R+2*s.C)-(2*s.g)))))):0<=(((-2)*s.G)+(s.j+(s.L+(2*s.R+2*s.C))))\/0<=(((-1)*s.g)+(s.R+(s.C+((-1)*s.U))))\/False:=by omega
theorem cl281 {s:Site} (h:(((((((-s.L)-s.j)+2*s.bb)-(2*s.aa))=((2*s.T+2*s.C)-(2*s.aa)))/\(((((-s.L)-s.j)+2*s.bb)-(2*s.aa))<=2*s.U))\/((((2*s.T+2*s.C)-(2*s.aa))=2*s.U)/\(((2*s.T+2*s.C)-(2*s.aa))<=((((-s.L)-s.j)+2*s.bb)-(2*s.aa))))\/((((((-s.L)-s.j)+2*s.bb)-(2*s.aa))=2*s.U)/\(((((-s.L)-s.j)+2*s.bb)-(2*s.aa))<=((2*s.T+2*s.C)-(2*s.aa)))))):0<=(2*s.aa+(((-2)*s.bb)+(s.j+(s.L+2*s.U))))\/0<=(s.aa+(((-1)*s.C)+(((-1)*s.T)+s.U)))\/False:=by omega
theorem cl282 {s:Site} (h:(((((((-s.L)-s.j)+2*s.bb)-(2*s.aa))=((2*s.T+2*s.C)-(2*s.aa)))/\(((((-s.L)-s.j)+2*s.bb)-(2*s.aa))<=2*s.U))\/((((2*s.T+2*s.C)-(2*s.aa))=2*s.U)/\(((2*s.T+2*s.C)-(2*s.aa))<=((((-s.L)-s.j)+2*s.bb)-(2*s.aa))))\/((((((-s.L)-s.j)+2*s.bb)-(2*s.aa))=2*s.U)/\(((((-s.L)-s.j)+2*s.bb)-(2*s.aa))<=((2*s.T+2*s.C)-(2*s.aa)))))):0<=(2*s.aa+(((-2)*s.bb)+(s.j+(s.L+2*s.U))))\/0<=(((-1)*s.aa)+(s.C+(s.T+((-1)*s.U))))\/False:=by omega
theorem cl283 {s:Site} (h:(((((((-s.L)-s.j)+2*s.bb)-(2*s.aa))=((2*s.T+2*s.C)-(2*s.aa)))/\(((((-s.L)-s.j)+2*s.bb)-(2*s.aa))<=2*s.U))\/((((2*s.T+2*s.C)-(2*s.aa))=2*s.U)/\(((2*s.T+2*s.C)-(2*s.aa))<=((((-s.L)-s.j)+2*s.bb)-(2*s.aa))))\/((((((-s.L)-s.j)+2*s.bb)-(2*s.aa))=2*s.U)/\(((((-s.L)-s.j)+2*s.bb)-(2*s.aa))<=((2*s.T+2*s.C)-(2*s.aa)))))):0<=(((-2)*s.bb)+(s.j+(s.L+(2*s.C+2*s.T))))\/0<=(s.aa+(((-1)*s.C)+(((-1)*s.T)+s.U)))\/False:=by omega
theorem cl284 {s:Site} (h:(((((((-s.L)-s.j)+2*s.bb)-(2*s.aa))=((2*s.T+2*s.C)-(2*s.aa)))/\(((((-s.L)-s.j)+2*s.bb)-(2*s.aa))<=2*s.U))\/((((2*s.T+2*s.C)-(2*s.aa))=2*s.U)/\(((2*s.T+2*s.C)-(2*s.aa))<=((((-s.L)-s.j)+2*s.bb)-(2*s.aa))))\/((((((-s.L)-s.j)+2*s.bb)-(2*s.aa))=2*s.U)/\(((((-s.L)-s.j)+2*s.bb)-(2*s.aa))<=((2*s.T+2*s.C)-(2*s.aa)))))):0<=(((-2)*s.bb)+(s.j+(s.L+(2*s.C+2*s.T))))\/0<=(((-1)*s.aa)+(s.C+(s.T+((-1)*s.U))))\/False:=by omega
theorem cl285 {s:Site} (h:(((((((-s.L)-s.j)+2*s.bb)-(2*s.aa))=((2*s.T+2*s.C)-(2*s.aa)))/\(((((-s.L)-s.j)+2*s.bb)-(2*s.aa))<=2*s.U))\/((((2*s.T+2*s.C)-(2*s.aa))=2*s.U)/\(((2*s.T+2*s.C)-(2*s.aa))<=((((-s.L)-s.j)+2*s.bb)-(2*s.aa))))\/((((((-s.L)-s.j)+2*s.bb)-(2*s.aa))=2*s.U)/\(((((-s.L)-s.j)+2*s.bb)-(2*s.aa))<=((2*s.T+2*s.C)-(2*s.aa)))))):0<=(2*s.bb+(((-1)*s.j)+(((-1)*s.L)+(((-2)*s.C)+((-2)*s.T)))))\/0<=(((-2)*s.aa)+(2*s.bb+(((-1)*s.j)+(((-1)*s.L)+((-2)*s.U)))))\/False:=by omega
theorem cl286 {s:Site} (h:(((((((-s.L)-s.j)+2*s.bb)-(2*s.aa))=((2*s.T+2*s.C)-(2*s.aa)))/\(((((-s.L)-s.j)+2*s.bb)-(2*s.aa))<=2*s.U))\/((((2*s.T+2*s.C)-(2*s.aa))=2*s.U)/\(((2*s.T+2*s.C)-(2*s.aa))<=((((-s.L)-s.j)+2*s.bb)-(2*s.aa))))\/((((((-s.L)-s.j)+2*s.bb)-(2*s.aa))=2*s.U)/\(((((-s.L)-s.j)+2*s.bb)-(2*s.aa))<=((2*s.T+2*s.C)-(2*s.aa)))))):0<=(2*s.bb+(((-1)*s.j)+(((-1)*s.L)+(((-2)*s.C)+((-2)*s.T)))))\/0<=(((-2)*s.bb)+(s.j+(s.L+(2*s.C+2*s.T))))\/False:=by omega
theorem cl287 {s:Site} (h:((((s.bb+s.R)=(s.G+s.T))/\((s.bb+s.R)<=s.U))\/(((s.G+s.T)=s.U)/\((s.G+s.T)<=(s.bb+s.R)))\/(((s.bb+s.R)=s.U)/\((s.bb+s.R)<=(s.G+s.T))))):0<=(((-1)*s.bb)+(((-1)*s.R)+s.U))\/0<=(((-1)*s.G)+(((-1)*s.T)+s.U))\/False:=by omega
theorem cl288 {s:Site} (h:((((s.bb+s.R)=(s.G+s.T))/\((s.bb+s.R)<=s.U))\/(((s.G+s.T)=s.U)/\((s.G+s.T)<=(s.bb+s.R)))\/(((s.bb+s.R)=s.U)/\((s.bb+s.R)<=(s.G+s.T))))):0<=(((-1)*s.bb)+(((-1)*s.R)+s.U))\/0<=(s.G+(s.T+((-1)*s.U)))\/False:=by omega
theorem cl289 {s:Site} (h:((((s.bb+s.R)=(s.G+s.T))/\((s.bb+s.R)<=s.U))\/(((s.G+s.T)=s.U)/\((s.G+s.T)<=(s.bb+s.R)))\/(((s.bb+s.R)=s.U)/\((s.bb+s.R)<=(s.G+s.T))))):0<=(s.G+(((-1)*s.bb)+(((-1)*s.R)+s.T)))\/0<=(((-1)*s.G)+(((-1)*s.T)+s.U))\/False:=by omega
theorem cl290 {s:Site} (h:((((s.bb+s.R)=(s.G+s.T))/\((s.bb+s.R)<=s.U))\/(((s.G+s.T)=s.U)/\((s.G+s.T)<=(s.bb+s.R)))\/(((s.bb+s.R)=s.U)/\((s.bb+s.R)<=(s.G+s.T))))):0<=(s.G+(((-1)*s.bb)+(((-1)*s.R)+s.T)))\/0<=(s.G+(s.T+((-1)*s.U)))\/False:=by omega
theorem cl291 {s:Site} (h:((((s.bb+s.R)=(s.G+s.T))/\((s.bb+s.R)<=s.U))\/(((s.G+s.T)=s.U)/\((s.G+s.T)<=(s.bb+s.R)))\/(((s.bb+s.R)=s.U)/\((s.bb+s.R)<=(s.G+s.T))))):0<=(((-1)*s.G)+(s.bb+(s.R+((-1)*s.T))))\/0<=(s.bb+(s.R+((-1)*s.U)))\/False:=by omega
theorem cl292 {s:Site} (h:((((s.bb+s.R)=(s.G+s.T))/\((s.bb+s.R)<=s.U))\/(((s.G+s.T)=s.U)/\((s.G+s.T)<=(s.bb+s.R)))\/(((s.bb+s.R)=s.U)/\((s.bb+s.R)<=(s.G+s.T))))):0<=(((-1)*s.G)+(s.bb+(s.R+((-1)*s.T))))\/0<=(((-1)*s.bb)+(((-1)*s.R)+s.U))\/False:=by omega
theorem cl293 {s:Site} (h:(((s.d+2*s.C)+s.d)>=0)):0<=(s.d+s.C)\/False:=by omega
theorem cl294 {s:Site} (h:(((((((s.j+2*s.g)+s.T)-s.a)-(2*s.R))=((((s.j+s.g)+s.aa)-s.a)-s.R))/\(((((s.j+2*s.g)+s.T)-s.a)-(2*s.R))<=s.ly))\/((((((s.j+s.g)+s.aa)-s.a)-s.R)=s.ly)/\(((((s.j+s.g)+s.aa)-s.a)-s.R)<=((((s.j+2*s.g)+s.T)-s.a)-(2*s.R))))\/((((((s.j+2*s.g)+s.T)-s.a)-(2*s.R))=s.ly)/\(((((s.j+2*s.g)+s.T)-s.a)-(2*s.R))<=((((s.j+s.g)+s.aa)-s.a)-s.R))))):0<=(s.g+(((-1)*s.aa)+(((-1)*s.R)+s.T)))\/0<=(((-1)*s.g)+(s.aa+(s.R+((-1)*s.T))))\/False:=by omega
theorem cl295 (s:Site):((-1)+((-1)*s.U)) < 0\/0<=(((-1)*s.U)+((-1)*(if ((-s.U)<=0) then 0 else (-s.U):ℤ)))\/False:=by split_ifs at * <;> omega
theorem cl296 {s:Site} (h:((((s.g-s.i)-s.R)-(((if (((((s.j+2*s.g)-((s.m+1)/2))-s.h)-s.i)<=0) then 0 else ((((s.j+2*s.g)-((s.m+1)/2))-s.h)-s.i):ℤ)+1)/2))<=(s.d+2*s.C))):0<=(s.i+(((-1)*s.g)+(s.d+(s.R+(2*s.C+(((if (((((s.j+2*s.g)-((s.m+1)/2))-s.h)-s.i)<=0) then 0 else ((((s.j+2*s.g)-((s.m+1)/2))-s.h)-s.i):ℤ)+1)/2))))))\/False:=by split_ifs at * <;> omega
theorem cl297 (s:Site):0<=(1+((if (((((s.j+2*s.g)-((s.m+1)/2))-s.h)-s.i)<=0) then 0 else ((((s.j+2*s.g)-((s.m+1)/2))-s.h)-s.i):ℤ)+((-2)*(((if (((((s.j+2*s.g)-((s.m+1)/2))-s.h)-s.i)<=0) then 0 else ((((s.j+2*s.g)-((s.m+1)/2))-s.h)-s.i):ℤ)+1)/2))))\/False:=by split_ifs at * <;> omega
theorem cl298 (s:Site):0<=((-1)+(((-1)*s.i)+(((-1)*s.h)+(2*s.g+(s.j+((-1)*((s.m+1)/2)))))))\/0<=((-1)*(if (((((s.j+2*s.g)-((s.m+1)/2))-s.h)-s.i)<=0) then 0 else ((((s.j+2*s.g)-((s.m+1)/2))-s.h)-s.i):ℤ))\/False:=by split_ifs at * <;> omega
theorem cl299 (s:Site):0<=((-1)+(((-1)*s.i)+(((-1)*s.h)+(2*s.g+(s.j+((-1)*((s.m+1)/2)))))))\/0<=(if (((((s.j+2*s.g)-((s.m+1)/2))-s.h)-s.i)<=0) then 0 else ((((s.j+2*s.g)-((s.m+1)/2))-s.h)-s.i):ℤ)\/False:=by split_ifs at * <;> omega
theorem cl300 (s:Site):((-1)+(((-1)*s.i)+(((-1)*s.h)+(2*s.g+(s.j+((-1)*((s.m+1)/2))))))) < 0\/0<=(((-1)*s.i)+(((-1)*s.h)+(2*s.g+(s.j+(((-1)*((s.m+1)/2))+((-1)*(if (((((s.j+2*s.g)-((s.m+1)/2))-s.h)-s.i)<=0) then 0 else ((((s.j+2*s.g)-((s.m+1)/2))-s.h)-s.i):ℤ)))))))\/False:=by split_ifs at * <;> omega
theorem cl301 {s:Site} (h:((((s.yVal-(4*s.aa))=(s.f-(4*s.bb)))/\((s.yVal-(4*s.aa))<=((4*s.C-(4*s.aa))-(4*s.bb))))\/(((s.f-(4*s.bb))=((4*s.C-(4*s.aa))-(4*s.bb)))/\((s.f-(4*s.bb))<=(s.yVal-(4*s.aa))))\/(((s.yVal-(4*s.aa))=((4*s.C-(4*s.aa))-(4*s.bb)))/\((s.yVal-(4*s.aa))<=(s.f-(4*s.bb)))))):0<=(((-4)*s.bb)+(((-1)*s.yVal)+4*s.C))\/0<=(4*s.aa+(s.f+((-4)*s.C)))\/0<=(4*s.bb+(s.yVal+((-4)*s.C)))\/False:=by omega
theorem cl302 {s:Site} (h:((((s.yVal-(4*s.aa))=(s.f-(4*s.bb)))/\((s.yVal-(4*s.aa))<=((4*s.C-(4*s.aa))-(4*s.bb))))\/(((s.f-(4*s.bb))=((4*s.C-(4*s.aa))-(4*s.bb)))/\((s.f-(4*s.bb))<=(s.yVal-(4*s.aa))))\/(((s.yVal-(4*s.aa))=((4*s.C-(4*s.aa))-(4*s.bb)))/\((s.yVal-(4*s.aa))<=(s.f-(4*s.bb)))))):0<=(((-4)*s.bb)+(((-1)*s.yVal)+4*s.C))\/0<=(((-4)*s.aa)+(((-1)*s.f)+4*s.C))\/False:=by omega
theorem cl303 {s:Site} (h:((((s.yVal-(4*s.aa))=(s.f-(4*s.bb)))/\((s.yVal-(4*s.aa))<=((4*s.C-(4*s.aa))-(4*s.bb))))\/(((s.f-(4*s.bb))=((4*s.C-(4*s.aa))-(4*s.bb)))/\((s.f-(4*s.bb))<=(s.yVal-(4*s.aa))))\/(((s.yVal-(4*s.aa))=((4*s.C-(4*s.aa))-(4*s.bb)))/\((s.yVal-(4*s.aa))<=(s.f-(4*s.bb)))))):0<=(((-4)*s.bb)+(((-1)*s.yVal)+4*s.C))\/0<=(4*s.aa+(s.f+((-4)*s.C)))\/False:=by omega
theorem cl304 {s:Site} (h:((((s.yVal-(4*s.aa))=(s.f-(4*s.bb)))/\((s.yVal-(4*s.aa))<=((4*s.C-(4*s.aa))-(4*s.bb))))\/(((s.f-(4*s.bb))=((4*s.C-(4*s.aa))-(4*s.bb)))/\((s.f-(4*s.bb))<=(s.yVal-(4*s.aa))))\/(((s.yVal-(4*s.aa))=((4*s.C-(4*s.aa))-(4*s.bb)))/\((s.yVal-(4*s.aa))<=(s.f-(4*s.bb)))))):0<=(4*s.aa+(((-4)*s.bb)+(((-1)*s.yVal)+s.f)))\/0<=(4*s.aa+(s.f+((-4)*s.C)))\/False:=by omega
theorem cl305 {s:Site} (h:((((s.yVal-(4*s.aa))=(s.f-(4*s.bb)))/\((s.yVal-(4*s.aa))<=((4*s.C-(4*s.aa))-(4*s.bb))))\/(((s.f-(4*s.bb))=((4*s.C-(4*s.aa))-(4*s.bb)))/\((s.f-(4*s.bb))<=(s.yVal-(4*s.aa))))\/(((s.yVal-(4*s.aa))=((4*s.C-(4*s.aa))-(4*s.bb)))/\((s.yVal-(4*s.aa))<=(s.f-(4*s.bb)))))):0<=(((-4)*s.aa)+(4*s.bb+(s.yVal+((-1)*s.f))))\/0<=(((-4)*s.bb)+(((-1)*s.yVal)+4*s.C))\/False:=by omega
theorem cl306 {s:Site} (h:(((s.C=(s.g+s.bb))/\(s.C<=(s.G+s.aa)))\/(((s.g+s.bb)=(s.G+s.aa))/\((s.g+s.bb)<=s.C))\/((s.C=(s.G+s.aa))/\(s.C<=(s.g+s.bb))))):0<=(s.G+(s.aa+((-1)*s.C)))\/0<=(((-1)*s.g)+(s.G+(s.aa+((-1)*s.bb))))\/False:=by omega
theorem cl307 {s:Site} (h:(((s.C=(s.g+s.bb))/\(s.C<=(s.G+s.aa)))\/(((s.g+s.bb)=(s.G+s.aa))/\((s.g+s.bb)<=s.C))\/((s.C=(s.G+s.aa))/\(s.C<=(s.g+s.bb))))):0<=(s.G+(s.aa+((-1)*s.C)))\/0<=(s.g+(((-1)*s.G)+(((-1)*s.aa)+s.bb)))\/False:=by omega
theorem cl308 {s:Site} (h:(((s.C=(s.g+s.bb))/\(s.C<=(s.G+s.aa)))\/(((s.g+s.bb)=(s.G+s.aa))/\((s.g+s.bb)<=s.C))\/((s.C=(s.G+s.aa))/\(s.C<=(s.g+s.bb))))):0<=(s.g+(s.bb+((-1)*s.C)))\/0<=(s.g+(((-1)*s.G)+(((-1)*s.aa)+s.bb)))\/False:=by omega
theorem cl309 {s:Site} (h:(((s.C=(s.g+s.bb))/\(s.C<=(s.G+s.aa)))\/(((s.g+s.bb)=(s.G+s.aa))/\((s.g+s.bb)<=s.C))\/((s.C=(s.G+s.aa))/\(s.C<=(s.g+s.bb))))):0<=(((-1)*s.g)+(((-1)*s.bb)+s.C))\/0<=(((-1)*s.G)+(((-1)*s.aa)+s.C))\/False:=by omega
theorem cl310 {s:Site} (h:(((s.C=(s.g+s.bb))/\(s.C<=(s.G+s.aa)))\/(((s.g+s.bb)=(s.G+s.aa))/\((s.g+s.bb)<=s.C))\/((s.C=(s.G+s.aa))/\(s.C<=(s.g+s.bb))))):0<=(((-1)*s.g)+(((-1)*s.bb)+s.C))\/0<=(s.G+(s.aa+((-1)*s.C)))\/False:=by omega
theorem cl311 {s:Site} (h:(((s.C=(s.g+s.bb))/\(s.C<=(s.G+s.aa)))\/(((s.g+s.bb)=(s.G+s.aa))/\((s.g+s.bb)<=s.C))\/((s.C=(s.G+s.aa))/\(s.C<=(s.g+s.bb))))):0<=(((-1)*s.g)+(((-1)*s.bb)+s.C))\/0<=(s.g+(s.bb+((-1)*s.C)))\/False:=by omega
theorem cl312 {s:Site} (h:(s.C>=0)):0<=s.C\/False:=by omega
theorem cl313 {s:Site} (h:(((s.e=(s.f-(4*s.bb)))/\(s.e<=(4*(s.G-s.bb))))\/(((s.f-(4*s.bb))=(4*(s.G-s.bb)))/\((s.f-(4*s.bb))<=s.e))\/((s.e=(4*(s.G-s.bb)))/\(s.e<=(s.f-(4*s.bb)))))):0<=(((-1)*s.e)+(4*s.G+((-4)*s.bb)))\/0<=(4*s.G+((-1)*s.f))\/False:=by omega
theorem cl314 {s:Site} (h:(((s.e=(s.f-(4*s.bb)))/\(s.e<=(4*(s.G-s.bb))))\/(((s.f-(4*s.bb))=(4*(s.G-s.bb)))/\((s.f-(4*s.bb))<=s.e))\/((s.e=(4*(s.G-s.bb)))/\(s.e<=(s.f-(4*s.bb)))))):0<=(((-1)*s.e)+(((-4)*s.bb)+s.f))\/0<=(4*s.G+((-1)*s.f))\/False:=by omega
theorem cl315 {s:Site} (h:(((s.e=(s.f-(4*s.bb)))/\(s.e<=(4*(s.G-s.bb))))\/(((s.f-(4*s.bb))=(4*(s.G-s.bb)))/\((s.f-(4*s.bb))<=s.e))\/((s.e=(4*(s.G-s.bb)))/\(s.e<=(s.f-(4*s.bb)))))):0<=(((-1)*s.e)+(((-4)*s.bb)+s.f))\/0<=(((-4)*s.G)+s.f)\/False:=by omega
theorem cl316 {s:Site} (h:((((((((((((((0+(5*(2*s.K)))+((-18)*s.H))+19*s.i)+((-1)*s.L))+((-4)*s.S))+1*s.a)+2*s.d)+1*s.j)+((-1)*(s.a%2)))+(4*(s.d+2*s.C)))+((-2)*s.R))+3*s.T)+2*s.w) < 0)):0<=((-1)+(((-19)*s.i)+(18*s.H+(((-1)*s.j)+(((-6)*s.d)+(((-10)*s.K)+(s.L+(2*s.R+(((-8)*s.C)+(((-3)*s.T)+(4*s.S+(((-2)*(s.a/2))+((-2)*s.w)))))))))))))\/False:=by omega
theorem cl317 {s:Site} (h:(((((((((((((21*(2*s.K-(4*s.H)))-(8*s.L))-(22*s.S))+8*s.a)+5*s.j)-(8*(s.a%2)))+70*s.i)-(13*s.b))+(10*(s.d+2*s.C)))-(12*s.R))+33*s.H)+13*s.w)>=0)):0<=(70*s.i+(((-13)*s.b)+(((-51)*s.H)+(5*s.j+(10*s.d+(42*s.K+(((-8)*s.L)+(((-12)*s.R)+(20*s.C+(((-22)*s.S)+((16*(s.a/2))+13*s.w)))))))))))\/False:=by omega
theorem cl318 {s:Site} (h:((((((((((-2)*s.S)+1*s.a)+3*s.d)-(1*(s.a%2)))+4*s.i)+(3*(s.d+2*s.C)))+2*s.H)+2*s.E)>=0)):0<=(2*s.i+(s.H+(s.E+(3*s.d+(3*s.C+(((-1)*s.S)+(s.a/2)))))))\/False:=by omega
theorem cl319 {s:Site} (h:(((((((((((4*(2*s.K-(4*s.H)))+((-1)*s.L))+((-5)*s.S))+1*s.a)+2*s.d)+((-1)*(s.a%2)))+14*s.i)+(2*(s.d+2*s.C)))+((-1)*s.R))+1*s.w)>=0)):0<=(14*s.i+(((-16)*s.H)+(4*s.d+(8*s.K+(((-1)*s.L)+(((-1)*s.R)+(4*s.C+(((-5)*s.S)+((2*(s.a/2))+s.w)))))))))\/False:=by omega
theorem cl320 {s:Site} (h:((((((((((((7*(2*s.K-(4*s.H)))-(3*s.L))-(6*s.S))+1*s.a)+3*s.d)-(1*(s.a%2)))+25*s.i)-(1*s.b))+(3*(s.d+2*s.C)))-(2*s.R))+2*s.w)>=0)):0<=(25*s.i+(((-1)*s.b)+(((-28)*s.H)+(6*s.d+(14*s.K+(((-3)*s.L)+(((-2)*s.R)+(6*s.C+(((-6)*s.S)+((2*(s.a/2))+2*s.w))))))))))\/False:=by omega
theorem cl321 {s:Site} (h:((((((((((((((38*(2*s.K-(4*s.H)))-(21*s.L))-(43*s.S))+17*s.a)-(10*s.d))+24*s.j)-(17*(s.a%2)))+130*s.i)-(8*s.b))+(38*(s.d+2*s.C)))-(31*s.R))+21*s.H)+32*s.w)>=0)):0<=(130*s.i+(((-8)*s.b)+(((-131)*s.H)+(24*s.j+(28*s.d+(76*s.K+(((-21)*s.L)+(((-31)*s.R)+(76*s.C+(((-43)*s.S)+((34*(s.a/2))+32*s.w)))))))))))\/False:=by omega
theorem cl322 {s:Site} (h:((((-((((s.K-s.a)-(2*s.R))+((((s.j+2*s.g)+s.T)-s.a)-(2*s.R)))%2))<=s.w)\/(((((((s.j+s.g)+s.aa)-s.a)-s.R)-s.ly)-((s.R-s.T)%2))<=s.w))/\((((-(((s.K-s.a)-(2*s.R))%2))-s.ly)<=s.w)\/(((((((s.j+s.g)+s.aa)-s.a)-s.R)-s.ly)-((s.g-s.aa)%2))<=s.w))/\((((-(s.ly%2))-((s.K-s.a)-(2*s.R)))<=s.w)\/(((((((s.j+s.g)+s.aa)-s.a)-s.R)-s.ly)-((s.g-s.aa)%2))<=s.w))/\(((-(((((s.K-s.a)-(2*s.R))+((((s.j+2*s.g)+s.T)-s.a)-(2*s.R)))+(s.R-s.T))%2))<=s.w)\/(((((((s.j+2*s.g)+s.T)-s.a)-(2*s.R))-s.ly)-((s.R-s.T)%2))<=s.w))/\(((-(((((s.K-s.a)-(2*s.R))+s.ly)+(s.g-s.aa))%2))<=s.w)\/(((((((s.j+2*s.g)+s.T)-s.a)-(2*s.R))-s.ly)-((s.g-s.aa)%2))<=s.w)))):0<=(((-1)*s.a)+(s.K+(((-2)*s.R)+(s.ly+(s.w+((-2)*(s.ly/2)))))))\/0<=(s.a+(((-2)*s.aa)+(((-1)*s.j)+(s.R+(s.ly+(s.w+((-2)*((s.g-s.aa)/2))))))))\/False:=by omega
theorem cl323 {s:Site} (h:((((-((((s.K-s.a)-(2*s.R))+((((s.j+2*s.g)+s.T)-s.a)-(2*s.R)))%2))<=s.w)\/(((((((s.j+s.g)+s.aa)-s.a)-s.R)-s.ly)-((s.R-s.T)%2))<=s.w))/\((((-(((s.K-s.a)-(2*s.R))%2))-s.ly)<=s.w)\/(((((((s.j+s.g)+s.aa)-s.a)-s.R)-s.ly)-((s.g-s.aa)%2))<=s.w))/\((((-(s.ly%2))-((s.K-s.a)-(2*s.R)))<=s.w)\/(((((((s.j+s.g)+s.aa)-s.a)-s.R)-s.ly)-((s.g-s.aa)%2))<=s.w))/\(((-(((((s.K-s.a)-(2*s.R))+((((s.j+2*s.g)+s.T)-s.a)-(2*s.R)))+(s.R-s.T))%2))<=s.w)\/(((((((s.j+2*s.g)+s.T)-s.a)-(2*s.R))-s.ly)-((s.R-s.T)%2))<=s.w))/\(((-(((((s.K-s.a)-(2*s.R))+s.ly)+(s.g-s.aa))%2))<=s.w)\/(((((((s.j+2*s.g)+s.T)-s.a)-(2*s.R))-s.ly)-((s.g-s.aa)%2))<=s.w)))):0<=(((-1)*s.a)+(s.K+(((-2)*s.R)+(s.ly+(s.w+((-2)*(((s.K-s.a)-(2*s.R))/2)))))))\/0<=(s.a+(((-2)*s.aa)+(((-1)*s.j)+(s.R+(s.ly+(s.w+((-2)*((s.g-s.aa)/2))))))))\/False:=by omega
theorem cl324 (s:Site):0<=(1+(((-1)*s.g)+(s.aa+(2*((s.g-s.aa)/2)))))\/False:=by omega
theorem cl325 {s:Site} (h:(((((((-s.L)-s.j)+2*s.G)-(2*s.g))=((2*s.R+2*s.C)-(2*s.g)))/\(((((-s.L)-s.j)+2*s.G)-(2*s.g))<=2*s.U))\/((((2*s.R+2*s.C)-(2*s.g))=2*s.U)/\(((2*s.R+2*s.C)-(2*s.g))<=((((-s.L)-s.j)+2*s.G)-(2*s.g))))\/((((((-s.L)-s.j)+2*s.G)-(2*s.g))=2*s.U)/\(((((-s.L)-s.j)+2*s.G)-(2*s.g))<=((2*s.R+2*s.C)-(2*s.g)))))):0<=(((-2)*s.G)+(s.j+(s.L+(2*s.R+2*s.C))))\/0<=(s.g+(((-1)*s.R)+(((-1)*s.C)+s.U)))\/False:=by omega
theorem cl326 {s:Site} (h:(((((((-s.L)-s.j)+2*s.G)-(2*s.g))=((2*s.R+2*s.C)-(2*s.g)))/\(((((-s.L)-s.j)+2*s.G)-(2*s.g))<=2*s.U))\/((((2*s.R+2*s.C)-(2*s.g))=2*s.U)/\(((2*s.R+2*s.C)-(2*s.g))<=((((-s.L)-s.j)+2*s.G)-(2*s.g))))\/((((((-s.L)-s.j)+2*s.G)-(2*s.g))=2*s.U)/\(((((-s.L)-s.j)+2*s.G)-(2*s.g))<=((2*s.R+2*s.C)-(2*s.g)))))):0<=(2*s.G+(((-1)*s.j)+(((-1)*s.L)+(((-2)*s.R)+((-2)*s.C)))))\/0<=(((-2)*s.g)+(2*s.G+(((-1)*s.j)+(((-1)*s.L)+((-2)*s.U)))))\/False:=by omega
theorem cl327 {s:Site} (h:(((((((-s.L)-s.j)+2*s.G)-(2*s.g))=((2*s.R+2*s.C)-(2*s.g)))/\(((((-s.L)-s.j)+2*s.G)-(2*s.g))<=2*s.U))\/((((2*s.R+2*s.C)-(2*s.g))=2*s.U)/\(((2*s.R+2*s.C)-(2*s.g))<=((((-s.L)-s.j)+2*s.G)-(2*s.g))))\/((((((-s.L)-s.j)+2*s.G)-(2*s.g))=2*s.U)/\(((((-s.L)-s.j)+2*s.G)-(2*s.g))<=((2*s.R+2*s.C)-(2*s.g)))))):0<=(2*s.G+(((-1)*s.j)+(((-1)*s.L)+(((-2)*s.R)+((-2)*s.C)))))\/0<=(2*s.g+(((-2)*s.G)+(s.j+(s.L+2*s.U))))\/False:=by omega
theorem cl328 {s:Site} (h:(((((((s.j+2*s.g)+s.T)-s.a)-(2*s.R))=((((s.j+s.g)+s.aa)-s.a)-s.R))/\(((((s.j+2*s.g)+s.T)-s.a)-(2*s.R))<=s.ly))\/((((((s.j+s.g)+s.aa)-s.a)-s.R)=s.ly)/\(((((s.j+s.g)+s.aa)-s.a)-s.R)<=((((s.j+2*s.g)+s.T)-s.a)-(2*s.R))))\/((((((s.j+2*s.g)+s.T)-s.a)-(2*s.R))=s.ly)/\(((((s.j+2*s.g)+s.T)-s.a)-(2*s.R))<=((((s.j+s.g)+s.aa)-s.a)-s.R))))):0<=(((-1)*s.g)+(s.aa+(s.R+((-1)*s.T))))\/0<=(s.a+(((-1)*s.g)+(((-1)*s.aa)+(((-1)*s.j)+(s.R+s.ly)))))\/False:=by omega
theorem cl329 {s:Site} (h:(((s.e+s.j)+2*s.aa)>=0)):0<=(s.e+(2*s.aa+s.j))\/False:=by omega
theorem cl330 {s:Site} (h:((s.L%2)=s.f)):0<=(((-1)*s.f)+(s.L+((-2)*(s.L/2))))\/False:=by omega
theorem cl331 (s:Site):((-1)+(((-1)*s.i)+(((-1)*s.h)+(2*s.g+(s.j+((-1)*((s.m+1)/2))))))) < 0\/0<=(s.i+(s.h+(((-2)*s.g)+(((-1)*s.j)+(((s.m+1)/2)+(if (((((s.j+2*s.g)-((s.m+1)/2))-s.h)-s.i)<=0) then 0 else ((((s.j+2*s.g)-((s.m+1)/2))-s.h)-s.i):ℤ))))))\/False:=by split_ifs at * <;> omega
theorem cl332 {s:Site} (h:(((((((((0+2*s.H)+4*s.i)+((-2)*s.S))+1*s.a)+3*s.d)+((-1)*(s.a%2)))+(3*(s.d+2*s.C)))+2*s.E) < 0)):0<=((-1)+(((-2)*s.i)+(((-1)*s.H)+(((-1)*s.E)+(((-3)*s.d)+(((-3)*s.C)+(s.S+((-1)*(s.a/2)))))))))\/False:=by omega
theorem cl333 {s:Site} (h:(((((((-s.L)-s.j)+2*s.G)-(2*s.g))=((2*s.R+2*s.C)-(2*s.g)))/\(((((-s.L)-s.j)+2*s.G)-(2*s.g))<=2*s.U))\/((((2*s.R+2*s.C)-(2*s.g))=2*s.U)/\(((2*s.R+2*s.C)-(2*s.g))<=((((-s.L)-s.j)+2*s.G)-(2*s.g))))\/((((((-s.L)-s.j)+2*s.G)-(2*s.g))=2*s.U)/\(((((-s.L)-s.j)+2*s.G)-(2*s.g))<=((2*s.R+2*s.C)-(2*s.g)))))):0<=(2*s.g+(((-2)*s.G)+(s.j+(s.L+2*s.U))))\/0<=(s.g+(((-1)*s.R)+(((-1)*s.C)+s.U)))\/False:=by omega
theorem cl334 {s:Site} (h:((((s.yVal-(4*s.aa))=(s.f-(4*s.bb)))/\((s.yVal-(4*s.aa))<=((4*s.C-(4*s.aa))-(4*s.bb))))\/(((s.f-(4*s.bb))=((4*s.C-(4*s.aa))-(4*s.bb)))/\((s.f-(4*s.bb))<=(s.yVal-(4*s.aa))))\/(((s.yVal-(4*s.aa))=((4*s.C-(4*s.aa))-(4*s.bb)))/\((s.yVal-(4*s.aa))<=(s.f-(4*s.bb)))))):0<=(((-4)*s.aa)+(4*s.bb+(s.yVal+((-1)*s.f))))\/0<=(4*s.bb+(s.yVal+((-4)*s.C)))\/False:=by omega
theorem cl335 {s:Site} (h:(((s.e=(s.f-(4*s.bb)))/\(s.e<=(4*(s.G-s.bb))))\/(((s.f-(4*s.bb))=(4*(s.G-s.bb)))/\((s.f-(4*s.bb))<=s.e))\/((s.e=(4*(s.G-s.bb)))/\(s.e<=(s.f-(4*s.bb)))))):0<=(s.e+(4*s.bb+((-1)*s.f)))\/0<=(((-1)*s.e)+(4*s.G+((-4)*s.bb)))\/False:=by omega
theorem cl336 {s:Site} (h:((((((((0+(2*(2*s.K)))+((-8)*s.H))+((-2)*s.L))+6*s.i)+((-2)*s.R))+2*s.w)+3*s.sec) < 0)):0<=((-1)+(((-6)*s.i)+(8*s.H+(((-4)*s.K)+(2*s.L+(2*s.R+(((-2)*s.w)+((-3)*s.sec))))))))\/False:=by omega
theorem cl337 {s:Site} (h:(((((((0+(1*(2*s.K-(4*s.H))))+((-1)*s.L))+3*s.i)+((-1)*s.R))+1*s.w)+2*s.sec)>=0)):0<=(3*s.i+(((-4)*s.H)+(2*s.K+(((-1)*s.L)+(((-1)*s.R)+(s.w+2*s.sec))))))\/False:=by omega
theorem cl338 {s:Site} (h:(((((s.U-s.T)-s.bb)-(((s.U-s.T)-s.bb)%2))+2*s.bb)<=s.sec)):0<=(((-2)*s.bb)+(s.sec+((-2)*(((s.U-s.T)-s.bb)/2))))\/False:=by omega
theorem cl339 (s:Site):0<=(1+(s.bb+(s.T+(((-1)*s.U)+(2*(((s.U-s.T)-s.bb)/2))))))\/False:=by omega
theorem cl340 {s:Site} (h:((s.G-(s.G%2))<=s.sec)):0<=(((-2)*(s.G/2))+s.sec)\/False:=by omega
theorem cl341 (s:Site):0<=(1+(((-1)*s.G)+(2*(s.G/2))))\/False:=by omega
theorem cl342 {s:Site} (h:(((s.C=(s.g+s.bb))/\(s.C<=(s.G+s.aa)))\/(((s.g+s.bb)=(s.G+s.aa))/\((s.g+s.bb)<=s.C))\/((s.C=(s.G+s.aa))/\(s.C<=(s.g+s.bb))))):0<=(s.g+(s.bb+((-1)*s.C)))\/0<=(((-1)*s.g)+(s.G+(s.aa+((-1)*s.bb))))\/False:=by omega
theorem cl343 {s:Site} (h:(((s.e=(s.f-(4*s.bb)))/\(s.e<=(4*(s.G-s.bb))))\/(((s.f-(4*s.bb))=(4*(s.G-s.bb)))/\((s.f-(4*s.bb))<=s.e))\/((s.e=(4*(s.G-s.bb)))/\(s.e<=(s.f-(4*s.bb)))))):0<=(((-1)*s.e)+(4*s.G+((-4)*s.bb)))\/0<=(((-4)*s.G)+s.f)\/False:=by omega
theorem cl344 {s:Site} (h:(((((((((((0+(2*(2*s.K)))+((-8)*s.H))+11*s.i)+((-2)*s.S))+1*s.a)+1*s.j)+((-1)*(s.a%2)))+(2*(s.d+2*s.C)))+2*s.T)+1*s.Pay) < 0)):0<=((-1)+(((-11)*s.i)+(8*s.H+(((-1)*s.j)+(((-2)*s.d)+(((-4)*s.K)+(((-4)*s.C)+(((-2)*s.T)+(2*s.S+(((-2)*(s.a/2))+((-1)*s.Pay)))))))))))\/False:=by omega
theorem cl345 {s:Site} (h:((((((((((0+(2*(2*s.K-(4*s.H))))+((-1)*s.S))+1*s.a)+1*s.d)+((-1)*(s.a%2)))+7*s.i)+(1*(s.d+2*s.C)))+2*s.T)+1*s.Pay)>=0)):0<=(7*s.i+(((-8)*s.H)+(2*s.d+(4*s.K+(2*s.C+(2*s.T+(((-1)*s.S)+((2*(s.a/2))+s.Pay))))))))\/False:=by omega
theorem cl346 {s:Site} (h:((s.G%8)=0)):0<=(((-1)*s.G)+(8*(s.G/8)))\/False:=by omega
theorem cl347 (s:Site):0<=(s.G+((-8)*(s.G/8)))\/False:=by omega
theorem cl348 {s:Site} (h:(((s.R-s.T)-((s.R-s.T)%16))<=s.Pay)):0<=(((-16)*((s.R-s.T)/16))+s.Pay)\/False:=by omega
theorem cl349 (s:Site):0<=(15+(((-1)*s.R)+(s.T+(16*((s.R-s.T)/16)))))\/False:=by omega
theorem cl350 {s:Site} (h:(((((((-s.L)-s.j)+2*s.bb)-(2*s.aa))=((2*s.T+2*s.C)-(2*s.aa)))/\(((((-s.L)-s.j)+2*s.bb)-(2*s.aa))<=2*s.U))\/((((2*s.T+2*s.C)-(2*s.aa))=2*s.U)/\(((2*s.T+2*s.C)-(2*s.aa))<=((((-s.L)-s.j)+2*s.bb)-(2*s.aa))))\/((((((-s.L)-s.j)+2*s.bb)-(2*s.aa))=2*s.U)/\(((((-s.L)-s.j)+2*s.bb)-(2*s.aa))<=((2*s.T+2*s.C)-(2*s.aa)))))):0<=(2*s.bb+(((-1)*s.j)+(((-1)*s.L)+(((-2)*s.C)+((-2)*s.T)))))\/0<=(2*s.aa+(((-2)*s.bb)+(s.j+(s.L+2*s.U))))\/False:=by omega
theorem cl351 {s:Site} (h:(((s.C=(s.g+s.bb))/\(s.C<=(s.G+s.aa)))\/(((s.g+s.bb)=(s.G+s.aa))/\((s.g+s.bb)<=s.C))\/((s.C=(s.G+s.aa))/\(s.C<=(s.g+s.bb))))):0<=(((-1)*s.g)+(((-1)*s.bb)+s.C))\/0<=(((-1)*s.g)+(s.G+(s.aa+((-1)*s.bb))))\/0<=(((-1)*s.G)+(((-1)*s.aa)+s.C))\/False:=by omega
theorem cl352 {s:Site} (h:((((((((((((0+(4*(2*s.K)))+((-16)*s.H))+14*s.i)+((-1)*s.L))+((-5)*s.S))+1*s.a)+2*s.d)+((-1)*(s.a%2)))+(2*(s.d+2*s.C)))+((-1)*s.R))+1*s.w) < 0)):0<=((-1)+(((-14)*s.i)+(16*s.H+(((-4)*s.d)+(((-8)*s.K)+(s.L+(s.R+(((-4)*s.C)+(5*s.S+(((-2)*(s.a/2))+((-1)*s.w)))))))))))\/False:=by omega
theorem cl353 {s:Site} (h:(((((((((((((16*(2*s.K-(4*s.H)))-(5*s.L))-(18*s.S))+5*s.a)+6*s.d)+1*s.j)-(5*(s.a%2)))+55*s.i)+(8*(s.d+2*s.C)))-(6*s.R))+11*s.H)+6*s.w)>=0)):0<=(55*s.i+(((-53)*s.H)+(s.j+(14*s.d+(32*s.K+(((-5)*s.L)+(((-6)*s.R)+(16*s.C+(((-18)*s.S)+((10*(s.a/2))+6*s.w))))))))))\/False:=by omega
theorem cl354 {s:Site} (h:((((((((0+(2*(2*s.K-(4*s.H))))+((-1)*s.L))+((-1)*s.S))+6*s.i)+((-1)*s.R))+1*s.H)+1*s.w)>=0)):0<=(6*s.i+(((-7)*s.H)+(4*s.K+(((-1)*s.L)+(((-1)*s.R)+(((-1)*s.S)+s.w))))))\/False:=by omega
theorem cl355 {s:Site} (h:(((((((((((4*(2*s.K-(4*s.H)))-s.L)-(4*s.S))+s.a)+s.d)-(s.a%2))+14*s.i)-(4*s.b))+(s.d+2*s.C))+s.w)>=0)):0<=(14*s.i+(((-4)*s.b)+(((-16)*s.H)+(2*s.d+(8*s.K+(((-1)*s.L)+(2*s.C+(((-4)*s.S)+((2*(s.a/2))+s.w)))))))))\/False:=by omega
theorem cl356 {s:Site} (h:(((s.G-s.bb)%4)=0)):0<=(((-1)*s.G)+(s.bb+(4*((s.G-s.bb)/4))))\/False:=by omega
theorem cl357 (s:Site):0<=(s.G+(((-1)*s.bb)+((-4)*((s.G-s.bb)/4))))\/False:=by omega
theorem cl358 {s:Site} (h:(((((((((((0+(5*(2*s.K)))+((-20)*s.H))+18*s.i)+((-1)*s.L))+((-6)*s.S))+1*s.a)+4*s.d)+((-1)*s.j))+((-1)*(s.a%2)))+(2*(s.d+2*s.C))) < 0)):0<=((-1)+(((-18)*s.i)+(20*s.H+(s.j+(((-6)*s.d)+(((-10)*s.K)+(s.L+(((-4)*s.C)+(6*s.S+((-2)*(s.a/2)))))))))))\/False:=by omega
theorem cl359 {s:Site} (h:(((((((-s.L)-s.j)+2*s.bb)-(2*s.aa))=((2*s.T+2*s.C)-(2*s.aa)))/\(((((-s.L)-s.j)+2*s.bb)-(2*s.aa))<=2*s.U))\/((((2*s.T+2*s.C)-(2*s.aa))=2*s.U)/\(((2*s.T+2*s.C)-(2*s.aa))<=((((-s.L)-s.j)+2*s.bb)-(2*s.aa))))\/((((((-s.L)-s.j)+2*s.bb)-(2*s.aa))=2*s.U)/\(((((-s.L)-s.j)+2*s.bb)-(2*s.aa))<=((2*s.T+2*s.C)-(2*s.aa)))))):0<=(((-2)*s.bb)+(s.j+(s.L+(2*s.C+2*s.T))))\/0<=(((-1)*s.aa)+(s.C+(s.T+((-1)*s.U))))\/0<=(((-2)*s.aa)+(2*s.bb+(((-1)*s.j)+(((-1)*s.L)+((-2)*s.U)))))\/False:=by omega
theorem cl360 {s:Site} (h:(((((((-s.L)-s.j)+2*s.bb)-(2*s.aa))=((2*s.T+2*s.C)-(2*s.aa)))/\(((((-s.L)-s.j)+2*s.bb)-(2*s.aa))<=2*s.U))\/((((2*s.T+2*s.C)-(2*s.aa))=2*s.U)/\(((2*s.T+2*s.C)-(2*s.aa))<=((((-s.L)-s.j)+2*s.bb)-(2*s.aa))))\/((((((-s.L)-s.j)+2*s.bb)-(2*s.aa))=2*s.U)/\(((((-s.L)-s.j)+2*s.bb)-(2*s.aa))<=((2*s.T+2*s.C)-(2*s.aa)))))):0<=(2*s.bb+(((-1)*s.j)+(((-1)*s.L)+(((-2)*s.C)+((-2)*s.T)))))\/0<=(s.aa+(((-1)*s.C)+(((-1)*s.T)+s.U)))\/0<=(((-2)*s.aa)+(2*s.bb+(((-1)*s.j)+(((-1)*s.L)+((-2)*s.U)))))\/False:=by omega
theorem cl361 (s:Site):0<=(((-1)*(if (((((s.j+2*s.g)-((s.m+1)/2))-s.h)-s.i)<=0) then 0 else ((((s.j+2*s.g)-((s.m+1)/2))-s.h)-s.i):ℤ))+(2*(((if (((((s.j+2*s.g)-((s.m+1)/2))-s.h)-s.i)<=0) then 0 else ((((s.j+2*s.g)-((s.m+1)/2))-s.h)-s.i):ℤ)+1)/2)))\/False:=by split_ifs at * <;> omega
theorem cl362 {s:Site} (h:((((s.yVal-(4*s.aa))=(s.f-(4*s.bb)))/\((s.yVal-(4*s.aa))<=((4*s.C-(4*s.aa))-(4*s.bb))))\/(((s.f-(4*s.bb))=((4*s.C-(4*s.aa))-(4*s.bb)))/\((s.f-(4*s.bb))<=(s.yVal-(4*s.aa))))\/(((s.yVal-(4*s.aa))=((4*s.C-(4*s.aa))-(4*s.bb)))/\((s.yVal-(4*s.aa))<=(s.f-(4*s.bb)))))):0<=(4*s.aa+(((-4)*s.bb)+(((-1)*s.yVal)+s.f)))\/0<=(4*s.aa+(s.f+((-4)*s.C)))\/0<=(4*s.bb+(s.yVal+((-4)*s.C)))\/False:=by omega
theorem cl363 {s:Site} (h:((((s.yVal-(4*s.aa))=(s.f-(4*s.bb)))/\((s.yVal-(4*s.aa))<=((4*s.C-(4*s.aa))-(4*s.bb))))\/(((s.f-(4*s.bb))=((4*s.C-(4*s.aa))-(4*s.bb)))/\((s.f-(4*s.bb))<=(s.yVal-(4*s.aa))))\/(((s.yVal-(4*s.aa))=((4*s.C-(4*s.aa))-(4*s.bb)))/\((s.yVal-(4*s.aa))<=(s.f-(4*s.bb)))))):0<=(((-4)*s.aa)+(4*s.bb+(s.yVal+((-1)*s.f))))\/0<=(4*s.aa+(s.f+((-4)*s.C)))\/0<=(4*s.bb+(s.yVal+((-4)*s.C)))\/False:=by omega
theorem cl364 {s:Site} (h:(((s.C=(s.g+s.bb))/\(s.C<=(s.G+s.aa)))\/(((s.g+s.bb)=(s.G+s.aa))/\((s.g+s.bb)<=s.C))\/((s.C=(s.G+s.aa))/\(s.C<=(s.g+s.bb))))):0<=(s.g+(s.bb+((-1)*s.C)))\/0<=(s.g+(((-1)*s.G)+(((-1)*s.aa)+s.bb)))\/0<=(((-1)*s.G)+(((-1)*s.aa)+s.C))\/False:=by omega
theorem cl365 {s:Site} (h:((((((((((((0+(279*(2*s.K)))+((-1112)*s.H))+1104*s.i)+((-168)*s.b))+((-536)*s.S))+136*s.a)+272*s.d)+((-8)*s.j))+((-136)*(s.a%2)))+(256*(s.d+2*s.C)))+8*s.R) < 0)):0<=((-1)+(((-552)*s.i)+(84*s.b+(556*s.H+(4*s.j+(((-264)*s.d)+(((-279)*s.K)+(((-4)*s.R)+(((-256)*s.C)+(268*s.S+((-136)*(s.a/2))))))))))))\/False:=by omega
theorem cl366 {s:Site} (h:((((((((((((35*(2*s.K-(4*s.H)))+((-67)*s.S))+17*s.a)+34*s.d)+((-1)*s.j))+((-17)*(s.a%2)))+138*s.i)+((-21)*s.b))+(32*(s.d+2*s.C)))+1*s.R)+1*s.H)>=0)):0<=(138*s.i+(((-21)*s.b)+(((-139)*s.H)+(((-1)*s.j)+(66*s.d+(70*s.K+(s.R+(64*s.C+(((-67)*s.S)+(34*(s.a/2)))))))))))\/False:=by omega
theorem cl367 {s:Site} (h:((s.G%2)=0)):0<=(((-1)*s.G)+(2*(s.G/2)))\/False:=by omega
theorem cl368 (s:Site):0<=(s.G+((-2)*(s.G/2)))\/False:=by omega
theorem cl369 {s:Site} (h:(((s.R-s.T)%64)=0)):0<=(((-1)*s.R)+(s.T+(64*((s.R-s.T)/64))))\/False:=by omega
theorem cl370 (s:Site):0<=(s.R+(((-1)*s.T)+((-64)*((s.R-s.T)/64))))\/False:=by omega
theorem cl371 {s:Site} (h:(((((((-s.L)-s.j)+2*s.G)-(2*s.g))=((2*s.R+2*s.C)-(2*s.g)))/\(((((-s.L)-s.j)+2*s.G)-(2*s.g))<=2*s.U))\/((((2*s.R+2*s.C)-(2*s.g))=2*s.U)/\(((2*s.R+2*s.C)-(2*s.g))<=((((-s.L)-s.j)+2*s.G)-(2*s.g))))\/((((((-s.L)-s.j)+2*s.G)-(2*s.g))=2*s.U)/\(((((-s.L)-s.j)+2*s.G)-(2*s.g))<=((2*s.R+2*s.C)-(2*s.g)))))):0<=(2*s.g+(((-2)*s.G)+(s.j+(s.L+2*s.U))))\/0<=(((-1)*s.g)+(s.R+(s.C+((-1)*s.U))))\/False:=by omega
theorem cl372 {s:Site} (h:((((s.bb+s.R)=(s.G+s.T))/\((s.bb+s.R)<=s.U))\/(((s.G+s.T)=s.U)/\((s.G+s.T)<=(s.bb+s.R)))\/(((s.bb+s.R)=s.U)/\((s.bb+s.R)<=(s.G+s.T))))):0<=(((-1)*s.G)+(s.bb+(s.R+((-1)*s.T))))\/0<=(((-1)*s.G)+(((-1)*s.T)+s.U))\/0<=(s.bb+(s.R+((-1)*s.U)))\/False:=by omega
theorem cl373 {s:Site} (h:(((((((((((((((((0+(16*(2*s.K)))+((-48)*s.H))+60*s.i)+((-9)*s.b))+((-2)*s.L))+((-17)*s.S))+6*s.a)+10*s.d)+1*s.j)+((-6)*(s.a%2)))+6*s.aa)+(7*(s.d+2*s.C)))+((-1)*s.R))+6*s.T)+3*s.v)+3*s.Pay) < 0)):0<=((-1)+(((-60)*s.i)+(9*s.b+(48*s.H+(((-6)*s.aa)+(((-1)*s.j)+(((-17)*s.d)+(((-32)*s.K)+(2*s.L+(s.R+(((-14)*s.C)+(((-6)*s.T)+(17*s.S+(((-12)*(s.a/2))+(((-3)*s.v)+((-3)*s.Pay))))))))))))))))\/False:=by omega
theorem cl374 {s:Site} (h:(((((((((((((((((17*(2*s.K-(4*s.H)))-(4*s.L))-(13*s.S))+4*s.a)+8*s.d)+1*s.j)-(4*(s.a%2)))+80*s.i)-(25*s.b))+6*s.aa)+(4*(s.d+2*s.C)))-(2*s.R))+32*s.H)+6*s.T)+3*s.v)+3*s.Pay)>=0)):0<=(80*s.i+(((-25)*s.b)+(((-36)*s.H)+(6*s.aa+(s.j+(12*s.d+(34*s.K+(((-4)*s.L)+(((-2)*s.R)+(8*s.C+(6*s.T+(((-13)*s.S)+((8*(s.a/2))+(3*s.v+3*s.Pay))))))))))))))\/False:=by omega
theorem cl375 {s:Site} (h:((((((((((((((38*(2*s.K-(4*s.H)))-(6*s.L))-(44*s.S))+10*s.a)+22*s.d)-(4*s.j))-(10*(s.a%2)))+131*s.i)-(15*s.b))+8*s.aa)+(6*(s.d+2*s.C)))-(1*s.R))+4*s.v)>=0)):0<=(131*s.i+(((-15)*s.b)+(((-152)*s.H)+(8*s.aa+(((-4)*s.j)+(28*s.d+(76*s.K+(((-6)*s.L)+(((-1)*s.R)+(12*s.C+(((-44)*s.S)+((20*(s.a/2))+4*s.v))))))))))))\/False:=by omega
theorem cl376 {s:Site} (h:((((((((((((((25*(2*s.K-(4*s.H)))-(5*s.L))-(28*s.S))+6*s.a)+12*s.d)-(6*(s.a%2)))+87*s.i)-(9*s.b))+8*s.aa)+(4*(s.d+2*s.C)))-(2*s.R))+21*s.H)+4*s.v)>=0)):0<=(87*s.i+(((-9)*s.b)+(((-79)*s.H)+(8*s.aa+(16*s.d+(50*s.K+(((-5)*s.L)+(((-2)*s.R)+(8*s.C+(((-28)*s.S)+((12*(s.a/2))+4*s.v)))))))))))\/False:=by omega
theorem cl377 {s:Site} (h:(((((((((((0+(2*(2*s.K-(4*s.H))))+((-1)*s.S))+1*s.a)+((-1)*s.d))+1*s.j)+((-1)*(s.a%2)))+8*s.i)+(1*(s.d+2*s.C)))+2*s.T)+1*s.Pay)>=0)):0<=(8*s.i+(((-8)*s.H)+(s.j+(4*s.K+(2*s.C+(2*s.T+(((-1)*s.S)+((2*(s.a/2))+s.Pay))))))))\/False:=by omega
theorem cl378 {s:Site} (h:((((((((((2*(2*s.K-(4*s.H)))+((-2)*s.S))+1*s.a)+1*s.j)+((-1)*(s.a%2)))+11*s.i)+(2*(s.d+2*s.C)))+2*s.T)+1*s.Pay)>=0)):0<=(11*s.i+(((-8)*s.H)+(s.j+(2*s.d+(4*s.K+(4*s.C+(2*s.T+(((-2)*s.S)+((2*(s.a/2))+s.Pay)))))))))\/False:=by omega
theorem cl379 {s:Site} (h:(((((((((((((161*(2*s.K-(4*s.H)))-(26*s.L))-(188*s.S))+42*s.a)+86*s.d)-(42*(s.a%2)))+568*s.i)-(68*s.b))+68*s.aa)+(18*(s.d+2*s.C)))-(6*s.R))+34*s.v)>=0)):0<=(284*s.i+(((-34)*s.b)+(((-322)*s.H)+(34*s.aa+(52*s.d+(161*s.K+(((-13)*s.L)+(((-3)*s.R)+(18*s.C+(((-94)*s.S)+((42*(s.a/2))+17*s.v)))))))))))\/False:=by omega
theorem cl380 {s:Site} (h:(((((((((((((74*(2*s.K-(4*s.H)))-(8*s.L))-(92*s.S))+24*s.a)+38*s.d)+6*s.j)-(24*(s.a%2)))+265*s.i)-(56*s.b))+50*s.aa)-(3*s.R))+25*s.v)>=0)):0<=(265*s.i+(((-56)*s.b)+(((-296)*s.H)+(50*s.aa+(6*s.j+(38*s.d+(148*s.K+(((-8)*s.L)+(((-3)*s.R)+(((-92)*s.S)+((48*(s.a/2))+25*s.v)))))))))))\/False:=by omega
theorem cl381 {s:Site} (h:((((((((((((((17*(2*s.K-(4*s.H)))-(3*s.L))-(19*s.S))+4*s.a)+7*s.d)+1*s.j)-(4*(s.a%2)))+60*s.i)-(8*s.b))+8*s.aa)+(1*(s.d+2*s.C)))-(1*s.R))+4*s.v)>=0)):0<=(60*s.i+(((-8)*s.b)+(((-68)*s.H)+(8*s.aa+(s.j+(8*s.d+(34*s.K+(((-3)*s.L)+(((-1)*s.R)+(2*s.C+(((-19)*s.S)+((8*(s.a/2))+4*s.v))))))))))))\/False:=by omega
theorem cl382 {s:Site} (h:(((((((((((((21*(2*s.K-(4*s.H)))-(4*s.L))-(24*s.S))+4*s.a)+11*s.d)-(4*(s.a%2)))+74*s.i)-(8*s.b))+8*s.aa)+(3*(s.d+2*s.C)))-(2*s.R))+4*s.v)>=0)):0<=(37*s.i+(((-4)*s.b)+(((-42)*s.H)+(4*s.aa+(7*s.d+(21*s.K+(((-2)*s.L)+(((-1)*s.R)+(3*s.C+(((-12)*s.S)+((4*(s.a/2))+2*s.v)))))))))))\/False:=by omega
theorem cl383 {s:Site} (h:(((((((((((((4*(2*s.K-(4*s.H)))-s.L)-(5*s.S))+s.a)+s.d)+2*s.j)-(s.a%2))+16*s.i)-(4*s.b))+(s.d+2*s.C))-s.R)+(2*(s.v+2*s.aa)))>=0)):0<=(16*s.i+(((-4)*s.b)+(((-16)*s.H)+(4*s.aa+(2*s.j+(2*s.d+(8*s.K+(((-1)*s.L)+(((-1)*s.R)+(2*s.C+(((-5)*s.S)+((2*(s.a/2))+2*s.v))))))))))))\/False:=by omega
theorem cl384 {s:Site} (h:(((((((((((((4*(2*s.K-(4*s.H)))-s.L)-(5*s.S))+s.a)+s.d)+2*s.j)-(s.a%2))+16*s.i)-(3*s.b))+(s.d+2*s.C))-s.R)+(2*(s.v+2*s.aa)))>=0)):0<=(16*s.i+(((-3)*s.b)+(((-16)*s.H)+(4*s.aa+(2*s.j+(2*s.d+(8*s.K+(((-1)*s.L)+(((-1)*s.R)+(2*s.C+(((-5)*s.S)+((2*(s.a/2))+2*s.v))))))))))))\/False:=by omega
theorem cl385 {s:Site} (h:((s.G%4)=0)):0<=(((-1)*s.G)+(4*(s.G/4)))\/False:=by omega
theorem cl386 (s:Site):0<=(s.G+((-4)*(s.G/4)))\/False:=by omega
theorem cl387 (s:Site):0<=(s.R+(((-1)*s.T)+((-16)*((s.R-s.T)/16))))\/False:=by omega
theorem cl388 {s:Site} (h:(((s.g-s.aa)-((s.g-s.aa)%2))<=s.v)):0<=(s.v+((-2)*((s.g-s.aa)/2)))\/False:=by omega
theorem cl389 {s:Site} (h:((((((s.g-s.aa)-((((s.j+s.g)+s.aa)-s.a)-s.R))+s.ly)-((s.K-s.a)-(2*s.R)))-(s.ly%2))<=s.v)):0<=(((-2)*s.a)+(2*s.aa+(s.j+(s.K+(((-3)*s.R)+(s.v+((-2)*(s.ly/2))))))))\/False:=by omega
theorem cl390 {s:Site} (h:((((s.g-s.aa)-((((s.j+s.g)+s.aa)-s.a)-s.R))-(((s.K-s.a)-(2*s.R))%2))<=s.v)):0<=(((-2)*s.a)+(2*s.aa+(s.j+(s.K+(((-3)*s.R)+(((-2)*(((s.K-s.a)-(2*s.R))/2))+s.v))))))\/False:=by omega
theorem cl391 {s:Site} (h:(((((s.K-s.a)-(2*s.R))+((((s.j+2*s.g)+s.T)-s.a)-(2*s.R)))%2)=0)):0<=(2*s.a+(((-2)*s.g)+(((-1)*s.j)+(((-1)*s.K)+(4*s.R+(((-1)*s.T)+(2*((((s.K-s.a)-(2*s.R))+((((s.j+2*s.g)+s.T)-s.a)-(2*s.R)))/2))))))))\/False:=by omega
theorem cl392 (s:Site):0<=(((-2)*s.a)+(2*s.g+(s.j+(s.K+(((-4)*s.R)+(s.T+((-2)*((((s.K-s.a)-(2*s.R))+((((s.j+2*s.g)+s.T)-s.a)-(2*s.R)))/2))))))))\/False:=by omega
theorem cl393 {s:Site} (h:(((0+1*s.j)+1*s.i) < 0)):0<=((-1)+(((-1)*s.i)+((-1)*s.j)))\/False:=by omega
theorem cl394 {s:Site} (h:((((((((((0+(1*(2*s.K)))+((-4)*s.H))+4*s.i)+((-1)*s.L))+1*s.a)+2*s.d)+((-1)*s.j))+((-1)*(s.a%2)))+3*s.sec) < 0)):0<=((-1)+(((-4)*s.i)+(4*s.H+(s.j+(((-2)*s.d)+(((-2)*s.K)+(s.L+(((-2)*(s.a/2))+((-3)*s.sec)))))))))\/False:=by omega
theorem cl395 {s:Site} (h:((((((-s.S)-s.T)-s.bb)-((((-s.S)-s.T)-s.bb)%2))+2*s.bb)<=s.sec)):0<=(((-2)*s.bb)+(s.sec+((-2)*((((-s.S)-s.T)-s.bb)/2))))\/False:=by omega
theorem cl396 (s:Site):0<=(1+(s.bb+(s.T+(s.S+(2*((((-s.S)-s.T)-s.bb)/2))))))\/False:=by omega
theorem cl397 {s:Site} (h:((((s.G-s.bb)-((s.G-s.bb)%2))+2*s.bb)<=s.sec)):0<=(((-2)*s.bb)+(s.sec+((-2)*((s.G-s.bb)/2))))\/False:=by omega
theorem cl398 {s:Site} (h:((s.G-((s.G-s.bb)%2))<=s.sec)):0<=(((-1)*s.bb)+(s.sec+((-2)*((s.G-s.bb)/2))))\/False:=by omega
theorem cl399 (s:Site):0<=(1+(((-1)*s.G)+(s.bb+(2*((s.G-s.bb)/2)))))\/False:=by omega
theorem cl400 (s:Site):0<=(1+(((-1)*s.L)+(2*(s.L/2))))\/False:=by omega
theorem cl401 {s:Site} (h:(((((((((0+(1*(2*s.K)))+((-4)*s.H))+4*s.i)+((-2)*s.S))+1*s.a)+1*s.d)+((-1)*(s.a%2)))+(1*(s.d+2*s.C))) < 0)):0<=((-1)+(((-2)*s.i)+(2*s.H+(((-1)*s.d)+(((-1)*s.K)+(((-1)*s.C)+(s.S+((-1)*(s.a/2)))))))))\/False:=by omega
theorem cl402 {s:Site} (h:(((((((((((((((((0+(123*(2*s.K)))+((-452)*s.H))+468*s.i)+((-24)*s.b))+((-20)*s.L))+((-144)*s.S))+28*s.a)+64*s.d)+((-28)*(s.a%2)))+72*s.aa)+(24*(s.d+2*s.C)))+((-24)*s.R))+36*s.v)+24*s.j)+16*s.T)+8*s.Pay) < 0)):0<=((-1)+(((-234)*s.i)+(12*s.b+(226*s.H+(((-36)*s.aa)+(((-12)*s.j)+(((-44)*s.d)+(((-123)*s.K)+(10*s.L+(12*s.R+(((-24)*s.C)+(((-8)*s.T)+(72*s.S+(((-28)*(s.a/2))+(((-18)*s.v)+((-4)*s.Pay))))))))))))))))\/False:=by omega
theorem cl403 {s:Site} (h:(((((((((((((((((16*(2*s.K-(4*s.H)))-(2*s.L))-(17*s.S))+6*s.a)+10*s.d)+1*s.j)-(6*(s.a%2)))+60*s.i)-(9*s.b))+6*s.aa)+(7*(s.d+2*s.C)))-(1*s.R))+16*s.H)+6*s.T)+3*s.v)+3*s.Pay)>=0)):0<=(60*s.i+(((-9)*s.b)+(((-48)*s.H)+(6*s.aa+(s.j+(17*s.d+(32*s.K+(((-2)*s.L)+(((-1)*s.R)+(14*s.C+(6*s.T+(((-17)*s.S)+((12*(s.a/2))+(3*s.v+3*s.Pay))))))))))))))\/False:=by omega
theorem cl404 {s:Site} (h:(((((((((((((((((9*(2*s.K-(4*s.H)))-(1*s.L))-(10*s.S))+2*s.a)+3*s.d)+5*s.j)-(2*(s.a%2)))+36*s.i)+3*s.b)+10*s.aa)+(2*(s.d+2*s.C)))-(4*s.R))+12*s.H)+4*s.T)+5*s.v)+2*s.Pay)>=0)):0<=(36*s.i+(3*s.b+(((-24)*s.H)+(10*s.aa+(5*s.j+(5*s.d+(18*s.K+(((-1)*s.L)+(((-4)*s.R)+(4*s.C+(4*s.T+(((-10)*s.S)+((4*(s.a/2))+(5*s.v+2*s.Pay))))))))))))))\/False:=by omega
theorem cl405 {s:Site} (h:((1*s.j+1*s.i)>=0)):0<=(s.i+s.j)\/False:=by omega
theorem cl406 {s:Site} (h:(((s.R-s.T)-((s.R-s.T)%8))<=s.Pay)):0<=(((-8)*((s.R-s.T)/8))+s.Pay)\/False:=by omega
theorem cl407 {s:Site} (h:(((((((-s.L)-s.j)+2*s.G)-(2*s.g))=((2*s.R+2*s.C)-(2*s.g)))/\(((((-s.L)-s.j)+2*s.G)-(2*s.g))<=2*s.U))\/((((2*s.R+2*s.C)-(2*s.g))=2*s.U)/\(((2*s.R+2*s.C)-(2*s.g))<=((((-s.L)-s.j)+2*s.G)-(2*s.g))))\/((((((-s.L)-s.j)+2*s.G)-(2*s.g))=2*s.U)/\(((((-s.L)-s.j)+2*s.G)-(2*s.g))<=((2*s.R+2*s.C)-(2*s.g)))))):0<=(2*s.G+(((-1)*s.j)+(((-1)*s.L)+(((-2)*s.R)+((-2)*s.C)))))\/0<=(s.g+(((-1)*s.R)+(((-1)*s.C)+s.U)))\/0<=(((-2)*s.g)+(2*s.G+(((-1)*s.j)+(((-1)*s.L)+((-2)*s.U)))))\/False:=by omega
theorem cl408 (s:Site):0<=(1+(((-1)*s.j)+(2*(s.j/2))))\/False:=by omega
theorem cl409 (s:Site):0<=(s.j+((-2)*(s.j/2)))\/False:=by omega
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60.Wall77
