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
private theorem uAkJ (a b c M γ R T q p V g y d f:G)
  (an:a≠0)
  (ab:a*b=M*(f^2*y))
  (locator:M*d^4=γ^4*y+g^4)
  (wr:q=f*g^2)
  (norm:(a*V^4+b*V^2+c)/a=M^3*R^4+M^4*T^4)
  (line:q*V+p=M*a*(γ*R)^2) :
  (γ^2*a*(V+M*T)^2+(M*f)*d^2*V)^2=γ^4*a*c+M*p^2:=by
 have h:=(div_eq_iff an).mp norm
 have sh:(V+M*T)^4=V^4+(M*T)^4:=add_pow_char_pow V (M*T) 2 2
 have pr:q^2*V^2+p^2=M^2*a^2*(γ*R)^4:=by
  have r:=congrArg (fun w:G => w^2) line
  rw[add_pow_char _ _ 2,mul_pow,mul_pow,mul_pow,←pow_mul] at r
  exact r
 have ax:(M*f)^2*d^4=γ^4*a*b+M*q^2:=by
  rw[mul_assoc (γ^4) a b,ab,wr]
  linear_combination M*f^2*locator
 have out:γ^4*a^2*(V^4+(M*T)^4)+((M*f)^2*d^4)*V^2 =
   γ^4*a*c+M*p^2:=by
  rw[ax]
  linear_combination γ^4*a*h+M*pr+(γ^4*a^2*M^4*T^4+γ^4*a^2*M^3*R^4-
   γ^4*a*c-M*p^2)*CharTwo.two_eq_zero (R:=G)
 rw[add_pow_char _ _ 2]
 calc
  _=γ^4*a^2*(V+M*T)^4+((M*f)^2*d^4)*V^2:=by ring
  _=_:=by rw[sh]; exact out
theorem uC8I (x:L) (a b c M γ R T q p V g y d f Q:G)
  (an:a≠0) (Mn:M≠0) (fn:f≠0) (dn:d≠0) (qn:Q≠0)
  (ab:a*b=M*(f^2*y))
  (locator:M*d^4=γ^4*y+g^4)
  (wr:q=f*g^2)
  (norm:(a*V^4+b*V^2+c)/a=M^3*R^4+M^4*T^4)
  (line:q*V+p=M*a*(γ*R)^2)
  (dq : ∂ (M*f)=Q^2)
  (a0:0≤ ord x a) (m0:0≤ ord x M) (g0:0≤ ord x γ)

  (mf0:0≤ ord x M+ord x f) (da:0≤ ord x (∂ (a*V))) (vn:V≠0)
  (e i m:ℤ) (vo:ord x V=e-i-m) (me:ord x M=e)
  (site:(e=0∧i=0)∨(e=1∧i=0)∨(e=1∧i=1)) (mp:0<m)
  (po:p=0 ∨ (m+1)/2+(e-i)≤ord x p) (co:c=0 ∨ 3*(e-i)≤ord x c) :
   min (max 0 (ord x a + min ((ord x a+3*(e-i)+1)/2) ((m+1)/2+e-i+e) - 1))
     (e+ord x f+2*ord x d) ≤ 2*ord x Q+2*ord x d+ord x a+e-i-m:=by
 let root:=γ^2*a*(V+M*T)^2+(M*f)*d^2*V
 let aux:=M*f*d^2
 have eq:root^2=γ^4*a*c+M*p^2:=uAkJ a b c M γ R T q p V g y d f an ab locator wr norm line

 let lo:=min ((ord x a+3*(e-i)+1)/2) ((m+1)/2+e-i+e)
 have bound (rn:root≠0):lo≤ord x root:=by
  have x1:γ^4*a*c=0 ∨ ord x a+3*(e-i)≤ord x (γ^4*a*c):=by
   by_cases gn:γ=0
   ·left;rw[gn,zero_pow (by decide:(4:ℕ)≠0),zero_mul,zero_mul]
   by_cases cn:c=0
   ·left;rw[cn,mul_zero]
   right
   rw[ord_mul x (mul_ne_zero (pow_ne_zero _ gn) an) cn,ord_mul x (pow_ne_zero _ gn) an,ord_pow x gn]
   have h:=co.resolve_left cn
   clear * - g0 h
   omega
  have x2:M*p^2=0 ∨ e+2*((m+1)/2+(e-i))≤ord x (M*p^2):=by
   by_cases pn:p=0
   ·left;rw[pn,zero_pow (by decide:(2:ℕ)≠0),mul_zero]
   right
   rw[ord_mul x Mn (pow_ne_zero _ pn),ord_pow x pn,me]
   have h:=po.resolve_left pn
   clear * - h
   omega
  have rn2:γ^4*a*c+M*p^2≠0:=by rw[←eq];exact pow_ne_zero _ rn
  have u:=uhn x rn2 x1 x2
  rw[←eq,ord_pow x rn] at u
  unfold lo
  clear * - u site
  omega
 have du : ∂ aux=Q^2*d^2:=by
  dsimp only[aux]
  rw[ugO,uhJ,mul_zero,add_zero,dq]
 have auxid:a*root=(γ*a*(V+M*T))^2+aux*(a*V):=by
  dsimp only[root,aux]
  ring
 have id:Q^2*d^2*(a*V)=∂ (a*root)+aux*∂ (a*V):=by
  rw[auxid,ufR,uhJ,zero_add,ugO,
   du,add_assoc,CharTwo.add_self_eq_zero,add_zero]

 have first:∂ (a*root)=0 ∨ max 0 (ord x a+lo-1)≤ord x (∂ (a*root)):=by
  by_cases rn:root=0
  ·left;rw[rn,mul_zero,umm]
  by_cases zn:∂ (a*root)=0
  ·exact .inl zn
  have t:=ugV x (mul_ne_zero an rn) zn
  rw[ord_mul x an rn] at t
  have h:=bound rn
  have l0:0≤lo:=by unfold lo;clear * - site mp a0;omega
  right
  clear * - h l0 t a0
  omega
 have snd:aux*∂ (a*V)=0 ∨ e+ord x f+2*ord x d≤ord x (aux*∂ (a*V)):=by
  by_cases h:∂ (a*V)=0
  ·left;rw[h,mul_zero]
  right
  have un:aux≠0:=mul_ne_zero (mul_ne_zero Mn fn) (pow_ne_zero _ dn)
  rw[ord_mul x un h]
  dsimp only[aux]
  rw[ord_mul _ (mul_ne_zero Mn fn) (pow_ne_zero _ dn),ord_mul _ Mn fn,ord_pow _ dn,me]
  clear * - da
  omega
 have addn:∂ (a*root)+aux*∂ (a*V)≠0:=by
  rw[←id]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ qn) (pow_ne_zero _ dn)) (mul_ne_zero an vn)
 have h:=uhn x addn first snd
 rw[← id,ord_mul _ (mul_ne_zero (pow_ne_zero _ qn) (pow_ne_zero _ dn)) (mul_ne_zero an vn),
  ord_mul _ (pow_ne_zero _ qn) (pow_ne_zero _ dn),ord_pow _ qn,ord_pow _ dn,ord_mul _ an vn,vo] at h
 change min (max 0 (ord x a+lo-1)) _ ≤ _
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
attribute [local irreducible] Ndom
private theorem nz (p:K[X]) (pn:p≠0):planeMap p≠0:=
 fun z=> pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
private theorem Mn:Ndom≠0:=fun z=> by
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
 have h:=congrArg (fun p:K[X]=> (p.map jK).eval x) loc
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
 ·have yp:yy≠0:=fun e=> pow_ne_zero 4 z (by rw[e,mul_zero,zero_add] at h;exact h.symm)
  rw[rootMultiplicity_eq_zero yp,rootMultiplicity_eq_zero z,Nat.cast_zero,if_neg (by decide)]
private theorem u8r {D:ubN} (s:ubh D) (y:K):
  let v:=planeValue s+planeMap (C y)
  (D.f1.map planeMap).eval (planeValue s)=planeMap (D.gj 2)*v^4+
   planeMap (D.gj 1)*v^2+planeMap (D.f1.eval (C y)):=by
 rw[(unF s).1,uuk]
 simp only[quartic,eval_add,eval_mul,eval_pow,eval_X,eval_C,map_add,map_mul,map_pow]
 exact (u5G _ _ _ _ _).symm

/-- When the orders of the coefficients are 1 and 1 modulo 4, moving the fourth power to the other
side leaves a term whose order lies in a forbidden residue class modulo four. -/
private theorem uAl2 (x:L) {a b c V H M R T:G} {m j:ℤ}
  (an:a≠0) (bn:b≠0) (Mn:M≠0) (Rn:R≠0) (Vn:V≠0)
  (nm:H/a=M^3*R^4+M^4*T^4) (line:H=a*V^4+b*V^2+c)
  (oa:ord x a=1) (ob:ord x b=1+4*j) (om:ord x M=1)
  (ov:ord x V=1-m) (oc:c=0∨3≤ord x c) (hm:2*j<m) (ev:(2-m)%2=0):False:=by
 have low:ord x (b*V^2)=1+4*j+2*(1-m):=by
  rw[ord_mul x bn (pow_ne_zero _ Vn),ord_pow x Vn,ob,ov] <;>
  rfl
 have left:ord x (b*V^2+c)=1+4*j+2*(1-m):=by
  by_cases cn:c=0
  ·rw[cn,add_zero,low]
  have high:=oc.resolve_left cn
  exact (uiJ x (mul_ne_zero bn (pow_ne_zero _ Vn)) cn
   (by clear * - high low hm;omega)).2.trans low
 have eq:b*V^2+c=a*(M^3*R^4)+a*(M*T+V)^4:=by
  have hh:H=(M^3*R^4+M^4*T^4)*a:=(div_eq_iff an).mp nm
  calc
   b*V^2+c = H+a*V^4 := by
    rw[line,add_assoc (a*V^4) (b*V^2) c,add_comm (a*V^4) (b*V^2+c),add_assoc,CharTwo.add_self_eq_zero,add_zero]
   _ = _ :=by
    rw[hh,show (M*T+V)^4=(M*T)^4+V^4 from add_pow_char_pow _ _ 2 2,mul_pow]
    ring
 rw[eq] at left
 have fn:=mul_ne_zero an (mul_ne_zero (pow_ne_zero 3 Mn) (pow_ne_zero 4 Rn))
 have first:ord x (a*(M^3*R^4))=4+4*ord x R:=by
  rw[ord_mul x an (mul_ne_zero (pow_ne_zero _ Mn) (pow_ne_zero _ Rn)),
   ord_mul x (pow_ne_zero _ Mn) (pow_ne_zero _ Rn),ord_pow x Mn,ord_pow x Rn,oa,om]
  norm_num <;> ring
 by_cases zero:M*T+V=0
 ·rw[zero,zero_pow (by decide:(4:ℕ)≠0),mul_zero,add_zero,first] at left
  clear * - left ev;omega
 have sn:=mul_ne_zero an (pow_ne_zero 4 zero)
 have second:ord x (a*(M*T+V)^4)=1+4*ord x (M*T+V):=by
  rw[ord_mul x an (pow_ne_zero _ zero),ord_pow x zero,oa] <;>
  rfl
 obtain lt|ge:=lt_or_ge (ord x (a*(M^3*R^4))) (ord x (a*(M*T+V)^4))
 ·rw[(uiJ x fn sn lt).2,first] at left
  clear * - left ev;omega
 have lt:ord x (a*(M*T+V)^4)<ord x (a*(M^3*R^4)):=by
  clear * - ge first second;omega
 rw[add_comm (a*(M^3*R^4)),(uiJ x sn fn lt).2,second] at left
 clear * - left ev;omega

/-- The normalized mixed term has order in a different residue class
from either summand when the first layer has even order. -/
private theorem uAjV (x:L) {a b c V H M R T:G} {m j α h:ℤ}
  (an:a≠0) (bn:b≠0) (Mn:M≠0) (Rn:R≠0) (Vn:V≠0)
  (nm:H/a=M^3*R^4+M^4*T^4) (line:H=a*V^4+b*V^2+c)
  (oa:ord x a=α) (ob:ord x b=1+h) (om:ord x M=1)
  (ov:ord x V=1-m) (oc:c=0∨3≤ord x c) (hm:h<2*m)
  (ev:(α+1-m)%2=0) (pair:α+h=4*j∨α+h=4*j+1):False:=by
 have low:ord x (b*V^2)=1+h+2*(1-m):=by
  rw[ord_mul x bn (pow_ne_zero _ Vn),ord_pow x Vn,ob,ov] <;>
  rfl
 have left:ord x (b*V^2+c)=1+h+2*(1-m):=by
  by_cases cn:c=0
  ·rw[cn,add_zero,low]
  have high:=oc.resolve_left cn
  exact (uiJ x (mul_ne_zero bn (pow_ne_zero _ Vn)) cn
   (by clear * - high low hm;omega)).2.trans low
 have eq:b*V^2+c=a*(M^3*R^4)+a*(M*T+V)^4:=by
  have hh:H=(M^3*R^4+M^4*T^4)*a:=(div_eq_iff an).mp nm
  calc
   b*V^2+c = H+a*V^4 := by
    rw[line,add_assoc (a*V^4) (b*V^2) c,add_comm (a*V^4) (b*V^2+c),add_assoc,CharTwo.add_self_eq_zero,add_zero]
   _ = _ :=by
    rw[hh,show (M*T+V)^4=(M*T)^4+V^4 from add_pow_char_pow _ _ 2 2,mul_pow]
    ring
 rw[eq] at left
 have fn:=mul_ne_zero an (mul_ne_zero (pow_ne_zero 3 Mn) (pow_ne_zero 4 Rn))
 have first:ord x (a*(M^3*R^4))=α+3+4*ord x R:=by
  rw[ord_mul x an (mul_ne_zero (pow_ne_zero _ Mn) (pow_ne_zero _ Rn)),
   ord_mul x (pow_ne_zero _ Mn) (pow_ne_zero _ Rn),ord_pow x Mn,ord_pow x Rn,oa,om]
  norm_num <;> ring
 by_cases zero:M*T+V=0
 ·rw[zero,zero_pow (by decide:(4:ℕ)≠0),mul_zero,add_zero,first] at left
  clear * - left ev pair;omega
 have sn:=mul_ne_zero an (pow_ne_zero 4 zero)
 have second:ord x (a*(M*T+V)^4)=α+4*ord x (M*T+V):=by
  rw[ord_mul x an (pow_ne_zero _ zero),ord_pow x zero,oa] <;>
  rfl
 obtain lt|ge:=lt_or_ge (ord x (a*(M^3*R^4))) (ord x (a*(M*T+V)^4))
 ·rw[(uiJ x fn sn lt).2,first] at left
  clear * - left ev pair;omega
 have lt:ord x (a*(M*T+V)^4)<ord x (a*(M^3*R^4)):=by
  clear * - ge first second;omega
 rw[add_comm (a*(M^3*R^4)),(uiJ x sn fn lt).2,second] at left
 clear * - left ev pair;omega

def uoO (a e i m o d g₁ yy zd:ℤ):Prop:=
 -i≤d+2*zd ∧ 0≤e+o+2*yy ∧
 (0<m→min (max 0 (a+min ((a+3*(e-i)+1)/2) ((m+1)/2+e-i+e)-1)) (e+o+2*yy)≤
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
  (cap: ∀ i,D.k i≤3)
  (primitive: ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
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
    (ord x (ext B.next)) pole piBound (ord x (ext (planeMap B.den))) i e ∧
   ord x (ext A.layer.next)+g-a-ρ-(max 0 (θ-(m+1)/2-a-e+i)+1)/2≤ord x (ext A.Q) ∧
   (-piBound-1+e≤4*ρ) ∧
   (0<g→m+i-e≤ a+2*ord x (ext A.Q)) ∧
   ord x (ext (planeMap Ndom))=e ∧
   (A.P≠0→g-i-ρ-(max 0 (θ-(m+1)/2-h-i)+1)/2≤ord x (ext A.P)) ∧
   (e=1→y=(if 0< g then 1 else 0)∧z=(if 0< g₁ then 1 else 0)) ∧
   (e=1→i=0→a=1→∀ j:ℤ,h=4*j→2*j<m→m≤1) ∧
   (e=1→i=0→∀ j:ℤ,ord x (ext A.layer.next)=2*j→m≤a∨2*m≤h) ∧
   uoO a e i m (ord x (ext A.layer.next)) (ord x (ext B.next)) g₁
     (ord x (ext (planeMap A.layer.den))) (ord x (ext (planeMap B.den))) ∧
   (uem D x=1→(a=0∨0< m)→m+1≤k+2*i):=by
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
 have gn:g≠0:=fun z=> Q₀n (by rw[qR,z,zero_pow (by decide:(2:ℕ)≠0),mul_zero])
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
 have z0 (p:K[X]):0≤ord x (ext (planeMap p)):=by rw[ucj];positivity
 have a0:0≤ord x a:=z0 _
 have bo (P:K[X]) (sep:P.Separable):
   ord x (ext (planeMap P))=0∨ord x (ext (planeMap P))=1:=by
  rw[ucj]
  have h:=rootMultiplicity_le_one_of_separable (sep.map (f:=jK)) x
  clear * - h; omega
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
 have pO':P=0∨(m+1)/2+(e-i)≤ ord x P:=by simpa only [add_sub_assoc] using pO
 have polar:=uAZc (a:=a) (p:=P) (q:=Q₀) (v:=V) (M:=M) (gamma:=γ) (R:=R₀)
  x aN Q₀n MN γN Rne γ0 line e i m me m0 (z0 q) vO pO' positive
 have sh:i≤e:=by
  change (e=0∧i=0)∨(e=1∧i=0)∨(e=1∧i=1) at site
  rcases site with h|h|h
  ·rw[h.1,h.2]<;>decide
  ·rw[h.1,h.2]<;>decide
  ·rw[h.1,h.2]<;>decide
 have ad:rationalOdd (a*V)=rationalOdd (a*P/Q₀)+γ*a*R₀/(f₁*g)*ext A.Q:=by
  have e:=congrArg ext a₀
  simp only[map_mul,map_add,map_div₀,←uts] at e
  rw[mul_div_assoc a P Q₀]
  simpa only [a,V,P,Q₀,γ,R₀,f₁,g,map_add,map_mul,map_div₀] using e
 have bd:rationalOdd (b*V)=rationalOdd (b*P/Q₀)+γ*M*R₀/g*ext A.P:=by
  have e:=congrArg ext b₀
  simp only[map_mul,map_add,map_div₀,←uts] at e
  rw[mul_div_assoc b P Q₀]
  simpa only [b,V,P,Q₀,γ,M,R₀,g,map_add,map_mul,map_div₀] using e
 have pay:=uADk x aN Q₀n gn γN fN Rne Qn γ0 ad e i m sh pO' aD
 have hard:=uADk x aN Q₀n gn γN fN Rne Qn γ0 ad i i (m+2*(e-i))
   le_rfl (pO'.imp_right (by intro hp;clear * - hp;omega)) aD
 rw[show (m+2*(e-i)+1)/2=(m+1)/2+(e-i) by clear * - m e i; omega,
   show ord x Q₀-((m+1)/2+(e-i))-ord x a=ord x Q₀-(m+1)/2-ord x a-e+i by ring] at hard
 have payB (Pn:A.P≠0):=
  uARh x bN Q₀n MN gn γN Rne ((_root_.map_ne_zero ext).mpr Pn) γ0 bd e i m me
   pO' bD
 have factor:α+h=2*ord x f₁+ord x yf:=by
  rw[me] at abO
  unfold α h
  linarith only[abO]
 change 2*((m+1)/2)-2*i+4*udQ D x≤ord x (ext (udG p q r)) at kC
 have parity37:0 < m→α+e-i < m→(α+e-i-m)%2=0:=by
  intro pos low
  obtain ⟨vn,vo⟩:=positive pos
  change V≠0 at vn
  change ord x V=e-i-m at vo
  change rationalDerivative (a*V)=0∨0≤ord x (rationalDerivative (a*V)) at aD
  have eq:ord x (a*V)=α+e-i-m:=by rw[ord_mul x aN vn,vo];unfold α;ring
  by_contra bad
  have odd:(α+e-i-m)%2=1:=by clear * - bad;omega
  have v:=uq2 x (mul_ne_zero aN vn) (by rw[eq];exact odd)
  rcases aD with h|h
  ·exact v.1 h
  ·rw[v.2,eq] at h
   clear * - low h
   omega
 have pole66:e=1→i=0→α=1→∀ j:ℤ,h=4*j→2*j<m→m≤1:=by
  intro en iz ao j ho jm
  by_contra! large
  have hn:ord x b=1+4*j:=by unfold h at ho;clear * - en ho;omega
  obtain ⟨vn,vo⟩:=positive (by clear * - large;omega)
  change V≠0 at vn
  change ord x V=e-i-m at vo
  have even:(2-m)%2=0:=by
   by_cases mx:m=2
   ·rw[mx];decide
   have hh:=parity37 (by clear * - large;omega) (by clear * - en iz ao mx large;omega)
   clear * - en iz ao hh;omega
  refine uAl2 x (m:=m) (j:=j) aN bN MN Rne vn Hnorm Hform ao hn
   (me.trans en) (by clear * - en iz vo;omega) ?_ jm even
  rcases cO with cz|cg
  ·exact .inl cz
  ·right
   change 3*(e-i)≤ord x cY at cg
   clear * - en iz cg;omega
 have pair72:e=1→i=0→∀ j:ℤ,ord x f₁=2*j→m≤α∨2*m≤h:=by
  intro en iz j oj
  by_contra! bad
  have pos:0<m:=by change 0≤α at a0;clear * - bad a0;omega
  obtain ⟨vn,vo⟩:=positive pos
  change V≠0 at vn
  change ord x V=e-i-m at vo
  have hn:ord x b=1+h:=by unfold h;clear * - en;omega
  have even:(α+1-m)%2=0:=by
   by_cases stop:α+1=m
   ·rw[stop,sub_self];decide
   have pa:=parity37 pos (by clear * - en iz bad stop;omega)
   clear * - en iz pa;omega
  have pair:α+h=4*j∨α+h=4*j+1:=by
   have bo2:ord x yf=0∨ord x yf=1:=bo _ yp
   clear * - factor oj bo2;omega
  refine uAjV x (m:=m) (j:=j) (α:=α) (h:=h) aN bN MN Rne vn Hnorm Hform rfl hn
   (me.trans en) (by clear * - en iz vo;omega) ?_ bad.2 even pair
  rcases cO with cz|cg
  ·exact .inl cz
  ·right
   change 3*(e-i)≤ord x cY at cg
   clear * - en iz cg;omega
 have right41:=uBEz x M R₀ T₀ MN Rne Tne e piBound me
  (by clear * - site;omega) Wn Wl To
 have sharp41:0< ord x g→m+i-e≤α+2*ord x (ext A.Q):=by
  intro gp
  let d:=ext (planeMap A.layer.den)
  have dn:d≠0:=(_root_.map_ne_zero ext).mpr (nz _ A.layer.den_ne)
  have loc:M*d^4=γ^4*yf+g^4:=by
   have l:Ndom*A.layer.den^4=(C A.gamma)^4*A.Y+A.G^4:=A.layer.locator
   simpa only [M,d,γ,yf,g,map_mul,map_add,map_pow] using congrArg (fun w=> ext (planeMap w)) l
  have d0:=z0 A.layer.den
  have mpos:=z0 Ndom
  have unit:ord x d=0:=uBBx x M γ yf d g MN γN yn dn gn loc mpos γ0 d0 (bo _ yp) gp
  have dq:rationalDerivative (M*f₁)= (ext A.Q)^2:=by
   dsimp only[M,f₁,NativeAlphaData.Q]
   rw[←map_mul,uh8,←map_pow]
   rfl
  have mf0:0≤ ord x M+ord x f₁:=by
   have hy:ord x yf=0∨ord x yf=1:=bo _ yp
   have hb:0≤ ord x b:=z0 _
   have hm:0≤ ord x M:=mpos
   change 0≤ ord x a at a0
   clear * - abO hy hb hm a0
   omega
  by_cases mp:0< m
  ·obtain ⟨vn,vo⟩:=positive mp
   change V≠0 at vn
   change ord x V=e-i-m at vo
   have da:0≤ ord x (rationalDerivative (a*V)):=by
    rcases aD with h|h
    ·change rationalDerivative (a*V)=0 at h
     rw[h,uli]
    exact h
   rw[Hform] at Hnorm
   have h:=uBBy x a b cY M γ R₀ T₀ Q₀ P V g yf d f₁ (ext A.Q)
    aN MN fN dn Qn ab loc qR Hnorm line dq a0 mpos γ0.ge (z0 _) (z0 _) d0 mf0 da vn
   rw[unit,vo] at h
   unfold α
   clear * - h
   omega
  ·have hq:0≤2*ord x (ext A.Q):=by
    have h:0≤ ord x (rationalDerivative (M*f₁)):=by
     by_cases h:rationalDerivative (M*f₁)=0
     ·rw[h,uli]
     have low:=ugV x (mul_ne_zero MN fN) h
     rw[ord_mul _ MN fN] at low
     clear * - low mf0
     omega
    rw[dq,ord_pow _ Qn] at h
    exact h
   clear * - mp sh a0 hq
   omega
 refine ⟨e,m,piBound,⟨site,parity37,a0,bh,factor,qOrd,m0,mθ,?_,uC,bo _ yp,bo _ y1p,z0 _,f₂Ord,q₁Ord,
  polar.2,polar.1,pay,rfl,To,cb⟩,hard,right41,sharp41,me,payB,?_,pole66,pair72,?_,?_⟩
 ·linarith only[kC]
 ·intro en
  have order:ord x M=1:=me.trans en
  have loc₀:Ndom*A.layer.den^4=(C A.gamma)^4*A.Y+A.G^4:=A.layer.locator
  have loc₁:Ndom*B.den^4=(C A.gamma)^4*alphaY (C A.eta) B.num B.den+(A.secondG B)^4:=B.locator
  exact ⟨u41 x A.gamma A.gamma_ne A.layer.den A.Y A.G yp
   (fun z=> gn (by dsimp only[g];rw[z,map_zero,map_zero])) loc₀ order,
   u41 x A.gamma A.gamma_ne B.den _ _ y1p g₁n loc₁ order⟩
 ·let d:=ext (planeMap A.layer.den)
  have dn:d≠0:=(_root_.map_ne_zero ext).mpr (nz _ A.layer.den_ne)
  have loc:M*d^4=γ^4*yf+g^4:=by
   have l:Ndom*A.layer.den^4=(C A.gamma)^4*A.Y+A.G^4:=A.layer.locator
   simpa only [M,d,γ,yf,g,map_mul,map_add,map_pow] using congrArg (fun w=> ext (planeMap w)) l
  have d0:=z0 A.layer.den
  have mpos:=z0 Ndom
  have dq:rationalDerivative (M*f₁)= (ext A.Q)^2:=by
   dsimp only[M,f₁,NativeAlphaData.Q]
   rw[←map_mul,uh8,←map_pow]
   rfl
  have mf0:0≤ ord x M+ord x f₁:=by
   have hy:ord x yf=0∨ord x yf=1:=bo _ yp
   have hb:0≤ ord x b:=z0 _
   have hm:0≤ ord x M:=mpos
   change 0≤ ord x a at a0
   clear * - abO hy hb hm a0
   omega
  change ord x M=e at me
  change 0≤ord x a at a0
  have sd: -i≤ord x f₂+2*ord x zd:=by
   have zy:=bo _ yp
   have zz:=bo _ y1p
   have z0d:0≤ord x zd:=z0 _
   change -i≤ord x b-e at bh
   change ord x f₁=2*ord x f₂+ord x Y₁ at f₂Ord
   change ord x yf=0∨ord x yf=1 at zy
   change ord x Y₁=0∨ord x Y₁=1 at zz
   clear * - abO f₂Ord zy zz a0 me bh site z0d
   omega
  refine ⟨sd,?_,?_⟩
  ·change 0≤e+ord x f₁+2*ord x d
   change 0≤ord x d at d0
   clear * - d0 mf0 me
   omega
  ·intro mp
   obtain ⟨vn,vo⟩:=positive mp
   change V≠0 at vn
   change ord x V=e-i-m at vo
   have da:0≤ ord x (rationalDerivative (a*V)):=by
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

def ulQ (e y f g h b z P d:ℤ) (nz:Prop):Prop:=
 Tri e (y-4*b) (4*(g-b)) ∧
 Tri e (f-4*z) (4*(h-z)) ∧
 (nz → Tri (y-4*b) (f-4*z) (2*(P-d)-4*b-4*z))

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
 Tri (2*(z+R)) (2*(h+T)) (2*U) ∧
 Tri (-l-o+2*z-2*y) (2*T+P-d-2*y) (2*U) ∧
 Tri (-l-o+2*h-2*g) (2*R+P-d-2*g) (2*U) ∧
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
  rw[ef,es,←ec]
  linear_combination (g*z*T)*CharTwo.two_eq_zero (R:=G)
 have ev2:h*V+C*R=g*W:=by
  rw[ef,es,←ec]
  linear_combination (h*y*R)*CharTwo.two_eq_zero (R:=G)
 refine ⟨?_,?_,?_,?_⟩
 ·apply uAm4 x (mul_ne_zero zn rn) (mul_ne_zero hn tn) wn es.symm _ _ _ 0
  ·rw[ord_mul x zn rn,add_zero]
  ·rw[ord_mul x hn tn,add_zero]
  ·rw[add_zero]
 ·apply uAm4 x (mul_ne_zero zn vn) (mul_ne_zero cn tn) (mul_ne_zero yn wn) ev1 _ _ _ (2*ord x y)
  ·rw[ord_mul x zn vn]; omega
  ·rw[ord_mul x cn tn]; omega
  ·rw[ord_mul x yn wn]; omega
 ·apply uAm4 x (mul_ne_zero hn vn) (mul_ne_zero cn rn) (mul_ne_zero gn wn) ev2 _ _ _ (2*ord x g)
  ·rw[ord_mul x hn vn]; omega
  ·rw[ord_mul x cn rn]; omega
  ·rw[ord_mul x gn wn]; omega
 ·have u:=triangle (mul_ne_zero gn zn) (mul_ne_zero hn yn) cn ec x
  rw[ord_mul x gn zn,ord_mul x hn yn] at u
  unfold Tri at *
  omega
private theorem nz₂ (p:K[X]) (pn:p≠0):planeMap p≠0:=
 fun z=> pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
private theorem cop {D:ubN} {s:ubh D}
 {p q:K[X]} {R T:E} (A:NativeAlphaData s p q R T):
 IsCoprime A.G A.layer.den:=by
 obtain ⟨u,v,h⟩:=A.layer.coprime
 let inv:=C A.gamma⁻¹
 have unit:inv*C A.gamma=1:=by
  unfold inv
  rw[←C_mul,inv_mul_cancel₀ A.gamma_ne,map_one]
 refine ⟨u*inv,v-u*inv*A.nu,?_⟩
 unfold NativeAlphaData.G alphaG
 calc
  _=u*(inv*C A.gamma)*A.layer.num+v*A.layer.den:=by ring
  _=_:=by rw[unit,mul_one,h]
private theorem uAHd (x:L) (p q:K[X]) (pn:p≠0) (qn:q≠0)
  (h:IsCoprime p q):ord x (ext (planeMap p))=0∨ord x (ext (planeMap q))=0:=by
 rw[ucj,ucj]
 by_contra! bad
 have pm:=(Polynomial.map_ne_zero_iff (jK).injective).mpr pn
 have qm:=(Polynomial.map_ne_zero_iff (jK).injective).mpr qn
 have pr:(p.map jK).eval x=0:=(rootMultiplicity_pos pm).mp (by omega)
 have qr:(q.map jK).eval x=0:=(rootMultiplicity_pos qm).mp (by omega)
 obtain ⟨u,v,e⟩:=h
 have eq:=congrArg (fun z:K[X] => (z.map jK).eval x) e
 simp only[Polynomial.map_mul,Polynomial.map_add,Polynomial.map_one,eval_add,
  eval_mul,eval_one,pr,qr,mul_zero,add_zero] at eq
 exact zero_ne_one eq
theorem site74 {D:ubN} {s:ubh D}
  {p q:K[X]} {R T:E} (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0) (r:K[X])
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (Rn:R≠0) (Tn:T≠0) (Φn:A.secondPhi B≠0)
  (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (Gnz:A.secondG B≠0) (Qnz:A.Q≠0)
  (cap:∀ i,D.k i≤3)
  (primitive:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) (x:L) {c:Tag} {v l:G} (h:Pass A r c v l):
  ∃ e m π₀:ℤ,ord x (ext (planeMap Ndom))=e∧
    (e=1→ucY D x=0→ ord x (ext (planeMap (D.gj 2)))=1→
      ∀ j:ℤ,ord x (ext (planeMap (D.gj 1)))-e=4*j→2*j<m→m≤1)∧
    (e=1→ucY D x=0→∀ j:ℤ,ord x (ext A.layer.next)=2*j→
      m≤ord x (ext (planeMap (D.gj 2)))∨2*m≤ord x (ext (planeMap (D.gj 1)))-e)∧uoO (ord x (ext (planeMap (D.gj 2)))) e (ucY D x) m
     (ord x (ext A.layer.next)) (ord x (ext B.next)) (ord x (ext (planeMap (A.secondG B))))
     (ord x (ext (planeMap A.layer.den))) (ord x (ext (planeMap B.den))) ∧
    ulQ e (ord x (ext (planeMap A.Y))) (ord x (ext (planeMap (alphaY (C A.eta) B.num B.den))))
     (ord x (ext (planeMap A.G))) (ord x (ext (planeMap (A.secondG B))))
     (ord x (ext (planeMap A.layer.den))) (ord x (ext (planeMap B.den))) (ord x (ext A.P)) (ord x (ext B.next)) (A.P≠0) ∧
    (A.P≠0 → uoL (ord x (ext A.layer.next)) (-ord x (ext (ud5 s q r)))
     (ord x (ext (planeMap A.G))) (ord x (ext (planeMap (A.secondG B))))
     (ord x (ext (planeMap A.layer.den))) (ord x (ext (planeMap B.den)))
     (ord x (ext R)) (ord x (ext T)) (ord x (ext A.P)) (ord x (ext B.next)) (ord x (ext (A.secondPhi B)))) ∧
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
 have g0:0≤ord x (ext (planeMap A.G)):=by rw[ucj]; positivity
 have par:(-ord x (ext (ud5 s q r)))%2 =
   ord x (ext (planeMap (alphaY (C A.eta) B.num B.den))):=by
  clear * - fact src uord
  omega
 have Gn:ext (planeMap A.G)≠0:=(_root_.map_ne_zero ext).mpr (nz₂ _
  (fun z => qn ((IsFractionRing.injective K[X] E) (by
   have h:planeMap q=A.layer.next*(planeMap A.G)^2:=A.layer.wronskian
   rw[h,z,map_zero,zero_pow (by decide:(2:ℕ)≠0),mul_zero]))))
 have h0:0≤udQ D x:=by unfold udQ; split<;>decide
 have te:ord x (ext T)+(ord x (ext (udG p q r))-4*udQ D x)+
   3*ucY D x≥0:=by
  have low:=u7t s p0 bn p q r qn p2 q2 r2 R T Tn norm cap x
  change max 0 (-ord x (ext T))+4*udQ D x ≤
   ord x (ext (udG p q r))+3*ucY D x at low
  clear * - low
  omega
 have g1:0≤ord x (ext (planeMap (A.secondG B))):=by rw[ucj];positivity
 have h1:udQ D x+ucY D x≤1:=by
  unfold ucY
  split
  ·rename_i low
   obtain ⟨j,hj,hx⟩:=Finset.mem_map.mp low
   have l:=(Finset.mem_filter.mp hj).2
   rw[upg D j x hx.symm,if_neg (by omega)]
   decide
  ·unfold udQ;split<;>decide
 have he:udQ D x≤e:=by
  rw[←me]
  by_cases n:∃ j:I,x=jK (BinaryIRSProfile.domain j)
  ·rw[ulo x n]
   unfold udQ;split<;>decide
  rw[usX x n,u6F D x n]
 refine ⟨e,m,piBound,me,pole66,pair72,pol74,?_,?_,⟨data,bs,g0,g1,node,par,le_max_left _ _,boost,h0,h1,he,
  te,right41,uAVx A qn r p2 q2 r2 Rn x,sharp,sharper,
  by rw[ucj];positivity,
  uAHd x _ _ (fun z=>Gn (by rw[z,map_zero,map_zero])) A.layer.den_ne (cop A),?_,?_,?_⟩⟩
 ·have Mn:Ndom≠0:=fun z=> by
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
  rw[←me]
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
  ·clear * - uord;omega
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
  have rel : -ord x (ext (ud5 s q r)) ≤
    2*max 0 (-ord x (ext (A.secondPhi B)))-ord x (ext A.layer.next):=by clear * - uord phiEq; omega
  refine ⟨gEq,yEq,rel,?_,by intro hp;clear * - phiEq uord hp;omega,?_⟩
  ·intro i0 m0 a3 h1 z1
   have f:=data.factor
   have so:=data.source
   have wr:=data.wronskian
   have pol:=data.polar_lower
   apply uAXp s p0 p q r qn p2 q2 r2 R T Rn norm primitive x a3 <;>
    clear * - g0 i0 m0 a3 h1 z1 rel f so wr pol<;>omega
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
  have pos:0≤ord x (ext (planeMap (A.cross B))):=by rw[ucj]; positivity
  have nn:=A.uAEa bn x Pn
  have f0:=(A.u15 bn x).1
  have pe:(ord x (ext A.P)+ord x (ext B.next))%2=0:=by clear * - order;omega
  have ps:0≤ord x (ext A.P)+ord x (ext B.next):=by
   have low:0≤ucY D x∧ucY D x≤1:=by
    unfold ucY;split<;>omega
   clear * - fact f0 nn src pe low
   omega
  have pd:ord x (ext B.next)≤ord x (ext A.P):=by clear * - order pos;omega
  exact ⟨pd,ps,pe,pay Pn⟩
 rw[sub_add_cancel];exact h.atSite x

end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
