import ProximityPrize.SubmissionBinaryLower.CpNative60
import ProximityPrize.SubmissionBinaryLower.NativeCompanionSite6432
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ubQ
section
open Polynomial ubl lY Fl Hv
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
attribute [local irreducible] jF
private lemma fuI (a b c M γ R T q p V g y d f:G)
  (m:a≠0)
  (l:a*b=M*(f^2*y))
  (e:M*d^4=γ^4*y+g^4)
  (t:q=f*g^2)
  (norm:(a*V^4+b*V^2+c)/a=M^3*R^4+M^4*T^4)
  (j:q*V+p=M*a*(γ*R)^2):
  (γ^2*a*(V+M*T)^2+(M*f)*d^2*V)^2=γ^4*a*c+M*p^2:=by
 have h:=(div_eq_iff m).mp norm
 have s:(V+M*T)^4=V^4+(M*T)^4:=add_pow_char_pow V (M*T) 2 2
 have o:q^2*V^2+p^2=M^2*a^2*(γ*R)^4:=by
  have r:=congrArg (fun w:G=> w^2) j
  rw[add_pow_char _ _ 2,mul_pow,mul_pow,mul_pow,←pow_mul] at r
  exact r
 have n:(M*f)^2*d^4=γ^4*a*b+M*q^2:=by
  rw[mul_assoc (γ^4) a b,l,t]
  linear_combination M*f^2*e
 have k:γ^4*a^2*(V^4+(M*T)^4)+((M*f)^2*d^4)*V^2=
   γ^4*a*c+M*p^2:=by
  rw[n]
  linear_combination γ^4*a*h+M*o+(γ^4*a^2*M^4*T^4+γ^4*a^2*M^3*R^4-
   γ^4*a*c-M*p^2)*CharTwo.two_eq_zero (R:=G)
 rw[add_pow_char _ _ 2]
 calc
  _=γ^4*a^2*(V+M*T)^4+((M*f)^2*d^4)*V^2:=by ring
  _=_:=by rw[s];exact k
lemma lKk (x:L) (a b c M γ R T q p V g y d f Q:G)
  (n:a≠0) (C:M≠0) (O:f≠0) (v:d≠0) (J:Q≠0)
  (ab:a*b=M*(f^2*y))
  (l:M*d^4=γ^4*y+g^4)
  (wr:q=f*g^2)
  (norm:(a*V^4+b*V^2+c)/a=M^3*R^4+M^4*T^4)
  (B:q*V+p=M*a*(γ*R)^2)
  (dq: ∂ (M*f)=Q^2)
  (W:0≤ ord x a) (m0:0≤ ord x M) (g0:0≤ ord x γ)

  (wa:0≤ ord x M+ord x f) (da:0≤ ord x (∂ (a*V))) (U:V≠0)
  (e i m:ℤ) (vo:ord x V=e-i-m) (me:ord x M=e)
  (o:(e=0/\i=0)\/(e=1/\i=0)\/(e=1/\i=1)) (mp:0<m)
  (po:p=0\/(m+1)/2+(e-i)≤ord x p) (co:c=0\/3*(e-i)≤ord x c):
   min (max 0 (ord x a + min ((ord x a+3*(e-i)+1)/2) ((m+1)/2+e-i+e) - 1))
     (e+ord x f+2*ord x d) ≤ 2*ord x Q+2*ord x d+ord x a+e-i-m:=by
 let j:=γ^2*a*(V+M*T)^2+(M*f)*d^2*V
 let k:=M*f*d^2
 have F:j^2=γ^4*a*c+M*p^2:=fuI a b c M γ R T q p V g y d f n ab l wr norm B

 let z:=min ((ord x a+3*(e-i)+1)/2) ((m+1)/2+e-i+e)
 have s (w:j≠0):z≤ord x j:=by
  have x1:γ^4*a*c=0\/ord x a+3*(e-i)≤ord x (γ^4*a*c):=by
   by_cases D:γ=0
   ·left;rw[D,zero_pow (by decide:(4:ℕ)≠0),zero_mul,zero_mul]
   by_cases N:c=0
   ·left;rw[N,mul_zero]
   right
   rw[sC x (mul_ne_zero (pow_ne_zero _ D) n) N,sC x (pow_ne_zero _ D) n,tI x D]
   have h:=co.resolve_left N
   clear*-g0 h
   omega
  have x2:M*p^2=0\/e+2*((m+1)/2+(e-i))≤ord x (M*p^2):=by
   by_cases H:p=0
   ·left;rw[H,zero_pow (by decide:(2:ℕ)≠0),mul_zero]
   right
   rw[sC x C (pow_ne_zero _ H),tI x H,me]
   have h:=po.resolve_left H
   clear*-h
   omega
  have P:γ^4*a*c+M*p^2≠0:=by rw[←F];exact pow_ne_zero _ w
  have u:=uhn x P x1 x2
  rw[←F,tI x w] at u
  unfold z
  clear*-u o
  omega
 have du: ∂ k=Q^2*d^2:=by
  dsimp only[k]
  rw[TA,uhJ,mul_zero,add_zero,dq]
 have r:a*j=(γ*a*(V+M*T))^2+k*(a*V):=by
  dsimp only[j,k]
  ring
 have id:Q^2*d^2*(a*V)=∂ (a*j)+k*∂ (a*V):=by
  rw[r,ufR,uhJ,zero_add,TA,
   du,add_assoc,CharTwo.add_self_eq_zero,add_zero]

 have first:∂ (a*j)=0\/max 0 (ord x a+z-1)≤ord x (∂ (a*j)):=by
  by_cases w:j=0
  ·left;rw[w,mul_zero,umm]
  by_cases zn:∂ (a*j)=0
  ·exact .inl zn
  have t:=ugV x (mul_ne_zero n w) zn
  rw[sC x n w] at t
  have h:=s w
  have l0:0≤z:=by unfold z;clear*-o mp W;omega
  right
  clear*-h l0 t W
  omega
 have S:k*∂ (a*V)=0\/e+ord x f+2*ord x d≤ord x (k*∂ (a*V)):=by
  by_cases h:∂ (a*V)=0
  ·left;rw[h,mul_zero]
  right
  have un:k≠0:=mul_ne_zero (mul_ne_zero C O) (pow_ne_zero _ v)
  rw[sC x un h]
  dsimp only[k]
  rw[sC _ (mul_ne_zero C O) (pow_ne_zero _ v),sC _ C O,tI _ v,me]
  clear*-da
  omega
 have A:∂ (a*j)+k*∂ (a*V)≠0:=by
  rw[←id]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ J) (pow_ne_zero _ v)) (mul_ne_zero n U)
 have h:=uhn x A first S
 rw[← id,sC _ (mul_ne_zero (pow_ne_zero _ J) (pow_ne_zero _ v)) (mul_ne_zero n U),
  sC _ (pow_ne_zero _ J) (pow_ne_zero _ v),tI _ J,tI _ v,sC _ n U,vo] at h
 change min (max 0 (ord x a+z-1)) _ ≤ _
 clear*-h
 omega
end
end ProximityPrize.SubmissionBinaryLower.ubQ
namespace ProximityPrize.SubmissionBinaryLower.ubQ
section
open Polynomial ubl lY Fl Hv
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
attribute [local irreducible] jF
private lemma nz (p:K[X]) (a:p≠0):ji p≠0:=
 fun z=> a ((IsFractionRing.injective K[X] E) (by simpa [ji] using z))
private lemma Mn:jF≠0:=fun z=> by
 have h:=UZ
 rw[z,natDegree_zero] at h
 omega
private lemma u41 (x:L) (γ:K) (γn:γ≠0) (d source a:K[X])
  (k:source.Separable) (r:a≠0)
  (l:jF*d^4=(C γ)^4*source+a^4) (b:ord x (ext (ji jF))=1):
  ord x (ext (ji source))=(if 0<ord x (ext (ji a)) then 1 else 0):=by
 let μ:=jK γ
 let n:=(source.map jK).eval x
 let o:=(a.map jK).eval x
 have μn:μ≠0:=(_root_.map_ne_zero jK).mpr γn
 have u:(jF.map jK).rootMultiplicity x=1:=by
  rw[LD] at b
  exact_mod_cast b
 have c:(jF.map jK).eval x=0:=
  (rootMultiplicity_pos ((Polynomial.map_ne_zero_iff (jK).injective).mpr Mn)).mp (by omega)
 have h:=congrArg (fun p:K[X]=> (p.map jK).eval x) l
 simp only[Polynomial.map_mul,Polynomial.map_add,Polynomial.map_pow,Polynomial.map_C,
  eval_mul,eval_add,eval_pow,eval_C,c,zero_mul] at h
 change 0=μ^4*n+o^4 at h
 have t:=rootMultiplicity_le_one_of_separable (k.map (f:=jK)) x
 have s:=(k.map (f:=jK)).ne_zero
 have g:=(Polynomial.map_ne_zero_iff (jK).injective).mpr r
 rw[LD,LD]
 by_cases z:o=0
 ·have m:n=0:=(mul_eq_zero.mp (by simpa only[z,zero_pow (by decide:(4:ℕ)≠0),add_zero] using h.symm)).resolve_left
   (pow_ne_zero _ μn)
  have q:=(rootMultiplicity_pos s).mpr m
  have j:=(rootMultiplicity_pos g).mpr z
  rw[if_pos (by exact_mod_cast j)]
  omega
 ·have m:n≠0:=fun e=> pow_ne_zero 4 z (by rw[e,mul_zero,zero_add] at h;exact h.symm)
  rw[rootMultiplicity_eq_zero m,rootMultiplicity_eq_zero z,Nat.cast_zero,if_neg (by decide)]
private lemma u8r {D:kA} (s:pX D) (y:K):
  let v:=Ec s+ji (C y)
  (D.f1.map ji).eval (Ec s)=ji (D.gj 2)*v^4+
   ji (D.gj 1)*v^2+ji (D.f1.eval (C y)):=by
 rw[(unF s).1,uuk]
 simp only[quartic,eval_add,eval_mul,eval_pow,eval_X,eval_C,map_add,map_mul,map_pow]
 exact(u5G _ _ _ _ _).symm

/-- When the orders of the coefficients are 1 and 1 modulo 4,fze the GW QB to the other
side leaves a term whose order lies in a forbidden residue class modulo four. -/
private lemma fvg (x:L) {a b c V H M R T:G} {m j:ℤ}
  (f:a≠0) (r:b≠0) (k:M≠0) (l:R≠0) (n:V≠0)
  (A:H/a=M^3*R^4+M^4*T^4) (h:H=a*V^4+b*V^2+c)
  (t:ord x a=1) (B:ord x b=1+4*j) (D:ord x M=1)
  (J:ord x V=1-m) (C:c=0\/3≤ord x c) (z:2*j<m) (p:(2-m)%2=0):False:=by
 have e:ord x (b*V^2)=1+4*j+2*(1-m):=by
  rw[sC x r (pow_ne_zero _ n),tI x n,B,J] <;>
  rfl
 have left:ord x (b*V^2+c)=1+4*j+2*(1-m):=by
  by_cases o:c=0
  ·rw[o,add_zero,e]
  have g:=C.resolve_left o
  exact(uiJ x (mul_ne_zero r (pow_ne_zero _ n)) o
   (by clear*-g e z;omega)).2.trans e
 have v:b*V^2+c=a*(M^3*R^4)+a*(M*T+V)^4:=by
  have y:H=(M^3*R^4+M^4*T^4)*a:=(div_eq_iff f).mp A
  calc
   b*V^2+c= H+a*V^4:= by
    rw[h,add_assoc (a*V^4) (b*V^2) c,add_comm (a*V^4) (b*V^2+c),add_assoc,CharTwo.add_self_eq_zero,add_zero]
   _= _:=by
    rw[y,show (M*T+V)^4=(M*T)^4+V^4 from add_pow_char_pow _ _ 2 2,mul_pow]
    ring
 rw[v] at left
 have s:=mul_ne_zero f (mul_ne_zero (pow_ne_zero 3 k) (pow_ne_zero 4 l))
 have first:ord x (a*(M^3*R^4))=4+4*ord x R:=by
  rw[sC x f (mul_ne_zero (pow_ne_zero _ k) (pow_ne_zero _ l)),
   sC x (pow_ne_zero _ k) (pow_ne_zero _ l),tI x k,tI x l,t,D]
  norm_num <;> ring
 by_cases zero:M*T+V=0
 ·rw[zero,zero_pow (by decide:(4:ℕ)≠0),mul_zero,add_zero,first] at left
  clear*-left p;omega
 have u:=mul_ne_zero f (pow_ne_zero 4 zero)
 have d:ord x (a*(M*T+V)^4)=1+4*ord x (M*T+V):=by
  rw[sC x f (pow_ne_zero _ zero),tI x zero,t] <;>
  rfl
 obtain q|w:=lt_or_ge (ord x (a*(M^3*R^4))) (ord x (a*(M*T+V)^4))
 ·rw[(uiJ x s u q).2,first] at left
  clear*-left p;omega
 have q:ord x (a*(M*T+V)^4)<ord x (a*(M^3*R^4)):=by
  clear*-w first d;omega
 rw[add_comm (a*(M^3*R^4)),(uiJ x u s q).2,d] at left
 clear*-left p;omega

/-- The normalized mixed term has order in a different residue class
from dGQ summand when the first lU has even order. -/
private lemma fux (x:L) {a b c V H M R T:G} {m j α h:ℤ}
  (g:a≠0) (t:b≠0) (n:M≠0) (o:R≠0) (p:V≠0)
  (C:H/a=M^3*R^4+M^4*T^4) (l:H=a*V^4+b*V^2+c)
  (v:ord x a=α) (D:ord x b=1+h) (N:ord x M=1)
  (O:ord x V=1-m) (J:c=0\/3≤ord x c) (B:h<2*m)
  (r:(α+1-m)%2=0) (e:α+h=4*j∨α+h=4*j+1):False:=by
 have f:ord x (b*V^2)=1+h+2*(1-m):=by
  rw[sC x t (pow_ne_zero _ p),tI x p,D,O] <;>
  rfl
 have left:ord x (b*V^2+c)=1+h+2*(1-m):=by
  by_cases q:c=0
  ·rw[q,add_zero,f]
  have k:=J.resolve_left q
  exact(uiJ x (mul_ne_zero t (pow_ne_zero _ p)) q
   (by clear*-k f B;omega)).2.trans f
 have y:b*V^2+c=a*(M^3*R^4)+a*(M*T+V)^4:=by
  have A:H=(M^3*R^4+M^4*T^4)*a:=(div_eq_iff g).mp C
  calc
   b*V^2+c= H+a*V^4:= by
    rw[l,add_assoc (a*V^4) (b*V^2) c,add_comm (a*V^4) (b*V^2+c),add_assoc,CharTwo.add_self_eq_zero,add_zero]
   _= _:=by
    rw[A,show (M*T+V)^4=(M*T)^4+V^4 from add_pow_char_pow _ _ 2 2,mul_pow]
    ring
 rw[y] at left
 have u:=mul_ne_zero g (mul_ne_zero (pow_ne_zero 3 n) (pow_ne_zero 4 o))
 have first:ord x (a*(M^3*R^4))=α+3+4*ord x R:=by
  rw[sC x g (mul_ne_zero (pow_ne_zero _ n) (pow_ne_zero _ o)),
   sC x (pow_ne_zero _ n) (pow_ne_zero _ o),tI x n,tI x o,v,N]
  norm_num <;> ring
 by_cases zero:M*T+V=0
 ·rw[zero,zero_pow (by decide:(4:ℕ)≠0),mul_zero,add_zero,first] at left
  clear*-left r e;omega
 have w:=mul_ne_zero g (pow_ne_zero 4 zero)
 have d:ord x (a*(M*T+V)^4)=α+4*ord x (M*T+V):=by
  rw[sC x g (pow_ne_zero _ zero),tI x zero,v] <;>
  rfl
 obtain s|z:=lt_or_ge (ord x (a*(M^3*R^4))) (ord x (a*(M*T+V)^4))
 ·rw[(uiJ x u w s).2,first] at left
  clear*-left r e;omega
 have s:ord x (a*(M*T+V)^4)<ord x (a*(M^3*R^4)):=by
  clear*-z first d;omega
 rw[add_comm (a*(M^3*R^4)),(uiJ x w u s).2,d] at left
 clear*-left r e;omega

def uoO (a e i m o d g₁ yy zd:ℤ):Prop:=
 -i≤d+2*zd/\0≤e+o+2*yy ∧
 (0<m->min (max 0 (a+min ((a+3*(e-i)+1)/2) ((m+1)/2+e-i+e)-1)) (e+o+2*yy)≤
   2*(d+2*g₁)+2*yy+a+e-i-m)
lemma l48 {D:kA} {s:pX D}
  {p q:K[X]} {R T:E} (A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
  (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0) (r:K[X])
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (Rn:R≠0) (Tn:T≠0) (Φn:A.ag5 B≠0)
  (norm:(D.f1.map ji).eval (Ec s)/ji (D.gj 2)=
   (ji jF)^3*R^4+(ji jF)^4*T^4)
  (wX:A.tA B≠0) (wZ:A.Q≠0)
  (cap: ∀ i,D.k i≤3)
  (wm: ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) (x:L):
  ∃ (e m N:ℤ),
   let a:=ord x (ext (ji (D.gj 2)))
   let h:=ord x (ext (ji (D.gj 1)))-e
   let g:=ord x (ext (ji A.G))
   let wq:=ord x (ext (ji (A.tA B)))
   let z:=ord x (ext (ji (Kr (C A.eta) B.num B.den)))
   let y:=ord x (ext (ji A.Y))
   let i:=Fb D x
   let θ:=ord x (ext (ji q))
   let ρ:=ord x (ext R)
   let k:=ord x (ext (PE p q r))-4*PA D x
   let wU:=max 0 (-ord x (ext (A.ag5 B)))
   asK (ord x (ext A.lU.next)) g a h y m k (ord x (ext A.Q))
    (-ord x (ext (Uy s q r))) ρ (ord x (ext T)) θ wq z
    (ord x (ext B.next)) wU N (ord x (ext (ji B.den))) i e ∧
   ord x (ext A.lU.next)+g-a-ρ-(max 0 (θ-(m+1)/2-a-e+i)+1)/2≤ord x (ext A.Q) ∧
   (-N-1+e≤4*ρ) ∧
   (0<g->m+i-e≤ a+2*ord x (ext A.Q)) ∧
   ord x (ext (ji jF))=e ∧
   (A.P≠0->g-i-ρ-(max 0 (θ-(m+1)/2-h-i)+1)/2≤ord x (ext A.P)) ∧
   (e=1->y=(if 0< g then 1 else 0)/\z=(if 0< wq then 1 else 0)) ∧
   (e=1->i=0->a=1→∀ j:ℤ,h=4*j->2*j<m->m≤1) ∧
   (e=1->i=0→∀ j:ℤ,ord x (ext A.lU.next)=2*j->m≤a\/2*m≤h) ∧
   uoO a e i m (ord x (ext A.lU.next)) (ord x (ext B.next)) wq
     (ord x (ext (ji A.lU.den))) (ord x (ext (ji B.den))) ∧
   (TN D x=1->(a=0\/0< m)->m+1≤k+2*i):=by
 let a:=ext (ji (D.gj 2))
 let b:=ext (ji (D.gj 1))
 let u:=ext (ji q)
 let M:=ext (ji jF)
 let H:=ext ((D.f1.map ji).eval (Ec s))
 let g:=ext (ji A.G)
 let wc:=ext (ji (A.tA B))
 let yf:=ext (ji A.Y)
 let S:=ext (ji (Kr (C A.eta) B.num B.den))
 let n:=ext A.lU.next
 let F:=ext B.next
 let α:=ord x a
 let i:=Fb D x
 let c:=PA D x
 let γ:=ext (ji (C A.gamma))
 let o:=ext R
 let J:=ext T
 let W:=o^4+M*J^4
 let zd:=ext (ji B.den)
 let Φ:=ext (A.ag5 B)
 have aN:a≠0:=(_root_.map_ne_zero ext).mpr (nz _ D.GV)
 have bN:b≠0:=(_root_.map_ne_zero ext).mpr (nz _ bn)
 have MN:M≠0:=(_root_.map_ne_zero ext).mpr (nz _ Mn)
 have we:u≠0:=(_root_.map_ne_zero ext).mpr (nz _ qn)
 have fN:n≠0:=(_root_.map_ne_zero ext).mpr A.lU.next_ne
 have wk:F≠0:=(_root_.map_ne_zero ext).mpr B.next_ne
 have γN:γ≠0:=(_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr A.gamma_ne))
 have γ0:ord x γ=0:=uiZ x _
 have wh:o≠0:=(_root_.map_ne_zero ext).mpr Rn
 have wK:J≠0:=(_root_.map_ne_zero ext).mpr Tn
 have Φne:Φ≠0:=(_root_.map_ne_zero ext).mpr Φn
 have w4:zd≠0:=(_root_.map_ne_zero ext).mpr (nz _ B.abU)
 have wr:=wX
 have wi:wc≠0:=(_root_.map_ne_zero ext).mpr (nz _ wr)
 have Qn:ext A.Q≠0:=(_root_.map_ne_zero ext).mpr wZ
 have yp:A.Y.Separable:=uic A.lU.coprime
 have wH:(Kr (C A.eta) B.num B.den).Separable:=uic B.coprime
 have yn:yf≠0:=(_root_.map_ne_zero ext).mpr (nz _ yp.ne_zero)
 have wW:S≠0:=(_root_.map_ne_zero ext).mpr (nz _ wH.ne_zero)
 have qR:u=n*g^2:=by
  have h:ji q=A.lU.next*(ji A.G)^2:=A.lU.wronskian
  simpa only[u,n,g,map_mul,map_pow] using congrArg ext h
 have gn:g≠0:=fun z=> we (by rw[qR,z,zero_pow (by decide:(2:ℕ)≠0),mul_zero])
 have wx:=congrArg (ord x) qR
 rw[sC x fN (pow_ne_zero _ gn),tI x gn] at wx
 change ord x u=ord x n+2*ord x g at wx
 have wM:ext A.Q=F*wc^2:=by
  have h:A.Q=B.next*(ji (A.tA B))^2:=B.wronskian
  simpa only[F,wc,map_mul,map_pow] using congrArg ext h
 have wa:=congrArg (ord x) wM
 rw[sC x wk (pow_ne_zero _ wi),tI x wi] at wa
 change ord x (ext A.Q)=ord x F+2*ord x wc at wa
 have wL:n=F^2*S:=by
  have h:=B.factor
  simpa only[n,F,S,map_mul,map_pow] using congrArg ext h
 have O:=congrArg (ord x) wL
 rw[sC x (pow_ne_zero _ wk) wW,tI x wk] at O
 change ord x n=2*ord x F+ord x S at O
 have ab:a*b=M*(n^2*yf):=by
  have aa:ji (D.gj 2)*ji (D.gj 1)=ji jF*St D:=by
   unfold St
   rw[mul_comm (ji jF),div_mul_cancel₀ _ (nz _ Mn),map_mul]
  rw[A.lU.factor] at aa
  have h:ji (D.gj 2)*ji (D.gj 1)=ji jF*(A.lU.next^2*ji A.Y):=aa
  simpa only[a,b,M,n,yf,map_mul,map_pow] using congrArg ext h
 have wj:=congrArg (ord x) ab
 rw[sC x aN bN,sC x MN (mul_ne_zero (pow_ne_zero _ fN) yn),
  sC x (pow_ne_zero _ fN) yn,tI x fN] at wj
 change ord x a+ord x b=ord x M+(2*ord x n+ord x yf) at wj
 have md:rationalDerivative M=ext (ji (C (jF.coeff 1))):=by
  dsimp only[M]
  rw[uh8,ufU,ue4.1]
 have Md:rationalDerivative M≠0:=md.symm ▸
  (_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr ue4.2.1))
 have wY:ord x (rationalDerivative M)=0:=by rw[md,uiZ]
 have U:H/a=M^3*o^4+M^4*J^4:=by
  simpa only[H,a,M,o,J,map_div₀,map_add,map_mul,map_pow] using congrArg ext norm
 have φlin:Φ=zd*o+wc*J:=by
  simp only[Φ,zd,o,wc,J,CQ.ag5,map_add,map_mul]
 have φfour:Φ^4+γ^4*S*J^4=zd^4*W:=by
  have h:(A.ag5 B)^4+(ji (C A.gamma))^4*ji (Kr (C A.eta) B.num B.den)*T^4=
    (ji B.den)^4*(R^4+ji jF*T^4):=fm0 B.amW R T
  simpa only[Φ,γ,S,J,zd,W,o,M,map_add,map_mul,map_pow] using congrArg ext h
 have wP:ord x (γ^4)=0:=by rw[tI x γN,γ0,mul_zero]
 have z0 (p:K[X]):0≤ord x (ext (ji p)):=by rw[LD];positivity
 have a0:0≤ord x a:=z0 _
 have bo (P:K[X]) (sep:P.Separable):
   ord x (ext (ji P))=0\/ord x (ext (ji P))=1:=by
  rw[LD]
  have h:=rootMultiplicity_le_one_of_separable (sep.map (f:=jK)) x
  clear*-h;omega
 obtain⟨y,e,m,wg,me,bh,m0,wR,kC,uC,vO,pO,t,aD,bD,cO⟩:=
  ft6 s p0 bn p q r qn p2 q2 r2 cap wm x
 let V:=ext (Ec s+ji (C y))
 let P:=ext (ji (p+q*C y))
 let cY:=ext (ji (D.f1.eval (C y)))
 let h:=ord x b-e
 let N:=max (α+3*i) (max (4*m+4*i-e) (2*m+α+2*i-h))
 have wd:H=a*V^4+b*V^2+cY:=by
  simpa only[H,a,V,b,cY,map_add,map_mul,map_pow] using congrArg ext (u8r s y)
 obtain⟨Wn,Wl,To⟩:=edA (a:=a) (b:=b) (c:=cY) (V:=V) (H:=H)
  (M:=M) (R:=o) (T:=J) x aN bN MN wK Md wY U wd e i m me vO cO
 have cb:=uAo7 (R:=o) (T:=J) (W:=W) (d:=zd) (num:=wc)
  (source:=S) (lam:=γ^4) (Φ:=Φ) x wh wK Wn w4 wi wW (pow_ne_zero 4 γN) Φne
  φlin φfour wP N Wl
 obtain⟨wQ,wO,wN⟩:=A.cqS qn y
 have ws:u*V+P=M*a*(γ*o)^2:=by
  simpa only[u,V,P,M,a,γ,o,map_add,map_mul,map_pow] using congrArg ext wQ
 have wv:P=0\/(m+1)/2+(e-i)≤ ord x P:=by simpa only[add_sub_assoc] using pO
 have ww:=fm2 (a:=a) (p:=P) (q:=u) (v:=V) (M:=M) (gamma:=γ) (R:=o)
  x aN we MN γN wh γ0 ws e i m me m0 (z0 q) vO wv t
 have sh:i≤e:=by
  change (e=0/\i=0)\/(e=1/\i=0)\/(e=1/\i=1) at wg
  rcases wg with h|h|h
  ·rw[h.1,h.2]<;>decide
  ·rw[h.1,h.2]<;>decide
  ·rw[h.1,h.2]<;>decide
 have ad:Hj (a*V)=Hj (a*P/u)+γ*a*o/(n*g)*ext A.Q:=by
  have e:=congrArg ext wN
  simp only[map_mul,map_add,map_div₀,←uts] at e
  rw[mul_div_assoc a P u]
  simpa only[a,V,P,u,γ,o,n,g,map_add,map_mul,map_div₀] using e
 have bd:Hj (b*V)=Hj (b*P/u)+γ*M*o/g*ext A.P:=by
  have e:=congrArg ext wO
  simp only[map_mul,map_add,map_div₀,←uts] at e
  rw[mul_div_assoc b P u]
  simpa only[b,V,P,u,γ,M,o,g,map_add,map_mul,map_div₀] using e
 have w2:=dht x aN we gn γN fN wh Qn γ0 ad e i m sh wv aD
 have wI:=dht x aN we gn γN fN wh Qn γ0 ad i i (m+2*(e-i))
   le_rfl (wv.imp_right (by intro hp;clear*-hp;omega)) aD
 rw[show (m+2*(e-i)+1)/2=(m+1)/2+(e-i) by clear*-m e i;omega,
   show ord x u-((m+1)/2+(e-i))-ord x a=ord x u-(m+1)/2-ord x a-e+i by ring] at wI
 have wT (Pn:A.P≠0):=
  edz x bN we MN gn γN wh ((_root_.map_ne_zero ext).mpr Pn) γ0 bd e i m me
   wv bD
 have factor:α+h=2*ord x n+ord x yf:=by
  rw[me] at wj
  unfold α h
  linarith only[wj]
 change 2*((m+1)/2)-2*i+4*PA D x≤ord x (ext (PE p q r)) at kC
 have wb:0 < m→α+e-i < m->(α+e-i-m)%2=0:=by
  intro wG wD
  obtain⟨vn,vo⟩:=t wG
  change V≠0 at vn
  change ord x V=e-i-m at vo
  change rationalDerivative (a*V)=0\/0≤ord x (rationalDerivative (a*V)) at aD
  have eq:ord x (a*V)=α+e-i-m:=by rw[sC x aN vn,vo];unfold α;ring
  by_contra wo
  have w1:(α+e-i-m)%2=1:=by clear*-wo;omega
  have v:=uq2 x (mul_ne_zero aN vn) (by rw[eq];exact w1)
  rcases aD with h|h
  ·exact v.1 h
  ·rw[v.2,eq] at h
   clear*-wD h
   omega
 have wF:e=1->i=0→α=1→∀ j:ℤ,h=4*j->2*j<m->m≤1:=by
  intro en iz ao j ho jm
  by_contra! wl
  have hn:ord x b=1+4*j:=by unfold h at ho;clear*-en ho;omega
  obtain⟨vn,vo⟩:=t (by clear*-wl;omega)
  change V≠0 at vn
  change ord x V=e-i-m at vo
  have wp:(2-m)%2=0:=by
   by_cases mx:m=2
   ·rw[mx];decide
   have hh:=wb (by clear*-wl;omega) (by clear*-en iz ao mx wl;omega)
   clear*-en iz ao hh;omega
  refine fvg x (m:=m) (j:=j) aN bN MN wh vn U wd ao hn
   (me.trans en) (by clear*-en iz vo;omega) ?_ jm wp
  rcases cO with cz|cg
  ·exact .inl cz
  ·right
   change 3*(e-i)≤ord x cY at cg
   clear*-en iz cg;omega
 have wE:e=1->i=0→∀ j:ℤ,ord x n=2*j->m≤α\/2*m≤h:=by
  intro en iz j oj
  by_contra! wo
  have wG:0<m:=by change 0≤α at a0;clear*-wo a0;omega
  obtain⟨vn,vo⟩:=t wG
  change V≠0 at vn
  change ord x V=e-i-m at vo
  have hn:ord x b=1+h:=by unfold h;clear*-en;omega
  have wp:(α+1-m)%2=0:=by
   by_cases wJ:α+1=m
   ·rw[wJ,sub_self];decide
   have pa:=wb wG (by clear*-en iz wo wJ;omega)
   clear*-en iz pa;omega
  have wS:α+h=4*j∨α+h=4*j+1:=by
   have w0:ord x yf=0\/ord x yf=1:=bo _ yp
   clear*-factor oj w0;omega
  refine fux x (m:=m) (j:=j) (α:=α) (h:=h) aN bN MN wh vn U wd rfl hn
   (me.trans en) (by clear*-en iz vo;omega) ?_ wo.2 wp wS
  rcases cO with cz|cg
  ·exact .inl cz
  ·right
   change 3*(e-i)≤ord x cY at cg
   clear*-en iz cg;omega
 have wy:=hRq x M o J MN wh wK e N me
  (by clear*-wg;omega) Wn Wl To
 have wz:0< ord x g->m+i-e≤α+2*ord x (ext A.Q):=by
  intro gp
  let d:=ext (ji A.lU.den)
  have dn:d≠0:=(_root_.map_ne_zero ext).mpr (nz _ A.lU.abU)
  have wA:M*d^4=γ^4*yf+g^4:=by
   have l:jF*A.lU.den^4=(C A.gamma)^4*A.Y+A.G^4:=A.lU.amW
   simpa only[M,d,γ,yf,g,map_mul,map_add,map_pow] using congrArg (fun w=> ext (ji w)) l
  have d0:=z0 A.lU.den
  have wf:=z0 jF
  have wV:ord x d=0:=hOQ x M γ yf d g MN γN yn dn gn wA wf γ0 d0 (bo _ yp) gp
  have dq:rationalDerivative (M*n)= (ext A.Q)^2:=by
   dsimp only[M,n,CQ.Q]
   rw[←map_mul,uh8,←map_pow]
   rfl
  have wt:0≤ ord x M+ord x n:=by
   have hy:ord x yf=0\/ord x yf=1:=bo _ yp
   have hb:0≤ ord x b:=z0 _
   have hm:0≤ ord x M:=wf
   change 0≤ ord x a at a0
   clear*-wj hy hb hm a0
   omega
  by_cases mp:0< m
  ·obtain⟨vn,vo⟩:=t mp
   change V≠0 at vn
   change ord x V=e-i-m at vo
   have da:0≤ ord x (rationalDerivative (a*V)):=by
    rcases aD with h|h
    ·change rationalDerivative (a*V)=0 at h
     rw[h,uli]
    exact h
   rw[wd] at U
   have h:=hOR x a b cY M γ o J u P V g yf d n (ext A.Q)
    aN MN fN dn Qn ab wA qR U ws dq a0 wf γ0.ge (z0 _) (z0 _) d0 wt da vn
   rw[wV,vo] at h
   unfold α
   clear*-h
   omega
  ·have hq:0≤2*ord x (ext A.Q):=by
    have h:0≤ ord x (rationalDerivative (M*n)):=by
     by_cases h:rationalDerivative (M*n)=0
     ·rw[h,uli]
     have wD:=ugV x (mul_ne_zero MN fN) h
     rw[sC _ MN fN] at wD
     clear*-wD wt
     omega
    rw[dq,tI _ Qn] at h
    exact h
   clear*-mp sh a0 hq
   omega
 refine⟨e,m,N,⟨wg,wb,a0,bh,factor,wx,m0,wR,?_,uC,bo _ yp,bo _ wH,z0 _,O,wa,
  ww.2,ww.1,w2,rfl,To,cb⟩,wI,wy,wz,me,wT,?_,wF,wE,?_,?_⟩
 ·linarith only[kC]
 ·intro en
  have wu:ord x M=1:=me.trans en
  have wB:jF*A.lU.den^4=(C A.gamma)^4*A.Y+A.G^4:=A.lU.amW
  have wC:jF*B.den^4=(C A.gamma)^4*Kr (C A.eta) B.num B.den+(A.tA B)^4:=B.amW
  exact⟨u41 x A.gamma A.gamma_ne A.lU.den A.Y A.G yp
   (fun z=> gn (by dsimp only[g];rw[z,map_zero,map_zero])) wB wu,
   u41 x A.gamma A.gamma_ne B.den _ _ wH wr wC wu⟩
 ·let d:=ext (ji A.lU.den)
  have dn:d≠0:=(_root_.map_ne_zero ext).mpr (nz _ A.lU.abU)
  have wA:M*d^4=γ^4*yf+g^4:=by
   have l:jF*A.lU.den^4=(C A.gamma)^4*A.Y+A.G^4:=A.lU.amW
   simpa only[M,d,γ,yf,g,map_mul,map_add,map_pow] using congrArg (fun w=> ext (ji w)) l
  have d0:=z0 A.lU.den
  have wf:=z0 jF
  have dq:rationalDerivative (M*n)= (ext A.Q)^2:=by
   dsimp only[M,n,CQ.Q]
   rw[←map_mul,uh8,←map_pow]
   rfl
  have wt:0≤ ord x M+ord x n:=by
   have hy:ord x yf=0\/ord x yf=1:=bo _ yp
   have hb:0≤ ord x b:=z0 _
   have hm:0≤ ord x M:=wf
   change 0≤ ord x a at a0
   clear*-wj hy hb hm a0
   omega
  change ord x M=e at me
  change 0≤ord x a at a0
  have sd: -i≤ord x F+2*ord x zd:=by
   have zy:=bo _ yp
   have zz:=bo _ wH
   have w3:0≤ord x zd:=z0 _
   change -i≤ord x b-e at bh
   change ord x n=2*ord x F+ord x S at O
   change ord x yf=0\/ord x yf=1 at zy
   change ord x S=0\/ord x S=1 at zz
   clear*-wj O zy zz a0 me bh wg w3
   omega
  refine⟨sd,?_,?_⟩
  ·change 0≤e+ord x n+2*ord x d
   change 0≤ord x d at d0
   clear*-d0 wt me
   omega
  ·intro mp
   obtain⟨vn,vo⟩:=t mp
   change V≠0 at vn
   change ord x V=e-i-m at vo
   have da:0≤ ord x (rationalDerivative (a*V)):=by
    rcases aD with h|h
    ·change rationalDerivative (a*V)=0 at h
     rw[h,uli]
    exact h
   rw[wd] at U
   have wn:=lKk x a b cY M γ o J u P V g yf d n (ext A.Q)
    aN MN fN dn Qn ab wA qR U ws dq a0 wf γ0.ge wt da vn e i m vo me wg mp wv cO
   rw[wa] at wn
   exact wn
 ·exact eiS s p q r qn p2 q2 r2 R T norm x y e m me m0 wR t

end
end ProximityPrize.SubmissionBinaryLower.ubQ
namespace ProximityPrize.SubmissionBinaryLower.ubQ.KV
open Polynomial ubl lY Fl Hv
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
open O5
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
local notation "deg" => jO
attribute [local irreducible] jF

def ulQ (e y f g h b z P d:ℤ) (a:Prop):Prop:=
 Tri e (y-4*b) (4*(g-b)) ∧
 Tri e (f-4*z) (4*(h-z)) ∧
 (a->Tri (y-4*b) (f-4*z) (2*(P-d)-4*b-4*z))

private lemma hz6 (x:L) {M γ y b g:G}
 (f:M≠0) (c:γ≠0) (yn:y≠0) (a:b≠0) (d:g≠0) (h:ord x γ=0)
 (e:M*b^4=γ^4*y+g^4):
 Tri (ord x M) (ord x y-4*ord x b) (4*(ord x g-ord x b)):=by
 have q:=triangle (mul_ne_zero (pow_ne_zero 4 c) yn) (pow_ne_zero 4 d)
   (mul_ne_zero f (pow_ne_zero 4 a)) e.symm x
 rw[sC x (pow_ne_zero 4 c) yn,sC x f (pow_ne_zero 4 a),
    tI x c,tI x a,tI x d,h] at q
 unfold Tri at *
 omega

private lemma l00 (x:L) {M γ y f b z g h C:G} {P d:ℤ}
 (a:γ≠0) (yn:y≠0) (o:f≠0) (c:b≠0) (n:z≠0) (k:C≠0) (r:ord x γ=0)
 (e:M*b^4=γ^4*y+g^4) (j:M*z^4=γ^4*f+h^4) (l:C=g*z+h*b) (p:P=d+2*ord x C):
 Tri (ord x y-4*ord x b) (ord x f-4*ord x z) (2*(P-d)-4*ord x b-4*ord x z):=by
 have m:y*z^4+f*b^4=C^4 / γ^4:=by
  apply(eq_div_iff (pow_ne_zero 4 a)).2
  rw[l,show (g*z+h*b)^4=(g*z)^4+(h*b)^4 from add_pow_char_pow _ _ 2 2,mul_pow,mul_pow]
  linear_combination -z^4*e-b^4*j+(M*b^4*z^4-g^4*z^4-h^4*b^4)*CharTwo.two_eq_zero (R:=G)
 have q:=triangle (mul_ne_zero yn (pow_ne_zero 4 n)) (mul_ne_zero o (pow_ne_zero 4 c))
   (div_ne_zero (pow_ne_zero 4 k) (pow_ne_zero 4 a)) m x
 rw[sC x yn (pow_ne_zero 4 n),sC x o (pow_ne_zero 4 c),
    Xq x (pow_ne_zero 4 k) (pow_ne_zero 4 a),
    tI x n,tI x c,tI x k,tI x a,r] at q
 unfold Tri at *
 omega

def uoL (o l g h y z R T P d U:ℤ):Prop:=
 Tri (2*(z+R)) (2*(h+T)) (2*U) ∧
 Tri (-l-o+2*z-2*y) (2*T+P-d-2*y) (2*U) ∧
 Tri (-l-o+2*h-2*g) (2*R+P-d-2*g) (2*U) ∧
 Tri (P-d) (2*(g+z)) (2*(h+y))

private lemma fvV {u v w:G} (x:L) (a:u≠0) (b:v≠0) (c:w≠0) (e:u+v=w)
  (r s t q:ℤ) (f:r+q=2*ord x u) (g:s+q=2*ord x v) (h:t+q=2*ord x w):
  Tri r s t:=by
 have d:=triangle a b c e x
 unfold Tri at *
 omega

private lemma lZn (x:L) {R T g h y z C P V W:G} {d o l:ℤ}
 (j:R≠0) (k:T≠0) (f:g≠0) (a:h≠0) (yn:y≠0) (b:z≠0) (c:C≠0)
 (m:V≠0) (e:W≠0) (s:V=y*R+g*T) (p:W=z*R+h*T)
 (n:g*z+h*y=C) (t:ord x P=d+2*ord x C) (v: -l=o+2*ord x V):
 uoL o l (ord x g) (ord x h) (ord x y) (ord x z) (ord x R) (ord x T) (ord x P) d (ord x W):=by
 have q:z*V+C*T=y*W:=by
  rw[s,p,←n]
  linear_combination (g*z*T)*CharTwo.two_eq_zero (R:=G)
 have r:h*V+C*R=g*W:=by
  rw[s,p,←n]
  linear_combination (h*y*R)*CharTwo.two_eq_zero (R:=G)
 refine⟨?_,?_,?_,?_⟩
 ·apply fvV x (mul_ne_zero b j) (mul_ne_zero a k) e p.symm _ _ _ 0
  ·rw[sC x b j,add_zero]
  ·rw[sC x a k,add_zero]
  ·rw[add_zero]
 ·apply fvV x (mul_ne_zero b m) (mul_ne_zero c k) (mul_ne_zero yn e) q _ _ _ (2*ord x y)
  ·rw[sC x b m];omega
  ·rw[sC x c k];omega
  ·rw[sC x yn e];omega
 ·apply fvV x (mul_ne_zero a m) (mul_ne_zero c j) (mul_ne_zero f e) r _ _ _ (2*ord x g)
  ·rw[sC x a m];omega
  ·rw[sC x c j];omega
  ·rw[sC x f e];omega
 ·have u:=triangle (mul_ne_zero f b) (mul_ne_zero a yn) c n x
  rw[sC x f b,sC x a yn] at u
  unfold Tri at *
  omega
private lemma nz₂ (p:K[X]) (a:p≠0):ji p≠0:=
 fun z=> a ((IsFractionRing.injective K[X] E) (by simpa [ji] using z))
private lemma XA {D:kA} {s:pX D}
 {p q:K[X]} {R T:E} (A:CQ s p q R T):
 IsCoprime A.G A.lU.den:=by
 obtain⟨u,v,h⟩:=A.lU.coprime
 let a:=C A.gamma⁻¹
 have b:a*C A.gamma=1:=by
  unfold a
  rw[←C_mul,inv_mul_cancel₀ A.gamma_ne,map_one]
 refine⟨u*a,v-u*a*A.nu,?_⟩
 unfold CQ.G aDT
 calc
  _=u*(a*C A.gamma)*A.lU.num+v*A.lU.den:=by ring
  _=_:=by rw[b,mul_one,h]
private lemma djE (x:L) (p q:K[X]) (d:p≠0) (j:q≠0)
  (h:IsCoprime p q):ord x (ext (ji p))=0\/ord x (ext (ji q))=0:=by
 rw[LD,LD]
 by_contra! b
 have c:=(Polynomial.map_ne_zero_iff (jK).injective).mpr d
 have g:=(Polynomial.map_ne_zero_iff (jK).injective).mpr j
 have f:(p.map jK).eval x=0:=(rootMultiplicity_pos c).mp (by omega)
 have k:(q.map jK).eval x=0:=(rootMultiplicity_pos g).mp (by omega)
 obtain⟨u,v,e⟩:=h
 have a:=congrArg (fun z:K[X]=> (z.map jK).eval x) e
 simp only[Polynomial.map_mul,Polynomial.map_add,Polynomial.map_one,eval_add,
  eval_mul,eval_one,f,k,mul_zero,add_zero] at a
 exact zero_ne_one a
lemma jch {D:kA} {s:pX D}
  {p q:K[X]} {R T:E} (A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
  (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0) (r:K[X])
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (Rn:R≠0) (Tn:T≠0) (Φn:A.ag5 B≠0)
  (norm:(D.f1.map ji).eval (Ec s)/ji (D.gj 2)=
   (ji jF)^3*R^4+(ji jF)^4*T^4)
  (F:A.tA B≠0) (wn:A.Q≠0)
  (cap:∀ i,D.k i≤3)
  (b:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) (x:L) {c:Tag} {v l:G} (h:Pass A r c v l):
  ∃ e m π₀:ℤ,ord x (ext (ji jF))=e∧
    (e=1->Fb D x=0->ord x (ext (ji (D.gj 2)))=1→
      ∀ j:ℤ,ord x (ext (ji (D.gj 1)))-e=4*j->2*j<m->m≤1)∧
    (e=1->Fb D x=0→∀ j:ℤ,ord x (ext A.lU.next)=2*j→
      m≤ord x (ext (ji (D.gj 2)))\/2*m≤ord x (ext (ji (D.gj 1)))-e)/\uoO (ord x (ext (ji (D.gj 2)))) e (Fb D x) m
     (ord x (ext A.lU.next)) (ord x (ext B.next)) (ord x (ext (ji (A.tA B))))
     (ord x (ext (ji A.lU.den))) (ord x (ext (ji B.den))) ∧
    ulQ e (ord x (ext (ji A.Y))) (ord x (ext (ji (Kr (C A.eta) B.num B.den))))
     (ord x (ext (ji A.G))) (ord x (ext (ji (A.tA B))))
     (ord x (ext (ji A.lU.den))) (ord x (ext (ji B.den))) (ord x (ext A.P)) (ord x (ext B.next)) (A.P≠0) ∧
    (A.P≠0->uoL (ord x (ext A.lU.next)) (-ord x (ext (Uy s q r)))
     (ord x (ext (ji A.G))) (ord x (ext (ji (A.tA B))))
     (ord x (ext (ji A.lU.den))) (ord x (ext (ji B.den)))
     (ord x (ext R)) (ord x (ext T)) (ord x (ext A.P)) (ord x (ext B.next)) (ord x (ext (A.ag5 B)))) ∧
    Cell c (ord x (ext A.lU.next)) (ord x (ext (ji A.G)))
    (ord x (ext (ji (D.gj 2)))) (ord x (ext (ji (D.gj 1)))-e)
    (ord x (ext (ji A.Y))) m
    (ord x (ext (PE p q r))-4*PA D x)
    (ord x (ext A.Q)) (-ord x (ext (Uy s q r)))
    (ord x (ext R)) (ord x (ext T)) (ord x (ext (ji q)))
    (ord x (ext (ji (A.tA B)))) (ord x (ext (ji (Kr (C A.eta) B.num B.den))))
    (ord x (ext B.next)) (max 0 (-ord x (ext (A.ag5 B)))) π₀
    (ord x (ext (ji B.den))) (Fb D x) e (TN D x)
    (PA D x) (ord x (ext (ji A.lU.den))) (ord x (ext A.P)) (ord x v) (ord x l):=by
 obtain⟨e,m,J,a,wh,M,N,me,ws,wj,U,S,wg,wd⟩:=l48 A B p0 bn qn r p2 q2 r2
  Rn Tn Φn norm F wn cap b x
 have g:=(_root_.map_ne_zero ext).mpr (A.bQE r p0 p2 q2 r2 norm)
 have wm:=congrArg ext (A.bsm r p2 q2 r2 norm)
 rw[map_mul,map_pow] at wm
 have d:=congrArg (ord x) wm
 rw[sC x ((_root_.map_ne_zero ext).mpr A.lU.next_ne) (pow_ne_zero 2 g),tI x g] at d
 have bs:=u0v D x
 have V:=a.second_factor
 have wl:=a.second_source
 have g0:0≤ord x (ext (ji A.G)):=by rw[LD];positivity
 have wq:(-ord x (ext (Uy s q r)))%2=
   ord x (ext (ji (Kr (C A.eta) B.num B.den))):=by
  clear*-V wl d
  omega
 have Gn:ext (ji A.G)≠0:=(_root_.map_ne_zero ext).mpr (nz₂ _
  (fun z=> qn ((IsFractionRing.injective K[X] E) (by
   have h:ji q=A.lU.next*(ji A.G)^2:=A.lU.wronskian
   rw[h,z,map_zero,zero_pow (by decide:(2:ℕ)≠0),mul_zero]))))
 have h0:0≤PA D x:=by unfold PA;split<;>decide
 have te:ord x (ext T)+(ord x (ext (PE p q r))-4*PA D x)+
   3*Fb D x≥0:=by
  have o:=u7t s p0 bn p q r qn p2 q2 r2 R T Tn norm cap x
  change max 0 (-ord x (ext T))+4*PA D x ≤
   ord x (ext (PE p q r))+3*Fb D x at o
  clear*-o
  omega
 have g1:0≤ord x (ext (ji (A.tA B))):=by rw[LD];positivity
 have h1:PA D x+Fb D x≤1:=by
  unfold Fb
  split
  ·rename_i o
   obtain⟨j,hj,hx⟩:=Finset.mem_map.mp o
   have l:=(Finset.mem_filter.mp hj).2
   rw[upg D j x hx.symm,if_neg (by omega)]
   decide
  ·unfold PA;split<;>decide
 have he:PA D x≤e:=by
  rw[←me]
  by_cases n:∃ j:I,x=jK (BinaryIRSProfile.domain j)
  ·rw[ulo x n]
   unfold PA;split<;>decide
  rw[usX x n,u6F D x n]
 refine⟨e,m,J,me,U,S,wg,?_,?_,⟨a,bs,g0,g1,wj,wq,le_max_left _ _,wd,h0,h1,he,
  te,M,eg8 A qn r p2 q2 r2 Rn x,wh,N,
  by rw[LD];positivity,
  djE x _ _ (fun z=>Gn (by rw[z,map_zero,map_zero])) A.lU.abU (XA A),?_,?_,?_⟩⟩
 ·have Mn:jF≠0:=fun z=> by
   have h:=UZ
   rw[z,natDegree_zero] at h
   omega
  have mn:=(_root_.map_ne_zero ext).mpr (nz₂ _ Mn)
  have W:=(_root_.map_ne_zero ext).mpr (nz₂ _ (C_ne_zero.mpr A.gamma_ne))
  have Yn:ext (ji A.Y)≠0:=(_root_.map_ne_zero ext).mpr (nz₂ _ (uic A.lU.coprime).ne_zero)
  have Fn:ext (ji (Kr (C A.eta) B.num B.den))≠0:=(_root_.map_ne_zero ext).mpr (nz₂ _ (uic B.coprime).ne_zero)
  have Bn:=(_root_.map_ne_zero ext).mpr (nz₂ _ A.lU.abU)
  have Zn:=(_root_.map_ne_zero ext).mpr (nz₂ _ B.abU)
  have we:jF*A.lU.den^4=(C A.gamma)^4*A.Y+A.G^4:=A.lU.amW
  have wf:jF*B.den^4=(C A.gamma)^4*Kr (C A.eta) B.num B.den+(A.tA B)^4:=B.amW
  have u:=congrArg ext (congrArg ji we)
  have w:=congrArg ext (congrArg ji wf)
  simp only[map_add,map_mul,map_pow] at u w
  rw[←me]
  refine⟨hz6 x mn W Yn Bn Gn (uiZ x A.gamma) u,
    hz6 x mn W Fn Zn ((_root_.map_ne_zero ext).mpr (nz₂ _ F)) (uiZ x A.gamma) w,?_⟩
  intro pn
  have ab7:=congrArg ext (A.aIC B)
  simp only[map_mul,map_pow] at ab7
  have O:ext (ji (A.ab7 B))≠0:=by
   intro wo
   rw[wo,zero_pow (by decide:(2:ℕ)≠0),mul_zero] at ab7
   exact(_root_.map_ne_zero ext).mpr pn ab7
  have lc:=congrArg ext (congrArg ji (A.dhN B))
  simp only[map_add,map_mul] at lc
  refine l00 x W Yn Fn Bn Zn (mul_ne_zero W O) (uiZ x A.gamma) u w lc ?_
  rw[ab7,sC x ((_root_.map_ne_zero ext).mpr B.next_ne) (pow_ne_zero _ O),tI x O,
     sC x W O,uiZ x A.gamma,zero_add]
  rfl
 ·intro pn
  have ab7:=congrArg ext (A.aIC B)
  simp only[map_mul,map_pow] at ab7
  have O:ext (ji (A.ab7 B))≠0:=by
   intro w
   rw[w,zero_pow (by decide:(2:ℕ)≠0),mul_zero] at ab7
   exact(_root_.map_ne_zero ext).mpr pn ab7
  have W:=(_root_.map_ne_zero ext).mpr (nz₂ _ (C_ne_zero.mpr A.gamma_ne))
  have lc:=congrArg ext (congrArg ji (A.dhN B))
  simp only[map_add,map_mul] at lc
  refine lZn x ((_root_.map_ne_zero ext).mpr Rn) ((_root_.map_ne_zero ext).mpr Tn) Gn
    ((_root_.map_ne_zero ext).mpr (nz₂ _ F))
    ((_root_.map_ne_zero ext).mpr (nz₂ _ A.lU.abU))
    ((_root_.map_ne_zero ext).mpr (nz₂ _ B.abU)) (mul_ne_zero W O)
    g ((_root_.map_ne_zero ext).mpr Φn) ?_ ?_ lc.symm ?_ ?_
  ·simp only[CQ.phi,map_add,map_mul]
  ·simp only[CQ.ag5,map_add,map_mul]
  ·rw[ab7,sC x ((_root_.map_ne_zero ext).mpr B.next_ne) (pow_ne_zero _ O),tI x O,
     sC x W O,uiZ x A.gamma,zero_add]
   rfl
  ·clear*-d;omega
 ·intro k
  have wb:=h.abl.mp k
  obtain⟨u,un,hd,_,wa,wc,H⟩:=A.u1t B wb
  have uN:=(_root_.map_ne_zero ext).mpr (nz₂ _ (C_ne_zero.mpr un))
  have u0:ord x (ext (ji (C u)))=0:=uiZ x u
  have Yn:ext (ji A.Y)≠0:=(_root_.map_ne_zero ext).mpr (nz₂ _ (uic A.lU.coprime).ne_zero)
  have wp:ord x (ext (ji A.G))=ord x (ext (ji (A.tA B))):=by
   rw[wa,map_mul,map_mul,sC x uN Gn,u0,zero_add]
  have wv:ord x (ext (ji A.Y))=ord x (ext (ji (Kr (C A.eta) B.num B.den))):=by
   rw[wc,map_mul,map_mul,map_pow,map_pow,sC x (pow_ne_zero _ uN) Yn,tI x uN,u0,mul_zero,zero_add]
  have y:ord x (ext (A.ag5 B))=ord x (ext A.phi):=by
   rw[H,map_mul,sC x uN g,u0,zero_add]
  have wk: -ord x (ext (Uy s q r)) ≤
    2*max 0 (-ord x (ext (A.ag5 B)))-ord x (ext A.lU.next):=by clear*-d y;omega
  refine⟨wp,wv,wk,?_,by intro hp;clear*-y d hp;omega,?_⟩
  ·intro i0 m0 a3 h1 z1
   have f:=a.factor
   have so:=a.source
   have wr:=a.wronskian
   have wt:=a.polar_lower
   apply eim s p0 p q r qn p2 q2 r2 R T Rn norm b x a3 <;>
    clear*-g0 i0 m0 a3 h1 z1 wk f so wr wt<;>omega
  rw[hd,map_mul,map_mul,sC x uN ((_root_.map_ne_zero ext).mpr (nz₂ _ A.lU.abU)),u0,zero_add]
 ·intro k
  have Pn:A.P≠0:=fun z=>Bool.false_ne_true (k.symm.trans (h.abl.mpr z))
  have ab7:=A.aIC B
  have Wn:ext (ji (A.ab7 B))≠0:=by
   intro z
   have wi:=congrArg ext ab7
   simp only[map_mul,map_pow,z,zero_pow (by decide:(2:ℕ)≠0),mul_zero] at wi
   exact(_root_.map_ne_zero ext).mpr Pn wi
  have t:ord x (ext A.P)=ord x (ext B.next)+2*ord x (ext (ji (A.ab7 B))):=by
   have h:=congrArg ext ab7
   simp only[map_mul,map_pow] at h
   rw[h,sC x ((_root_.map_ne_zero ext).mpr B.next_ne) (pow_ne_zero _ Wn),tI x Wn]
   rfl
  have wu:0≤ord x (ext (ji (A.ab7 B))):=by rw[LD];positivity
  have nn:=A.dhO bn x Pn
  have f0:=(A.u15 bn x).1
  have pe:(ord x (ext A.P)+ord x (ext B.next))%2=0:=by clear*-t;omega
  have ps:0≤ord x (ext A.P)+ord x (ext B.next):=by
   have o:0≤Fb D x/\Fb D x≤1:=by
    unfold Fb;split<;>omega
   clear*-V f0 nn wl pe o
   omega
  have pd:ord x (ext B.next)≤ord x (ext A.P):=by clear*-t wu;omega
  exact⟨pd,ps,pe,ws Pn⟩
 rw[sub_add_cancel];exact h.Sp x

