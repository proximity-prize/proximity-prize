import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalSSpecial6407
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ
section
open Polynomial ubl lY Fl Hv b9Q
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
attribute [local irreducible] jF
private lemma nz(p:K[X])(a:p≠0):ji p≠0:=
 fun z=>a ((IsFractionRing.injective K[X] E) (by simpa [ji] using z))
private lemma Mn:jF≠0:=fun z=>by
 have h:=UZ
 rw[z,natDegree_zero] at h
 omega
private lemma u8r{D:kA}(s:pX D)(y:K):
  let v:=Ec s+ji (C y)
  (D.f1.map ji).eval (Ec s)=ji (D.gj 2)*v^4+
   ji (D.gj 1)*v^2+ji (D.f1.eval (C y)):=by
 rw[(unF s).1,uuk]
 simp only[quartic,eval_add,eval_mul,eval_pow,eval_X,eval_C,map_add,map_mul,map_pow]
 exact(u5G _ _ _ _ _).symm
private lemma mLr(a e i p:ℤ)(c:0<=a)
  (b:(e=0/\i=0)\/(e=1/\i=0)\/(e=1/\i=1))
  (bound:(a+3*(e-i))/2<=p):a/2+2*(e-i)<=2*p:=by
 rcases b with s|s|s<;>omega
private lemma mLs(m i c k:ℤ)(a:0<=c)
 (bound:2*((m+1)/2)-2*i+4*c<=k):m<=k+2*i:=by omega
lemma CQ.OR.icH{D:kA}{s:pX D}
  {p q:K[X]}{R T:E}(A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
  {r:K[X]}(data:A.OR B r)
  (p0:s.P0≠0)(bn:D.gj 1≠0)(qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative)(r2:r^2=(D.gj 1*D.gj 0).derivative)
  (Tn:T≠0)
  (norm:(D.f1.map ji).eval (Ec s)/ji (D.gj 2)=
   (ji jF)^3*R^4+(ji jF)^4*T^4)
  (cap: ∀ i,D.k i<=3)
  (n: ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)(x:L):
  -3*Fb D x<=ord x (ext data.S):=by
 let a:=ext (ji (D.gj 2))
 let b:=ext (ji (D.gj 1))
 let j:=ext (ji q)
 let M:=ext (ji jF)
 let H:=ext ((D.f1.map ji).eval (Ec s))
 let g:=ext (ji A.G)
 let wi:=ext (ji (A.tA B))
 let yf:=ext (ji A.Y)
 let d:=ext (ji (Kr (C A.eta) B.num B.den))
 let wj:=ext A.lU.next
 let wk:=ext B.next
 let α:=ord x a
 let i:=Fb D x
 let c:=PA D x
 let γ:=ext (ji (C A.gamma))
 let o:=ext R
 let l:=ext T
 let W:=o^4+M*l^4
 let zd:=ext (ji B.den)
 let U:=ext data.direction
 let v:=ext (PE p q r)
 have aN:a≠0:=(_root_.map_ne_zero ext).mpr (nz _ D.GV)
 have bN:b≠0:=(_root_.map_ne_zero ext).mpr (nz _ bn)
 have MN:M≠0:=(_root_.map_ne_zero ext).mpr (nz _ Mn)
 have u:j≠0:=(_root_.map_ne_zero ext).mpr (nz _ qn)
 have γN:γ≠0:=(_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr A.gamma_ne))
 have γ0:ord x γ=0:=uiZ x _
 have we:l≠0:=(_root_.map_ne_zero ext).mpr Tn
 have Un:U≠0:=(_root_.map_ne_zero ext).mpr data.direction_ne
 have dn:v≠0:=(_root_.map_ne_zero ext).mpr data.bis
 have wc:(Kr (C A.eta) B.num B.den).Separable:=uic B.coprime
 have wb:d≠0:=(_root_.map_ne_zero ext).mpr (nz _ wc.ne_zero)
 have z1:ord x d<=1:=by
  change ord x (ext (ji (Kr _ _ _)))<=1
  rw[LD]
  exact_mod_cast rootMultiplicity_le_one_of_separable (wc.map (f:=jK)) x
 have md:rationalDerivative M=ext (ji (C (jF.coeff 1))):=by
  dsimp only[M]
  rw[uh8,ufU,ue4.1]
 have Md:rationalDerivative M≠0:=md.symm ▸
  (_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr ue4.2.1))
 have wd:ord x (rationalDerivative M)=0:=by rw[md,uiZ]
 have t:H/a=M^3*o^4+M^4*l^4:=by
  simpa only[H,a,M,o,l,map_div₀,map_add,map_mul,map_pow] using congrArg ext norm
 have F:H=γ^4*a*M^3*d*U^4:=by
  simpa only[H,γ,a,M,d,U,map_mul,map_pow] using congrArg ext data.slope_eq
 have wh:W=γ^4*d*U^4:=by
  apply mul_left_cancel₀ (mul_ne_zero aN (pow_ne_zero 3 MN))
  have hv:=(div_eq_iff aN).mp t
  unfold W
  linear_combination -hv+F
 have wa:ord x W=ord x d+4*ord x U:=by
  rw[wh,sC x (mul_ne_zero (pow_ne_zero 4 γN) wb) (pow_ne_zero 4 Un),
   sC x (pow_ne_zero 4 γN) wb,tI x γN,tI x Un,γ0]
  ring
 obtain⟨y,e,m,site,me,bh,m0,mθ,kC,uC,vO,pO,positive,aD,bD,cO⟩:=
  ft6 s p0 bn p q r qn p2 q2 r2 cap n x
 let V:=ext (Ec s+ji (C y))
 let P:=ext (ji (p+q*C y))
 let J:=ext (ji (r+q*(C y)^2))
 let N:=ext (ji (D.f1.eval (C y)))
 let h:=ord x b-e
 have w:H=a*V^4+b*V^2+N:=by
  simpa only[H,a,V,b,N,map_add,map_mul,map_pow] using congrArg ext (u8r s y)
 obtain⟨_,Wl,_⟩:=edA (a:=a) (b:=b) (c:=N) (V:=V) (H:=H)
  (M:=M) (R:=o) (T:=l) x aN bN MN we Md wd t w e i m me vO cO
 change (e=0/\i=0)\/(e=1/\i=0)\/(e=1/\i=1) at site
 have e0:0<=e:=by rcases site with s|s|s<;>rw[s.1]<;>decide
 have i0:i=0\/i=1:=by
  rcases site with s|s|s
  ·exact Or.inl s.2
  ·exact Or.inl s.2
  ·exact Or.inr s.2
 have ie:i<=e:=by rcases site with s|s|s<;>rw[s.1,s.2]<;>decide
 have c0:0<=c:=by unfold c PA;split<;>decide
 have α0:0<=α:=by unfold α a;rw[LD];positivity
 have⟨pd,qd,rd⟩:=hSm p q r (C y) p2 q2 r2
 change rationalDerivative (a*N)=P^2 at pd
 change rationalDerivative (a*b)=j^2 at qd
 change rationalDerivative (b*N)=J^2 at rd
 have pC:P=0\/(α+3*(e-i))/2<=ord x P:=by
  apply u85 x pd
  by_cases z:N=0
  ·exact Or.inl (by rw[z,mul_zero])
  rw[sC x aN z]
  have cz:=cO.resolve_left z
  exact Or.inr (by change _<=α+_;linarith only[cz])
 have qC:(α+e-i)/2<=ord x j:=
  (u85 x qd (α+e-i)
   (Or.inr (by rw[sC x aN bN];change _<=α+_;linarith only[bh]))).resolve_left u
 have rC:J=0\/2*(e-i)<=ord x J:=by
  have wf:=u85 x rd (4*(e-i)) (by
   by_cases z:N=0
   ·exact Or.inl (by rw[z,mul_zero])
   rw[sC x bN z]
   have cz:=cO.resolve_left z
   exact Or.inr (by linarith only[cz,bh]))
  simpa only[show (4*(e-i))/2=2*(e-i) by omega] using wf
 have wg:M^2*v=P^2+j*J:=uAGq p q r (C y)
 have kL:=drB x u MN dn wg (α/2+2*(e-i))
  (pC.imp_right (mLr α e i _ α0 site))
  (rC.imp_right (fun rO=>by
   have le:α<=α+e-i:=by linarith only[ie]
   have qb:α/2<=ord x j:=(Int.ediv_le_ediv (by decide:(0:ℤ)<2) le).trans qC
   linarith only[qb,rO]))
 rw[me] at kL
 change 2*((m+1)/2)-2*i+4*c<=ord x v at kC
 rw[wa] at Wl
 have O:=mLl α h m (ord x v) (ord x U) (ord x d) e i
  i0 e0 m0 bh (mLs m i c (ord x v) c0 kC) (by linarith only[kL]) z1 Wl
 change -3*i<=ord x (ext ((PE p q r)*data.direction))
 rw[map_mul,sC x dn Un]
 exact O
end
section
open Polynomial
set_option maxHeartbeats 2900000
set_option maxRecDepth 6600
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
private lemma fN5(b a:ℤ):
  b-(max 0 (-a)+1)/2<=(2*b+a)/2:=by
 obtain h|h:=le_total 0 (-a)
 ·rw[max_eq_right h]
  omega
 ·rw[max_eq_left h]
  omega
private lemma flH(x:F){a p q:E}
  (d:a≠0)(e:q≠0){v:ℤ}
  (c:p=0\/v<=ord x p):
  Hj (a*p/q)=0\/(ord x a+v-ord x q)/2<=ord x (Hj (a*p/q)):=by
 apply hDY
 by_cases b:p=0
 ·exact Or.inl (by rw[b,mul_zero,zero_div])
 rw[Xq x (mul_ne_zero d b) e,sC x d b]
 exact Or.inr (by have h:=c.resolve_left b;omega)
private lemma flG(x:F)(u:E)(h:ℤ)
  (a:rationalDerivative u=0\/2*h<=ord x (rationalDerivative u)):
  Hj u=0\/h<=ord x (Hj u):=by
 by_cases z:Hj u=0
 ·exact Or.inl z
 have b:rationalDerivative u≠0:=pow_ne_zero _ z
 have e:=a.resolve_left b
 change 2*h<=ord x ((Hj u)^2) at e
 rw[tI x z] at e
 change 2*h<=2*ord x (Hj u) at e
 exact Or.inr (by omega)
lemma edz(x:F){b p q v M g R gamma P:E}
  (z:b≠0)(B:q≠0)(f:M≠0)(s:g≠0)(γn:gamma≠0)
  (o:R≠0)(u:P≠0)(γ0:ord x gamma=0)
  (r:Hj (b*v)=Hj (b*p/q)+gamma*M*R/g*P)
  (e i m:ℤ)(A:ord x M=e)
  (l:p=0\/(m+1)/2+(e-i)<=ord x p)
  (w:rationalDerivative (b*v)=0\/2*(e-i)<=ord x (rationalDerivative (b*v))):
  ord x g-i-ord x R-(max 0 (ord x q-(m+1)/2-(ord x b-e)-i)+1)/2<=ord x P:=by
 let a:=gamma*M*R/g*P
 have c:a≠0:=mul_ne_zero
  (div_ne_zero (mul_ne_zero (mul_ne_zero γn f) o) s) u
 let d:=(max 0 (ord x q-(m+1)/2-(ord x b-e)-i)+1)/2
 have C:0<=d:=by unfold d;have h:=le_max_left (0:ℤ) (ord x q-(m+1)/2-(ord x b-e)-i);omega
 have left:=flG x (b*v) (e-i) w
 have right:=flH x z B l
 have t:(e-i)-d<=(ord x b+((m+1)/2+(e-i))-ord x q)/2:=by
  have h:=fN5 (e-i) (ord x b-e+i+(m+1)/2-ord x q)
  rw[show -(ord x b-e+i+(m+1)/2-ord x q)=ord x q-(m+1)/2-(ord x b-e)-i by ring,
   show 2*(e-i)+(ord x b-e+i+(m+1)/2-ord x q)=ord x b+((m+1)/2+(e-i))-ord x q by ring] at h
  exact h
 have j:Hj (b*v)=0\/(e-i)-d<=ord x (Hj (b*v)):=
  left.imp_right (by omega)
 have k:=right.imp_right (t.trans ·)
 have n:a=Hj (b*v)+Hj (b*p/q):=by
  have y:Hj (b*v)=Hj (b*p/q)+a:=r
  rw[y,add_comm (Hj (b*p/q)) a,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have L:=uhn x (n ▸ c) j k
 rw[min_self,<-n] at L
 unfold a at L
 rw[sC x (div_ne_zero (mul_ne_zero (mul_ne_zero γn f) o) s) u,
  Xq x (mul_ne_zero (mul_ne_zero γn f) o) s,
  sC x (mul_ne_zero γn f) o,sC x γn f,γ0,zero_add,A] at L
 change ord x g-i-ord x R-d<=ord x P
 omega
lemma dht(x:F){a p q v g R gamma f Q:E}
  (j:a≠0)(C:q≠0)(r:g≠0)(γn:gamma≠0)(o:f≠0)
  (n:R≠0)(y:Q≠0)(γ0:ord x gamma=0)
  (s:Hj (a*v)=Hj (a*p/q)+gamma*a*R/(f*g)*Q)
  (e i m:ℤ)(w:i<=e)
  (k:p=0\/(m+1)/2+(e-i)<=ord x p)
  (z:rationalDerivative (a*v)=0\/0<=ord x (rationalDerivative (a*v))):
  ord x f+ord x g-ord x a-ord x R-(max 0 (ord x q-(m+1)/2-ord x a)+1)/2<=ord x Q:=by
 let b:=gamma*a*R/(f*g)*Q
 have c:b≠0:=mul_ne_zero
  (div_ne_zero (mul_ne_zero (mul_ne_zero γn j) n) (mul_ne_zero o r)) y
 let d:=(max 0 (ord x q-(m+1)/2-ord x a)+1)/2
 have D:0<=d:=by unfold d;have h:=le_max_left (0:ℤ) (ord x q-(m+1)/2-ord x a);omega
 have left:Hj (a*v)=0 \/ -d<=ord x (Hj (a*v)):=by
  have t:rationalDerivative (a*v)=0\/2*(0:ℤ)<=ord x (rationalDerivative (a*v)):=by simpa using z
  exact(flG x (a*v) 0 t).imp_right (by omega)
 have B:p=0\/(m+1)/2<=ord x p:=k.imp_right (by omega)
 have right:=flH x j C B
 have u: -d<=(ord x a+(m+1)/2-ord x q)/2:=by
  have h:=fN5 0 (ord x a+(m+1)/2-ord x q)
  rw[show -(ord x a+(m+1)/2-ord x q)=ord x q-(m+1)/2-ord x a by ring,
   mul_zero,zero_add,zero_sub] at h
  exact h
 have l:b=Hj (a*v)+Hj (a*p/q):=by
  have A:Hj (a*v)=Hj (a*p/q)+b:=s
  rw[A,add_comm (Hj (a*p/q)) b,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have L:=uhn x (l ▸ c) left (right.imp_right (u.trans ·))
 rw[min_self,<-l] at L
 unfold b at L
 rw[sC x (div_ne_zero (mul_ne_zero (mul_ne_zero γn j) n) (mul_ne_zero o r)) y,
  Xq x (mul_ne_zero (mul_ne_zero γn j) n) (mul_ne_zero o r),
  sC x (mul_ne_zero γn j) n,sC x γn j,sC x o r,γ0,zero_add] at L
 change ord x f+ord x g-ord x a-ord x R-d<=ord x Q
 omega
lemma lhw(x:F){a b p q v M g R gamma f P Q:E}
  (r:a≠0)(B:b≠0)(o:q≠0)(H:v≠0)
  (w:M≠0)(t:g≠0)(γn:gamma≠0)(C:f≠0)(D:P≠0)(y:Q≠0)
  (γ0:ord x gamma=0)
  (k:q*v+p=M*a*(gamma*R)^2)
  (n:Hj (b*v)=Hj (b*p/q)+gamma*M*R/g*P)
  (l:Hj (a*v)=Hj (a*p/q)+gamma*a*R/(f*g)*Q)
  (e i m:ℤ)(u:ord x M=e)(j:i<=e)(m0:0<=m)
  (h:ord x v=e-i-m)(s:ord x q< m)
  (d:p=0\/(m+1)/2+(e-i)<=ord x p)
  (A:rationalDerivative (b*v)=0\/2*(e-i)<=ord x (rationalDerivative (b*v)))
  (z:rationalDerivative (a*v)=0\/0<=ord x (rationalDerivative (a*v))):
  2*ord x R=ord x q-m-i-ord x a /\
   ord x g-i-ord x R-
    (max 0 (ord x q-(m+1)/2-(ord x b-e)-i)+1)/2<=ord x P /\
   ord x f+ord x g-ord x a-ord x R-
    (max 0 (ord x q-(m+1)/2-ord x a)+1)/2<=ord x Q:=by
 have c:p=0\/ord x q+ord x v< ord x p:=d.imp_right (by rw[h];omega)
 obtain⟨Rn,rO⟩:=cLt x o H w r γn γ0 k c
 rw[u,h] at rO
 refine⟨by omega,?_,?_⟩
 ·exact edz x B o w t γn Rn D γ0 n e i m u d A
 ·exact dht x r o t γn C Rn y γ0 l e i m j d z
end
section
open Polynomial ubl lY Fl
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
lemma uo9(D:kA)(cap: ∀ i,D.k i<=3)
  (s:Finset L)(h:uil D⊆s):
  (∑ x∈s,PA D x)=(D.n3:ℤ):=by
 unfold PA
 rw[<-Finset.sum_filter]
 have b:s.filter (·∈uil D)=uil D:=by
  ext x
  simp only[Finset.mem_filter]
  exact⟨fun a=>a.2,fun a=>⟨h a,a⟩⟩
 rw[b,Finset.sum_const,nsmul_eq_mul,mul_one,lho D cap]
end
section
open scoped Classical
open Polynomial ubl lY Fl Hv b9Q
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
attribute [local irreducible] jF
noncomputable def ui8 (D:kA):Finset L:=
 (Finset.univ.filter fun i:I=>D.k i=1).map
  (⟨fun i=>jK (BinaryIRSProfile.domain i),
   (jK).injective.comp BinaryIRSProfile.domain.injective⟩)
noncomputable def TN (D:kA)(x:L):ℤ:=
 if x∈ui8 D then 1 else 0
lemma urE(D:kA)(s:Finset L)(h:ui8 D⊆s):
  (∑ x∈s,TN D x)=(D.n1:ℤ):=by
 unfold TN
 rw[<-Finset.sum_filter]
 have b:s.filter (·∈ui8 D)=ui8 D:=by
  ext x
  simp only[Finset.mem_filter]
  exact⟨fun a=>a.2,fun a=>⟨h a,a⟩⟩
 rw[b,Finset.sum_const,nsmul_eq_mul,mul_one]
 unfold ui8 kA.n1
 rw[Finset.card_map]
private lemma lty(D:kA)(j:I)(x:L)
  (ix:x=jK (BinaryIRSProfile.domain j)):
  TN D x=(if D.k j=1 then 1 else 0):=by
 unfold TN ui8
 have b:x∈Finset.map (⟨fun i:I=>jK (BinaryIRSProfile.domain i),
   (jK).injective.comp BinaryIRSProfile.domain.injective⟩)
   (Finset.univ.filter fun i:I=>D.k i=1)↔D.k j=1:=by
  rw[Finset.mem_map]
  constructor
  ·rintro⟨a,ha,hx⟩
   change jK (BinaryIRSProfile.domain a)=x at hx
   rw[ix] at hx
   have c:=BinaryIRSProfile.domain.injective ((jK).injective hx)
   subst a
   exact(Finset.mem_filter.mp ha).2
  ·intro k
   exact⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,k⟩,ix.symm⟩
 simp only[b]
lemma CQ.OR.bYq{D:kA}{s:pX D}
  {p q:K[X]}{R T:E}(A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
  {r:K[X]}(data:A.OR B r)
  (p0:s.P0≠0)(m:D.gj 1≠0)(n:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (g:q^2=(D.gj 2*D.gj 1).derivative)(l:r^2=(D.gj 1*D.gj 0).derivative)
  (o:T≠0)
  (norm:(D.f1.map ji).eval (Ec s)/ji (D.gj 2)=
   (ji jF)^3*R^4+(ji jF)^4*T^4)
  (cap: ∀ i,D.k i<=3)
  (a: ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)(x:L):
  4*PA D x-3*Fb D x+TN D x<=ord x (ext data.S):=by
 have c:=data.icH A B p0 m n p2 g l o norm cap a x
 by_cases d: ∃ j:I,x=jK (BinaryIRSProfile.domain j)
 ·obtain⟨j,ix⟩:=d
  rw[upg D j x ix,lty D j x ix]
  by_cases b:D.k j=3
  ·have c:=data.ibw A B p2 g l j b (a j) x ix
   have f:0<=Fb D x:=by unfold Fb;split<;>omega
   simp only[b,show (3:ℕ)≠1 by decide,ite_true,ite_false]
   omega
  by_cases e:D.k j=1
  ·have c:=data.icd A B m n p2 g l j e x ix
   have t:Fb D x=1:=by
    unfold Fb
    apply if_pos
    exact Finset.mem_map.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩,ix.symm⟩
   simp only[e,show (1:ℕ)≠3 by decide,ite_true,ite_false,t]
   omega
  simp only[b,e,ite_false]
  omega
 ·rw[u6F D x d]
  have zero:TN D x=0:=by
   unfold TN ui8
   apply if_neg
   intro h
   obtain⟨j,_,h⟩:=Finset.mem_map.mp h
   exact d ⟨j,h.symm⟩
  rw[zero]
  omega
lemma CQ.OR.ifK{D:kA}{s:pX D}
  {p q:K[X]}{R T:E}(A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
  {r:K[X]}(data:A.OR B r)
  (p0:s.P0≠0)(j:D.gj 1≠0)(m:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (l:q^2=(D.gj 2*D.gj 1).derivative)(n:r^2=(D.gj 1*D.gj 0).derivative)
  (g:T≠0)
  (norm:(D.f1.map ji).eval (Ec s)/ji (D.gj 2)=
   (ji jF)^3*R^4+(ji jF)^4*T^4)
  (cap: ∀ i,D.k i<=3)
  (c: ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0):
  4*(D.n3:ℤ)-2*(D.n1:ℤ)-3*(D.n0:ℤ)<=jO data.S:=by
 classical
 let u:=ext data.S
 let a:=(ratModel u).num.roots.toFinset∪(ratModel u).denom.roots.toFinset
 let s:=a∪(uil D∪ui8 D)
 have d:a⊆s:=Finset.subset_union_left
 have e:ui8 D⊆s:=Finset.subset_union_right.trans Finset.subset_union_right
 have f:uil D⊆s:=Finset.subset_union_left.trans Finset.subset_union_right
 have ord:=ujp u s (Finset.subset_union_left.trans d) (Finset.subset_union_right.trans d)
 change (∑ x∈s,ubQ.ord x (ext data.S))=jO (ext data.S) at ord
 rw[uec jK data.S data.aL9] at ord
 have h:=Finset.sum_le_sum (s:=s) (fun x _=>data.bYq A B p0 j m p2 l n g norm cap c x)
 rw[Finset.sum_add_distrib,Finset.sum_sub_distrib,<-Finset.mul_sum,<-Finset.mul_sum,
  ord,uo9 D cap s f,urE D s e] at h
 have b:=umP D s
 push_cast at b
 omega
end
section
open Polynomial ubl lY Fl Hv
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
local notation (priority:=high) "X" => Polynomial.X
attribute [local irreducible] jF
private lemma uyd(p:K[X])(a:p≠0):ext (ji p)≠0:=
 (_root_.map_ne_zero ext).mpr (fun z=>
  a ((IsFractionRing.injective K[X] E) (by simpa [ji] using z)))
lemma u0v(D:kA)(x:L):
  0<=TN D x/\TN D x<=Fb D x:=by
 unfold TN Fb
 split
 ·rename_i b
  obtain⟨j,hj,ix⟩:=Finset.mem_map.mp b
  have c:=(Finset.mem_filter.mp hj).2
  have a:x∈uxJ D:=
   Finset.mem_map.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩,ix⟩
  rw[if_pos a];decide
 ·split<;>decide
private lemma lnW(v:E)(x:L)(y z:K)(m:ℤ)(d:0 < m)
  (b:ext (v+ji (C y))≠0)(a:ord x (ext (v+ji (C y)))=-m):
  ext (v+ji (C z))≠0/\ord x (ext (v+ji (C z)))=-m:=by
 have c:ext (v+ji (C z))=ext (v+ji (C y))+ext (ji (C (z-y))):=by
  rw[map_sub,map_sub,map_sub,map_add,map_add];ring
 rw[c]
 by_cases h:ext (ji (C (z-y)))=0
 ·rw[h,add_zero];exact⟨b,a⟩
 obtain⟨n,o⟩:=uiJ x b h (by rw[a,uiZ];omega)
 exact⟨n,o.trans a⟩
private lemma hIj(x:L)(u:K)(ix:x=jK u)(a c w:K[X])
  (g:(X-C u)^2∣c)(h:w^2=(a*c).derivative):
  ext (ji w)=0\/1<=ord x (ext (ji w)):=by
 obtain⟨d,hd⟩:=g
 have b:w.eval u=0:=by
  have e:=congrArg (Polynomial.eval u) h
  rw[hd,eval_pow,show a*((X-C u)^2*d)=(X-C u)^2*(a*d) by ring,
   derivative_mul,derivative_pow] at e
  simpa using e
 by_cases f:w=0
 ·left;rw[f,map_zero,map_zero]
 right
 rw[ix,LD,<-eq_rootMultiplicity_map (jK).injective]
 have j:0<w.rootMultiplicity u:=(rootMultiplicity_pos f).mpr b
 omega
private lemma edT(x:L){p q r M k:FractionRing L[X]}
  (g:q≠0)(b:M≠0)(c:k≠0)
  (a:M^2*k=p^2+q*r)(s:ℤ)
  (d:p=0\/s<=2*ord x p)(rB:r=0\/s<=ord x q+ord x r):
  s-2*ord x M<=ord x k:=by
 have e:p^2=0\/s<=ord x (p^2):=by
  by_cases z:p=0
  ·exact Or.inl (by rw[z,zero_pow (by decide:(2:ℕ)≠0)])
  rw[tI x z]
  exact Or.inr (by simpa only[Nat.cast_ofNat] using d.resolve_left z)
 have f:q*r=0\/s<=ord x (q*r):=by
  by_cases z:r=0
  ·exact Or.inl (by rw[z,mul_zero])
  rw[sC x g z]
  exact Or.inr (rB.resolve_left z)
 have m:=uhn x (a ▸ mul_ne_zero (pow_ne_zero _ b) c) e f
 rw[min_self,<-a,sC x (pow_ne_zero _ b) c,tI x b] at m
 omega
lemma eiS{D:kA}(s:pX D)
  (p q r:K[X])(F:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (B:q^2=(D.gj 2*D.gj 1).derivative)(H:r^2=(D.gj 1*D.gj 0).derivative)
  (R T:E)(norm:(D.f1.map ji).eval (Ec s)/ji (D.gj 2)=
   (ji jF)^3*R^4+(ji jF)^4*T^4)
  (x:L)(y:K)(e m:ℤ)
  (W:ord x (ext (ji jF))=e)(m0:0<=m)
  (mq:m<=2*ord x (ext (ji q)))
  (c:0 < m->ext (Ec s+ji (C y))≠0 /\
   ord x (ext (Ec s+ji (C y)))=e-Fb D x-m)
  (b:TN D x=1)(g:ord x (ext (ji (D.gj 2)))=0\/0< m):
  m+1<=ord x (ext (PE p q r))-4*PA D x+
   2*Fb D x:=by
 have A:x∈ui8 D:=by
  by_contra h
  rw[TN,if_neg h] at b;omega
 obtain⟨j,hj,hx⟩:=Finset.mem_map.mp A
 have f:x=jK (BinaryIRSProfile.domain j):=hx.symm
 have n:D.k j=1:=(Finset.mem_filter.mp hj).2
 have N:Fb D x=1:=if_pos
  (Finset.mem_map.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩,f.symm⟩)
 have O:PA D x=0:=(upg D j x f).trans (if_neg (by omega))
 have w:ord x (ext (ji jF))=1:=ulo x ⟨j,f⟩
 have i:ext (ji jF)≠0:=uyd _ (fun h=>by
  have S:=UZ
  rw[h,natDegree_zero] at S;omega)
 have V:=(_root_.map_ne_zero ext).mpr (ukF s p q r p2 B H)
 let z:=C (D.y j)
 let P:=ext (ji (p+q*z))
 let J:=ext (ji (r+q*z^2))
 have d:(P=0\/m+1<=2*ord x P) /\
   (J=0\/m+1<=ord x (ext (ji q))+ord x J):=by
  by_cases v:0< m
  ·obtain⟨vn,vo⟩:=c v
   have Q:e=1:=W.symm.trans w
   rw[Q,N,sub_self,zero_sub] at vo
   obtain⟨vn',vo'⟩:=lnW (Ec s) x y (D.y j) m v vn vo
   obtain⟨o,t⟩:=eg0 s j n p q r p2 B H x f vn'
   rw[vo'] at o t
   dsimp only[P,J,z]
   exact⟨o.imp_right (by omega),t.imp_right (by omega)⟩
  ·have a:=g.resolve_right v
   have M:(D.gj 2).eval (BinaryIRSProfile.domain j)≠0:=by
    rw[f,LD,<-eq_rootMultiplicity_map (jK).injective] at a
    intro h
    have U:0<(D.gj 2).rootMultiplicity (BinaryIRSProfile.domain j):=
     (rootMultiplicity_pos D.GV).mpr h
    omega
   have l:=fl4.l8f s j n M R T norm
   obtain⟨pp,rr⟩:=urZ p q r z p2 B H
   have o:=hIj x _ f _ _ _ l pp
   have t:=hIj x _ f _ _ _ l rr
   dsimp only[P,J]
   exact⟨o.imp_right (by omega),t.imp_right (by omega)⟩
 have u:=edT x (uyd _ F) i V
  (uAGq p q r z) (m+1) d.1 d.2
 rw[O,N]
 omega
lemma eg8{D:kA}{s:pX D}{p q:K[X]}{R T:E}
  (A:CQ s p q R T)(M:q≠0)(r:K[X])
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (v:q^2=(D.gj 2*D.gj 1).derivative)(B:r^2=(D.gj 1*D.gj 0).derivative)
  (N:R≠0)(x:L)(b:TN D x=1)
  (a:ord x (ext (ji (D.gj 2)))=1)
  (k:ord x (ext (PE p q r))-4*PA D x= -2):
  0<=ord x (ext R):=by
 have u:x∈ui8 D:=by
  by_contra h
  rw[TN,if_neg h] at b;omega
 obtain⟨j,hj,hx⟩:=Finset.mem_map.mp u
 have d:x=jK (BinaryIRSProfile.domain j):=hx.symm
 have f:D.k j=1:=(Finset.mem_filter.mp hj).2
 have O:PA D x=0:=(upg D j x d).trans (if_neg (by omega))
 have e:ord x (ext (ji jF))=1:=ulo x ⟨j,d⟩
 have m:ext (ji jF)≠0:=uyd _ (fun h=>by
  have U:=UZ
  rw[h,natDegree_zero] at U;omega)
 have W:=(_root_.map_ne_zero ext).mpr (ukF s p q r p2 v B)
 let z:=C (D.y j)
 let P:=ext (ji (p+q*z))
 let V:=ext (Ec s+ji z)
 let Q:=ext (ji q)
 have q0:0<=ord x Q:=by unfold Q;rw[LD];positivity
 have g:=uyd _ M
 have t:Q*V=0\/1<=ord x (Q*V):=by
  by_cases zero:V=0
  ·left;rw[zero,mul_zero]
  right
  rw[sC x g zero]
  change 1<=ord x Q+ord x V
  by_contra! i
  obtain⟨hp,hr⟩:=eg0 s j f p q r p2 v B x d zero
  change P=0\/1<=2*ord x P+ord x V at hp
  change _=0\/1<=2*ord x (ext (ji (r+q*z^2)))+ord x V at hr
  have h:=edT x g m W (uAGq p q r z)
   1 (hp.imp_right (by intro w;change 1<=2*ord x P;omega))
   (hr.imp_right (by intro w;change 1<=ord x Q+ord x (ext (ji (r+q*z^2)));omega))
  clear*-h k O e
  omega
 have F:P=0\/1<=ord x P:=by
  by_cases zero:p+q*z=0
  ·left;unfold P;rw[zero,map_zero,map_zero]
  right
  have va:(D.gj 2).eval (BinaryIRSProfile.domain j)=0:=by
   rw[d,LD,<-eq_rootMultiplicity_map (jK).injective] at a
   exact(rootMultiplicity_pos D.GV).mp (by omega)
  have vc:(D.f1.eval z).eval (BinaryIRSProfile.domain j)=0:=by
   have H:(X-C (BinaryIRSProfile.domain j))^(2*D.k j-1)∣D.f1.eval z:=uqS j
   rw[f,show 2*(1:ℕ)-1=1 by decide,pow_one] at H
   exact dvd_iff_isRoot.mp H
  have c:(p+q*z).eval (BinaryIRSProfile.domain j)=0:=by
   have h:=congrArg (Polynomial.eval (BinaryIRSProfile.domain j))
    (urZ p q r z p2 v B).1
   rw[eval_pow,derivative_mul] at h
   simpa [eval_add,eval_mul,va,vc] using h
  have h:=(rootMultiplicity_pos zero).mpr c
  unfold P
  rw[d,LD,<-eq_rootMultiplicity_map (jK).injective]
  omega
 let γ:=ext (ji (C A.gamma))
 have l:γ≠0:=uyd _ (C_ne_zero.mpr A.gamma_ne)
 have S:ord x γ=0:=uiZ x _
 have n:=(_root_.map_ne_zero ext).mpr N
 have o:=uyd _ D.GV
 have J:Q*V+P=ext (ji jF)*ext (ji (D.gj 2))*(γ*ext R)^2:=by
  simpa only[Q,V,P,z,γ,map_add,map_mul,map_pow] using congrArg ext (A.cqS M (D.y j)).1
 have w:=uhn x (J.symm ▸ mul_ne_zero (mul_ne_zero m o) (pow_ne_zero 2 (mul_ne_zero l n))) t F
 rw[J,sC x (mul_ne_zero m o) (pow_ne_zero 2 (mul_ne_zero l n)),sC x m o,
  tI x (mul_ne_zero l n),sC x l n] at w
 clear*-w a S e
 omega
