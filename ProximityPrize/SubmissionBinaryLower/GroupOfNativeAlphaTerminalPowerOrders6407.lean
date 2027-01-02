import ProximityPrize.SubmissionBinaryLower.GroupOfNativeAlphaTerminalCoreOrders6407
import Mathlib.Data.Nat.Find
set_option Elab.async false
set_option linter.all false
section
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
private lemma nz(p:K[X])(a:p≠0):ji p≠0:=
 fun z=>a ((IsFractionRing.injective K[X] E) (by simpa [ji] using z))
private lemma Mn:jF≠0:=fun z=>by
 have h:=UZ
 rw[z,natDegree_zero] at h
 omega
private lemma u41(x:L)(γ:K)(γn:γ≠0)(d source a:K[X])
  (k:source.Separable)(r:a≠0)
  (l:jF*d^4=(C γ)^4*source+a^4)(b:ord x (ext (ji jF))=1):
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
 have h:=congrArg (fun p:K[X]=>(p.map jK).eval x) l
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
 ·have m:n≠0:=fun e=>pow_ne_zero 4 z (by rw[e,mul_zero,zero_add] at h;exact h.symm)
  rw[rootMultiplicity_eq_zero m,rootMultiplicity_eq_zero z,Nat.cast_zero,if_neg (by decide)]
lemma hBW{D:kA}(s:pX D)(y:K):
  let v:=Ec s+ji (C y)
  (D.f1.map ji).eval (Ec s)=ji (D.gj 2)*v^4+
   ji (D.gj 1)*v^2+ji (D.f1.eval (C y)):=by
 rw[(unF s).1,uuk]
 simp only[quartic,eval_add,eval_mul,eval_pow,eval_X,eval_C,map_add,map_mul,map_pow]
 exact(u5G _ _ _ _ _).symm
lemma ft7{D:kA}{s:pX D}
  {p q:K[X]}{R T:E}(A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
  (p0:s.P0≠0)(bn:D.gj 1≠0)(qn:q≠0)(r:K[X])
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative)(r2:r^2=(D.gj 1*D.gj 0).derivative)
  (Rn:R≠0)(Tn:T≠0)(data:A.OR B r)
  (norm:(D.f1.map ji).eval (Ec s)/ji (D.gj 2)=
   (ji jF)^3*R^4+(ji jF)^4*T^4)
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<537681)
  (cap: ∀ i,D.k i<=3)
  (S: ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)(x:L):
  ∃ (y:K)(e m:ℤ),
   let a:=ord x (ext (ji (D.gj 2)))
   let h:=ord x (ext (ji (D.gj 1)))-e
   let o:=ord x (ext A.lU.next)
   let g:=ord x (ext (ji A.G))
   let wr:=ord x (ext (ji (A.tA B)))
   let z:=ord x (ext (ji (Kr (C A.eta) B.num B.den)))
   let wa:=ord x (ext (ji A.Y))
   let i:=Fb D x
   let θ:=ord x (ext (ji q))
   let ρ:=ord x (ext R)
   let k:=ord x (ext (PE p q r))
   let wt:= -ord x (ext (Uy s q r))
   let w:=max (a+3*i) (max (4*m+4*i-e) (2*m+a+2*i-h))
   let V:=ext (Ec s+ji (C y))
   let cY:=ext (ji (D.f1.eval (C y)))
   ((e=0/\i=0)\/(e=1/\i=0)\/(e=1/\i=1)) /\
   ord x (ext (ji jF))=e /\
   0<=a/\-i<=h/\-i<=o/\a+h=2*o+wa/\θ=o+2*g /\
   0<=m/\m+4*PA D x<=2*θ/\2*((m+1)/2)-2*i+4*PA D x<=k /\
   wt<=max 0 (2*m-θ)+2*i /\
   (V=0\/e-i-m<=ord x V)/\(0< m->V≠0/\ord x V=e-i-m) /\
   (cY=0\/3*(e-i)<=ord x cY) /\
   (z=0\/z=1)/\(wa=0\/wa=1)/\o=2*ord x (ext B.next)+z /\
   ((m+1)/2>θ-m→θ-m-i-a=2*ρ) /\
   min ((m+1)/2) (θ-m)-i<=a+2*ρ /\
   g-i-ρ-(max 0 (θ-(m+1)/2-h-i)+1)/2<=ord x (ext A.P) /\
   (-w<=ord x (ext R^4+ext (ji jF)*ext T^4)) /\
   (-(w+1)<=4*ord x (ext T)) /\
   (e=1->wa=(if 0< g then 1 else 0)/\z=(if 0< wr then 1 else 0)):=by
 let a:=ext (ji (D.gj 2))
 let b:=ext (ji (D.gj 1))
 let j:=ext (ji q)
 let M:=ext (ji jF)
 let H:=ext ((D.f1.map ji).eval (Ec s))
 let g:=ext (ji A.G)
 let U:=ext (ji (A.tA B))
 let yf:=ext (ji A.Y)
 let F:=ext (ji (Kr (C A.eta) B.num B.den))
 let d:=ext A.lU.next
 let n:=ext B.next
 let α:=ord x a
 let i:=Fb D x
 let c:=PA D x
 let γ:=ext (ji (C A.gamma))
 let l:=ext R
 let u:=ext T
 let W:=l^4+M*u^4
 let zd:=ext (ji B.den)
 have aN:a≠0:=(_root_.map_ne_zero ext).mpr (nz _ D.GV)
 have bN:b≠0:=(_root_.map_ne_zero ext).mpr (nz _ bn)
 have MN:M≠0:=(_root_.map_ne_zero ext).mpr (nz _ Mn)
 have N:j≠0:=(_root_.map_ne_zero ext).mpr (nz _ qn)
 have fN:d≠0:=(_root_.map_ne_zero ext).mpr A.lU.next_ne
 have O:n≠0:=(_root_.map_ne_zero ext).mpr B.next_ne
 have γN:γ≠0:=(_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr A.gamma_ne))
 have γ0:ord x γ=0:=uiZ x _
 have wo:l≠0:=(_root_.map_ne_zero ext).mpr Rn
 have wy:u≠0:=(_root_.map_ne_zero ext).mpr Tn
 have wB:zd≠0:=(_root_.map_ne_zero ext).mpr (nz _ B.abU)
 have wc:=(A.uln B bn width).1
 have wb:U≠0:=(_root_.map_ne_zero ext).mpr (nz _ wc)
 have Qn:ext A.Q≠0:=(_root_.map_ne_zero ext).mpr (A.cL9 bn width).1
 have yp:A.Y.Separable:=uic A.lU.coprime
 have wn:(Kr (C A.eta) B.num B.den).Separable:=uic B.coprime
 have yn:yf≠0:=(_root_.map_ne_zero ext).mpr (nz _ yp.ne_zero)
 have wA:F≠0:=(_root_.map_ne_zero ext).mpr (nz _ wn.ne_zero)
 have qR:j=d*g^2:=by
  have h:ji q=A.lU.next*(ji A.G)^2:=A.lU.wronskian
  simpa only[j,d,g,map_mul,map_pow] using congrArg ext h
 have gn:g≠0:=fun z=>N (by rw[qR,z,zero_pow (by decide:(2:ℕ)≠0),mul_zero])
 have wf:=congrArg (ord x) qR
 rw[sC x fN (pow_ne_zero _ gn),tI x gn] at wf
 change ord x j=ord x d+2*ord x g at wf
 have wm:ext A.Q=n*U^2:=by
  have h:A.Q=B.next*(ji (A.tA B))^2:=B.wronskian
  simpa only[n,U,map_mul,map_pow] using congrArg ext h
 have J:=congrArg (ord x) wm
 rw[sC x O (pow_ne_zero _ wb),tI x wb] at J
 change ord x (ext A.Q)=ord x n+2*ord x U at J
 have wl:d=n^2*F:=by
  have h:=B.factor
  simpa only[d,n,F,map_mul,map_pow] using congrArg ext h
 have t:=congrArg (ord x) wl
 rw[sC x (pow_ne_zero _ O) wA,tI x O] at t
 change ord x d=2*ord x n+ord x F at t
 have ab:a*b=M*(d^2*yf):=by
  have aa:ji (D.gj 2)*ji (D.gj 1)=ji jF*St D:=by
   unfold St
   rw[mul_comm (ji jF),div_mul_cancel₀ _ (nz _ Mn),map_mul]
  rw[A.lU.factor] at aa
  have h:ji (D.gj 2)*ji (D.gj 1)=ji jF*(A.lU.next^2*ji A.Y):=aa
  simpa only[a,b,M,d,yf,map_mul,map_pow] using congrArg ext h
 have wg:=congrArg (ord x) ab
 rw[sC x aN bN,sC x MN (mul_ne_zero (pow_ne_zero _ fN) yn),
  sC x (pow_ne_zero _ fN) yn,tI x fN] at wg
 change ord x a+ord x b=ord x M+(2*ord x d+ord x yf) at wg
 have md:rationalDerivative M=ext (ji (C (jF.coeff 1))):=by
  dsimp only[M]
  rw[uh8,ufU,ue4.1]
 have Md:rationalDerivative M≠0:=md.symm ▸
  (_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr ue4.2.1))
 have wx:ord x (rationalDerivative M)=0:=by rw[md,uiZ]
 have wk:H/a=M^3*l^4+M^4*u^4:=by
  simpa only[H,a,M,l,u,map_div₀,map_add,map_mul,map_pow] using congrArg ext norm
 have z0 (p:K[X]):0<=ord x (ext (ji p)):=by rw[LD];positivity
 have wp:0<=ord x a:=z0 _
 have bo (P:K[X])(sep:P.Separable):
   ord x (ext (ji P))=0\/ord x (ext (ji P))=1:=by
  rw[LD]
  have h:=rootMultiplicity_le_one_of_separable (sep.map (f:=jK)) x
  omega
 obtain⟨y,e,m,site,me,bh,m0,mθ,kC,uC,vO,pO,positive,aD,bD,cO⟩:=
  hBV s p0 bn p q r qn p2 q2 r2 cap S x
 let V:=ext (Ec s+ji (C y))
 let P:=ext (ji (p+q*C y))
 let cY:=ext (ji (D.f1.eval (C y)))
 let h:=ord x b-e
 let ww:=max (α+3*i) (max (4*m+4*i-e) (2*m+α+2*i-h))
 have wj:H=a*V^4+b*V^2+cY:=by
  simpa only[H,a,V,b,cY,map_add,map_mul,map_pow] using congrArg ext (hBW s y)
 obtain⟨Wn,Wl,To⟩:=edA (a:=a) (b:=b) (c:=cY) (V:=V) (H:=H)
  (M:=M) (R:=l) (T:=u) x aN bN MN wy Md wx wk wj e i m me vO cO
 obtain⟨l₀,b₀,_⟩:=A.cqS qn y
 have ws:j*V+P=M*a*(γ*l)^2:=by
  simpa only[j,V,P,M,a,γ,l,map_add,map_mul,map_pow] using congrArg ext l₀
 have wu:P=0\/(m+1)/2+(e-i)<=ord x P:=by simpa only[add_sub_assoc] using pO
 have we:=fm2 (a:=a) (p:=P) (q:=j) (v:=V) (M:=M) (gamma:=γ) (R:=l)
  x aN N MN γN wo γ0 ws e i m me m0 (z0 q) vO wu positive
 have sh:i<=e:=by
  change (e=0/\i=0)\/(e=1/\i=0)\/(e=1/\i=1) at site
  rcases site with h|h|h
  ·rw[h.1,h.2]<;>decide
  ·rw[h.1,h.2]<;>decide
  ·rw[h.1,h.2]<;>decide
 have bd:Hj (b*V)=Hj (b*P/j)+γ*M*l/g*ext A.P:=by
  have e:=congrArg ext b₀
  simp only[map_mul,map_add,map_div₀,<-uts] at e
  rw[mul_div_assoc b P j]
  simpa only[b,V,P,j,γ,M,l,g,map_add,map_mul,map_div₀] using e
 have wv (Pn:A.P≠0):=
  edz x bN N MN gn γN wo ((_root_.map_ne_zero ext).mpr Pn) γ0 bd e i m me
   wu bD
 have factor:α+h=2*ord x d+ord x yf:=by
  rw[me] at wg
  unfold α h
  linarith only[wg]
 change 2*((m+1)/2)-2*i+4*PA D x<=ord x (ext (PE p q r)) at kC
 have Pn:A.P≠0:=by
  intro z
  have wq:=A.aIC B
  rw[z] at wq
  exact mul_ne_zero B.next_ne (pow_ne_zero 2 (nz _ data.a2g)) wq.symm
 have wz:=(A.u15 bn x).1
 refine⟨y,e,m,site,me,wp,bh,wz,factor,wf,m0,mθ,kC,uC,vO,positive,cO,
  bo _ wn,bo _ yp,t,we.2,we.1,wv Pn,Wl,To,?_⟩
 intro en
 have wd:ord x M=1:=me.trans en
 have wh:jF*A.lU.den^4=(C A.gamma)^4*A.Y+A.G^4:=A.lU.amW
 have wi:jF*B.den^4=(C A.gamma)^4*Kr (C A.eta) B.num B.den+(A.tA B)^4:=B.amW
 exact⟨u41 x A.gamma A.gamma_ne A.lU.den A.Y A.G yp
  (fun z=>gn (by dsimp only[g];rw[z,map_zero,map_zero])) wh wd,
  u41 x A.gamma A.gamma_ne B.den _ _ wn wc wi wd⟩
end
section
open Polynomial ubl lY Hv
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators
set_option maxHeartbeats 500000
set_option maxRecDepth 5200
lemma cNf{F:Type*} [Field F] [CharP F 2]
  (a b:F[X])(f:a≠0)(g:b≠0)(h:(a*b).derivative≠0)(S:Finset F):
  (∑ x∈S,((a.rootMultiplicity x:ℤ)-(a.rootMultiplicity x:ℤ)%2))<=(a*b).derivative.natDegree:=by
 have c (x:F)(_:x∈S):
   ((a.rootMultiplicity x:ℤ)-(a.rootMultiplicity x:ℤ)%2)<=
    ((a*b).derivative.rootMultiplicity x:ℤ):=by
  have d:=(eiA x (a*b) (mul_ne_zero f g) h).1
  rw[rootMultiplicity_mul (mul_ne_zero f g)] at d
  push_cast at d
  omega
 have d:=uj9 (a*b).derivative S
 have e:(∑ x∈S,((a*b).derivative.rootMultiplicity x:ℤ))<=(a*b).derivative.natDegree:=by exact_mod_cast d
 exact(Finset.sum_le_sum c).trans e
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
attribute [local irreducible] jF
namespace CQ
variable {D:kA}{s:pX D}{p q:K[X]}{R T:E}
end CQ
end
end ProximityPrize.SubmissionBinaryLower.ubQ
end
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.CQ
open Polynomial ubl lY Fl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical
set_option maxHeartbeats 500000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
variable {D:kA}{s:pX D}{p q:K[X]}{R T:E}
lemma u8l(A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q):
  IsCoprime (A.tA B) B.den:=by
 obtain⟨u,v,h⟩:=B.coprime
 let a:=C A.gamma⁻¹
 have b:a*C A.gamma=1:=by
  unfold a
  rw[<-C_mul,inv_mul_cancel₀ A.gamma_ne,map_one]
 refine⟨u*a,v-u*a*A.nu,?_⟩
 unfold tA aDT
 calc
  _=u*(a*C A.gamma)*B.num+v*B.den:=by ring
  _=_:=by rw[b,mul_one,h]
lemma hR3(A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
  (r:D.gj 1≠0)(width:D.W_F+1-5*wY+2*(D.n0+D.n1)<537681):
  ∃ j:ℕ,∃ a e:K[X],j<=19/\a≠0/\e≠0/\IsCoprime a e /\
   A.tA B=a^(2^j)/\B.den=e^(2^j)/\(a*e).derivative≠0:=by
 obtain⟨gn,gd⟩:=A.uln B r width
 let b (j:ℕ):Prop:= ∃ a e:K[X],A.tA B=a^(2^j)/\B.den=e^(2^j)
 have d:b 0:=⟨A.tA B,B.den,by simp⟩
 have c (j:ℕ)(h:b j):j<=19:=by
  obtain⟨a,e,h₁,h₂⟩:=h
  have m:=gd
  rw[h₁,h₂,natDegree_pow a (2^j),natDegree_pow e (2^j)] at m
  have g:=Nat.dvd_sub (dvd_mul_right (2^j) a.natDegree) (dvd_mul_right (2^j) e.natDegree)
  rw[show (2:ℕ)^j*a.natDegree-(2:ℕ)^j*e.natDegree=524288 by omega] at g
  have w:(2:ℕ)^j<=2^19:=Nat.le_of_dvd (by decide:0<524288) g
  by_contra! k
  exact(not_le_of_gt (pow_lt_pow_right₀ (by decide:(1:ℕ)<2) k)) w
 let j:=Nat.findGreatest b 19
 have v:j<=19:=Nat.findGreatest_le _
 obtain⟨a,e,h₁,h₂⟩:b j:=Nat.findGreatest_spec (by decide:0<=19) d
 have l:0<(2:ℕ)^j:=by positivity
 have o:a≠0:=fun z=>gn (by rw[h₁,z,zero_pow (Nat.ne_of_gt l)])
 have u:e≠0:=fun z=>B.abU (by rw[h₂,z,zero_pow (Nat.ne_of_gt l)])
 have n:a∣A.tA B:=by rw[h₁];simpa only[pow_one] using pow_dvd_pow a l
 have t:e∣B.den:=by rw[h₂];simpa only[pow_one] using pow_dvd_pow e l
 have f:=((A.u8l B).of_isCoprime_of_dvd_left n).of_isCoprime_of_dvd_right t
 refine⟨j,a,e,v,o,u,f,h₁,h₂,?_⟩
 intro z
 obtain⟨az,ez⟩:=(hIx f).mp z
 obtain⟨a',aR⟩:=(uiP _).mp az
 obtain⟨e',eR⟩:=(uiP _).mp ez
 have next:b (j+1):=by
  refine⟨a',e',?_,?_⟩
  ·rw[h₁,aR,<-pow_mul,pow_succ,Nat.mul_comm 2]
  ·rw[h₂,eR,<-pow_mul,pow_succ,Nat.mul_comm 2]
 have h:=Nat.le_findGreatest (c _ next) next
 change j+1<=j at h
 omega
end ProximityPrize.SubmissionBinaryLower.ubQ.CQ
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubl lY Fl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 580000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
noncomputable def uf0 (j:ℕ)(a:K[X])(x:L):ℤ:=
 ((2^j:ℕ):ℤ)*(((a.map jK).rootMultiplicity x:ℤ)-((a.map jK).rootMultiplicity x:ℤ)%2)
private lemma lKK(a:K[X])(c:a≠0)(j:ℕ)(x:L):
  ord x (ext (ji (a^(2^j))))=((2^j:ℕ):ℤ)*(ord x (ext (ji a))):=by
 have b:ext (ji a)≠0:=(_root_.map_ne_zero ext).mpr
  ((_root_.map_ne_zero_iff ji (IsFractionRing.injective K[X] E)).mpr c)
 rw[map_pow,map_pow,tI x b]
lemma uk9(j:ℕ)(a:K[X])(m:a≠0)(x:L):
  let H:=((2^j:ℕ):ℤ)
  let g:=ord x (ext (ji (a^(2^j))))
  let c:=uf0 j a x
  0<=g/\g%H=0/\c=H*(g/H-(g/H)%2) /\
   0<=c/\g-H<=c/\(g<=0\/H<=g)/\(g<=H\/2*H<=g):=by
 let H:ℤ:=((2^j:ℕ):ℤ)
 let n:ℤ:=(a.map jK).rootMultiplicity x
 have l:0<=n:=by positivity
 have d:0< H:=by positivity
 have g:ord x (ext (ji (a^(2^j))))=H*n:=by
  rw[lKK a m,LD]
 change 0<=ord x (ext (ji (a^(2^j)))) /\
  ord x (ext (ji (a^(2^j))))%H=0 /\
  uf0 j a x=H*(ord x (ext (ji (a^(2^j))))/H-
   (ord x (ext (ji (a^(2^j))))/H)%2)/\_
 rw[g]
 have f:H*n/H=n:=Int.mul_ediv_cancel_left _ (ne_of_gt d)
 have k:(H*n)%H=0:=by rw[Int.mul_emod_right]
 have o:0<=n-n%2:=by omega
 have p:n-1<=n-n%2:=by omega
 refine⟨mul_nonneg d.le l,k,?_,mul_nonneg d.le o,?_,?_,?_⟩
 ·rw[f]
  rfl
 ·have b:=mul_le_mul_of_nonneg_left p d.le
  change H*n-H<=H*(n-n%2)
  linarith only[b]
 ·rcases eq_or_lt_of_le l with e|e
  ·left
   rw[<-e,mul_zero]
  ·right
   have h:1<=n:=by omega
   simpa only[mul_one] using mul_le_mul_of_nonneg_left h d.le
 ·by_cases h:n<=1
  ·left
   simpa only[mul_one] using mul_le_mul_of_nonneg_left h d.le
  ·right
   have e:2<=n:=by omega
   simpa only[mul_comm H (2:ℤ)] using mul_le_mul_of_nonneg_left e d.le
lemma mLt(j:ℕ)(a:4<=j)(c z:ℤ)
  (p:c=((2^(j-4):ℕ):ℤ)*z):
  16*c<=5*((2^j:ℕ):ℤ)\/6*((2^j:ℕ):ℤ)<=16*c:=by
 have e:(2:ℕ)^j=16*2^(j-4):=by
  rw[<-show (2:ℕ)^4=16 by decide,<-pow_add,Nat.add_sub_of_le a]
 have w:((2^j:ℕ):ℤ)=16*((2^(j-4):ℕ):ℤ):=by exact_mod_cast e
 have b:0<=16*((2^(j-4):ℕ):ℤ):=by positivity
 by_cases h:z<=5
 ·left
  rw[p,w]
  calc
   _=(16*((2^(j-4):ℕ):ℤ))*z:=by ring
   _<=(16*((2^(j-4):ℕ):ℤ))*5:=mul_le_mul_of_nonneg_left h b
   _=_:=by ring
 ·right
  rw[p,w]
  calc
   _=(16*((2^(j-4):ℕ):ℤ))*6:=by ring
   _<=(16*((2^(j-4):ℕ):ℤ))*z:=mul_le_mul_of_nonneg_left (by omega) b
   _=_:=by ring
