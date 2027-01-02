import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalOrderOne6407
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ujA ubl lY Fl Hv b9Q
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 190000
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
lemma CQ.OR.icd{D:kA}{s:pX D}
  {p q:K[X]}{R T:E}(A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
  {r:K[X]}(data:A.OR B r)
  (bn:D.gj 1≠0)(qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative)(r2:r^2=(D.gj 1*D.gj 0).derivative)
  (j:I)(we:D.k j=1)(x:L)(ix:x=jK (BinaryIRSProfile.domain j)):
  -2<=ord x (ext data.S):=by
 let a:=ext (ji (D.gj 2))
 let b:=ext (ji (D.gj 1))
 let m:=ext (ji q)
 let M:=ext (ji jF)
 let H:=ext ((D.f1.map ji).eval (Ec s))
 let g:=ext (ji A.G)
 let wi:=ext (ji (A.tA B))
 let yf:=ext (ji A.Y)
 let e:=ext (ji (Kr (C A.eta) B.num B.den))
 let d:=ext A.lU.next
 let n:=ext B.next
 let α:=ord x a
 let i:=Fb D x
 let c:=PA D x
 let γ:=ext (ji (C A.gamma))
 let zd:=ext (ji B.den)
 let U:=ext data.direction
 let wd:=ext (PE p q r)
 have aN:a≠0:=(_root_.map_ne_zero ext).mpr (nz _ D.GV)
 have bN:b≠0:=(_root_.map_ne_zero ext).mpr (nz _ bn)
 have MN:M≠0:=(_root_.map_ne_zero ext).mpr (nz _ Mn)
 have t:m≠0:=(_root_.map_ne_zero ext).mpr (nz _ qn)
 have γN:γ≠0:=(_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr A.gamma_ne))
 have γ0:ord x γ=0:=uiZ x _
 have Un:U≠0:=(_root_.map_ne_zero ext).mpr data.direction_ne
 have dn:wd≠0:=(_root_.map_ne_zero ext).mpr data.bis
 have wf:(Kr (C A.eta) B.num B.den).Separable:=uic B.coprime
 have F:e≠0:=(_root_.map_ne_zero ext).mpr (nz _ wf.ne_zero)
 have z1:ord x e<=1:=by
  change ord x (ext (ji (Kr _ _ _)))<=1
  rw[LD]
  exact_mod_cast rootMultiplicity_le_one_of_separable (wf.map (f:=jK)) x
 let g:=ext (ji A.G)
 let yf:=ext (ji A.Y)
 let d:=ext A.lU.next
 let n:=ext B.next
 have fN:d≠0:=(_root_.map_ne_zero ext).mpr A.lU.next_ne
 have v:n≠0:=(_root_.map_ne_zero ext).mpr B.next_ne
 have yp:A.Y.Separable:=uic A.lU.coprime
 have yn:yf≠0:=(_root_.map_ne_zero ext).mpr (nz _ yp.ne_zero)
 have qR:m=d*g^2:=by
  have h:ji q=A.lU.next*(ji A.G)^2:=A.lU.wronskian
  simpa only[m,d,g,map_mul,map_pow] using congrArg ext h
 have gn:g≠0:=fun z=>t (by rw[qR,z,zero_pow (by decide:(2:ℕ)≠0),mul_zero])
 have N:=congrArg (ord x) qR
 rw[sC x fN (pow_ne_zero _ gn),tI x gn] at N
 change ord x m=ord x d+2*ord x g at N
 have wb:d=n^2*e:=by
  have h:=B.factor
  simpa only[d,n,e,map_mul,map_pow] using congrArg ext h
 have l:=congrArg (ord x) wb
 rw[sC x (pow_ne_zero _ v) F,tI x v] at l
 change ord x d=2*ord x n+ord x e at l
 have ab:a*b=M*(d^2*yf):=by
  have aa:ji (D.gj 2)*ji (D.gj 1)=ji jF*St D:=by
   unfold St
   rw[mul_comm (ji jF),div_mul_cancel₀ _ (nz _ Mn),map_mul]
  rw[A.lU.factor] at aa
  have h:ji (D.gj 2)*ji (D.gj 1)=ji jF*(A.lU.next^2*ji A.Y):=aa
  simpa only[a,b,M,d,yf,map_mul,map_pow] using congrArg ext h
 have W:=congrArg (ord x) ab
 rw[sC x aN bN,sC x MN (mul_ne_zero (pow_ne_zero _ fN) yn),
  sC x (pow_ne_zero _ fN) yn,tI x fN] at W
 change ord x a+ord x b=ord x M+(2*ord x d+ord x yf) at W
 have O:H=γ^4*a*M^3*e*U^4:=by
  simpa only[H,γ,a,M,e,U,map_mul,map_pow] using congrArg ext data.slope_eq
 let y:=D.y j
 let V:=ext (Ec s+ji (C y))
 let P:=ext (ji (p+q*C y))
 let J:=ext (ji (r+q*(C y)^2))
 let cY:=ext (ji (D.f1.eval (C y)))
 have wa:H=a*V^4+b*V^2+cY:=by
  simpa only[H,a,V,b,cY,map_add,map_mul,map_pow] using congrArg ext (u8r s y)
 have hn:H≠0:=O.symm ▸ mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
  (pow_ne_zero 4 γN) aN) (pow_ne_zero 3 MN)) F) (pow_ne_zero 4 Un)
 have me:ord x M=1:=ulo x ⟨j,ix⟩
 have w:=congrArg (ord x) O
 rw[sC x (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 4 γN) aN)
  (pow_ne_zero 3 MN)) F) (pow_ne_zero 4 Un),
  sC x (mul_ne_zero (mul_ne_zero (pow_ne_zero 4 γN) aN) (pow_ne_zero 3 MN)) F,
  sC x (mul_ne_zero (pow_ne_zero 4 γN) aN) (pow_ne_zero 3 MN),
  sC x (pow_ne_zero 4 γN) aN,tI x γN,tI x MN,tI x Un,γ0,me] at w
 norm_num at w
 have wc:ord x H=ord x a+3+ord x e+4*ord x U:=by linarith only[w]
 rw[me] at W
 have o0: -1<=ord x d:=by
  have h:=(A.u15 bn x).1
  have lo:Fb D x<=1:=by unfold Fb;split<;>decide
  change -Fb D x<=ord x d at h
  linarith only[h,lo]
 have o (u:K[X]):0<=ord x (ext (ji u)):=by rw[LD];positivity
 have y1:ord x yf<=1:=by
  change ord x (ext (ji A.Y))<=1
  rw[LD]
  exact_mod_cast rootMultiplicity_le_one_of_separable (yp.map (f:=jK)) x
 have c1:cY=0\/1<=ord x cY:=by
  by_cases z:D.f1.eval (C y)=0
  ·left
   simp only[cY,z,map_zero]
  ·right
   have h:=(le_rootMultiplicity_iff z).mpr (uqS j)
   change 2*D.k j-1<=(D.f1.eval (C y)).rootMultiplicity (BinaryIRSProfile.domain j) at h
   rw[we] at h
   unfold cY
   rw[ix,LD,<-eq_rootMultiplicity_map (jK).injective]
   norm_num at h
   exact_mod_cast h
 obtain⟨pd,qd,rd⟩:=hSm p q r (C y) p2 q2 r2
 change rationalDerivative (a*cY)=P^2 at pd
 change rationalDerivative (a*b)=m^2 at qd
 change rationalDerivative (b*cY)=J^2 at rd
 have wg:M^2*wd=P^2+m*J:=uAGq p q r (C y)
 have wh:=mKp x aN bN t MN dn hn wa wg me
  (o _) (o _) c1 pd qd rd
  (mnc s 2 1 q q2 (C y) x)
  (eg0 s j we p q r p2 q2 r2 x ix)
  (ord x d) (ord x g) (ord x yf) (ord x e) (ord x n)
  o0 (o _) (o _) y1 z1 l (by linarith only[W]) N wc
 change -2<=ord x (ext ((PE p q r)*data.direction))
 rwa [map_mul,sC x dn Un]
lemma CQ.OR.ibw{D:kA}{s:pX D}
  {p q:K[X]}{R T:E}(A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
  {r:K[X]}(data:A.OR B r)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (O:q^2=(D.gj 2*D.gj 1).derivative)(P:r^2=(D.gj 1*D.gj 0).derivative)
  (j:I)(g:D.k j=3)
  (d:D.f0.map (evalRingHom (BinaryIRSProfile.domain j))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain j))≠0)
  (x:L)(ix:x=jK (BinaryIRSProfile.domain j)):
  4<=ord x (ext data.S):=by
 let m:=Kr (C A.eta) B.num B.den
 let gamma:=ext (ji (C A.gamma))
 let a:=ext (ji (D.gj 2))
 let M:=ext (ji jF)
 let b:=ext (ji m)
 let S:=ext data.S
 have c:gamma≠0:=(_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr A.gamma_ne))
 have o:a≠0:=(_root_.map_ne_zero ext).mpr (nz _ D.GV)
 have n:M≠0:=(_root_.map_ne_zero ext).mpr (nz _ Mn)
 have w:b≠0:=(_root_.map_ne_zero ext).mpr (nz _ (uic B.coprime).ne_zero)
 have u:S≠0:=(_root_.map_ne_zero ext).mpr data.aL9
 have N:ord x M=1:=ulo x ⟨j,ix⟩
 have y:ord x a=1:=by
  unfold a
  rw[ix,LD,<-eq_rootMultiplicity_map (jK).injective]
  exact_mod_cast (u2c j g d).2.2.2
 have H:ord x gamma=0:=uiZ x _
 have U:ord x b<=1:=by
  unfold b
  rw[LD]
  exact_mod_cast rootMultiplicity_le_one_of_separable ((uic B.coprime).map (f:=jK)) x
 have t:ext (ji D.ResY)=gamma^4*M^11*a*b*S^4:=by
  simpa only[gamma,a,M,b,m,S,map_mul,map_pow] using congrArg ext (data.resultant p2 O P)
 have v:=congrArg (ord x) t
 rw[sC x (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 4 c) (pow_ne_zero 11 n)) o) w)
   (pow_ne_zero 4 u),
  sC x (mul_ne_zero (mul_ne_zero (pow_ne_zero 4 c) (pow_ne_zero 11 n)) o) w,
  sC x (mul_ne_zero (pow_ne_zero 4 c) (pow_ne_zero 11 n)) o,
  sC x (pow_ne_zero 4 c) (pow_ne_zero 11 n),tI x c,tI x n,
  tI x u,N,y,H] at v
 change ord x (ext (ji D.ResY))=0+11+1+ord x b+4*ord x S at v
 simp only[zero_add,show (11:ℤ)+1=12 by decide] at v
 have J:29<=ord x (ext (ji D.ResY)):=by
  have h:=(le_rootMultiplicity_iff D.aQX).mpr (D.fuQ j)
  rw[g] at h
  rw[ix,LD,<-eq_rootMultiplicity_map (jK).injective]
  exact_mod_cast h
 change 4<=ord x S
 have l (sv z rv:ℤ)(e:rv=12+z+4*sv)(lower:29<=rv)(hi:z<=1):4<=sv:=by
  omega
 exact l _ _ _ v J U
