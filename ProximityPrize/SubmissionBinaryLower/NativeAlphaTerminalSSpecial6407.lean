import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalOrderOne6407
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ujA ubl ubY ucB ucP uACv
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
attribute [local irreducible] LY
private theorem nz (p:K[X]) (pn:p≠0):KT p≠0:=
 fun z=>pn ((IsFractionRing.injective K[X] E) (by simpa [KT] using z))
private theorem Mn:LY≠0:=fun z=>by
 have h:=udu
 rw[z,natDegree_zero] at h
 omega
private theorem u8r {D:Mt} (s:Ra D) (y:K):
  let v:=iV s+KT (C y)
  (D.f1.map KT).eval (iV s)=KT (D.gj 2)*v^4+
   KT (D.gj 1)*v^2+KT (D.f1.eval (C y)):=by
 rw[(unF s).1,uuk]
 simp only[Uu,eval_add,eval_mul,eval_pow,eval_X,eval_C,map_add,map_mul,map_pow]
 exact (u5G _ _ _ _ _).symm
theorem Ym.AFC.order_one_S_order {D:Mt} {s:Ra D}
  {p q:K[X]} {R T:E} (A:Ym s p q R T)
  (B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q)
  {r:K[X]} (data:A.AFC B r)
  (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (j:I) (one:D.k j=1) (x:L) (ix:x=jK (BinaryIRSProfile.domain j)):
  -2<=ord x (ext data.S):=by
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
 let zd:=ext (KT B.den)
 let U:=ext data.direction
 let det:=ext (udG p q r)
 have aN:a≠0:=(_root_.map_ne_zero ext).mpr (nz _ D.ucc)
 have bN:b≠0:=(_root_.map_ne_zero ext).mpr (nz _ bn)
 have MN:M≠0:=(_root_.map_ne_zero ext).mpr (nz _ Mn)
 have CXD:AL8≠0:=(_root_.map_ne_zero ext).mpr (nz _ qn)
 have γN:γ≠0:=(_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr A.AoP))
 have γ0:ord x γ=0:=uiZ x _
 have Un:U≠0:=(_root_.map_ne_zero ext).mpr data.BDp
 have dn:det≠0:=(_root_.map_ne_zero ext).mpr data.CHH
 have y1p:(ACN (C A.eta) B.num B.den).Separable:=uic B.coprime
 have y1n:ARw≠0:=(_root_.map_ne_zero ext).mpr (nz _ y1p.ne_zero)
 have z1:ord x ARw<=1:=by
  change ord x (ext (KT (ACN _ _ _)))<=1
  rw[ucj]
  exact_mod_cast rootMultiplicity_le_one_of_separable (y1p.map (f:=jK)) x
 let g:=ext (KT A.G)
 let yf:=ext (KT A.Y)
 let f₁:=ext A.Ow.next
 let f₂:=ext B.next
 have fN:f₁≠0:=(_root_.map_ne_zero ext).mpr A.Ow.next_ne
 have DQO:f₂≠0:=(_root_.map_ne_zero ext).mpr B.next_ne
 have yp:A.Y.Separable:=uic A.Ow.coprime
 have yn:yf≠0:=(_root_.map_ne_zero ext).mpr (nz _ yp.ne_zero)
 have qR:AL8=f₁*g^2:=by
  have h:KT q=A.Ow.next*(KT A.G)^2:=A.Ow.tX
  simpa only [AL8,f₁,g,map_mul,map_pow] using congrArg ext h
 have gn:g≠0:=fun z=>CXD (by rw[qR,z,zero_pow (by decide:(2:ℕ)≠0),mul_zero])
 have CE7:=congrArg (ord x) qR
 rw[Tp x fN (pow_ne_zero _ gn),Vj x gn] at CE7
 change ord x AL8=ord x f₁+2*ord x g at CE7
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
 have slope:H=γ^4*a*M^3*ARw*U^4:=by
  simpa only [H,γ,a,M,ARw,U,map_mul,map_pow] using congrArg ext data.GVP
 let y:=D.y j
 let V:=ext (iV s+KT (C y))
 let P:=ext (KT (p+q*C y))
 let J:=ext (KT (r+q*(C y)^2))
 let cY:=ext (KT (D.f1.eval (C y)))
 have A3S:H=a*V^4+b*V^2+cY:=by
  simpa only [H,a,V,b,cY,map_add,map_mul,map_pow] using congrArg ext (u8r s y)
 have hn:H≠0:=slope.symm ▸ mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
  (pow_ne_zero 4 γN) aN) (pow_ne_zero 3 MN)) y1n) (pow_ne_zero 4 Un)
 have me:ord x M=1:=ulo x ⟨j,ix⟩
 have K2:=congrArg (ord x) slope
 rw[Tp x (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 4 γN) aN)
  (pow_ne_zero 3 MN)) y1n) (pow_ne_zero 4 Un),
  Tp x (mul_ne_zero (mul_ne_zero (pow_ne_zero 4 γN) aN) (pow_ne_zero 3 MN)) y1n,
  Tp x (mul_ne_zero (pow_ne_zero 4 γN) aN) (pow_ne_zero 3 MN),
  Tp x (pow_ne_zero 4 γN) aN,Vj x γN,Vj x MN,Vj x Un,γ0,me] at K2
 norm_num at K2
 have K3:ord x H=ord x a+3+ord x ARw+4*ord x U:=by linarith only[K2]
 rw[me] at abO
 have o0: -1<=ord x f₁:=by
  have h:=(A.u15 bn x).1
  have lo:oM D x<=1:=by unfold oM;split<;>decide
  change -oM D x<=ord x f₁ at h
  linarith only[h,lo]
 have poly0 (u:K[X]):0<=ord x (ext (KT u)):=by rw[ucj];positivity
 have y1:ord x yf<=1:=by
  change ord x (ext (KT A.Y))<=1
  rw[ucj]
  exact_mod_cast rootMultiplicity_le_one_of_separable (yp.map (f:=jK)) x
 have c1:cY=0\/1<=ord x cY:=by
  by_cases z:D.f1.eval (C y)=0
  .left
   simp only[cY,z,map_zero]
  .right
   have h:=(le_rootMultiplicity_iff z).mpr (uqS j)
   change 2*D.k j-1<=(D.f1.eval (C y)).rootMultiplicity (BinaryIRSProfile.domain j) at h
   rw[one] at h
   unfold cY
   rw[ix,ucj,<-eq_rootMultiplicity_map (jK).injective]
   norm_num at h
   exact_mod_cast h
 obtain ⟨pd,qd,rd⟩:=M5E p q r (C y) p2 q2 r2
 change Ou (a*cY)=P^2 at pd
 change Ou (a*b)=AL8^2 at qd
 change Ou (b*cY)=J^2 at rd
 have dEq:M^2*det=P^2+AL8*J:=G3Q p q r (C y)
 have lower:=S1b x aN bN CXD MN dn hn A3S dEq me
  (poly0 _) (poly0 _) c1 pd qd rd
  (SlT s 2 1 q q2 (C y) x)
  (ICq s j one p q r p2 q2 r2 x ix)
  (ord x f₁) (ord x g) (ord x yf) (ord x ARw) (ord x f₂)
  o0 (poly0 _) (poly0 _) y1 z1 Cxk (by linarith only[abO]) CE7 K3
 change -2<=ord x (ext ((udG p q r)*data.direction))
 rwa [map_mul,Tp x dn Un]
theorem Ym.AFC.order_three_S_order {D:Mt} {s:Ra D}
  {p q:K[X]} {R T:E} (A:Ym s p q R T)
  (B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q)
  {r:K[X]} (data:A.AFC B r)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (j:I) (three:D.k j=3)
  (ADn:D.f0.map (evalRingHom (BinaryIRSProfile.domain j))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain j))≠0)
  (x:L) (ix:x=jK (BinaryIRSProfile.domain j)):
  4<=ord x (ext data.S):=by
 let ARw:=ACN (C A.eta) B.num B.den
 let gamma:=ext (KT (C A.gamma))
 let a:=ext (KT (D.gj 2))
 let M:=ext (KT LY)
 let source:=ext (KT ARw)
 let S:=ext data.S
 have D1v:gamma≠0:=(_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr A.AoP))
 have an:a≠0:=(_root_.map_ne_zero ext).mpr (nz _ D.ucc)
 have mn:M≠0:=(_root_.map_ne_zero ext).mpr (nz _ Mn)
 have yn:source≠0:=(_root_.map_ne_zero ext).mpr (nz _ (uic B.coprime).ne_zero)
 have sn:S≠0:=(_root_.map_ne_zero ext).mpr data.S_ne
 have me:ord x M=1:=ulo x ⟨j,ix⟩
 have a1:ord x a=1:=by
  unfold a
  rw[ix,ucj,<-eq_rootMultiplicity_map (jK).injective]
  exact_mod_cast (u2c j three ADn).2.2.2
 have ga:ord x gamma=0:=uiZ x _
 have y1:ord x source<=1:=by
  unfold source
  rw[ucj]
  exact_mod_cast rootMultiplicity_le_one_of_separable ((uic B.coprime).map (f:=jK)) x
 have res:ext (KT D.APd)=gamma^4*M^11*a*source*S^4:=by
  simpa only [gamma,a,M,source,ARw,S,map_mul,map_pow] using congrArg ext (data.resultant p2 q2 r2)
 have v:=congrArg (ord x) res
 rw[Tp x (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 4 D1v) (pow_ne_zero 11 mn)) an) yn)
   (pow_ne_zero 4 sn),
  Tp x (mul_ne_zero (mul_ne_zero (pow_ne_zero 4 D1v) (pow_ne_zero 11 mn)) an) yn,
  Tp x (mul_ne_zero (pow_ne_zero 4 D1v) (pow_ne_zero 11 mn)) an,
  Tp x (pow_ne_zero 4 D1v) (pow_ne_zero 11 mn),Vj x D1v,Vj x mn,
  Vj x sn,me,a1,ga] at v
 change ord x (ext (KT D.APd))=0+11+1+ord x source+4*ord x S at v
 simp only[zero_add,show (11:ℤ)+1=12 by decide] at v
 have lb:29<=ord x (ext (KT D.APd)):=by
  have h:=(le_rootMultiplicity_iff D.CLi).mpr (D.Jqo j)
  rw[three] at h
  rw[ix,ucj,<-eq_rootMultiplicity_map (jK).injective]
  exact_mod_cast h
 change 4<=ord x S
 have scalar (sv z rv:ℤ) (e:rv=12+z+4*sv) (lower:29<=rv) (hi:z<=1):4<=sv:=by
  omega
 exact scalar _ _ _ v lb y1
