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
lemma NativeAlphaData.TerminalData.order_one_S_order {D:ubN} {s:ubh D}
  {p q:K[X]} {R T:E}(A:NativeAlphaData s p q R T)(B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  {r:K[X]}(data:A.TerminalData B r)(bn:D.gj 1≠0)(qn:q≠0)(p2:p^2=(D.gj 2*D.gj 0).derivative)(q2:q^2=(D.gj 2*D.gj 1).derivative)(r2:r^2=(D.gj 1*D.gj 0).derivative)(j:I)(ak:D.k j=1)(x:L)(ix:x=jK (BinaryIRSProfile.domain j)):
  -2<= ord x (ext data.S):=by
 let a:=ext (planeMap (D.gj 2));let b:=ext (planeMap (D.gj 1));let o:=ext (planeMap q);let M:=ext (planeMap Ndom);let H:=ext ((D.f1.map planeMap).eval (planeValue s));let g:=ext (planeMap A.G);let ar:=ext (planeMap (A.secondG B));let n:=ext (planeMap A.Y);let e:=ext (planeMap (alphaY (C A.eta) B.num B.den));let d:=ext A.layer.next;let t:=ext B.next;let α:=ord x a;let i:=ucY D x;let c:=udQ D x;let γ:=ext (planeMap (C A.gamma));let zd:=ext (planeMap B.den);let U:=ext data.direction;let aj:=ext (udG p q r);have m:a≠0:=(_root_.map_ne_zero ext).mpr (nz _ D.ucc);have bN:b≠0:=(_root_.map_ne_zero ext).mpr (nz _ bn);have l:M≠0:=(_root_.map_ne_zero ext).mpr (nz _ Mn);have ag:o≠0:=(_root_.map_ne_zero ext).mpr (nz _ qn);have γN:γ≠0:=(_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr A.gamma_ne));have γ0:ord x γ=0:=uiZ x _;have Un:U≠0:=(_root_.map_ne_zero ext).mpr data.direction_ne;have dn:aj≠0:=(_root_.map_ne_zero ext).mpr data.det_ne;have al:(alphaY (C A.eta) B.num B.den).Separable:=uic B.coprime;have ac:e≠0:=(_root_.map_ne_zero ext).mpr (nz _ al.ne_zero)
 have z1:ord x e<=1:=by
  change ord x (ext (planeMap (alphaY _ _ _)))<=1;rw[ucj];exact_mod_cast rootMultiplicity_le_one_of_separable (al.map (f:=jK)) x
 let g:=ext (planeMap A.G);let n:=ext (planeMap A.Y);let d:=ext A.layer.next;let t:=ext B.next;have fN:d≠0:=(_root_.map_ne_zero ext).mpr A.layer.next_ne;have ah:t≠0:=(_root_.map_ne_zero ext).mpr B.next_ne;have yp:A.Y.Separable:=uic A.layer.coprime;have yn:n≠0:=(_root_.map_ne_zero ext).mpr (nz _ yp.ne_zero)
 have qR:o=d*g^2:=by
  have h:planeMap q=A.layer.next*(planeMap A.G)^2:=A.layer.wronskian;simpa only [o,d,g,map_mul,map_pow] using congrArg ext h
 have gn:g≠0:=fun z=> ag (by rw[qR,z,zero_pow (by decide:(2:ℕ)≠0),mul_zero])
 have af:=congrArg (ord x) qR;rw[ord_mul x fN (pow_ne_zero _ gn),ord_pow x gn] at af;change ord x o=ord x d+2*ord x g at af
 have an:d=t^2*e:=by
  have h:=B.factor;simpa only [d,t,e,map_mul,map_pow] using congrArg ext h
 have ad:=congrArg (ord x) an;rw[ord_mul x (pow_ne_zero _ ah) ac,ord_pow x ah] at ad;change ord x d=2*ord x t+ord x e at ad
 have ab:a*b=M*(d^2*n):=by
  have aa:planeMap (D.gj 2)*planeMap (D.gj 1)=planeMap Ndom*udN D:=by
   unfold udN;rw[mul_comm (planeMap Ndom),div_mul_cancel₀ _ (nz _ Mn),map_mul]
  rw[A.layer.factor] at aa;have h:planeMap (D.gj 2)*planeMap (D.gj 1)=planeMap Ndom*(A.layer.next^2*planeMap A.Y):=aa;simpa only [a,b,M,d,n,map_mul,map_pow] using congrArg ext h
 have w:=congrArg (ord x) ab
 rw[ord_mul x m bN,ord_mul x l (mul_ne_zero (pow_ne_zero _ fN) yn),
  ord_mul x (pow_ne_zero _ fN) yn,ord_pow x fN] at w
 change ord x a+ord x b=ord x M+(2*ord x d+ord x n) at w
 have ai:H=γ^4*a*M^3*e*U^4:=by
  simpa only [H,γ,a,M,e,U,map_mul,map_pow] using congrArg ext data.slope_eq
 let y:=D.y j;let V:=ext (planeValue s+planeMap (C y));let P:=ext (planeMap (p+q*C y));let J:=ext (planeMap (r+q*(C y)^2));let cY:=ext (planeMap (D.f1.eval (C y)))
 have am:H=a*V^4+b*V^2+cY:=by
  simpa only [H,a,V,b,cY,map_add,map_mul,map_pow] using congrArg ext (u8r s y)
 have hn:H≠0:=ai.symm ▸ mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
  (pow_ne_zero 4 γN) m) (pow_ne_zero 3 l)) ac) (pow_ne_zero 4 Un)
 have me:ord x M=1:=ulo x ⟨j,ix⟩;have ae:=congrArg (ord x) ai
 rw[ord_mul x (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 4 γN) m)
  (pow_ne_zero 3 l)) ac) (pow_ne_zero 4 Un),
  ord_mul x (mul_ne_zero (mul_ne_zero (pow_ne_zero 4 γN) m) (pow_ne_zero 3 l)) ac,
  ord_mul x (mul_ne_zero (pow_ne_zero 4 γN) m) (pow_ne_zero 3 l),
  ord_mul x (pow_ne_zero 4 γN) m,ord_pow x γN,ord_pow x l,ord_pow x Un,γ0,me] at ae
 norm_num at ae;have ao:ord x H=ord x a+3+ord x e+4*ord x U:=by linarith only[ae]
 rw[me] at w
 have o0: -1<= ord x d:=by
  have h:=(A.u15 bn x).1;have lo:ucY D x<=1:=by unfold ucY;split<;>decide
  change -ucY D x<= ord x d at h;linarith only[h,lo]
 have v (u:K[X]):0<= ord x (ext (planeMap u)):=by rw[ucj];positivity
 have y1:ord x n<=1:=by
  change ord x (ext (planeMap A.Y))<=1;rw[ucj];exact_mod_cast rootMultiplicity_le_one_of_separable (yp.map (f:=jK)) x
 have c1:cY=0\/1<= ord x cY:=by
  by_cases z:D.f1.eval (C y)=0
  .left
   simp only[cY,z,map_zero]
  .right
   have h:=(le_rootMultiplicity_iff z).mpr (uqS j);change 2*D.k j-1<=(D.f1.eval (C y)).rootMultiplicity (BinaryIRSProfile.domain j) at h;rw[ak] at h;unfold cY;rw[ix,ucj,<-eq_rootMultiplicity_map (jK).injective];norm_num at h;exact_mod_cast h
 obtain ⟨pd,qd,rd⟩:=uBGE p q r (C y) p2 q2 r2;change rationalDerivative (a*cY)=P^2 at pd;change rationalDerivative (a*b)=o^2 at qd;change rationalDerivative (b*cY)=J^2 at rd;have ap:M^2*aj=P^2+o*J:=uAGq p q r (C y)
 have aq:=uDh9 x m bN ag l dn hn am ap me
  (v _) (v _) c1 pd qd rd
  (uDLs s 2 1 q q2 (C y) x)
  (uAVf s j ak p q r p2 q2 r2 x ix)
  (ord x d) (ord x g) (ord x n) (ord x e) (ord x t)
  o0 (v _) (v _) y1 z1 ad (by linarith only[w]) af ao
 change -2<= ord x (ext ((udG p q r)*data.direction));rwa [map_mul,ord_mul x dn Un]
lemma NativeAlphaData.TerminalData.order_three_S_order {D:ubN} {s:ubh D}
  {p q:K[X]} {R T:E}(A:NativeAlphaData s p q R T)(B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  {r:K[X]}(data:A.TerminalData B r)(p2:p^2=(D.gj 2*D.gj 0).derivative)(w:q^2=(D.gj 2*D.gj 1).derivative)(y:r^2=(D.gj 1*D.gj 0).derivative)(j:I)(d:D.k j=3)(l:D.f0.map (evalRingHom (BinaryIRSProfile.domain j))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain j))≠0)(x:L)(ix:x=jK (BinaryIRSProfile.domain j)):
  4<= ord x (ext data.S):=by
 let g:=alphaY (C A.eta) B.num B.den;let gamma:=ext (planeMap (C A.gamma));let a:=ext (planeMap (D.gj 2));let M:=ext (planeMap Ndom);let source:=ext (planeMap g);let S:=ext data.S;have b:gamma≠0:=(_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr A.gamma_ne));have an:a≠0:=(_root_.map_ne_zero ext).mpr (nz _ D.ucc);have c:M≠0:=(_root_.map_ne_zero ext).mpr (nz _ Mn);have yn:source≠0:=(_root_.map_ne_zero ext).mpr (nz _ (uic B.coprime).ne_zero);have i:S≠0:=(_root_.map_ne_zero ext).mpr data.S_ne;have me:ord x M=1:=ulo x ⟨j,ix⟩
 have o:ord x a=1:=by
  unfold a;rw[ix,ucj,<-eq_rootMultiplicity_map (jK).injective];exact_mod_cast (u2c j d l).2.2.2
 have ga:ord x gamma=0:=uiZ x _
 have y1:ord x source<=1:=by
  unfold source;rw[ucj];exact_mod_cast rootMultiplicity_le_one_of_separable ((uic B.coprime).map (f:=jK)) x
 have n:ext (planeMap D.ResY)=gamma^4*M^11*a*source*S^4:=by
  simpa only [gamma,a,M,source,g,S,map_mul,map_pow] using congrArg ext (data.resultant p2 w y)
 have v:=congrArg (ord x) n
 rw[ord_mul x (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 4 b) (pow_ne_zero 11 c)) an) yn)
   (pow_ne_zero 4 i),
  ord_mul x (mul_ne_zero (mul_ne_zero (pow_ne_zero 4 b) (pow_ne_zero 11 c)) an) yn,
  ord_mul x (mul_ne_zero (pow_ne_zero 4 b) (pow_ne_zero 11 c)) an,
  ord_mul x (pow_ne_zero 4 b) (pow_ne_zero 11 c),ord_pow x b,ord_pow x c,
  ord_pow x i,me,o,ga] at v
 change ord x (ext (planeMap D.ResY))=0+11+1+ord x source+4*ord x S at v;simp only[zero_add,show (11:ℤ)+1=12 by decide] at v
 have t:29<= ord x (ext (planeMap D.ResY)):=by
  have h:=(le_rootMultiplicity_iff D.ResY_ne_zero).mpr (D.uAkS j);rw[d] at h;rw[ix,ucj,<-eq_rootMultiplicity_map (jK).injective];exact_mod_cast h
 change 4<= ord x S
 have m (sv z rv:ℤ) (e:rv=12+z+4*sv) (lower:29<= rv) (hi:z<=1):4<= sv:=by
  omega
 exact m _ _ _ v t y1
