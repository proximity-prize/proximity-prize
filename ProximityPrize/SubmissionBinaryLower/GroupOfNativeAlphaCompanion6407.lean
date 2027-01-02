import ProximityPrize.SubmissionBinaryLower.GroupOfNativeAlphaFirstPlaneOrders6407
import ProximityPrize.SubmissionBinaryLower.NativePlaceGeneralCompanionPlaces6407
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.CQ
open Polynomial ubl lY Fl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 200000
set_option maxRecDepth 5600
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
attribute [local irreducible] jF
variable {D:kA} {s:pX D} {p q:K[X]} {R T:E}
noncomputable def tA (A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q):K[X]:=
 aDT (C A.gamma) A.nu B.num B.den
noncomputable def ab7 (A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q):K[X]:=
 A.lU.num*B.den+B.num*A.lU.den
noncomputable def ag5 (A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q):E:=
 ji B.den*R+ji (A.tA B)*T
lemma dhN (A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q):
  C A.gamma*A.ab7 B=A.G*B.den+A.tA B*A.lU.den:=by
 unfold ab7 G tA aDT
 linear_combination -(A.nu*A.lU.den*B.den)*CharTwo.two_eq_zero (R:=K[X])
lemma aIC (A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q):
  A.P=B.next*(ji (A.ab7 B))^2:=
 hD1 A.lU B
lemma bQE (A:CQ s p q R T) (r:K[X]) (p0:s.P0≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (b:q^2=(D.gj 2*D.gj 1).derivative)
  (c:r^2=(D.gj 1*D.gj 0).derivative)
  (a:(D.f1.map ji).eval (Ec s)/ji (D.gj 2)=
   (ji jF)^3*R^4+(ji jF)^4*T^4):A.phi≠0:=by
 intro zero
 apply ukT s p0 q r b c
 rw[A.bsm r p2 b c a,zero,zero_pow (by decide),mul_zero]
lemma hHx (A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
  (h:A.ag5 B=0):
  ∃ U:E,R=ji (A.tA B)*U/\T=ji B.den*U ∧
   A.phi=ji (C A.gamma)*ji (A.ab7 B)*U:=by
 have d:ji B.den≠0:=fun e=> B.abU
  (IsFractionRing.injective K[X] E (by simpa [ji] using e))
 let U:=T/ji B.den
 have t:T=ji B.den*U:=(mul_div_cancel₀ _ d).symm
 have a:ji B.den*R=ji (A.tA B)*T:=
  (eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _)
 have c:R=ji (A.tA B)*U:=by
  unfold U
  rw[←mul_div_assoc]
  exact(eq_div_iff d).mpr ((mul_comm _ _).trans a)
 have b:=congrArg ji (A.dhN B)
 simp only[map_add,map_mul] at b
 refine⟨U,c,t,?_⟩
 unfold phi
 linear_combination ji A.lU.den*c+ji A.G*t-U*b
lemma ltJ (A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
  (h:A.ag5 B=0) (c:A.phi≠0):A.P≠0:=by
 obtain⟨U,_,_,b⟩:=A.hHx B h
 intro a
 have a:=(A.aIC B).symm.trans a
 have w:ji (A.ab7 B)=0:=
  sq_eq_zero_iff.mp ((mul_eq_zero.mp a).resolve_left B.next_ne)
 apply c
 rw[b,w,mul_zero,zero_mul]
end ProximityPrize.SubmissionBinaryLower.ubQ.CQ
namespace ProximityPrize.SubmissionBinaryLower.ubQ
section
open Polynomial ubl lY Fl
open Hv ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2300000
set_option maxRecDepth 4350
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
attribute [local irreducible] jF
private lemma nz (p:K[X]) (a:p≠0):ji p≠0:=
 fun z=> a ((IsFractionRing.injective K[X] E) (by simpa [ji] using z))
private lemma Mn:ji jF≠0:=nz _ (fun z=> by
 have h:=UZ
 rw[z,natDegree_zero] at h
 omega)
lemma hBV {D:kA} (s:pX D)
  (p0:s.P0≠0) (bn:D.gj 1≠0) (p q r:K[X]) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (cap:∀ i,D.k i≤3)
  (w:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) (x:L):
  ∃ (y:K) (e m:ℤ),
   let i:=Fb D x
   let c:=PA D x
   let V:=ext (Ec s+ji (C y))
   let P:=ext (ji (p+q*C y))
   let Q:=ext (ji q)
   let a:=ext (ji (D.gj 2))
   let b:=ext (ji (D.gj 1))
   let M:=ext (ji jF)
   let k:=ext (PE p q r)
   let U:=ext (Uy s q r)
   let F:=ext (ji (D.f1.eval (C y)))
   ((e=0/\i=0)\/(e=1/\i=0)\/(e=1/\i=1)) ∧
   ord x M=e ∧ -i≤ord x b-e/\0 ≤ m/\m+4*c≤2*ord x Q ∧
   2*((m+1)/2)-2*i+4*c≤ord x k ∧
   -ord x U ≤ max 0 (2*m-ord x Q)+2*i ∧
   (V=0\/e-i-m≤ord x V)/\(P=0\/(m+1)/2+e-i≤ord x P) ∧
   (0 < m->V≠0/\ord x V=e-i-m) ∧
   (rationalDerivative (a*V)=0\/0≤ord x (rationalDerivative (a*V))) ∧
   (rationalDerivative (b*V)=0\/2*(e-i)≤ord x (rationalDerivative (b*V))) ∧
   (F=0\/3*(e-i)≤ord x F):=by
 let a:=ext (ji (D.gj 2))
 let b:=ext (ji (D.gj 1))
 let M:=ext (ji jF)
 let v:=ext (Ec s)
 let f:=ext (ji p)
 let Q:=ext (ji q)
 let d:=ext (ji r)
 let k:=ext (PE p q r)
 let U:=ext (Uy s q r)
 let i:=Fb D x
 let c:=PA D x
 have mN:M≠0:=(_root_.map_ne_zero ext).mpr Mn
 have qN:Q≠0:=(_root_.map_ne_zero ext).mpr (nz _ qn)
 have kN:k≠0:=(_root_.map_ne_zero ext).mpr (ukF s p q r p2 q2 r2)
 have uN:U≠0:=(_root_.map_ne_zero ext).mpr (ukT s p0 q r q2 r2)
 have wc:M^2*k=f^2+Q*d:=by
  have h:(ji jF)^2*PE p q r=(ji p)^2+ji q*ji r:=by
   unfold PE
   rw[mul_comm ((ji jF)^2),div_mul_cancel₀ _ (pow_ne_zero _ Mn)]
  simpa only[M,k,f,Q,d,map_mul,map_pow,map_add] using congrArg ext h
 have wf:M^2*U=d+Q*v^2:=by
  have h:(ji jF)^2*Uy s q r=ji r+ji q*(Ec s)^2:=by
   unfold Uy
   rw[mul_comm ((ji jF)^2),div_mul_cancel₀ _ (pow_ne_zero _ Mn)]
  simpa only[M,U,d,Q,v,map_mul,map_pow,map_add] using congrArg ext h
 have A (u:K[X]):0≤ord x (ext (ji u)):=by rw[LD];positivity
 have Pv:0≤ord x (f^2*v):=umt s 2 0 p p2 x
 have Qv:0≤ord x (Q^2*v):=umt s 2 1 q q2 x
 have Bv:0≤ord x (d^2*v):=umt s 1 0 r r2 x
 have we (e:ℤ) (J:ord x M=e) (g:i=e) (site:e=0\/e=1) (cc:c=0):
   ∃ m:ℤ,((e=0/\i=0)\/(e=1/\i=0)\/(e=1/\i=1)) ∧
    ord x M=e ∧ -i≤ord x b-e/\0 ≤ m/\m+4*c≤2*ord x Q ∧
    2*((m+1)/2)-2*i+4*c≤ord x k ∧
    -ord x U ≤ max 0 (2*m-ord x Q)+2*i ∧
    (v=0\/e-i-m≤ord x v)/\(f=0\/(m+1)/2+e-i≤ord x f) ∧
    (0 < m->v≠0/\ord x v=e-i-m) ∧
    (rationalDerivative (a*v)=0\/0≤ord x (rationalDerivative (a*v))) ∧
    (rationalDerivative (b*v)=0\/2*(e-i)≤ord x (rationalDerivative (b*v))) ∧
    ((ext (ji (D.f1.eval (C 0))))=0\/3*(e-i)≤ord x (ext (ji (D.f1.eval (C 0))))):=by
  obtain⟨m,m0,S,kC,uC,vC,pC,T⟩:=fm1
   (p:=f) (q:=Q) (r:=d) (V:=v) (M:=M) (k:=k) (U:=U)
   x qN mN kN uN wc wf e J (A p) (A q) (A r) Pv Qv Bv
  have wh:(e=0/\i=0)\/(e=1/\i=0)\/(e=1/\i=1):=by
   rcases site with h|h
   ·exact Or.inl ⟨h,g.trans h⟩
   ·exact Or.inr (Or.inr ⟨h,g.trans h⟩)
  have b0:0≤ord x b:=A _
  have bh: -i≤ord x b-e:=by rw[g];linarith only[b0]
  refine⟨m,wh,J,bh,m0,by rw[cc,mul_zero,add_zero];exact S,?_,?_,?_,?_,?_,?_,?_,?_⟩
  ·simpa only[g,cc,mul_zero,add_zero] using kC
  ·simpa only[g] using uC
  ·right
   rw[g,sub_self,zero_sub]
   exact vC
  ·rw[g,add_sub_assoc,sub_self,add_zero]
   exact pC
  ·rw[g,sub_self,zero_sub]
   exact T
  ·exact Or.inr (u1m s 2 x)
  ·rw[g,sub_self,mul_zero]
   exact Or.inr (u1m s 1 x)
  ·rw[g,sub_self,mul_zero]
   exact Or.inr (A _)
 by_cases H:∃ n:I,x=jK (BinaryIRSProfile.domain n)
 ·obtain⟨j,B⟩:=H
  have J:ord x M=1:=ulo x ⟨j,B⟩
  have t:c=(if D.k j=3 then 1 else 0):=upg D j x B
  by_cases hi:2≤D.k j
  ·have g:i=0:=by
    unfold i Fb
    apply if_neg
    intro hx
    obtain⟨z,mz,eq⟩:=Finset.mem_map.mp hx
    change jK (BinaryIRSProfile.domain z)=x at eq
    have h:=BinaryIRSProfile.domain.injective ((jK).injective (eq.trans B))
    have o:=(Finset.mem_filter.mp mz).2
    rw[h] at o
    omega
   let y:=D.y j
   let l:=ext (ji (C y))
   let V:=ext (Ec s+ji (C y))
   let P:=ext (ji (p+q*C y))
   let R:=ext (ji (r+q*(C y)^2))
   let cy:=D.f1.eval (C y)
   let F:=ext (ji cy)
   have ve:V=v+l:=by simp only[V,v,l,map_add]
   have pe:P=f+Q*l:=by simp only[P,f,Q,l,map_add,map_mul]
   have re:R=d+Q*l^2:=by simp only[R,d,Q,l,map_add,map_mul,map_pow]
   obtain⟨_,W,wa⟩:=uuy Q f d v l
   have wd:M^2*k=P^2+Q*R:=by rw[pe,re,W];exact wc
   have wg:M^2*U=R+Q*V^2:=by rw[re,ve,wa];exact wf
   have c0:0 ≤ c:=by rw[t];split<;>omega
   have wb:=dhs s j hi (cap j) (w j) bn p q r qn p2 q2 r2 x B
   have N:(P=0\/1+2*c≤ord x P)/\2*c≤ord x Q/\(R=0\/2+2*c≤ord x R) ∧
     (V≠0->ord x V≤0->(P=0\/3+4*c≤2*ord x P+ord x V) ∧
      1+4*c≤2*ord x Q+ord x V/\(R=0\/5+4*c≤2*ord x R+ord x V)):=by
    rw[t]
    exact wb
   obtain⟨pC,qC,rC,O⟩:=N
   obtain⟨m,m0,S,kC,uC,vC,pC,T⟩:=dhw (p:=P) (q:=Q) (r:=R)
    (V:=V) (M:=M) (k:=k) (U:=U) x qN mN kN uN wd wg J c c0 pC qC rC O
   have b1:1≤ord x b:=by
    dsimp only[b]
    rw[B,LD,←eq_rootMultiplicity_map (jK).injective]
    have h:=(rootMultiplicity_pos bn).mpr (upT j hi)
    omega
   obtain⟨ad,bd⟩:=u4x s j (cap j)
   have wi:rationalDerivative (a*V)=0\/0≤ord x (rationalDerivative (a*V)):=by
    dsimp only[a,V]
    rw[←map_mul,uh8,B]
    exact uqD _ _ 0 (ad.imp_right ((by positivity:(0:ℤ)≤↑(2*D.k j-4:ℕ)).trans ·))
   have wj:rationalDerivative (b*V)=0\/2≤ord x (rationalDerivative (b*V)):=by
    dsimp only[b,V]
    rw[←map_mul,uh8,B]
    have h:(2:ℤ)≤↑(2*D.k j-2:ℕ):=by omega
    exact uqD _ _ 2 (bd.imp_right (h.trans ·))
   have f3:F=0\/3≤ord x F:=by
    by_cases z:cy=0
    ·exact Or.inl (by dsimp only[F];rw[z,map_zero,map_zero])
    have h:2*D.k j-1 ≤ cy.rootMultiplicity (BinaryIRSProfile.domain j):=
     (le_rootMultiplicity_iff z).mpr (uqS j)
    right
    dsimp only[F]
    rw[B,LD,←eq_rootMultiplicity_map (jK).injective]
    omega
   refine⟨y,1,m,Or.inr (Or.inl ⟨rfl,g⟩),J,?_,m0,S,?_,?_,?_,?_,?_,wi,?_,?_⟩
   ·rw[show Fb D x=0 from g]
    linarith only[b1]
   ·simpa only[show Fb D x=0 from g,mul_zero,sub_zero] using kC
   ·simpa only[show Fb D x=0 from g,mul_zero,add_zero] using uC
   ·simpa only[show Fb D x=0 from g,sub_zero] using vC
   ·simpa only[show Fb D x=0 from g,sub_zero] using pC
   ·simpa only[show Fb D x=0 from g,sub_zero] using T
   ·simpa only[show Fb D x=0 from g,sub_zero,mul_one] using wj
   ·simpa only[show Fb D x=0 from g,sub_zero,mul_one] using f3
  ·have g:i=1:=by
    unfold i Fb
    apply if_pos
    exact Finset.mem_map.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩,B.symm⟩
   have cc:c=0:=t.trans (if_neg (by omega))
   obtain⟨m,h⟩:=we 1 J g (Or.inr rfl) cc
   exact⟨0,1,m,by simpa only[C_0,map_zero,add_zero,mul_zero] using h⟩
 ·have J:ord x M=0:=usX x H
  have g:i=0:=by
   unfold i Fb
   apply if_neg
   intro hx
   obtain⟨j,_,e⟩:=Finset.mem_map.mp hx
   exact H ⟨j,e.symm⟩
  obtain⟨m,h⟩:=we 0 J g (Or.inl rfl) (u6F D x H)
  exact⟨0,0,m,by simpa only[C_0,map_zero,add_zero,mul_zero] using h⟩
lemma ft6 {D:kA} (s:pX D)
  (p0:s.P0≠0) (l:D.gj 1≠0) (p q r:K[X]) (v:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (u:q^2=(D.gj 2*D.gj 1).derivative) (w:r^2=(D.gj 1*D.gj 0).derivative)
  (cap:∀ i,D.k i≤3)
  (d:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0) (x:L):
  ∃ (y:K) (e m:ℤ),
   let i:=Fb D x
   let c:=PA D x
   let V:=ext (Ec s+ji (C y))
   let P:=ext (ji (p+q*C y))
   let Q:=ext (ji q)
   let a:=ext (ji (D.gj 2))
   let b:=ext (ji (D.gj 1))
   let M:=ext (ji jF)
   let k:=ext (PE p q r)
   let U:=ext (Uy s q r)
   let F:=ext (ji (D.f1.eval (C y)))
   ((e=0/\i=0)\/(e=1/\i=0)\/(e=1/\i=1)) ∧
   ord x M=e ∧ -i≤ord x b-e/\0 ≤ m/\m≤2*ord x Q ∧
   2*((m+1)/2)-2*i+4*c≤ord x k ∧
   -ord x U ≤ max 0 (2*m-ord x Q)+2*i ∧
   (V=0\/e-i-m≤ord x V)/\(P=0\/(m+1)/2+e-i≤ord x P) ∧
   (0 < m->V≠0/\ord x V=e-i-m) ∧
   (rationalDerivative (a*V)=0\/0≤ord x (rationalDerivative (a*V))) ∧
   (rationalDerivative (b*V)=0\/2*(e-i)≤ord x (rationalDerivative (b*V))) ∧
   (F=0\/3*(e-i)≤ord x F):=by
 obtain⟨y,e,m,g,t,j,o,h,f⟩ :=
  hBV s p0 l p q r v p2 u w cap d x
 have n:0≤PA D x:=by unfold PA;split<;>decide
 exact⟨y,e,m,g,t,j,o,by linarith only[h,n],f⟩
end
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
private lemma l6M (x:L) {u:G} (h:0≤ ord x u):
  0≤ ord x (∂ u):=by
 by_cases z:u=0
 ·rw[z,umm,uli]
 by_cases a: ∂ u=0
 ·rw[a,uli]
 have b:=ugV x z a
 omega
private lemma cLP (x:L) {a b:G}
  (e:0≤ ord x a) (f:0≤ ord x b):0≤ ord x (a*b):=by
 by_cases c:a=0
 ·rw[c,zero_mul,uli]
 by_cases d:b=0
 ·rw[d,mul_zero,uli]
 rw[sC _ c d]
 omega
private lemma hBs (x:L) {a b:G}
  (c:0≤ ord x a) (d:0≤ ord x b):0≤ ord x (a+b):=by
 by_cases z:a+b=0
 ·rw[z,uli]
 simpa using uhn x z (Or.inr c) (Or.inr d)
private lemma ftL (x:L) {a:G} (b:0≤ ord x a):0≤ ord x (a^2):=by
 rw[pow_two]
 exact cLP x b b
lemma hOR (x:L) (a b c M γ R T q p V g y d f Q:G)
  (r:a≠0) (u:M≠0) (w:f≠0) (n:d≠0) (t:Q≠0)
  (B:a*b=M*(f^2*y))
  (k:M*d^4=γ^4*y+g^4)
  (W:q=f*g^2)
  (norm:(a*V^4+b*V^2+c)/a=M^3*R^4+M^4*T^4)
  (o:q*V+p=M*a*(γ*R)^2)
  (H: ∂ (M*f)=Q^2)
  (v:0≤ ord x a) (m0:0≤ ord x M) (O:0≤ ord x γ)
  (C:0≤ ord x c) (p0:0≤ ord x p) (d0:0≤ ord x d)
  (U:0≤ ord x M+ord x f) (D:0≤ ord x (∂ (a*V))) (A:V≠0):
  -ord x V≤ord x a+2*ord x d+2*ord x Q:=by
 let e:=γ^2*a*(V+M*T)^2+(M*f)*d^2*V
 let j:=M*f*d^2
 have N:e^2=γ^4*a*c+M*p^2:=fuI a b c M γ R T q p V g y d f r B k W norm o
 have l:0≤ ord x e:=by
  have P:0≤ ord x (γ^4):=by
   rw[show (4:ℕ)=2*2 by decide,pow_mul]
   exact ftL x (ftL x O)
  have h:0≤ ord x (e^2):=by
   rw[N]
   exact hBs x (cLP x (cLP x P v) C)
    (cLP x m0 (ftL x p0))
  by_cases z:e=0
  ·rw[z,uli]
  rw[tI x z] at h
  omega
 have J: ∂ j=Q^2*d^2:=by
  dsimp only[j]
  rw[TA,uhJ,mul_zero,add_zero,H]
 have s:0≤ ord x j:=by
  dsimp only[j]
  rw[sC _ (mul_ne_zero u w) (pow_ne_zero _ n),sC _ u w,tI _ n]
  omega
 have m:a*e=(γ*a*(V+M*T))^2+j*(a*V):=by
  dsimp only[e,j]
  ring
 have S:Q^2*d^2*(a*V)=∂ (a*e)+j*∂ (a*V):=by
  rw[m,ufR,uhJ,zero_add,TA,
   J,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have h:=hBs x (l6M x (cLP x v l))
  (cLP x s D)
 rw[← S,sC _ (mul_ne_zero (pow_ne_zero _ t) (pow_ne_zero _ n)) (mul_ne_zero r A),
  sC _ (pow_ne_zero _ t) (pow_ne_zero _ n),tI _ t,tI _ n,sC _ r A] at h
 omega
lemma hOQ (x:L) (M γ y d g:G)
  (j:M≠0) (b:γ≠0) (yn:y≠0) (e:d≠0) (f:g≠0)
  (a:M*d^4=γ^4*y+g^4)
  (m0:0≤ ord x M) (l:ord x γ=0) (d0:0≤ ord x d)
  (y0:ord x y=0\/ord x y=1) (k:0< ord x g):ord x d=0:=by
 have c:ord x (γ^4*y)< ord x (g^4):=by
  rw[sC _ (pow_ne_zero _ b) yn,tI _ b,tI _ f]
  omega
 have h:=(uiJ x (mul_ne_zero (pow_ne_zero _ b) yn) (pow_ne_zero _ f) c).2
 rw[←a,sC _ j (pow_ne_zero _ e),tI _ e,
   sC _ (pow_ne_zero _ b) yn,tI _ b] at h
 omega
lemma hRq (x:L) (M R T:G)
  (d:M≠0) (f:R≠0) (b:T≠0) (e a:ℤ)
  (l:ord x M=e) (k:e≤1) (j:R^4+M*T^4≠0)
  (m: -a≤ord x (R^4+M*T^4))
  (h: -(a+1)≤4*ord x T): -a-1+e≤4*ord x R:=by
 have g:R^4+M*T^4+M*T^4=R^4:=by rw[add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have c:=ulG x j (mul_ne_zero d (pow_ne_zero _ b))
  (show R^4+M*T^4+M*T^4≠0 from g.symm ▸ pow_ne_zero _ f)
 rw[g,sC _ d (pow_ne_zero _ b),tI _ b,tI _ f] at c
 omega
