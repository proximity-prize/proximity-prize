import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionNormalized6432
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubl ubY ucP ucB
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1900000
set_option maxRecDepth 4200
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
attribute [local irreducible] Ndom
private lemma nz (p:K[X])(a:p≠0):planeMap p≠0 :=
 fun z=>a ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
private lemma Mn:planeMap Ndom≠0:=nz _ (fun z=>by
 have h:=udu;rw[z,natDegree_zero] at h;omega)
lemma uAsC {D:ubN}(S:ubh D)(p0:S.P0≠0)(bn:D.gj 1≠0)(p q r:K[X])(s:q≠0)(p2:p^2=(D.gj 2*D.gj 0).derivative)(d:q^2=(D.gj 2*D.gj 1).derivative)(f:r^2=(D.gj 1*D.gj 0).derivative)(cap:∀ i,D.k i≤3)(t:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)(x:L)(af:x∈uqV D) :
  4≤ord x (ext (udG p q r)) +
    max 0 (-ord x (ext (ukS S p q))) +
    ord x (ext (ud5 S q r)):=by
 obtain ⟨i,hi3,ix'⟩:=Finset.mem_map.mp af
 have ae:D.k i=3:=(Finset.mem_filter.mp hi3).2
 have ix:x=jK (BinaryIRSProfile.domain i):=ix'.symm
 let v:=ext (planeValue S)
 let P:=ext (planeMap p)
 let Q:=ext (planeMap q)
 let B:=ext (planeMap r)
 let M:=ext (planeMap Ndom)
 let k:=ext (udG p q r)
 let J:=ext (ukS S p q)
 let U:=ext (ud5 S q r)
 have o:Q≠0:=(_root_.map_ne_zero ext).mpr (nz _ s)
 have n:M≠0:=(_root_.map_ne_zero ext).mpr Mn
 have kN:k≠0:=(_root_.map_ne_zero ext).mpr (ukF S p q r p2 d f)
 have uN:U≠0:=(_root_.map_ne_zero ext).mpr (ukT S p0 q r d f)
 have ab:M*J=Q*v+P:=by
  have h:planeMap Ndom*ukS S p q=planeMap q*planeValue S+planeMap p:=by
   unfold ukS
   rw[mul_comm (planeMap Ndom),div_mul_cancel₀ _ Mn]
  simpa only [M,J,Q,P,v,map_mul,map_add] using congrArg ext h
 have ad:M^2*k=P^2+Q*B:=by
  have h:(planeMap Ndom)^2*udG p q r=(planeMap p)^2+planeMap q*planeMap r:=by
   unfold udG
   rw[mul_comm ((planeMap Ndom)^2),div_mul_cancel₀ _ (pow_ne_zero _ Mn)]
  simpa only [M,k,P,Q,B,map_mul,map_pow,map_add] using congrArg ext h
 have ac:M^2*U=B+Q*v^2:=by
  have h:(planeMap Ndom)^2*ud5 S q r=planeMap r+planeMap q*(planeValue S)^2:=by
   unfold ud5
   rw[mul_comm ((planeMap Ndom)^2),div_mul_cancel₀ _ (pow_ne_zero _ Mn)]
  simpa only [M,U,B,Q,v,map_mul,map_pow,map_add] using congrArg ext h
 let y:=D.y i
 let a:=ext (planeMap (C y))
 let V:=ext (planeValue S+planeMap (C y))
 let c:=ext (planeMap (p+q*C y))
 let b:=ext (planeMap (r+q*(C y)^2))
 have l:V=v+a:=by simp only[V,v,a,map_add]
 have j:c=P+Q*a:=by simp only[c,P,Q,a,map_add,map_mul]
 have g:b=B+Q*a^2:=by simp only[b,B,Q,a,map_add,map_mul,map_pow]
 obtain ⟨e₁,e₂,e₃⟩:=uuy Q P B v a
 have w:M*J=Q*V+c:=by rw[l,j,e₁];exact ab
 have aa:M^2*k=c^2+Q*b:=by rw[j,g,e₂];exact ad
 have z:M^2*U=b+Q*V^2:=by rw[g,l,e₃];exact ac
 have me:ord x M=1:=ulo x ⟨i,ix⟩
 obtain ⟨pc,qc,rc,mix⟩:=uADj S i (by omega) (cap i)
  (t i) bn p q r s p2 d f x ix
 simp only[ae,ite_true] at pc qc rc mix
 obtain ⟨m,hm,mq,km,um,_,pp,pos⟩:=uADn
  (p:=c) (q:=Q) (r:=b) (V:=V) (M:=M) (k:=k) (U:=U)
  x o n kN uN aa z me 1 (by decide) pc qc rc mix
 change 4≤ord x k+max 0 (-ord x J)+ord x U
 by_cases h:ord x Q < m
 ·obtain ⟨vn,vo⟩:=pos (by omega)
  have e:=(uATl x o vn n w (pp.imp_right (by omega))).2
  omega
 ·omega
lemma uAef {D:ubN}(S:ubh D)(bn:D.gj 1≠0)(p q r:K[X])(qn:q≠0)(p2:p^2=(D.gj 2*D.gj 0).derivative)(m:q^2=(D.gj 2*D.gj 1).derivative)(r2:r^2=(D.gj 1*D.gj 0).derivative)(On:rationalOdd (udN D)≠0)(af:q.derivative=0)(aq:umN D q=0)(R T:E)(norm:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)(cap:∀ i,D.k i≤3)(x:L) :
  let a:=ext (planeMap (D.gj 2))
  let J:=ext (ukS S p q)
  2*max 0 (-ord x J)≤ ord x a-ord x a%2+2*ucY D x:=by
 let a:=ext (planeMap (D.gj 2))
 let b:=ext (planeMap (D.gj 1))
 let v:=ext (planeValue S)
 let P:=ext (planeMap p)
 let Q:=ext (planeMap q)
 let M:=ext (planeMap Ndom)
 let J:=ext (ukS S p q)
 let lam:=ext (planeMap (C (Ndom.coeff 1)))
 let d:=ucY D x
 have aN:a≠0:=(_root_.map_ne_zero ext).mpr (nz _ D.ucc)
 have bN:b≠0:=(_root_.map_ne_zero ext).mpr (nz _ bn)
 have l:Q≠0:=(_root_.map_ne_zero ext).mpr (nz _ qn)
 have mN:M≠0:=(_root_.map_ne_zero ext).mpr Mn
 have ln:lam≠0:=(_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr ue4.2.1))
 have l0:ord x lam=0:=uiZ x _
 have ag:rationalDerivative Q=0:=by
  dsimp only[Q]
  rw[uh8,ufU,af,map_zero,map_zero]
 have md:rationalDerivative M=lam:=by
  dsimp only[M,lam]
  rw[uh8,ufU,ue4.1]
 have ao:rationalDerivative M≠0:=md.symm ▸ ln
 have an:ord x (rationalDerivative M)=0:=by rw[md];exact l0
 have a0:0≤ ord x a:=by dsimp only[a];rw[ucj];positivity
 have b0:0≤ ord x b:=by dsimp only[b];rw[ucj];positivity
 have P0:0≤ ord x P:=by dsimp only[P];rw[ucj];positivity
 have Q0:0≤ ord x Q:=by dsimp only[Q];rw[ucj];positivity
 have Pv:0≤ ord x (P^2*v):=umt S 2 0 p p2 x
 have Qv:0≤ ord x (Q^2*v):=umt S 2 1 q m x
 have aD:rationalDerivative (a*v)=0∨0≤ ord x (rationalDerivative (a*v)) :=
  Or.inr (u1m S 2 x)
 have bD:rationalDerivative (b*v)=0∨0≤ ord x (rationalDerivative (b*v)) :=
  Or.inr (u1m S 1 x)
 change 2*max 0 (-ord x J)≤ ord x a-ord x a%2+2*d
 have au:0≤ d:=by unfold d ucY;split<;>omega
 by_cases jp:ord x J<0
 swap
 ·omega
 have jN:J≠0:=fun e=>by rw[e,uli] at jp;omega
 rw[max_eq_right (by linarith only[jp])]
 have s:Q*v+P=M*J:=by
  have h:planeMap q*planeValue S+planeMap p=planeMap Ndom*ukS S p q:=by
   unfold ukS
   rw[mul_comm (planeMap Ndom),div_mul_cancel₀ _ Mn]
  simpa only [Q,v,P,M,J,map_add,map_mul] using congrArg ext h
 obtain ⟨gamma,_,lin₀⟩:=u0r S p q p2 m R T norm
 let g:=ext (planeMap (C gamma))
 let w:=ext R
 have lin:Q*v+P=M*a*(g*w)^2:=by
  simpa only [Q,v,P,M,a,g,w,map_add,map_mul,map_pow] using congrArg ext lin₀
 have am:J=a*(g*w)^2:=by
  apply mul_left_cancel₀ mN
  rw[←mul_assoc]
  exact s.symm.trans lin
 have ae:rationalDerivative (a*J/Q)=0:=by
  rw[am,show a*(a*(g*w)^2)=(a*g*w)^2 by ring,
   uv7 _ _ l,uhJ,ag,zero_mul,mul_zero,add_zero,zero_div]
 have rows {W Py:G} (e:ℤ) (me:ord x M=e)
   (ec:(e=0∧d=0)∨e=1∧(d=0∨d=1))
   (lin:Q*W+Py=M*J) (p1:Py=0∨e-d≤ ord x Py)
   (cl:rationalDerivative (a*W)=0∨0≤ ord x (rationalDerivative (a*W)))
   (cb:rationalDerivative (b*W)=0∨2*(e-d)≤ ord x (rationalDerivative (b*W)))
   (contact:W≠0 → ord x W≤0 →
    (e-d≤2*ord x Q+ord x W)∧(Py=0∨3*(e-d)≤2*ord x Py+ord x W)) :
   2*(-ord x J)≤ ord x a-ord x a%2+2*d:=by
  obtain ⟨th,pm⟩:=uCER x l mN jN lin e d me ec Q0 jp p1 contact
  by_cases ab : -ord x J≤d
  ·omega
  have po:=pm (lt_of_not_ge ab)
  have ad:Py=0∨ord x J< ord x Py-1:=po.imp_right (by
   rcases ec with h|⟨h,c⟩
   ·omega
   ·rcases c with h|h<;>omega)
  have ar:=uDdm x aN l jN lin ae ao an cl ad
  omega
 have aa {e:ℤ} (me:ord x M=e) (z:d=e) (ec:(e=0∧d=0)∨e=1∧(d=0∨d=1)) :
   2*(-ord x J)≤ ord x a-ord x a%2+2*d:=by
  have py:P=0∨e-d≤ ord x P:=Or.inr (by rw[z,sub_self];exact P0)
  have al:rationalDerivative (b*v)=0∨2*(e-d)≤ ord x (rationalDerivative (b*v)):=by
   rw[z,sub_self,mul_zero]
   exact bD
  have pc (vn:v≠0) (_:ord x v≤0) :
    (e-d≤2*ord x Q+ord x v)∧(P=0∨3*(e-d)≤2*ord x P+ord x v):=by
   rw[z,sub_self,mul_zero]
   rw[ord_mul x (pow_ne_zero _ l) vn,ord_pow x l] at Qv
   refine ⟨Qv,?_⟩
   by_cases pn:P=0
   ·exact Or.inl pn
   rw[ord_mul x (pow_ne_zero _ pn) vn,ord_pow x pn] at Pv
   exact Or.inr Pv
  exact rows e me ec s py aD al pc
 by_cases t:∃ i:I,x=jK (BinaryIRSProfile.domain i)
 ·obtain ⟨i,ix⟩:=t
  have me:ord x M=1:=ulo x ⟨i,ix⟩
  by_cases hi:2≤ D.k i
  ·have lc:d=0:=by
    unfold d ucY
    apply if_neg
    intro hx
    obtain ⟨n,z,e⟩:=Finset.mem_map.mp hx
    change jK (BinaryIRSProfile.domain n)=x at e
    have ni:=BinaryIRSProfile.domain.injective ((jK).injective (e.trans ix))
    have aj:=(Finset.mem_filter.mp z).2
    rw[ni] at aj
    omega
   let y:=D.y i
   let j:=ext (planeMap (C y))
   let V:=ext (planeValue S+planeMap (C y))
   let f:=ext (planeMap (p+q*C y))
   have Ve:V=v+j:=by simp only[V,v,j,map_add]
   have Pe:f=P+Q*j:=by simp only[f,P,Q,j,map_add,map_mul]
   have ah:Q*V+f=M*J:=by
    have c:=(uuy Q P 0 v j).1
    rw[Ve,Pe,c]
    exact s
   have p1:f=0∨1-d≤ ord x f:=by
    rw[lc,sub_zero,ix]
    apply uqD _ _ 1
    have c:=(uAGg i hi p q r p2 m r2).1
    exact c.imp (by intro z;rw[z,map_zero]) (by intro h;rw[ord_algebraMap];exact_mod_cast h)
   obtain ⟨ac,bc⟩:=u4x S i (cap i)
   have ai:rationalDerivative (a*V)=0∨0≤ ord x (rationalDerivative (a*V)):=by
    unfold a V
    rw[←map_mul,uh8,ix]
    exact uqD _ _ 0 (ac.imp_right ((by positivity:(0:ℤ)≤↑(2*D.k i-4:ℕ)).trans ·))
   have ak:rationalDerivative (b*V)=0∨2*(1-d)≤ ord x (rationalDerivative (b*V)):=by
    unfold b V
    rw[lc,←map_mul,uh8,ix]
    have ap:(2:ℤ)≤↑(2*D.k i-2:ℕ):=by omega
    exact uqD _ _ 2 (bc.imp_right (ap.trans ·))
   obtain ⟨_,contact⟩:=uAH0 S p q r qn bn p2 m r2 i hi (cap i) x ix
   refine rows 1 me (Or.inr ⟨rfl,Or.inl lc⟩) ah p1 ai ak ?_
   intro n o
   rw[lc,sub_zero]
   exact ⟨(contact n o).2.1,(contact n o).1⟩
  ·have lc:d=1:=by
    unfold d ucY
    apply if_pos
    exact Finset.mem_map.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩,ix.symm⟩
   exact aa me lc (Or.inr ⟨rfl,Or.inr lc⟩)
 ·have me:=usX x t
  have lc:d=0:=by
   unfold d ucY
   apply if_neg
   intro hx
   obtain ⟨i,_,eq⟩:=Finset.mem_map.mp hx
   exact t ⟨i,eq.symm⟩
  exact aa me lc (Or.inl ⟨rfl,lc⟩)
