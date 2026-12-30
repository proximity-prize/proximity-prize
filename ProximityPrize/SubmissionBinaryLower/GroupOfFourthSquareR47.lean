import ProximityPrize.SubmissionBinaryLower.GroupOfFourthGHard47
set_option Elab.async false
set_option linter.all false
section UnitGroupOfFourthSquareR47
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.Mt
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.Ra uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:Mt}
attribute [local irreducible] LY
section
set_option maxHeartbeats 1550000
local notation "L₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K L₀
namespace Wz
variable {S:Finset K} {q:ℕ} {f:Wz S q}
theorem BNf.uBUs (AJO:f.BNf) (Yw:f.BTq) (hs:S.Nonempty)
  (ASX:∃den:ℕ,∀z∈S,(Px (f.a z)).natDegree=den):
  (∃k den:ℕ,∃p:f.FpY k den 0,
   k<=375730/\171537<=den/\(4*k+p.r.l.natDegree<=1048577+den\/16*k+p.r.l.natDegree<=3484043+7*den)/\
    4*k+p.r.l.natDegree<=1129744+den/\k+p.r.l.natDegree<=396406)/\∀ z∈S,f.b z≠0:=by
 obtain ⟨den,st⟩:=ASX
 obtain ⟨_,_,r,w⟩:=AJO
 let k:=min (min 375730 ((1129744+den-r.l.natDegree)/4))
    (min (max ((1048577+den-r.l.natDegree)/4) ((3484043+7*den-r.l.natDegree)/16)) (396406-r.l.natDegree))
 have ln:r.l≠0:=right_ne_zero_of_mul (show f.H*r.l≠0 by rw[r.hl];exact ARA)
 have hn:=congrArg natDegree r.hl
 rw[natDegree_mul f.hn ln,udu] at hn
 have wd:171537<=den:=by
  obtain ⟨z,hz⟩:=hs
  rw[<-st z hz]
  exact Yw z hz
 have costs (z:K) (hz:z∈S):(f.a z).natDegree+r.l.natDegree<=k/\
   (f.b z).natDegree<=k/\(f.c z).natDegree+r.l.natDegree<=4194300+k:=by
  obtain ⟨D,s,ha,hb,hc,hh,Kw,_⟩:=(w z hz).2
  have v:=st z hz
  rw[ha] at v
  have hl:=congrArg natDegree hh
  rw[AXZ,uk0] at hl
  have:=D.BMA
  norm_num[N] at this
  have bound:cost D+(D.n0+D.n1)<=k:=by unfold k;omega
  obtain ⟨a,b,c⟩:=Aiy D
  rw[<-ha] at a
  rw[<-hb,natDegree_mul f.hn (w z hz).1] at b
  rw[<-hc] at c
  norm_num[wY] at b c
  omega
 refine ⟨⟨k,den,⟨r,fun z hz=>(costs z hz).1,fun z hz=>(costs z hz).2.1,
   fun z hz=>(costs z hz).2.2,fun z hz=>le_of_eq (st z hz).symm,
   fun z _=>Nat.zero_le _,fun _=>r.ld⟩,?_⟩,fun z h=>(w z h).1⟩
 change _/\_/\(4*k+r.l.natDegree<=1048577+den\/16*k+r.l.natDegree<=3484043+7*den)/\
    4*k+r.l.natDegree<=1129744+den/\k+r.l.natDegree<=396406
 have:=r.ld
 unfold k
 omega
end Wz
end
section
set_option maxHeartbeats 960000
namespace Wz
open V47
variable {S:Finset K} {q:ℕ} (f:Wz S q)
theorem SPc (hq:q=1\/q=2) (hs:100000001<=S.card) (dep:f.BhS)
  (AJO:f.BNf) (Yw:f.BTq) (choice:f.urN\/f.utM)
  (EqX:∃den:ℕ,∀z∈S,(Px (f.a z)).natDegree=den):
  ∃ U:Finset K,∃sub:U⊆S,100000000<=U.card/\(f.restrict sub).BNf/\
    (f.restrict sub).BTq/\((f.restrict sub).urN\/(f.restrict sub).utM)/\
    (f.restrict sub).Linear:=by
 rcases f.OkQ hq hs dep with aa|⟨U,sub,Qm,lin⟩
 .obtain ⟨a⟩:=aa
  exfalso
  obtain ⟨⟨k,den,p,pick⟩,bn⟩:=AJO.uBUs Yw (Finset.card_pos.mp (by omega)) EqX
  exact a.impossible p hq (by omega) Yw bn AJO pick.2.2
 .refine ⟨U,sub,Qm,AJO.restrict sub,Yw.restrict sub,?_,lin⟩
  exact choice.imp (fun g=>g.restrict sub) (fun ab=>ab.restrict sub)
end Wz
end
section
set_option maxHeartbeats 1550000
local notation "L₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K L₀
namespace Wz
variable {S:Finset K} {q:ℕ} {f:Wz S q}
theorem Linear.uBk5 (h:f.Linear) (hb:∀z∈S,f.b z≠0) (hn:S.Nonempty):
  f.BhS:=by
 obtain ⟨U,V,R,rn,e⟩:=h
 refine ⟨U^2,V^2,R*U,R*V,?_,?_⟩
 .obtain ⟨z,hz⟩:=hn
  by_cases u:U=0
  .have v:V≠0:=by
    intro vz
    have b:=e z hz
    rw[u,vz,mul_zero,zero_add,mul_zero] at b
    exact (mul_ne_zero (hb z hz) rn) b.symm
   exact Or.inr (Or.inl (pow_ne_zero _ v))
  .exact Or.inl (pow_ne_zero _ u)
 .intro z hz
  rw[show U^2+C (z^q)^4*V^2=(U+C (z^q)^2*V)^2 by
     rw[add_pow_char _ _ 2,mul_pow,<-pow_mul],
    pow_two (U+C (z^q)^2*V),<-mul_assoc,e z hz]
  ring
variable (f)
theorem M5R (AJO:f.BNf) (pa:udK.ueG S 84 f.a) (pb:udK.ueG S 84 (fun z=>f.H*f.b z)) (hq:q=1\/q=2) (hs:10000000000<=S.card)
  (flat:∀s:f.udK,(∀i,s.T i=0) ->
   ∃U:Finset K,∃sub:U⊆S,100000000<=U.card/\(f.restrict sub).BhS):
  ∃U:Finset K,∃sub:U⊆S,100000000<=U.card/\(f.restrict sub).BhS:=by
 by_cases dep:f.BhS
 .exact ⟨S,Finset.Subset.rfl,by omega,dep⟩
 obtain ⟨s,root⟩:=f.O4N dep
 by_cases h:∀i,s.T i=0
 .exact flat s h
 push Not at h
 obtain ⟨i,n⟩:=h
 obtain ⟨_,_,_,rows⟩:=AJO
 obtain ⟨U,sub,sz,lin⟩:=s.SOa root hq hs pa pb (fun z hz=>(rows z hz).1) i n
 exact ⟨U,sub,by omega,lin.uBk5 (fun z hz=>(rows z (sub hz)).1)
  (Finset.card_pos.mp (by omega))⟩
end Wz
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
section
namespace ProximityPrize.SubmissionBinaryLower.ucl
open Polynomial ubl ubY ucB ubQ
open ufC ube BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] LY
set_option maxHeartbeats 1950000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:Mt} {s:Ra D} {p q r:K[X]} {R T:E}
variable {A:Ym s p q R T}
variable {B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q}
section
open uby (Px)
noncomputable def Jn0 (A:Ym s p q R T)
  (B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q):ℤ:=
   4*Mb (ext A.AY2)+4*(2*Mb (ext (A.AZE B))+
    Mb (ext (A.AHp B)))+Mb (ext R)-
    5*Mb (ext (KT (A.WT B)))+
    4*(B.den.natDegree:ℤ)+10*((D.n0:ℤ)+(D.n1:ℤ))
structure FlN {D:Mt} (s:Ra D) where
 p:K[X]
 q:K[X]
 r:K[X]
 R:E
 T:E
 A:Ym s p q R T
 B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q
 input:AaX A r
 data:A.AFC B r
 variation:Jn0 A B<6*(D.n3:ℤ)+max (max (D.n3:ℤ) (uqW A B)) ((D.n3:ℤ)+uqW A B-Mb (ext (A.AHp B)))
 volume:2*Mb R+3*((ACN (C A.eta) B.num B.den).natDegree:ℤ)+
  2*(D.n0:ℤ)+2*(D.n1:ℤ)<=174500
 joint:4*(((D.gj 2).natDegree:ℤ)-(Px (D.gj 2)).natDegree)+
   6*((ACN (C A.eta) B.num B.den).natDegree:ℤ)+8*Mb R+
   8*((D.n0:ℤ)+(D.n1:ℤ))+
   12*((D.Mg:ℤ)-5242874+D.n0+D.n1)<=4194303+8*(D.n3:ℤ) \/
   8*((D.Mg:ℤ)-5242874+D.n0+D.n1)+
   6*(((D.gj 2).natDegree:ℤ)-(Px (D.gj 2)).natDegree)+
   6*((D.n0:ℤ)+(D.n1:ℤ))+6*Mb R+
   8*((ACN (C A.eta) B.num B.den).natDegree:ℤ)<=3145727+6*(D.n3:ℤ)
theorem M1Q (A9E:uqd s):Nonempty (FlN s):=by
 obtain ⟨p,q,r,R,T,A,B,input,On,gate,Ac6,Rl,KG,zero,_,SP,_⟩:=A9E
 obtain ⟨data⟩:=A.u4y B input.p0 input.bn r input.p2 input.q2 input.r2
  input.Tn zero input.norm input.width
 have var:=SP.variation
 have vol:=SP.volume
 have AY9:=SP.GWJ
 have cu:=u5t (A:=A) (B:=B) (r:=r)
 have cy:=umx (A:=A) (B:=B) (r:=r)
 unfold QY LV at cu
 unfold LV at cy
 rw[<-cu,<-uqq (A:=A) (B:=B) (r:=r),<-cy] at var
 rw[<-cy] at vol AY9
 obtain ⟨hg,hk,hy,hr,hd⟩:=utx data input.bn input.qn input.q2 input.width
 refine ⟨⟨p,q,r,R,T,A,B,input,data,?_,?_,?_⟩⟩
 .have t:2*Mb (udG p q r)+
    4*(Mb A.P+Mb B.next+((ACN (C A.eta) B.num B.den).natDegree:ℤ))+
    Mb R-5*(524288+(B.den.natDegree:ℤ))+4*(B.den.natDegree:ℤ)+
    10*((D.n0:ℤ)+(D.n1:ℤ))<6*(D.n3:ℤ)+max (max (D.n3:ℤ) (uqW A B)) ((D.n3:ℤ)+uqW A B-((ACN (C A.eta) B.num B.den).natDegree:ℤ)):=by
   apply (Int.cast_lt (R:=ℚ)).mp
   simp only[SV] at var
   push_cast at var ⊢
   rw[max_eq_right (show (0:ℚ)<=max (D.n3:ℚ) (uqW A B:ℚ) from (Nat.cast_nonneg _).trans (le_max_left _ _))] at var
   have hn3:(0:ℚ)<=(D.n3:ℚ):=Nat.cast_nonneg _
   linarith only[var,hn3]
  unfold Jn0
  rw[hy]
  linarith only[t,hg,hk,hy,hr,hd]
 .apply (Int.cast_le (R:=ℚ)).mp
  simp only[SV] at vol
  push_cast at vol ⊢
  exact vol
 .simp only[SV] at AY9
  rcases AY9 with h|h
  .left
   apply (Int.cast_le (R:=ℚ)).mp
   push_cast at h ⊢
   exact h
  .right
   apply (Int.cast_le (R:=ℚ)).mp
   push_cast at h ⊢
   exact h
end
section
noncomputable def CMc (a b G e:K[X]):=
  e^4*(a*b).derivative*LY^2+G^4*(a*b*LY).derivative
noncomputable def Dn9 (a b G e t:K[X]):=CMc a b G e^2*t^4
noncomputable def EYe (a b G e H t m:K[X]):=
  e^4*((C (LY.coeff 1))^2*a^4*G^8*H^4*m^4+
    (a*b).derivative*CMc a b G e*LY^2*t^4)
noncomputable def j47 (A:Ym s p q R T)
  (B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q):=
  A.Ow.next*(A.BGx B)^2
theorem O1z (data:A.AFC B r):j47 A B≠0:=
 mul_ne_zero A.Ow.next_ne (pow_ne_zero _ data.terminalCross_ne)
theorem SMz (data:A.AFC B r):
  (j47 A B)^2=(KT B.den)^4*(KT q)^2+
   (KT (A.WT B))^4*(ABB (udN D))^2:=by
 have qeq:KT q=A.Ow.next*(KT A.G)^2:=A.Ow.tX
 conv_rhs=>
  lhs
  rhs
  arg 1
  rw[qeq]
 have oe:ABB (udN D)=A.Ow.next*(KT A.Ow.den)^2:=A.Ow.odd_eq
 rw[j47,data.B07,oe,add_pow_char _ _ 2]
 rw[mul_pow A.Ow.next,add_pow_char _ _ 2]
 ring
theorem SMy (data:A.AFC B r) (input:AaX A r):
  KT (CMc (D.gj 2) (D.gj 1) (A.WT B) B.den)=
   (KT LY)^2*(j47 A B)^2:=by
 have n:KT LY≠0:=AXR (by intro h;have d:=ucP.udu;rw[h,natDegree_zero] at d;omega)
 have h:(ABB (udN D))^2=
   KT ((D.gj 2*D.gj 1)*LY).derivative/(KT LY)^2:=by
  change Ou (KT (D.gj 2*D.gj 1)/KT LY)=_
  rw[uv7 _ _ n,ufU,
   ufU,derivative_mul (g:=LY)]
  simp only[map_add,map_mul (KT)]
 rw[SMz data,h,CMc,<-input.q2]
 simp only[map_add,map_mul,map_pow]
 field_simp
 <;>ring
theorem SNf (data:A.AFC B r):
  A.AY2^2=KT (C (LY.coeff 1))*(KT (D.gj 2))^2*
   (KT (A.WT B))^4*data.direction^4+KT q*j47 A B*data.direction^2:=by
 have qeq:KT q=A.Ow.next*(KT A.G)^2:=A.Ow.tX
 have gam:KT (C (LY.coeff 1))=KT (C A.gamma)^4:=by
  rw[<-map_pow,<-C_pow,A.GUv]
 conv_rhs=>
  rhs
  lhs
  lhs
  rw[qeq]
 rw[data.LuA,add_pow_char _ _ 2,gam,j47]
 ring
theorem M4T (data:A.AFC B r):
  rho data=ext (KT B.den*A.AY2/(j47 A B*data.direction)):=by
 have fact:A.AZE B ^2*A.AHp B=j47 A B:=by
  rw[j47,Ym.AZE,Ym.AHp,mul_pow,
    mul_right_comm,<-B.factor]
 have e:KT B.den*(A.AZE B*A.BAv B)^4/
    (A.BAv B*data.S*A.AHp B)=KT B.den*A.AY2/(j47 A B*data.direction):=by
  rw[<-fact,Ym.BAv,Ym.AFC.S,data.det]
  field_simp[data.ASI,data.C6Z,data.BDp,A.ulL B]
 rw[<-e]
 simp only[rho,map_mul,map_pow,map_div₀]
end
section
private theorem K4 (e G P m M H l t a b d k j q F:E)
  (jn:j≠0) (dn:d≠0)
  (hl:H*l=M) (pm:P*m=t*l*d)
  (kd:k^2=b*a^2*G^4*d^4+q*j*d^2)
  (fd:F=P^4*(M^2*j^2)):
  (e*P)^4*(b^2*a^4*(G*P)^8*H^4*m^4+q^2*F*M^2*t^4)=
   (e*k/(j*d))^4*(F^2*t^4):=by
 have k4:k^4=b^2*a^4*G^8*d^8+q^2*j^2*d^4:=by
  rw[show k^4=(k^2)^2 by ring,kd,add_pow_char _ _ 2];ring
 have Kj:=congrArg (fun x:E=>x^4) pm
 rw[fd,<-hl,div_pow,mul_pow e k,k4]
 field_simp[jn,dn]
 linear_combination e^4*P^8*H^4*b^2*a^4*G^8*Kj
theorem Rsk (a b G e P:K[X]):
  CMc a b (G*P) (e*P)=P^4*CMc a b G e:=by
 unfold CMc
 ring
theorem SfS (data:A.AFC B r) (input:AaX A r)
  {G e H l t m P:K[X]} (pn:P≠0)
  (g:G=A.WT B*P) (e0:e=B.den*P)
  (hl:H*l=LY) (tn:t≠0)
  (pm:KT (P*m)=KT (t*l)*data.direction):
  Dn9 (D.gj 2) (D.gj 1) G e t≠0/\
   ext (KT (EYe (D.gj 2) (D.gj 1) G e H t m))=
    (rho data)^4*ext (KT (Dn9 (D.gj 2) (D.gj 1) G e t)):=by
 have dn:LY≠0:=by
  intro h
  have d:=ucP.udu
  rw[h,natDegree_zero] at d
  omega
 have jn:=O1z data
 have h:KT H*KT l=KT LY:=by rw[<-map_mul,hl]
 have fd:KT (CMc (D.gj 2) (D.gj 1) G e)=
   KT P^4*(KT LY^2*j47 A B^2):=by
  rw[g,e0,Rsk,map_mul,map_pow,SMy data input]
 constructor
 .have an:KT (CMc (D.gj 2) (D.gj 1) G e)≠0:=by
   rw[fd]
   exact mul_ne_zero (pow_ne_zero _ (AXR pn))
    (mul_ne_zero (pow_ne_zero _ (AXR dn)) (pow_ne_zero _ jn))
  have nt:CMc (D.gj 2) (D.gj 1) G e≠0:=by intro n;exact an (by rw[n,map_zero])
  exact mul_ne_zero (pow_ne_zero 2 nt) (pow_ne_zero 4 tn)
 .rw[M4T,<-map_pow,<-map_mul]
  apply congrArg ext
  rw[map_mul,map_mul] at pm
  have u:=K4 (KT B.den) _ _ _ _ _ _ _ _ _ _ _ _ _ _ jn data.BDp h pm
   (SNf data) fd
  rw[EYe,Dn9,<-input.q2]
  simp only[map_mul,map_add,map_pow]
  rw[<-map_mul KT B.den P,<-e0,<-map_mul KT (A.WT B) P,<-g] at u
  exact u
end
section
theorem SGv {k u w i v:ℤ} (ui:0<=i) (ku: -i<=k) (un:0<=u)
  (wu:w<=u+i) (neg:w<0 -> -w<=k)
  (vn:0<=v) (vu:v<=1) (sh:v=1->2<=u/\w<=0/\(w<0->1-w<=k))
  (so:w+4*v-3*i<=2*k):
  4*|k-u+w|+v<=4*k+4*u-w+10*i-6*v:=by
 by_cases z:0<=k-u+w
 .rw[abs_of_nonneg z];omega
 rw[abs_of_nonpos (le_of_not_ge z)]
 omega
theorem SGu {k u w i g h v:ℤ}
  (ui:0<=i) (ku: -i<=k) (un:0<=u)
  (wu:w<=2*u+i) (so:w+4*v-3*i<=2*k)
  (vn:0<=v) (iv:i+v<=1) (gp:0<g)
  (mn:min (4*(2*g-w-u)) (4*g-2*(u+i))<=4*h)
  (eq:0<h ->k=u-w) (L5:v=1 ->u%2=1):
  max v (2*u-w+2*i-4*v)<=4*k+4*u-w-4*g+10*i-6*v+4*max 0 h:=by
 apply max_le<;>omega
theorem Oir {kind:ZR} {n:lI}
  (pr:AIk kind n) (gp:0<n.Np)
  (rn:0<=2*n.Xq+n.RE):
  n.Np-n.W4<=2*(2*n.Xq+n.RE)+kind.lowAllowance:=by
 have ip:0<=kind.lowAllowance:=by cases kind<;>decide
 by_cases hc:n.ABa<n.Np
 .have eq:=(ukb pr gp hc).2.1
  have Kw:=pr.CQ7
  have sh:=pr.CLx
  have XC:=pr.XC
  have phi:=pr.BJv
  have co:=pr.Zd
  have d:=pr.AmH
  omega
 .have e:=(unb pr gp (le_of_not_gt hc)).2.2
  omega
theorem SGt (data:A.AFC B r) (x:L)
  {kind:ZR} {m:ℤ} (pr:AIk kind (data.pointNumbers x m))
  (hz:(data.pointNumbers x m).kU=0)
  (h1:rho data+1≠0):
  let n:=data.pointNumbers x m
  min (4*(2*n.Np-(n.Np-n.W4)-
   (2*n.Xq+n.RE)))
   (4*n.Np-2*(2*n.Xq+n.RE+kind.lowAllowance))
   <=4*ord x (rho data+1):=by
 let n:=data.pointNumbers x m
 have ea:ext (A6U data)≠0:=AWI
  (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (AXR B.ASI)
   (mul_ne_zero (pow_ne_zero _ (AXR (C_ne_zero.mpr A.AoP))) (AXR D.ucc)))
   (pow_ne_zero _ data.terminalZ_ne)) data.S_ne)
   (mul_ne_zero (pow_ne_zero _ data.terminalV_ne) (A.ulL B)))
 have eb:ext (B04 A B)≠0:=AWI
  (div_ne_zero (mul_ne_zero (AXR data.Ba0) (AXR A.Ow.ASI)) data.terminalCross_ne)
 have es:ext (A6U data)+ext (B04 A B)≠0:=by
  rw[<-uwA data]
  exact h1
 have hm:=ulG x ea eb es
 rw[<-uwA data] at hm
 have ⟨oa,ob⟩:=u2r data x
 change ord x (ext (A6U data))=n.kU+n.leading+
  2*(n.Np-3*n.Xq)+n.Akp-2*n.BmC-n.RE at oa
 change ord x (ext (B04 A B))=n.Np+n.AOs-n.ABa at ob
 have oa':ord x (ext (A6U data))=n.leading+2*n.Np-
   (n.Np-n.W4)-(2*n.Xq+n.RE):=by
  linarith only[oa,hz,pr.CNO,pr.BTx,pr.det_eq]
 rw[oa',ob] at hm
 change AIk kind n at pr
 have l:=pr.BL8
 have d:=pr.AmB
 have e:=pr.AmH
 have c:=pr.uiX
 have f:=pr.Zd
 dsimp only
 unfold n at*
 omega
end
section
noncomputable def Gbu (A:Ym s p q R T)
  (B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q) (x:L):ℤ:=
   4*ord x (ext A.AY2)+4*(2*ord x (ext (A.AZE B))+
    ord x (ext (A.AHp B)))+ord x (ext R)-
    5*ord x (ext (KT (A.WT B)))+
    4*ord x (ext (KT B.den))+10*oM D x-6*udQ D x
theorem SGq (data:A.AFC B r) (input:AaX A r) (x:L)
  (zero:ord x (ext (KT (A.WT B)))=0):
  |ord x ((rho data)^4)|+udQ D x<=Gbu A B x:=by
 obtain ⟨kind,AGx⟩:=ujT D input.Kw x
 obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
  input.Tn input.norm input.width input.Kw input.ADn x AGx
 obtain ⟨_,ai,av⟩:=AGx.site_values
 let n:=data.pointNumbers x m
 change AIk kind n at pr
 change n.Np=0 at zero
 have si:=u6G data input AGx pr
 obtain ⟨_,_,_,wu,neg,sh⟩:=ul6 pr zero
 have bound:=SGv si.ii si.k si.rn wu neg si.vn (by linarith only[si.iv,si.ii]) sh
   (by linarith only[si.so,si.bn])
 have zd:=pr.BFv
 have o:=EqF data x m pr
 dsimp only at o
 rw[Vj x (CW2 data),o,Gbu,ai,av]
 change |((4:ℕ):ℤ)*(n.kU+n.tE-
  (2*n.Xq+n.RE)+(n.Np-n.W4))|+kind.threeCredit<=
  4*n.tE+4*(2*n.Xq+n.RE)+n.W4-
   5*n.Np+4*n.kU+10*kind.lowAllowance-6*kind.threeCredit
 clear * - bound zd zero
 have K6:=le_abs_self (n.tE-(2*n.Xq+n.RE)+
   (n.Np-n.W4))
 have K5:=neg_le_abs (n.tE-(2*n.Xq+n.RE)+
   (n.Np-n.W4))
 rw [<-le_sub_iff_add_le,abs_le]
 dsimp only [n] at bound zd zero K6 K5 ⊢
 constructor<;>omega
theorem SGr (data:A.AFC B r) (input:AaX A r) (x:L)
  (nz:ord x (ext (KT (A.WT B)))≠0)
  (sn:(rho data)^4+1≠0):
  max (udQ D x) (upo A B x)<=Gbu A B x+max 0 (ord x ((rho data)^4+1)):=by
 obtain ⟨kind,AGx⟩:=ujT D input.Kw x
 obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
  input.Tn input.norm input.width input.Kw input.ADn x AGx
 obtain ⟨_,ai,av⟩:=AGx.site_values
 let n:=data.pointNumbers x m
 change AIk kind n at pr
 change n.Np≠0 at nz
 have si:=u6G data input AGx pr
 have gp:=lt_of_le_of_ne pr.Awx (Ne.symm nz)
 have sw:=Oir pr gp si.rn
 have pw:(rho data)^4+1=(rho data+1)^4:=by
  rw[show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,one_pow]
 have h1:rho data+1≠0:=by
  intro e
  exact sn (by rw[pw,e,zero_pow (by decide:4≠0)])
 have hz:n.kU=0:=pr.A3N.resolve_left nz
 have mn:=SGt data x pr hz h1
 have so:=si.so
 have vn:=si.vn
 have bn:=si.bn
 have bound:=SGu (v:=kind.threeCredit) si.ii si.k si.rn sw
  (by linarith only[so,vn,bn]) vn si.iv gp mn
 have CRy (h:0<ord x (rho data+1)):ord x (rho data)=0:=by
  have e:(1:EL)+(rho data+1)=rho data:=by
   rw[add_comm 1,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have eq:=uiJ x (one_ne_zero:(1:EL)≠0) h1 (by simpa only [ord_one] using h)
  rw[e,ord_one] at eq
  exact eq.2
 have o:=EqF data x m pr
 change ord x (rho data)=n.kU+n.tE-
  (2*n.Xq+n.RE)+(n.Np-n.W4) at o
 have K9:kind.threeCredit=1 ->(2*n.Xq+n.RE)%2=1:=by
  intro hv;have hn:=pr.BO2;cases kind<;>try (norm_num [ZR.threeCredit] at hv)
  norm_num [ZR.isNode,gp] at hn;omega
 specialize bound (by intro h;have:=CRy h;unfold n at*;omega) K9
 unfold upo uhd
 rw[Gbu,ai,av,pw,Vj x h1]
 change max kind.threeCredit (if n.Np=0 then 0 else max 0
   (2*(2*n.Xq+n.RE)-(n.Np-n.W4)+
   2*kind.lowAllowance-4*kind.threeCredit))<=4*n.tE+4*(2*n.Xq+n.RE)+n.W4-
   5*n.Np+4*n.kU+10*kind.lowAllowance-6*kind.threeCredit+
    max 0 (((4:ℕ):ℤ)*ord x (rho data+1))
 unfold n at*
 omega
end
section
noncomputable def u5S (G:K[X]) (P:EL) (x:L):ℤ:=
  if ord x (ext (KT G))=0 then -|ord x P| else max 0 (ord x (P+1))
def u3h (G:K[X]) (P:EL):Prop:=
 P≠0/\(P+1≠0 ->∃ A:Finset L,∀ S:Finset L,A⊆S ->0<∑ x∈S,u5S G P x)
theorem RTD (data:A.AFC B r) (input:AaX A r) (x:L):
 udQ D x+upo A B x-ord x (ext (A.AHp B))<=max (udQ D x) (upo A B x):=by
  obtain ⟨kind,AGx⟩:=ujT D input.Kw x
  obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
   input.Tn input.norm input.width input.Kw input.ADn x AGx
  let n:=data.pointNumbers x m
  change AIk kind n at pr
  have he:=pr.A7M
  change udQ D x+upo A B x-n.RE<=_
  by_cases hz:n.Np=0
  .have hu:upo A B x=0:=by unfold upo uhd;exact if_pos hz
   clear * - hu he;omega
  obtain ⟨_,_,hv⟩:=AGx.site_values
  have gp:=lt_of_le_of_ne pr.Awx (Ne.symm hz)
  have h:kind.threeCredit<=n.RE:=by
   have hn:=pr.BO2
   clear * - hn gp he
   cases kind<;>norm_num [ZR.isNode,ZR.threeCredit,gp] at* <;>omega
  rw[hv]
  clear * - h;omega
theorem SGw (data:A.AFC B r) (input:AaX A r)
  (var:Jn0 A B<6*(D.n3:ℤ)+max (max (D.n3:ℤ) (uqW A B)) ((D.n3:ℤ)+uqW A B-Mb (ext (A.AHp B)))):
  u3h (A.WT B) ((rho data)^4):=by
 refine ⟨pow_ne_zero _ (CW2 data),?_⟩
 intro sn
 let g:=ext (KT (A.WT B))
 let rv:=ext R
 let k:=ext A.AY2
 let d:=ext (A.AZE B)
 let y:=ext (A.AHp B)
 let e:=ext (KT B.den)
 let U:=(AAa g ∪ AAa rv) ∪
  (AAa k ∪ AAa d) ∪ (AAa y ∪ AAa e) ∪ uil D
 refine ⟨U,?_⟩
 intro S hs
 have sg:AAa g ⊆ S:=Finset.Subset.trans (by intro x hx;simp[U,hx]) hs
 have sr:AAa rv ⊆ S:=Finset.Subset.trans (by intro x hx;simp[U,hx]) hs
 have sk:AAa k ⊆ S:=Finset.Subset.trans (by intro x hx;simp[U,hx]) hs
 have sd:AAa d ⊆ S:=Finset.Subset.trans (by intro x hx;simp[U,hx]) hs
 have sy:AAa y ⊆ S:=Finset.Subset.trans (by intro x hx;simp[U,hx]) hs
 have se:AAa e ⊆ S:=Finset.Subset.trans (by intro x hx;simp[U,hx]) hs
 have jJ (x:L) (_:x∈S):
   max (udQ D x) (upo A B x)<=Gbu A B x+u5S (A.WT B) ((rho data)^4) x:=by
  unfold u5S
  split
  .rename_i h
   rw[upo,uhd,if_pos h]
   have a:=SGq data input x h
   have b:0<=udQ D x:=by unfold udQ;split<;>decide
   omega
  .rename_i h
   exact SGr data input x h sn
 have K7:=Finset.sum_le_sum jJ
 have av:=umP D S
 have cv:=uo9 D input.Kw S (Finset.subset_union_right.trans hs)
 have ed:Mb e=(B.den.natDegree:ℤ):=by
  rw[show e=ext (KT B.den) from rfl,uec _ _ (AXR B.ASI),
   AAJ]
 have ov (x:L) (_:x∈S):udQ D x+upo A B x-ord x y<=max (udQ D x) (upo A B x):=RTD data input x
 have K2:=Finset.sum_le_sum ov
 rw[Finset.sum_sub_distrib,Finset.sum_add_distrib,yA y S sy] at K2
 have sm:=le_trans (max_le (max_le
    (Finset.sum_le_sum (s:=S) (fun x _=>le_max_left (udQ D x) (upo A B x)))
    (Finset.sum_le_sum (s:=S) (fun x _=>le_max_right (udQ D x) (upo A B x)))) K2) K7
 rw[GAl A B S sg,cv] at sm
 change max (max (D.n3:ℤ) (uqW A B)) ((D.n3:ℤ)+uqW A B-Mb (ext (A.AHp B)))<=∑ x∈S,(4*ord x k+4*(2*ord x d+ord x y)+ord x rv-
   5*ord x g+4*ord x e+10*oM D x-6*udQ D x+
   u5S (A.WT B) ((rho data)^4) x) at sm
 simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,
   Finset.sum_add_distrib,<-Finset.mul_sum,
   yA g S sg,yA rv S sr,yA k S sk,
   yA d S sd,yA y S sy,yA e S se] at sm
 change 4*Mb k+4*(2*Mb d+Mb y)+Mb rv-
    5*Mb g+4*(B.den.natDegree:ℤ)+10*((D.n0:ℤ)+(D.n1:ℤ))<6*(D.n3:ℤ)+max (max (D.n3:ℤ) (uqW A B)) ((D.n3:ℤ)+uqW A B-Mb (ext (A.AHp B))) at var
 push_cast at av
 linarith only[sm,ed,var,av,cv]
end
section
private theorem K3 (G:K[X]) (P Q:EL) (pn:P≠0) (qn:Q≠0)
  (ps:P+1≠0) (qs:Q+1≠0) (n:P+Q≠0) (x:L)
  (oY:ord x (ext (KT G))≠0 ->
    ord x P=ord x Q/\ord x (P+1)=ord x (Q+1)):
  u5S G P x+u5S G Q x<=2*ord x (P+Q)-ord x P-ord x Q:=by
 have t:=ulG x pn qn n
 unfold u5S
 by_cases z:ord x (ext (KT G))=0
 .rw[ite_eq_left z,ite_eq_left z]
  have a:=neg_abs_le (ord x P)
  have b:=neg_abs_le (ord x Q)
  have c:=le_abs_self (ord x P)
  have d:=le_abs_self (ord x Q)
  omega
 rw[ite_eq_right z,ite_eq_right z]
 obtain ⟨pq,pq1⟩:=oY z
 have eq:P+1+(Q+1)=P+Q:=by rw[add_add_add_comm,CharTwo.add_self_eq_zero,add_zero]
 have s:=ulG x ps qs (show P+1+(Q+1)≠0 by rw[eq];exact n)
 rw[eq] at s
 by_cases v:0<ord x (P+1)
 .have e:(1:EL)+(P+1)=P:=by
   rw[add_comm 1,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have g:=uiJ x (one_ne_zero:(1:EL)≠0) ps (by simpa only [ord_one] using v)
  rw[e,ord_one] at g
  omega
 omega
theorem SGs {G:K[X]} {P Q:EL} (p:u3h G P) (q:u3h G Q)
  (d:Mb P=Mb Q)
  (m:P+1=0↔Q+1=0)
  (oY:∀x:L,ord x (ext (KT G))≠0 ->
    ord x P=ord x Q/\ord x (P+1)=ord x (Q+1)):
  P=Q:=by
 by_cases ps:P+1=0
 .exact add_right_cancel (ps.trans (m.mp ps).symm)
 have qs:Q+1≠0:=mt m.mpr ps
 by_contra neq
 have n:P+Q≠0:=fun h=>neq ((eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _))
 obtain ⟨A,pa⟩:=p.2 ps
 obtain ⟨B,pb⟩:=q.2 qs
 let S:=A ∪ B ∪ (AAa P ∪ AAa Q ∪ AAa (P+Q))
 have p1:=pa S (by intro x hx;simp[S,hx])
 have p2:=pb S (by intro x hx;simp[S,hx])
 have sp:AAa P ⊆ S:=by intro x hx;simp[S,hx]
 have sq:AAa Q ⊆ S:=by intro x hx;simp[S,hx]
 have sr:AAa (P+Q) ⊆ S:=by intro x hx;simp[S,hx]
 have bound:=Finset.sum_le_sum (s:=S) (fun x _=>K3 G P Q p.1 q.1 ps qs n x (oY x))
 rw[Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_sub_distrib,
   <-Finset.mul_sum,yA P S sp,yA Q S sq,
   yA (P+Q) S sr] at bound
 have low:=ukm n
 omega
end
end ProximityPrize.SubmissionBinaryLower.ucl
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.Mt
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.Ra uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:Mt}
attribute [local irreducible] LY
set_option maxHeartbeats 1550000
namespace Wz
open Matrix
variable {S:Finset K} {q:ℕ} (f:Wz S q)
noncomputable section
namespace udK
variable {f} (s:f.udK)
section
def G07 (a b l A:K[X]):Prop:=
 (¬ A^3∣a*b*l^3) \/
 a.natDegree+b.natDegree+2*l.natDegree<3*A.natDegree \/
 ∃E:K[X],E≠0/\l∣b*E/\(a.natDegree+b.natDegree+l.natDegree+E.natDegree<3*A.natDegree \/
   a.natDegree+b.natDegree+3*E.natDegree<3*A.natDegree+l.natDegree)
structure HZM:Prop where
 dd:s.D.natDegree+4*(2097152-f.H.natDegree)<=(2*min 679227 (654562+(2097152-f.H.natDegree)))
 ud:∀i,(s.U i).natDegree+4*(2097152-f.H.natDegree)<=2097148+(2*min 679227 (654562+(2097152-f.H.natDegree)))
 vd:∀i,(s.V i).natDegree+4*(2097152-f.H.natDegree)<=4194300+(2*min 679227 (654562+(2097152-f.H.natDegree)))
 Yw:∀z∈S,∀r:f.ARE,G07 (f.a z) (f.b z) r.l (Px (f.a z))
structure AXl where
 mass:s.HZM
 t:K[X]
 dn:s.D=t^2
 h:Fin 2 ->K[X]
 flat:∀ i,s.u i=(h i)^2
 κ:K[X]
 kd:κ.natDegree<=0
 mh:hasseDeriv 2 LY=κ*LY.derivative
theorem uux (h60:s.HZM) (t:K[X]) (de:s.D=t^2) (flat:∀i,s.T i=0):
  Nonempty s.AXl:=by
 obtain ⟨κ,kd,mh⟩:=u7l
 have sq (i:Fin 2):∃h:K[X],s.u i=h^2:=by
  apply (uiP _).mp
  have e:=flat i
  rw[T,de,derivative_mul,uc9,zero_mul,zero_add] at e
  exact (mul_eq_zero.mp e).resolve_left (de ▸ s.dn)
 choose h hh using sq
 exact ⟨⟨h60,t,de,h,hh,κ,kd,mh⟩⟩
namespace AXl
variable {s} (g:s.AXl)
def hz (z:K):=part g.h (C (z^q))
def nz (z:K):=g.t*f.msg z+f.H*g.hz z
theorem tn:g.t≠0:=by
 intro h
 exact s.dn (by rw[g.dn,h,zero_pow (by decide:2≠0)])
theorem td:g.t.natDegree<=728352:=by
 have b:=g.mass.dd
 rw[g.dn,natDegree_pow] at b
 omega
theorem Doz (z:K):s.uz z=(g.hz z)^2:=by
 rw[uz,hz,part,part,g.flat,g.flat,ABF,add_pow_char _ _ 2,mul_pow]
theorem Gcv (z:K):part s.U (C (z^q)^2)=(g.nz z)^2:=by
 rw[s.Ha7,g.dn,show part s.u (C (z^q)^2)=(g.hz z)^2 from g.Doz z,
  nz,add_pow_char (g.t*f.msg z) (f.H*g.hz z) 2,mul_pow,mul_pow,msg]
theorem H9O:g.t.natDegree+2*(2097152-f.H.natDegree)<=684200:=by
 have b:=g.mass.dd
 rw[g.dn,natDegree_pow] at b
 omega
theorem RTb:2*g.t.natDegree+3*(2097152-f.H.natDegree)<=1334000:=by
 have b:=g.mass.dd
 rw[g.dn,natDegree_pow] at b
 omega
theorem nd (z:K):2*(g.nz z).natDegree+3*(2097152-f.H.natDegree)<=3431148:=by
 have u:=g.mass.ud
 have b:=EXH (n:=3431148-3*(2097152-f.H.natDegree)) (A:=s.U)
  (fun i=>by have:=u i;omega) (z^q) 2
 rw[g.Gcv,natDegree_pow] at b
 have:=f.hd
 omega
theorem FWJ (r:f.ARE):r.l.natDegree=2097152-f.H.natDegree:=by
 have ln:r.l≠0:=by intro e;exact ARA (by rw[<-r.hl,e,mul_zero])
 have hd:=congrArg natDegree r.hl
 rw[natDegree_mul f.hn ln,udu] at hd
 omega
include g in
theorem W60 (r:f.ARE) (i:Fin 2):
  (s.W i).natDegree+5*r.l.natDegree<=721516:=by
 have lo:=r.ld
 rw[FWJ r] at lo ⊢
 by_cases n:s.W i=0
 .rw[n,natDegree_zero];omega
 have d:=congrArg natDegree (s.D4E i)
 rw[natDegree_mul (pow_ne_zero _ f.hn) n,natDegree_pow] at d
 have b:=natDegree_add_le ((s.U i)^2) (s.D*s.V i)
 rw[natDegree_pow] at b
 have b2:=natDegree_mul_le (p:=s.D) (q:=s.V i)
 have u:=g.mass.ud i
 have v:=g.mass.vd i
 have dd:=g.mass.dd
 have:=f.hu
 omega
theorem LH6 (z:K):
  s.wz z=f.H*(g.hz z)^4+g.t^2*s.vz z:=by
 rw[s.Ftl,g.Doz,g.dn,<-pow_mul]
theorem HXq (z:K):
  f.H^3*s.wz z=(g.nz z)^4+g.t^2*part s.V (C (z^q)^4):=by
 rw[show (g.nz z)^4=((g.nz z)^2)^2 by ring,<-g.Gcv,<-g.dn]
 rw[wz,part,part,part,ABF,add_pow_char _ _ 2,mul_pow,<-pow_mul]
 linear_combination s.D4E 0+C (z^q)^4*s.D4E 1
end AXl
end
section
theorem Rru (κ P t V e n:K[X]) (kd:κ.natDegree<=0)
  (mh:hasseDeriv 2 LY=κ*LY.derivative)
  (h:LY^3*P=n^4+t^2*e^4*V) (vd:V.natDegree+3*e.natDegree<=5528300)
  (pn:L κ P≠0):(L κ P).natDegree+763156<=2*t.natDegree+e.natDegree:=by
 have E:=congrArg natDegree (Odc κ LY P t V e n mh h)
 rw[natDegree_mul (pow_ne_zero _ ARA) pn,natDegree_pow,udu] at E
 let R:=t^2*e^4*V
 have rd:R.natDegree<=2*t.natDegree+5528300+e.natDegree:=by
  have d:=natDegree_mul_le (p:=t^2*e^4) (q:=V)
  have d':=natDegree_mul_le (p:=t^2) (q:=e^4)
  rw[natDegree_pow,natDegree_pow] at d'
  unfold R
  omega
 have ld:(L κ R).natDegree<=R.natDegree:=by
  refine (natDegree_add_le _ _).trans (max_le ((Polynomial.natDegree_hasseDeriv_le R 2).trans (Nat.sub_le _ _)) ?_)
  have d:=natDegree_mul_le (p:=κ) (q:=R.derivative)
  have dd:=natDegree_derivative_le R
  omega
 have dd:=natDegree_derivative_le R
 have dn:=natDegree_derivative_le LY
 have d:=natDegree_add_le (LY*L κ R) (LY.derivative*R.derivative)
 have a:=natDegree_mul_le (p:=LY) (q:=L κ R)
 have b:=natDegree_mul_le (p:=LY.derivative) (q:=R.derivative)
 rw[udu] at dn a
 change 4*2097152+(L κ P).natDegree=(LY*L κ R+LY.derivative*R.derivative).natDegree at E
 omega
theorem OjM (t B H N y h zz:K[X])
  (m1:H^2∣zz+(H*B*y).derivative) (e:N=t*y+H*h)
  (td:2*t.natDegree+3*(2097152-H.natDegree)<=1334000) (bd:B.natDegree<=375730)
  (hd:1985101<=H.natDegree) (hu:H.natDegree<=2097152)
  (nd:2*N.natDegree+3*(2097152-H.natDegree)<=3431148) (zd:zz.natDegree+(2097152-H.natDegree)<=3521454)
  (K8:zz.derivative=0):
  ∃R:K[X],R.derivative=0/\H^2*R=t^2*zz+(H*B*t*N).derivative/\t∣R+t.derivative*B*h/\
   (R≠0 ->2*R.natDegree+(2097152-H.natDegree)+147<=2*t.natDegree):=by
 obtain ⟨P,ep⟩:=m1
 have hn:H≠0:=by intro k;rw[k,natDegree_zero] at hd;omega
 have eq:H^2*((t*(B*h)).derivative+t^2*P)=t^2*zz+(H*B*t*N).derivative:=by
  rw[e,show H*B*t*(t*y+H*h)=t^2*(H*B*y)+H^2*(t*(B*h)) by ring,derivative_add,
   derivative_mul (f:=t^2),uc9,zero_mul,zero_add,derivative_mul (f:=H^2),
   uc9,zero_mul,zero_add]
  linear_combination -t^2*ep
 let R:=(t*(B*h)).derivative+t^2*P
 refine ⟨R,?_,eq,?_,?_⟩
 .have flat:P.derivative=0:=by
   have de:=congrArg derivative ep
   rw[derivative_add,K8,ukK,derivative_mul,
    uc9,zero_mul,zero_add,zero_add] at de
   exact (mul_eq_zero.mp de.symm).resolve_left (pow_ne_zero _ hn)
  unfold R
  rw[derivative_add,ukK,derivative_mul,uc9,
   flat,mul_zero,zero_mul,zero_add,zero_add]
 .refine ⟨(B*h).derivative+t*P,?_⟩
  unfold R
  rw[derivative_mul]
  linear_combination t.derivative*B*h*CharTwo.two_eq_zero (R:=K[X])
 .intro rn
  change H^2*R=_ at eq
  have d:=congrArg natDegree eq
  rw[natDegree_mul (pow_ne_zero _ hn) rn,natDegree_pow] at d
  have a:=natDegree_add_le (t^2*zz) (H*B*t*N).derivative
  have b:=natDegree_mul_le (p:=t^2) (q:=zz)
  rw[natDegree_pow] at b
  have c:=natDegree_derivative_le (H*B*t*N)
  have v:=natDegree_mul_le (p:=H*B*t) (q:=N)
  have w:=natDegree_mul_le (p:=H*B) (q:=t)
  have x:=natDegree_mul_le (p:=H) (q:=B)
  omega
namespace AXl
variable {s} (g:s.AXl) (r:f.ARE)
def Mz (z:K):=L g.κ (r.l*s.wz z)
theorem md (z:K) (mn:g.Mz r z≠0):(g.Mz r z).natDegree+763156<=2*g.t.natDegree+r.l.natDegree:=by
 refine Rru g.κ _ g.t (part s.V (C (z^q)^4)) r.l (r.l*g.nz z)
  g.kd g.mh ?_ ?_ mn
 swap
 .rw[FWJ r]
  have v:=EXH (n:=5528300-3*(2097152-f.H.natDegree)) (A:=s.V)
   (fun i=>by have:=g.mass.vd i;omega) (z^q) 4
  have:=f.hd
  omega
 rw[<-r.hl]
 linear_combination r.l^4*g.HXq z
theorem Oh3 (z:K) (hz:z∈S):
  g.t^2∣f.a z*g.Mz r z+r.l*f.b z*g.t.derivative^2*(g.hz z)^2:=by
 obtain ⟨k,e⟩:=s.Ci7 z hz
 rw[g.dn,g.Doz] at e
 have eq:r.l*s.wz z=LY*(g.hz z)^4+g.t^2*(r.l*s.vz z):=by
  rw[g.LH6,<-r.hl]
  ring
 refine ⟨f.a z*L g.κ (r.l*s.vz z)+g.t.derivative^2*r.l*k,?_⟩
 rw[Mz,eq,OiC _ _ _ _ _ _ g.mh]
 linear_combination g.t.derivative^2*r.l*e
theorem Mvt (z:K) (hz:z∈S):
  ∃R:K[X],R.derivative=0/\f.H^2*R=g.t^2*r.M1 z+(f.H*f.b z*g.t*g.nz z).derivative/\
    f.a z*f.b z*g.Mz r z=r.l*R^2:=by
 obtain ⟨R,rf,main,⟨j,je⟩,rd⟩:=OjM g.t (f.b z) f.H (g.nz z) (f.msg z) (g.hz z)
  (r.M1 z) (r.m1 z hz) rfl g.RTb (f.bd z hz) f.hd f.hu (g.nd z) (r.ErD z hz).2.1 (r.Itz z hz)
 refine ⟨R,rf,main,?_⟩
 have dvd:g.t^2∣f.a z*f.b z*g.Mz r z+r.l*R^2:=by
  obtain ⟨k,ke⟩:=g.Oh3 r z hz
  refine ⟨f.b z*k+r.l*j^2,?_⟩
  have js:=congrArg (fun x:K[X]=>x^2) je
  rw[add_pow_char _ _ 2] at js
  linear_combination f.b z*ke+r.l*js-r.l*(g.t.derivative*f.b z*g.hz z)^2*CharTwo.two_eq_zero (R:=K[X])
 by_cases pos:0<g.t.natDegree
 .have low:(f.a z*f.b z*g.Mz r z+r.l*R^2).natDegree<(g.t^2).natDegree:=by
   rw[natDegree_pow]
   apply lt_of_le_of_lt (natDegree_add_le _ _) (max_lt _ _)
   .by_cases mn:g.Mz r z=0
    .rw[mn,mul_zero,natDegree_zero];omega
    have m:=g.md r z mn
    have sup:=f.support z hz
    have eu:=FWJ r
    have a:=natDegree_mul_le.trans (Nat.add_le_add (f.ad z hz) (f.bd z hz))
    have bh:=f.bd z hz
    have ab:=natDegree_mul_le (p:=f.a z) (q:=f.b z)
    have b:=natDegree_mul_le (p:=f.a z*f.b z) (q:=g.Mz r z)
    omega
   .by_cases rn:R=0
    .rw[rn,zero_pow (by decide:2≠0),mul_zero,natDegree_zero];omega
    have a:=rd rn
    have b:=natDegree_mul_le (p:=r.l) (q:=R^2)
    rw[natDegree_pow] at b
    have:=FWJ r
    omega
  have e:f.a z*f.b z*g.Mz r z+r.l*R^2=0:=
   Classical.byContradiction fun n=>(not_lt.mpr (natDegree_le_of_dvd dvd n)) low
  exact (eq_neg_of_add_eq_zero_left e).trans (CharTwo.neg_eq _)
 .have mn:g.Mz r z=0:=by by_contra n;have:=g.md r z n;have:=r.ld;omega
  have rn:R=0:=by by_contra n;have:=rd n;omega
  rw[mn,rn,zero_pow (by decide:2≠0),mul_zero,mul_zero]
end AXl
end
end udK
end
end Wz
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
end UnitGroupOfFourthSquareR47
