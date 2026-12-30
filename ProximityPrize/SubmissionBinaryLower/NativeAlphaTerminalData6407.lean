import ProximityPrize.SubmissionBinaryLower.GroupOfNativeAlphaCompanion6407
import ProximityPrize.SubmissionBinaryLower.FirstOrder41
import ProximityPrize.SubmissionBinaryLower.TerminalCompanion6407
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Ym
open Polynomial ubl ubY ubY.Mt
open ucP ucB
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 850000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
local notation (priority := high) "X" => Polynomial.X
attribute [local irreducible] LY
variable {D:Mt} {s:Ra D} {p q:K[X]} {R T:E}
private theorem nz (p:K[X]) (pn:p≠0):KT p≠0:=
 fun z=>pn ((IsFractionRing.injective K[X] E) (by simpa using z))
private theorem Mn:KT LY≠0:=nz _ (fun z=>by
 have h:=udu
 rw[z,natDegree_zero] at h
 omega)
theorem FWo (A:Ym s p q R T) (bn:D.gj 1≠0)
  (width:D.Mg+1-5*wY+2*(D.n0+D.n1)<531403):
  A.Q≠0/\Mb A.Q=1048576+Mb (ABB A.Ow.next):=by
 let M:=KT LY
 let lam:=KT (C (LY.coeff 1))
 let f:=A.Ow.next
 let u:=ABB f
 have un:u≠0:=A.FD2
 have fn:f≠0:=A.Ow.next_ne
 have ln:lam≠0:=nz _ (C_ne_zero.mpr ue4.2.1)
 have eq:A.Q^2=lam*f+M*u^2:=by
  change Ou (M*f)=_
  rw[ugO]
  change Ou (KT LY)*f+M*u^2=_
  rw[ufU,ue4.1]
 have ed:Mb (lam*f)=Mb f:=by
  rw[uc8 ln fn]
  dsimp only[lam]
  rw[AAJ,natDegree_C,Nat.cast_zero,zero_add]
 have ud:Mb (M*u^2)=2097152+2*Mb u:=by
  rw[uc8 Mn (pow_ne_zero _ un),udA un]
  rw[AAJ,udu]
  rfl
 have EzP:=G3J bn
 have fa:udN D=f^2*KT A.Y:=A.Ow.factor
 have yn:KT A.Y≠0:=nz _ (uic (c:=C A.eta) A.Ow.coprime).ne_zero
 rw[fa,uc8 (pow_ne_zero _ fn) yn,udA fn,AAJ] at EzP
 have K3:=A.STw bn
 change -((D.n0+D.n1:ℕ):ℤ)<=Mb u at K3
 have lo:=D.ARc
 change 5242875<=D.Mg+1 at lo
 change D.Mg+1-5242875+2*(D.n0+D.n1)<531403 at width
 have step:Mb (lam*f)<Mb (M*u^2):=by
  rw[ed,ud]
  omega
 have h:=usV (mul_ne_zero ln fn) (mul_ne_zero Mn (pow_ne_zero _ un)) step
 have qn:A.Q≠0:=fun z=>h.1 (by rw[<-eq,z,zero_pow (by decide)])
 have dd:=h.2
 rw[<-eq,udA qn,ud] at dd
 refine ⟨qn,?_⟩
 change Mb A.Q=1048576+Mb u
 omega
theorem uln (A:Ym s p q R T)
  (B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q)
  (bn:D.gj 1≠0) (width:D.Mg+1-5*wY+2*(D.n0+D.n1)<531403):
  A.WT B≠0/\(A.WT B).natDegree=524288+B.den.natDegree:=by
 obtain ⟨qn,eq⟩:=A.FWo bn width
 have e:A.Q=B.next*(KT (A.WT B))^2:=B.tX
 have gn:A.WT B≠0:=fun z=>qn (by rw[e,z,map_zero,zero_pow (by decide),mul_zero])
 have qd:=congrArg Mb e
 rw[uc8 B.next_ne (pow_ne_zero _ (nz _ gn)),
  udA (nz _ gn),AAJ] at qd
 have od:=congrArg Mb B.odd_eq
 rw[uc8 B.next_ne (pow_ne_zero _ (nz _ B.ASI)),
  udA (nz _ B.ASI),AAJ] at od
 exact ⟨gn,by omega⟩
theorem M4z (A:Ym s p q R T)
  (bn:D.gj 1≠0) (qn:q≠0) (Rn:R≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative) (q2:q^2=(D.gj 2*D.gj 1).derivative)
  (width:D.Mg+1-5*wY+2*(D.n0+D.n1)<531403):
  let a:ℤ:=(D.gj 2).natDegree
  let t:ℤ:=(D.Mg:ℤ)-5242874
  let d1:=Mb A.Ow.next
  let dy:ℤ:=A.Ow.den.natDegree
  let fo:=Mb (ABB A.Ow.next)
  let phi:=Mb (ABB (udN D))
  let e:=max 0 (Mb (iV s)-wY)
  let x:=a+Mb R+fo-d1-dy
  2*x<=t-2\/4*x<=2*(a+t-phi)-e-7:=by
 let a:=KT (D.gj 2)
 let v:=iV s
 let AUl:=KT p/KT q
 let γ:=KT (C A.gamma)
 let G:=KT A.G
 let left:=ABB (a*v)
 let right:=ABB (a*AUl)
 let term:=γ*a*R/(A.Ow.next*G)*A.Q
 have eq:left=right+term:=(A.G3e qn).2
 have sum:term=left+right:=by rw[eq,add_comm right term,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have an:=nz _ D.ucc
 have γn:=nz _ (C_ne_zero.mpr A.AoP)
 have gn:G≠0:=by
  have e:KT q=A.Ow.next*G^2:=A.Ow.tX
  intro z
  exact nz _ qn (by rw[e,z,zero_pow (by decide),mul_zero])
 obtain ⟨Qn,Qd⟩:=A.FWo bn width
 have tn:term≠0:=mul_ne_zero (div_ne_zero (mul_ne_zero (mul_ne_zero γn an) Rn)
  (mul_ne_zero A.Ow.next_ne gn)) Qn
 have dg:=A.Fli bn qn q2 width
 have td:Mb term=524288+((D.gj 2).natDegree:ℤ)+Mb R+
   Mb (ABB A.Ow.next)-Mb A.Ow.next-A.Ow.den.natDegree:=by
  unfold term
  rw[uc8 (div_ne_zero (mul_ne_zero (mul_ne_zero γn an) Rn)
   (mul_ne_zero A.Ow.next_ne gn)) Qn,
   ufz (mul_ne_zero (mul_ne_zero γn an) Rn) (mul_ne_zero A.Ow.next_ne gn),
   uc8 (mul_ne_zero γn an) Rn,uc8 γn an,
   uc8 A.Ow.next_ne gn,Qd]
  dsimp only[γ,a,G]
  rw[AAJ,AAJ,AAJ,natDegree_C,dg]
  push_cast
  ring
 have w:(wY:ℤ)=1048575:=by decide
 have On:ABB (udN D)≠0:=by
  rw[A.Ow.odd_eq]
  exact mul_ne_zero A.Ow.next_ne (pow_ne_zero 2 (nz _ A.Ow.ASI))
 have leftB (ln:left≠0):2*Mb left<=(D.Mg:ℤ)-4*wY:=by
  have ld:left^2=KT ((D.Pj 2).comp (X^2)):=us8 s 2
  have h:=congrArg Mb ld
  rw[udA ln,AAJ,ujX] at h
  have f:=D.ulA 2
  change 2*(D.Pj 2).natDegree<=D.Mg-4*wY at f
  have wf:=D.ARc
  change 5242875<=D.Mg+1 at wf
  omega
 have p_nonzero (rn:right≠0):p≠0:=fun z=>rn (by
  unfold right AUl
  rw[z,map_zero,zero_div,mul_zero]
  exact uwc umm)
 have rightB (rn:right≠0):
   2*Mb right<=((D.gj 2).natDegree:ℤ)+p.natDegree-q.natDegree-1:=by
  have pN:=p_nonzero rn
  have d:=u5M (a*AUl) rn
  unfold AUl at d
  rw[uc8 an (div_ne_zero (nz _ pN) (nz _ qn)),
   ufz (nz _ pN) (nz _ qn),AAJ,
   AAJ,AAJ] at d
  change 2*Mb right+1<=((D.gj 2).natDegree:ℤ)+(p.natDegree-q.natDegree:ℤ) at d
  omega
 have K4:(left≠0/\Mb term<=Mb left) \/
   (right≠0/\Mb term<=Mb right):=by
  by_cases lz:left=0
  .have rn:right≠0:=fun z=>tn (by rw[sum,lz,z,zero_add])
   exact Or.inr ⟨rn,by rw[sum,lz,zero_add]⟩
  by_cases rz:right=0
  .exact Or.inl ⟨lz,by rw[sum,rz,add_zero]⟩
  have h:=ukm (sum ▸ tn)
  rw[<-sum] at h
  exact (le_max_iff.mp h).elim (fun h=>Or.inl ⟨lz,h⟩) (fun h=>Or.inr ⟨rz,h⟩)
 rcases K4 with ⟨ln,h⟩|⟨rn,h⟩
 .left
  have l:=leftB ln
  omega
 .right
  have pc:=u2V s 2 0 p (p_nonzero rn) p2
  change 2*(p.natDegree:ℤ)+max 0 (Mb (iV s)-wY)<=2*(D.Mg:ℤ)+1-2*(2:ℤ)*wY-2*(0:ℤ)*wY-2*wY at pc
  have qd:=utm bn q qn q2 width On
  have rb:=rightB rn
  omega
end ProximityPrize.SubmissionBinaryLower.ubQ.Ym
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubl ubY ucB ucP
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
attribute [local irreducible] LY
private theorem nz (p:K[X]) (pn:p≠0):KT p≠0:=
 fun z=>pn ((IsFractionRing.injective K[X] E) (by simpa [KT] using z))
private theorem Mn:KT LY≠0:=nz _ (fun z=>by
 have h:=udu
 rw[z,natDegree_zero] at h
 omega)
namespace Ym
variable {D:Mt} {s:Ra D} {p q:K[X]} {R T:E}
noncomputable def AY2 (A:Ym s p q R T):E:=
 A.Ow.next*KT A.G*A.phi+(KT (C A.gamma))^2*KT (D.gj 2)*R^2
noncomputable def BGx (A:Ym s p q R T)
  (B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q):E:=
 KT (C A.gamma)*KT (A.AFX B)
noncomputable def AZE (A:Ym s p q R T)
  (B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q):E:=
 B.next*A.BGx B
noncomputable def BAv (A:Ym s p q R T)
  (B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q):E:=
 A.AY2/(A.AZE B)^2
noncomputable def DED (A:Ym s p q R T)
  (B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q):E:=
 KT (A.WT B)/(A.AZE B)^3
structure AFC (A:Ym s p q R T)
  (B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q) (r:K[X]) where
 direction:E
 BDp:direction≠0
 EKO:R=KT (A.WT B)*direction
 FMy:T=KT B.den*direction
 BJv:A.phi=A.BGx B*direction
 C6Z:A.AY2≠0
 ASI:A.AZE B≠0
 Ba0:A.WT B≠0
 Cpz:A.AFX B≠0
 det:udG p q r=A.AY2^2
 Lq6:KT q*ud5 s q r=(A.Ow.next*KT A.G*A.phi)^2
 B07:A.BGx B=KT A.G*KT B.den+KT (A.WT B)*KT A.Ow.den
 LuA:A.AY2=(KT (C A.gamma))^2*KT (D.gj 2)*(KT (A.WT B))^2*direction^2+
  A.Ow.next*KT A.G*A.BGx B*direction
 GVP:(D.f1.map KT).eval (iV s)=
  (KT (C A.gamma))^4*KT (D.gj 2)*(KT LY)^3*
   KT (ACN (C A.eta) B.num B.den)*direction^4
noncomputable def AFC.S {A:Ym s p q R T}
  {B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q} {r:K[X]}
  (data:AFC A B r):E:=udG p q r*data.direction
theorem u4y (A:Ym s p q R T)
  (B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q)
  (p0:s.P0≠0) (bn:D.gj 1≠0) (r:K[X])
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (Tn:T≠0) (zero:A.Akq B=0)
  (normal:(D.f1.map KT).eval (iV s)/KT (D.gj 2)=
   (KT LY)^3*R^4+(KT LY)^4*T^4)
  (width:D.Mg+1-5*wY+2*(D.n0+D.n1)<531403):
  Nonempty (AFC A B r):=by
 obtain ⟨U,rr,tt,ph⟩:=A.Mv3 B zero
 have Un:U≠0:=fun e=>Tn (by rw[tt,e,mul_zero])
 have H9C:=A.EYc r p0 p2 q2 r2 normal
 have Pn:=A.RsJ B zero H9C
 have Wn:A.AFX B≠0:=fun e=>Pn (by rw[A.B07 B,e,map_zero,zero_pow (by decide:(2:ℕ)≠0),mul_zero])
 have Dn:A.AZE B≠0:=mul_ne_zero B.next_ne
  (mul_ne_zero (nz _ (C_ne_zero.mpr A.AoP)) (nz _ Wn))
 have Gn:=(A.uln B bn width).1
 have qeq:KT q=A.Ow.next*(KT A.G)^2:=A.Ow.tX
 have K2:KT q*ud5 s q r=(A.Ow.next*KT A.G*A.phi)^2:=by
  rw[A.Dzf r p2 q2 r2 normal]
  calc
   _=(A.Ow.next*(KT A.G)^2)*(A.Ow.next*A.phi^2):=
    congrArg (fun q0:E=>q0*(A.Ow.next*A.phi^2)) qeq
   _=_:=by ring
 have gamma:(KT (C A.gamma))^4=KT (C (LY.coeff 1)):=by
  rw[<-map_pow,<-C_pow,A.GUv]
 have OJ:=utn s p q r p2 q2 r2 R T normal
 have det:udG p q r=A.AY2^2:=by
  unfold AY2
  rw[add_pow_char _ _ 2,<-K2,mul_pow,mul_pow,<-pow_mul,<-pow_mul,gamma,OJ]
  rw[add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have Kn:A.AY2≠0:=fun z=>
  ukF s p q r p2 q2 r2 (by rw[det,z,zero_pow (by decide:(2:ℕ)≠0)])
 have AFX:A.BGx B=KT A.G*KT B.den+KT (A.WT B)*KT A.Ow.den:=by
  unfold BGx
  simpa only [map_mul,map_add] using congrArg KT (A.G1v B)
 have Keq:A.AY2=(KT (C A.gamma))^2*KT (D.gj 2)*(KT (A.WT B))^2*U^2+
   A.Ow.next*KT A.G*A.BGx B*U:=by
  unfold AY2
  calc
   _=A.Ow.next*KT A.G*(A.BGx B*U)+
     KT (C A.gamma)^2*KT (D.gj 2)*(KT (A.WT B)*U)^2:=
    congrArg₂ (fun x y:E=>A.Ow.next*KT A.G*x+
     KT (C A.gamma)^2*KT (D.gj 2)*y^2) ph rr
   _=_:=by ring
 let M:=KT LY
 let ARw:=KT (ACN (C A.eta) B.num B.den)
 let g:=KT (C A.gamma)
 have loc:M*(KT B.den)^4=g^4*ARw+(KT (A.WT B))^4:=by
  have h:LY*B.den^4=(C A.gamma)^4*ACN (C A.eta) B.num B.den+(A.WT B)^4:=B.A1h
  simpa only [M,ARw,g,map_mul,map_add,map_pow] using congrArg KT h
 have w:R^4+M*T^4=g^4*ARw*U^4:=by
  calc
   _=(KT (A.WT B)*U)^4+M*(KT B.den*U)^4:=
    congrArg₂ (fun x y:E=>x^4+M*y^4) rr tt
   _=_:=by
    linear_combination U^4*loc+((KT (A.WT B))^4*U^4)*CharTwo.two_eq_zero (R:=E)
 have aN:KT (D.gj 2)≠0:=nz _ D.ucc
 have h:=(div_eq_iff aN).mp normal
 have eq:(D.f1.map KT).eval (iV s)=
   g^4*KT (D.gj 2)*M^3*ARw*U^4:=by
  calc
   _=(M^3*(R^4+M*T^4))*KT (D.gj 2):=by
    change _=(M^3*(R^4+M*T^4))*_
    rw[h]
    dsimp only[M]
    ring
   _=_:=by rw[w];ring
 exact ⟨⟨U,Un,rr,tt,ph,Kn,Dn,Gn,Wn,det,K2,AFX,Keq,eq⟩⟩
theorem AFC.resultant {A:Ym s p q R T}
  {B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q} {r:K[X]}
  (data:AFC A B r)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative):
  KT D.APd=(KT (C A.gamma))^4*(KT LY)^11*KT (D.gj 2)*
   KT (ACN (C A.eta) B.num B.den)*data.S^4:=by
 have d:(KT p)^2+KT q*KT r=
   (KT LY)^2*udG p q r:=by
  unfold udG
  rw[mul_comm ((KT LY)^2),div_mul_cancel₀ _ (pow_ne_zero _ Mn)]
 exact SPr s (KT p) (KT q) (KT r) (KT LY)
  (udG p q r) ((KT (C A.gamma))^4) (KT (ACN (C A.eta) B.num B.den))
  data.direction (by rw[<-map_pow,p2]) (by rw[<-map_pow,q2]) (by rw[<-map_pow,r2]) d data.GVP
theorem AFC.ADp {A:Ym s p q R T}
  {B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q} {r:K[X]}
  (data:AFC A B r):
  let V:=A.BAv B
  let S:=data.S
  let row:=A.AZE B
  let ratio:=A.DED B
  let a:=(KT (C A.gamma))^2*KT (D.gj 2)
  let ARw:=KT (ACN (C A.eta) B.num B.den)
  V*S*ARw+KT B.den*(row*V)^4=
   KT B.den*a*ratio^2*S^2/V+
    (KT (A.WT B)/row)*S*ARw*KT A.Ow.den*B.next*V:=by
 exact uACv.identity A.AY2 (udG p q r) data.S
  (A.AZE B) (A.BAv B) (A.DED B) (KT A.G) (KT (A.WT B))
  (KT (ACN (C A.eta) B.num B.den)) data.direction A.Ow.next B.next
  (A.BGx B) ((KT (C A.gamma))^2*KT (D.gj 2))
  (KT A.Ow.den) (KT B.den) data.C6Z data.ASI data.det rfl rfl rfl rfl
  B.factor data.B07 data.LuA
