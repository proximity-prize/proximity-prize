import ProximityPrize.SubmissionBinaryLower.GroupOfNativeAlphaFirstPayerNative6407
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubl ubY ubY.Mt
open ucP ucB
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 2000000
set_option maxRecDepth 6600
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
local notation (priority := high) "X" => Polynomial.X
attribute [local irreducible] LY
private theorem nz (p:K[X]) (pn:p≠0):KT p≠0:=
 fun z=>pn ((IsFractionRing.injective K[X] E) (by simpa [KT] using z))
private theorem Mn:KT LY≠0:=nz _ (fun z=>by
 have h:=udu
 rw[z,natDegree_zero] at h
 omega)
theorem u5M (v:E) (on:ABB v≠0):
  2*Mb (ABB v)+1<=Mb v:=by
 have c:=ujh v (pow_ne_zero 2 on)
 change Mb ((ABB v)^2)<=_ at c
 rw[udA on] at c
 omega
private theorem K2 (v:E) (on:ABB v≠0) (en:Bav v≠0)
  (vn:v≠0):2*Mb (Bav v)<=Mb v:=by
 let Age:=KT (X:K[X])
 have Xn:Age≠0:=nz _ X_ne_zero
 have xc:Mb Age=1:=by dsimp only[Age];rw[AAJ,natDegree_X];rfl
 have e:(Bav v)^2=v+Age*(ABB v)^2:=by
  have h:v=(Bav v)^2+Age*(ABB v)^2:=utC v
  linear_combination -h-(Age*(ABB v)^2)*CharTwo.two_eq_zero (R:=E)
 have Kw:=u5M v on
 have f:=ukm (e ▸ pow_ne_zero 2 en)
 rw[<-e,udA en,uc8 Xn (pow_ne_zero _ on),xc,udA on] at f
 change 2*Mb (Bav v)<=max (Mb v) (1+2*Mb (ABB v)) at f
 have q:1+2*Mb (ABB v)<=Mb v:=by omega
 rw[max_eq_left q] at f
 exact f
namespace Ym
variable {D:Mt} {s:Ra D} {p q:K[X]} {R T:E}
theorem JnD (A:Ym s p q R T) (bn:D.gj 1≠0) (Pn:A.P≠0):
  2*Mb A.P<=((D.gj 2).natDegree:ℤ)+((D.gj 1).natDegree:ℤ)-2097152-
   Mb A.Ow.next-1:=by
 have fN:udN D≠0:=div_ne_zero (nz _ (mul_ne_zero D.ucc bn)) Mn
 have mult:A.Ow.next*KT A.Y=udN D/A.Ow.next:=by
  have qq:udN D=A.Ow.next^2*KT A.Y:=A.Ow.factor
  apply (eq_div_iff A.Ow.next_ne).mpr
  calc
   _=A.Ow.next^2*KT A.Y:=by ring
   _=_:=qq.symm
 change ABB (A.Ow.next*KT A.Y)≠0 at Pn
 have d:=u5M _ Pn
 have dEq:Mb (A.Ow.next*KT A.Y)=
   Mb (udN D)-Mb A.Ow.next:=by
  rw[mult,ufz fN A.Ow.next_ne]
 rw[dEq] at d
 have AY6:Mb (udN D)=
   ((D.gj 2).natDegree:ℤ)+(D.gj 1).natDegree-2097152:=by
  unfold udN
  rw[ufz (nz _ (mul_ne_zero D.ucc bn)) Mn,AAJ,
   AAJ,natDegree_mul D.ucc bn,udu]
  push_cast
  ring
 rw[AY6] at d
 change 2*Mb (ABB (A.Ow.next*KT A.Y))<=_
 omega
theorem Rtz (A:Ym s p q R T) (Cn:A.Bjj≠0):
  4*Mb A.Bjj<=Mb A.Ow.next+
   2*Mb (ABB A.Ow.next):=by
 let f:=A.Ow.next
 let U:=ABB f
 let H:=Bav f
 let η:=KT (C A.eta)
 let v:=H+η*KT (X:K[X])*U
 have di:A.Bjj=ABB (v*U):=rfl
 have Un:U≠0:=A.FD2
 let d:=Ou (H*U)
 let h:=η*U^2
 have oY:A.Bjj^2=d+h:=by
  rw[di]
  change Ou (v*U)=_
  have e:v*U=H*U+(η*KT (X:K[X]))*U^2:=by unfold v;ring
  have K4:Ou η=0:=by dsimp only[η];rw[ufU,derivative_C,map_zero]
  have K3:Ou (η*KT (X:K[X]))=η:=by
   rw[ugO,K4,ufU,derivative_X,map_one,zero_mul,mul_one,zero_add]
  rw[e,ufR,ugO _ (U^2),uhJ,K3,mul_zero,add_zero]
 have both:d+h≠0:=oY ▸ pow_ne_zero 2 Cn
 have Ex6:2*Mb U+1<=Mb f:=u5M _ Un
 have GlT (dn:d≠0):2*Mb d<=Mb f+2*Mb U:=by
  have Hn:H≠0:=fun z=>dn (by unfold d;rw[z,zero_mul,umm])
  have c:=ujh (H*U) dn
  rw[uc8 Hn Un] at c
  have e:=K2 f Un Hn A.Ow.next_ne
  change Mb d<=Mb H+Mb U-1 at c
  change 2*Mb H<=Mb f at e
  linarith only[c,e]
 have capH (hn:h≠0):2*Mb h<=Mb f+2*Mb U:=by
  have en:=left_ne_zero_of_mul hn
  unfold h
  rw[uc8 en (pow_ne_zero _ Un),udA Un]
  dsimp only[η]
  rw[AAJ,natDegree_C,Nat.cast_zero,zero_add]
  omega
 have compare:2*Mb (d+h)<=Mb f+2*Mb U:=by
  by_cases d0:d=0
  .rw[d0,zero_add]
   exact capH (fun z=>both (by rw[d0,z,zero_add]))
  by_cases h0:h=0
  .rw[h0,add_zero]
   exact GlT d0
  have c:=le_max_iff.mp (ukm both)
  rcases c with c|c
  .have e:=GlT d0
   omega
  .have e:=capH h0
   omega
 rw[<-oY,udA Cn] at compare
 change 4*Mb A.Bjj<=Mb f+2*Mb U
 omega
theorem JnE (A:Ym s p q R T)
  (bn:D.gj 1≠0) (qn:q≠0) (Pn:A.P≠0) (Rn:R≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative) (q2:q^2=(D.gj 2*D.gj 1).derivative)
  (width:D.Mg+1-5*wY+2*(D.n0+D.n1)<531403)
  (On:ABB (udN D)≠0):
  let dp:=Mb A.P
  let dy:ℤ:=A.Ow.den.natDegree
  let t:ℤ:=(D.Mg:ℤ)-5242874
  let h:ℤ:=((D.gj 1).natDegree:ℤ)-2097152
  let φ:=Mb (ABB (udN D))
  let ε:=max 0 (Mb (iV s)-wY)
  2*(dp+Mb R)<=2*dy+t-4 \/
   4*(dp+Mb R)<=4*dy+2*(h+t-φ)-ε-7:=by
 let b:=KT (D.gj 1)
 let v:=iV s
 let v0:=KT p/KT q
 let P:=A.P
 let G:=KT A.G
 let γ:=KT (C A.gamma)
 let left:=ABB (b*v)
 let right:=ABB (b*v0)
 let term:=γ*KT LY*R/G*P
 have eq:left=right+term:=(A.G3e qn).1
 have sum:term=left+right:=by
  rw[eq,add_comm right term,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have w:(wY:ℤ)=1048575:=by decide
 have γn:=nz _ (C_ne_zero.mpr A.AoP)
 have Gn:G≠0:=by
  have e:KT q=A.Ow.next*G^2:=A.Ow.tX
  intro z
  exact nz _ qn (by rw[e,z,zero_pow (by decide:(2:ℕ)≠0),mul_zero])
 have termN:term≠0:=mul_ne_zero (div_ne_zero (mul_ne_zero (mul_ne_zero γn Mn) Rn) Gn) Pn
 have gd:=A.Fli bn qn q2 width
 have td:Mb term=(1572864:ℤ)-(A.Ow.den.natDegree:ℤ)+Mb R+Mb P:=by
  unfold term
  rw[uc8 (div_ne_zero (mul_ne_zero (mul_ne_zero γn Mn) Rn) Gn) Pn,
   ufz (mul_ne_zero (mul_ne_zero γn Mn) Rn) Gn,
   uc8 (mul_ne_zero γn Mn) Rn,uc8 γn Mn]
  dsimp only[γ,G]
  rw[AAJ,AAJ,AAJ,natDegree_C,udu,gd]
  push_cast
  ring
 have leftB (ln:left≠0):
   2*Mb left<=(D.Mg:ℤ)-2*wY:=by
  have ld:left^2=KT ((D.Pj 1).comp (X^2)):=us8 s 1
  have h:=congrArg Mb ld
  rw[udA ln,AAJ,ujX] at h
  have f:=D.ulA 1
  change 2*(D.Pj 1).natDegree<=D.Mg-2*wY at f
  have wf:5*wY<=D.Mg+1:=D.ARc
  omega
 have rightB (rn:right≠0):
   2*Mb right<=((D.gj 1).natDegree:ℤ)+p.natDegree-q.natDegree-1:=by
  have pN:p≠0:=fun z=>rn (by
   unfold right v0
   rw[z,map_zero,zero_div,mul_zero]
   exact uwc umm)
  have d:=u5M (b*v0) rn
  unfold v0 at d
  rw[uc8 (nz _ bn) (div_ne_zero (nz _ pN) (nz _ qn)),
   ufz (nz _ pN) (nz _ qn),AAJ,AAJ,AAJ] at d
  change 2*Mb right+1<=((D.gj 1).natDegree:ℤ)+(p.natDegree-q.natDegree:ℤ) at d
  omega
 have Sk:(left≠0/\Mb term<=Mb left) \/
   (right≠0/\Mb term<=Mb right):=by
  by_cases lz:left=0
  .have rn:right≠0:=fun z=>termN (by rw[sum,lz,z,zero_add])
   right
   refine ⟨rn,?_⟩
   rw[sum,lz,zero_add]
  by_cases rz:right=0
  .left
   refine ⟨lz,?_⟩
   rw[sum,rz,add_zero]
  have h:=ukm (sum ▸ termN)
  rw[<-sum] at h
  exact (le_max_iff.mp h).elim (fun h=>Or.inl ⟨lz,h⟩) (fun h=>Or.inr ⟨rz,h⟩)
 rcases Sk with ⟨ln,h⟩|⟨rn,h⟩
 .left
  have k:=leftB ln
  change 2*(Mb P+Mb R)<=2*(A.Ow.den.natDegree:ℤ)+((D.Mg:ℤ)-5242874)-4
  omega
 .right
  have pN:p≠0:=fun z=>rn (by
   unfold right v0
   rw[z,map_zero,zero_div,mul_zero]
   exact uwc umm)
  have pc:=u2V s 2 0 p pN p2
  change 2*(p.natDegree:ℤ)+max 0 (Mb v-wY)<=2*(D.Mg:ℤ)+1-2*(2:ℤ)*wY-2*(0:ℤ)*wY-2*wY at pc
  have qd:=utm bn q qn q2 width On
  have rb:=rightB rn
  change 4*(Mb P+Mb R)<=4*(A.Ow.den.natDegree:ℤ)+
   2*((((D.gj 1).natDegree:ℤ)-2097152)+((D.Mg:ℤ)-5242874)-
     Mb (ABB (udN D)))-max 0 (Mb v-wY)-7
  omega
end Ym
end ProximityPrize.SubmissionBinaryLower.ubQ
set_option maxHeartbeats 1400000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Ym
open ucP Polynomial ubl ubY ucB
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
attribute [local irreducible] LY
variable {D:Mt} {s:Ra D} {p q:K[X]} {R T:E}
theorem MxW (A:Ym s p q R T):
  KT LY*A.P^2+KT A.Y*A.Q^2=A.Ow.next*(KT A.G)^4:=by
 have der₄ (p:K[X]):(p^4).derivative=0:=by
  rw[show (4:ℕ)=2*2 by decide,pow_mul,pow_two,derivative_mul,mul_comm (derivative (p^2)) (p^2)]
  exact CharTwo.add_self_eq_zero _
 have der₂ (p:K[X]):(p^2).derivative=0:=by
  rw[pow_two,derivative_mul,mul_comm (derivative p) p]
  exact CharTwo.add_self_eq_zero _
 have der:A.Y.derivative=A.Ow.den^4:=by
  change (ACN (C A.eta) A.Ow.num A.Ow.den).derivative=_
  simp only[ACN,derivative_add,derivative_mul,der₄,derivative_X,der₂,mul_zero,zero_mul,add_zero,zero_add,mul_one]
 have loc:KT LY*(KT A.Ow.den)^4=
   (KT (C A.gamma))^4*KT A.Y+(KT A.G)^4:=by
  have h:LY*A.Ow.den^4=(C A.gamma)^4*A.Y+A.G^4:=A.Ow.A1h
  simpa only [map_mul,map_add,map_pow] using congrArg KT h
 change KT LY*Ou (A.Ow.next*KT A.Y)+
  KT A.Y*Ou (KT LY*A.Ow.next)=_
 rw[ugO,ugO,ufU,
   ufU,der,ue4.1,<-A.GUv,C_pow,map_pow,map_pow]
 linear_combination A.Ow.next*loc+(KT LY*KT A.Y*Ou A.Ow.next+
  A.Ow.next*KT A.Y*(KT (C A.gamma))^4)*CharTwo.two_eq_zero (R:=E)
theorem SDu (A:Ym s p q R T) (x:L)
  (fn:ext A.Ow.next≠0) (gn:ext (KT A.G)≠0)
  (mn:ext (KT LY)≠0) (yn:ext (KT A.Y)≠0)
  (pn:ext A.P≠0) (qn:ext A.Q≠0):
  min (ord x (ext A.P)) (ord x (ext A.Q))<=
   ord x (ext A.Ow.next)/2+2*ord x (ext (KT A.G)):=by
 have hi:=congrArg ext A.MxW
 simp only[map_add,map_mul,map_pow] at hi
 have low:=ulG x (mul_ne_zero mn (pow_ne_zero 2 pn)) (mul_ne_zero yn (pow_ne_zero 2 qn))
  (hi.symm ▸ mul_ne_zero fn (pow_ne_zero _ gn))
 rw[hi,Tp _ fn (pow_ne_zero _ gn),Tp _ mn (pow_ne_zero _ pn),Tp _ yn (pow_ne_zero _ qn),
   Vj _ gn,Vj _ pn,Vj _ qn] at low
 have m:0<=ord x (ext (KT LY)):=by rw[ucj];positivity
 have y:0<=ord x (ext (KT A.Y)):=by rw[ucj];positivity
 omega
