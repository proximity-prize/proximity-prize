import ProximityPrize.SubmissionBinaryLower.NativePlaceGeneralDegree6407
import ProximityPrize.SubmissionBinaryLower.GroupOfNativePlaceGeneralTPoleLocal6407
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial
local notation (priority := high) "X" => Polynomial.X
set_option maxHeartbeats 600000
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
local notation "ι" => algebraMap F[X] E
local notation "Xf" => (ι (X : F[X]))
private theorem sq_inj {u v:E} (h:u^2=v^2):u=v:=
 (sq_eq_sq_iff_eq_or_eq_neg.mp h).elim id (fun e=>e.trans (CharTwo.neg_eq _))
theorem odd_add (u v:E):ABB (u+v)=ABB u+ABB v:=by
 apply sq_inj
 rw[add_pow_char _ _ 2]
 exact ufR u v
theorem GAJ (l f:E):ABB (l^2*f)=l*ABB f:=by
 apply sq_inj
 rw[mul_pow]
 change Ou (l^2*f)=l^2*Ou f
 rw[ugO,(uh9 _).2 ⟨l,rfl⟩,zero_mul,zero_add]
theorem M1m (u v:E):
  ABB (u*v)=Bav u*ABB v+ABB u*Bav v:=by
 refine (u2o (a:=Bav u*Bav v+Xf*ABB u*ABB v) ?_).2
 conv_lhs=>rw[utC u,utC v]
 rw[add_pow_char _ _ 2,add_pow_char _ _ 2]
 ring
noncomputable def ACN (c yn yd:F[X]):F[X]:=
 yn^4+yd^4*(X+c^2*X^2)
noncomputable def Brl (l ν yn yd:F[X]):F[X]:=ν*yd+l*yn
structure AHk (c l ν M:F[X]) (f q:E) where
 num:F[X]
 den:F[X]
 ASI:den≠0
 coprime:IsCoprime num den
 next:E
 next_ne:next≠0
 odd_eq:ABB f=next*(ι den)^2
 OsL:Bav f+ι c*Xf*ABB f=next*(ι num)^2
 factor:f=next^2*ι (ACN c num den)
 tX:q=next*(ι (Brl l ν num den))^2
 A1h:M*den^4=l^4*ACN c num den+(Brl l ν num den)^4
theorem Msz {c l ν M:F[X]} (f q:E) (ln:l≠0)
  (loc:M=ν^4+l^4*(X+c^2*X^2)) (on:ABB f≠0)
  (DFz:q=(ι l)^2*(Bav f+ι c*Xf*ABB f)+(ι ν)^2*ABB f)
  (flat:Ou (q*ABB f)=0):
  Nonempty (AHk c l ν M f q):=by
 let O:=ABB f
 let V:=Bav f+ι c*Xf*O
 have oN:O≠0:=on
 have nl:ι l≠0:=fun h=>ln ((IsFractionRing.injective F[X] E) (by simpa using h))
 obtain ⟨J,j⟩:=JqU q O on flat
 change q=(ι l)^2*V+(ι ν)^2*O at DFz
 have vr:((J+ι ν)/ι l)^2=V/O:=by
  rw[div_pow,add_pow_char _ _ 2,j,DFz]
  field_simp[oN,nl]
  linear_combination (ι ν)^2*O*CharTwo.two_eq_zero (R:=E)
 obtain ⟨yn,yd,ydn,WU,BNy⟩:=IA7 ((J+ι ν)/ι l)
 have nd:ι yd≠0:=fun h=>ydn ((IsFractionRing.injective F[X] E) (by simpa using h))
 let f₁:=O/(ι yd)^2
 have odd:O=f₁*(ι yd)^2:=(div_mul_cancel₀ _ (pow_ne_zero 2 nd)).symm
 rw[BNy,div_pow] at vr
 have ve:V=f₁*(ι yn)^2:=by
  have v:=(div_eq_div_iff (pow_ne_zero 2 nd) on).mp vr
  unfold f₁
  field_simp[nd]
  linear_combination -v
 have ev:Bav f=V+ι c*Xf*O:=by
  dsimp[V]
  rw[add_assoc,CharTwo.add_self_eq_zero,add_zero]
 refine ⟨⟨yn,yd,ydn,WU,f₁,div_ne_zero on (pow_ne_zero 2 nd),odd,ve,?_,?_,?_⟩⟩
 .calc
   f=(Bav f)^2+Xf*O^2:=utC f
   _=_:=by
    rw[ev,ve,odd]
    simp only[ACN,map_add,map_mul,map_pow,add_pow_char _ _ 2]
    ring
 .change q=(ι l)^2*V+(ι ν)^2*O at DFz
  rw[DFz,ve,odd]
  simp only[Brl,map_add,map_mul,add_pow_char _ _ 2]
  ring
 .rw[loc]
  have four (u v:F[X]):(u+v)^4=u^4+v^4:=by
   simp only[show 4=2*2 by decide,pow_mul,add_pow_char _ _ 2]
  simp only[Brl,ACN,four]
  linear_combination -(l^4*yn^4)*CharTwo.two_eq_zero (R:=F[X])
theorem G1W {c l ν M:F[X]}
  (loc:M=ν^4+l^4*(X+c^2*X^2)) (f:E):
  ABB (ι M*f)=(ι l)^2*(Bav f+ι c*Xf*ABB f)+(ι ν)^2*ABB f:=by
 have m:ι M=((ι ν)^2+(ι l)^2*ι c*Xf)^2+Xf*((ι l)^2)^2:=by
  rw[loc]
  simp only[map_add,map_mul,map_pow,add_pow_char _ _ 2]
  ring
 obtain ⟨ev,od⟩:=u2o m
 rw[M1m,ev,od]
 ring
theorem RiO {c l ν M:F[X]} {f q:E} (A:AHk c l ν M f q)
  (ln:l≠0) (loc:M=ν^4+l^4*(X+c^2*X^2))
  (un:ABB A.next≠0)
  (flat:ABB ((Bav A.next+ι c*Xf*ABB A.next)*ABB A.next)=0):
  Nonempty (AHk c l ν M A.next (ABB (ι M*A.next))):=by
 apply Msz _ _ ln loc un (G1W loc A.next)
 let U:=ABB A.next
 let V:=Bav A.next+ι c*Xf*U
 have z:Ou (V*U)=0:=by rw[Ou,flat,zero_pow (by decide)]
 rw[G1W loc]
 change Ou (((ι l)^2*V+(ι ν)^2*U)*U)=0
 have split:(((ι l)^2*V+(ι ν)^2*U)*U)=(ι l)^2*(V*U)+(ι ν*U)^2:=by ring
 rw[split,ufR,
  (uh9 _).2 ⟨ι ν*U,rfl⟩,
  ugO,(uh9 _).2 ⟨ι l,rfl⟩,
  z,zero_mul,mul_zero,add_zero,add_zero]
theorem ICw (c yn yd:F[X]) (f:E):
  ABB (f*ι (ACN c yn yd))=
   ABB f*(ι yn)^2+(Bav f+ι c*Xf*ABB f)*(ι yd)^2:=by
 have m:ι (ACN c yn yd)=((ι yn)^2+(ι yd)^2*ι c*Xf)^2+Xf*((ι yd)^2)^2:=by
  simp only[ACN,map_add,map_mul,map_pow,add_pow_char _ _ 2]
  ring
 obtain ⟨ev,od⟩:=u2o m
 rw[M1m,ev,od]
 ring
theorem Ms2 {c l ν M:F[X]} {f q:E}
  (A:AHk c l ν M f q)
  (B:AHk c l ν M A.next (ABB (ι M*A.next))):
  ABB (A.next*ι (ACN c A.num A.den))=
   B.next*(ι (A.num*B.den+B.num*A.den))^2:=by
 rw[ICw,B.OsL,B.odd_eq,map_add,map_mul,map_mul,add_pow_char _ _ 2]
 ring
theorem RiI {c l ν M:F[X]} {f q:E}
  (A:AHk c l ν M f q) (dn:Ou q≠0):
  ABB A.next≠0:=by
 intro h
 apply dn
 change (ABB q)^2=0
 rw[A.tX,mul_comm A.next,GAJ,h,mul_zero,zero_pow (by decide)]
theorem RiM {c l ν M:F[X]} {f q:E}
  (A:AHk c l ν M f q) (a b v AUl R:E)
  (ab:a*b=ι M*f) (qn:q≠0)
  (line:v=AUl+(ι l)^2*ι M*a*R^2/q):
  let G:=ι (Brl l ν A.num A.den)
  ABB (b*v)=ABB (b*AUl)+ι l*ι M*R/G*ABB (A.next*ι (ACN c A.num A.den))/\
  ABB (a*v)=ABB (a*AUl)+ι l*a*R/(A.next*G)*ABB (ι M*A.next):=by
 let G:=ι (Brl l ν A.num A.den)
 have qeq:q=A.next*G^2:=A.tX
 have gn:G≠0:=fun h=>qn (by rw[qeq,h,zero_pow (by decide),mul_zero])
 have wb:b*((ι l)^2*ι M*a*R^2/q)=(ι l*ι M*R/G)^2*(A.next*ι (ACN c A.num A.den)):=by
  conv_lhs=>rw[qeq]
  field_simp[A.next_ne,gn]
  have fEq:a*b=ι M*(A.next^2*ι (ACN c A.num A.den)):=ab.trans (congrArg (ι M*·) A.factor)
  linear_combination ((ι l)^2*ι M*R^2)*fEq
 have wa:a*((ι l)^2*ι M*a*R^2/q)=(ι l*a*R/(A.next*G))^2*(ι M*A.next):=by
  conv_lhs=>rw[qeq]
  field_simp[A.next_ne,gn]
 constructor
 .rw[line,mul_add,odd_add,wb,GAJ]
 .rw[line,mul_add,odd_add,wa,GAJ]
omit [PerfectRing F 2] in
theorem uic {c yn yd:F[X]} (WU:IsCoprime yn yd):
  Separable (ACN c yn yd):=by
 have der₄ (p:F[X]):(p^4).derivative=0:=by
  rw[show (4:ℕ)=2*2 by decide,pow_mul,pow_two,derivative_mul,mul_comm (derivative (p^2)) (p^2)]
  exact CharTwo.add_self_eq_zero _
 have der₂ (p:F[X]):(p^2).derivative=0:=by
  rw[pow_two,derivative_mul,mul_comm (derivative p) p]
  exact CharTwo.add_self_eq_zero _
 have der:(ACN c yn yd).derivative=yd^4:=by
  simp only[ACN,derivative_add,derivative_mul,der₄,derivative_X,der₂,mul_zero,zero_mul,add_zero,zero_add,mul_one]
 have I6r:IsCoprime (ACN c yn yd) (yd^4):=by
  obtain ⟨u,v,h⟩:IsCoprime (yn^4) (yd^4):=WU.pow_left.pow_right
  refine ⟨u,v-u*(X+c^2*X^2),?_⟩
  unfold ACN
  linear_combination h
 rw[separable_def,der]
 exact I6r
omit [PerfectRing F 2] in
theorem Msy {c yn yd:F[X]} (WU:IsCoprime yn yd):
  Squarefree (ACN c yn yd):=
 (uic WU).squarefree
theorem Rt0 (c yn yd:F[X]) (ydn:yd≠0) (f₁:E)
  (Bfg:ABB (f₁*ι (ACN c yn yd))=0):
  ABB ((Bav f₁+ι c*Xf*ABB f₁)*ABB f₁)=0:=by
 let U:=ABB f₁
 let V:=Bav f₁+ι c*Xf*U
 have nd:ι yd≠0:=fun h=>ydn ((IsFractionRing.injective F[X] E) (by simpa using h))
 rw[ICw] at Bfg
 change U*(ι yn)^2+V*(ι yd)^2=0 at Bfg
 have h:V*(ι yd)^2=U*(ι yn)^2:=
  ((eq_neg_of_add_eq_zero_left Bfg).trans (CharTwo.neg_eq _)).symm
 have s:V*U=(U*ι yn/ι yd)^2:=by
  rw[div_pow]
  apply (eq_div_iff (pow_ne_zero 2 nd)).mpr
  linear_combination U*h
 exact (u2o (u:=V*U) (a:=U*ι yn/ι yd) (b:=0) (by simpa using s)).2
omit [PerfectRing F 2] in
theorem Jit {c l ν M yn yd:F[X]}
  (loc:M*yd^4=l^4*ACN c yn yd+(Brl l ν yn yd)^4)
  (R T:E):
  (ι yd*R+ι (Brl l ν yn yd)*T)^4+(ι l)^4*ι (ACN c yn yd)*T^4=
   (ι yd)^4*(R^4+ι M*T^4):=by
 have four (u v:E):(u+v)^4=u^4+v^4:=by
  simp only[show 4=2*2 by decide,pow_mul,add_pow_char _ _ 2]
 have h:=congrArg ι loc
 simp only[map_add,map_mul,map_pow] at h
 rw[four,mul_pow,mul_pow]
 linear_combination -T^4*h
end ProximityPrize.SubmissionBinaryLower.ubQ
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ
section
open Polynomial ubl ubY uu7 ucB
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 500000
set_option maxRecDepth 5000
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
local notation (priority := high) "X" => Polynomial.X
private theorem K6 {u v:E} (h:u^2=v^2):u=v:=
 (sq_eq_sq_iff_eq_or_eq_neg.mp h).elim id (fun e=>e.trans (CharTwo.neg_eq _))
private theorem nz (a:K[X]) (an:a≠0):KT a≠0:=
 fun h=>an ((IsFractionRing.injective K[X] E) (by simpa [KT] using h))
private theorem K9 {F:Type*} [Field F] (M:F[X]) (c:F)
  (h:M.derivative=C c):M.coeff 1=c:=by
 have e:=congrArg (fun P:F[X]=>P.coeff 0) h
 simpa only [coeff_derivative,zero_add,Nat.cast_zero,mul_one,coeff_C_zero] using e
attribute [local irreducible] LY
structure Ym {D:Mt} (s:Ra D) (p q:K[X]) (R T:E) where
 gamma:K
 eta:K
 nu:K[X]
 AoP:gamma≠0
 GUv:gamma^4=LY.coeff 1
 loc:LY=nu^4+(C gamma)^4*(X+(C eta)^2*X^2)
 Ow:AHk (C eta) (C gamma) nu LY (udN D) (KT q)
 line:iV s=KT p/KT q+
  (KT (C gamma))^2*KT LY*KT (D.gj 2)*R^2/KT q
 FD2:ABB Ow.next≠0
theorem SRj {D:Mt} (s:Ra D) (p q:K[X])
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative)
  (on:ABB (udN D)≠0)
  (flat:umN D q=0) (qd:q.derivative≠0)
  (R T:E) (normal:(D.f1.map KT).eval (iV s)/KT (D.gj 2)=
   (KT LY)^3*R^4+(KT LY)^4*T^4):
  Nonempty (Ym s p q R T):=by
 obtain ⟨gamma,Civ,polar⟩:=u0r s p q p2 q2 R T normal
 obtain ⟨c0,c1,ν,c0n,mform,_,_,mn,md,_,_,_⟩:=FDW
 have K8:LY.coeff 1=c0:=K9 LY c0 md
 have g4:=Civ.trans K8
 have gn:gamma≠0:=fun h=>c0n (by rw[<-g4,h,zero_pow (by decide)])
 let η:=(frobeniusEquiv K 2).symm (c1/c0)
 have L8:η^2=c1/c0:=frobeniusEquiv_symm_pow_p _ _ _
 have cx:gamma^4*η^2=c1:=by rw[g4,L8,mul_comm,div_mul_cancel₀ _ c0n]
 have loc:LY=ν^4+(C gamma)^4*(X+(C η)^2*X^2):=by
  have AFX:C (gamma^4)*(C (η^2)*(X:K[X])^2)=C c1*X^2:=by
   rw[<-mul_assoc,<-C_mul,cx]
  rw[mform,<-C_pow,<-C_pow,mul_add,AFX,g4]
  ring
 have ab:KT LY*udN D=KT (D.gj 2*D.gj 1):=by
  unfold udN
  rw[mul_comm,div_mul_cancel₀ _ (nz _ mn)]
 have wr:KT q=ABB (KT LY*udN D):=by
  apply K6
  change (KT q)^2=Ou (KT LY*udN D)
  rw[ab,ufU,<-q2,map_pow]
 have DFz:=wr.trans (G1W loc (udN D))
 obtain ⟨L⟩:=Msz (udN D) (KT q) (C_ne_zero.mpr gn) loc on DFz flat
 have qn:KT q≠0:=nz _ (fun h=>qd (by rw[h,derivative_zero]))
 have Kj:Ou (KT q)≠0:=by
  rw[ufU]
  exact nz _ qd
 have line:iV s=KT p/KT q+
   (KT (C gamma))^2*KT LY*KT (D.gj 2)*R^2/KT q:=by
  rw[<-add_div]
  apply (eq_div_iff qn).mpr
  linear_combination polar-(KT p)*CharTwo.two_eq_zero (R:=E)
 exact ⟨⟨gamma,η,ν,gn,Civ,loc,L,line,RiI L Kj⟩⟩
namespace Ym
variable {D:Mt} {s:Ra D} {p q:K[X]} {R T:E}
noncomputable def G (A:Ym s p q R T):K[X]:=
 Brl (C A.gamma) A.nu A.Ow.num A.Ow.den
noncomputable def «Y» (A:Ym s p q R T):K[X]:=
 ACN (C A.eta) A.Ow.num A.Ow.den
noncomputable def P (A:Ym s p q R T):E:=
 ABB (A.Ow.next*KT A.Y)
noncomputable def Q (A:Ym s p q R T):E:=
 ABB (KT LY*A.Ow.next)
noncomputable def Bjj (A:Ym s p q R T):E:=
 let U:=ABB A.Ow.next
 ABB ((Bav A.Ow.next+KT (C A.eta)*KT (X:K[X])*U)*U)
noncomputable def phi (A:Ym s p q R T):E:=
 KT A.Ow.den*R+KT A.G*T
theorem GRL (A:Ym s p q R T) (h:A.Bjj≠0):
  A.P≠0:=fun z=>h (Rt0 _ _ _ A.Ow.ASI _ z)
theorem G3e (A:Ym s p q R T) (qn:q≠0):
  let a:=KT (D.gj 2)
  let b:=KT (D.gj 1)
  let v:=iV s
  let AUl:=KT p/KT q
  ABB (b*v)=ABB (b*AUl)+KT (C A.gamma)*KT LY*R/KT A.G*A.P/\
  ABB (a*v)=ABB (a*AUl)+KT (C A.gamma)*a*R/(A.Ow.next*KT A.G)*A.Q:=by
 have Mne:LY≠0:=by
  obtain ⟨_,_,_,_,_,_,_,hn,_,_,_,_⟩:=FDW
  exact hn
 have ab:KT (D.gj 2)*KT (D.gj 1)=KT LY*udN D:=by
  unfold udN
  rw[mul_comm (KT LY),div_mul_cancel₀ _ (nz _ Mne),map_mul]
 exact RiM A.Ow _ _ _ _ R ab (nz _ qn) A.line
theorem Dzf (A:Ym s p q R T) (r:K[X])
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative)
  (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (normal:(D.f1.map KT).eval (iV s)/KT (D.gj 2)=
   (KT LY)^3*R^4+(KT LY)^4*T^4):
  ud5 s q r=A.Ow.next*A.phi^2:=by
 obtain ⟨_,_,_,_,_,_,_,hn,_,_,_,_⟩:=FDW
 have comp:=(u4w s p q r p2 q2 r2 R T normal).1
 unfold ud5
 rw[add_comm (KT r),comp,mul_comm ((KT LY)^2),mul_div_cancel_right₀ _ (pow_ne_zero _ (nz _ hn))]
 rw[phi,add_pow_char _ _ 2]
 have qeq:KT q=A.Ow.next*(KT A.G)^2:=A.Ow.tX
 linear_combination R^2*A.Ow.odd_eq+T^2*qeq
theorem Skm (A:Ym s p q R T) (flat:A.Bjj=0):
  ∃ B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q,
   A.P=B.next*(KT (A.Ow.num*B.den+B.num*A.Ow.den))^2/\
   Squarefree (ACN (C A.eta) B.num B.den):=by
 obtain ⟨B⟩:=RiO A.Ow (C_ne_zero.mpr A.AoP) A.loc A.FD2 flat
 exact ⟨B,Ms2 A.Ow B,Msy B.coprime⟩
end Ym
theorem SSC {D:Mt} (s:Ra D) (p q:K[X])
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative)
  (on:ABB (udN D)≠0)
  (flat:umN D q=0) (qd:q.derivative≠0)
  (R T:E) (normal:(D.f1.map KT).eval (iV s)/KT (D.gj 2)=
   (KT LY)^3*R^4+(KT LY)^4*T^4):
  ∃ A:Ym s p q R T,
   Squarefree A.Y/\
   ((A.Bjj≠0/\A.P≠0) \/
    ∃ B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q,
     A.Bjj=0/\
     (let W:=A.Ow.num*B.den+B.num*A.Ow.den
      let gg:=Brl (C A.gamma) A.nu B.num B.den
      let ARw:=ACN (C A.eta) B.num B.den
      let L7:=KT B.den*R+KT gg*T
      A.P=B.next*(KT W)^2/\Squarefree ARw/\
       L7^4+(KT (C A.gamma))^4*KT ARw*T^4=
        (KT B.den)^4*(R^4+KT LY*T^4))):=by
 obtain ⟨A⟩:=SRj s p q p2 q2 on flat qd R T normal
 refine ⟨A,Msy A.Ow.coprime,?_⟩
 by_cases hz:A.Bjj=0
 .obtain ⟨B,Peq,Ysf⟩:=A.Skm hz
  exact Or.inr ⟨B,hz,Peq,Ysf,Jit B.A1h R T⟩
 .exact Or.inl ⟨hz,A.GRL hz⟩
end
section
open Polynomial
set_option maxHeartbeats 2500000
set_option maxRecDepth 6100
section Generic
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
local notation "ι" => (algebraMap F[X] E)
theorem uwc {u:E} (h:Ou u=0):ABB u=0:=by
 by_contra z
 exact pow_ne_zero 2 z h
theorem G1X (x:F) (u:E) (n:ℤ) (h:n<=ord x u)
  (hn:ABB u≠0):n/2<=ord x (ABB u):=by
 have dn:Ou u≠0:=pow_ne_zero _ hn
 have un:u≠0:=fun z=>dn (by rw[z,umm])
 have e:=usS x un dn n h
 change n-n%2<=ord x ((ABB u)^2) at e
 rw[Vj x hn] at e
 change n-n%2<=2*ord x (ABB u) at e
 omega
theorem Ms0 (x:F) (u:E) (n:ℤ) (h:u=0\/n<=ord x u):
  ABB u=0\/n/2<=ord x (ABB u):=by
 by_cases zn:ABB u=0
 .exact Or.inl zn
 have un:u≠0:=fun z=>zn (uwc (by rw[z,umm]))
 exact Or.inr (G1X x u n (h.resolve_left un) zn)
private theorem K2 (x:F) (u v:E) (n:ℤ)
  (h:n<=ord x u) (v0:0<=ord x v):
  u*v^2=0\/n<=ord x (u*v^2):=by
 by_cases un:u=0
 .exact Or.inl (by rw[un,zero_mul])
 by_cases vn:v=0
 .exact Or.inl (by rw[vn,zero_pow (by decide:(2:ℕ)≠0),mul_zero])
 rw[Tp x un (pow_ne_zero _ vn),Vj x vn]
 exact Or.inr (by omega)
theorem RiL (x:F) {f V P Q C yn yd nu gamma eta:E}
  (fN:f≠0) (Cn:C≠0) (gn:gamma≠0)
  (g0:ord x gamma=0) (L9:0<=ord x eta)
  (ny:0<=ord x yn) (dy:0<=ord x yd) (L6:0<=ord x nu)
  (K5:(yd≠0/\ord x yd=0)\/(yn≠0/\ord x yn=0))
  (K4:V=Bav f+eta*ι (Polynomial.X:F[X])*ABB f)
  (Peq:P=ABB f*yn^2+V*yd^2) (Qeq:Q=gamma^2*V+nu^2*ABB f)
  (Ceq:C=ABB (V*ABB f)):
  P≠0/\Q≠0/\
  let d:=ord x f/2
  d<=ord x P/\d<=ord x Q/\
  d+(ord x P-d)/2<=ord x C/\d+(ord x Q-d)/2<=ord x C:=by
 let U:=ABB f
 let ev:=Bav f
 let d:=ord x f/2
 have un:U≠0:=fun z=>Cn (by
  rw[Ceq,show ABB f=0 from z,mul_zero]
  exact uwc umm)
 have vn:V≠0:=fun z=>Cn (by rw[Ceq,z,zero_mul];exact uwc umm)
 have hu:d<=ord x U:=G1X x f (ord x f) le_rfl un
 have xx:0<=ord x (ι (Polynomial.X:F[X])):=by rw[AKm];positivity
 have exn:ι (Polynomial.X:F[X])≠0:=fun e=>X_ne_zero
  ((IsFractionRing.injective F[X] E) (by simpa using e))
 have L5:ev=0\/d<=ord x ev:=by
  by_cases en:ev=0
  .exact Or.inl en
  have decomp:f=ev^2+ι (Polynomial.X:F[X])*U^2:=utC f
  have t:ev^2=f+ι (Polynomial.X:F[X])*U^2:=by
   rw[decomp,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have k:2*d<=ord x f:=by unfold d;omega
  have n:2*d<=ord x (ι (Polynomial.X:F[X])*U^2):=by
   rw[Tp x exn (pow_ne_zero _ un),Vj x un]
   omega
  have l:=uhn x (t ▸ pow_ne_zero 2 en) (Or.inr k) (Or.inr n)
  rw[min_self,<-t,Vj x en] at l
  exact Or.inr (by omega)
 have hv:d<=ord x V:=by
  have h:eta*ι (Polynomial.X:F[X])*U=0\/d<=ord x (eta*ι (Polynomial.X:F[X])*U):=by
   by_cases etan:eta=0
   .exact Or.inl (by rw[etan,zero_mul,zero_mul])
   rw[Tp x (mul_ne_zero etan exn) un,Tp x etan exn]
   exact Or.inr (by omega)
  change V=ev+eta*ι (Polynomial.X:F[X])*U at K4
  have l:=uhn x (K4 ▸ vn) L5 h
  rwa [min_self,<-K4] at l
 have pU:ABB (U*P)=yd*C:=by
  rw[Peq,show U*(ABB f*yn^2+V*yd^2)=(U*yn)^2+yd^2*(V*U) by dsimp only[U];ring,
   odd_add,GAJ,uwc (uhJ _),zero_add,<-Ceq]
 have pV:ABB (V*P)=yn*C:=by
  rw[Peq,show V*(ABB f*yn^2+V*yd^2)=yn^2*(V*U)+(V*yd)^2 by dsimp only[U];ring,
   odd_add,GAJ,uwc (uhJ _),add_zero,<-Ceq]
 have qU:ABB (U*Q)=gamma*C:=by
  rw[Qeq,show U*(gamma^2*V+nu^2*ABB f)=gamma^2*(V*U)+(nu*U)^2 by dsimp only[U];ring,
   odd_add,GAJ,uwc (uhJ _),add_zero,<-Ceq]
 have K3:ABB (0:E)=0:=uwc umm
 have pn:P≠0:=by
  intro z
  rcases K5 with ⟨yn,yo⟩|⟨yn,yo⟩
  .rw[z,mul_zero,K3] at pU
   exact mul_ne_zero yn Cn pU.symm
  .rw[z,mul_zero,K3] at pV
   exact mul_ne_zero yn Cn pV.symm
 have qn:Q≠0:=by
  intro z
  rw[z,mul_zero,K3] at qU
  exact mul_ne_zero gn Cn qU.symm
 have GY1:d<=ord x P:=by
  change P=U*yn^2+V*yd^2 at Peq
  have a:=uhn x (Peq ▸ pn)
   (K2 x U yn d hu ny) (K2 x V yd d hv dy)
  rwa [min_self,<-Peq] at a
 have K7:d<=ord x Q:=by
  have eq:Q=V*gamma^2+U*nu^2:=by rw[Qeq];dsimp only[U];ring
  have a:=uhn x (eq ▸ qn)
   (K2 x V gamma d hv (by omega))
   (K2 x U nu d hu L6)
  rwa [min_self,<-eq] at a
 have cP:d+(ord x P-d)/2<=ord x C:=by
  rcases K5 with ⟨yn,yo⟩|⟨yn,yo⟩
  .have cN:ABB (U*P)≠0:=pU.symm ▸ mul_ne_zero yn Cn
   have c:=G1X x (U*P) (d+ord x P) (by rw[Tp x un pn];omega) cN
   rw[pU,Tp x yn Cn,yo,zero_add] at c
   omega
  .have cN:ABB (V*P)≠0:=pV.symm ▸ mul_ne_zero yn Cn
   have c:=G1X x (V*P) (d+ord x P) (by rw[Tp x vn pn];omega) cN
   rw[pV,Tp x yn Cn,yo,zero_add] at c
   omega
 have cQ:d+(ord x Q-d)/2<=ord x C:=by
  have cN:ABB (U*Q)≠0:=qU.symm ▸ mul_ne_zero gn Cn
  have c:=G1X x (U*Q) (d+ord x Q) (by rw[Tp x un qn];omega) cN
  rw[qU,Tp x gn Cn,g0,zero_add] at c
  omega
 exact ⟨pn,qn,GY1,K7,cP,cQ⟩
