import ProximityPrize.SubmissionBinaryLower.NativePlaceGeneralDegree6407
import ProximityPrize.SubmissionBinaryLower.GroupOfNativePlaceGeneralTPoleLocal6407
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial
local notation (priority:=high) "X" => Polynomial.X
set_option maxHeartbeats 600000
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
local notation "ι" => algebraMap F[X] E
local notation "Xf" => (ι (X:F[X]))
private lemma sq_inj{u v:E}(h:u^2=v^2):u=v:=
 (sq_eq_sq_iff_eq_or_eq_neg.mp h).elim id (fun e=>e.trans (CharTwo.neg_eq _))
lemma odd_add(u v:E):Hj (u+v)=Hj u+Hj v:=by
 apply sq_inj
 rw[add_pow_char _ _ 2]
 exact ufR u v
lemma cLQ(l f:E):Hj (l^2*f)=l*Hj f:=by
 apply sq_inj
 rw[mul_pow]
 change rationalDerivative (l^2*f)=l^2*rationalDerivative f
 rw[TA,(uh9 _).2 ⟨l,rfl⟩,zero_mul,zero_add]
lemma hN8(u v:E):
  Hj (u*v)=awj u*Hj v+Hj u*awj v:=by
 refine(u2o (a:=awj u*awj v+Xf*Hj u*Hj v) ?_).2
 conv_lhs=>rw[utC u,utC v]
 rw[add_pow_char _ _ 2,add_pow_char _ _ 2]
 ring
noncomputable def Kr (c yn yd:F[X]):F[X]:=
 yn^4+yd^4*(X+c^2*X^2)
noncomputable def aDT (l ν yn yd:F[X]):F[X]:=ν*yd+l*yn
structure PG (c l ν M:F[X])(f q:E) where
 num:F[X]
 den:F[X]
 abU:den≠0
 coprime:IsCoprime num den
 next:E
 next_ne:next≠0
 odd_eq:Hj f=next*(ι den)^2
 even_eq:awj f+ι c*Xf*Hj f=next*(ι num)^2
 factor:f=next^2*ι (Kr c num den)
 wronskian:q=next*(ι (aDT l ν num den))^2
 amW:M*den^4=l^4*Kr c num den+(aDT l ν num den)^4
lemma hDX{c l ν M:F[X]}(f q:E)(r:l≠0)
  (m:M=ν^4+l^4*(X+c^2*X^2))(on:Hj f≠0)
  (a:q=(ι l)^2*(awj f+ι c*Xf*Hj f)+(ι ν)^2*Hj f)
  (e:rationalDerivative (q*Hj f)=0):
  Nonempty (PG c l ν M f q):=by
 let O:=Hj f
 let V:=awj f+ι c*Xf*O
 have t:O≠0:=on
 have s:ι l≠0:=fun h=>r ((IsFractionRing.injective F[X] E) (by simpa using h))
 obtain⟨J,j⟩:=fuF q O on e
 change q=(ι l)^2*V+(ι ν)^2*O at a
 have o:((J+ι ν)/ι l)^2=V/O:=by
  rw[div_pow,add_pow_char _ _ 2,j,a]
  field_simp[t,s]
  linear_combination (ι ν)^2*O*CharTwo.two_eq_zero (R:=E)
 obtain⟨yn,yd,ydn,XA,auY⟩:=eep ((J+ι ν)/ι l)
 have k:ι yd≠0:=fun h=>ydn ((IsFractionRing.injective F[X] E) (by simpa using h))
 let b:=O/(ι yd)^2
 have d:O=b*(ι yd)^2:=(div_mul_cancel₀ _ (pow_ne_zero 2 k)).symm
 rw[auY,div_pow] at o
 have n:V=b*(ι yn)^2:=by
  have v:=(div_eq_div_iff (pow_ne_zero 2 k) on).mp o
  unfold b
  field_simp[k]
  linear_combination -v
 have p:awj f=V+ι c*Xf*O:=by
  dsimp[V]
  rw[add_assoc,CharTwo.add_self_eq_zero,add_zero]
 refine⟨⟨yn,yd,ydn,XA,b,div_ne_zero on (pow_ne_zero 2 k),d,n,?_,?_,?_⟩⟩
 ·calc
   f=(awj f)^2+Xf*O^2:=utC f
   _=_:=by
    rw[p,n,d]
    simp only[Kr,map_add,map_mul,map_pow,add_pow_char _ _ 2]
    ring
 ·change q=(ι l)^2*V+(ι ν)^2*O at a
  rw[a,n,d]
  simp only[aDT,map_add,map_mul,add_pow_char _ _ 2]
  ring
 ·rw[m]
  have g (u v:F[X]):(u+v)^4=u^4+v^4:=by
   simp only[show 4=2*2 by decide,pow_mul,add_pow_char _ _ 2]
  simp only[aDT,Kr,g]
  linear_combination -(l^4*yn^4)*CharTwo.two_eq_zero (R:=F[X])
lemma dhu{c l ν M:F[X]}
  (a:M=ν^4+l^4*(X+c^2*X^2))(f:E):
  Hj (ι M*f)=(ι l)^2*(awj f+ι c*Xf*Hj f)+(ι ν)^2*Hj f:=by
 have m:ι M=((ι ν)^2+(ι l)^2*ι c*Xf)^2+Xf*((ι l)^2)^2:=by
  rw[a]
  simp only[map_add,map_mul,map_pow,add_pow_char _ _ 2]
  ring
 obtain⟨ev,od⟩:=u2o m
 rw[hN8,ev,od]
 ring
lemma lhD{c l ν M:F[X]}{f q:E}(A:PG c l ν M f q)
  (d:l≠0)(a:M=ν^4+l^4*(X+c^2*X^2))
  (e:Hj A.next≠0)
  (b:Hj ((awj A.next+ι c*Xf*Hj A.next)*Hj A.next)=0):
  Nonempty (PG c l ν M A.next (Hj (ι M*A.next))):=by
 apply hDX _ _ d a e (dhu a A.next)
 let U:=Hj A.next
 let V:=awj A.next+ι c*Xf*U
 have z:rationalDerivative (V*U)=0:=by rw[rationalDerivative,b,zero_pow (by decide)]
 rw[dhu a]
 change rationalDerivative (((ι l)^2*V+(ι ν)^2*U)*U)=0
 have split:(((ι l)^2*V+(ι ν)^2*U)*U)=(ι l)^2*(V*U)+(ι ν*U)^2:=by ring
 rw[split,ufR,
  (uh9 _).2 ⟨ι ν*U,rfl⟩,
  TA,(uh9 _).2 ⟨ι l,rfl⟩,
  z,zero_mul,mul_zero,add_zero,add_zero]
lemma eg5(c yn yd:F[X])(f:E):
  Hj (f*ι (Kr c yn yd))=
   Hj f*(ι yn)^2+(awj f+ι c*Xf*Hj f)*(ι yd)^2:=by
 have m:ι (Kr c yn yd)=((ι yn)^2+(ι yd)^2*ι c*Xf)^2+Xf*((ι yd)^2)^2:=by
  simp only[Kr,map_add,map_mul,map_pow,add_pow_char _ _ 2]
  ring
 obtain⟨ev,od⟩:=u2o m
 rw[hN8,ev,od]
 ring
lemma hD1{c l ν M:F[X]}{f q:E}
  (A:PG c l ν M f q)
  (B:PG c l ν M A.next (Hj (ι M*A.next))):
  Hj (A.next*ι (Kr c A.num A.den))=
   B.next*(ι (A.num*B.den+B.num*A.den))^2:=by
 rw[eg5,B.even_eq,B.odd_eq,map_add,map_mul,map_mul,add_pow_char _ _ 2]
 ring
lemma lhx{c l ν M:F[X]}{f q:E}
  (A:PG c l ν M f q)(a:rationalDerivative q≠0):
  Hj A.next≠0:=by
 intro h
 apply a
 change (Hj q)^2=0
 rw[A.wronskian,mul_comm A.next,cLQ,h,mul_zero,zero_pow (by decide)]
lemma lhB{c l ν M:F[X]}{f q:E}
  (A:PG c l ν M f q)(a b v d R:E)
  (m:a*b=ι M*f)(n:q≠0)
  (e:v=d+(ι l)^2*ι M*a*R^2/q):
  let G:=ι (aDT l ν A.num A.den)
  Hj (b*v)=Hj (b*d)+ι l*ι M*R/G*Hj (A.next*ι (Kr c A.num A.den)) /\
  Hj (a*v)=Hj (a*d)+ι l*a*R/(A.next*G)*Hj (ι M*A.next):=by
 let G:=ι (aDT l ν A.num A.den)
 have g:q=A.next*G^2:=A.wronskian
 have k:G≠0:=fun h=>n (by rw[g,h,zero_pow (by decide),mul_zero])
 have p:b*((ι l)^2*ι M*a*R^2/q)=(ι l*ι M*R/G)^2*(A.next*ι (Kr c A.num A.den)):=by
  conv_lhs=>rw[g]
  field_simp[A.next_ne,k]
  have j:a*b=ι M*(A.next^2*ι (Kr c A.num A.den)):=m.trans (congrArg (ι M*·) A.factor)
  linear_combination ((ι l)^2*ι M*R^2)*j
 have o:a*((ι l)^2*ι M*a*R^2/q)=(ι l*a*R/(A.next*G))^2*(ι M*A.next):=by
  conv_lhs=>rw[g]
  field_simp[A.next_ne,k]
 constructor
 ·rw[e,mul_add,odd_add,p,cLQ]
 ·rw[e,mul_add,odd_add,o,cLQ]
omit [PerfectRing F 2] in
lemma uic{c yn yd:F[X]}(e:IsCoprime yn yd):
  Separable (Kr c yn yd):=by
 have b (p:F[X]):(p^4).derivative=0:=by
  rw[show (4:ℕ)=2*2 by decide,pow_mul,pow_two,derivative_mul,mul_comm (derivative (p^2)) (p^2)]
  exact CharTwo.add_self_eq_zero _
 have a (p:F[X]):(p^2).derivative=0:=by
  rw[pow_two,derivative_mul,mul_comm (derivative p) p]
  exact CharTwo.add_self_eq_zero _
 have f:(Kr c yn yd).derivative=yd^4:=by
  simp only[Kr,derivative_add,derivative_mul,b,derivative_X,a,mul_zero,zero_mul,add_zero,zero_add,mul_one]
 have d:IsCoprime (Kr c yn yd) (yd^4):=by
  obtain⟨u,v,h⟩:IsCoprime (yn^4) (yd^4):=e.pow_left.pow_right
  refine⟨u,v-u*(X+c^2*X^2),?_⟩
  unfold Kr
  linear_combination h
 rw[separable_def,f]
 exact d
omit [PerfectRing F 2] in
lemma hDW{c yn yd:F[X]}(a:IsCoprime yn yd):
  Squarefree (Kr c yn yd):=
 (uic a).squarefree
lemma lvT(c yn yd:F[X])(f:yd≠0)(d:E)
  (e:Hj (d*ι (Kr c yn yd))=0):
  Hj ((awj d+ι c*Xf*Hj d)*Hj d)=0:=by
 let U:=Hj d
 let V:=awj d+ι c*Xf*U
 have g:ι yd≠0:=fun h=>f ((IsFractionRing.injective F[X] E) (by simpa using h))
 rw[eg5] at e
 change U*(ι yn)^2+V*(ι yd)^2=0 at e
 have h:V*(ι yd)^2=U*(ι yn)^2:=
  ((eq_neg_of_add_eq_zero_left e).trans (CharTwo.neg_eq _)).symm
 have s:V*U=(U*ι yn/ι yd)^2:=by
  rw[div_pow]
  apply(eq_div_iff (pow_ne_zero 2 g)).mpr
  linear_combination U*h
 exact(u2o (u:=V*U) (a:=U*ι yn/ι yd) (b:=0) (by simpa using s)).2
omit [PerfectRing F 2] in
lemma fm0{c l ν M yn yd:F[X]}
  (b:M*yd^4=l^4*Kr c yn yd+(aDT l ν yn yd)^4)
  (R T:E):
  (ι yd*R+ι (aDT l ν yn yd)*T)^4+(ι l)^4*ι (Kr c yn yd)*T^4=
   (ι yd)^4*(R^4+ι M*T^4):=by
 have a (u v:E):(u+v)^4=u^4+v^4:=by
  simp only[show 4=2*2 by decide,pow_mul,add_pow_char _ _ 2]
 have h:=congrArg ι b
 simp only[map_add,map_mul,map_pow] at h
 rw[a,mul_pow,mul_pow]
 linear_combination -T^4*h
end ProximityPrize.SubmissionBinaryLower.ubQ
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ
section
open Polynomial ubl lY uu7 Fl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 500000
set_option maxRecDepth 5000
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
local notation (priority:=high) "X" => Polynomial.X
private lemma iXr{u v:E}(h:u^2=v^2):u=v:=
 (sq_eq_sq_iff_eq_or_eq_neg.mp h).elim id (fun e=>e.trans (CharTwo.neg_eq _))
private lemma nz(a:K[X])(b:a≠0):ji a≠0:=
 fun h=>b ((IsFractionRing.injective K[X] E) (by simpa [ji] using h))
private lemma lp9{F:Type*} [Field F](M:F[X])(c:F)
  (h:M.derivative=C c):M.coeff 1=c:=by
 have e:=congrArg (fun P:F[X]=>P.coeff 0) h
 simpa only[coeff_derivative,zero_add,Nat.cast_zero,mul_one,coeff_C_zero] using e
attribute [local irreducible] jF
structure CQ {D:kA}(s:pX D)(p q:K[X])(R T:E) where
 gamma:K
 eta:K
 nu:K[X]
 gamma_ne:gamma≠0
 gamma_eq:gamma^4=jF.coeff 1
 loc:jF=nu^4+(C gamma)^4*(X+(C eta)^2*X^2)
 lU:PG (C eta) (C gamma) nu jF (St D) (ji q)
 line:Ec s=ji p/ji q+
  (ji (C gamma))^2*ji jF*ji (D.gj 2)*R^2/ji q
 nextOdd_ne:Hj lU.next≠0
lemma l4D{D:kA}(s:pX D)(p q:K[X])
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (m:q^2=(D.gj 2*D.gj 1).derivative)
  (on:Hj (St D)≠0)
  (f:umN D q=0)(n:q.derivative≠0)
  (R T:E)(a:(D.f1.map ji).eval (Ec s)/ji (D.gj 2)=
   (ji jF)^3*R^4+(ji jF)^4*T^4):
  Nonempty (CQ s p q R T):=by
 obtain⟨gamma,gamma4,polar⟩:=u0r s p q p2 m R T a
 obtain⟨c0,c1,ν,c0n,mform,_,_,mn,md,_,_,_⟩:=cbA
 have e:jF.coeff 1=c0:=lp9 jF c0 md
 have j:=gamma4.trans e
 have l:gamma≠0:=fun h=>c0n (by rw[<-j,h,zero_pow (by decide)])
 let η:=(frobeniusEquiv K 2).symm (c1/c0)
 have η2:η^2=c1/c0:=frobeniusEquiv_symm_pow_p _ _ _
 have r:gamma^4*η^2=c1:=by rw[j,η2,mul_comm,div_mul_cancel₀ _ c0n]
 have c:jF=ν^4+(C gamma)^4*(X+(C η)^2*X^2):=by
  have b:C (gamma^4)*(C (η^2)*(X:K[X])^2)=C c1*X^2:=by
   rw[<-mul_assoc,<-C_mul,r]
  rw[mform,<-C_pow,<-C_pow,mul_add,b,j]
  ring
 have o:ji jF*St D=ji (D.gj 2*D.gj 1):=by
  unfold St
  rw[mul_comm,div_mul_cancel₀ _ (nz _ mn)]
 have u:ji q=Hj (ji jF*St D):=by
  apply iXr
  change (ji q)^2=rationalDerivative (ji jF*St D)
  rw[o,ufU,<-m,map_pow]
 have d:=u.trans (dhu c (St D))
 obtain⟨L⟩:=hDX (St D) (ji q) (C_ne_zero.mpr l) c on d f
 have t:ji q≠0:=nz _ (fun h=>n (by rw[h,derivative_zero]))
 have k:rationalDerivative (ji q)≠0:=by
  rw[ufU]
  exact nz _ n
 have g:Ec s=ji p/ji q+
   (ji (C gamma))^2*ji jF*ji (D.gj 2)*R^2/ji q:=by
  rw[<-add_div]
  apply(eq_div_iff t).mpr
  linear_combination polar-(ji p)*CharTwo.two_eq_zero (R:=E)
 exact⟨⟨gamma,η,ν,l,gamma4,c,L,g,lhx L k⟩⟩
namespace CQ
variable {D:kA}{s:pX D}{p q:K[X]}{R T:E}
noncomputable def G (A:CQ s p q R T):K[X]:=
 aDT (C A.gamma) A.nu A.lU.num A.lU.den
noncomputable def «Y» (A:CQ s p q R T):K[X]:=
 Kr (C A.eta) A.lU.num A.lU.den
noncomputable def P (A:CQ s p q R T):E:=
 Hj (A.lU.next*ji A.Y)
noncomputable def Q (A:CQ s p q R T):E:=
 Hj (ji jF*A.lU.next)
noncomputable def aAP (A:CQ s p q R T):E:=
 let U:=Hj A.lU.next
 Hj ((awj A.lU.next+ji (C A.eta)*ji (X:K[X])*U)*U)
noncomputable def phi (A:CQ s p q R T):E:=
 ji A.lU.den*R+ji A.G*T
lemma cN6(A:CQ s p q R T)(h:A.aAP≠0):
 A.P≠0:=fun z=>h (lvT _ _ _ A.lU.abU _ z)
lemma cMT(A:CQ s p q R T)(f:q≠0):
  let a:=ji (D.gj 2)
  let b:=ji (D.gj 1)
  let v:=Ec s
  let c:=ji p/ji q
  Hj (b*v)=Hj (b*c)+ji (C A.gamma)*ji jF*R/ji A.G*A.P /\
  Hj (a*v)=Hj (a*c)+ji (C A.gamma)*a*R/(A.lU.next*ji A.G)*A.Q:=by
 have d:jF≠0:=by
  obtain⟨_,_,_,_,_,_,_,hn,_,_,_,_⟩:=cbA
  exact hn
 have e:ji (D.gj 2)*ji (D.gj 1)=ji jF*St D:=by
  unfold St
  rw[mul_comm (ji jF),div_mul_cancel₀ _ (nz _ d),map_mul]
 exact lhB A.lU _ _ _ _ R e (nz _ f) A.line
lemma bsm(A:CQ s p q R T)(r:K[X])
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (d:q^2=(D.gj 2*D.gj 1).derivative)
  (e:r^2=(D.gj 1*D.gj 0).derivative)
  (a:(D.f1.map ji).eval (Ec s)/ji (D.gj 2)=
   (ji jF)^3*R^4+(ji jF)^4*T^4):
  Uy s q r=A.lU.next*A.phi^2:=by
 obtain⟨_,_,_,_,_,_,_,hn,_,_,_,_⟩:=cbA
 have b:=(u4w s p q r p2 d e R T a).1
 unfold Uy
 rw[add_comm (ji r),b,mul_comm ((ji jF)^2),mul_div_cancel_right₀ _ (pow_ne_zero _ (nz _ hn))]
 rw[phi,add_pow_char _ _ 2]
 have c:ji q=A.lU.next*(ji A.G)^2:=A.lU.wronskian
 linear_combination R^2*A.lU.odd_eq+T^2*c
lemma mme(A:CQ s p q R T)(a:A.aAP=0):
  ∃ B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q,
   A.P=B.next*(ji (A.lU.num*B.den+B.num*A.lU.den))^2 /\
   Squarefree (Kr (C A.eta) B.num B.den):=by
 obtain⟨B⟩:=lhD A.lU (C_ne_zero.mpr A.gamma_ne) A.loc A.nextOdd_ne a
 exact⟨B,hD1 A.lU B,hDW B.coprime⟩
end CQ
lemma l49{D:kA}(s:pX D)(p q:K[X])
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (f:q^2=(D.gj 2*D.gj 1).derivative)
  (on:Hj (St D)≠0)
  (c:umN D q=0)(g:q.derivative≠0)
  (R T:E)(a:(D.f1.map ji).eval (Ec s)/ji (D.gj 2)=
   (ji jF)^3*R^4+(ji jF)^4*T^4):
  ∃ A:CQ s p q R T,
   Squarefree A.Y /\
   ((A.aAP≠0/\A.P≠0) \/
    ∃ B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q,
     A.aAP=0 /\
     (let W:=A.lU.num*B.den+B.num*A.lU.den
      let e:=aDT (C A.gamma) A.nu B.num B.den
      let b:=Kr (C A.eta) B.num B.den
      let Φz:=ji B.den*R+ji e*T
      A.P=B.next*(ji W)^2/\Squarefree b /\
       Φz^4+(ji (C A.gamma))^4*ji b*T^4=
        (ji B.den)^4*(R^4+ji jF*T^4))):=by
 obtain⟨A⟩:=l4D s p q p2 f on c g R T a
 refine⟨A,hDW A.lU.coprime,?_⟩
 by_cases d:A.aAP=0
 ·obtain⟨B,Peq,Ysf⟩:=A.mme d
  exact Or.inr ⟨B,d,Peq,Ysf,fm0 B.amW R T⟩
 ·exact Or.inl ⟨d,A.cN6 d⟩
end
section
open Polynomial
set_option maxHeartbeats 2500000
set_option maxRecDepth 6100
section Generic
variable {F:Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "E" => FractionRing F[X]
local notation "ι" => (algebraMap F[X] E)
lemma uwc{u:E}(h:rationalDerivative u=0):Hj u=0:=by
 by_contra z
 exact pow_ne_zero 2 z h
lemma dhv(x:F)(u:E)(n:ℤ)(h:n<=ord x u)
  (b:Hj u≠0):n/2<=ord x (Hj u):=by
 have a:rationalDerivative u≠0:=pow_ne_zero _ b
 have c:u≠0:=fun z=>a (by rw[z,umm])
 have e:=usS x c a n h
 change n-n%2<=ord x ((Hj u)^2) at e
 rw[tI x b] at e
 change n-n%2<=2*ord x (Hj u) at e
 omega
lemma hDY(x:F)(u:E)(n:ℤ)(h:u=0\/n<=ord x u):
  Hj u=0\/n/2<=ord x (Hj u):=by
 by_cases a:Hj u=0
 ·exact Or.inl a
 have b:u≠0:=fun z=>a (uwc (by rw[z,umm]))
 exact Or.inr (dhv x u n (h.resolve_left b) a)
private lemma edy(x:F)(u v:E)(n:ℤ)
  (h:n<=ord x u)(c:0<=ord x v):
  u*v^2=0\/n<=ord x (u*v^2):=by
 by_cases b:u=0
 ·exact Or.inl (by rw[b,zero_mul])
 by_cases a:v=0
 ·exact Or.inl (by rw[a,zero_pow (by decide:(2:ℕ)≠0),mul_zero])
 rw[sC x b (pow_ne_zero _ a),tI x a]
 exact Or.inr (by omega)
lemma lhA(x:F){f V P Q C yn yd nu gamma eta:E}
  (fN:f≠0)(g:C≠0)(M:gamma≠0)
  (g0:ord x gamma=0)(T:0<=ord x eta)
  (ny:0<=ord x yn)(dy:0<=ord x yd)(R:0<=ord x nu)
  (s:(yd≠0/\ord x yd=0)\/(yn≠0/\ord x yn=0))
  (u:V=awj f+eta*ι (Polynomial.X:F[X])*Hj f)
  (j:P=Hj f*yn^2+V*yd^2)(A:Q=gamma^2*V+nu^2*Hj f)
  (b:C=Hj (V*Hj f)):
  P≠0/\Q≠0 /\
  let d:=ord x f/2
  d<=ord x P/\d<=ord x Q /\
  d+(ord x P-d)/2<=ord x C/\d+(ord x Q-d)/2<=ord x C:=by
 let U:=Hj f
 let w:=awj f
 let d:=ord x f/2
 have y:U≠0:=fun z=>g (by
  rw[b,show Hj f=0 from z,mul_zero]
  exact uwc umm)
 have vn:V≠0:=fun z=>g (by rw[b,z,zero_mul];exact uwc umm)
 have W:d<=ord x U:=dhv x f (ord x f) le_rfl y
 have xx:0<=ord x (ι (Polynomial.X:F[X])):=by rw[ord_algebraMap];positivity
 have v:ι (Polynomial.X:F[X])≠0:=fun e=>X_ne_zero
  ((IsFractionRing.injective F[X] E) (by simpa using e))
 have O:w=0\/d<=ord x w:=by
  by_cases L:w=0
  ·exact Or.inl L
  have p:f=w^2+ι (Polynomial.X:F[X])*U^2:=utC f
  have t:w^2=f+ι (Polynomial.X:F[X])*U^2:=by
   rw[p,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have k:2*d<=ord x f:=by unfold d;omega
  have n:2*d<=ord x (ι (Polynomial.X:F[X])*U^2):=by
   rw[sC x v (pow_ne_zero _ y),tI x y]
   omega
  have l:=uhn x (t ▸ pow_ne_zero 2 L) (Or.inr k) (Or.inr n)
  rw[min_self,<-t,tI x L] at l
  exact Or.inr (by omega)
 have i:d<=ord x V:=by
  have h:eta*ι (Polynomial.X:F[X])*U=0\/d<=ord x (eta*ι (Polynomial.X:F[X])*U):=by
   by_cases m:eta=0
   ·exact Or.inl (by rw[m,zero_mul,zero_mul])
   rw[sC x (mul_ne_zero m v) y,sC x m v]
   exact Or.inr (by omega)
  change V=w+eta*ι (Polynomial.X:F[X])*U at u
  have l:=uhn x (u ▸ vn) O h
  rwa [min_self,<-u] at l
 have G:Hj (U*P)=yd*C:=by
  rw[j,show U*(Hj f*yn^2+V*yd^2)=(U*yn)^2+yd^2*(V*U) by dsimp only[U];ring,
   odd_add,cLQ,uwc (uhJ _),zero_add,<-b]
 have H:Hj (V*P)=yn*C:=by
  rw[j,show V*(Hj f*yn^2+V*yd^2)=yn^2*(V*U)+(V*yd)^2 by dsimp only[U];ring,
   odd_add,cLQ,uwc (uhJ _),add_zero,<-b]
 have J:Hj (U*Q)=gamma*C:=by
  rw[A,show U*(gamma^2*V+nu^2*Hj f)=gamma^2*(V*U)+(nu*U)^2 by dsimp only[U];ring,
   odd_add,cLQ,uwc (uhJ _),add_zero,<-b]
 have o:Hj (0:E)=0:=uwc umm
 have I:P≠0:=by
  intro z
  rcases s with ⟨yn,D⟩|⟨yn,D⟩
  ·rw[z,mul_zero,o] at G
   exact mul_ne_zero yn g G.symm
  ·rw[z,mul_zero,o] at H
   exact mul_ne_zero yn g H.symm
 have N:Q≠0:=by
  intro z
  rw[z,mul_zero,o] at J
  exact mul_ne_zero M g J.symm
 have q:d<=ord x P:=by
  change P=U*yn^2+V*yd^2 at j
  have a:=uhn x (j ▸ I)
   (edy x U yn d W ny) (edy x V yd d i dy)
  rwa [min_self,<-j] at a
 have r:d<=ord x Q:=by
  have S:Q=V*gamma^2+U*nu^2:=by rw[A];dsimp only[U];ring
  have a:=uhn x (S ▸ N)
   (edy x V gamma d i (by omega))
   (edy x U nu d W R)
  rwa [min_self,<-S] at a
 have cP:d+(ord x P-d)/2<=ord x C:=by
  rcases s with ⟨yn,D⟩|⟨yn,D⟩
  ·have B:Hj (U*P)≠0:=G.symm ▸ mul_ne_zero yn g
   have c:=dhv x (U*P) (d+ord x P) (by rw[sC x y I];omega) B
   rw[G,sC x yn g,D,zero_add] at c
   omega
  ·have B:Hj (V*P)≠0:=H.symm ▸ mul_ne_zero yn g
   have c:=dhv x (V*P) (d+ord x P) (by rw[sC x vn I];omega) B
   rw[H,sC x yn g,D,zero_add] at c
   omega
 have cQ:d+(ord x Q-d)/2<=ord x C:=by
  have B:Hj (U*Q)≠0:=J.symm ▸ mul_ne_zero M g
  have c:=dhv x (U*Q) (d+ord x Q) (by rw[sC x y N];omega) B
  rw[J,sC x M g,g0,zero_add] at c
  omega
 exact⟨I,N,q,r,cP,cQ⟩
