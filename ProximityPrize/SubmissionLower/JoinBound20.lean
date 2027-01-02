import ProximityPrize.SubmissionLower.LegacyPart177
import ProximityPrize.SubmissionLower.Paired7101
import ProximityPrize.SubmissionLower.Sky005
import ProximityPrize.SubmissionLower.SectionAxis
import ProximityPrize.SubmissionLower.SummitRescue7101
set_option linter.all false

set_option Elab.async false

private theorem Dp{p:Prop}(h:p:=by decide):p:=h
private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
namespace baw.Lift
noncomputable section
open dZX.dZY.kbM (kbL keb kec kfm kfn)
open K1 (I K p)
open a6C (L a7X)
open dZW (ftJ SeedField dZ0 dZR d0b kfX kbG kfL)
open dZX.dZY (dZ1 fuu hasse2 kdJ kdL kdH kdK kc7)
open dRo.dRq dRp.adI
open scoped Classical
variable{R:Type} [CommRing R]
def mVu(x y z:R):kbL (Triple R):=
 mBc (mA6 (MvPolynomial.C x) (mBa 0))
  (mBc (mA6 (MvPolynomial.C y) (mBa 1)) (mA6 (MvPolynomial.C z) (mBa 2)))
lemma mVz(x y z c:R):mVu x y z (MvPolynomial.C c)=0:=by
 simp[mVu,mBd,mA7,mBb]
lemma mVA(x y z:R)(i:Fin 3):
  mVu x y z (MvPolynomial.X i)=MvPolynomial.C (![x,y,z] i):=by
 fin_cases i<;>simp[mVu,mBd,mA7,mBb,MvPolynomial.pderiv_X,Pi.single_apply]
lemma mVB(x y z a b c l m n:R)(i:Fin 3):
  mVu x y z (mBj a b c l m n i)=MvPolynomial.C
   (![a*x,a*y+b*x,a*z+b*y+c*x] i):=by
 fin_cases i<;>simp[mBj,kbL.leibniz,mVA,mVz]
lemma mVw(D:kbL R)(a:R):
  kfm D (Polynomial.C a)=Polynomial.C (D a):=by
 ext i
 simp only[kfn,Polynomial.coeff_C]
 split_ifs<;>simp
lemma mVx(D:kbL R)(i:ℕ)(f:Polynomial R):
  kfm D (Polynomial.hasseDeriv i f)=Polynomial.hasseDeriv i (kfm D f):=by
 have hnat (n:ℕ):D (n:R)=0:=by
  induction n with
  | zero=>simp
  | succ n ih=>simp[ih]
 ext j
 simp only[kfn,Polynomial.hasseDeriv_coeff,D.leibniz,hnat,mul_zero,add_zero]
abbrev aB9(U:Polynomial L):=U.map (algebraMap L ftJ)
abbrev tangent(U:Polynomial L):kbL dZ1:=
 mVu (aB9 U) (aB9 U.derivative) (aB9 (hasse2 U))
def seed(a:ftJ):dZ1:=MvPolynomial.C (Polynomial.C a)
def aQI(i:Fin 2)(a:ftJ)(U:Polynomial L):kbL dZ1:=
 mBc (tangent U) (mA6 (seed a) (src i))
abbrev dS(i:Fin 2):kbL (Polynomial SeedField):=
 kfm (keb (mBg i))
lemma mVy(i:Fin 2)(H:Polynomial L):dS i (block H)=0:=by
 ext n
 rw[kfn,block,Polynomial.coeff_map,Polynomial.coeff_zero,
  IsScalarTower.algebraMap_apply L ftJ SeedField,kec,
  MvPolynomial.algebraMap_eq,mBh,map_zero]
lemma mVF{ι:Type}(D:kbL R)(i:ι):
  mBl D (MvPolynomial.X i)=0:=by
 ext d
 rw[mBn,MvPolynomial.coeff_X,MvPolynomial.coeff_zero]
 split_ifs<;>simp
abbrev scalar(a:ftJ):Polynomial SeedField:=Polynomial.C (algebraMap ftJ SeedField a)
lemma mVD(H:Polynomial L)(G:Polynomial SeedField)(U:Polynomial L):
  shift H G (MvPolynomial.C (aB9 U))=MvPolynomial.C (block U):=by
 rw[aoz,aB9,Polynomial.map_map]
 have he:(algebraMap ftJ SeedField).comp (algebraMap L ftJ)=algebraMap L SeedField:=
  RingHom.ext fun a=>(IsScalarTower.algebraMap_apply L ftJ SeedField a).symm
 rw[he]
lemma mVE(H:Polynomial L)(G:Polynomial SeedField)(a:ftJ):
  shift H G (seed a)=MvPolynomial.C (scalar a):=by
 rw[seed,aoz,Polynomial.map_C]
lemma mVC(i:Fin 2)(H:Polynomial L)(G:Polynomial SeedField)(j:Fin 3):
  mA8 i (shift H G (MvPolynomial.X j))=MvPolynomial.C
   (![dS i G,(dS i G).derivative,hasse2 (dS i G)] j):=by
 have hd (P:Polynomial SeedField):dS i P.derivative=(dS i P).derivative:=by
  simpa only[Polynomial.hasseDeriv_one] using mVx (keb (mBg i)) 1 P
 have hh (P:Polynomial SeedField):dS i (hasse2 P)=hasse2 (dS i P):=
  mVx _ 2 P
 have hc (P:Polynomial SeedField):mA8 i (MvPolynomial.C P)=MvPolynomial.C (dS i P):=
  mBm _ _
 have hx (k:Fin 3):mA8 i (MvPolynomial.X k)=0:=mVF _ _
 have hz:hasse2 (0:Polynomial SeedField)=0:=map_zero (Polynomial.hasseDeriv 2)
 rw[aoA]
 fin_cases j<;>simp[mBj,kbL.leibniz,hc,hx,hd,hh,mVy,hz]
lemma mVv(i:Fin 2)(a:ftJ)(H U T:Polynomial L)(G:Polynomial SeedField)
  (x y z:Polynomial SeedField)
  (he:block H*x=block T*(block U-scalar a*dS i G))
  (hf:block H*y+(block H).derivative*x =
   block T*(block U.derivative-scalar a*(dS i G).derivative))
  (hg:block H*z+(block H).derivative*y+hasse2 (block H)*x =
   block T*(block (hasse2 U)-scalar a*hasse2 (dS i G))):
  ∃E:kbL fuu,
   (∀K:Polynomial L,E (MvPolynomial.C (block K))=0) ∧
   ∀P,MvPolynomial.C (block T)*shift H G (aQI i a U P)=E (shift H G P):=by
 let E:=mBc (mVu x y z) (mA6 (MvPolynomial.C (block T)*MvPolynomial.C (scalar a)) (mA8 i))
 refine⟨E,fun K=>by simp[E,mBd,mA7,mVz,mA9],?_⟩
 refine transfer (shift H G) (aQI i a U) E (MvPolynomial.C (block T)) ?_ ?_
 · intro c
   have hs:shift H G (src i (MvPolynomial.C c))=mA8 i (shift H G (MvPolynomial.C c)):=by
    rw[src,mBm,aoz,aoz,mA8,mBm,
     mBo (mBg i) _ (kec (mBg i))]
   rw[aQI,mBd,mA7,tangent,mVz,zero_add,map_mul,hs,mVE,aoz]
   simp[E,mBd,mA7,mVz,mul_assoc]
 · intro j
   have hi:src i (MvPolynomial.X j)=0:=mVF _ _
   unfold E
   rw[aQI,mBd,mA7,hi,mul_zero,add_zero,tangent,mVA,
    mBd,mA7,mVC,aoA,mVB]
   have hz {A:Type} (x y z:A): ![x,y,z] ⟨0,by decide⟩=x:=rfl
   have ho {A:Type} (x y z:A): ![x,y,z] ⟨1,by decide⟩=y:=rfl
   have ht {A:Type} (x y z:A): ![x,y,z] ⟨2,by decide⟩=z:=rfl
   fin_cases j<;>simp only[hz,ho,ht] <;>
    rw[mVD]<;>first | rw[he] | rw[hf] | rw[hg]
   all_goals simp only[map_mul,map_sub];ring
def kfC(H:Polynomial L)(G:Polynomial SeedField)(n:ℕ)
  (T:Polynomial L)(P:dZ1):=
 MvPolynomial.C (block H)^n∣MvPolynomial.C (block T)*shift H G P
lemma kfC.start{H:Polynomial L}{G:Polynomial SeedField}{n:ℕ}{P:dZ1}
  (h:khl H G n P):kfC H G n 1 P:=by
 unfold kfC
 simpa[block,khl] using h
lemma kfC.iter{H T K:Polynomial L}{G:Polynomial SeedField}{n:ℕ}
  {P:dZ1}(h:kfC H G n K P)
  {D:kbL dZ1}{E:kbL fuu}
  (hf:∀R:Polynomial L,E (MvPolynomial.C (block R))=0)
  (he:∀P,MvPolynomial.C (block T)*shift H G (D P)=E (shift H G P))(m:ℕ):
  kfC H G n (K*T^m) (D^[m] P):=by
 induction m with
 | zero=>simpa using h
 | succ m ih=>
  have hh:=mA3 E (hf H) ih
  rw[E.leibniz,hf,←he,mul_zero,add_zero,←mul_assoc] at hh
  rw[Function.iterate_succ_apply',kfC]
  simpa only[pow_succ,←mul_assoc,block,Polynomial.map_mul,map_mul] using hh
end
end baw.Lift
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2600000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
namespace baw.Lift
noncomputable section
open dZX.dZY.kbM (kbL keb kec kfm kfn)
open K1 (I K p)
open a6C (L a7X)
open dZW (ftJ SeedField dZ0 dZR d0b kfX kbG kfL)
open dZX.dZY (dZ1 fuu hasse2 kdJ kdL kdH kdK kc7)
open dRo.dRq dRp.adI
open scoped Classical
variable{H K₀ M U T R D:Polynomial L}{G:Polynomial SeedField}{n:ℕ}
variable{P:dZ1}{i:Fin 2}{a:ftJ}
/-- Preserve the factor M of H when the seed and the jet agree there. -/
lemma kfC.move(h:kfC H G n T P)
  (hH:H=M*K₀)(ha:block M∣block U-scalar a*dS i G)(j:ℕ):
  kfC H G n (T*(K₀^3)^j) ((aQI i a U)^[j] P):=by
 obtain⟨N,hN⟩:=ha
 have hN₁:block U.derivative-scalar a*(dS i G).derivative =
   block M*N.derivative+(block M).derivative*N:=by
  have he:=congrArg Polynomial.derivative hN
  rw[map_sub,Polynomial.derivative_mul,scalar,Polynomial.derivative_C,
   zero_mul,zero_add,Polynomial.derivative_mul,block,Polynomial.derivative_map] at he
  exact he.trans (add_comm _ _)
 have hN₂:block (hasse2 U)-scalar a*hasse2 (dS i G) =
   block M*hasse2 N+(block M).derivative*N.derivative+hasse2 (block M)*N:=by
  have he:=congrArg hasse2 hN
  rw[show ∀x y:Polynomial SeedField,hasse2 (x-y)=hasse2 x-hasse2 y
   from fun x y=>map_sub (Polynomial.hasseDeriv 2) x y,kdL,scalar,
   Polynomial.derivative_C,kdH,zero_mul,add_zero,zero_mul,add_zero,kdL,
   block,kdK] at he
  exact he
 let k:=block K₀
 let x:=k^2*N
 let y:=k^2*N.derivative-k*k.derivative*N
 let z:=k^2*hasse2 N-k*k.derivative*N.derivative+(k.derivative^2-k*hasse2 k)*N
 have hd:block H=block M*k:=by rw[hH];exact Polynomial.map_mul _
 have ht:block (K₀^3)=k^3:=Polynomial.map_pow _ _
 have hh:block H*x=block (K₀^3)*(block U-scalar a*dS i G):=by
  rw[hd,ht,hN]
  unfold x
  ring
 have hh₁:block H*y+(block H).derivative*x =
   block (K₀^3)*(block U.derivative-scalar a*(dS i G).derivative):=by
  rw[hd,ht,hN₁,Polynomial.derivative_mul]
  unfold x y
  ring
 have hh₂:block H*z+(block H).derivative*y+hasse2 (block H)*x =
   block (K₀^3)*(block (hasse2 U)-scalar a*hasse2 (dS i G)):=by
  rw[hd,ht,hN₂,Polynomial.derivative_mul,kdL]
  unfold x y z
  ring
 obtain⟨_,he,hf⟩:=mVv i a H U (K₀^3) G x y z hh hh₁ hh₂
 exact h.iter he hf j
/-- R clears the logarithmic derivatives. Its degree controls the seed cost. -/
structure aNC(H R:Polynomial L):Prop where
 regular:H≠0
 first:H∣R*H.derivative
 second:H∣R^2*hasse2 H
lemma kfC.mU9(h:kfC H G n T P)
  (hc:aNC H R)(i:Fin 2)(j:ℕ):
  kfC H G n (T*(H*R^2)^j) ((src i)^[j] P):=by
 obtain⟨B,hB⟩:=hc.first
 obtain⟨C,hC⟩:=hc.second
 let r:=block R
 let b:=block B
 let c:=block C
 have h₁:r*(block H).derivative=block H*b:=by
  rw[block,Polynomial.derivative_map]
  simpa only[r,b,block,Polynomial.map_mul] using congrArg block hB
 have h₂:r^2*hasse2 (block H)=block H*c:=by
  rw[block,kdK]
  simpa only[r,c,block,Polynomial.map_mul,Polynomial.map_pow] using congrArg block hC
 have ht:block (H*R^2)=block H*r^2:=by simp[block,r,Polynomial.map_mul,Polynomial.map_pow]
 let F:=dS i G
 let x:= -(r^2*F)
 let y:= -(r^2*F.derivative-r*b*F)
 let z:= -(r^2*hasse2 F-r*b*F.derivative+(b^2-c)*F)
 have hs:scalar 1=1:=by simp[scalar]
 have hz:block 0=0:=by simp[block]
 have hz':hasse2 (0:Polynomial L)=0:=map_zero (Polynomial.hasseDeriv 2)
 have ha:block H*x=block (H*R^2)*(block 0-scalar 1*dS i G):=by
  rw[ht,hz,hs]
  unfold x F
  ring
 have hb:block H*y+(block H).derivative*x =
   block (H*R^2)*(block (0:Polynomial L).derivative-scalar 1*(dS i G).derivative):=by
  rw[ht,map_zero,hz,hs]
  unfold x y F
  linear_combination -(r*dS i G)*h₁
 have hd:block H*z+(block H).derivative*y+hasse2 (block H)*x =
   block (H*R^2)*(block (hasse2 0)-scalar 1*hasse2 (dS i G)):=by
  rw[ht,hz',hz,hs]
  unfold x y z F
  linear_combination (b*dS i G-r*(dS i G).derivative)*h₁-dS i G*h₂
 obtain⟨E,he,hf⟩:=mVv i 1 H 0 (H*R^2) G x y z ha hb hd
 have hsame (Q:dZ1):aQI i 1 0 Q=src i Q:=by
  simp[aQI,seed,tangent,aB9,mVu,mBd,mA7,hz']
 simp_rw [hsame] at hf
 exact h.iter he hf j
lemma atL.mWv(P:dZ1)(z:K)(S U:Polynomial L):
  atL (MvPolynomial.C (aB9 U)*P) z S=U*atL P z S:=by
 rw[atL,map_mul,MvPolynomial.eval₂Hom_C,Polynomial.coe_mapRingHom,aB9,
  Polynomial.map_map]
 have he:(kc7 z).comp (algebraMap L ftJ)=RingHom.id L:=by
  ext x
  simp[kc7,MvPolynomial.algebraMap_eq]
 rw[he,Polynomial.map_id]
lemma kfC.mVR{h:ℕ}{D:dZ0 h}{Crt:dZR D}{z:K}
  {f:Polynomial K}(hp:kfC (D.block i) (fuC i Crt) n T P)
  (hr:kbG D z f):
  (D.block i)^n∣T*atL P z (a7X f):=by
 have hv:khl (D.block i) (fuC i Crt) n (MvPolynomial.C (aB9 T)*P):=by
  rw[khl,map_mul,mVD]
  exact hp
 rw[←atL.mWv]
 exact mBC Crt i hv hr _ (by simp)
def kbQ(H:Polynomial L)(C b:ℕ):Prop:=
 ∃R K:Polynomial L, ∃S:Finset L,aNC H R∧R≠0 ∧
  H.natDegree+2*R.natDegree≤C∧K.natDegree≤b ∧
  H=K * ∏x∈S,(Polynomial.X-Polynomial.C x)∧ ∀x∈S,K.eval x≠0
end
end baw.Lift
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2600000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
namespace baw.Lift
noncomputable section
open dZX.dZY.kbM (kbL keb kec kfm kfn)
open K1 (I K p)
open a6C (L a7X)
open dZW (ftJ SeedField dZ0 dZR d0b kfX kbG kfL)
open dZX.dZY (dZ1 fuu hasse2 kdJ kdL kdH kdK kc7)
open dRo.dRq dRp.adI
open scoped Classical
open dZW (kfW)
variable{h:ℕ}{D:dZ0 h}{z:K}{f:Polynomial K}
lemma mV8(i:Fin 2)(Crt:dZR D)(hr:kbG D z f):
  kfW i (Crt.denominator i)≠0:=by
 let e:Polynomial L →+* ftJ:=Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X i)
 have he:(algebraMap ftJ SeedField).comp e=(kfW i).toRingHom:=by
  apply Polynomial.ringHom_ext<;>simp[e,kfW,Polynomial.aeval_def,
   RingHom.comp_apply,MvPolynomial.algebraMap_eq,IsScalarTower.algebraMap_apply L ftJ SeedField]
 have hev:(MvPolynomial.eval (kfX z)).comp e=Polynomial.evalRingHom (kfX z i):=by
  apply Polynomial.ringHom_ext<;>simp[e,RingHom.comp_apply]
 intro hn
 have hz:e (Crt.denominator i)=0:=by
  apply IsFractionRing.injective ftJ SeedField
  rw[map_zero,←RingHom.comp_apply,he]
  exact hn
 apply Crt.regular i (kfX z i) (hr i).1
 change Polynomial.evalRingHom (kfX z i) (Crt.denominator i)=0
 rw[←hev,RingHom.comp_apply,hz,map_zero]
abbrev mWa(i:Fin 2):=scalar (MvPolynomial.X i)
lemma mV9(i:Fin 2)(Crt:dZR D)(hr:kbG D z f):
  block (D.block i) ∣
   (block (D.constant i)+mWa i*block (D.slope i))*fuC i Crt+
    mWa i*block (D.offset i):=by
 let N:=(Crt.abE i).map (kfW i).toRingHom
 let d:=kfW i (Crt.denominator i)
 let B:=block (D.constant i)+mWa i*block (D.slope i)
 have he:(kfW i).toRingHom.comp Polynomial.C=algebraMap L SeedField:=
  RingHom.ext fun x=>(kfW i).commutes x
 have heX:(kfW i).toRingHom Polynomial.X=algebraMap ftJ SeedField (MvPolynomial.X i):=by
  change kfW i Polynomial.X=_
  simp[kfW]
 have hc:block (D.block i)∣B*N+Polynomial.C d*mWa i*block (D.offset i):=by
  obtain⟨q,hq⟩:=Crt.congruence i
  refine⟨q.map (kfW i).toRingHom,?_⟩
  have hm:=congrArg (Polynomial.map (kfW i).toRingHom) hq
  simp only[Polynomial.map_add,Polynomial.map_mul,Polynomial.map_map,Polynomial.map_C,he,
   map_mul,heX] at hm
  exact hm
 have hd:d≠0:=mV8 i Crt hr
 rw[fuC,Polynomial.smul_eq_C_mul]
 have hm:B*(Polynomial.C d⁻¹*N)+mWa i*block (D.offset i) =
   Polynomial.C d⁻¹*(B*N+Polynomial.C d*mWa i*block (D.offset i)):=by
  rw[mul_add,←mul_assoc,←mul_assoc (Polynomial.C d⁻¹) _ (block (D.offset i)),
   ←mul_assoc (Polynomial.C d⁻¹) _ (mWa i),←map_mul,inv_mul_cancel₀ hd,map_one]
  ring
 change block (D.block i)∣B*(Polynomial.C d⁻¹*N)+mWa i*block (D.offset i)
 rw[hm]
 exact hc.mul_left _
lemma mV7(i:Fin 2)(Crt:dZR D)(hr:kbG D z f):
  block (D.block i) ∣
   (block (D.constant i)+mWa i*block (D.slope i))^2*dS i (fuC i Crt)+
    block (D.offset i)*block (D.constant i):=by
 have hc:=mV9 i Crt hr
 have hd:block (D.block i)∣dS i
   ((block (D.constant i)+mWa i*block (D.slope i))*fuC i Crt+
    mWa i*block (D.offset i)):=by
  obtain⟨q,hq⟩:=hc
  rw[hq,kbL.leibniz,mVy,mul_zero,add_zero]
  exact dvd_mul_right _ _
 have hv:dS i (mWa i)=1:=by
  rw[mWa,scalar,dS,mVw,kec]
  simp[mBg,mBb,MvPolynomial.pderiv_X]
 simp only[kbL.map_add,kbL.leibniz,mVy,hv,mul_zero,mul_one,zero_add,add_zero] at hd
 let B:=block (D.constant i)+mWa i*block (D.slope i)
 convert dvd_sub (hd.mul_left B) (hc.mul_left (block (D.slope i))) using 1
 unfold B
 ring
lemma mVS(i:Fin 2)(Crt:dZR D)(hr:kbG D z f)
  (x:L)(hx:(D.block i).eval x=0)(U:Polynomial L):
  ∃a:ftJ,block (Polynomial.X-Polynomial.C x) ∣
    block U-scalar a*dS i (fuC i Crt):=by
 let J:=algebraMap L SeedField
 let C:=(D.constant i).eval x
 let O:=(D.offset i).eval x
 let d:=(D.slope i).eval x
 let B:ftJ:=MvPolynomial.C C+MvPolynomial.X i*MvPolynomial.C d
 have hn:O*C≠0:=by
  intro hn
  obtain⟨q,r,hq⟩:=D.determinant i
  have he:=congrArg (Polynomial.eval x) hq
  simp only[Polynomial.eval_add,Polynomial.eval_mul,hx,Polynomial.eval_one] at he
  change q.eval x*(O*C)+r.eval x*0=1 at he
  simp[hn] at he
 have hd:=Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero (mV7 i Crt hr)
  (show(block (D.block i)).eval (J x)=0 by
   rw[block,Polynomial.eval_map_apply,hx,map_zero])
 let g:=(dS i (fuC i Crt)).eval (J x)
 have hb:(algebraMap ftJ SeedField B)^2*g= -(J (O*C)):=by
  apply eq_neg_of_add_eq_zero_left
  have hj (y:L):algebraMap ftJ SeedField (MvPolynomial.C y)=J y:=by
   rw[show J y=algebraMap L SeedField y by rfl,
    IsScalarTower.algebraMap_apply L ftJ SeedField,MvPolynomial.algebraMap_eq]
  simp only[Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,mWa,scalar,
   Polynomial.eval_C,block,J,Polynomial.eval_map_apply] at hd
  simp only[B,map_add,map_mul,hj]
  exact hd
 refine⟨MvPolynomial.C (-(U.eval x)/(O*C))*B^2,?_⟩
 rw[block,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,Polynomial.dvd_iff_isRoot,
  Polynomial.IsRoot.def,Polynomial.eval_sub,Polynomial.eval_mul,scalar,Polynomial.eval_C,
  block,Polynomial.eval_map_apply,map_mul,map_pow]
 have hj (y:L):algebraMap ftJ SeedField (MvPolynomial.C y)=J y:=by
  rw[show J y=algebraMap L SeedField y by rfl,
   IsScalarTower.algebraMap_apply L ftJ SeedField,MvPolynomial.algebraMap_eq]
 rw[hj,mul_assoc,hb,←map_neg,←map_mul,div_mul_eq_mul_div,neg_mul_neg,
  mul_div_cancel_right₀ _ hn,sub_self]
end
end baw.Lift
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2600000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
namespace baw.Lift
noncomputable section
open dZX.dZY.kbM (kbL keb kec kfm kfn)
open K1 (I K p)
open a6C (L a7X)
open dZW (ftJ SeedField dZ0 dZR d0b kfX kbG kfL)
open dZX.dZY (dZ1 fuu hasse2 kdJ kdL kdH kdK kc7)
open dRo.dRq dRp.adI
open scoped Classical
variable{i:Fin 2}{U:Polynomial L}{a:ftJ}
lemma mVO(i:Fin 2)(U:Polynomial L):src i (MvPolynomial.C (aB9 U))=0:=by
 rw[src,mBm]
 have h:kfm (mBg i) (aB9 U)=0:=by
  ext n
  rw[kfn,aB9,Polynomial.coeff_map,MvPolynomial.algebraMap_eq,
   mBh,Polynomial.coeff_zero]
 rw[h,map_zero]
lemma mVP(i:Fin 2)(U:Polynomial L):Function.Commute (src i) (tangent U):=by
 intro Q
 induction Q using MvPolynomial.induction_on with
 | C c=>
  rw[tangent,mVz,kbL.map_zero,src,mBm,mVz]
 | add A B ha hb=>
  simp only[kbL.map_add,ha,hb]
 | mul_X A j ha=>
  have hc:src i (tangent U (MvPolynomial.X j))=0:=by
   rw[tangent,mVA]
   fin_cases j<;>exact mVO i _
  have hx:src i (MvPolynomial.X j)=0:=mVF _ _
  simp only[kbL.leibniz,kbL.map_add,hc,hx,mul_zero,zero_mul,zero_add,
   add_zero,ha]
  ring
lemma apd(D:kbL dZ1)(n:ℕ)(A B:dZ1):
  D^[n] (A+B)=D^[n] A+D^[n] B:=by
 induction n with
 | zero=>rfl
 | succ n ih=>simp only[Function.iterate_succ_apply',ih,kbL.map_add]
lemma mVM(i:Fin 2)(a b:ftJ)(U:Polynomial L)(Q:dZ1):
  aQI i a U (seed b*Q) =
   seed b*tangent U Q+seed (a*mBg i b)*Q+seed (a*b)*src i Q:=by
 have ht:tangent U (seed b)=0:=mVz _ _ _ _
 have hs:src i (seed b)=seed (mBg i b):=by
  rw[seed,src,mBm,mVw]
  rfl
 have hm (u v:ftJ):seed (u*v)=seed u*seed v:=by simp[seed]
 rw[aQI,mBd,mA7,kbL.leibniz,kbL.leibniz,ht,hs,hm,hm]
 ring
def aOK(z:K)(F U:Polynomial L)(i:Fin 2)(j:ℕ)(Q:dZ1):=
 ∀u v:ℕ,u<j→u+v≤j→atL ((tangent U)^[u] ((src i)^[v] Q)) z F=0
lemma mVN{z:K}{F:Polynomial L}{j:ℕ}{Q:dZ1}
  (hl:aOK z F U i j Q)(a b:ftJ):
  atL ((aQI i a U)^[j] (seed b*Q)) z F=atL (seed b) z F*atL ((tangent U)^[j] Q) z F:=by
 induction j generalizing Q b with
 | zero=>exact map_mul (MvPolynomial.eval₂Hom _ _) _ _
 | succ j ih=>
  have hq:aOK z F U i j Q:=fun u v hu hv=>hl u v (by omega) (by omega)
  have ht:aOK z F U i j (tangent U Q):=by
   intro u v hu hv
   rw[(mVP i U).iterate_left v,←Function.iterate_succ_apply]
   exact hl _ _ (by omega) (by omega)
  have hs:aOK z F U i j (src i Q):=by
   intro u v hu hv
   rw[←Function.iterate_succ_apply]
   exact hl _ _ (by omega) (by omega)
  have hz:atL ((tangent U)^[j] Q) z F=0:=hl j 0 (by omega) (by omega)
  have hs':atL ((tangent U)^[j] (src i Q)) z F=0:=hl j 1 (by omega) (by omega)
  have ha (A B:dZ1):atL (A+B) z F=atL A z F+atL B z F:=by
   rw[atL,map_add]
  rw[Function.iterate_succ_apply,mVM,apd,apd,ha,ha,
   ih ht,ih hq,ih hs,hz,hs',mul_zero,mul_zero,add_zero,add_zero,Function.iterate_succ_apply]
lemma aOK.eq{z:K}{F:Polynomial L}{j:ℕ}{Q:dZ1}
  (hl:aOK z F U i j Q)(a:ftJ):
  atL ((aQI i a U)^[j] Q) z F=atL ((tangent U)^[j] Q) z F:=by
 simpa only[seed,map_one,one_mul,atL] using mVN hl a 1
end
end baw.Lift
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2600000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
namespace baw.Lift
noncomputable section
open dZX.dZY.kbM (kbL keb kec kfm kfn)
open K1 (I K p)
open a6C (L a7X)
open dZW (ftJ SeedField dZ0 dZR d0b kfX kbG kfL)
open dZX.dZY (dZ1 fuu hasse2 kdJ kdL kdH kdK kc7)
open dRo.dRq dRp.adI
open scoped Classical
variable{h n C b:ℕ}{D:dZ0 h}{Crt:dZR D}{i:Fin 2}
variable{z:K}{f:Polynomial K}{P:dZ1}{T U:Polynomial L}{j:ℕ}
lemma kfC.mVQ
  (hp:kfC (D.block i) (fuC i Crt) n T P)
  (hr:kbG D z f)(hl:aOK z (a7X f) U i j P)
  {M N:Polynomial L}(he:D.block i=M*N)(hc:IsCoprime M N)
  {a:ftJ}(ha:block M∣block U-scalar a*dS i (fuC i Crt)):
  M^n∣T*atL ((tangent U)^[j] P) z (a7X f):=by
 have hv:=(hp.move he ha j).mVR hr
 rw[hl.eq,he,mul_pow,mul_right_comm T] at hv
 exact(hc.pow_right.pow).dvd_of_dvd_mul_right ((dvd_mul_right _ _).trans hv)
abbrev pt(x:L):=Polynomial.X-Polynomial.C x
lemma kfC.kb0
  (hp:kfC (D.block i) (fuC i Crt) n T P)
  (hr:kbG D z f)(hl:aOK z (a7X f) U i j P)
  {M:Polynomial L}{S:Finset L}(he:D.block i=M*∏x∈S,pt x)
  (hc:∀x∈S,M.eval x≠0)(hu:M∣U):
  (D.block i)^n∣T*atL ((tangent U)^[j] P) z (a7X f):=by
 have hcop (x:L) (hx:x∈S):IsCoprime (pt x) M:=
  (Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr (by
   rw[Polynomial.dvd_iff_isRoot];exact hc x hx)
 have hcop' (x y:L) (hne:x≠y):IsCoprime (pt x) (pt y):=
  Polynomial.pairwise_coprime_X_sub_C (Function.injective_id (α:=L)) hne
 rw[he,mul_pow]
 apply(IsCoprime.prod_left hcop).symm.pow.mul_dvd
 · apply hp.mVQ hr hl he (IsCoprime.prod_left hcop).symm (a:=0)
   simpa[scalar,block] using map_dvd (Polynomial.mapRingHom (algebraMap L SeedField)) hu
 rw[←Finset.prod_pow]
 apply Finset.prod_dvd_of_coprime (fun x _ y _ hxy=>(hcop' x y hxy).pow)
 intro x hx
 have hx':D.block i=pt x*(M * ∏y∈S.erase x,pt y):=by
  rw[he,←Finset.mul_prod_erase _ _ hx,mul_left_comm]
 have hxx:(D.block i).eval x=0:=by rw[hx',Polynomial.eval_mul];simp[pt]
 obtain⟨a,ha⟩:=mVS i Crt hr x hxx U
 apply hp.mVQ hr hl hx' _ ha
 exact(hcop x hx).mul_right (IsCoprime.prod_right
  (fun y hy=>hcop' x y (Finset.mem_erase.mp hy).1.symm))
structure aeH(H:Polynomial L) (C b:ℕ) where
 R:Polynomial L
 M:Polynomial L
 S:Finset L
 clear:aNC H R
 rne:R≠0
 cost:H.natDegree+2*R.natDegree≤C
 size:M.natDegree≤b
 split:H=M * ∏x∈S,pt x
 regular:∀x∈S,M.eval x≠0
lemma kbQ.agt{H:Polynomial L}(hs:kbQ H C b):Nonempty (aeH H C b):=by
 obtain⟨R,M,S,hc,hr,hd,hm,he,hx⟩:=hs
 exact⟨⟨R,M,S,hc,hr,hd,hm,he,hx⟩⟩
variable{H:Polynomial L}
lemma aeH.ne(m:aeH H C b):m.M≠0:=
 fun e=>m.clear.regular (by rw[m.split,e,zero_mul])
def aeH.weight(m:aeH H C b)(a:ℕ):=(H*m.R^2)^a
lemma aeH.khx(m:aeH H C b)(a:ℕ):m.weight a≠0:=
 pow_ne_zero _ (mul_ne_zero m.clear.regular (pow_ne_zero _ m.rne))
lemma aeH.khw(m:aeH H C b)(a:ℕ):(m.weight a).natDegree≤C*a:=by
 rw[weight,Polynomial.natDegree_pow,Polynomial.natDegree_mul m.clear.regular (pow_ne_zero _ m.rne),
  Polynomial.natDegree_pow,mul_comm C]
 exact Nat.mul_le_mul_left _ m.cost
lemma aeH.kcF(m:aeH (D.block i) C b)
  (hv:khl (D.block i) (fuC i Crt) n P)
  (a:ℕ)(hr:kbG D z f)(hu:m.M∣U)
  (hl:aOK z (a7X f) U i j ((src i)^[a] P)):
  (D.block i)^n∣m.weight a*atL ((tangent U)^[j] ((src i)^[a] P)) z (a7X f):=by
 have hp:=(kfC.start hv).mU9 m.clear i a
 rw[one_mul] at hp
 exact hp.kb0 hr hl m.split m.regular hu
end
end baw.Lift
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2600000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
namespace baw.Lift
noncomputable section
open dZX.dZY.kbM (kbL keb kec kfm kfn)
open K1 (I K p)
open a6C (L a7X)
open dZW (ftJ SeedField dZ0 dZR d0b kfX kbG kfL)
open dZX.dZY (dZ1 fuu hasse2 kdJ kdL kdH kdK kc7)
open dRo.dRq dRp.adI
open scoped Classical
open dZV (jet)
open kbI (line hOl)
abbrev mVI(z:K) (F U:Polynomial L):
  dZ1 →+* Polynomial (Polynomial L):=
 (MvPolynomial.eval₂Hom Polynomial.C (fun i:Fin 3=>
  Polynomial.C (jet F i)+Polynomial.C (jet U i)*Polynomial.X)).comp
   (MvPolynomial.map (Polynomial.mapRingHom (kc7 z)))
lemma mVJ(z:K)(F U:Polynomial L)(A:Polynomial ftJ):
  mVI z F U (MvPolynomial.C A)=Polynomial.C (A.map (kc7 z)):=by
 rw[mVI,RingHom.comp_apply,MvPolynomial.map_C,MvPolynomial.eval₂Hom_C]
 rfl
lemma mVL(z:K)(F U V:Polynomial L):
  mVI z F U (MvPolynomial.C (aB9 V))=Polynomial.C V:=by
 rw[mVJ,aB9,Polynomial.map_map]
 have he:(kc7 z).comp (algebraMap L ftJ)=RingHom.id L:=by
  ext x
  simp[kc7,MvPolynomial.algebraMap_eq]
 rw[he,Polynomial.map_id]
lemma mVK(z:K)(F U:Polynomial L)(j:Fin 3):
  mVI z F U (MvPolynomial.X j) =
   Polynomial.C (jet F j)+Polynomial.C (jet U j)*Polynomial.X:=by
 rw[mVI,RingHom.comp_apply,MvPolynomial.map_X,MvPolynomial.eval₂Hom_X']
def mVG:kbL (Polynomial (Polynomial L)) where
 toFun:=Polynomial.derivative
 map_add':=fun _ _=>map_add _ _ _
 map_mul' A B:=by rw[Polynomial.derivative_mul];ring
lemma mVH(z:K)(F U:Polynomial L)(P:dZ1):
  kbI.line (specialize (tangent U P) z) F U=(kbI.line (specialize P z) F U).derivative:=by
 have hc (A:Polynomial ftJ):
   1*mVI z F U (tangent U (MvPolynomial.C A)) =
    mVG (mVI z F U (MvPolynomial.C A)):=by
  rw[tangent,mVz,map_zero,mul_zero,mVJ]
  exact(Polynomial.derivative_C).symm
 have hx (j:Fin 3):
   1*mVI z F U (tangent U (MvPolynomial.X j)) =
    mVG (mVI z F U (MvPolynomial.X j)):=by
  rw[tangent,mVA,one_mul,mVK]
  have he (A:Polynomial (Polynomial L)):mVG A=A.derivative:=rfl
  rw[he,map_add,Polynomial.derivative_C,Polynomial.derivative_mul,Polynomial.derivative_C,
   zero_mul,zero_add,zero_add,Polynomial.derivative_X,mul_one]
  have hs: ![aB9 U,aB9 U.derivative,aB9 (hasse2 U)] j =
    aB9 (jet U j):=by fin_cases j<;>simp[jet,hasse2,Polynomial.hasseDeriv_one]
  rw[hs,mVL]
 have h:=transfer (mVI z F U) (tangent U) mVG 1 hc hx P
 rw[one_mul] at h
 exact h
lemma kgI(z:K)(F U:Polynomial L)(P:dZ1)(j:ℕ):
  atL ((tangent U)^[j] P) z F =
   Polynomial.C (j.factorial:L)*(kbI.line (specialize P z) F U).coeff j:=by
 have ht (n:ℕ):kbI.line (specialize ((tangent U)^[n] P) z) F U =
   Polynomial.derivative^[n] (kbI.line (specialize P z) F U):=by
  induction n with
  | zero=>rfl
  | succ n ih=>rw[Function.iterate_succ_apply',mVH,ih,Function.iterate_succ_apply']
 have h0:=hOl (specialize ((tangent U)^[j] P) z) F U 0
 rw[zero_smul,add_zero,mBq,ht,map_zero,←Polynomial.coeff_zero_eq_eval_zero,
  Polynomial.coeff_iterate_derivative,Nat.zero_add,Nat.descFactorial_self,nsmul_eq_mul] at h0
 rw[←h0,map_natCast]
lemma kdg{j:ℕ}(hj:j<p):IsUnit (Polynomial.C (j.factorial:L)):=by
 let:CharP L p:=charP_of_injective_ringHom (algebraMap K L).injective p
 have hp:=CharP.char_is_prime_of_two_le K p (by decide)
 have hn:(j.factorial:L)≠0:=fun hz=>(not_le_of_gt hj)
  (hp.dvd_factorial.mp ((CharP.cast_eq_zero_iff L p _).mp hz))
 exact(isUnit_iff_ne_zero.mpr hn).map Polynomial.C
end
end baw.Lift
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 620000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
namespace baw.Lift
noncomputable section
open dZX.dZY.kbM (kbL keb kec kfm kfn)
open K1 (I K p)
open a6C (L a7X)
open dZW (ftJ SeedField dZ0 dZR d0b kfX kbG kfL)
open dZX.dZY (dZ1 fuu hasse2 kdJ kdL kdH kdK kc7)
open dRo.dRq dRp.adI
open scoped Classical
open dZX.dZY (ft7)
open K1 (node)
open dZV (dZZ)
open kbI (line hOl kcp ke6)
open ieG (akH kei beZ keh)
variable{D w t u A₀ A₁ k W m τ C q:ℕ}{P:dZ1}
variable{word:I→ L}{S T:ℕ}{z:K}{f:Polynomial K}
variable{h a b n v j:ℕ}{Dpole:dZ0 h}{Crt:dZR Dpole}
variable{U:Polynomial L}
lemma mU3{r l:ℕ}(hc:C≤τ)(he:r+l≤j)
  (ad3:τ*j+C*(a+b)≤v):
  τ*r+C*(l+a+b)≤v∧τ*r+C*(a+(l+b))≤v:=by
 have hu:=Nat.mul_le_mul_left τ he
 have ht:=Nat.mul_le_mul_right l hc
 simp only[Nat.mul_add] at *
 omega
lemma mVU(m₀:aeH (Dpole.block 0) C q)(m₁:aeH (Dpole.block 1) C q)
  (hres:kbG Dpole z f)
  (h0:P∈ful Crt 0 n 0)
  (h1:P∈ful Crt 1 n 0)
  (hu:m₀.M*m₁.M∣U)(hc:C≤τ)(ad3:τ*j+C*(a+b)≤v)
  (ih:∀r<j, ∀l d,τ*r+C*(l+d)≤v →
   atL ((tangent U)^[r] (mixed l d P)) z (a7X f)=0):
  ((Dpole.block 0)^n*(Dpole.block 1)^n) ∣
   (m₀.weight a*m₁.weight b)*atL ((tangent U)^[j] (mixed a b P)) z (a7X f):=by
 apply Dpole.coprime.pow.mul_dvd
 · have hkeep:=kd3 h0 b
   rw[show dZW.ke9 0=1 by decide] at hkeep
   have he:=khl.ke2 hkeep (a:=0) le_rfl
   rw[Function.iterate_zero_apply] at he
   rw[mixed,(kfZ 1 0).iterate_iterate b a,mul_comm (m₀.weight a),mul_assoc]
   apply dvd_mul_of_dvd_right _ _
   apply m₀.kcF he a hres ((dvd_mul_right _ _).trans hu)
   intro r l hr hl
   rw[←Function.iterate_add_apply,(kfZ 0 1).iterate_iterate (l+a) b]
   exact ih r hr (l+a) b (mU3 hc hl ad3).1
 · have hkeep:=kd3 h1 a
   rw[show dZW.ke9 1=0 by decide] at hkeep
   have he:=khl.ke2 hkeep (a:=0) le_rfl
   rw[Function.iterate_zero_apply] at he
   rw[mul_assoc]
   apply dvd_mul_of_dvd_right _ _
   apply m₁.kcF he b hres ((dvd_mul_left _ _).trans hu)
   intro r l hr hl
   rw[←Function.iterate_add_apply]
   exact ih r hr a (l+b) (mU3 hc hl ad3).2
lemma khC(hP:P∈fub D w t u A₀ A₁ k W)(hk:2≤k)
  (hW:0<W)(hp:P∈ft7 word S)(hdeg:(a7X f).natDegree≤k)
  (A:Finset I)(hA:A.card=T)
  (hhits:∀j∈A,(a7X f).eval (d0b j)=word j)
  {B R:Polynomial L}(hB:B≠0)(hR:R≠0)(hnode:∀j,B.eval (d0b j)≠0)
  (hu:akH d0b A∣U)(hsize:U.natDegree≤k+τ)
  (hpole:B∣R*atL ((tangent U)^[j] P) z (a7X f))
  (ad3:W+τ*j+R.natDegree≤S*T+B.natDegree):
  atL ((tangent U)^[j] P) z (a7X f)=0:=by
 let F:=kbI.line (specialize P z) (a7X f) U
 let Q:=atL ((tangent U)^[j] P) z (a7X f)
 have he:Q=Polynomial.C (j.factorial:L)*F.coeff j:=kgI _ _ _ _ _
 have hc (i:I) (hi:i∈A):
   (Polynomial.X-Polynomial.C (d0b i))^S∣R*Q:=by
  rw[he]
  apply dvd_mul_of_dvd_right _ _
  apply dvd_mul_of_dvd_right _ _
  apply kcp F _ _
  intro c
  rw[show F=_ from rfl,hOl,mBq]
  apply mBs hp
  have hz:U.eval (d0b i)=0:=Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hu
   (keh d0b A i hi)
  simp only[Polynomial.eval_add,Polynomial.eval_smul,hz,smul_zero,add_zero]
  exact hhits i hi
 change Q=0
 by_contra hne
 have hlt:(R*Q).natDegree<S*T+B.natDegree:=by
  have hf:(F.coeff j).natDegree<W+τ*j:=dNV hP hk hW z hdeg hsize j
  have hq:Q.natDegree≤(F.coeff j).natDegree:=by
   rw[he]
   apply Polynomial.natDegree_mul_le.trans
   rw[Polynomial.natDegree_C,zero_add]
  apply Polynomial.natDegree_mul_le.trans_lt
  omega
 obtain⟨Q₁,hY⟩:=hpole
 change R*Q=B*Q₁ at hY
 have hn:Q₁≠0:=fun e=>mul_ne_zero hR hne (by rw[hY,e,mul_zero])
 rw[hY,Polynomial.natDegree_mul hB hn] at hlt
 have hinj:Function.Injective d0b:=(algebraMap K L).injective.comp node.injective
 apply hn
 apply kW4.kXm A d0b hinj S
 · intro i hi
   have cop:IsCoprime (Polynomial.X-Polynomial.C (d0b i)) B:=
    (Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr (by
     rw[Polynomial.dvd_iff_isRoot];exact hnode i)
   exact cop.pow_left.dvd_of_dvd_mul_left (hY ▸ hc i hi)
 · rw[hA];omega
theorem mVT(m₀:aeH (Dpole.block 0) C q)(m₁:aeH (Dpole.block 1) C q)
  (hP:P∈fub D w t u A₀ A₁ k W)(hk:2≤k)
  (hW:0<W)(hp:P∈ft7 word S)(hdeg:(a7X f).natDegree≤k)
  (akt:Finset I)(hcard:T≤akt.card)
  (hhits:∀j∈akt,(a7X f).eval (d0b j)=word j)
  (hres:kbG Dpole z f)(hnode:∀i j,(Dpole.block i).eval (d0b j)≠0)
  (h0:P∈ful Crt 0 n 0)
  (h1:P∈ful Crt 1 n 0)
  (hsize:T+2*q+2≤k+τ)(hl:6≤C)(hc:C≤τ)(hv:v<6*p)
  (hbase:W+v≤S*T+2*h*n)
  (ad3:τ*m+C*(a+b)≤v):
  dZZ (specialize (mixed a b P) z) (a7X f) (m+1):=by
 let H:=m₀.M*m₁.M
 let B:=Dpole.block 0^n*Dpole.block 1^n
 have hn₀:=(Dpole.monic 0).ne_zero
 have hn₁:=(Dpole.monic 1).ne_zero
 have hH:H≠0:=mul_ne_zero m₀.ne m₁.ne
 have hB:B≠0:=mul_ne_zero (pow_ne_zero _ hn₀) (pow_ne_zero _ hn₁)
 have hd:B.natDegree=2*h*n:=by
  rw[show B=_ from rfl,Polynomial.natDegree_mul (pow_ne_zero _ hn₀) (pow_ne_zero _ hn₁),
   Polynomial.natDegree_pow,Polynomial.natDegree_pow,Dpole.degree,Dpole.degree]
  ring
 have hn (i:I):B.eval (d0b i)≠0:=by
  rw[show B=_ from rfl,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_pow]
  exact mul_ne_zero (pow_ne_zero _ (hnode 0 i)) (pow_ne_zero _ (hnode 1 i))
 obtain⟨A,hsub,hcardA⟩:=Finset.exists_subset_card_eq hcard
 let R:=akH d0b A
 have hR:R≠0:=(beZ d0b A).ne_zero
 apply ke6 _ _ (R*H) (mul_ne_zero hR hH)
 intro V hV j hj
 let U:=R*H*V
 have hU:U.natDegree≤k+τ:=by
  have hlen:R.natDegree=T:=(kei _ _).trans hcardA
  have hlen':H.natDegree≤2*q:=
   Polynomial.natDegree_mul_le.trans (by have:=m₀.size;have:=m₁.size;omega)
  exact Polynomial.natDegree_mul_le.trans (by
   rw[Polynomial.natDegree_mul hR hH,hlen]
   omega)
 have hr:R∣U:=dvd_mul_of_dvd_left (dvd_mul_right _ _) _
 have hh:H∣U:=dvd_mul_of_dvd_left (dvd_mul_left _ _) _
 have hz (s:ℕ):∀l d,τ*s+C*(l+d)≤v →
   atL ((tangent U)^[s] (mixed l d P)) z (a7X f)=0:=by
  induction s using Nat.strong_induction_on with
  | ind s ih=>
   intro l d hs
   apply khC (kex hP l d) hk hW (keC hp l d) hdeg A hcardA
    (fun i hi=>hhits i (hsub hi)) hB (mul_ne_zero (m₀.khx l) (m₁.khx d))
    hn hr hU (mVU m₀ m₁ hres h0 h1 hh hc hs ih)
   rw[hd,Polynomial.natDegree_mul (m₀.khx l) (m₁.khx d)]
   have:=m₀.khw l
   have:=m₁.khw d
   rw[Nat.mul_add] at hs
   omega
 have hjm:j≤ m:=Nat.le_of_lt_succ hj
 have hjt:=Nat.mul_le_mul_left τ hjm
 have hjp:j<p:=by
  have:=Nat.mul_le_mul_right j (hl.trans hc)
  omega
 have he:=hz j a b (by omega)
 rw[kgI] at he
 exact(mul_eq_zero.mp he).resolve_left (kdg hjp).ne_zero
end
end baw.Lift
end
section
set_option Elab.async false
set_option linter.all false
/- Adapted from eylonyogev’s 71.00 proof for the 178460 agreement threshold. -/
set_option linter.unusedSectionVars false
/- RangeChart71 -/
/- Adapted from the earlier KoalaBear short-range proof. Use all of E for both pole blocks. -/
namespace fAU.uWx
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 18000
noncomputable section
open Polynomial
open P1 (K I node twist p)
open a6C (L a7X)
open dZW (dZ0 dZR kbG d0b)
open scoped Polynomial
private def u1h{h A:ℕ} {u del}(M:P1.lGq h u del) {Γ}(F:P1.lGn A M Γ)
  (H:Polynomial L):Prop:=
 let σ:=frobenius L p
 let H':=H.map σ
 H.Monic∧H.natDegree=M.E.natDegree∧H∣a7X M.E ∧
 H'.Monic∧H'.natDegree=M.E.natDegree∧H'∣a7X (M.E.map twist) ∧
 IsCoprime H H' ∧
 (∀i,H.eval (algebraMap K L (node i))≠0∧H'.eval (algebraMap K L (node i))≠0) ∧
 IsCoprime (a7X (M.Q*M.factor*M.A₀)) H ∧
 IsCoprime ((a7X (M.Q*M.factor*M.A₀)).map σ) H' ∧
 ∀γ∈Γ,
  let z:=algebraMap K L (M.label γ)
  let D:=a7X (M.factor*M.lGt γ)
  let S:=a7X (F.scalar γ)
  IsCoprime D H∧IsCoprime (D.map σ) H' ∧
  H∣D*S+C z*a7X M.Q ∧
  H'∣D.map σ*S+C (z^p)*(a7X M.Q).map σ
private theorem u1i{h A:ℕ} {u del}(M:P1.lGq h u del)
  {Γ}(F:P1.lGn A M Γ):∃H,u1h M F H:=by
 let φ:=algebraMap K L
 let σ:=frobenius L p
 have hsmall:M.E.natDegree≤(a7X M.E).natDegree:=by
  rw[a7X,natDegree_map]
 obtain⟨H,hm,hdeg,hd⟩:=a6C.trim _ _ hsmall
 have hd':H.map σ∣a7X (M.E.map twist):=by
  change H.map σ∣a7X (M.E.map K1.twist)
  rw[a6C.lGk]
  exact Polynomial.map_dvd σ hd
 have hcop:IsCoprime H (H.map σ):=by
  have ha:=M.lGr.map (Polynomial.mapRingHom φ)
  exact(ha.of_isCoprime_of_dvd_left hd).of_isCoprime_of_dvd_right hd'
 have hunit:IsCoprime (a7X (M.Q*M.factor*M.A₀)) H:=
  (((M.lGE.mul_left M.lGw.symm).mul_left M.lGy).map
   (Polynomial.mapRingHom φ)).of_isCoprime_of_dvd_right hd
 refine⟨H,hm,hdeg,hd,hm.map σ,(natDegree_map σ).trans hdeg,hd',hcop, ?_,
  hunit,hunit.map (Polynomial.mapRingHom σ), ?_⟩
 · intro i
   have h₀:H.eval (φ (node i))≠0:=by
    intro hz
    have hb:(a7X M.E).eval (φ (node i))=0:=by
     obtain⟨J,hj⟩:=hd
     simp[hj,eval_mul,hz]
    exact M.lGm i (φ.injective (by simpa[a7X,φ] using hb))
   have hx:σ (φ (node i))=φ (node i):=by
    change φ (node i)^p=_
    rw[←map_pow,ieG.Native.lEu]
   refine⟨h₀, ?_⟩
   rw[←hx,eval_map_apply]
   exact(map_ne_zero σ).mpr h₀
 · intro γ hγ
   let z:=M.label γ
   let B:=F.aqL γ hγ
   have ha:IsCoprime (a7X (M.factor*M.lGt γ)) H:=
    ((M.lGw.symm.mul_left B.lGF).map
     (Polynomial.mapRingHom φ)).of_isCoprime_of_dvd_right hd
   have hid:M.E∣(M.factor*M.lGt γ)*F.scalar γ+C z*M.Q:=
    ⟨M.decoder B.bad,by rw[←B.identity];ring⟩
   have hres:H∣a7X (M.factor*M.lGt γ)*a7X (F.scalar γ) +
     C (φ z)*a7X M.Q:=by
    simpa only[a7X,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C]
     using hd.trans (Polynomial.map_dvd φ hid)
   have hfix:(a7X (F.scalar γ)).map σ=a7X (F.scalar γ):=by
    rw[←a6C.lGk]
    exact congrArg a7X B.avK
   refine⟨ha,ha.map (Polynomial.mapRingHom σ),hres, ?_⟩
   simpa only[Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,hfix,
    σ,frobenius_def] using (Polynomial.map_dvd σ hres)
private theorem u1j{h A:ℕ} {u del}(M:P1.lGq h u del)
  {Γ}(F:P1.lGn A M Γ)(H:Polynomial L)(hH:u1h M F H):
  ∃D:dZ0 M.E.natDegree,
   dZW.kfk D=H*H.map (frobenius L p) ∧
   (∀i k,(D.block i).eval (d0b k)≠0) ∧
   ∀γ∈Γ,kbG D (M.label γ) (F.scalar γ):=by
 let σ:=frobenius L p
 rcases hH with ⟨hm,hd,_,hm',hd',_,hcop,hnode,amJ,hdet',hmarks⟩
 let A₀:=a7X (M.factor*M.A₀)
 let B₀:=a7X (M.factor*M.A₁)
 let Q:=a7X M.Q
 have hdet0:IsCoprime (Q*A₀) H:=by
  simpa[Q,A₀,a7X,mul_assoc] using amJ
 have hdet1:IsCoprime (Q.map σ*A₀.map σ) (H.map σ):=by
  simpa[Q,A₀,a7X,mul_assoc,σ,Polynomial.map_mul] using hdet'
 let D:dZ0 M.E.natDegree:=
  ⟨![H,H.map σ], ![Q,Q.map σ], ![A₀,A₀.map σ], ![B₀,B₀.map σ],
   Fin.forall_fin_two.mpr ⟨hm,hm'⟩,
   Fin.forall_fin_two.mpr ⟨hd,hd'⟩,
   hcop,Fin.forall_fin_two.mpr ⟨hdet0,hdet1⟩⟩
 refine⟨D,rfl, ?_, ?_⟩
 · intro i k
   fin_cases i
   · exact(hnode k).1
   · exact(hnode k).2
 · intro γ hγ i
   let z:=algebraMap K L (M.label γ)
   have hz:a7X (M.factor*M.lGt γ)=A₀+(@Polynomial.C L _) z*B₀:=by
    simp[A₀,B₀,z,P1.lGq.lGt,a7X,mul_add,mul_left_comm]
   obtain⟨h₀,h₁,hr₀,hr₁⟩:=hmarks γ hγ
   fin_cases i
   · change IsCoprime (A₀+(@Polynomial.C L _) z*B₀) H ∧
      H∣(A₀+(@Polynomial.C L _) z*B₀)*a7X (F.scalar γ)+(@Polynomial.C L _) z*Q
     rw[←hz]
     exact⟨h₀,hr₀⟩
   · have hσ:(a7X (M.factor*M.lGt γ)).map σ =
       A₀.map σ+(@Polynomial.C L _) (z^p)*B₀.map σ:=by
      rw[hz,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C]
      rfl
     change IsCoprime (A₀.map σ+(@Polynomial.C L _) (z^p)*B₀.map σ) (H.map σ) ∧
      H.map σ∣(A₀.map σ+(@Polynomial.C L _) (z^p)*B₀.map σ)*a7X (F.scalar γ) +
       (@Polynomial.C L _) (z^p)*Q.map σ
     rw[←hσ]
     exact⟨h₁,hr₁⟩
theorem uYd{h A:ℕ} {u del}(M:P1.lGq h u del) {Γ}(F:P1.lGn A M Γ):
  ∃D:dZ0 M.E.natDegree,Nonempty (dZR D) ∧
   (∀j i,(D.block j).eval (d0b i)≠0) ∧
   ∀γ∈Γ,kbG D (M.label γ) (F.scalar γ):=by
 obtain⟨H,aeX⟩:=u1i M F
 obtain⟨D,_,regular,residues⟩:=u1j M F H aeX
 exact⟨D,mi0.mi6 D,regular,residues⟩
end
end fAU.uWx
section
set_option autoImplicit false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace abk.a5m.Orbit.mVV
open Polynomial abk.Protocol a6C dZW
open a6J.a6M (p σ)
open scoped Classical
variable{r:I→K}{g F:a5j}{t:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
def u1m(i:Fin 2):Polynomial K →+* Polynomial K:=
 if i=0 then RingHom.id _ else aNz
def mVZ(i:Fin 2):Polynomial K →+* Polynomial L:=
 (mapRingHom (algebraMap K L)).comp (u1m i)
theorem u1k(i:Fin 2)(z:K):mVZ i (C z)=C (kfX z i):=by
 fin_cases i
 · exact map_C _
 · change ((C z).map σ).map (algebraMap K L)=C ((algebraMap K L z)^p)
   rw[map_C,map_C]
   change C (algebraMap K L (z^p))=_
   rw[map_pow]
theorem mV2(i:Fin 2)(Q:Polynomial K):(mVZ i Q).natDegree=Q.natDegree:=by
 change ((u1m i Q).map (algebraMap K L)).natDegree=_
 rw[natDegree_map_eq_of_injective (algebraMap K L).injective]
 unfold u1m
 split
 · rfl
 exact aNB Q
variable(h:Chord r g t B V F a w)
include h in
theorem u1l(i:Fin 2){z:K}(hz:z∈t):mVZ i (g z)=a7X (g z):=by
 change (u1m i (g z)).map _=_
 have e:u1m i (g z)=g z:=by
  unfold u1m
  split
  · rfl
  exact h.fixed z hz
 rw[e]
 rfl
def bjx(h:Chord r g t B V F a w):dZ0 B.natDegree where
 block i:=normalize (mVZ i B)
 offset i:=mVZ i V
 constant i:=mVZ i (F w)
 slope i:=mVZ i (F 1-F 0)
 monic i:=monic_normalize (fun he=>by
  have hx:=mV2 i B
  have hy:=h.width
  rw[he,natDegree_zero] at hx
  omega)
 degree i:=natDegree_normalize.trans (mV2 i B)
 coprime:=by
  have hc:IsCoprime (mVZ 0 B) (mVZ 1 B):=
   h.sep.map (mapRingHom (algebraMap K L))
  exact(hc.of_isCoprime_of_dvd_left (normalize_dvd_iff.mpr (dvd_refl _))).of_isCoprime_of_dvd_right
   (normalize_dvd_iff.mpr (dvd_refl _))
 determinant i:=by
  have he:=(h.slope.symm.mul_left (h.clean w h.anchor).symm).map (mVZ i)
  rw[map_mul] at he
  exact he.of_isCoprime_of_dvd_right (normalize_dvd_iff.mpr (dvd_refl _))
theorem afd(i:Fin 2)(z:K):
  kfL (bjx h) i (kfX (z-w) i)=mVZ i (F z):=by
 have he:F z=F w+C (z-w)*(F 1-F 0):=by
  rw[h.affine z,h.affine w,map_sub]
  ring
 rw[he,map_add,map_mul,u1k]
 rfl
theorem pair{z:K}(hz:z∈t):kbG (bjx h) (z-w) (g z):=by
 intro i
 rw[afd]
 refine⟨((h.clean z hz).symm.map (mVZ i)).of_isCoprime_of_dvd_right
  (normalize_dvd_iff.mpr (dvd_refl _)),?_⟩
 have he:=map_dvd (mVZ i) (h.residue z hz)
 rw[map_add,map_mul,u1k,map_mul,u1l h i hz,add_comm] at he
 exact normalize_dvd_iff.mpr he
end abk.a5m.Orbit.mVV
end
end
/- DualChart71 -/
section
set_option maxHeartbeats 1100000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace abk.a5m.Orbit.mVV
open Polynomial abk.Protocol a6C dZW
open a6J.a6M (p σ)
open scoped Classical
variable{r:I→K}{g F:a5j}{t:Finset K}{B V:Polynomial K}{a b c:ℕ}{w:K}
def Chart(b:ℕ)(w:K)(g:a5j)(t:Finset K):Prop:=
 ∃D:dZ0 b,Nonempty (dZR D)∧(∀j i,(D.block j).eval (d0b i)≠0) ∧
  ∀z∈t,kbG D (z-w) (g z)
theorem restrict(D:dZ0 b)(hc:c≤b)
  (hs:∀j i,(D.block j).eval (d0b i)≠0)
  (hr:∀z∈t,kbG D (z-w) (g z)):Chart c w g t:=by
 choose T hm hd hv using fun i=>a6C.trim (D.block i) c (hc.trans_eq (D.degree i).symm)
 let Q:dZ0 c:={
  block:=T,offset:=D.offset,constant:=D.constant,slope:=D.slope
  monic:=hm,degree:=hd
  coprime:=(D.coprime.of_isCoprime_of_dvd_left (hv 0)).of_isCoprime_of_dvd_right (hv 1)
  determinant:=fun i=>(D.determinant i).of_isCoprime_of_dvd_right (hv i) }
 refine⟨Q,mi0.mi6 Q,?_,?_⟩
 · exact fun j i h=>hs j i (eval_eq_zero_of_dvd_of_eval_eq_zero (hv j) h)
 intro z hz j
 obtain⟨ha,hb⟩:=hr z hz j
 exact⟨ha.of_isCoprime_of_dvd_right (hv j),(hv j).trans hb⟩
variable(h:Chord r g t B V F a w)
include h
theorem nodes(j:Fin 2)(i:I):((bjx h).block j).eval (d0b i)≠0:=by
 have hn:(u1m j B).eval (P1.node i)≠0:=by
  unfold u1m
  split
  · exact h.agI i
  rw[dNP]
  exact(map_ne_zero_iff _ σ.injective).mpr (h.agI i)
 have he:(mVZ j B).eval (d0b i)≠0:=by
  change eval (algebraMap K L (P1.node i)) ((u1m j B).map (algebraMap K L))≠0
  rw[eval_map_apply]
  exact(map_ne_zero_iff _ (algebraMap K L).injective).mpr hn
 exact fun h0=>he (eval_eq_zero_of_dvd_of_eval_eq_zero
  (show(bjx h).block j∣mVZ j B from normalize_dvd_iff.mpr (dvd_refl _)) h0)
theorem fEf(hc:c≤B.natDegree):Chart c w g t:=
 restrict (bjx h) hc (nodes h) (fun _ hz=>pair h hz)
end abk.a5m.Orbit.mVV
end
end
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace baw.Lift
open Polynomial Finset a6C dZW
open abk.Protocol abk.a5m abk.a5m.Orbit
open dZX.dZY (hasse2 kdL)
open scoped Classical
/-- A single copy of a factor clears the first two logarithmic derivatives
    of every positive power, with one copy per order. -/
private theorem mVY(P:Polynomial L)(hp:P≠0)(n:ℕ):aNC (P^n) P:=by
 induction n with
 | zero=>rw[pow_zero];exact⟨one_ne_zero,one_dvd _,one_dvd _⟩
 | succ n ih=>
  obtain⟨a,ha⟩:=ih.first
  obtain⟨b,hb⟩:=ih.second
  rw[pow_succ]
  refine⟨mul_ne_zero ih.regular hp,⟨a+P.derivative,?_⟩,⟨b+a*P.derivative+P*hasse2 P,?_⟩⟩
  · rw[derivative_mul]
    linear_combination P*ha
  · rw[kdL]
    linear_combination P*hb+P*P.derivative*ha
private theorem mVX{P Q R T:Polynomial L}(p:aNC P R)(q:aNC Q T):
  aNC (P*Q) (R*T):=by
 obtain⟨a,ha⟩:=p.first
 obtain⟨b,hb⟩:=p.second
 obtain⟨c,hc⟩:=q.first
 obtain⟨d,hd⟩:=q.second
 refine⟨mul_ne_zero p.regular q.regular,⟨T*a+R*c,?_⟩,⟨T^2*b+R*T*a*c+R^2*d,?_⟩⟩
 · rw[derivative_mul]
   linear_combination T*Q*ha+R*P*hc
 · rw[kdL]
   linear_combination T^2*Q*hb+R^2*P*hd+R*T^2*Q.derivative*ha+R*T*P*a*hc
private theorem mQT(S:Finset L)(f:L→ L)(e:L→ℕ):
  aNC (∏x∈S,(Polynomial.X-Polynomial.C (f x))^e x) (∏x∈S,(Polynomial.X-Polynomial.C (f x))):=by
 induction S using Finset.induction_on with
 | empty=>simp only[prod_empty];exact⟨one_ne_zero,one_dvd _,one_dvd _⟩
 | @insert a s ha ih=>
  rw[prod_insert ha,prod_insert ha]
  exact mVX (mVY _ (X_sub_C_ne_zero _) _) ih
private theorem mV5(s:Finset L)(e:L→ℕ)(f:L→ L)
  (hf:Function.Injective f){b C₀:ℕ}{H:Polynomial L}
  (hprod:H= ∏x∈s,(Polynomial.X-Polynomial.C (f x))^e x)
  (hc:H.natDegree+2*s.card≤C₀)
  (hb:H.natDegree≤b+(s.filter fun x=>e x=1).card):kbQ H C₀ b:=by
 let s₁:=s.filter fun x=>e x=1
 let s₂:=s.filter fun x=> ¬e x=1
 let K₀:= ∏x∈s₂,(Polynomial.X-Polynomial.C (f x))^e x
 have hK:H=K₀ * ∏y∈s₁.image f,(Polynomial.X-Polynomial.C y):=by
  rw[prod_image hf.injOn,mul_comm,hprod]
  symm
  refine Eq.trans ?_ (prod_filter_mul_prod_filter_not s (fun x=>e x=1)
   (fun x=>(Polynomial.X-Polynomial.C (f x))^e x))
  apply congrArg (· * K₀)
  refine prod_congr rfl fun x hx=> ?_
  rw[(mem_filter.mp hx).2,pow_one]
 have hclr:aNC H (∏x∈s,(Polynomial.X-Polynomial.C (f x))):=hprod.symm ▸ mQT s f e
 refine⟨_,K₀,s₁.image f,hclr,(monic_prod_X_sub_C f s).ne_zero,?_,?_,hK,?_⟩
 · rw[natDegree_prod_of_monic _ _ (fun x _=>monic_X_sub_C (f x))]
   simpa only[natDegree_X_sub_C,sum_const,smul_eq_mul,mul_one] using hc
 · have hne:K₀≠0:=by
    intro h
    exact hclr.regular (by rw[hK,h,zero_mul])
   have ht:=congrArg natDegree hK
   rw[natDegree_mul hne (monic_prod_X_sub_C (fun y:L=>y) (s₁.image f)).ne_zero,
     natDegree_prod_of_monic (s₁.image f) (fun y=>Polynomial.X-Polynomial.C y) (fun y _=>monic_X_sub_C y)] at ht
   simp only[natDegree_X_sub_C,sum_const,smul_eq_mul,mul_one,card_image_of_injective _ hf] at ht
   change H.natDegree≤b+s₁.card at hb
   omega
 · intro y hy
   obtain⟨x,hx,rfl⟩:=mem_image.mp hy
   unfold K₀
   rw[eval_prod]
   refine prod_ne_zero_iff.mpr fun z hz=> ?_
   have hne:x≠z:=fun he=>(mem_filter.mp hz).2 (he ▸ (mem_filter.mp hx).2)
   rw[eval_pow,eval_sub,eval_X,eval_C]
   exact pow_ne_zero _ (sub_ne_zero.mpr (hf.ne hne))
private theorem mVW(H:Polynomial L)(hm:H.Monic)(m:ℕ):
  (∀φ:L →+* L,kbQ (H.map φ) (3*H.natDegree) (H.natDegree-m)) ∨
  (∀φ:L →+* L,kbQ (H.map φ) (2*H.natDegree+m) H.natDegree):=by
 let s:=H.roots.toFinset
 let e:=fun x=>H.roots.count x
 let t:=s.filter fun x=>e x=1
 have hd: ∑x∈s,e x=H.natDegree:=
  (Multiset.toFinset_sum_count_eq H.roots).trans (IsAlgClosed.splits H).natDegree_eq_card_roots.symm
 have hP:∀(φ:L →+* L),H.map φ= ∏x∈s,(Polynomial.X-Polynomial.C (φ x))^e x:=by
  intro φ
  have h:=(IsAlgClosed.splits H).eq_prod_roots
  rw[hm.leadingCoeff,map_one,one_mul,Finset.prod_multiset_map_count] at h
  conv_lhs=>rw[h]
  rw[Polynomial.map_prod]
  simp only[Polynomial.map_pow,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C]
  rfl
 have he (x:L) (hx:x∈s):0<e x:=Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hx)
 have hsmall:s.card≤H.natDegree:=by
  rw[←hd]
  simpa only[sum_const,smul_eq_mul,mul_one] using (sum_le_sum (s:=s) (f:=fun _=>(1:ℕ)) he)
 by_cases ht:m≤t.card
 · left
   intro φ
   refine mV5 s e φ φ.injective (hP φ) ?_ ?_
   · rw[natDegree_map_eq_of_injective φ.injective];omega
   · rw[natDegree_map_eq_of_injective φ.injective]
     change H.natDegree≤H.natDegree-m+t.card
     omega
 · have hlow:2*s.card≤H.natDegree+t.card:=by
    have he': ∑_x∈s,(2:ℕ)≤ ∑x∈s,(e x+if e x=1 then 1 else 0):=by
     exact sum_le_sum fun x hx=>by have:=he x hx;split<;>omega
    rw[sum_add_distrib,←sum_filter,hd] at he'
    simpa[t,mul_comm] using he'
   right
   intro φ
   refine mV5 s e φ φ.injective (hP φ) ?_ ?_ <;>
    rw[natDegree_map_eq_of_injective φ.injective]<;>omega
open mVV
open abk.a5m.a6J.a6M (σ)
variable{r:I→K}{g F:a5j}{t:Finset K}{B V:Polynomial K}{a h:ℕ}{w:K}
set_option maxHeartbeats 210000
def mV4(i:Fin 2):L →+* L:=if i=0 then RingHom.id L else frobenius L K1.p
theorem mV6:(frobenius L K1.p).comp (algebraMap K L) =
  (algebraMap K L).comp σ:=by
 apply RingHom.ext
 intro z
 change (algebraMap K L z)^K1.p=algebraMap K L (z^K1.p)
 exact(_root_.map_pow _ _ _).symm
theorem mV1(i:Fin 2):(mVZ 0 B).map (mV4 i)=mVZ i B:=by
 fin_cases i
 · exact Polynomial.map_id
 · change (B.map (algebraMap K L)).map (frobenius L K1.p) =
    (B.map σ).map (algebraMap K L)
   rw[Polynomial.map_map,Polynomial.map_map,mV6]
/-- Both trims use the same roots transported by the action on coefficients. -/
theorem mV3(c:Chord r g t B V F a w)(hc:h≤B.natDegree)(m:ℕ):
  ∃D:dZ0 h,Nonempty (dZR D)∧(∀j i,(D.block j).eval (d0b i)≠0) ∧
   (∀z∈t,kbG D (z-w) (g z)) ∧
   ((∀i,kbQ (D.block i) (3*h) (h-m))∨(∀i,kbQ (D.block i) (2*h+m) h)):=by
 let D:=bjx c
 obtain⟨H,hm,hd,hv⟩:=a6C.trim (mVZ 0 B) h (hc.trans_eq (mV2 0 B).symm)
 let φ:=mV4
 let T:Fin 2→ Polynomial L:=fun i=>H.map (φ i)
 have hv' (i):T i∣D.block i:=by
  change H.map (φ i)∣normalize (mVZ i B)
  rw[dvd_normalize_iff,←mV1 i]
  exact Polynomial.map_dvd (φ i) hv
 let Q:dZ0 h:={
  block:=T,offset:=D.offset,constant:=D.constant,slope:=D.slope
  monic:=fun i=>hm.map (φ i)
  degree:=fun i=>(natDegree_map_eq_of_injective (φ i).injective H).trans hd
  coprime:=(D.coprime.of_isCoprime_of_dvd_left (hv' 0)).of_isCoprime_of_dvd_right (hv' 1)
  determinant:=fun i=>(D.determinant i).of_isCoprime_of_dvd_right (hv' i) }
 refine⟨Q,mi0.mi6 Q,?_,?_,?_⟩
 · exact fun j i ht=>nodes c j i (eval_eq_zero_of_dvd_of_eval_eq_zero (hv' j) ht)
 · intro z hz j
   obtain⟨ha,hb⟩:=pair c hz j
   exact⟨ha.of_isCoprime_of_dvd_right (hv' j),(hv' j).trans hb⟩
 · have hs:=mVW H hm m
   rw[hd] at hs
   exact hs.imp (fun l i=>l (φ i)) (fun l i=>l (φ i))
end baw.Lift
end
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace baw.Lift
open abk.Protocol abk.a5m abk.a5m.Orbit
open dZW (dZ0 dZR d0b kbG)
def HasLift(g:a5j)(w:K)(t:Finset K)(h τ C:ℕ):Prop:=
 6≤C∧C≤τ ∧
  ∃D:dZ0 h,Nonempty (dZR D)∧(∀j i,(D.block j).eval (d0b i)≠0) ∧
   (∀z∈t,kbG D (z-w) (g z)) ∧
   ∃b,178363+2*b+2≤131071+h+τ∧ ∀i,kbQ (D.block i) C b
end baw.Lift
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
namespace jYK
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
def mVt(budget lower upper:ℕ):Prop:=
 ∀{r:I→K} {g:a5j} {t:Finset K} {B V:Polynomial K}
  {F:a5j}{a:ℕ}{w:K},
  Chord r g t B V F a w →
  budget=t.card →
  (∀z∈t,178363≤(marks r (g z)).card) →
  a+lower≤B.natDegree →
  B.natDegree≤a+upper →
  baw.Lift.HasLift g w t (B.natDegree-a) (45478+(B.natDegree-a)) (3*(B.natDegree-a))→False
def mVs(budget lower upper:ℕ):Prop:=
 ∀{r:I→K} {g:a5j} {t:Finset K} {B V:Polynomial K}
  {F:a5j}{a:ℕ}{w:K},
  Chord r g t B V F a w →
  budget=t.card →
  (∀z∈t,178363≤(marks r (g z)).card) →
  a+lower≤B.natDegree →
  B.natDegree≤a+upper →
  baw.Lift.HasLift g w t (B.natDegree-a) (47294+(B.natDegree-a)) (3*((B.natDegree-a)-19))→False
end jYK
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasDelta71 -/
section
set_option maxHeartbeats 1250000
noncomputable section
namespace baw
section
abbrev Table:=ℕ→ℕ→ℤ
def row(F:Table):Table:=fun i j=>F (i+1) j-F i j
def col(F:Table):Table:=fun i j=>F i (j+1)-F i j
def delta(u v:ℕ)(F:Table):Table:=row^[u] (col^[v] F)
theorem commute:Function.Commute row col:=by
 intro F
 funext i j
 simp only[row,col]
 omega
theorem ufu(u v:ℕ)(F:Table):delta (u+1) v F=delta u v (row F):=by
 unfold delta
 rw[Function.iterate_succ_apply,commute.iterate_right v F]
theorem uft(u v:ℕ)(F:Table):delta u (v+1) F=delta u v (col F):=rfl
theorem tTW(u v:ℕ)(F:Table):delta (u+1) v F=row (delta u v F):=by
 unfold delta
 rw[Function.iterate_succ_apply']
theorem tTX(v:ℕ)(F:Table):delta 0 (v+1) F=col (delta 0 v F):=by
 unfold delta
 rw[Function.iterate_succ_apply' col]
 rfl
theorem ufv{F G:Table}{a b c d:ℕ}
  (h:∀i j,a≤ i→ b≤j→F i j=G (i+c) (j+d))
  (u v:ℕ)(i j:ℕ)(hi:a≤ i)(hj:b≤j):
  delta u v F i j=delta u v G (i+c) (j+d):=by
 induction u generalizing i j with
 | zero=>
  induction v generalizing j with
  | zero=>exact h i j hi hj
  | succ v ih=>
   rw[tTX,tTX,col,col,ih (j+1) (by omega),ih j hj,
    show j+1+d=j+d+1 by omega]
 | succ u ih=>
  rw[tTW,tTW,row,row,ih (i+1) j (by omega) hj,ih i j hi hj,
   show i+1+c=i+c+1 by omega]
def Degree(F:Table)(u v r:ℕ):Prop:=
 ∃k, ∀i j:ℕ,k≤ i+j→(0<u→k≤ i)→(0<v→k≤j)→delta u v F i j=r
variable{F G:Table}{u v r s:ℕ}
theorem Degree.unique(h:Degree F u v r)(h':Degree F u v s):r=s:=by
 obtain⟨k,h⟩:=h
 obtain⟨l,h'⟩:=h'
 have h1:=h (k+l) (k+l) (by omega) (by omega) (by omega)
 have h2:=h' (k+l) (k+l) (by omega) (by omega) (by omega)
 omega
theorem Degree.uf0{t:ℕ}(h:Degree G u v r)
  (step:∀i j,t≤ i→ row F i j=G (i+1) j):
  Degree F (u+1) v r:=by
 obtain⟨k,h⟩:=h
 refine⟨k+t,?_⟩
 intro i j _ hi hj
 specialize hi (Nat.succ_pos u)
 rw[ufu]
 exact(ufv (a:=t) (b:=0) (c:=1) (d:=0)
  (fun i j h _=>step i j h) u v i j (by omega) (Nat.zero_le _)).trans
  (h _ _ (by omega) (by omega) (by omega))
theorem Degree.uf1{t:ℕ}(h:Degree G u v r)
  (step:∀i j,t≤j→col F i j=G i (j+1)):
  Degree F u (v+1) r:=by
 obtain⟨k,h⟩:=h
 refine⟨k+t,?_⟩
 intro i j _ hi hj
 specialize hj (Nat.succ_pos v)
 rw[uft]
 exact(ufv (a:=0) (b:=t) (c:=0) (d:=1)
  (fun i j _ h=>step i j h) u v i j (Nat.zero_le _) (by omega)).trans
  (h _ _ (by omega) (by omega) (by omega))
universe uK
variable{K L:Type uK} [Field K][Field L][Algebra K L]
def H(A B:Submodule K L):Table:=fun i j=>srS A B i j
variable{A B:Submodule K L} [Module.Finite K A][Module.Finite K B]
variable{z:L}{t:ℕ}
theorem rea.left(sec:rea B A z t)(ha:(1:L)∈A)
  (h : Degree (H («over» (IntermediateField.adjoin K {z}) A)
   («over» (IntermediateField.adjoin K {z}) B)) u v r) :
  Degree (H A B) (u+1) v r:=by
 apply h.uf0 (t:=t)
 intro i j hi
 have h':=sec.step ha j i hi
 rw[ueM,ueM B A j i,ueM B A j (i+1)] at h'
 simp only[row,H]
 omega
theorem rea.right(sec:rea A B z t)(hb:(1:L)∈B)
  (h : Degree (H («over» (IntermediateField.adjoin K {z}) A)
   («over» (IntermediateField.adjoin K {z}) B)) u v r) :
  Degree (H A B) u (v+1) r:=by
 apply h.uf1 (t:=t)
 intro i j hj
 have h':=sec.step hb i j hj
 simp only[col,H]
 omega
theorem ss1[Infinite K](ha:(1:L)∈A)(hb:(1:L)∈B)
  (ca:Cover A)(cb:Cover B)(u v:ℕ)
  (h:Growth (Rk A) (u+v)):∃r,0<r∧Degree (H A B) u v r:=by
 induction u generalizing K with
 | zero=>
  induction v generalizing K with
  | zero=>
   obtain⟨r,k,hr,hs⟩:=uex ha hb ca cb h
   refine⟨r,hr,k,fun i j hij _ _=> ?_⟩
   change (srS A B i j:ℤ)=_
   rw[hs i j hij]
  | succ v ih=>
   rw[zero_add] at h
   have hB:=h.transport ha hb ca cb
   obtain⟨g,_,t,sec⟩:=ueK A B hB.ufg
    (fun i:Empty=>nomatch i) (fun i=>nomatch i)
   let E:=IntermediateField.adjoin K {g.val}
   have:Infinite E:=Infinite.of_injective (algebraMap K E) (algebraMap K E).injective
   have h':=(hB.section hb sec).transport (rYJ E hb) (rYJ E ha)
    (cb.extend E) (ca.extend E)
   obtain ⟨r,hr,hd⟩ := ih (K:=↥E) (A:=«over» E A) (B:=«over» E B) (rYJ E ha) (rYJ E hb) (ca.extend E) (cb.extend E)
    (by rw[zero_add];exact h')
   exact⟨r,hr,sec.right hb hd⟩
 | succ u ih=>
  rw[Nat.succ_add] at h
  obtain⟨g,_,t,sec⟩:=ueK B A h.ufg
   (fun i:Empty=>nomatch i) (fun i=>nomatch i)
  let E:=IntermediateField.adjoin K {g.val}
  have:Infinite E:=Infinite.of_injective (algebraMap K E) (algebraMap K E).injective
  obtain ⟨r,hr,hd⟩ := ih (K:=↥E) (A:=«over» E A) (B:=«over» E B) (rYJ E ha) (rYJ E hb) (ca.extend E) (cb.extend E)
   (h.section ha sec)
  exact⟨r,hr,sec.left ha hd⟩
end
/- AtlasDegrees71 -/
section
open Module
universe uK
variable{K L:Type uK} [Field K][Field L][Algebra K L]
variable{A B:Submodule K L}{r s t:ℕ}
theorem ufq(p:Degree (H A B) 1 0 s)
  (q:Degree (H A B) 0 1 t):Curve A B s t:=by
 obtain⟨k,h⟩:=p
 obtain⟨l,u⟩:=q
 refine⟨k+l,?_⟩
 intro a b ha hb m n
 have hp (i:ℕ) (hi:k≤ i):srS A B (i+1) b=srS A B i b+s:=by
  have he:=h i b (by omega) (by omega) (by omega)
  change (srS A B (i+1) b:ℤ)-srS A B i b=_ at he
  omega
 have hq (j:ℕ) (hj:l≤j):srS A B a (j+1)=srS A B a j+t:=by
  have he:=u a j (by omega) (by omega) (by omega)
  change (srS A B a (j+1):ℤ)-srS A B a j=_ at he
  omega
 have hm:srS A B (m+a) b=srS A B a b+m*s:=by
  induction m with
  | zero=>simp
  | succ m ih=>
   rw[Nat.succ_add,Nat.succ_mul,hp _ (by omega),ih]
   omega
 have hn:srS A B a (b+n)=srS A B a b+n*t:=by
  induction n with
  | zero=>simp
  | succ n ih=>
   rw[←Nat.add_assoc,Nat.succ_mul,hq _ (by omega),ih]
   omega
 omega
theorem blK(f:ℕ→ℕ)(k r:ℕ)(h0:f k≤f (k+1))
  (hr:∀i≥k,(f (i+1+1):ℤ)-f (i+1)-(f (i+1)-f i)=r):
  ∀m≥k,r*m^2≤2*f m+((2*k+1)*r)*(m+1):=by
 have step (x:ℕ):r*x+f (k+x)≤f (k+x+1):=by
  induction x with
  | zero=>simpa using h0
  | succ x ih=>
   have:=hr (k+x) (by omega)
   rw[←Nat.add_assoc k,Nat.mul_succ]
   omega
 have sq (x:ℕ):r*x^2≤2*f (k+x)+r*x:=by
  induction x with
  | zero=>simp
  | succ x ih=>
   rw[←Nat.add_assoc k]
   nlinarith only[ih,step x]
 intro m hm
 obtain⟨x,rfl⟩:=Nat.exists_eq_add_of_le hm
 nlinarith [sq x,Nat.zero_le (k*k*r),Nat.zero_le (k*r)]
theorem ufr[Module.Finite K A](ha:(1:L)∈A)(p:Degree (H A B) 2 0 r):
  Quadratic A B r:=by
 obtain⟨k,h⟩:=p
 refine⟨(2*k+1)*r,k,blK _ k r ?_ ?_⟩
 · rw[ueO,ueO]
   exact ue8 ha (Nat.le_succ _)
 · intro i hi
   exact h i 0 (by omega) (by omega) (by omega)
variable[Infinite K][Module.Finite K A][Module.Finite K B]{z:L}{k u v:ℕ}
theorem rea.ufQ(sec:rea B A z k)
  (ha:(1:L)∈A)(hb:(1:L)∈B)(ca:Cover A)(cb:Cover B)
  (h:Growth (Rk A) (u+v+1))(p:Degree (H A B) (u+1) v r):
  Degree (H («over» (IntermediateField.adjoin K {z}) A)
   («over» (IntermediateField.adjoin K {z}) B)) u v r := by
 let E:=IntermediateField.adjoin K {z}
 have:Infinite E:=Infinite.of_injective (algebraMap K E) (algebraMap K E).injective
 obtain⟨m,_,d⟩:=ss1 (rYJ E ha) (rYJ E hb)
  (ca.extend E) (cb.extend E) u v (h.section ha sec)
 rw[p.unique (sec.left ha d)]
 exact d
omit [Infinite K] in
theorem rea.ufS(sec:rea A B z k)
  (ha:(1:L)∈A)(hb:(1:L)∈B)(ca:Cover A)(cb:Cover B)
  {n:ℕ}(h:Growth (Rk A) (n+1)):
  Growth (Rk («over» (IntermediateField.adjoin K {z}) A)) n := by
 let E:=IntermediateField.adjoin K {z}
 exact((h.transport ha hb ca cb).section hb sec).transport (rYJ E hb) (rYJ E ha)
  (cb.extend E) (ca.extend E)
theorem rea.ufR(sec:rea A B z k)
  (ha:(1:L)∈A)(hb:(1:L)∈B)(ca:Cover A)(cb:Cover B)
  (h:Growth (Rk A) (u+v+1))(p:Degree (H A B) u (v+1) r):
  Degree (H («over» (IntermediateField.adjoin K {z}) A)
   («over» (IntermediateField.adjoin K {z}) B)) u v r := by
 let E:=IntermediateField.adjoin K {z}
 have:Infinite E:=Infinite.of_injective (algebraMap K E) (algebraMap K E).injective
 obtain⟨m,_,d⟩:=ss1 (rYJ E ha) (rYJ E hb)
  (ca.extend E) (cb.extend E) u v (sec.ufS ha hb ca cb h)
 rw[p.unique (sec.right hb d)]
 exact d
theorem ufB(ha:(1:L)∈A)(hb:(1:L)∈B)(ca:Cover A)(cb:Cover B)
  (h:Growth (Rk A) 2)(p:Degree (H A B) 2 0 r)
  (q:Degree (H A B) 1 1 s)(w:Degree (H A B) 0 2 t):
  r*t≤ s^2:=by
 obtain⟨g,_,k,sec⟩:=ueK A B (h.transport ha hb ca cb).ufg
  (fun i:Empty=>nomatch i) (fun i=>nomatch i)
 let E:=IntermediateField.adjoin K {g.val}
 have h':=sec.ufS ha hb ca cb h
 obtain⟨e,he⟩:=h'.constants (rYJ E ha) (ca.extend E)
 exact uer ha hb sec he (ufr ha p)
  (ufq (sec.ufR ha hb ca cb h q) (sec.ufR ha hb ca cb h w))
theorem svo(ha:(1:L)∈A)(hb:(1:L)∈B)(ca:Cover A)(cb:Cover B)
  (u v:ℕ)(h:Growth (Rk A) (u+v+2))(p:Degree (H A B) (u+2) v r)
  (q:Degree (H A B) (u+1) (v+1) s)(w:Degree (H A B) u (v+2) t):
  r*t≤ s^2:=by
 induction u generalizing K with
 | zero=>
  induction v generalizing K with
  | zero=>exact ufB ha hb ca cb h p q w
  | succ v ih=>
   obtain⟨g,_,k,sec⟩:=ueK A B (h.transport ha hb ca cb).ufg
    (fun i:Empty=>nomatch i) (fun i=>nomatch i)
   let E:=IntermediateField.adjoin K {g.val}
   have:Infinite E:=Infinite.of_injective (algebraMap K E) (algebraMap K E).injective
   apply ih (K:=↥E) (A:=«over» E A) (B:=«over» E B) (rYJ E ha) (rYJ E hb)
    (ca.extend E) (cb.extend E) (sec.ufS ha hb ca cb h)
   · exact sec.ufR ha hb ca cb (by convert h using 1;omega) p
   · exact sec.ufR ha hb ca cb (by convert h using 1;omega) q
   · exact sec.ufR ha hb ca cb h w
 | succ u ih=>
  obtain⟨g,_,k,sec⟩:=ueK B A h.ufg
   (fun i:Empty=>nomatch i) (fun i=>nomatch i)
  let E:=IntermediateField.adjoin K {g.val}
  have:Infinite E:=Infinite.of_injective (algebraMap K E) (algebraMap K E).injective
  apply ih (K:=↥E) (A:=«over» E A) (B:=«over» E B) (rYJ E ha) (rYJ E hb)
   (ca.extend E) (cb.extend E) (by simpa only[Nat.succ_add] using h.section ha sec)
  · exact sec.ufQ ha hb ca cb (by convert h using 1;omega) p
  · exact sec.ufQ ha hb ca cb h q
  · exact sec.ufQ ha hb ca cb (by convert h using 1;omega) w
end
/- AtlasContain71 -/
section
universe uK
variable{K L:Type uK} [Field K][Field L][Algebra K L]
def k73(A B:Submodule K L):Prop:= ∃c:L,c≠0∧ ∀b∈B,c*b∈A
variable{A B:Submodule K L}
theorem k73.extend(h:k73 A B)(E:Type uK)[Field E][Algebra E L]:
  k73 («over» E A) («over» E B) := by
 obtain⟨c,hc,hs⟩:=h
 refine⟨c,hc,?_⟩
 have le : «over» E B ≤ («over» E A).comap (LinearMap.mulLeft E c) := by
  apply Submodule.span_le.mpr
  exact fun x hx=>rYJ E (hs x hx)
 exact fun x hx=>le hx
theorem k73.ufT[Module.Finite K A](h:k73 A B)(n:ℕ):
  Rk B n≤Rk A n:=by
 obtain⟨c,hc,hs⟩:=h
 have le:(B^n:Submodule K L).map (LinearMap.mulLeft K (c^n))≤A^n:=by
  rintro _ ⟨x,hx,rfl⟩
  change c^n*x∈A^n
  refine Submodule.pow_induction_on_left' B
   (C:=fun j y _=>c^j*y∈A^j) ?_ ?_ ?_ hx
  · intro r
    simp
  · intro x y i _ _ h1 h2
    rw[mul_add]
    exact Submodule.add_mem _ h1 h2
  · intro x h1 i y _ h2
    rw[pow_succ' c i,pow_succ' A i,mul_mul_mul_comm]
    exact Submodule.mul_mem_mul (hs x h1) h2
 have:=ueJ A n
 have bound:=Submodule.finrank_mono le
 rw[ufa _ (pow_ne_zero _ hc)] at bound
 exact bound
def diff(f:ℕ→ℤ)(m:ℕ):=f (m+1)-f m
def term(A:Submodule K L)(m:ℕ):ℤ:=Rk A m
def Coeff(f:ℕ→ℤ)(d:ℕ)(c:ℤ):Prop:= ∃k:ℕ, ∀m≥k,(diff^[d] f) m=c
theorem Degree.ufJ{d c:ℕ}(h:Degree (H A B) d 0 c):Coeff (term A) d c:=by
 obtain⟨k,h⟩:=h
 have eq (n i:ℕ):diff^[n] (term A) i=delta n 0 (H A B) i 0:=by
  induction n generalizing i with
  | zero=>simp[delta,term,H,ueO]
  | succ n ih=>
   rw[tTW,Function.iterate_succ_apply' diff]
   simp only[row,diff,ih]
 refine⟨k,?_⟩
 intro m hm
 rw[eq]
 exact h _ _ (by omega) (by omega) (by omega)
theorem Degree.ufL{d c:ℕ}(h:Degree (H A B) 0 d c):Coeff (term B) d c:=by
 obtain⟨k,h⟩:=h
 have eq (n i:ℕ):diff^[n] (term B) i=delta 0 n (H A B) 0 i:=by
  induction n generalizing i with
  | zero=>simp[delta,term,H,ueN]
  | succ n ih=>
   rw[tTX,Function.iterate_succ_apply' diff]
   simp only[col,diff,ih]
 refine⟨k,?_⟩
 intro m hm
 rw[eq]
 exact h _ _ (by omega) (by omega) (by omega)
theorem stF{f:ℕ→ℤ}{d:ℕ}(h:∃k:ℕ, ∀n≥k,0<diff^[d] f n):
  ∃k:ℕ, ∀n≥k,0<f n:=by
 induction d with
 | zero=>exact h
 | succ d ih=>
  apply ih
  obtain⟨k,h⟩:=h
  let g:=diff^[d] f
  have aux (n:ℕ):g k+n≤g (k+n):=by
   induction n with
   | zero=>simp
   | succ n ih=>
    have hn:=h (k+n) (by omega)
    rw[Function.iterate_succ_apply'] at hn
    change 0<g (k+n+1)-g (k+n) at hn
    rw[←Nat.add_assoc]
    omega
  refine⟨k+(g k).natAbs+1,?_⟩
  intro n hn
  change 0<g n
  have h':=aux (n-k)
  rw[Nat.add_sub_of_le (by omega)] at h'
  omega
theorem Coeff.compare{f g:ℕ→ℤ}{d:ℕ}{r s:ℤ}
  (p:Coeff f d r)(q:Coeff g d s)(h:∃k:ℕ, ∀n≥k,f n≤g n):r≤ s:=by
 by_contra! hn
 obtain⟨a,p⟩:=p
 obtain⟨b,q⟩:=q
 obtain⟨c,h⟩:=h
 have he (m n:ℕ):diff^[m] (fun i=>f i-g i) n=diff^[m] f n-diff^[m] g n:=by
  induction m generalizing n with
  | zero=>rfl
  | succ m ih=>
   simp only[Function.iterate_succ_apply',diff,ih]
   omega
 have hp:∃k:ℕ, ∀n≥k,0<diff^[d] (fun i=>f i-g i) n:=by
  refine⟨a+b,?_⟩
  intro n hn'
  rw[he,p _ (by omega),q _ (by omega)]
  omega
 obtain⟨k,hk⟩:=stF hp
 specialize hk (k+c) (by omega)
 specialize h (k+c) (by omega)
 omega
theorem ufs[Infinite K][Module.Finite K A][Module.Finite K B]
  (ha:(1:L)∈A)(hb:(1:L)∈B)(ca:Cover A)(cb:Cover B)
  (inc:k73 A B)(n:ℕ)(h:Growth (Rk A) (n+1))
  {r s:ℕ}(p:Degree (H A B) (n+1) 0 r)(q:Degree (H A B) n 1 s):s≤r:=by
 induction n generalizing K with
 | zero=>
  have hn:=q.ufL.compare p.ufJ
   ⟨0,fun i _=>Int.ofNat_le.mpr (inc.ufT i)⟩
  exact Int.ofNat_le.mp hn
 | succ n ih=>
  obtain⟨g,_,k,sec⟩:=ueK B A h.ufg
   (fun i:Empty=>nomatch i) (fun i=>nomatch i)
  let E:=IntermediateField.adjoin K {g.val}
  have:Infinite E:=Infinite.of_injective (algebraMap K E) (algebraMap K E).injective
  exact ih (K:=↥E) (A:=«over» E A) (B:=«over» E B) (rYJ E ha) (rYJ E hb)
   (ca.extend E) (cb.extend E) (inc.extend E) (h.section ha sec)
   (sec.ufQ ha hb ca cb h p) (sec.ufQ ha hb ca cb h q)
end
/- AtlasProfile71 -/
section
open Module
universe uK
variable{K L:Type uK} [Field K][Field L][Algebra K L]
structure ufj(A B:Submodule K L) (n:ℕ):Prop where
 ufD:(1:L)∈A
 ufE:(1:L)∈B
 ufn:Cover A
 ufo:Cover B
 inc:k73 A B
 ai0:Growth (Rk A) n
structure Profile(A B:Submodule K L) (n:ℕ) where
 sys:ufj A B n
 d:ℕ→ℕ
 pos:∀i≤n,0<d i
 degree:∀i j,i+j=n→Degree (H A B) i j (d j)
variable{A B:Submodule K L}{n:ℕ}
def Profile.val(p:Profile A B n)(i:ℕ):ℚ:=(p.d i:ℚ)/(p.d 0:ℚ)
theorem Profile.val_zero(p:Profile A B n):p.val 0=1:=
 div_self (by exact_mod_cast (p.pos 0 (Nat.zero_le _)).ne')
theorem Profile.val_pos(p:Profile A B n){i:ℕ}(hi:i≤n):0<p.val i:=
 div_pos (by exact_mod_cast p.pos i hi) (by exact_mod_cast p.pos 0 (Nat.zero_le _))
theorem Profile.left(p:Profile A B n):Coeff (term A) n (p.d 0):=
 (p.degree n 0 rfl).ufJ
theorem Profile.right(p:Profile A B n):Coeff (term B) n (p.d n):=
 (p.degree 0 n (Nat.zero_add n)).ufL
variable[Infinite K][Module.Finite K A][Module.Finite K B]
def ufj.gbX(sys:ufj A B n):Profile A B n:=by
 classical
 have ex (i:ℕ) (hi:i≤n):∃r,0<r∧Degree (H A B) (n-i) i r:=by
  exact ss1 sys.ufD sys.ufE sys.ufn sys.ufo _ _
   (by rw[Nat.sub_add_cancel hi];exact sys.ai0)
 choose! d hd he using ex
 refine⟨sys,d,hd,?_⟩
 intro i j hij
 simpa only[show n-j=i by omega] using he j (by omega)
theorem Profile.index(p:Profile A B n)(i:ℕ)(hi:i+2≤n):
  p.d i*p.d (i+2)≤p.d (i+1)^2:=by
 let s:=p.sys
 let j:=n-(i+2)
 exact svo s.ufD s.ufE s.ufn s.ufo j i
  (by rw[show j+i+2=n by unfold j;omega];exact s.ai0)
  (p.degree _ _ (by unfold j;omega)) (p.degree _ _ (by unfold j;omega))
  (p.degree _ _ (by unfold j;omega))
theorem Profile.ufC(p:Profile A B n)(i:ℕ)(hi:i+2≤n):
  p.val i*p.val (i+2)≤p.val (i+1)^2:=by
 unfold val
 rw[div_mul_div_comm,div_pow,pow_two (p.d 0:ℚ)]
 exact div_le_div_of_nonneg_right (by exact_mod_cast p.index i hi) (by positivity)
theorem Profile.step(p:Profile A B n)(i:ℕ)(hi:i+1≤n):
  p.val (i+1)≤p.val i:=by
 induction i with
 | zero=>
  let s:=p.sys
  have aux:=ufs s.ufD s.ufE s.ufn s.ufo s.inc (n-1)
   (by rw[Nat.sub_add_cancel hi];exact s.ai0)
   (p.degree _ _ (by omega)) (p.degree _ _ (by omega))
  exact div_le_div_of_nonneg_right (by exact_mod_cast aux) (by positivity)
 | succ i ih=>
  have hx:=p.ufC i hi
  have hy:=ih (by omega)
  apply le_of_mul_le_mul_left _ (p.val_pos (i:=i) (by omega))
  exact hx.trans (by rw[pow_two];exact mul_le_mul_of_nonneg_right hy (p.val_pos (by omega)).le)
def Profile.three(p:Profile A B n)(hn:3≤n){R:ℚ}
  (hR:R≤p.val 3):ahk.Residual3 R where
 r₁:=p.val 1
 r₂:=p.val 2
 r₃:=p.val 3
 bound:=(p.step 0 (by omega)).trans_eq p.val_zero
 step₂:=p.step 1 (by omega)
 step₃:=p.step 2 hn
 rank:=hR
 hodge₁:=by simpa[p.val_zero] using p.ufC 0 (by omega)
 hodge₂:=p.ufC 1 hn
def Profile.four(p:Profile A B 4){R:ℚ}(hR:R≤p.val 4):ahk.j3K R where
 toResidual3:=p.three (by decide) (hR.trans (p.step 3 le_rfl))
 r₄:=p.val 4
 step₄:=p.step 3 le_rfl
 rank₄:=hR
 hodge₃:=p.ufC 2 le_rfl
omit [Infinite K] [Module.Finite K A] [Module.Finite K B] in
theorem Profile.lIi(p:Profile A B n){N:ℕ}{f:ℕ→ℤ}
  (hf:Coeff f n N)(le:∀m:ℕ,f m≤term B m):
  (N:ℚ)/(p.d 0:ℚ)≤p.val n:=by
 apply div_le_div_of_nonneg_right _ (by positivity)
 exact_mod_cast (Int.ofNat_le.mp (hf.compare p.right ⟨0,fun i _=>le i⟩))
theorem ufp(a:ℕ):
  Coeff (fun m=>(a:ℤ)*m^3) 3 (6*(a:ℤ)):=by
 refine⟨0,fun m _=> ?_⟩
 simp only[Function.iterate_succ_apply',Function.iterate_zero_apply,diff,Nat.cast_add,Nat.cast_one]
 ring
theorem ufM(a:ℕ):
  Coeff (fun m=>(a:ℤ)*m^4) 4 (24*(a:ℤ)):=by
 refine⟨0,fun m _=> ?_⟩
 simp only[Function.iterate_succ_apply',Function.iterate_zero_apply,diff,Nat.cast_add,Nat.cast_one]
 ring
omit [Infinite K] [Module.Finite K A] [Module.Finite K B] in
theorem Profile.lIj(p:Profile A B 3){a:ℕ}(h:∀m:ℕ,a*m^3≤Rk B m):
  6*(a:ℚ)/p.d 0≤p.val 3:=by
 have hc:Coeff (fun m=>(a:ℤ)*m^3) 3 ((6*a:ℕ):ℤ):=by
  push_cast
  exact ufp a
 simpa using p.lIi hc (fun m=>by unfold term;exact_mod_cast h m)
omit [Infinite K] [Module.Finite K A] [Module.Finite K B] in
theorem Profile.ufP(p:Profile A B 4){a:ℕ}(h:∀m:ℕ,a*m^4≤Rk B m):
  24*(a:ℚ)/p.d 0≤p.val 4:=by
 have hc:Coeff (fun m=>(a:ℤ)*m^4) 4 ((24*a:ℕ):ℤ):=by
  push_cast
  exact ufM a
 simpa using p.lIi hc (fun m=>by unfold term;exact_mod_cast h m)
end
/- AtlasPolynomial71 -/
section
open Module MvPolynomial
universe uK
variable{σ K L:Type uK} [Field K][Field L][Algebra K L]
variable{A B:Submodule K L}{φ:MvPolynomial σ K →ₐ[K] L}
structure ufi(φ:MvPolynomial σ K →ₐ[K] L):Prop where
 injective:Function.Injective φ
 generate:∀x:L, ∃p q,φ q≠0∧φ p/φ q=x
theorem tTS(K σ:Type uK)[Field K]:
  ufi (IsScalarTower.toAlgHom K (MvPolynomial σ K)
   (FractionRing (MvPolynomial σ K))):=by
 let R:=MvPolynomial σ K
 constructor
 · exact IsFractionRing.injective R _
 · intro x
   obtain⟨p,q,hq,he⟩:=IsFractionRing.div_surjective R x
   exact⟨p,q,(map_ne_zero_iff _ (IsFractionRing.injective R _)).mpr
    (mem_nonZeroDivisors_iff_ne_zero.mp hq),he⟩
theorem ufi.cover(h:ufi φ)
  (hA : (1:L) ∈ A) (vars : ∀ i, φ («X» i) ∈ A) : Cover A := by
 have hp (f:MvPolynomial σ K):∃m:ℕ,φ f∈A^m:=by
  induction f using MvPolynomial.induction_on with
  | C a=>
   refine⟨0,?_⟩
   rw[show C a=algebraMap K (MvPolynomial σ K) a from rfl,φ.commutes]
   simp
  | add p q h1 h2=>
   obtain⟨m,hm⟩:=h1
   obtain⟨n,hn⟩:=h2
   refine⟨max m n,?_⟩
   rw[map_add]
   exact Submodule.add_mem _ (sv7 hA (le_max_left _ _) hm) (sv7 hA (le_max_right _ _) hn)
  | mul_X p i h1=>
   obtain⟨m,hm⟩:=h1
   refine⟨m+1,?_⟩
   rw[map_mul,pow_succ]
   exact Submodule.mul_mem_mul hm (vars i)
 apply ssR
 intro x
 obtain⟨p,q,hq,rfl⟩:=h.generate x
 obtain⟨m,hm⟩:=hp p
 obtain⟨n,hn⟩:=hp q
 refine⟨max m n,φ q,hq,sv7 hA (le_max_right _ _) hn,?_⟩
 rw[mul_div_cancel₀ _ hq]
 exact sv7 hA (le_max_left _ _) hm
def aDU(φ:MvPolynomial σ K →ₐ[K] L)(V:Submodule K (MvPolynomial σ K))
  (c:L):Submodule K L:=
 (V.map φ.toLinearMap).map (LinearMap.mulLeft K c)
theorem ufV(hφ:Function.Injective φ)(V:Submodule K (MvPolynomial σ K))
  {c:L}(hc:c≠0):
  finrank K (aDU φ V c)=finrank K V:=by
 unfold aDU
 rw[ufa _ hc]
 exact(Submodule.equivMapOfInjective φ.toLinearMap hφ V).symm.finrank_eq
theorem t8o{V:Submodule K (MvPolynomial σ K)}{f:MvPolynomial σ K}
  (hf:f∈V)(c:L):c*φ f∈aDU φ V c:=⟨_,⟨_,hf,rfl⟩,rfl⟩
theorem ufU{M V:Submodule K (MvPolynomial σ K)}{c:L}
  (hc:c≠0)(h:V≤M):k73 (M.map φ.toLinearMap) (aDU φ V c):=by
 refine⟨c⁻¹,inv_ne_zero hc,?_⟩
 rintro _ ⟨_,⟨f,hf,rfl⟩,rfl⟩
 change c⁻¹*(c*φ f)∈_
 rw[inv_mul_cancel_left₀ hc]
 exact Submodule.mem_map_of_mem (h hf)
theorem tT2(hφ:Function.Injective φ)(V:Submodule K (MvPolynomial σ K))(m:ℕ):
  Rk (V.map φ.toLinearMap) m=finrank K (V^m:Submodule K (MvPolynomial σ K)):=by
 unfold Rk
 rw[←Submodule.map_pow]
 exact(Submodule.equivMapOfInjective φ.toLinearMap hφ _).symm.finrank_eq
def enlarge(V:Submodule K (MvPolynomial σ K)):Submodule K (MvPolynomial σ K):=
 Submodule.span K {p | ∃f∈V, ∃e:σ →₀ ℕ,(∀i,e i≤1)∧p=f*monomial e 1}
theorem dOn{V:Submodule K (MvPolynomial σ K)}{f:MvPolynomial σ K}
  (hf:f∈V){e:σ →₀ ℕ}(he:∀i,e i≤1):
  f*monomial e 1∈enlarge V:=Submodule.subset_span ⟨f,hf,e,he,rfl⟩
theorem fyN{V M:Submodule K (MvPolynomial σ K)}
  (h:∀f∈V, ∀e:σ →₀ ℕ,(∀i,e i≤1)→f*monomial e 1∈M):
  enlarge V≤M:=by
 apply Submodule.span_le.mpr
 rintro _ ⟨f,hf,e,he,rfl⟩
 exact h f hf e he
theorem normalized{V:Submodule K (MvPolynomial σ K)}
  (mod:ufi φ){f:MvPolynomial σ K}(hf:f∈V)(hn:f≠0):
  1∈aDU φ (enlarge V) (φ f)⁻¹∧Cover (aDU φ (enlarge V) (φ f)⁻¹):=by
 classical
 have hφ:=(map_ne_zero_iff _ mod.injective).mpr hn
 have mMF (e:σ →₀ ℕ) (he:∀i,e i≤1):
   φ (monomial e 1)∈aDU φ (enlarge V) (φ f)⁻¹:=by
  have hh:=t8o (φ:=φ) (dOn hf he) (φ f)⁻¹
  rwa[map_mul,inv_mul_cancel_left₀ hφ] at hh
 have h0:=mMF 0 (by simp)
 rw[monomial_zero',map_one,map_one] at h0
 refine⟨h0,mod.cover h0 ?_⟩
 intro i
 apply mMF (Finsupp.single i 1)
 intro j
 by_cases h:i=j<;>simp[h]
variable[Infinite K][Fintype σ]
theorem ufH(ord:MonomialOrder σ)(mod:ufi φ)
  (M V:Submodule K (MvPolynomial σ K))[Module.Finite K M][Module.Finite K V]
  (one : (1:MvPolynomial σ K) ∈ M) (vars : ∀ i, «X» i ∈ M)
  (hv:V≠ ⊥)(en:enlarge V≤M)
  (ai0:Growth (Rk (M.map φ.toLinearMap)) (Fintype.card σ)):
  ∃(c:L) (p:Profile (M.map φ.toLinearMap) (aDU φ (enlarge V) c) (Fintype.card σ)),
   c≠0∧(∀q:ℕ,finrank K V*q^Fintype.card σ≤Rk (aDU φ (enlarge V) c) q) ∧
   (∀q:ℕ,Rk (M.map φ.toLinearMap) q=finrank K (M^q:Submodule K (MvPolynomial σ K))) ∧
   (∀i≤Fintype.card σ,0<p.val i):=by
 obtain⟨f,hf,hn⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hv
 let c:=(φ f)⁻¹
 have hc:c≠0:=inv_ne_zero ((map_ne_zero_iff _ mod.injective).mpr hn)
 have h1:(1:L)∈M.map φ.toLinearMap:=⟨1,one,map_one φ⟩
 have cv:=mod.cover h1 (fun i=>Submodule.mem_map_of_mem (vars i))
 obtain⟨h2,hc2⟩:=normalized mod hf hn
 have:Module.Finite K (enlarge V):=
  Submodule.finiteDimensional_of_le (K:=K) (V:=MvPolynomial σ K) en
 have:Module.Finite K (aDU φ (enlarge V) c):=by unfold aDU;infer_instance
 let s:ufj (M.map φ.toLinearMap) (aDU φ (enlarge V) c) (Fintype.card σ):=
  ⟨h1,h2,cv,hc2,ufU hc en,ai0⟩
 refine⟨c,s.gbX,hc,?_,tT2 mod.injective M,fun _ hi=>s.gbX.val_pos hi⟩
 exact tT4 ord mod.injective hc V
  (fun _ h e he=>t8o (dOn h he) _)
end
/- AtlasBox71 -/
section
open Finset MvPolynomial
open scoped Pointwise
def Triangle(D m:ℕ):=
 Σ z:Fin (m+1),Σ y:Fin (2*(m-z.val)+1),Fin (D-z.val-y.val+1)
instance (D m:ℕ):Fintype (Triangle D m):=by unfold Triangle;infer_instance
theorem ufZ{D m z:ℕ}(hd:2*m≤D)(hz:z≤ m):
  ∑y∈range (2*(m-z)+1),(D-z-y+1)=(2*(m-z)+1)*(D-m+1):=by
 let n:=2*(m-z)+1
 have hsum: ∑y∈range n,(D-z-y+1) + ∑y∈range n,y=n*(D-z+1):=by
  rw[←sum_add_distrib]
  calc
   _= ∑_∈range n,(D-z+1):=by
    apply sum_congr rfl
    intro y hy
    have hy':=mem_range.mp hy
    unfold n at hy'
    omega
   _=_:=by simp
 have hlast: ∑y∈range n,y=n*(m-z):=by
  apply Nat.eq_of_mul_eq_mul_right (by decide:0<2)
  rw[sum_range_id_mul_two,mul_assoc]
  congr 1
  unfold n
  omega
 rw[hlast,show D-z+1=D-m+1+(m-z) by omega,mul_add] at hsum
 exact Nat.add_right_cancel hsum
theorem rWz(m:ℕ):
  ∑z∈range (m+1),(2*(m-z)+1)=(m+1)^2:=by
 induction m with
 | zero=>simp
 | succ m ih=>
  rw[sum_range_succ']
  simp only[Nat.succ_sub_succ_eq_sub,Nat.sub_zero,ih]
  ring
theorem bhx{D m:ℕ}(hd:2*m≤D):
  Fintype.card (Triangle D m)=(m+1)^2*(D-m+1):=by
 unfold Triangle
 simp only[Fintype.card_sigma,Fintype.card_fin]
 rw[Fin.sum_univ_eq_sum_range (fun z=> ∑y:Fin (2*(m-z)+1),(D-z-y.val+1))]
 calc
  _= ∑z∈range (m+1),(2*(m-z)+1)*(D-m+1):=by
   apply sum_congr rfl
   intro z hz
   rw[Fin.sum_univ_eq_sum_range (fun y=>D-z-y+1)]
   exact ufZ hd (by simpa using hz)
  _=_:=by rw[←sum_mul,rWz]
variable{σ ι:Type*} [Fintype σ](E:(Fin 3 ⊕ ι) ≃ σ)
def rqG(i:Fin 3):=E (.inl i)
def rqv(i:ι):=E (.inr i)
def nqe(x y z:ℕ)(a:ι→ℕ):σ →₀ ℕ:=
 Finsupp.equivFunOnFinite.symm fun i=>Sum.elim ![x,y,z] a (E.symm i)
@[simp] theorem ufF (x y z:ℕ) (a:ι→ℕ) (i:Fin 3):
  nqe E x y z a (rqG E i)= ![x,y,z] i:=by
 change Sum.elim ![x,y,z] a (E.symm (E _))=_
 simp
@[simp] theorem ufG (x y z:ℕ) (a:ι→ℕ) (i:ι):
  nqe E x y z a (rqv E i)=a i:=by
 change Sum.elim ![x,y,z] a (E.symm (E _))=_
 simp
omit [Fintype σ] in
theorem ufz{p q:σ →₀ ℕ}(h:∀i,p (rqG E i)=q (rqG E i))
  (k:∀i,p (rqv E i)=q (rqv E i)):p=q:=by
 ext j
 obtain⟨i,rfl⟩:=E.surjective j
 cases i with
 | inl i=>exact h i
 | inr i=>exact k i
def box(D w:ℕ)(A:ι→ℕ):Set (σ →₀ ℕ):=
 {e | e (rqG E 0)+e (rqG E 1)+e (rqG E 2)≤D ∧
  e (rqG E 1)+2*e (rqG E 2)≤w∧ ∀i,e (rqv E i)≤A i}
def ufw{D m:ℕ}{A:ι→ℕ}(e:box E D (2*m) A):
  Triangle D m×(∀i,Fin (A i+1)):=by
 let a:=e.val (rqG E 0)
 let b:=e.val (rqG E 1)
 let c:=e.val (rqG E 2)
 have h:a+b+c≤D∧b+2*c≤2*m:=⟨e.property.1,e.property.2.1⟩
 exact⟨⟨⟨c,by omega⟩,⟨b,by dsimp;omega⟩,⟨a,by dsimp;omega⟩⟩,
  fun i=>⟨_,Nat.lt_succ_of_le (e.property.2.2 i)⟩⟩
theorem ufY{D m:ℕ}{a b:Triangle D m}(hz:a.fst.val=b.fst.val)
  (hy:a.snd.fst.val=b.snd.fst.val)(hx:a.snd.snd.val=b.snd.snd.val):a=b:=by
 rcases a with ⟨⟨z,_⟩,⟨y,_⟩,⟨x,_⟩⟩
 rcases b with ⟨⟨z',_⟩,⟨y',_⟩,⟨x',_⟩⟩
 dsimp only at hz hy hx
 subst z' y' x'
 rfl
def kuk{D m:ℕ}(hd:2*m≤D)(A:ι→ℕ):
  ↥(box E D (2*m) A) ≃ (Triangle D m×(∀i,Fin (A i+1))) where
 toFun:=ufw E
 invFun:=by
  rintro ⟨⟨z,y,x⟩,a⟩
  refine⟨nqe E x.val y.val z.val (fun i=>(a i).val),?_⟩
  have hz:=z.isLt
  have hy:=y.isLt
  have hx:=x.isLt
  simp only[box,Set.mem_ofPred_eq,ufF,ufG,Matrix.cons_val_zero,Matrix.cons_val_one]
  change x.val+y.val+z.val≤D∧y.val+2*z.val≤2*m∧ ∀i,(a i).val≤A i
  exact⟨by omega,by omega,fun i=>Nat.le_of_lt_succ (a i).isLt⟩
 left_inv:=by
  intro e
  apply Subtype.ext
  apply ufz E
  · intro i
    fin_cases i<;>simp[ufw]
  · intro i
    simp[ufw]
 right_inv:=by
  rintro ⟨⟨⟨z,hz⟩,⟨y,hy⟩,⟨x,hx⟩⟩,a⟩
  apply Prod.ext
  · apply ufY<;>simp[ufw]
  · funext i
    simp[ufw]
section
variable[Fintype ι][DecidableEq ι]
theorem ufk{D m:ℕ}(hd:2*m≤D)(A:ι→ℕ)
  [Fintype (box E D (2*m) A)]:
  Fintype.card (box E D (2*m) A)=(m+1)^2*(D-m+1) * ∏i,(A i+1):=by
 rw[Fintype.card_congr (kuk E hd A),Fintype.card_prod,bhx hd,Fintype.card_pi]
 simp
end
omit [Fintype σ] in
theorem box_zero:
  box E 0 0 (fun _=>0)=0:=by
 ext p
 rw[Set.mem_zero]
 constructor
 · rintro ⟨h,_,k⟩
   apply ufz E
   · intro i
     fin_cases i<;>simp<;>omega
   · intro i
     simpa using k i
 · rintro rfl
   simp[box]
theorem ufW{q x y z m D:ℕ}(hd:2*m≤D)
  (ht:x+y+z≤q*D+D)(hw:y+2*z≤2*(q*m+m)):
  ∃x' y' z':ℕ,x'≤x∧y'≤y∧z'≤z ∧
   x'+y'+z'≤D∧y'+2*z'≤2*m ∧
   (x-x')+(y-y')+(z-z')≤q*D∧y-y'+2*(z-z')≤2*(q*m):=by
 have hD:=Nat.mul_le_mul_left q hd
 rw[←mul_assoc,mul_comm q 2,mul_assoc] at hD
 let a:=min z m
 let b:=min y (2*(m-a))
 have ha:a≤z∧a≤ m∧z-a≤q*m:=by unfold a;omega
 have hb:b≤y∧b+2*a≤2*m∧y-b+2*(z-a)≤2*(q*m):=by
  unfold b a;omega
 refine⟨min x (D-b-a),b,a,?_⟩
 omega
theorem ifl{D m:ℕ}(hd:2*m≤D)(A:ι→ℕ)(q:ℕ):
  q•box E D (2*m) A=box E (q*D) (2*(q*m)) (fun i=>q*A i):=by
 induction q with
 | zero=>simp[box_zero]
 | succ q ih=>
  rw[succ_nsmul,ih]
  simp only[Nat.succ_mul q]
  ext e
  rw[Set.mem_add]
  constructor
  · rintro ⟨a,⟨ha,hb,hc⟩,b,⟨hd,he,hf⟩,rfl⟩
    simp only[box,Set.mem_ofPred_eq,Finsupp.add_apply]
    exact⟨by omega,by omega,fun i=>Nat.add_le_add (hc i) (hf i)⟩
  · rintro ⟨ht,hw,hseed⟩
    obtain⟨x,y,z,hx,hy,hz,hm,hn,hu,hv⟩:=ufW hd ht hw
    let b:=nqe E x y z (fun i=>min (e (rqv E i)) (A i))
    have hb:b≤e:=by
     intro j
     obtain⟨i,rfl⟩:=E.surjective j
     cases i with
     | inl i=>
      change b (rqG E i)≤e (rqG E i)
      fin_cases i<;>simp[b]<;>assumption
     | inr i=>
      change b (rqv E i)≤e (rqv E i)
      simp[b]
    refine⟨e-b,?_,b,?_,tsub_add_cancel_of_le hb⟩
    · simp only[b,box,Set.mem_ofPred_eq,Finsupp.tsub_apply,ufF,ufG]
      refine⟨hu,hv,?_⟩
      intro i
      have:e (rqv E i)≤q*A i+A i:=hseed i
      omega
    · simp only[b,box,Set.mem_ofPred_eq,ufF,ufG]
      exact⟨hm,hn,fun i=>min_le_right _ _⟩
def ba8(K:Type*)[Field K](D w:ℕ)(A:ι→ℕ):=
 restrictSupport K (box E D w A)
variable(K:Type*)[Field K][Fintype ι]
theorem ufA{D m:ℕ}(hd:2*m≤D)(A:ι→ℕ):
  Module.Finite K (ba8 E K D (2*m) A):=by
 classical
 letI:=Fintype.ofEquiv _ (kuk E hd A).symm
 exact Module.Finite.of_basis (basisRestrictSupport K _)
theorem ifi{D m:ℕ}(hd:2*m≤D)(A:ι→ℕ)(q:ℕ):
  Module.finrank K ((ba8 E K D (2*m) A)^q:Submodule K (MvPolynomial σ K)) =
   (q*m+1)^2*(q*(D-m)+1) * ∏i,(q*A i+1):=by
 classical
 unfold ba8
 rw[←restrictSupport_nsmul,ifl E hd]
 have hD:=Nat.mul_le_mul_left q hd
 rw[←mul_assoc,mul_comm q 2,mul_assoc] at hD
 letI:=Fintype.ofEquiv _ (kuk E hD (fun i=>q*A i)).symm
 rw[Module.finrank_eq_card_basis (basisRestrictSupport K _),ufk E hD,Nat.mul_sub]
end
/- AtlasVolume71 -/
section
open Finset MvPolynomial Module
theorem ufx(f:ℕ→ℤ)(a:ℤ)(d m:ℕ):
  (diff^[d+1] fun i:ℕ=>((i:ℤ)*a+1)*f i) m =
   ((m:ℤ)*a+1)*(diff^[d+1] f m)+(d+1:ℤ)*a*(diff^[d] f (m+1)):=by
 induction d generalizing m with
 | zero=>
  simp only[Function.iterate_succ_apply',Function.iterate_zero_apply,diff,Nat.cast_add,Nat.cast_one]
  ring
 | succ d ih=>
  rw[Function.iterate_succ_apply',diff,ih,ih]
  simp only[Function.iterate_succ_apply',diff,Nat.cast_succ]
  ring
structure ife(f:ℕ→ℕ) (d c:ℕ):Prop where
 lower:∀q,q^d≤f q
 upper:ubM f d
 aGe:Coeff (fun q=>(f q:ℤ)) d ((d.factorial*c:ℕ):ℤ)
variable{f:ℕ→ℕ}{d c:ℕ}
theorem ife.ai0(h:ife f d c):Growth f d:=by
 refine⟨h.upper,?_⟩
 rintro j rfl ⟨k,b,hb⟩
 let n:=k+b+1
 have hn:b<n:=by unfold n;omega
 have hp:0<n:=by omega
 have h1:=(h.lower n).trans (hb n (by unfold n;omega))
 rw[pow_succ,mul_comm (n^j)] at h1
 exact(Nat.not_le_of_gt hn) (Nat.le_of_mul_le_mul_right h1 (pow_pos hp j))
theorem ife.one:ife (fun _=>1) 0 1:=by
 exact⟨by simp,⟨0,1,by simp⟩,⟨0,by simp⟩⟩
theorem ife.mul(h:ife f d c){a:ℕ}(ha:0<a):
  ife (fun q=>(q*a+1)*f q) (d+1) (a*c):=by
 constructor
 · intro q
   rw[pow_succ',←one_mul q]
   apply Nat.mul_le_mul _ (by simpa using h.lower q)
   simp only[one_mul]
   exact le_trans (Nat.le_mul_of_pos_right q ha) (Nat.le_succ _)
 · obtain⟨k,b,hb⟩:=h.upper
   refine⟨k+1,(a+1)*b,?_⟩
   intro q hq
   have h0:q*a+1≤(a+1)*q:=by rw[add_mul,one_mul,mul_comm a q];omega
   exact(Nat.mul_le_mul h0 (hb _ (by omega))).trans (by rw[pow_succ];exact le_of_eq (by ring))
 · obtain⟨k,hk⟩:=h.aGe
   refine⟨k,?_⟩
   intro q hq
   simp only[Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.factorial_succ]
   rw[ufx,Function.iterate_succ_apply',diff,hk _ (by omega),hk q hq]
   push_cast
   ring
theorem ife.prod{ι:Type*}(A:ι→ℕ)(ha:∀i,0<A i)(s:Finset ι):
  ife (fun q=> ∏i∈s,(q*A i+1)) s.card (∏i∈s,A i):=by
 classical
 induction s using Finset.induction_on with
 | empty=>simpa using ife.one
 | @insert i s hi ih=>
  simpa only[Finset.prod_insert hi,Finset.card_insert_of_notMem hi] using ih.mul (ha i)
theorem ife.box{ι:Type*} [Fintype ι]{D m:ℕ}(A:ι→ℕ)
  (ha:∀i,0<A i)(hd:2*m≤D)(hm:0< m):
  ife (fun q=>(q*m+1)^2*(q*(D-m)+1) * ∏i,(q*A i+1))
   (3+Fintype.card ι) (m^2*(D-m)*∏i,A i):=by
 have h:0<D-m:=by omega
 have hh:=(((ife.prod A ha univ).mul h).mul hm).mul hm
 rw[add_comm 3]
 simpa only[pow_two,mul_assoc,Finset.card_univ,show 3=1+1+1 from rfl,←Nat.add_assoc] using hh
theorem Coeff.unique{f:ℕ→ℤ}{r s:ℤ}(h:Coeff f d r)(h':Coeff f d s):r=s:=by
 obtain⟨k,hk⟩:=h
 obtain⟨l,hl⟩:=h'
 exact(hk (k+l) (by omega)).symm.trans (hl _ (by omega))
theorem ufN(a:ℕ):
  Coeff (fun m=>(a:ℤ)*m^5) 5 (120*(a:ℤ)):=by
 refine⟨0,fun m _=> ?_⟩
 simp only[Function.iterate_succ_apply',Function.iterate_zero_apply,diff,Nat.cast_add,Nat.cast_one]
 ring
universe uK
variable{σ ι K L:Type uK} [Field K][Field L][Algebra K L]
variable{A B:Submodule K L}
theorem Profile.ufO(p:Profile A B 5){a:ℕ}(h:∀m:ℕ,a*m^5≤Rk B m):
  120*(a:ℚ)/p.d 0≤p.val 5:=by
 have hc:Coeff (fun m=>(a:ℤ)*m^5) 5 ((120*a:ℕ):ℤ):=by
  push_cast
  exact ufN a
 simpa using p.lIi hc (fun m=>by unfold term;exact_mod_cast h m)
variable[Fintype σ][Fintype ι]{φ:MvPolynomial σ K →ₐ[K] L}
theorem ufl(E:(Fin 3 ⊕ ι) ≃ σ)
  (hp:Function.Injective φ){D m:ℕ}(A:ι→ℕ)
  (ha:∀i,0<A i)(hd:2*m≤D)(hm:0< m):
  ife (Rk ((ba8 E K D (2*m) A).map φ.toLinearMap))
   (Fintype.card σ) (m^2*(D-m)*∏i,A i):=by
 have he:Fintype.card σ=3+Fintype.card ι:=by
  rw[←Fintype.card_congr E,Fintype.card_sum,Fintype.card_fin]
 rw[he,show Rk ((ba8 E K D (2*m) A).map φ.toLinearMap)=_ from
  funext fun q=>(tT2 hp _ q).trans (ifi E K hd A q)]
 exact ife.box A ha hd hm
end
end baw
end
section
set_option maxRecDepth 12000
noncomputable section
namespace baw.baA
open AddMonoidAlgebra Module Finset
open scoped Classical
variable{K L ι:Type*} [Field K][CommRing L][Algebra K L][Fintype ι]
variable{V:ι→ Submodule K L}{A B:Submodule K L}
open MvPolynomial abk.Geometry
variable{σ:Type*} [Finite σ]
local notation "R" => MvPolynomial σ K
variable{U:ι→ Submodule K (MvPolynomial σ K)}{I J:Ideal (MvPolynomial σ K)}
variable{D E:Submodule K (MvPolynomial σ K)}{l r:List (Submodule K (MvPolynomial σ K))}
variable{n:ℕ}
/- AtlasOrdinary71 -/
section
def standard(σ K:Type*)[Field K]:=restrictTotalDegree σ K 1
theorem ptD(σ K:Type*)[Field K][Finite σ]:amg (standard σ K):=
 ⟨by simp[standard,mem_restrictTotalDegree],by unfold standard;infer_instance⟩
omit [Finite σ] in
theorem ufX (d : σ →₀ ℕ) (a : K) (h : d.degree ≤ n) :
    monomial d a ∈ (standard σ K)^n := by
  have hu : (1:R) ∈ standard σ K := by simp [standard,mem_restrictTotalDegree]
  induction n generalizing d with
  | zero =>
    have he := (Finsupp.degree_eq_zero_iff d).mp (Nat.eq_zero_of_le_zero h)
    rw [he,monomial_zero',pow_zero]
    exact Submodule.mem_one.mpr ⟨a,rfl⟩
  | succ n ih =>
    by_cases hx : d = 0
    · rw [hx,monomial_zero']
      exact ifG hu (Nat.zero_le _) (by
        change C a ∈ standard σ K ^ 0
        rw [pow_zero]
        exact Submodule.mem_one.mpr ⟨a,rfl⟩)
    obtain ⟨i,hi⟩ := Finsupp.support_nonempty_iff.mpr hx
    have hl : Finsupp.single i 1 ≤ d := Finsupp.single_le_iff.mpr
      (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
    have hg := congrArg Finsupp.degree (tsub_add_cancel_of_le hl)
    rw [map_add,Finsupp.degree_single] at hg
    have hp := ih (d-Finsupp.single i 1) (by omega)
    have hm := Submodule.mul_mem_mul hp
      (show MvPolynomial.X i ∈ standard σ K by simp [standard,mem_restrictTotalDegree])
    rw [pow_succ]
    simpa only [MvPolynomial.X,monomial_mul_monomial,mul_one,tsub_add_cancel_of_le hl] using hm
omit [Finite σ] in
theorem rPD(σ K:Type*)[Field K](n:ℕ):
  (standard σ K)^n=restrictTotalDegree σ K n:=by
 refine le_antisymm ?_ ?_
 · simpa using udY (A:=standard σ K) (n:=1) le_rfl n
 · intro p hp
   rw[mem_restrictTotalDegree] at hp
   rw[as_sum p]
   apply Submodule.sum_mem
   intro d hd
   exact ufX _ _ ((le_totalDegree hd).trans hp)
theorem ufK(I:Ideal L)(B:Submodule K L)(n m:ℕ):
  aIu (List.replicate n B) (col I) (B^m) =
   diff^[n] (fun m:ℕ=>col I (B^m)) m:=by
 induction n generalizing m with
 | zero=>rfl
 | succ n ih=>
  rw[List.replicate_succ,udP,←pow_succ,ih,ih,Function.iterate_succ_apply',diff]
variable[Infinite K]
theorem ifH(I:Ideal R)(hD:amg D)(ha:ifa D)(hd:dim I≤n):
  Coeff (fun m=>col I (D^m)) n (symbol I (List.replicate n D)):=by
 let V:Unit→ Submodule K R:=fun _=>D
 have hv:Valid V:=by
  refine⟨fun _=>hD,?_⟩
  simpa[product,d4m,V] using ha
 have he:∀A∈List.replicate n D, ∃i,V i=A:=by
  intro A hA
  exact⟨(),(List.mem_replicate.mp hA).2.symm⟩
 obtain⟨t,ht⟩:=c6V.uniform (sxv hv he (I:=I) (by simpa using hd))
 refine⟨t,fun m hm=> ?_⟩
 rw[←ufK]
 simpa[d4m,V] using ht (fun _=>m) (fun _=>hm)
end
/- AtlasAgreement71 -/
section
open Filter
theorem ufy{P:Polynomial ℚ}(hd:P.natDegree≤n+1):
  (Polynomial.backwardDifference 1 P).coeff n=(n+1:ℚ)*P.coeff (n+1):=by
 rcases hd.lt_or_eq with hl|he
 · rw[Polynomial.coeff_eq_zero_of_natDegree_lt hl,mul_zero]
   by_cases hn:n=0
   · rw[hn] at hl
     rw[Polynomial.eq_C_of_natDegree_eq_zero (show P.natDegree=0 by omega),
      Polynomial.backwardDifference_C,Polynomial.coeff_zero]
   exact Polynomial.coeff_eq_zero_of_natDegree_lt
    ((Polynomial.natDegree_backwardDifference_le _ _).trans_lt (by omega))
 · have h:=Polynomial.coeff_backwardDifference_natDegree_sub_one 1 P
   rwa[Polynomial.leadingCoeff,he,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,one_mul] at h
theorem ifn{f:ℕ→ℤ}{P:Polynomial ℚ}{v:ℤ}(hd:P.natDegree≤n)
  (he:∀ᶠ m:ℕ in atTop,P.eval (m:ℚ)=(f m:ℚ))(hc:Coeff f n v):
  (v:ℚ)=n.factorial*P.coeff n:=by
 induction n generalizing P f with
 | zero=>
  obtain⟨t,ht⟩:=hc
  obtain⟨m,hm,h⟩:=(he.and (eventually_ge_atTop t)).exists
  have hx:f m=v:=ht _ h
  rw[Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hd),Polynomial.eval_C,hx] at hm
  simpa using hm.symm
 | succ n ih=>
  let Q:=Polynomial.backwardDifference 1 P
  have hq:Q.natDegree≤n:=
   (Polynomial.natDegree_backwardDifference_le _ _).trans (by omega)
  have hd':(Polynomial.taylor 1 Q).natDegree≤n:=by rwa[Polynomial.natDegree_taylor]
  have he':∀ᶠ m:ℕ in atTop,(Polynomial.taylor 1 Q).eval (m:ℚ)=(diff f m:ℚ):=by
   obtain⟨s,hs⟩:=eventually_atTop.mp he
   filter_upwards [eventually_ge_atTop s] with m hm
   rw[Polynomial.taylor_eval,Polynomial.eval_backwardDifference,add_sub_cancel_right,
    ←Nat.cast_succ,hs _ (by omega),hs m hm,diff,Int.cast_sub]
  have hv:Coeff (diff f) n v:=by
   obtain⟨k,hk⟩:=hc
   refine⟨k,fun m hm=> ?_⟩
   exact(Function.iterate_succ_apply diff n f) ▸ hk m hm
  rw[ih hd' he' hv,Polynomial.coeff_taylor_of_natDegree_le _ hq,
   show Q.coeff n=_ from ufy hd,Nat.factorial_succ]
  push_cast
  ring
theorem ptC(σ K:Type*)[Field K][Finite σ]:
  ifa (standard σ K):=ifg (ptD _ _).1
   (fun i=>by simp[standard,mem_restrictTotalDegree])
variable[Infinite K]
theorem agv(I:Ideal R)(hd:dim I≤n):
  mixed I (List.replicate n (standard σ K))=cost I n:=by
 have h:=ifH I (ptD σ K) (ptC σ K) hd
 apply ifn hd _ h
 filter_upwards [eventually_eval_affineHilbertPolynomial I] with m hm
 rw[rPD,hm]
 unfold col
 rw[Int.cast_natCast]
 rfl
theorem ifC(I:Ideal R):deg I (standard σ K)=affineDegree I:=
 (agv I le_rfl).trans (t9h I)
theorem replicate_mono(hl:hEW l)(hd:dim I≤n+l.length)
  (hD:amg D)(hE:amg E)(hle:D≤E):
  mixed I (List.replicate n D ++ l)≤mixed I (List.replicate n E ++ l):=by
 induction n generalizing l with
 | zero=>simp
 | succ n ih=>
  have hh:hEW (List.replicate n D ++ l):=by
   intro «X» h
   exact (List.mem_append.mp h).elim (hEW.replicate hD n «X») (hl «X»)
  simp only[List.replicate_succ,List.cons_append]
  refine(hJu hh (by simp;omega) hD hE hle).trans ?_
  have h':hEW (List.replicate n E ++ l):=by
   intro «X» h
   exact (List.mem_append.mp h).elim (hEW.replicate hE n «X») (hl «X»)
  rw[ptn (hh.cons hE) (by simp;omega) List.perm_middle.symm,
   ptn (h'.cons hE) (by simp;omega) List.perm_middle.symm]
  exact ih (hl.cons hE) (by simp;omega)
theorem k1V(I:Ideal R)(hD:amg D)(hE:amg E)(hle:D≤E):
  deg I D≤deg I E:=by
 simpa only[deg,List.append_nil] using replicate_mono (l:=[]) (I:=I) (n:=dim I)
  (by simp[hEW]) (by simp) hD hE hle
theorem pta(hI:I≠ ⊤)(hD:amg D)(ha:ifa D):0<deg I D:=by
 obtain⟨m,hm⟩:=ha _ (ptD σ K).2
 have h:=k1V I (ptD σ K) (hD.pow m) hm
 rw[ifC,deg_pow hD] at h
 by_contra! hh
 exact(not_le_of_gt (affineDegree_pos hI))
  (h.trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) hh))
theorem ssG{f:ℕ→ℤ}{v:ℤ}{a:ℕ}(h:Coeff f n v)(ha:n<a):
  Coeff f a 0:=by
 obtain⟨r,hr⟩:=Nat.exists_eq_add_of_le ha
 rw[hr]
 clear hr
 obtain⟨k,hk⟩:=h
 refine⟨k,?_⟩
 induction r with
 | zero=>
  intro m hm
  rw[Nat.add_zero,Function.iterate_succ_apply',diff,hk m hm,hk _ (by omega),sub_self]
 | succ r ih=>
  intro m hm
  rw[←Nat.add_assoc,Function.iterate_succ_apply',diff,ih m hm,ih _ (by omega),sub_self]
theorem ufI(hI:I≠ ⊤)(hD:amg D)(ha:ifa D)
  {r:ℕ}(hr:0<r)(hc:Coeff (fun m=>col I (D^m)) n r):
  dim I=n∧deg I D=r:=by
 rcases lt_trichotomy (dim I) n with hl|he|hg
 · have h:=hc.unique (ifH I hD ha hl.le)
   rw[ud8 (hEW.replicate hD n) (by simpa using hl)] at h
   omega
 · refine⟨he,?_⟩
   rw[deg,he,mixed,←hc.unique (ifH I hD ha he.le),Int.cast_natCast]
 · have he:=(ifH I hD ha le_rfl).unique (ssG hc hg)
   have hp:=pta hI hD ha
   rw[deg,mixed,he,Int.cast_zero] at hp
   exact(lt_irrefl _ hp).elim
end
end baw.baA
end
/- IrisGeo -/
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Geo
open baw baw.baA abk.Geometry
open MvPolynomial (rename pderiv aeval)
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open a6C (L a7X)
abbrev dVZ:=FractionRing (Polynomial L)
abbrev bb9:ℕ:=2130706433
abbrev Ω:=AlgebraicClosure dVZ
abbrev R:=MvPolynomial (Fin 5) Ω
abbrev System:=Submodule Ω R
def kfg(g:a5j)(w z:K):Fin 5→dVZ:=
 let ι:=algebraMap (Polynomial L) dVZ
 let U:=a7X (g z)
 let s:=ι (Polynomial.C (algebraMap K L (z-w)))
 ![ι U,ι U.derivative,ι (Polynomial.hasseDeriv 2 U),s,s^bb9]
def point(g:a5j)(w z:K):Fin 5→Ω:=
 fun i=>algebraMap dVZ Ω (kfg g w z i)
def On(g:a5j)(w:K)(P:Ideal R)(U:Finset K):Prop:=
 ∀z∈U, ∀f∈P,aeval (point g w z) f=0
def Packet(g:a5j)(w:K)(U:Finset K)(h:ℕ):Prop:=
 ∃(r:I→K) (B V:Polynomial K) (F:a5j) (a:ℕ),
  Chord r g U B V F a w∧(∀z∈U,178363≤(marks r (g z)).card) ∧
  a+h=B.natDegree∧250500000000000000=U.card ∧
  baw.Lift.HasLift g w U h (45478+h) (3*h)
theorem Packet.lift{g:a5j}{w:K}{U:Finset K}{h:ℕ}
  (p:Packet g w U h):baw.Lift.HasLift g w U h (45478+h) (3*h):=by
 obtain⟨_,_,_,_,_,_,_,_,_,hl⟩:=p
 exact hl
def slots:(Fin 3 ⊕ Fin 2) ≃ Fin 5:=finSumFinEquiv
abbrev Generic(d:ℕ):=FractionRing (MvPolynomial (Fin d) Ω)
def fAI:(Fin 4 ⊕ Fin 1) ≃ Fin 5:=finSumFinEquiv
def fza:(Fin 4 ⊕ Fin 1) ≃ Fin 5:=fAI.trans (Equiv.swap 3 4)
def «Y» : System := ba8 slots Ω 88024 28896 ![0,0]
def S:System:=ba8 slots Ω 0 0 ![1,0]
def T:System:=ba8 slots Ω 0 0 ![0,1]
def psN(P:Ideal R):Ideal (MvPolynomial (Fin 3) Ω):=
 P.comap (rename (rqG slots):MvPolynomial (Fin 3) Ω →ₐ[Ω] R)
def lWr(P:Ideal R):Ideal (MvPolynomial (Fin 2) Ω):=
 P.comap (rename (rqv slots):MvPolynomial (Fin 2) Ω →ₐ[Ω] R)
def gdy(P:Ideal R)(i:Fin 5):Prop:= ∀a:Ω,MvPolynomial.X i-MvPolynomial.C a∉P
def psy(P:Ideal R):Prop:=
 ∃f∈P,pderiv 3 f∉P∨pderiv 4 f∉P
def dQI(P:Ideal R):Prop:=
 ∃f∈P, ∃g∈P,pderiv 3 f*pderiv 4 g-pderiv 4 f*pderiv 3 g∉P
structure Parent(P:Ideal R) (axis:Bool):Prop where
 prime:P.IsPrime
 size:dim P=3
 dGM:lWr P= ⊥
 value:gdy P 0
 jets:dim (psN P)=if axis then 3 else 2
 asH:if axis then dQI P else psy P
structure hEX(C:Ideal R):Prop where
 prime:C.IsPrime
 size:dim C=2
 dGM:lWr C= ⊥
 value:gdy C 0
 asH:dQI C
structure Line(L:Ideal R):Prop where
 prime:L.IsPrime
 size:dim L=1
 value:gdy L 0
 seed:gdy L 3
 other:gdy L 4
 asH:dQI L
def a7k (P : Ideal R) := mixed P [«Y»,S,T] / 88024
def hDJ (P : Ideal R) := mixed P [«Y»,«Y»,S] / 88024^2
def ggq (P : Ideal R) := mixed P [«Y»,«Y»,T] / 88024^2
def hFx(C:Ideal R):=mixed C [S,T]
def hFY (C : Ideal R) := mixed C [«Y»,S] / 88024
def hF3 (C : Ideal R) := mixed C [«Y»,T] / 88024
def gdJ(L:Ideal R):=mixed L [S]
def hGL(L:Ideal R):=mixed L [T]
def hGH (L : Ideal R) := mixed L [«Y»] / 88024
end ahk.Geo
end
end
end
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasGeneral71 -/
noncomputable section
namespace baw.baA
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
section
open AddMonoidAlgebra Module Finset
open scoped Classical
variable{K L ι:Type*} [Field K][CommRing L][Algebra K L][Fintype ι]
variable{V:ι→ Submodule K L}{A B:Submodule K L}
section
variable{W:Type*} [AddCommGroup W][Module K W]
def General(K:Type*)[Field K]{W:Type*} [AddCommGroup W][Module K W](p:W→ Prop):=
 ∃s:Set (Submodule K W),s.Finite∧(∀t∈s,t≠ ⊤)∧ ∀x,(∀t∈s,x∉t)→p x
variable{p q:W→ Prop}
theorem General.and(hp:General K p)(hq:General K q):General K (fun x=>p x∧q x):=by
 obtain⟨s,hs,hu,h⟩:=hp
 obtain⟨t,ht,hv,g⟩:=hq
 refine⟨s∪t,hs.union ht,fun a ha=>ha.elim (hu _) (hv _),fun x hx=> ?_⟩
 exact⟨h x (fun t ht=>hx t (.inl ht)),g x (fun t ht=>hx t (.inr ht))⟩
theorem General.imp(hp:General K p)(h:∀x,p x→ q x):General K q:=by
 obtain⟨s,hs,hu,g⟩:=hp
 exact⟨s,hs,hu,fun x hx=>h x (g x hx)⟩
theorem General.choose[Infinite K](hp:General K p):∃x,p x:=by
 obtain⟨s,hs,hu,g⟩:=hp
 have:Finite s:=hs.to_subtype
 obtain⟨x,hx⟩:=Submodule.exists_forall_notMem_of_forall_ne_top
  (fun a:s=>a.val) (fun a=>hu _ a.property)
 exact⟨x,g x (fun t ht=>hx ⟨t,ht⟩)⟩
theorem General.avoid(U:Submodule K W)(hu:U≠ ⊤):
  General K (fun x=>x∉U):=
 ⟨{U},Set.finite_singleton _,by simpa,fun x hx=>hx _ rfl⟩
section
variable{R M:Type*} [CommRing R][IsNoetherianRing R][Algebra K R]
  [AddCommGroup M][Module R M][Module.Finite R M]
theorem ugq(ρ:W →ₗ[K] R)(h:∀m:M,(∀b,ρ b•m=0)→m=0):
  General K (fun b=> ∀m:M,ρ b•m=0→m=0):=by
 let T:=associatedPrimes R M
 have:Finite T:=(associatedPrimes.finite R M).to_subtype
 let bad:T→ Submodule K W:=fun P=>(P.val.restrictScalars K).comap ρ
 refine⟨Set.range bad,Set.finite_range _,?_,?_⟩
 · rintro _ ⟨P,rfl⟩ hp
   obtain⟨prime,x,hx⟩:=isAssociatedPrime_iff.mp P.property
   have hx0:x=0:=by
    apply h
    intro b
    have h1:ρ b∈P.val:=show b∈bad P by simp[hp]
    simpa[hx,Submodule.mem_colon_singleton] using h1
   exact prime.ne_top (by simp[hx,hx0])
 · intro b hb m hm
   by_contra hne
   have h1:ρ b∈ ⋃ P∈associatedPrimes R M,(P:Set R):=by
    rw[biUnion_associatedPrimes_eq_zero_divisors]
    exact⟨m,hne,hm⟩
   obtain⟨P,hP,h'⟩:=Set.mem_iUnion₂.mp h1
   exact hb _ ⟨⟨P,hP⟩,rfl⟩ h'
theorem ugt(ρ:W →ₗ[K] R)(S:Submodule R M)
  (h:∀m:M,(∀b,ρ b•m∈S)→m∈S):
  General K (fun b=> ∀m:M,ρ b•m∈S→m∈S):=by
 have ht:∀m:M ⧸ S,(∀b,ρ b•m=0)→m=0:=by
  intro m hm
  obtain⟨f,rfl⟩:=S.mkQ_surjective m
  simp only[Submodule.mkQ_apply,←Submodule.Quotient.mk_smul,
   Submodule.Quotient.mk_eq_zero] at hm ⊢
  exact h f hm
 apply(ugq ρ ht).imp
 intro b reg m hm
 have h0:=reg (Submodule.Quotient.mk m)
 simpa only[Submodule.Quotient.mk_eq_zero] using
  h0 (by rw[←Submodule.Quotient.mk_smul,Submodule.Quotient.mk_eq_zero];exact hm)
theorem ugs{K R W M:Type*} [Field K]
  [CommRing R][IsNoetherianRing R][Algebra K R]
  [AddCommGroup W][Module K W][AddCommGroup M][Module R M][IsNoetherian R M]
  (ρ:W →ₗ[K] R)(T S:Submodule R M)
  (h:∀m∈T,(∀b,ρ b•m∈S)→m∈S):
  General K (fun b:W=> ∀m∈T,ρ b•m∈S→m∈S):=by
 let U:=S.submoduleOf T
 have ht:∀m:T,(∀b,ρ b•m∈U)→m∈U:=fun m=>h m.val m.property
 exact(ugt ρ U ht).imp (fun _ reg m hm=>reg ⟨m,hm⟩)
set_option backward.isDefEq.respectTransparency false in
theorem Family.ugn(S:Family V B) [∀i,Module.Finite K (V i)][Module.Finite K B](i:ι):
  General K (fun b:V i=> ∃n:ℕ, ∀d:G ι,n≤d i→ ∀x∈ag9 V B d,
   b.val*x∈S.sub (d+dVs i)→x∈S.sub d):=by
 have:=ucV V
 have:=ucT V B
 have:=isNoetherian_of_fg_of_noetherian (ucS V B) (Submodule.FG.of_finite)
 obtain⟨n,hc⟩:=S.saturation i
 let T:=high V B i (n+1)
 have ht:∀m∈T,(∀b,lin V i b•m∈S.lift)→m∈S.lift:=by
  intro f hf h d
  by_cases hd:d i<n+1
  · have hz:f.val.coeff d∈udm K L i (n+1) d:=hf d
    simp[udm,hd] at hz
    rw[hz]
    exact Submodule.zero_mem _
  apply hc d (by omega) _ (uc7 f d)
  intro b hb
  have H:(lin V i ⟨b,hb⟩•f).val.coeff (dVs i+d)∈S.sub (dVs i+d):=
   h ⟨b,hb⟩ (dVs i+d)
  rw[ucP,mul_comm,add_comm] at H
  exact H
 apply(ugs (M:=↥(ucS V B)) (lin V i) T S.lift ht).imp
 intro b reg
 refine⟨n+1,?_⟩
 intro d hd x hx hbx
 let f:ucS V B:=⟨single d x,art hx⟩
 have hf:f∈T:=by
  apply udc (U:=udm K L i (n+1))
  simp[udm,not_lt_of_ge hd]
 have h0:lin V i b•f∈S.lift:=by
  change ∀u,(single (dVs i) b.val*single d x:RingM ι L).coeff u∈S.sub u
  rw[single_mul_single]
  apply udc
  rwa[add_comm]
 have h1:=reg f hf h0
 have h2:(single d x:RingM ι L).coeff d∈S.sub d:=h1 d
 rwa[coeff_single,Finsupp.single_eq_same] at h2
end
end
section
variable{I J H:Ideal L}{x y b:L}{i j m n:ℕ}
/- AtlasPencil71 -/
section
def a6w(A B:Submodule K L)(t:Bool):=if t then B else A
def pair(i j:ℕ)(t:Bool):=if t then j else i
def cell(A B:Submodule K L)(i j:ℕ):=A^i*B^j
instance (A B:Submodule K L) [hA:Module.Finite K A] [hB:Module.Finite K B] (t:Bool):
  Module.Finite K (a6w A B t):=by cases t;exact hA;exact hB
instance (A B:Submodule K L) [hA:Module.Finite K A] [hB:Module.Finite K B] (i j:ℕ):
  Module.Finite K (cell A B i j):=by
 exact Module.Finite.iff_fg.mpr (((Module.Finite.iff_fg.mp hA).pow i).mul
  ((Module.Finite.iff_fg.mp hB).pow j))
theorem ugB(A B:Submodule K L)(d:G Bool):
  d4m (a6w A B) d=cell A B (d false) (d true):=by
 simp[d4m,a6w,cell,mul_comm]
theorem uf9(ha:1∈A)(h:i≤n):cell A B i j≤cell A B n j:=by
 apply Submodule.mul_le.mpr
 exact fun _ hx _ hy=>Submodule.mul_mem_mul (ifG ha h hx) hy
theorem ugd(hx:x∈A^n)(hy:y∈cell A B i j):
  x*y∈cell A B (n+i) j:=by
 rw[cell,pow_add,mul_assoc]
 exact Submodule.mul_mem_mul hx hy
theorem uge(hx:x∈B)(hy:y∈cell A B i j):
  x*y∈cell A B i (j+1):=by
 rw[cell,pow_succ,←mul_assoc,mul_comm x]
 exact Submodule.mul_mem_mul hy hx
theorem ugH(A B:Submodule K L)(d:G Bool):
  ag9 (a6w A B) A d=cell A B (d false+1) (d true):=by
 rw[ag9,ugB,cell,cell,pow_succ,mul_right_comm]
def hull(B:Submodule K L):=Ideal.span (B:Set L)
theorem ugv(A B:Submodule K L):hull (A*B)=hull A*hull B:=by
 apply le_antisymm
 · apply Ideal.span_le.mpr
   change A*B≤(hull A*hull B).restrictScalars K
   exact Submodule.mul_le.mpr fun _ hx _ hy=>
    Ideal.mul_mem_mul (Ideal.subset_span hx) (Ideal.subset_span hy)
 · rw[hull,hull,Ideal.span_mul_span]
   apply Ideal.span_le.mpr
   rintro _ ⟨x,hx,y,hy,rfl⟩
   exact Ideal.subset_span (Submodule.mul_mem_mul hx hy:x*y∈A*B)
theorem ugu(B:Submodule K L)(j:ℕ):hull (B^j)=hull B^j:=by
 induction j with
 | zero=>
  rw[pow_zero,pow_zero,Ideal.one_eq_top,Ideal.eq_top_iff_one]
  exact Ideal.subset_span (Submodule.one_le.mp (le_refl (1:Submodule K L)))
 | succ j ih=>rw[pow_succ,pow_succ,ugv,ih]
theorem ugb(hx:x∈cell A B i j):x∈hull B^j:=by
 have hs:x∈hull (A^i*B^j):=Ideal.subset_span hx
 rw[ugv,ugu B] at hs
 exact Ideal.mul_le_right hs
theorem ifa.elem(ha:ifa A)(x:L):∃i:ℕ,x∈A^i:=by
 obtain⟨i,hi⟩:=ha (Submodule.span K {x}) (Module.Finite.iff_fg.mpr ⟨{x},by simp⟩)
 exact⟨i,hi (Submodule.subset_span rfl)⟩
theorem uf8(ha:ifa A)(hu:1∈A)(hx:x∈hull B^j):
  ∃i:ℕ,x∈cell A B i j:=by
 rw[←ugu] at hx
 induction hx using Submodule.span_induction with
 | mem x hx=>exact⟨0,by rw[cell,pow_zero,one_mul];exact hx⟩
 | zero=>exact⟨0,Submodule.zero_mem _⟩
 | add x y _ _ h g=>
  obtain⟨i,hi⟩:=h
  obtain⟨k,hk⟩:=g
  exact⟨max i k,Submodule.add_mem _ (uf9 hu (le_max_left _ _) hi)
   (uf9 hu (le_max_right _ _) hk)⟩
 | smul a x _ h=>
  obtain⟨i,hi⟩:=h
  obtain⟨k,hk⟩:=ha.elem a
  exact⟨k+i,ugd hk hi⟩
end
/- AtlasSuperficial71 -/
section
def NZ(I:Ideal L)(b:L):= ∀x,b*x∈I→x∈I
theorem NZ.colon(hb:NZ I b):I.colon {b}=I:=by
 refine le_antisymm (fun x hx=>hb x ?_) Ideal.le_colon
 rw[mul_comm]
 exact Submodule.mem_colon_singleton.mp hx
theorem NZ.pow(hb:NZ I b)(n:ℕ):NZ I (b^n):=by
 induction n with
 | zero=>intro x hx;simpa using hx
 | succ n ih=>
  intro x hx
  rw[pow_succ',mul_assoc] at hx
  exact ih _ (hb _ hx)
theorem ugo[IsNoetherianRing L](h:∃b∈B,NZ I b):
  General K (fun b:B=>NZ I b.val):=by
 obtain⟨x,hx,h⟩:=h
 exact ugt B.subtype I (fun m hm=>h _ (hm ⟨x,hx⟩))
def uf7(A B:Submodule K L)(I:Ideal L):Family (a6w A B) 1 where
 sub:=fun d=>ag9 (a6w A B) 1 d⊓(I⊔hull B^(d true+1)).restrictScalars K
 le:=fun _=>inf_le_left
 mul:=by
  intro d e x y hx hy
  refine⟨uc8 hx hy.1,?_⟩
  have hh:y∈I⊔hull B^(e true+1):=hy.2
  obtain⟨u,hu,v,hv,rfl⟩:=Submodule.mem_sup.mp hh
  rw[mul_add]
  apply Submodule.add_mem_sup (Ideal.mul_mem_left I x hu)
  rw[ugB] at hx
  rw[Pi.add_apply,add_assoc,pow_add]
  exact Ideal.mul_mem_mul (ugb hx) hv
def kDh(A B:Submodule K L)(I:Ideal L):Family (a6w A B) A where
 sub:=fun d=>ag9 (a6w A B) A d⊓(I.restrictScalars K⊔d4m (a6w A B) d)
 le:=fun _=>inf_le_left
 mul:=by
  intro d e x y hx hy
  refine⟨uc8 hx hy.1,?_⟩
  obtain⟨u,hu,v,hv,rfl⟩:=Submodule.mem_sup.mp hy.2
  rw[mul_add]
  exact Submodule.add_mem_sup (Ideal.mul_mem_left I x hu) (ucw hx hv)
def uf5(I H:Ideal L)(b:L):=
 ∃n:ℕ, ∀j≥n, ∀x∈H^j,b*x∈I⊔H^(j+2)→x∈I⊔H^(j+1)
def uf6(A B:Submodule K L)(I:Ideal L)(b:L):=
 ∃n:ℕ, ∀j≥n, ∀i:ℕ, ∀x∈cell A B (i+1) j,
  b*x∈I.restrictScalars K⊔cell A B i (j+1)→x∈I.restrictScalars K⊔cell A B i j
theorem pair_succ(i j:ℕ):pair i j+dVs true=pair i (j+1):=by
 funext t;cases t<;>simp[pair,dVs]
variable[Module.Finite K A][Module.Finite K B]
theorem ugp(I:Ideal L)(ha:ifa A)(hu:1∈A):
  General K (fun b:B=>uf5 I (hull B) b.val):=by
 have:=(amg.one (K:=K) (L:=L)).2
 apply((uf7 A B I).ugn true).imp
 rintro b ⟨n,hn⟩
 refine⟨n,?_⟩
 intro j hj x hx hb
 obtain⟨i,hi⟩:=uf8 ha hu hx
 have hm:x∈ag9 (a6w A B) 1 (pair i j):=by
  rw[ag9,mul_one,ugB];exact hi
 have hc:b.val*x∈(uf7 A B I).sub (pair i j+dVs true):=by
  rw[pair_succ]
  constructor
  · rw[ag9,mul_one,ugB]
    exact uge (A:=A) (B:=B) (i:=i) (j:=j) b.property hi
  · change b.val*x∈I⊔hull B^(j+1+1)
    exact hb
 exact(hn (pair i j) hj x hm hc).2
theorem ugr(I:Ideal L)(A B:Submodule K L)
  [Module.Finite K A][Module.Finite K B]:
  General K (fun b:B=>uf6 A B I b.val):=by
 apply((kDh A B I).ugn true).imp
 rintro b ⟨n,hn⟩
 refine⟨n,?_⟩
 intro j hj i x hx hb
 have hm:x∈ag9 (a6w A B) A (pair i j):=by rw[ugH];exact hx
 have hc:b.val*x∈(kDh A B I).sub (pair i j+dVs true):=by
  rw[pair_succ]
  constructor
  · rw[ugH]
    exact uge (A:=A) (B:=B) (i:=i+1) (j:=j) b.property hx
  · rw[ugB]
    exact hb
 have hh:=(hn (pair i j) hj x hm hc).2
 rw[ugB] at hh
 exact hh
end
/- AtlasAdic71 -/
section
theorem NZ.azo[IsNoetherianRing L](hb:NZ I b)(H:Ideal L):
  ∃c:ℕ, ∀m≥c, ∀x,b*x∈I⊔H^m→x∈I⊔H^(m-c):=by
 let J:=I⊔Ideal.span {b}
 obtain⟨c,hc⟩:=Ideal.exists_pow_inf_eq_pow_smul H J
 refine⟨c,?_⟩
 intro m hm x hx
 obtain⟨u,hu,v,hv,he⟩:=Submodule.mem_sup.mp hx
 have h₁:v∈J:=by
  rw[show v=b*x-u by rw[←he,add_sub_cancel_left]]
  exact J.sub_mem (Ideal.mem_sup_right (Ideal.mem_span_singleton'.mpr ⟨x,mul_comm _ _⟩))
   (Ideal.mem_sup_left hu)
 have h₂:v∈H^m⊓J:=⟨hv,h₁⟩
 have hc':=hc m hm
 simp only[Ideal.smul_eq_mul,Ideal.mul_top] at hc'
 rw[hc'] at h₂
 have h₃:v∈H^(m-c)*J:=by
  apply(Ideal.mul_le (I:=H^(m-c)) (J:=H^c⊓J)).mpr
   (fun a ha y hy=>Ideal.mul_mem_mul ha hy.2)
  exact h₂
 rw[show J=I⊔Ideal.span {b} from rfl,Ideal.mul_sup] at h₃
 obtain⟨w,hw,t,ht,rfl⟩:=Submodule.mem_sup.mp h₃
 obtain⟨y,hy,rfl⟩:=Ideal.mem_mul_span_singleton.mp ht
 have h₄:b*(x-y)∈I:=by
  rw[mul_sub,←he,←add_assoc,mul_comm y b,add_sub_cancel_right]
  exact I.add_mem hu (Ideal.mul_le_right hw)
 simpa only[sub_add_cancel] using Submodule.add_mem_sup (hb _ h₄) hy
theorem NZ.ugw[IsNoetherianRing L](hb:NZ I b)(h:uf5 I H b):
  ∃n:ℕ, ∀j≥n, ∀x,b*x∈I⊔H^(j+1)→x∈I⊔H^j:=by
 obtain⟨c,hc⟩:=hb.azo H
 obtain⟨n,hn⟩:=h
 refine⟨n+c,?_⟩
 intro j hj x hx
 have h₀:=hc (j+1) (by omega) x hx
 suffices ∀k,n≤k→k≤j→x∈I⊔H^k→x∈I⊔H^j from
  this n le_rfl (by omega) ((sup_le_sup_left (Ideal.pow_le_pow_right (by omega:n≤j+1-c)) I) h₀)
 intro k hk hkj
 induction hkj using Nat.decreasingInduction with
 | self=>exact id
 | of_succ k hkj ih=>
  intro hh
  apply ih (by omega)
  obtain⟨u,hu,v,hv,rfl⟩:=Submodule.mem_sup.mp hh
  have h₁:b*v∈I⊔H^(k+2):=by
   rw[mul_add] at hx
   rw[show b*v=(b*u+b*v)-b*u by rw[add_sub_cancel_left]]
   exact Submodule.sub_mem _ ((sup_le_sup_left (Ideal.pow_le_pow_right (by omega:k+2≤j+1)) I) hx)
    (Ideal.mem_sup_left (I.mul_mem_left _ hu))
  exact Submodule.add_mem _ (Ideal.mem_sup_left hu) (hn k hk v hv h₁)
def Filtered(A B:Submodule K L)(I:Ideal L)(b:L):=
 ∃n:ℕ, ∀j≥n, ∀i:ℕ, ∀x,b*x∈I.restrictScalars K⊔cell A B i (j+1) →
  x∈I.restrictScalars K⊔cell A B i j
theorem NZ.filtered[IsNoetherianRing L](ha:ifa A)(hu:1∈A)
  (hb:NZ I b)(h:uf5 I (hull B) b)(ht:uf6 A B I b):Filtered A B I b:=by
 obtain⟨n,hn⟩:=hb.ugw h
 obtain⟨r,hr⟩:=ht
 refine⟨max n r,?_⟩
 intro j hj i x hx
 have h₀:b*x∈I⊔hull B^(j+1):=by
  obtain⟨u,hu,v,hv,he⟩:=Submodule.mem_sup.mp hx
  exact Submodule.mem_sup.mpr ⟨u,hu,v,ugb hv,he⟩
 obtain⟨u,hui,v,hv,rfl⟩:=Submodule.mem_sup.mp (hn j (by omega) x h₀)
 obtain⟨k,hk⟩:=uf8 ha hu hv
 have hh:u+v∈I.restrictScalars K⊔cell A B (max i k) j:=
  Submodule.add_mem_sup hui (uf9 hu (le_max_right _ _) hk)
 generalize he:max i k=m at hh
 have hle:i≤ m:=by omega
 clear he hk hv
 induction m,hle using Nat.le_induction with
 | base=>exact hh
 | succ k hk ih=>
  apply ih
  obtain⟨z,hz,w,hw,he⟩:=Submodule.mem_sup.mp hh
  rw[←he] at hx ⊢
  rw[mul_add] at hx
  have ht':b*w∈I.restrictScalars K⊔cell A B k (j+1):=by
   rw[show b*w=(b*z+b*w)-b*z by rw[add_sub_cancel_left]]
   exact Submodule.sub_mem _ ((sup_le_sup_left (uf9 hu hk) (I.restrictScalars K)) hx)
    (Submodule.mem_sup_left (I.mul_mem_left _ hz))
  exact Submodule.add_mem _ (Submodule.mem_sup_left hz) (hr j (by omega) k w hw ht')
theorem fyU[IsNoetherianRing L](ha:ifa A)(hA:amg A)
  [Module.Finite K B](h:∃b∈B,NZ I b):
  General K (fun b:B=>NZ I b.val∧Filtered A B I b.val):=by
 have:=hA.2
 apply((ugo h).and ((ugp (B:=B) I ha hA.1).and (ugr I A B))).imp
 exact fun _ hh=>⟨hh.1,hh.1.filtered ha hA.1 hh.2.1 hh.2.2⟩
end
/- AtlasResidualRank71 -/
section
theorem col_inj[Module.Finite K A][Module.Finite K B]
  (hb:NZ I b)(h:∀x∈A,b*x∈B):
  col I A≤col I B:=by
 let C:=B⊓I.restrictScalars K
 let f:=LinearMap.mulLeft K b
 have he:A⊓C.comap f=A⊓I.restrictScalars K:=by
  ext x
  exact⟨fun hh=>⟨hh.1,hb x hh.2.2⟩,fun hh=>⟨hh.1,h _ hh.1,I.mul_mem_left _ hh.2⟩⟩
 have h0:=uco A _ C f he
 have h1:C⊔A.map f≤B:=sup_le inf_le_left (by rintro _ ⟨x,hx,rfl⟩;exact h _ hx)
 have h2:=Submodule.finrank_mono h1
 rw[ucz,ucz]
 unfold C at *
 omega
theorem ugf[Module.Finite K A][Module.Finite K B](hb:NZ I b)
  (h:∀x∈A,b*x∈B)(hn:∀x,b*x∈I.restrictScalars K⊔B →
   x∈I.restrictScalars K⊔A):
  col (I⊔Ideal.span {b}) B=col I B-col I A:=by
 let C:=B⊓I.restrictScalars K
 let f:=LinearMap.mulLeft K b
 have he:A⊓C.comap f=A⊓I.restrictScalars K:=by
  ext x
  exact⟨fun hh=>⟨hh.1,hb x hh.2.2⟩,fun hh=>⟨hh.1,h _ hh.1,I.mul_mem_left _ hh.2⟩⟩
 have hq:B⊓(I⊔Ideal.span {b}).restrictScalars K=C⊔A.map f:=by
  refine le_antisymm ?_ (sup_le (fun x hx=>⟨hx.1,Ideal.mem_sup_left hx.2⟩) ?_)
  · intro x hx
    have ht:x∈I⊔Ideal.span {b}:=hx.2
    obtain⟨u,hu,v,hv,eq⟩:=Submodule.mem_sup.mp ht
    obtain⟨y,rfl⟩:=Ideal.mem_span_singleton'.mp hv
    rw[mul_comm] at eq
    have hy:b*y∈I.restrictScalars K⊔B:=
     Submodule.mem_sup.mpr ⟨-u,I.neg_mem hu,x,hx.1,by rw[←eq,neg_add_cancel_left]⟩
    obtain⟨w,hw,z,hz,rfl⟩:=Submodule.mem_sup.mp (hn y hy)
    rw[mul_add,←add_assoc] at eq
    refine Submodule.mem_sup.mpr ⟨u+b*w,⟨?_,I.add_mem hu (I.mul_mem_left _ hw)⟩,b*z,⟨z,hz,rfl⟩,eq⟩
    rw[show u+b*w=x-b*z by rw[←eq,add_sub_cancel_right]]
    exact B.sub_mem hx.1 (h _ hz)
  · rintro _ ⟨x,hx,rfl⟩
    exact⟨h _ hx,Ideal.mem_sup_right (Ideal.mem_span_singleton'.mpr ⟨x,mul_comm x b⟩)⟩
 have h0:=uco A _ C f he
 rw[ucz,hq,h0,ucz,ucz]
 unfold C
 omega
def uf4(A B:Submodule K L)(I J:Ideal L):=
 ∃n:ℕ, ∀j≥n, ∀i,col J (cell A B i (j+1)) =
  col I (cell A B i (j+1))-col I (cell A B i j)
theorem Filtered.rank[Module.Finite K A][Module.Finite K B]
  (h:Filtered A B I b)(hb:NZ I b)(hm:b∈B):
  uf4 A B I (I⊔Ideal.span {b}):=by
 obtain⟨n,hn⟩:=h
 exact⟨n,fun j hj i=>ugf hb (fun _ hx=>uge hm hx) (hn j hj i)⟩
end
/- AtlasSaturation71 -/
section
def ugC(J:Ideal L)(b:L):ℕ →o Ideal L where
 toFun:=fun n=>J.colon {b^n}
 monotone':=by
  rintro n m h x hx
  obtain⟨k,rfl⟩:=Nat.exists_eq_add_of_le h
  change x∈J.colon {b^(n+k)}
  rw[pow_add]
  apply Submodule.mem_colon_singleton.mpr
  change x*(b^n*b^k)∈J
  rw[←mul_assoc]
  exact J.mul_mem_right _ (Submodule.mem_colon_singleton.mp hx:x*b^n∈J)
theorem ugD[IsNoetherianRing L](J:Ideal L)(b:L):
  ∃n:ℕ,NZ (J.colon {b^n}) b:=by
 obtain⟨n,hn⟩:=monotone_stabilizes_iff_noetherian.mpr
  (inferInstance:IsNoetherian L L) (ugC J b)
 refine⟨n,?_⟩
 intro x hx
 change x∈ugC J b n
 rw[hn (n+1) (by omega)]
 change x∈J.colon {b^(n+1)}
 apply Submodule.mem_colon_singleton.mpr
 change x*b^(n+1)∈J
 rw[pow_succ',←mul_assoc,mul_comm x]
 exact Submodule.mem_colon_singleton.mp hx
def uf3(A B:Submodule K L)(J I:Ideal L):Prop:=
 ∃n:ℕ, ∀j≥n, ∀i, ∀x∈cell A B i j,x∈I→x∈J
theorem uf3.ugh(h:uf3 A B J I)(hj:J≤I)
  [Module.Finite K A][Module.Finite K B]:
  ∃n:ℕ, ∀j≥n, ∀i,col I (cell A B i j)=col J (cell A B i j):=by
 obtain⟨n,hn⟩:=h
 refine⟨n,?_⟩
 intro j h i
 have he:cell A B i j⊓I.restrictScalars K=cell A B i j⊓J.restrictScalars K:=by
  ext x
  exact⟨fun hx=>⟨hx.1,hn j h i _ hx.1 hx.2⟩,fun hx=>⟨hx.1,hj hx.2⟩⟩
 rw[ucz,ucz,he]
theorem uf3.avoid(h:uf3 A B J I)(ha:ifa A)
  (hJ:J≤H)(hp:H.IsPrime)(hb:b∈B)(hn:b∉H):I≤H:=by
 obtain⟨n,hr⟩:=h
 intro x hx
 obtain⟨i,hi⟩:=ha.elem x
 have h₀:=hJ (hr n le_rfl i _ (Submodule.mul_mem_mul hi (B.pow_mem_pow hb n))
  (I.mul_mem_right _ hx))
 exact(hp.mem_or_mem h₀).resolve_right (fun h=>hn (hp.mem_of_pow_mem n h))
theorem saturation[Infinite K][IsNoetherianRing L](J:Ideal L)(A B:Submodule K L)
  [Module.Finite K A][Module.Finite K B]:
  ∃b∈B, ∃n:ℕ,NZ (J.colon {b^n}) b∧uf3 A B J (J.colon {b^n}):=by
 have:=(amg.one (K:=K) (L:=L)).2
 obtain⟨b,hb,r,hr⟩:=(kernel (a6w A B) 1 J).regular true
 have hb':b∈B:=hb
 obtain⟨n,hn⟩:=ugD J b
 refine⟨b,hb',n,hn,r,?_⟩
 intro j hj i x hx hh
 have hm:x*b^n∈J:=Submodule.mem_colon_singleton.mp hh
 clear hh hn
 induction n generalizing x j with
 | zero=>simpa using hm
 | succ n ih=>
  have hc:b*x∈cell A B i (j+1):=uge hb' hx
  have ht:=ih (j+1) (by omega:r≤j+1) (b*x) hc (by
   rw[pow_succ',←mul_assoc,mul_comm x] at hm
   exact hm)
  have h₁:x∈ag9 (a6w A B) 1 (pair i j):=by
   rw[ag9,mul_one,ugB];exact hx
  have h₂:b*x∈(kernel (a6w A B) 1 J).sub (pair i j+dVs true):=by
   rw[pair_succ]
   refine⟨?_,ht⟩
   rw[ag9,mul_one,ugB];exact hc
  exact(hr (pair i j) hj x h₁ h₂).2
end
end
section
open MvPolynomial abk.Geometry
variable{σ:Type*} [Finite σ]
local notation "R" => MvPolynomial σ K
variable{U:ι→ Submodule K (MvPolynomial σ K)}{I J:Ideal (MvPolynomial σ K)}
variable{D E:Submodule K (MvPolynomial σ K)}{l r:List (Submodule K (MvPolynomial σ K))}
variable{n:ℕ}
variable[Infinite K]{g:MvPolynomial σ K}
/- AtlasRegularCut71 -/
section
theorem NZ.hJV(hg:NZ I g)(hi:I≤J)(h:g∈J)(hp:J≠ ⊤):dim J<dim I:=by
 let A:=standard σ K
 let P:=I⊔Ideal.span {g}
 have hj:P≤J:=sup_le hi (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr h))
 have hd:=ptc (show I≤P from le_sup_left)
 suffices dim P<dim I from (ptc hj).trans_lt this
 by_contra! hh
 have hD:amg A:=ptD σ K
 have hs:=rS1 (hEW.replicate hD (dim P)) (I:=I) (by simpa using hh) g
 rw[hg.colon] at hs
 have h₀:symbol P (List.replicate (dim P) A)≤0:=by unfold P at *;omega
 have hu:=pta (ne_top_of_le_ne_top hp hj) hD (ptC σ K)
 unfold deg mixed at hu
 exact(not_le_of_gt hu) (by exact_mod_cast h₀)
theorem NZ.aFO(hg:NZ I g)(hd:dim I≤n+1):dim (I⊔Ideal.span {g})≤n:=by
 by_cases he:I⊔Ideal.span {g}= ⊤
 · rw[he];simp[dim]
 · have h:=hg.hJV le_sup_left (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)) he
   omega
theorem NZ.ud7(hl:hEW l)(hd:dim I≤l.length+1)
  (hD:amg D)(hn:NZ I g)(hg:g∈D):
  symbol (I⊔Ideal.span {g}) l≤ symbol I (D::l):=by
 have hv:=sso (hl.cons hD)
 have he:∀A∈D::l, ∃i,canon (D::l) i=A:=fun _ h=>ssn h
 have hf:∀A∈l, ∃i,canon (D::l) i=A:=fun A h=>he A (by simp[h])
 let J:=I⊔Ideal.span {g}
 have hj:I≤J:=le_sup_left
 have h₀:=udE hv hf hD hj (Ideal.mem_sup_right (Ideal.mem_span_singleton_self g)) hg
 have hh:dim J≤l.length:=hn.aFO hd
 have h₁:=udx hv hf hh hD
 have h₂:=sxv hv he (I:=I) hd
 obtain⟨d,ha,hb,hc⟩:=(h₀.both (h₁.both h₂)).use
 rw[hn.colon,hb] at ha
 rw[udP] at hc
 rw[←hc]
 exact le_sub_iff_add_le.mpr ha
theorem NZ.keA(hn:NZ I g)(hl:hEW l)(hd:dim I≤l.length+1)
  (hD:amg D)(hg:g∈D):mixed (I⊔Ideal.span {g}) l≤mixed I (D::l):=by
 simp only[mixed]
 exact_mod_cast hn.ud7 hl hd hD hg
theorem NZ.r5s(hn:NZ I g)(T:hJd σ K)(hg:g∈T.center)
  (hi:dim I≤n)(ht:n≤dim T.center):T.mass n I=0:=
 T.away (fun he=>not_le_of_gt (hn.hJV he hg T.prime.ne_top) (hi.trans ht))
end
/- AtlasOrbit71 -/
section
structure hJe(A B:Submodule K R) (I J:Ideal R) (n:ℕ) (S:List (Ideal R)):Prop where
 dim_le:dim J≤n
 free:∃z∈B,NZ J z
 mono:I≤J
 rank:uf4 A B I J
 has:∀P∈S,P.IsPrime∧I≤P∧hull B≤P∧dim P=n
 ptj:∀l:List (Submodule K R),hEW l→l.length=n →
  ∀D:Submodule K R,amg D→B≤D →
  (S.map (fun P=>mixed P l)).sum+mixed J l≤mixed I (D::l)
 kdA:∀(T:hJd σ K) (t:ℕ),(∀b∈B,T.order b t) →
  t*T.mass (n+1) I≤(S.map (T.mass n)).sum+T.mass n J
theorem dRM(hD:amg D)(ha:ifa D)[Module.Finite K E]
  (hd:dim I≤n+1)(hf:∃z∈E,NZ I z):
  ∃J S,hJe D E I J n S:=by
 have:=hD.2
 obtain⟨⟨b,hb⟩,hn,ht⟩:=(fyU ha hD hf).choose
 let P:=I⊔Ideal.span {b}
 have hp:dim P≤n:=hn.aFO hd
 obtain⟨z,hz,m,hnz,hq⟩:=saturation P D E
 let J:=P.colon {z^m}
 have hpj:P≤J:=Ideal.le_colon
 have hj:=(ptc hpj).trans hp
 let Q:=P⊔Ideal.span {z^m}
 have hpq:P≤Q:=le_sup_left
 obtain⟨S,hS⟩:=khy Q ((ptc hpq).trans hp)
 refine⟨J,S,hj,⟨z,hz,hnz⟩,le_trans le_sup_left hpj,?_,?_,?_,?_⟩
 · obtain⟨u,hu⟩:=ht.rank hn hb
   obtain⟨v,hv⟩:=hq.ugh hpj
   refine⟨u+v,fun j h i=> ?_⟩
   rw[hv (j+1) (by omega),hu j (by omega)]
 · intro L hL
   obtain⟨prime,hle,he⟩:=hS.has L hL
   have hl:=hpq.trans hle
   refine⟨prime,le_trans le_sup_left hl,Ideal.span_le.mpr ?_,he⟩
   intro x hx
   by_contra h
   have h₁:=hq.avoid ha hl prime hx h
   have h₂:z^m∈L:=hle (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
   have h₃:=(hnz.pow m).hJV h₁ h₂ prime.ne_top
   exact(not_lt.mpr (hj.trans he.ge)) h₃
 · intro l hl he A hA hle
   rw[keB,mixed,mixed,←Int.cast_add]
   apply Int.cast_le.mpr
   exact(add_le_add_left (hS.budget l hl he) _).trans
    ((rS1 hl (I:=P) (by omega) (z^m)).trans
     (hn.ud7 hl (by omega) hA (hle hb)))
 · intro T t ho
   exact(T.kcM (ho b hb) hd hp).trans
    ((T.ud5 (z^m) hp).trans (add_le_add_left (hS.kdA T) _))
theorem hJe.ugm{S:List (Ideal R)}(h:hJe D E I J n S)
  (T:hJd σ K)(he:hull E≤T.center)(ht:n≤dim T.center):
  T.mass n J=0:=by
 obtain⟨b,hb,hn⟩:=h.free
 exact hn.r5s T (he (Ideal.subset_span hb)) h.dim_le ht
end
end
/- AtlasMotion71 -/
section
variable{I J H:Ideal L}{x y b:L}{i j m n:ℕ}
def a9o(A B:Submodule K L)(I:Ideal L):Table:=fun i j=>col I (cell A B i j)
def aeH(A B:Submodule K L)(I:Ideal L)(n:ℕ)(d:ℕ→ℕ):Prop:=
 ∀u v:ℕ,u+v=n→ ∃k:ℕ, ∀i j,k≤ i→k≤j→delta u v (a9o A B I) i j=d v
variable{d:ℕ→ℕ}
theorem aeH.step(h:aeH A B I (n+1) d)(s:uf4 A B I J):
  aeH A B J n (fun i=>d (i+1)):=by
 intro u v he
 obtain⟨k,hk⟩:=h u (v+1) (by omega)
 obtain⟨r,hr⟩:=s
 have hm:∀i j,0≤ i→ r≤j→ baw.col (a9o A B I) i j=a9o A B J (i+0) (j+1):=
  fun i j _ h=>(hr j h i).symm
 refine⟨k+r+1,?_⟩
 intro i j hi hj
 obtain⟨t,rfl⟩:=Nat.exists_eq_add_of_le (show 1≤j by omega)
 rw[Nat.add_comm 1 t]
 exact(ufv hm u v i t (Nat.zero_le _) (by omega)).symm.trans (hk i t (by omega) (by omega))
theorem uf2{f:ℕ→ℤ}{c:ℤ}(h:Coeff f n c)(a:ℕ):
  Coeff (fun m=>f (m+a)) n c:=by
 obtain⟨k,hk⟩:=h
 have hh (r m:ℕ):diff^[r] (fun m=>f (m+a)) m=diff^[r] f (m+a):=by
  induction r generalizing m with
  | zero=>rfl
  | succ r ih=>
   rw[Function.iterate_succ_apply',Function.iterate_succ_apply',diff,diff,
    ih,ih,show m+1+a=m+a+1 by omega]
 exact⟨k,fun m hm=>(hh n m).trans (hk _ (by omega))⟩
theorem aeH.pure(h:aeH A B I n d):
  ∃j:ℕ,Coeff (fun m=>col I (cell A B m j)) n (d 0):=by
 obtain⟨k,hk⟩:=h n 0 rfl
 have hh (r m:ℕ):diff^[r] (fun m=>col I (cell A B m k)) m =
   delta r 0 (a9o A B I) m k:=by
  induction r generalizing m with
  | zero=>rfl
  | succ r ih=>
   rw[Function.iterate_succ_apply',diff,tTW,row,ih,ih]
 exact⟨k,k,fun m hm=>(hh n m).trans (hk _ _ hm le_rfl)⟩
theorem aeH.ahu(h:aeH A B I n d)
  (hA:amg A)(ha:ifa A)[Module.Finite K B](hf:∃z∈B,NZ I z)
  {r:ℤ}(hc:Coeff (fun m=>col I (A^m)) n r):r=d 0:=by
 obtain⟨j,hj⟩:=h.pure
 obtain⟨z,hz,hn⟩:=hf
 have:=hA.2
 refine le_antisymm (hc.compare hj ⟨0,?_⟩) ?_
 · intro m _
   have:=(hA.pow m).2
   exact col_inj (hn.pow j) (fun x hx=>by rw[mul_comm];exact Submodule.mul_mem_mul hx (B.pow_mem_pow hz j))
 · obtain⟨a,ha'⟩:=ha (B^j) (Module.Finite.iff_fg.mpr ((Submodule.FG.of_finite (N:=B)).pow _))
   refine hj.compare (uf2 hc a) ⟨0,?_⟩
   intro m _
   have:=(hA.pow (m+a)).2
   have ht:cell A B m j≤A^(m+a):=by
    rw[pow_add]
    exact Submodule.mul_le.mpr fun _ hx _ hy=>Submodule.mul_mem_mul hx (ha' hy)
   unfold col
   exact_mod_cast Submodule.finrank_mono
    (Submodule.map_mono (f:=(Ideal.Quotient.mkₐ K I).toLinearMap) ht)
open MvPolynomial abk.Geometry
variable{σ:Type*} [Finite σ]
local notation "R" => MvPolynomial σ K
variable{U:ι→ Submodule K (MvPolynomial σ K)}{I J:Ideal (MvPolynomial σ K)}
variable{D E:Submodule K (MvPolynomial σ K)}{l r:List (Submodule K (MvPolynomial σ K))}
variable{n:ℕ}
variable[Infinite K]{g:MvPolynomial σ K}
theorem aeH.identity(h:aeH D E I n d)
  (hD:amg D)(ha:ifa D)[Module.Finite K E](hf:∃z∈E,NZ I z)
  (hd:dim I≤n)(hp:0<d 0):dim I=n∧deg I D=d 0:=by
 have hc:=ifH I hD ha hd
 have he:=h.ahu hD ha hf hc
 rw[he] at hc
 have hi:I≠ ⊤ := by
  rintro rfl
  have he':Coeff (fun m=>col (⊤ : Ideal R) (D^m)) n 0:=by
   have h0 (m:ℕ):col (⊤ : Ideal R) (D^m)=0:=by
    have:=(hD.pow m).2
    rw[ucz,Submodule.restrictScalars_top,inf_top_eq,sub_self]
   have hh (r m:ℕ):diff^[r] (fun m=>col (⊤ : Ideal R) (D^m)) m=0:=by
    induction r generalizing m with
    | zero=>exact h0 m
    | succ r ih=>rw[Function.iterate_succ_apply',diff,ih,ih,sub_self]
   exact⟨0,fun m _=>hh n m⟩
  have:=hc.unique he'
  omega
 exact ufI hi hD ha hp hc
end
end
/- AtlasInitial71 -/
section
open Module MvPolynomial abk.Geometry
open scoped Classical
universe uK
variable{σ K L:Type uK} [Field K][Field L][Algebra K L]
local notation "R" => MvPolynomial σ K
variable{A B:Submodule K (MvPolynomial σ K)}{φ:MvPolynomial σ K →ₐ[K] L}{c:L}{n:ℕ}
theorem swQ(A B:Submodule K R)(φ:R →ₐ[K] L)(a b:L):
  aDU φ A a*aDU φ B b=aDU φ (A*B) (a*b):=by
 apply le_antisymm
 · apply Submodule.mul_le.mpr
   rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩ _ ⟨_,⟨y,hy,rfl⟩,rfl⟩
   change a*φ x*(b*φ y)∈_
   rw[mul_mul_mul_comm,←map_mul]
   exact t8o (Submodule.mul_mem_mul hx hy) _
 · rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
   apply Submodule.mul_induction_on (C:=fun x=>a*b*φ x∈aDU φ A a*aDU φ B b) hx
   · intro x hx y hy
     change a*b*φ (x*y)∈_
     rw[map_mul,mul_mul_mul_comm]
     exact Submodule.mul_mem_mul (t8o hx _) (t8o hy _)
   · intro x y hx hy
     rw[map_add,mul_add];exact Submodule.add_mem _ hx hy
theorem ugG(φ:R →ₐ[K] L):aDU φ 1 1=1:=by
 refine le_antisymm ?_ (Submodule.one_le.mpr ?_)
 · rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
   obtain⟨a,rfl⟩:=Submodule.mem_one.mp hx
   change 1*φ (algebraMap K R a)∈_
   rw[one_mul,AlgHom.commutes]
   exact Submodule.mem_one.mpr ⟨_,rfl⟩
 · simpa only[map_one,one_mul] using
    (t8o (φ:=φ) (Submodule.one_le.mp (le_refl (1:Submodule K R))) 1)
theorem swP(φ:R →ₐ[K] L)(A:Submodule K R)(c:L)(m:ℕ):
  (aDU φ A c)^m=aDU φ (A^m) (c^m):=by
 induction m with
 | zero=>simp only[pow_zero,ugG]
 | succ m ih=>rw[pow_succ,ih,swQ,pow_succ,pow_succ]
theorem swO(φ:R →ₐ[K] L)(A:Submodule K R):
  aDU φ A 1=A.map φ.toLinearMap:=by simp[aDU]
theorem ugF(hm:ufi φ)(hc:c≠0)
  (A B:Submodule K R)[Module.Finite K A][Module.Finite K B]:
  H (A.map φ.toLinearMap) (aDU φ B c)=a9o A B ⊥ := by
 funext i j
 have he:baw.cell (A.map φ.toLinearMap) (aDU φ B c) (i,j) =
   aDU φ (cell A B i j) (c^j):=by
  change (A.map φ.toLinearMap)^i*(aDU φ B c)^j=_
  rw[←swO,swP,swP,swQ,one_pow,one_mul,cell]
 rw[H,srS,he,ufV hm.injective _ (pow_ne_zero _ hc),a9o,ucz,
  Submodule.restrictScalars_bot,inf_bot_eq]
 simp
theorem ugE(hm:ufi φ)(hc:c≠0)
  [Module.Finite K A][Module.Finite K B]
  (p:baw.Profile (A.map φ.toLinearMap) (aDU φ B c) n):aeH A B ⊥ n p.d:=by
 intro u v h
 obtain⟨k,hk⟩:=p.degree u v h
 rw[ugF hm hc A B] at hk
 exact⟨k,fun i j hi hj=>hk i j (by omega) (fun _=>hi) (fun _=>hj)⟩
end
section
open AddMonoidAlgebra Module Finset
open scoped Classical
variable{K L ι:Type*} [Field K][CommRing L][Algebra K L][Fintype ι]
variable{V:ι→ Submodule K L}{A B:Submodule K L}
variable{I J H:Ideal L}{x y b:L}{i j m n:ℕ}
/- AtlasPowerCol71 -/
section
theorem ugg[Module.Finite K A][Module.Finite K B]
  (h:∀x∈A,b*x∈B)(hn:∀x,b*x∈I.restrictScalars K⊔B →
   x∈(I.colon {b}).restrictScalars K⊔A):
  col (I⊔Ideal.span {b}) B=col I B-col (I.colon {b}) A:=by
 let C:=B⊓I.restrictScalars K
 let f:=LinearMap.mulLeft K b
 have hiff (x:L):b*x∈I↔x∈I.colon {b}:=by
  rw[mul_comm,Submodule.mem_colon_singleton];rfl
 have he:A⊓C.comap f=A⊓(I.colon {b}).restrictScalars K:=by
  ext x
  exact⟨fun hh=>⟨hh.1,(hiff x).mp hh.2.2⟩,fun hh=>⟨hh.1,h _ hh.1,(hiff x).mpr hh.2⟩⟩
 have hq:B⊓(I⊔Ideal.span {b}).restrictScalars K=C⊔A.map f:=by
  refine le_antisymm ?_ (sup_le (fun x hx=>⟨hx.1,Ideal.mem_sup_left hx.2⟩) ?_)
  · intro x hx
    have ht:x∈I⊔Ideal.span {b}:=hx.2
    obtain⟨u,hu,v,hv,eq⟩:=Submodule.mem_sup.mp ht
    obtain⟨y,rfl⟩:=Ideal.mem_span_singleton'.mp hv
    rw[mul_comm] at eq
    have hy:b*y∈I.restrictScalars K⊔B:=
     Submodule.mem_sup.mpr ⟨-u,I.neg_mem hu,x,hx.1,by rw[←eq,neg_add_cancel_left]⟩
    obtain⟨w,hw,z,hz,rfl⟩:=Submodule.mem_sup.mp (hn y hy)
    rw[mul_add,←add_assoc] at eq
    refine Submodule.mem_sup.mpr ⟨u+b*w,⟨?_,I.add_mem hu ((hiff w).mpr hw)⟩,b*z,⟨z,hz,rfl⟩,eq⟩
    rw[show u+b*w=x-b*z by rw[←eq,add_sub_cancel_right]]
    exact B.sub_mem hx.1 (h _ hz)
  · rintro _ ⟨x,hx,rfl⟩
    exact⟨h _ hx,Ideal.mem_sup_right (Ideal.mem_span_singleton'.mpr ⟨x,mul_comm x b⟩)⟩
 have h0:=uco A _ C f he
 rw[ucz,hq,h0,ucz,ucz]
 unfold C
 omega
theorem ugj[Module.Finite K B](I:Ideal L)(h:A≤B):
  col I A≤col I B:=by
 unfold col
 exact_mod_cast Submodule.finrank_mono
  (Submodule.map_mono (f:=(Ideal.Quotient.mkₐ K I).toLinearMap) h)
theorem ugi[Module.Finite K A](h:I≤J):col J A≤col I A:=by
 rw[ucz,ucz]
 have hp:A⊓I.restrictScalars K≤A⊓J.restrictScalars K:=
  inf_le_inf_left _ (fun _ hx=>h hx)
 have:=Submodule.finrank_mono hp
 omega
theorem ugk[Module.Finite K A](b:L)(h:∀x,b*x∈A→x∈A)(r:ℕ):
  col (Ideal.span {b^r}) A≤(r:ℤ)*col (Ideal.span {b}) A:=by
 induction r with
 | zero=>
  rw[pow_zero,Ideal.span_singleton_one,ucz,Submodule.restrictScalars_top,inf_top_eq]
  simp
 | succ r ih=>
  let I:=Ideal.span {b^(r+1)}
  let D:=A.comap (LinearMap.mulLeft K b)
  have hd:D≤A:=fun x hx=>h x hx
  have:Module.Finite K D:=Submodule.finiteDimensional_of_le hd
  have hl:Ideal.span {b^r}≤I.colon {b}:=by
   apply Ideal.span_le.mpr
   apply Set.singleton_subset_iff.mpr
   apply Submodule.mem_colon_singleton.mpr
   change b^r*b∈I
   rw[←pow_succ]
   exact Ideal.mem_span_singleton_self _
  have hi:I≤Ideal.span {b}:=by
   apply Ideal.span_le.mpr
   exact Set.singleton_subset_iff.mpr (Ideal.mem_span_singleton'.mpr ⟨b^r,(pow_succ _ _).symm⟩)
  have hn:∀x,b*x∈I.restrictScalars K⊔A→x∈(I.colon {b}).restrictScalars K⊔D:=by
   intro x hx
   obtain⟨u,hu,v,hv,eq⟩:=Submodule.mem_sup.mp hx
   obtain⟨y,hy⟩:=Ideal.mem_span_singleton'.mp (hi hu)
   refine Submodule.mem_sup.mpr ⟨y,Submodule.mem_colon_singleton.mpr (hy.symm ▸ hu:y*b∈I),
    x-y,?_,add_sub_cancel _ _⟩
   change b*(x-y)∈A
   rw[mul_sub,mul_comm b y,hy,←eq,add_sub_cancel_left]
   exact hv
  have he:=ugg (b:=b) (I:=I) (B:=A) (A:=D) (fun _ hx=>hx) hn
  rw[sup_eq_right.mpr hi] at he
  have hh:=((ugj (I.colon {b}) hd).trans (ugi hl)).trans ih
  rw[Nat.cast_succ,add_mul,one_mul]
  change col I A≤_
  omega
end
/- AtlasTower71 -/
section
theorem ifa.inc(ha:ifa A)(h:A≤B):ifa B:=by
 intro D hd
 obtain⟨n,hn⟩:=ha D hd
 refine⟨n,hn.trans ?_⟩
 clear hn
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[pow_succ,pow_succ]
  exact Submodule.mul_le.mpr fun _ hx _ hy=>Submodule.mul_mem_mul (ih hx) (h hy)
theorem le_prod(hB:1∈B):A≤A*B:=fun _ hx=>by
 simpa only[mul_one] using Submodule.mul_mem_mul hx hB
theorem ugA(ha:ifa A)(hA:amg A)(hB:amg B):Valid (a6w A B):=by
 refine⟨?_,ha.inc ?_⟩
 · intro t;cases t;exact hA;exact hB
 · rw[product,ugB,cell,pow_one,pow_one]
   exact le_prod hB.1
theorem ugc(A B:Submodule K L)(I:Ideal L)(u v i j:ℕ):
  aIu (List.replicate v B ++ List.replicate u A) (col I) (cell A B i j) =
  delta u v (a9o A B I) i j:=by
 induction v generalizing i j with
 | zero=>
  simp only[List.replicate_zero,List.nil_append]
  induction u generalizing i with
  | zero=>rfl
  | succ u ih=>
   rw[List.replicate_succ,udP,show cell A B i j*A=cell A B (i+1) j
    by rw[cell,cell,pow_succ,mul_right_comm],ih,ih,tTW,row]
 | succ v ih=>
  rw[List.replicate_succ,List.cons_append,udP,
   show cell A B i j*B=cell A B i (j+1) by rw[cell,cell,pow_succ,mul_assoc],ih,ih]
  unfold delta
  rw[Function.iterate_succ_apply' baw.col,commute.iterate_left u]
  rfl
theorem ugl(A B:Submodule K L)(I:Ideal L)(n i j:ℕ):
  aIu (List.replicate n A) (col I) (cell A B i j) =
  diff^[n] (fun m=>col I (cell A B m j)) i:=by
 induction n generalizing i with
 | zero=>rfl
 | succ n ih=>
  rw[List.replicate_succ,udP,show cell A B i j*A=cell A B (i+1) j
   by rw[cell,cell,pow_succ,mul_right_comm],ih,ih,Function.iterate_succ_apply',diff]
open MvPolynomial abk.Geometry
variable{σ:Type*} [Finite σ]
local notation "R" => MvPolynomial σ K
variable{U:ι→ Submodule K (MvPolynomial σ K)}{I J:Ideal (MvPolynomial σ K)}
variable{D E:Submodule K (MvPolynomial σ K)}{l r:List (Submodule K (MvPolynomial σ K))}
variable{n:ℕ}
variable[Infinite K]{g:MvPolynomial σ K}
theorem dQl(ha:ifa D)(hD:amg D)(hE:amg E)
  (hl:∀A∈l,A=D∨A=E)(hd:dim I≤l.length):
  ∃k:ℕ, ∀i j,k≤ i→k≤j→aIu l (col I) (cell D E i j)=symbol I l:=by
 have he:∀A∈l, ∃t,a6w D E t=A:=by
  intro A h
  exact(hl _ h).elim (fun h'=>⟨false,h'.symm⟩) (fun h'=>⟨true,h'.symm⟩)
 obtain⟨k,hk⟩:=c6V.uniform (sxv (ugA ha hD hE) he hd)
 refine⟨k,fun i j hi hj=> ?_⟩
 have hh:=hk (pair i j) (by intro t;cases t;exact hi;exact hj)
 rw[ugB] at hh
 exact hh
theorem sxx(ha:ifa D)(hD:amg D)(hE:amg E)
  {u v:ℕ}(hd:dim I≤u+v):
  ∃k:ℕ, ∀i j,k≤ i→k≤j →
   delta u v (a9o D E I) i j =
   symbol I (List.replicate v E ++ List.replicate u D):=by
 simp_rw [←ugc]
 apply dQl ha hD hE _ (by simp;omega)
 intro A h
 rcases List.mem_append.mp h with hl|hr
 · exact .inr (List.mem_replicate.mp hl).2
 · exact .inl (List.mem_replicate.mp hr).2
end
/- AtlasCapSymbol71 -/
section
def dWq(A B:Submodule K L)(b:L):=
 b∈B∧b≠0∧ ∀i j x,b^j*x∈cell A B i j→x∈A^i
theorem dWq.trim(hs:dWq A B b)(hu:1∈B)(i:ℕ)
  (x:L)(hx:b*x∈A^i):x∈A^i:=by
 apply hs.2.2 i 1 x
 rw[pow_one,cell,pow_one]
 exact le_prod hu hx
theorem dWq.cap(hs:dWq A B b)[IsDomain L](ha:ifa A)(hA:amg A)
  (hB:amg B)(j:ℕ):
  ∃c:ℕ, ∀i,col (⊥ : Ideal L) (cell A B i j)-col ⊥ (A^i) ≤
   (j:ℤ)*col (Ideal.span {b}) (A^(i+c)):=by
 have:=hA.2
 have:=hB.2
 obtain⟨c,hc⟩:=ha _ (hB.pow j).2
 refine⟨c,fun i=> ?_⟩
 have:=(hA.pow i).2
 have:=(hA.pow (i+c)).2
 have hn:NZ ⊥ (b^j):=fun x h=>(mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hs.2.1)
 have ht:∀x∈A^i,b^j*x∈cell A B i j:=by
  intro x hx;rw[mul_comm]
  exact Submodule.mul_mem_mul hx (B.pow_mem_pow hs.1 j)
 have he:=ugf hn ht (by
  simp only[Submodule.restrictScalars_bot,bot_sup_eq]
  exact hs.2.2 i j)
 rw[bot_sup_eq] at he
 rw[←he]
 refine(ugj _ ?_).trans (ugk b (hs.trim hB.1 (i+c)) j)
 rw[pow_add]
 exact Submodule.mul_le.mpr fun _ hx _ hy=>Submodule.mul_mem_mul hx (hc hy)
theorem swN{f:ℕ→ℤ}{r:ℤ}(h:Coeff f n r)(a:ℤ):
  Coeff (fun m=>a*f m) n (a*r):=by
 obtain⟨k,hk⟩:=h
 have he (u m:ℕ):diff^[u] (fun m=>a*f m) m=a*diff^[u] f m:=by
  induction u generalizing m with
  | zero=>rfl
  | succ u ih=>rw[Function.iterate_succ_apply',diff,ih,ih,
    Function.iterate_succ_apply',diff,mul_sub]
 exact⟨k,fun m hm=>(he _ _).trans (congrArg _ (hk _ hm))⟩
theorem uga(A B:Submodule K L)(I:Ideal L)(n k r:ℕ){s:ℤ}
  (h:∀i j,k≤ i→k≤j→aIu (B::List.replicate n A) (col I) (cell A B i j)=s):
  Coeff (fun m=>col I (cell A B m (k+r))-col I (cell A B m k)) n (r*s):=by
 have aux (a u i:ℕ):diff^[u] (fun m=>col I (cell A B m a)-col I (cell A B m k)) i =
   aIu (List.replicate u A) (col I) (cell A B i a) -
   aIu (List.replicate u A) (col I) (cell A B i k):=by
  rw[ugl,ugl]
  induction u generalizing i with
  | zero=>rfl
  | succ u ih=>simp only[Function.iterate_succ_apply',diff,ih];omega
 refine⟨k,?_⟩
 intro i hi
 rw[aux]
 induction r with
 | zero=>simp
 | succ r ih=>
  have hr:=h i (k+r) hi (by omega)
  rw[udP,show cell A B i (k+r)*B=cell A B i (k+r+1)
   by rw[cell,cell,pow_succ,mul_assoc]] at hr
  rw[←add_assoc,Nat.cast_succ,add_mul,one_mul]
  omega
theorem NZ.bot[IsDomain L](h:b≠0):NZ ⊥ b:=
 fun _ hx=>(mul_eq_zero.mp hx).resolve_left h
open MvPolynomial abk.Geometry
variable{σ:Type*} [Finite σ]
local notation "R" => MvPolynomial σ K
variable{U:ι→ Submodule K (MvPolynomial σ K)}{I J:Ideal (MvPolynomial σ K)}
variable{D E:Submodule K (MvPolynomial σ K)}{l r:List (Submodule K (MvPolynomial σ K))}
variable{n:ℕ}
variable[Infinite K]{g:MvPolynomial σ K}
theorem dWq.symbol(hs:dWq D E g)(ha:ifa D)(hD:amg D)(hE:amg E)
  (hd:dim (⊥ : Ideal R)≤n+1):
  symbol ⊥ (E::List.replicate n D)=symbol (Ideal.span {g}) (List.replicate n D):=by
 have hz:=NZ.bot hs.2.1
 have hp:=hz.aFO hd
 rw[bot_sup_eq] at hp
 refine le_antisymm ?_ ?_
 · let s:=baA.symbol (⊥ : Ideal R) (E::List.replicate n D)
   let t:=baA.symbol (Ideal.span {g}) (List.replicate n D)
   obtain⟨k,hk⟩:=dQl (I:=⊥) (l:=E::List.replicate n D) ha hD hE (by
    intro A h;rcases List.mem_cons.mp h with h|h
    · exact .inr h
    · exact .inl (List.mem_replicate.mp h).2) (by simpa using hd)
   have h (r:ℕ):(r:ℤ)*s≤((k+r:ℕ):ℤ)*t:=by
    obtain⟨a,ha'⟩:=hs.cap ha hD hE (k+r)
    have h₀:=uga D E ⊥ n k r hk
    have h₁:=swN (uf2 (ifH _ hD ha hp) a) ((k+r:ℕ):ℤ)
    refine h₀.compare h₁ ⟨0,fun i _=> ?_⟩
    have:=hD.2
    have:=hE.2
    have hi:D^i≤cell D E i k:=le_prod (hE.pow k).1
    exact(sub_le_sub_left (ugj ⊥ hi) _).trans (ha' i)
   suffices s≤t from this
   have hq:=h (((k:ℤ)*t).toNat+1)
   rw[Nat.cast_add k,add_mul (k:ℤ)] at hq
   by_contra! ht
   have h₂:=mul_le_mul_of_nonneg_left (show t+1≤ s by omega)
    (Nat.cast_nonneg (α:=ℤ) (((k:ℤ)*t).toNat+1))
   rw[mul_add,mul_one] at h₂
   omega
 · have hc:=hz.ud7 (hEW.replicate hD n) (by simpa using hd) hE hs.1
   simpa only[bot_sup_eq] using hc
end
end
/- AtlasMonge71 -/
section
open Module MvPolynomial abk.Geometry
open scoped Classical
universe uK
variable{σ K L:Type uK} [Field K][Field L][Algebra K L]
local notation "R" => MvPolynomial σ K
variable{A B:Submodule K (MvPolynomial σ K)}{φ:MvPolynomial σ K →ₐ[K] L}{c:L}{n:ℕ}
variable[Finite σ][Infinite K]
theorem ugz(hm:ufi φ)(ha:ifa A)(hA:amg A)
  (hB:amg B)(hx:∀i,MvPolynomial.X i∈A)(hy:∀i,MvPolynomial.X i∈B)
  {u v:ℕ}(hg:Growth (Rk (A.map φ.toLinearMap)) (u+v))
  (hd:dim (⊥ : Ideal R)≤u+v):
  ∃r:ℕ,Degree (H (A.map φ.toLinearMap) (B.map φ.toLinearMap)) u v r ∧
   mixed (⊥ : Ideal R) (List.replicate v B ++ List.replicate u A)=r:=by
 have h₁:(1:L)∈A.map φ.toLinearMap:=⟨1,hA.1,map_one φ⟩
 have h₂:(1:L)∈B.map φ.toLinearMap:=⟨1,hB.1,map_one φ⟩
 have:=hA.2
 have:=hB.2
 obtain⟨r,_,hr⟩:=ss1 h₁ h₂
  (hm.cover h₁ (fun i=>Submodule.mem_map_of_mem (hx i)))
  (hm.cover h₂ (fun i=>Submodule.mem_map_of_mem (hy i))) u v hg
 refine⟨r,hr,?_⟩
 obtain⟨k,hk⟩:=sxx ha hA hB hd
 obtain⟨t,ht⟩:=hr
 have he:=ugF hm one_ne_zero A B
 rw[swO] at he
 rw[he] at ht
 have h:=(hk (t+k) (t+k) (by omega) (by omega)).symm.trans
  (ht _ _ (by omega) (fun _=>by omega) (fun _=>by omega))
 rw[mixed,h,Int.cast_natCast]
theorem ugy(hm:ufi φ)(hA:amg A)(hB:amg B)
  (hx:∀i,MvPolynomial.X i∈A)(hy:∀i,MvPolynomial.X i∈B)
  (hg:Growth (Rk (A.map φ.toLinearMap)) (n+2))
  (hd:dim (⊥ : Ideal R)≤n+2):
  mixed (⊥ : Ideal R) (List.replicate (n+2) A) *
   mixed (⊥ : Ideal R) (B::B::List.replicate n A) ≤
   mixed (⊥ : Ideal R) (B::List.replicate (n+1) A)^2:=by
 have h₁:(1:L)∈A.map φ.toLinearMap:=⟨1,hA.1,map_one φ⟩
 have h₂:(1:L)∈B.map φ.toLinearMap:=⟨1,hB.1,map_one φ⟩
 have:=hA.2
 have:=hB.2
 have hf (u v:ℕ):=ugz hm (ifg hA.1 hx) hA hB hx hy (u:=u) (v:=v)
 obtain⟨r,hr,pr⟩:=hf (u:=n+2) (v:=0) hg hd
 obtain⟨s,hs,ps⟩:=hf (u:=n+1) (v:=1) hg hd
 obtain⟨t,ht,pt⟩:=hf (u:=n) (v:=2) hg hd
 have he:=svo h₁ h₂
  (hm.cover h₁ (fun i=>Submodule.mem_map_of_mem (hx i)))
  (hm.cover h₂ (fun i=>Submodule.mem_map_of_mem (hy i))) n 0 hg hr hs ht
 simp only[List.replicate_succ,List.replicate_zero,List.nil_append,List.cons_append] at pr ps pt ⊢
 rw[pr,pt,ps]
 exact_mod_cast he
theorem ugx(hm:ufi φ)(hA:amg A)(hB:amg B)
  (hx:∀i,MvPolynomial.X i∈A)(hg:Growth (Rk (A.map φ.toLinearMap)) (n+2))
  (hd:dim (⊥ : Ideal R)≤n+2):
  mixed (⊥ : Ideal R) (List.replicate (n+2) A) *
   mixed (⊥ : Ideal R) (B::B::List.replicate n A) ≤
   mixed (⊥ : Ideal R) (B::List.replicate (n+1) A)^2:=by
 have hy:∀i,MvPolynomial.X i∈A*B:=fun i=>le_prod hB.1 (hx i)
 have h:=ugy hm hA (hA.mul hB) hx hy hg hd
 have hl:=hEW.replicate hA n
 have hs:dim (⊥ : Ideal R)≤(A::List.replicate n A).length+1:=by simpa using hd
 have hb:dim (⊥ : Ideal R)≤(B::List.replicate n A).length+1:=by simpa using hd
 have ht:dim (⊥ : Ideal R)≤(A*B::List.replicate n A).length+1:=by simpa using hd
 simp only[List.replicate_succ] at h ⊢
 rw[ptm (hl.cons (hA.mul hB)) ht hA hB,
  ptn ((hl.cons (hA.mul hB)).cons hA) (by simpa using hd) (List.Perm.swap _ _ _),
  ptn ((hl.cons (hA.mul hB)).cons hB) (by simpa using hd) (List.Perm.swap _ _ _),
  ptm (hl.cons hA) hs hA hB,ptm (hl.cons hB) hb hA hB,
  ptn ((hl.cons hB).cons hA) (by simpa using hd) (List.Perm.swap _ _ _)] at h
 linarith only[h]
end
/- AtlasBill71 -/
section
open AddMonoidAlgebra Module Finset
open scoped Classical
variable{K L ι:Type*} [Field K][CommRing L][Algebra K L][Fintype ι]
variable{V:ι→ Submodule K L}{A B:Submodule K L}
open MvPolynomial abk.Geometry
variable{σ:Type*} [Finite σ]
local notation "R" => MvPolynomial σ K
variable{U:ι→ Submodule K (MvPolynomial σ K)}{I J:Ideal (MvPolynomial σ K)}
variable{D E:Submodule K (MvPolynomial σ K)}{l r:List (Submodule K (MvPolynomial σ K))}
variable{n:ℕ}
variable[Infinite K]{g:MvPolynomial σ K}
def fee(A:Submodule K R)(S:List (Ideal R)):=(S.map (fun P=>deg P A)).sum
omit [Infinite K] in
theorem ae4{S:List (Ideal R)}(h:∀P∈S,dim P=n)(D:Submodule K R):
  fee D S=(S.map (fun P=>mixed P (List.replicate n D))).sum:=by
 unfold fee
 congr 1
 apply List.map_congr_left
 intro P hP
 rw[deg,h P hP]
structure aCN(A B:Submodule K R) (I:Ideal R) (n:ℕ) (d:ℕ→ℕ):Prop where
 good:amg A
 fyA:ifa A
 finite:Module.Finite K B
 free:∃z∈B,NZ I z
 dim_le:dim I≤n
 agt:aeH A B I n d
 positive:∀i≤n,0<d i
variable{d:ℕ→ℕ}
theorem aCN.fyK(p:aCN D E I n d):dim I=n∧deg I D=d 0:=
 have:=p.finite
 p.agt.identity p.good p.fyA p.free p.dim_le (p.positive _ (Nat.zero_le _))
omit [Infinite K] in
theorem aCN.advance(p:aCN D E I (n+1) d)(hf:∃z∈E,NZ J z)
  (hd:dim J≤n)(h:uf4 D E I J):
  aCN D E J n (fun i=>d (i+1)):=
 ⟨p.good,p.fyA,p.finite,hf,hd,p.agt.step h,fun i hi=>p.positive _ (by omega)⟩
theorem aCN.next(p:aCN D E I (n+1) d):
  ∃J S,hJe D E I J n S∧aCN D E J n (fun i=>d (i+1)):=by
 have:=p.finite
 obtain⟨J,S,h⟩:=dRM p.good p.fyA p.dim_le p.free
 exact⟨J,S,h,p.advance h.free h.dim_le h.rank⟩
theorem aCN.aav(p:aCN D E I (n+1) d){S:List (Ideal R)}
  (q:hJe D E I J n S){M:Submodule K R}(hM:amg M)(hE:E≤M):
  fee D S+(d 1:ℚ)≤mixed I (M::List.replicate n D):=by
 have h:=q.ptj _ (hEW.replicate p.good n) (by simp) _ hM hE
 obtain⟨hd,hj⟩:=(p.advance q.free q.dim_le q.rank).fyK
 rw[deg,hd] at hj
 rw[ae4 (fun P hP=>(q.has P hP).2.2.2) D,←hj]
 exact h
theorem aCN.budget(p:aCN D E I (n+1) d){S:List (Ideal R)}
  (q:hJe D E I J n S)(hE:E≤D):
  fee D S≤(d 0:ℚ)-(d 1:ℚ):=by
 obtain⟨hd,hu⟩:=p.fyK
 rw[deg,hd,List.replicate_succ] at hu
 exact le_sub_iff_add_le.mpr ((p.aav q p.good hE).trans_eq hu)
theorem aCN.initial(hD:amg D)(ha:ifa D)(he:E≠ ⊥)[Module.Finite K E]
  (hd:dim (⊥ : Ideal R)≤n)(h:aeH D E ⊥ n d)
  (hp:∀i≤n,0<d i):aCN D E ⊥ n d:=by
 obtain⟨b,hb,hn⟩:=Submodule.exists_mem_ne_zero_of_ne_bot he
 exact⟨hD,ha,inferInstance,⟨b,hb,NZ.bot hn⟩,hd,h,hp⟩
end
end baw.baA
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasTwo71 -/
section
set_option maxHeartbeats 1250000
section
set_option maxRecDepth 12000
noncomputable section
namespace baw.baA
open AddMonoidAlgebra Module Finset
open scoped Classical
variable{K L ι:Type*} [Field K][CommRing L][Algebra K L][Fintype ι]
variable{V:ι→ Submodule K L}{A B:Submodule K L}
open MvPolynomial abk.Geometry
variable{σ:Type*} [Finite σ]
local notation "R" => MvPolynomial σ K
variable{U:ι→ Submodule K (MvPolynomial σ K)}{I J:Ideal (MvPolynomial σ K)}
variable{D E:Submodule K (MvPolynomial σ K)}{l r:List (Submodule K (MvPolynomial σ K))}
variable{n:ℕ}
variable[Infinite K]{g:MvPolynomial σ K}
def kCm(A:Submodule K R)(n:ℕ):=
 ∀B:Submodule K R,amg B →
  mixed (⊥ : Ideal R) (List.replicate (n+2) A) *
   mixed (⊥ : Ideal R) (B::B::List.replicate n A) ≤
   mixed (⊥ : Ideal R) (B::List.replicate (n+1) A)^2
structure tTs(E:Submodule K R) (n:ℕ) (S:List (Ideal R)):Prop where
 has:∀P∈S,P.IsPrime∧hull E≤P∧dim P=n
 nEq:∀(T:hJd σ K),n≤dim T.center→hull E≤T.center →
  ∀t,(∀b∈E,T.order b t)→(t:ℚ)^2*T.mass (n+2) ⊥ ≤ (S.map (T.mass n)).sum
variable{d:ℕ→ℕ}{M:Submodule K (MvPolynomial σ K)}
theorem aCN.second(p:aCN D E ⊥ (n+2) d)(hI:kCm D n)
  (hM:amg M)(hE:E≤M)(h:dWq D M g)(hg:g∈E)
  (hr:uf4 D E ⊥ (Ideal.span {g}))(hf:∃z∈E,NZ (Ideal.span {g}) z):
  ∃S,tTs E n S∧(d 0:ℚ)*(fee D S+(d 2:ℚ))≤(d 1:ℚ)^2:=by
 have hz:=NZ.bot h.2.1
 have hd:=hz.aFO p.dim_le
 rw[bot_sup_eq] at hd
 have q:=p.advance hf hd hr
 obtain⟨J,S,hs,_⟩:=q.next
 refine⟨S,⟨fun P hP=>⟨(hs.has P hP).1,(hs.has P hP).2.2⟩,?_⟩,?_⟩
 · intro T ht he t ho
   have h₁:=T.kcM (ho g hg) p.dim_le (by rwa[bot_sup_eq])
   rw[bot_sup_eq] at h₁
   have h₂:=hs.kdA T t ho
   rw[hs.ugm T he ht,add_zero] at h₂
   rw[pow_two,mul_assoc]
   exact(mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg _)).trans h₂
 · have h₁:=q.aav hs hM hE
   have h₂:=hz.keA ((hEW.replicate p.good n).cons hM)
    (by simpa using p.dim_le) hM (hE hg)
   rw[bot_sup_eq] at h₂
   have h₃:=hI M hM
   have h₄:mixed ⊥ (M::List.replicate (n+1) D)=d 1:=by
    obtain⟨hd',hv⟩:=q.fyK
    rw[deg,hd',mixed] at hv
    rw[mixed,h.symbol p.fyA p.good hM p.dim_le]
    exact hv
   obtain⟨hd',hv⟩:=p.fyK
   rw[deg,hd'] at hv
   rw[hv,h₄] at h₃
   exact(mul_le_mul_of_nonneg_left (h₁.trans h₂) (Nat.cast_nonneg _)).trans h₃
theorem aCN.two(p:aCN D E ⊥ (n+2) d)(hI:kCm D n)
  (hM:amg M)(hE:E≤M)(h:General K (fun b:E=>dWq D M b.val))
  (hf:∀b∈E,b≠0→ ∃z∈E,NZ (Ideal.span {b}) z):
  ∃S,tTs E n S∧(d 0:ℚ)*(fee D S+(d 2:ℚ))≤(d 1:ℚ)^2:=by
 have:=p.finite
 have:=p.good.2
 obtain⟨⟨b,hb⟩,hs,hn,ht⟩:=(h.and (fyU p.fyA p.good p.free)).choose
 have hr:=ht.rank hn hb
 rw[bot_sup_eq] at hr
 exact p.second hI hM hE hs hb hr (hf b hb hs.2.1)
end baw.baA
end
end
/- AtlasEnlarged71 -/
section
noncomputable section
namespace baw
open Finset MvPolynomial Module
open scoped Pointwise
universe uK
variable{σ ι K L:Type uK} [Field K][Field L][Algebra K L]
variable(E:(Fin 3 ⊕ ι) ≃ σ)
variable{D w D' w':ℕ}{A A':ι→ℕ}{f g:MvPolynomial σ K}
theorem hJf(hd:D≤D')(hw:w≤w')(ha:∀i,A i≤A' i):
  ba8 E K D w A≤ba8 E K D' w' A':=by
 intro p h e he
 have h₁:=((mem_restrictSupport_iff K).mp h) he
 exact⟨le_trans h₁.1 hd,le_trans h₁.2.1 hw,fun i=>le_trans (h₁.2.2 i) (ha i)⟩
theorem tSW(hf:f∈ba8 E K D w A)(hg:g∈ba8 E K D' w' A'):
  f*g∈ba8 E K (D+D') (w+w') (fun i=>A i+A' i):=by
 have h:=Submodule.mul_mem_mul hf hg
 unfold ba8 at *
 rw[←restrictSupport_add] at h
 apply(mem_restrictSupport_iff K).mpr
 intro e he
 obtain⟨a,⟨h₀,h₁,h₂⟩,b,⟨k₀,k₁,k₂⟩,rfl⟩:=Set.mem_add.mp ((mem_restrictSupport_iff K).mp h he)
 simp only[box,Set.mem_ofPred_eq,Finsupp.add_apply]
 exact⟨by omega,by omega,fun i=>add_le_add (h₂ i) (k₂ i)⟩
theorem ifk:(1:MvPolynomial σ K)∈ba8 E K D w A:=by
 simp[ba8,mem_restrictSupport_iff,box]
theorem ifj(ha:∀i,0<A i)(hd:1≤D)(hw:2≤w)(j:σ):
  («X» j : MvPolynomial σ K) ∈ ba8 E K D w A := by
 classical
 apply(monomial_mem_restrictSupport K).mpr
 left
 obtain⟨i,rfl⟩:=E.surjective j
 cases i with
 | inl i=>
  fin_cases i<;>simp[box,rqG,rqv]<;>omega
 | inr i=>
  simp[box,rqG,rqv,Finsupp.single_apply]
  intro k
  split<;>first | exact ha _ | omega
theorem fyB{V:Submodule K (MvPolynomial σ K)}(hv:V≤ba8 E K D w A)
  (hd:D+3≤D')(hw:w+3≤w')(ha:∀i,A i+1≤A' i):
  enlarge V≤ba8 E K D' w' A':=by
 apply fyN
 intro f hf e he
 have hb:(monomial e 1:MvPolynomial σ K)∈ba8 E K 3 3 (fun _=>1):=by
  have h0:=he (rqG E 0)
  have h1:=he (rqG E 1)
  have h2:=he (rqG E 2)
  exact(monomial_mem_restrictSupport K).mpr (.inl ⟨by omega,by omega,fun _=>he _⟩)
 exact hJf E hd hw ha (tSW E (hv hf) hb)
variable[Fintype σ][Fintype ι][Infinite K]{φ:MvPolynomial σ K →ₐ[K] L}
variable{V:Submodule K (MvPolynomial σ K)}
abbrev aB9(φ:MvPolynomial σ K →ₐ[K] L) (A:ι→ℕ):=
 (ba8 E K 88024 28896 (fun i=>A i+1)).map φ.toLinearMap
structure Geometry(φ:MvPolynomial σ K →ₐ[K] L) (A:ι→ℕ)
  (V:Submodule K (MvPolynomial σ K)) where
 c:L
 nc:c≠0
 p:Profile (aB9 E φ A) (aDU φ (enlarge V) c) (Fintype.card σ)
 rank:∀m,finrank K V*m^Fintype.card σ≤Rk (aDU φ (enlarge V) c) m
 volume:p.d 0=(Fintype.card σ).factorial*(14448^2*73576*∏i,(A i+1))
def m9r (ord : MonomialOrder σ) (mod : ufi φ) (hv : V ≤ ba8 E K 88021 28892 A)
    (hn : V ≠ ⊥) : Geometry E φ A V := by
  let M := ba8 E K 88024 28896 (fun i => A i + 1)
  have hM : Module.Finite K M := ufA E K (m:=14448) (by decide : 2*14448 ≤ 88024) _
  have hV : Module.Finite K V := Submodule.finiteDimensional_of_le
    (hv.trans (hJf E (by decide : 88021 ≤ 88024) (by decide : 28892 ≤ 28896)
      (A':=fun i => A i + 1) (fun i => Nat.le_succ _)))
  have hv' : enlarge V ≤ M := fyB E hv Dp Dp (fun i => le_rfl)
  have law := ufl E mod.injective (fun i => A i+1) (by simp)
    (by decide : 2*14448 ≤ 88024) Dp
  have hp := ufH ord mod M V (ifk E)
    (ifj E (fun i => Nat.succ_pos (A i)) Dp Dp) hn hv' law.ai0
  let c := hp.choose
  let p := hp.choose_spec.choose
  have hd := hp.choose_spec.choose_spec
  refine ⟨c,hd.1,p,hd.2.1,?_⟩
  exact Int.ofNat_inj.mp (Coeff.unique p.left law.aGe)
theorem ug3(f:ℕ→ℤ)(a:ℤ)(d m:ℕ):
  (diff^[d+1] fun i:ℕ=>((i:ℤ)*a)*f i) m =
   ((m:ℤ)*a)*(diff^[d+1] f m)+(d+1:ℤ)*a*(diff^[d] f (m+1)):=by
 induction d generalizing m with
 | zero=>
  simp only[Function.iterate_succ_apply',Function.iterate_zero_apply,diff,Nat.cast_add,Nat.cast_one]
  ring
 | succ d ih=>
  rw[Function.iterate_succ_apply',diff,ih,ih]
  simp only[Function.iterate_succ_apply',diff,Nat.cast_succ]
  ring
theorem tTY(a n:ℕ):
  Coeff (fun m=>(a:ℤ)*m^n) n ((n.factorial*a:ℕ):ℤ):=by
 induction n with
 | zero=>exact⟨0,by simp⟩
 | succ n ih=>
  obtain⟨k,hk⟩:=ih
  refine⟨k,?_⟩
  intro q hq
  rw[show(fun m:ℕ=>(a:ℤ)*m^(n+1)) =
   fun m:ℕ=>(m:ℤ)*1*((a:ℤ)*m^n) from funext fun m=>by ring,
   ug3,Function.iterate_succ_apply',diff,hk _ (by omega),hk q hq,Nat.factorial_succ]
  push_cast
  ring
variable{E}
omit [Infinite K]
theorem Geometry.bound(G:Geometry E φ A V):
  6*(finrank K V:ℚ)/(92151602049024*∏i,((A i:ℚ)+1))≤G.p.val (Fintype.card σ):=by
 have h:=G.p.lIi (tTY (finrank K V) _)
  (fun q=>by unfold term;exact_mod_cast G.rank q)
 rw[G.volume] at h
 push_cast at h
 have hp:0<((Fintype.card σ).factorial:ℚ):=by exact_mod_cast Nat.factorial_pos _
 rw[mul_div_mul_left _ _ (ne_of_gt hp)] at h
 exact le_trans (le_of_eq (by field_simp;ring)) h
theorem Geometry.ugJ(G:Geometry E φ A V){b r:ℕ}
  (hr:r≤b*finrank K V)(hb:0<b):
  6*(r:ℚ)/((b:ℚ)*92151602049024*∏i,((A i:ℚ)+1))≤G.p.val (Fintype.card σ):=by
 refine le_trans ?_ G.bound
 rw[mul_assoc,div_mul_eq_div_div]
 have hq:(r:ℚ)≤(b:ℚ)*finrank K V:=by exact_mod_cast hr
 apply div_le_div_of_nonneg_right _ (by positivity)
 apply(div_le_iff₀ (by positivity:0<(b:ℚ))).mpr
 linarith only[hq]
end baw
end
end
section
set_option maxRecDepth 13000
noncomputable section
namespace baw.baA
open Module Finset MvPolynomial abk.Geometry
open scoped Classical Pointwise
/- AtlasForms71 -/
section
variable{σ ι K:Type*} [Field K]
local notation "R" => MvPolynomial σ K
variable{M N:Submodule K (MvPolynomial σ K)}{f g:MvPolynomial σ K}
variable{w:(σ →₀ ℕ)→ℕ}
lemma bcA{F σ:Type*} [Field F](φ:(σ →₀ ℕ)→ℕ)
  (hφ:∀a b,φ (a+b)=φ a+φ b){f g:MvPolynomial σ F}(hf:f≠0)(hg:g≠0):
  (f*g).support.sup φ=f.support.sup φ+g.support.sup φ:=by
 classical
 refine le_antisymm ?_ ?_
 · refine Finset.sup_le fun m hm=> ?_
   obtain⟨a,ha,b,hb,rfl⟩:=Finset.mem_add.mp (MvPolynomial.support_mul f g hm)
   rw[hφ]
   exact Nat.add_le_add (Finset.le_sup (f:=φ) ha) (Finset.le_sup (f:=φ) hb)
 · let Mf:=f.support.sup φ
   let Mg:=g.support.sup φ
   let fTop:MvPolynomial σ F:= ∑a∈f.support.filter (fun a=>φ a=Mf),MvPolynomial.monomial a (f.coeff a)
   let gTop:MvPolynomial σ F:= ∑b∈g.support.filter (fun b=>φ b=Mg),MvPolynomial.monomial b (g.coeff b)
   have hfTop_c:∀a,fTop.coeff a=if φ a=Mf then f.coeff a else 0:=fun a=>by
    dsimp only[fTop];rw[MvPolynomial.coeff_sum];simp_rw [MvPolynomial.coeff_monomial]
    rw[Finset.sum_ite_eq']
    simp only[Finset.mem_filter]
    by_cases h1:φ a=Mf
    · rw[ite_eq_left h1]
      by_cases ha:a∈f.support
      · rw[ite_eq_left ⟨ha,h1⟩]
      · rw[ite_eq_right (fun h=>ha h.1),MvPolynomial.notMem_support_iff.mp ha]
    · rw[ite_eq_right h1,ite_eq_right (fun h=>h1 h.2)]
   have hgTop_c:∀b,gTop.coeff b=if φ b=Mg then g.coeff b else 0:=fun b=>by
    dsimp only[gTop];rw[MvPolynomial.coeff_sum];simp_rw [MvPolynomial.coeff_monomial]
    rw[Finset.sum_ite_eq']
    simp only[Finset.mem_filter]
    by_cases h1:φ b=Mg
    · rw[ite_eq_left h1]
      by_cases hb:b∈g.support
      · rw[ite_eq_left ⟨hb,h1⟩]
      · rw[ite_eq_right (fun h=>hb h.1),MvPolynomial.notMem_support_iff.mp hb]
    · rw[ite_eq_right h1,ite_eq_right (fun h=>h1 h.2)]
   have hfTop_ne:fTop≠0:=by
    obtain⟨a0,ha0,hmax⟩:=Finset.exists_mem_eq_sup' (MvPolynomial.support_nonempty.mpr hf) φ
    intro h0
    have hc:=congrArg (fun p:MvPolynomial σ F=>p.coeff a0) h0
    rw[hfTop_c,AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply,
     ite_eq_left (by dsimp only[Mf];rw[←Finset.sup'_eq_sup (MvPolynomial.support_nonempty.mpr hf)];exact hmax.symm)] at hc
    exact MvPolynomial.mem_support_iff.mp ha0 hc
   have hgTop_ne:gTop≠0:=by
    obtain⟨b0,hb0,hmax⟩:=Finset.exists_mem_eq_sup' (MvPolynomial.support_nonempty.mpr hg) φ
    intro h0
    have hc:=congrArg (fun p:MvPolynomial σ F=>p.coeff b0) h0
    rw[hgTop_c,AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply,
     ite_eq_left (by dsimp only[Mg];rw[←Finset.sup'_eq_sup (MvPolynomial.support_nonempty.mpr hg)];exact hmax.symm)] at hc
    exact MvPolynomial.mem_support_iff.mp hb0 hc
   obtain⟨m,hm⟩:=MvPolynomial.support_nonempty.mpr (mul_ne_zero hfTop_ne hgTop_ne)
   obtain⟨a1,ha1,b1,hb1,rfl⟩:=Finset.mem_add.mp (MvPolynomial.support_mul fTop gTop hm)
   have hfa1:φ a1=Mf:=by
    by_contra hne;have:=MvPolynomial.mem_support_iff.mp ha1;rw[hfTop_c,ite_eq_right hne] at this;exact this rfl
   have hgb1:φ b1=Mg:=by
    by_contra hne;have:=MvPolynomial.mem_support_iff.mp hb1;rw[hgTop_c,ite_eq_right hne] at this;exact this rfl
   have hcoeff_eq:(f*g).coeff (a1+b1)=(fTop*gTop).coeff (a1+b1):=by
    rw[MvPolynomial.coeff_mul,MvPolynomial.coeff_mul]
    refine Finset.sum_congr rfl fun xy hxy=> ?_
    rw[hfTop_c,hgTop_c]
    by_cases ha:xy.1∈f.support
    · by_cases hb:xy.2∈g.support
      · have hleA:φ xy.1≤Mf:=Finset.le_sup (f:=φ) ha
        have hleB:φ xy.2≤Mg:=Finset.le_sup (f:=φ) hb
        have hsum:φ xy.1+φ xy.2=Mf+Mg:=by
         rw[←hφ,Finset.mem_antidiagonal.mp hxy,hφ,hfa1,hgb1]
        rw[ite_eq_left (by omega),ite_eq_left (by omega)]
      · rw[MvPolynomial.notMem_support_iff.mp hb];split_ifs<;>simp
    · rw[MvPolynomial.notMem_support_iff.mp ha];split_ifs<;>simp
   have hm_fg:a1+b1∈(f*g).support:=by
    rw[MvPolynomial.mem_support_iff,hcoeff_eq];exact MvPolynomial.mem_support_iff.mp hm
   calc Mf+Mg=φ (a1+b1):=by rw[hφ,hfa1,hgb1]
    _≤(f*g).support.sup φ:=Finset.le_sup (f:=φ) hm_fg
def wt(w:(σ →₀ ℕ)→ℕ)(f:MvPolynomial σ K):=f.support.sup w
theorem f2E(hw:∀a b,w (a+b)=w a+w b)(hf:f≠0)(n:ℕ):
  wt w (f^n)=n*wt w f:=by
 induction n with
 | zero=>
  have h0:w 0=0:=by have:=hw 0 0;rw[add_zero] at this;omega
  simp[wt,h0]
 | succ n ih=>
  rw[pow_succ,Nat.succ_mul,←ih]
  exact bcA w hw (pow_ne_zero _ hf) hf
theorem uho(M:Submodule K R)[Module.Finite K M](w:(σ →₀ ℕ)→ℕ):
  ∃f∈M, ∀g∈M,wt w g≤wt w f:=by
 obtain⟨s,hs⟩:=(Module.Finite.iff_fg.mp (inferInstance:Module.Finite K M))
 by_cases h:s.Nonempty
 · obtain⟨f,hf,hm⟩:=s.exists_mem_eq_sup h (wt w)
   refine⟨f,hs ▸ Submodule.subset_span hf,?_⟩
   have he:M≤restrictSupport K {x | w x≤wt w f}:=by
    rw[←hs]
    apply Submodule.span_le.mpr
    intro g hg
    apply(mem_restrictSupport_iff K).mpr
    intro e he
    exact(le_sup (f:=w) he).trans (show wt w g≤wt w f from hm ▸ le_sup hg)
   exact fun g hg=>Finset.sup_le fun e he'=>(mem_restrictSupport_iff K).mp (he hg) he'
 · rw[not_nonempty_iff_eq_empty.mp h] at hs
   simp at hs
   simp[←hs]
theorem ug9(M:Submodule K R)[Module.Finite K M](w:(σ →₀ ℕ)→ℕ):
  General K (fun f:M=> ∀g∈M,wt w g≤wt w f.val):=by
 obtain⟨f,hf,hm⟩:=uho M w
 by_cases h0:wt w f=0
 · exact⟨∅,Set.finite_empty,by simp,fun x _ g hg=>(hm g hg).trans (by rw[h0];omega)⟩
 let U:=(restrictSupport K {e | w e<wt w f}).comap M.subtype
 have hu:U≠ ⊤ := by
  intro hh
  have he:f∈restrictSupport K {e | w e<wt w f}:=show(⟨f,hf⟩:M)∈U by simp[hh]
  obtain⟨d,hd,hd'⟩:=f.support.exists_mem_eq_sup
   (support_nonempty.mpr (fun h=>h0 (by simp[h,wt]))) w
  exact(ne_of_lt (show w d<f.support.sup w from (mem_restrictSupport_iff K).mp he hd)) hd'.symm
 apply(General.avoid U hu).imp
 intro x hx g hg
 by_contra! he
 apply hx
 exact(mem_restrictSupport_iff K).mpr (fun e h=>(le_sup (f:=w) h).trans_lt (he.trans_le (hm g hg)))
theorem General.finite{W:Type*} [AddCommGroup W][Module K W]
  {p:W→ι→ Prop} [Finite ι](h:∀i,General K (fun x=>p x i)):
  General K (fun x=> ∀i,p x i):=by
 let:=Fintype.ofFinite ι
 suffices ∀s:Finset ι,General K (fun x=> ∀i∈s,p x i) by
  simpa using this univ
 intro s
 induction s using Finset.induction_on with
 | empty=>exact⟨∅,Set.finite_empty,by simp,by simp⟩
 | @insert i s hi ih=>
  apply((h i).and ih).imp
  intro x hx j hj
  rcases Finset.mem_insert.mp hj with rfl|hj
  · exact hx.1
  · exact hx.2 j hj
theorem ug8(h:M≠ ⊥):General K (fun x:M=>x.val≠0):=by
 have hh:(⊥ : Submodule K M)≠ ⊤ := by
  obtain⟨f,hf,hn⟩:=Submodule.exists_mem_ne_zero_of_ne_bot h
  intro he
  have hh:(⟨f,hf⟩:M)∈(⊥ : Submodule K M):=by rw[he];trivial
  exact hn (congrArg Subtype.val (show(⟨f,hf⟩:M)=0 from hh))
 exact(General.avoid _ hh).imp fun x hx hm=>hx (show x=0 from Subtype.ext hm)
end
/- AtlasRanges71 -/
section
universe uK
variable{σ ι K:Type uK} [Field K][Fintype σ]
local notation "R" => MvPolynomial σ K
variable{M N:Submodule K (MvPolynomial σ K)}{f g:MvPolynomial σ K}
variable(E:(Fin 3 ⊕ ι) ≃ σ){D w m:ℕ}{A:ι→ℕ}
def fsQ(a:σ →₀ ℕ):=a (rqG E 0)+a (rqG E 1)+a (rqG E 2)
def fsP(a:σ →₀ ℕ):=a (rqG E 1)+2*a (rqG E 2)
def fsT(i:ι)(a:σ →₀ ℕ):=a (rqv E i)
theorem bcs(x y:σ →₀ ℕ):fsQ E (x+y)=fsQ E x+fsQ E y:=by
 simp only[fsQ,Finsupp.add_apply];omega
theorem bcr(x y:σ →₀ ℕ):fsP E (x+y)=fsP E x+fsP E y:=by
 simp only[fsP,Finsupp.add_apply];omega
theorem fy8(i:ι)(x y:σ →₀ ℕ):fsT E i (x+y)=fsT E i x+fsT E i y:=rfl
theorem ba9:f∈ba8 E K D w A↔wt (fsQ E) f≤D∧wt (fsP E) f≤w ∧
  ∀i,wt (fsT E i) f≤A i:=by
 rw[ba8,mem_restrictSupport_iff]
 exact⟨fun h=>⟨Finset.sup_le fun x hx=>(h hx).1,Finset.sup_le fun x hx=>(h hx).2.1,
  fun i=>Finset.sup_le fun x hx=>(h hx).2.2 i⟩,
  fun h x hx=>⟨(le_sup (f:=fsQ E) hx).trans h.1,(le_sup (f:=fsP E) hx).trans h.2.1,
   fun i=>(le_sup (f:=fsT E i) hx).trans (h.2.2 i)⟩⟩
theorem fyC [Fintype ι] (K : Type uK) [Field K] (D w : ℕ) (A : ι → ℕ) :
    amg (ba8 E K D w A) := by
  have := ufA E K (by omega : 2*w ≤ D+2*w) A
  exact ⟨ifk E,Submodule.finiteDimensional_of_le
    (hJf E (by omega : D ≤ D+2*w) (by omega : w ≤ 2*w) (fun i => le_refl (A i)))⟩
theorem dJ7(h:f∈(ba8 E K D w A)^m):
  f∈ba8 E K (m*D) (m*w) (fun i=>m*A i):=by
 induction m generalizing f with
 | zero=>
  rw[pow_zero] at h
  exact Submodule.one_le.mpr (ifk E) h
 | succ m ih=>
  rw[pow_succ] at h
  simp only[Nat.succ_mul]
  exact(Submodule.mul_le (M:=(ba8 E K D w A)^m) (N:=ba8 E K D w A)).mpr
   (fun _ hx _ hy=>tSW E (ih hx) hy) h
theorem hJg(hd:2*m≤D)(A:ι→ℕ)(q:ℕ):
  (ba8 E K D (2*m) A)^q=ba8 E K (q*D) (q*(2*m)) (fun i=>q*A i):=by
 rw[ba8,←restrictSupport_nsmul,ifl E hd,ba8,mul_left_comm q 2]
def aDf(f:MvPolynomial σ K):Submodule K R:=
 ba8 E K (wt (fsQ E) f) (wt (fsP E) f) (fun i=>wt (fsT E i) f)
theorem fyP[Fintype ι](f:MvPolynomial σ K):amg (aDf E f):=fyC _ _ _ _ _
theorem rpZ(f:MvPolynomial σ K):f∈aDf E f:=
 (ba9 E).mpr ⟨le_rfl,le_rfl,fun _=>le_rfl⟩
theorem ifv(h:f∈ba8 E K D w A):aDf E f≤ba8 E K D w A:=
 hJf E ((ba9 E).mp h).1 ((ba9 E).mp h).2.1 ((ba9 E).mp h).2.2
theorem ugK{i j:ℕ}{D' w':ℕ}{A':ι→ℕ}
  (h:f∈cell (ba8 E K D w A) (ba8 E K D' w' A') i j):
  f∈ba8 E K (i*D+j*D') (i*w+j*w') (fun a=>i*A a+j*A' a):=
 (Submodule.mul_le (M:=(ba8 E K D w A)^i) (N:=(ba8 E K D' w' A')^j)).mpr
  (fun _ hx _ hy=>tSW E (dJ7 E hx) (dJ7 E hy)) h
theorem fyD(hd:2*m≤D)(A:ι→ℕ)(hf:f≠0):
  dWq (ba8 E K D (2*m) A) (aDf E f) f:=by
 refine⟨rpZ E _,hf,?_⟩
 intro i j x hx
 by_cases h0:x=0
 · rw[h0];exact Submodule.zero_mem _
 obtain⟨h₀,h₁,h₂⟩:=(ba9 E).mp (ugK E hx)
 rw[hJg E hd,ba9 E]
 rw[wt,bcA _ (bcs E) (pow_ne_zero _ hf) h0] at h₀
 rw[wt,bcA _ (bcr E) (pow_ne_zero _ hf) h0] at h₁
 have ht:=f2E (bcs E) hf j
 have hu:=f2E (bcr E) hf j
 refine⟨?_,?_,fun a=> ?_⟩
 · unfold wt at *;omega
 · unfold wt at *;omega
 · specialize h₂ a
   rw[wt,bcA _ (fy8 E a) (pow_ne_zero _ hf) h0] at h₂
   have hv:=f2E (fy8 E a) hf j
   unfold wt at *;omega
end
/- AtlasEnvelope71 -/
section
universe uK
variable{σ ι K:Type uK} [Field K][Fintype σ]
local notation "R" => MvPolynomial σ K
variable{M N:Submodule K (MvPolynomial σ K)}{f g:MvPolynomial σ K}
variable(E:(Fin 3 ⊕ ι) ≃ σ){D w m:ℕ}{A:ι→ℕ}
def fyu(M:Submodule K R)(f:R):Prop:=
 f≠0∧M≤aDf E f
theorem fyT[Finite ι][Module.Finite K M](h:M≠ ⊥):
  General K (fun x:M=>fyu E M x.val):=by
 have hs:General K (fun x:M=> ∀i, ∀g∈M,wt (fsT E i) g≤wt (fsT E i) x.val):=
  General.finite (fun i=>ug9 M (fsT E i))
 apply((ug8 h).and ((ug9 M (fsQ E)).and ((ug9 M (fsP E)).and hs))).imp
 rintro x ⟨hx,hj,hw,hs⟩
 refine⟨hx,fun y hy=> ?_⟩
 exact(ba9 E).mpr ⟨hj y hy,hw y hy,fun i=>hs i y hy⟩
theorem fyu.eq{E:(Fin 3 ⊕ ι) ≃ σ}(h:fyu E M f)(hf:f∈M)
  (h':fyu E M g)(hg:g∈M):aDf E f=aDf E g:=
 le_antisymm (ifv E (h'.2 hf)) (ifv E (h.2 hg))
theorem uhn[Finite ι][Module.Finite K M](h:M≠ ⊥)
  (hd:2*m≤D)(A:ι→ℕ)(hf:fyu E M f)(hm:f∈M):
  General K (fun x:M=>dWq (ba8 E K D (2*m) A) (aDf E f) x.val):=by
 apply(fyT E h).imp
 intro x hx
 rw[hf.eq hm hx x.property]
 exact fyD E hd _ hx.1
theorem ug6(hf:f≠0)(hg:g≠0):
  aDf E f*aDf E g≤aDf E (f*g):=by
 have eq:aDf E (f*g)=ba8 E K
   (wt (fsQ E) f+wt (fsQ E) g) (wt (fsP E) f+wt (fsP E) g)
   (fun i=>wt (fsT E i) f+wt (fsT E i) g):=by
  unfold aDf wt
  simp_rw [bcA _ (bcs E) hf hg,
   bcA _ (bcr E) hf hg,bcA _ (fy8 E _) hf hg]
 rw[eq]
 exact Submodule.mul_le.mpr (fun _ hx _ hy=>tSW E hx hy)
theorem ug5(h:f∣g)(hg:g≠0):aDf E f≤aDf E g:=by
 obtain⟨q,rfl⟩:=h
 obtain⟨h₁,h₂⟩:=mul_ne_zero_iff.mp hg
 exact(le_prod (ifk E (D:=wt (fsQ E) q) (w:=wt (fsP E) q)
  (A:=fun i=>wt (fsT E i) q))).trans (ug6 E h₁ h₂)
theorem fyM(hf:f≠0)(h:f*g∈ba8 E K D w A):
  g∈ba8 E K D w A:=by
 by_cases h0:g=0
 · rw[h0];exact Submodule.zero_mem _
 exact ifv E h (ug5 E (dvd_mul_left g f) (mul_ne_zero hf h0) (rpZ E g))
end
section
variable{σ ι K:Type*} [Field K]
local notation "R" => MvPolynomial σ K
variable{M N:Submodule K (MvPolynomial σ K)}{f g:MvPolynomial σ K}
variable{w:(σ →₀ ℕ)→ℕ}
/- AtlasContent71 -/
section
def Primitive(M:Submodule K R):Prop:=
 ∀p:R,Prime p→ ∃f∈M, ¬p∣f
def aqm(M:Submodule K R)(f:R):Submodule K R:=
 M.comap (LinearMap.mulLeft K f)
theorem nLA(hp:Prime f):0<f.totalDegree:=by
 by_contra! he
 have h:=totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero he)
 have hn:constantCoeff f≠0:=by
  intro hf
  change f.coeff 0=0 at hf
  rw[hf,map_zero] at h
  exact hp.ne_zero h
 exact hp.not_isUnit (h.symm ▸ (isUnit_iff_ne_zero.mpr hn).map (C:K →+* R))
theorem fzc(h:M≠ ⊥):
  ∃c:R,c≠0∧(∀f∈M,c∣f)∧Primitive (aqm M c):=by
 obtain⟨f,hf,h0⟩:=Submodule.exists_mem_ne_zero_of_ne_bot h
 suffices ∀u:R,u≠0→(∀p∈M,u∣p)→ ∀v:R,f=u*v →
   ∃c:R,c≠0∧(∀p∈M,c∣p)∧Primitive (aqm M c) from
  this _ one_ne_zero (fun p _=>one_dvd p) _ (one_mul f).symm
 intro u hu hd v he
 generalize hk:v.totalDegree=k
 induction k using Nat.strong_induction_on generalizing u v with
 | ind k ih=>
  by_cases ht:Primitive (aqm M u)
  · exact⟨u,hu,hd,ht⟩
  unfold Primitive at ht
  push Not at ht
  obtain⟨p,hp,ht⟩:=ht
  have hh:v∈aqm M u:=show u*v∈M from he ▸ hf
  obtain⟨q,rfl⟩:=ht v hh
  have hq:q≠0:=by intro h;rw[h,mul_zero,mul_zero] at he;exact h0 he
  rw[totalDegree_mul_of_isDomain hp.ne_zero hq] at hk
  refine ih q.totalDegree (by have:=nLA hp;omega)
   (u*p) (mul_ne_zero hu hp.ne_zero) ?_ q (by rw[mul_assoc];exact he) rfl
  intro g hg
  obtain⟨a,rfl⟩:=hd g hg
  obtain⟨b,rfl⟩:=ht a hg
  exact⟨b,(mul_assoc _ _ _).symm⟩
theorem Primitive.div(h:Primitive M)(hf:f≠0)(hh:∀y∈M,f∣y*g):f∣g:=by
 induction f using UniqueFactorizationMonoid.induction_on_prime generalizing g with
 | h₁=>exact(hf rfl).elim
 | h₂ u hu=>exact hu.dvd
 | h₃ a p ha hp ih=>
  obtain⟨y,hy,hn⟩:=h p hp
  obtain⟨x,rfl⟩:=(hp.dvd_or_dvd ((dvd_mul_right p a).trans (hh y hy))).resolve_left hn
  suffices a∣x from mul_dvd_mul_left p this
  apply ih ha
  intro z hz
  have hc:=hh z hz
  rw[mul_left_comm z p] at hc
  exact(mul_dvd_mul_iff_left hp.ne_zero).mp hc
theorem Primitive.free[Infinite K][Finite σ](h:Primitive M)(hf:f≠0):
  ∃z∈M,NZ (Ideal.span {f}) z:=by
 have ht:General K (fun x:M=>NZ (Ideal.span {f}) x.val):=by
  apply ugt M.subtype (Ideal.span {f})
  intro m hm
  apply Ideal.mem_span_singleton.mpr
  exact h.div hf (fun x hx=>Ideal.mem_span_singleton.mp (hm ⟨x,hx⟩))
 obtain⟨z,hz⟩:=ht.choose
 exact⟨z.val,z.property,hz⟩
end
/- AtlasCancel71 -/
section
def auB(c:R)(V:Submodule K R):=V.map (LinearMap.mulLeft K c)
theorem uhb(f g:R)(A B:Submodule K R):
  auB f A*auB g B=auB (f*g) (A*B):=by
 apply le_antisymm
 · apply Submodule.mul_le.mpr
   rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
   exact⟨x*y,Submodule.mul_mem_mul hx hy,mul_mul_mul_comm f g x y⟩
 · rintro _ ⟨x,hx,rfl⟩
   apply Submodule.mul_induction_on (C:=fun x=>f*g*x∈auB f A*auB g B) hx
   · intro u hu v hv
     rw[mul_mul_mul_comm]
     exact Submodule.mul_mem_mul (show f*u∈auB f A from ⟨u,hu,rfl⟩)
      (show g*v∈auB g B from ⟨v,hv,rfl⟩)
   · intro u v hu hv
     rw[mul_add];exact Submodule.add_mem _ hu hv
theorem uhc(A:Submodule K R):auB 1 A=A:=by simp[auB]
theorem uhd(f:R)(A:Submodule K R)(j:ℕ):
  (auB f A)^j=auB (f^j) (A^j):=by
 induction j with
 | zero=>simp only[pow_zero,uhc]
 | succ j ih=>rw[pow_succ,ih,uhb,pow_succ,pow_succ]
theorem fy1(M:Submodule K R)(h:∀g∈M,f∣g):
  auB f (aqm M f)=M:=by
 refine le_antisymm ?_ ?_
 · rintro _ ⟨x,hx,rfl⟩;exact hx
 · intro x hx
   obtain⟨u,rfl⟩:=h x hx
   exact⟨u,hx,rfl⟩
theorem fyL(h:M≠ ⊥)(hd:∀g∈M,f∣g):aqm M f≠ ⊥ := by
 intro ht
 have he:=fy1 M hd
 rw[ht,auB,Submodule.map_bot] at he
 exact h he.symm
theorem ifo(M:Submodule K R)[Module.Finite K M]:col ⊥ M=finrank K M:=by
 rw[ucz,Submodule.restrictScalars_bot,inf_bot_eq];simp
theorem fy7[Module.Finite K M][Module.Finite K N](hf:f≠0):
  a9o M (auB f N) ⊥ = a9o M N ⊥ := by
 have:Module.Finite K (auB f N):=by unfold auB;infer_instance
 funext i j
 rw[a9o,a9o,ifo,ifo,cell,uhd,←uhc (M^i),uhb,one_mul]
 have hinj:Function.Injective (LinearMap.mulLeft K (f^j)):=
  fun _ _ h=>mul_left_cancel₀ (pow_ne_zero _ hf) h
 rw[auB,(Submodule.equivMapOfInjective _ hinj _).symm.finrank_eq,cell]
theorem aeH.tTF{d:ℕ→ℕ}{n:ℕ}(hm:aeH M N ⊥ n d)
  [Module.Finite K M][Module.Finite K (aqm N f)](hf:f≠0)(hd:∀g∈N,f∣g):
  aeH M (aqm N f) ⊥ n d:=by
 unfold aeH
 rw[←fy7 hf,fy1 N hd]
 exact hm
end
end
/- AtlasSeparated71 -/
section
universe uK
variable{σ ι K:Type uK} [Field K][Fintype σ]
local notation "R" => MvPolynomial σ K
variable{M N:Submodule K (MvPolynomial σ K)}{f g:MvPolynomial σ K}
variable(E:(Fin 3 ⊕ ι) ≃ σ){D w m:ℕ}{A:ι→ℕ}
variable[Fintype ι][Infinite K]{n:ℕ}{d:ℕ→ℕ}
def agx(B:Submodule K R)(n:ℕ)(f:R):=
 mixed (⊥ : Ideal R) (aDf E f :: List.replicate n B)
theorem aE5(B:Submodule K R)(hB:amg B)
  (hd:dim (⊥ : Ideal R)≤n+1)(hf:f≠0)(hg:g≠0):
  agx E B n f+agx E B n g≤agx E B n (f*g):=by
 have h₁:=fyP E f
 have h₂:=fyP E g
 have h:=hEW.replicate hB n
 have ht:dim (⊥ : Ideal R)≤(List.replicate n B).length+1:=by simpa using hd
 unfold agx
 rw[←ptm h ht h₁ h₂]
 exact hJu h ht (h₁.mul h₂) (fyP E _) (ug6 E hf hg)
theorem rqn(hB:amg M)(hd:dim (⊥ : Ideal R)≤n+1)(f:R):
  0≤agx E M n f:=
 gdM ((hEW.replicate hB n).cons (fyP E _)) (by simpa using hd)
theorem separated(hd:2*m≤D)
  (p:aCN (ba8 E K D (2*m) A) M ⊥ (n+2) d)
  (hM:M≠ ⊥)(hinc:M≤ba8 E K D (2*m) A)
  (hI:kCm (ba8 E K D (2*m) A) n):
  ∃c:R,c≠0∧(∀g∈M,c∣g) ∧
   agx E (ba8 E K D (2*m) A) (n+1) c+(d 1:ℚ)≤d 0 ∧
   ∃S,tTs (aqm M c) n S ∧
    (d 0:ℚ)*(fee (ba8 E K D (2*m) A) S+(d 2:ℚ))≤(d 1:ℚ)^2:=by
 obtain⟨c,hc,hdiv,hpr⟩:=fzc hM
 let B:=ba8 E K D (2*m) A
 let N:=aqm M c
 have hN:N≠ ⊥ := fyL hM hdiv
 have hsub:N≤B:=fun _ hx=>fyM E hc (hinc hx)
 have:=p.good.2
 have:Module.Finite K N:=Submodule.finiteDimensional_of_le hsub
 have q:aCN B N ⊥ (n+2) d:=
  aCN.initial p.good p.fyA hN p.dim_le (p.agt.tTF hc hdiv) p.positive
 obtain⟨⟨f,hf⟩,ht,hz,hu⟩:=((fyT E hN).and
  (fyU q.fyA q.good q.free)).choose
 have hfree:=hpr.free ht.1
 have hstep:=hu.rank hz hf
 rw[bot_sup_eq] at hstep
 have hcap:=fyD E hd A ht.1
 refine⟨c,hc,hdiv,?_,q.second hI (fyP E _) ht.2 hcap hf hstep hfree⟩
 have hb:=hz.aFO q.dim_le
 rw[bot_sup_eq] at hb
 obtain⟨htd,hval⟩:=(q.advance hfree hb hstep).fyK
 have he:agx E B (n+1) f=(d 1:ℚ):=by
  rw[deg,htd,mixed] at hval
  rw[agx,mixed,hcap.symbol q.fyA q.good (fyP E _) q.dim_le]
  exact hval
 change agx E B (n+1) c+(d 1:ℚ)≤_
 rw[←he]
 refine(aE5 E B q.good q.dim_le hc ht.1).trans ?_
 obtain⟨h0,hm⟩:=q.fyK
 rw[deg,h0,List.replicate_succ] at hm
 exact(hJu (hEW.replicate q.good (n+1)) (by simpa using q.dim_le)
  (fyP E _) q.good (ifv E (hinc (show c*f∈M from hf)))).trans_eq hm
end
/- AtlasPrepared71 -/
section
universe uK
variable{σ ι K:Type uK} [Field K][Fintype σ]
local notation "R" => MvPolynomial σ K
variable{M N:Submodule K (MvPolynomial σ K)}{f g:MvPolynomial σ K}
variable(E:(Fin 3 ⊕ ι) ≃ σ){D w m:ℕ}{A:ι→ℕ}
variable[Fintype ι][Infinite K]{L:Type uK} [Field L][Algebra K L]
variable{φ:MvPolynomial σ K →ₐ[K] L}{n:ℕ}
abbrev fy4(K:Type uK) [Field K] (A:ι→ℕ):=
 ba8 E K 88024 28896 (fun i=>A i+1)
theorem hFj(K:Type uK)[Field K](A:ι→ℕ):amg (fy4 E K A):=
 fyC E K _ _ _
theorem srs(K:Type uK)[Field K](A:ι→ℕ)(i:σ):
  («X» i : MvPolynomial σ K) ∈ fy4 E K A :=
 ifj E (fun j=>Nat.succ_pos (A j)) Dp Dp i
theorem pwH(K:Type uK)[Field K](A:ι→ℕ):ifa (fy4 E K A):=
 ifg (ifk E) (srs E _ _)
omit [Infinite K] [Fintype ι] in
theorem pwB(K σ:Type*)[Field K][Fintype σ]:
  dim (⊥ : Ideal (MvPolynomial σ K))=Fintype.card σ:=by
 rw[dim,natDegree_affineHilbertPolynomial_bot,Nat.card_eq_fintype_card]
theorem uhe(mod:ufi φ)(hv:M≤ba8 E K 88021 28892 A)
  (G:Geometry E φ A M)(hn:Fintype.card σ=n):
  aCN (fy4 E K A) (enlarge M) ⊥ n G.p.d:=by
 subst n
 have hD:=hFj E K A
 have he:enlarge M≤fy4 E K A:=
  fyB E hv Dp Dp (fun i=>le_rfl)
 have:=hD.2
 have:Module.Finite K (enlarge M):=Submodule.finiteDimensional_of_le he
 have hn:enlarge M≠ ⊥ := by
  intro hh
  have hz:=G.p.sys.ufE
  simp[aDU,hh] at hz
 exact aCN.initial hD (pwH E K A) hn (pwB K σ).le
  (ugE (A:=fy4 E K A) mod G.nc G.p) G.p.pos
theorem uhf(mod:ufi φ)(G:Geometry E φ A M)
  (hn:Fintype.card σ=n+2):kCm (fy4 E K A) n:=by
 intro B hB
 apply ugx mod (hFj E _ _) hB (srs E K A)
 · rw[←hn];exact G.p.sys.ai0
 · rw[pwB,hn]
end
end baw.baA
end
end
section
set_option maxRecDepth 12000
noncomputable section
namespace baw.baA
section
open Finset Module MvPolynomial
open scoped Classical Pointwise
section
variable{K E L ι σ:Type*} [Field K][Field E][Field L][Algebra K E][Algebra K L]
 [Algebra E L][IsScalarTower K E L][Fintype ι]
variable{A B:Submodule K L}{d e:G ι}
/- AtlasCube71 -/
section
def ugX(d:G ι):={x:ι →₀ ℕ | ∀i,x i≤d i}
def aqf(K:Type*)[Field K](d:G ι):=restrictSupport K (ugX d)
def ugW(d:G ι):ugX d ≃ (∀i,Fin (d i+1)) where
 toFun:=fun x i=>⟨x.val i,Nat.lt_succ_iff.mpr (x.property i)⟩
 invFun:=fun f=>⟨Finsupp.equivFunOnFinite.symm (fun i=>(f i).val),
  fun i=>Nat.le_of_lt_succ (f i).isLt⟩
 left_inv:=fun x=>Subtype.ext (by ext;rfl)
 right_inv:=fun f=>by ext;rfl
theorem ug1(K:Type*)[Field K](d:G ι):
  finrank K (aqf K d)= ∏i,(d i+1):=by
 let:=Fintype.ofEquiv _ (ugW d).symm
 rw[aqf,finrank_eq_card_basis (basisRestrictSupport K _),Fintype.card_congr (ugW d)]
 simp[Fintype.card_pi]
theorem kcL(K:Type*)[Field K](d:G ι):amg (aqf K d):=by
 let:=Fintype.ofEquiv _ (ugW d).symm
 exact⟨by simp[aqf,mem_restrictSupport_iff,ugX],Module.Finite.of_basis (basisRestrictSupport K _)⟩
theorem ugY(K:Type*)[Field K](d e:G ι):
  aqf K (d+e)=aqf K d*aqf K e:=by
 have he:ugX (d+e)=ugX d+ugX e:=by
  ext x
  constructor
  · intro hx
    let y:=Finsupp.equivFunOnFinite.symm (fun i=>min (x i) (d i))
    have h:y≤x:=fun i=>min_le_left _ _
    refine Set.mem_add.mpr ⟨y,fun i=>min_le_right _ _,x-y,?_,add_tsub_cancel_of_le h⟩
    intro i
    have hi:x i≤d i+e i:=hx i
    change x i-min (x i) (d i)≤e i
    omega
  · intro hx
    obtain⟨u,hu,v,hv,rfl⟩:=Set.mem_add.mp hx
    exact fun i=>add_le_add (hu i) (hv i)
 rw[aqf,he,restrictSupport_add];rfl
theorem aAJ(K ι:Type*)[Field K][Fintype ι]:aqf K (0:G ι)=1:=by
 have he:ugX (0:G ι)=0:=by
  ext x
  exact⟨fun h=>Finsupp.ext fun i=>Nat.eq_zero_of_le_zero (h i),by rintro rfl i;exact le_rfl⟩
 rw[aqf,he]
 simp
def ugV(K:Type*)[Field K](i:ι):=aqf K (dVs i)
theorem ug0(K:Type*)[Field K](d:G ι):
  d4m (ugV K) d=aqf K d:=by
 have hh (s:Finset ι):
   d4m (ugV K) (∑i∈s,d i•dVs i)=aqf K (∑i∈s,d i•dVs i):=by
  induction s using Finset.induction_on with
  | empty=>rw[sum_empty,uc0,aAJ]
  | @insert i s hi ih=>
   rw[sum_insert hi,ucY,ugY,ih]
   congr 1
   generalize d i=a
   induction a with
   | zero=>rw[zero_smul,uc0,aAJ]
   | succ a ih=>rw[succ_nsmul,ucY,ugY,ih,ucZ];rfl
 simpa only[sa9] using hh univ
omit [Fintype ι] in
theorem ugZ(f:MvPolynomial ι K):∃d:G ι,f∈aqf K d:=by
 refine⟨fun i=>f.support.sup (fun a=>a i),?_⟩
 exact(mem_restrictSupport_iff K).mpr fun a ha i=>le_sup (f:=fun e=>e i) ha
theorem ug2(K:Type*)[Field K](i:ι):
  ugV K i=Submodule.span K ({1,MvPolynomial.X i}:Set (MvPolynomial ι K)):=by
 apply le_antisymm
 · intro f hf
   rw[as_sum f]
   apply Submodule.sum_mem
   intro a ha
   have h:∀j,a j≤dVs i j:=(mem_restrictSupport_iff K).mp hf ha
   have he:a=0∨a=Finsupp.single i 1:=by
    have h₀ (j:ι) (hne:j≠i):a j=0:=
     Nat.eq_zero_of_le_zero (by simpa[dVs,hne] using h j)
    have hi:a i≤1:=by simpa[dVs] using h i
    rcases Nat.eq_zero_or_pos (a i) with hz|hp
    · left;ext j
      by_cases hj:j=i
      · simp[hj,hz]
      · simp[h₀ j hj]
    · right;ext j
      by_cases hj:j=i
      · simp[hj];omega
      · simp[h₀ j hj,Ne.symm hj]
   have hs:monomial a (1:K)∈({1,MvPolynomial.X i}:Set (MvPolynomial ι K)):=by
    rcases he with rfl|rfl
    · simp
    · exact Set.mem_insert_of_mem _ rfl
   simpa only[MvPolynomial.smul_monomial,smul_eq_mul,mul_one] using
    Submodule.smul_mem _ (f.coeff a) (Submodule.subset_span hs)
 · refine Submodule.span_le.mpr ?_
   rintro f (rfl|h)
   · exact(kcL K _).1
   · obtain rfl:f=MvPolynomial.X i:=h
     refine(monomial_mem_restrictSupport K).mpr (.inl ?_)
     intro j
     by_cases hj:j=i
     · simp[hj,dVs]
     · simp[dVs,hj]
end
/- AtlasTensor71 -/
section
variable{κ γ:Type*} [Fintype κ][Fintype γ]
theorem uha{R S:Type*} [CommRing R][CommRing S][Algebra K R][Algebra K S]
  (V:ι→ Submodule K R)(f:R →ₐ[K] S)(d:G ι):
  (d4m V d).map f.toLinearMap=d4m (fun i=>(V i).map f.toLinearMap) d:=by
 suffices ∀t:Finset ι,(∏i∈t,V i^d i:Submodule K R).map f.toLinearMap =
   ∏i∈t,((V i).map f.toLinearMap)^d i from this univ
 intro t
 induction t using Finset.induction_on with
 | empty=>rw[prod_empty,prod_empty,Submodule.map_one]
 | @insert i t hi ih=>rw[prod_insert hi,prod_insert hi,Submodule.map_mul,Submodule.map_pow,ih]
theorem uhl{x:κ→E}{y:γ→ L}
  (hx:LinearIndependent K x)(hy:LinearIndependent E y):
  LinearIndependent K (fun a:γ×κ=>algebraMap E L (x a.2)*y a.1):=by
 rw[Fintype.linearIndependent_iff]
 intro f h a
 let g:=fun i=> ∑j,f (i,j)•x j
 have hg: ∑i,g i•y i=0:=by
  rw[Fintype.sum_prod_type] at h
  simp only[g,Algebra.smul_def,map_sum,Finset.sum_mul] at h ⊢
  simpa only[IsScalarTower.algebraMap_apply K E L,map_mul,mul_assoc] using h
 have hg':=Fintype.linearIndependent_iff.mp hy g hg a.1
 exact Fintype.linearIndependent_iff.mp hx (fun j=>f (a.1,j)) hg' a.2
omit [Fintype κ] in
theorem ugI(A:Submodule K L)(v:Module.Basis κ K A):
  Submodule.span K (Set.range (fun i=>(v i).val))=A:=by
 have h:=congrArg (Submodule.map A.subtype) v.span_eq
 rw[Submodule.map_span,←Set.range_comp,Submodule.map_subtype_top] at h
 exact h
theorem uhm(M:Submodule K E)[Module.Finite K M]
  {y:γ→ L}(hy:LinearIndependent E y):
  finrank K (M.map (IsScalarTower.toAlgHom K E L).toLinearMap*Submodule.span K (Set.range y):
   Submodule K L)=Fintype.card γ*finrank K M:=by
 let v:=Module.finBasis K M
 let x:=fun i=>(v i).val
 have hx:LinearIndependent K x:=v.linearIndependent.map' M.subtype
  (LinearMap.ker_eq_bot.mpr M.injective_subtype)
 have hs:=finrank_span_eq_card (uhl hx hy)
 rw[Fintype.card_prod,Fintype.card_fin] at hs
 have he:Set.range (fun a:γ×Fin (finrank K M)=>
   algebraMap E L (x a.2)*y a.1) =
   (IsScalarTower.toAlgHom K E L).toLinearMap '' Set.range x*Set.range y:=by
  ext z
  constructor
  · rintro ⟨⟨i,j⟩,rfl⟩
    exact Set.mem_mul.mpr ⟨_,⟨x j,⟨j,rfl⟩,rfl⟩,_,⟨i,rfl⟩,rfl⟩
  · intro hz
    obtain⟨_,⟨_,⟨j,rfl⟩,rfl⟩,_,⟨i,rfl⟩,rfl⟩:=Set.mem_mul.mp hz
    exact⟨(i,j),rfl⟩
 rw[he,←Submodule.span_mul_span,←Submodule.map_span,show Submodule.span K (Set.range x)=M
  from ugI M v] at hs
 exact hs
end
end
section
variable{K E L ι σ:Type} [Field K][Field E][Field L][Algebra K E][Algebra K L]
 [Algebra E L][IsScalarTower K E L][Fintype ι]
variable{A B:Submodule K L}{d e:G ι}
/- AtlasFractions71 -/
section
variable{V:ι→ Submodule K L}{θ:MvPolynomial ι K →ₐ[K] E}{x y:L}
def rYG(θ:MvPolynomial ι K →ₐ[K] E)(L:Type)[Field L][Algebra K L]
  [Algebra E L][IsScalarTower K E L]:=(IsScalarTower.toAlgHom K E L).comp θ
def seed(θ:MvPolynomial ι K →ₐ[K] E)(L:Type)[Field L][Algebra K L]
  [Algebra E L][IsScalarTower K E L](i:ι):=
 (ugV K i).map (rYG θ L).toLinearMap
theorem uhh(θ:MvPolynomial ι K →ₐ[K] E)(i:ι):amg (seed θ L i):=by
 have:=(kcL K (dVs i)).2
 exact⟨⟨1,(kcL K (dVs i)).1,map_one (rYG θ L)⟩,by unfold seed ugV;infer_instance⟩
theorem uhj(θ:MvPolynomial ι K →ₐ[K] E)(d:G ι):
  d4m (seed θ L) d=(aqf K d).map (rYG θ L).toLinearMap:=by
 rw[←ug0,uha];rfl
theorem uhi(θ:MvPolynomial ι K →ₐ[K] E)(f:MvPolynomial ι K):
  ∃d:G ι,algebraMap E L (θ f)∈d4m (seed θ L) d:=by
 obtain⟨d,hd⟩:=ugZ f
 rw[show algebraMap E L (θ f)=rYG θ L f from rfl]
 exact⟨d,by rw[uhj];exact Submodule.mem_map_of_mem hd⟩
def aNC(V:ι→ Submodule K L)(B:Submodule K L)(x:L):=
 ∃d, ∃a∈d4m V d,a≠0∧a*x∈ag9 V B d
theorem aNC.base(h:x∈B):aNC V B x:=by
 refine⟨0,1,?_,one_ne_zero,?_⟩
 · rw[uc0];exact Submodule.one_le.mp le_rfl
 · rwa[ag9,uc0,one_mul,one_mul]
theorem aNC.add(hx:aNC V B x)(hy:aNC V B y):aNC V B (x+y):=by
 obtain⟨d,a,ha,ha0,hax⟩:=hx
 obtain⟨e,b,hb,hb0,hby⟩:=hy
 refine⟨d+e,a*b,ucw ha hb,mul_ne_zero ha0 hb0,?_⟩
 rw[mul_add,mul_assoc,mul_assoc,mul_left_comm a b x]
 exact Submodule.add_mem _ (add_comm e d ▸ uc8 hb hax) (uc8 ha hby)
theorem aNC.smul(hm:ufi θ)(hx:aNC (seed θ L) B x)
  (r:E):aNC (seed θ L) B (r•x):=by
 obtain⟨d,c,hc,hc0,hcx⟩:=hx
 obtain⟨a,b,hb,rfl⟩:=hm.generate r
 obtain⟨u,hu⟩:=uhi (L:=L) θ a
 obtain⟨v,hv⟩:=uhi (L:=L) θ b
 have h0:algebraMap E L (θ b)≠0:=(map_ne_zero_iff _ (algebraMap E L).injective).mpr hb
 have ht:=fun i=>(uhh (L:=L) θ i).1
 refine⟨(u⊔v)+d,_,ucw (udX ht (le_sup_right:v≤u⊔v) hv) hc,
  mul_ne_zero h0 hc0,?_⟩
 rw[Algebra.smul_def,map_div₀,mul_mul_mul_comm,mul_div_cancel₀ _ h0]
 exact uc8 (udX ht (le_sup_left:u≤u⊔v) hu) hcx
theorem ugR (hm : ufi θ) (hx : x ∈ «over» E B) :
  aNC (seed θ L) B x:=by
 induction hx using Submodule.span_induction with
 | mem y hy=>exact aNC.base hy
 | zero=>exact aNC.base (B.zero_mem)
 | add _ _ _ _ h₁ h₂=>exact h₁.add h₂
 | smul r _ _ h=>exact h.smul hm r
theorem t9J(s:Set L)(hs:s.Finite)(h:∀x∈s,aNC V B x):
  ∃d, ∃a∈d4m V d,a≠0∧ ∀x∈s,a*x∈ag9 V B d:=by
 induction s,hs using Set.Finite.induction_on with
 | empty=>exact⟨0,1,by rw[uc0];exact Submodule.one_le.mp le_rfl,one_ne_zero,by simp⟩
 | @insert x s _ _ ih=>
  obtain⟨d,a,ha,ha0,hax⟩:=h x (by simp)
  obtain⟨e,b,hb,hb0,hby⟩:=ih (fun y hy=>h _ (Set.mem_insert_of_mem _ hy))
  refine⟨d+e,a*b,ucw ha hb,mul_ne_zero ha0 hb0,?_⟩
  intro y hy
  rcases Set.mem_insert_iff.mp hy with rfl|hh
  · rw[mul_comm a b,mul_assoc,add_comm d]
    exact uc8 hb hax
  · rw[mul_assoc]
    exact uc8 ha (hby y hh)
theorem ugS (hm : ufi θ) [Module.Finite K A] (h : «over» E A ≤ «over» E B) :
  ∃e, ∃c:L,c≠0∧ ∀x∈A,c*x∈ag9 (seed θ L) B e:=by
 obtain⟨s,hs,eq⟩:=Submodule.fg_def.mp (Submodule.FG.of_finite (N:=A))
 obtain⟨e,c,_,hc,hh⟩:=t9J s hs (fun x hx=>
  ugR hm (h (rYJ E (show x∈A from eq ▸ Submodule.subset_span hx))))
 have hi:A≤(ag9 (seed θ L) B e).comap (LinearMap.mulLeft K c):=by
  rw[←eq]
  exact Submodule.span_le.mpr (fun _ hx=>hh _ hx)
 exact⟨e,c,hc,fun _ hx=>hi hx⟩
end
/- AtlasSeedDegree71 -/
section
variable{V:ι→ Submodule K L}{θ:MvPolynomial ι K →ₐ[K] E}
def size(V:ι→ Submodule K L)(A:Submodule K L)(d:G ι):ℤ:=
 finrank K (ag9 V A d)
omit [Fintype ι] in
theorem uhk(l:List ι)(f:G ι→ℤ)(e d:G ι):
  steps l (fun x=>f (x+e)) d=steps l f (d+e):=by
 induction l generalizing f with
 | nil=>rfl
 | cons i l ih=>
  rw[steps,steps,show step i (fun x=>f (x+e))=fun x=>step i f (x+e) by
   funext x;rw[step,step,add_right_comm],ih]
theorem size_le[Infinite K] [∀i,Module.Finite K (V i)][Module.Finite K A]
  [Module.Finite K B]{c:L}(hc:c≠0)(hh:∀x∈A,c*x∈ag9 V B e)
  (l:List ι):c6V (fun d=>steps l (size V A) d≤ steps l (size V B) (d+e)):=by
 have hp:=ucJ V (bot_le:(⊥ : Ideal L)≤ ⊤) (g:=c) (by trivial) hh l
 have ht (C:Submodule K L) [Module.Finite K C]:col (⊤ : Ideal L) C=0:=by
  rw[ucz,Submodule.restrictScalars_top,inf_top_eq,sub_self]
 have h₀ (C:Submodule K L) [Module.Finite K C]:col (⊥ : Ideal L) C=finrank K C:=by
  rw[ucz,Submodule.restrictScalars_bot,inf_bot_eq];simp
 have he:(fun d=>col (⊥ : Ideal L) (ag9 V (ag9 V B e) d))=fun d=>size V B (d+e):=by
  funext d
  rw[h₀,size,ag9,ag9,ag9,ucY,mul_assoc]
 have hq:(fun d=>col (⊥ : Ideal L) (ag9 V A d))=size V A:=
  funext fun d=>h₀ _
 simp only[ht,sub_zero,(NZ.bot hc).colon,udj,sub_nonneg] at hp
 rw[he,hq] at hp
 simpa only[uhk] using hp
def a6o(s:Finset ι)(n:ℕ)(d:G ι):ℤ:=n * ∏i∈s,((d i:ℤ)+1)
omit [Fintype ι] in
theorem ugU(i:ι)(s:Finset ι)(hi:i∉s)(n:ℕ):
  step i (a6o (insert i s) n)=a6o s n:=by
 funext d
 simp only[step,a6o,prod_insert hi,Pi.add_apply]
 have he:(∏j∈s,((↑(d j+dVs i j):ℤ)+1))= ∏j∈s,((d j:ℤ)+1):=by
  exact prod_congr rfl (fun j hj=>by simp[dVs,show j≠i by rintro rfl;contradiction])
 rw[he]
 simp[dVs]
 ring
theorem ugT(l:List ι)(hl:l.Nodup)(n:ℕ)(d:G ι):
  steps l (a6o l.toFinset n) d=n:=by
 induction l with
 | nil=>simp[steps,a6o]
 | cons i l ih=>
  rw[List.toFinset_cons,steps,ugU i l.toFinset (by simpa using (List.nodup_cons.mp hl).1)]
  exact ih (List.nodup_cons.mp hl).2
theorem ug7(hm:ufi θ){γ:Type} [Fintype γ]{y:γ→ L}
  (hy:LinearIndependent E y):
  size (seed θ L) (Submodule.span K (Set.range y))=a6o univ (Fintype.card γ):=by
 funext d
 have h:=(kcL K d).2
 let M:=(aqf K d).map θ.toLinearMap
 have he:d4m (seed θ L) d=M.map (IsScalarTower.toAlgHom K E L).toLinearMap:=by
  rw[uhj]
  unfold M
  rw[←Submodule.map_comp]
  rfl
 have hh:finrank K M= ∏i,(d i+1):=
  (Submodule.equivMapOfInjective θ.toLinearMap hm.injective _).symm.finrank_eq.trans (ug1 K d)
 have:Module.Finite K M:=by unfold M;infer_instance
 rw[size,ag9,he,uhm M hy,hh,a6o]
 push_cast
 rfl
def ug4(ι:Type)[Fintype ι]:=(Finset.univ:Finset ι).toList
theorem uhg[Infinite K](hm:ufi θ)(A:Submodule K L)[Module.Finite K A]:
  c6V (fun d => steps (ug4 ι) (size (seed θ L) A) d = finrank E («over» E A)) := by
 let b := Module.finBasis E («over» E A)
 let y:=fun i=>(b i).val
 let U:=Submodule.span K (Set.range y)
 have hU:Module.Finite K U:=Module.Finite.iff_fg.mpr (Submodule.fg_span (Set.finite_range _))
 have hs : «over» E U = «over» E A := by
  unfold U
  rw [«over»,Submodule.span_span_of_tower]
  exact ugI («over» E A) b
 have hy:LinearIndependent E y:=b.linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr
  («over» E A).injective_subtype)
 have ht (d : G ι) : steps (ug4 ι) (size (seed θ L) U) d = finrank E («over» E A) := by
  unfold U
  rw[ug7 hm hy,Fintype.card_fin]
  simpa [ug4] using ugT (ug4 ι) (Finset.nodup_toList _) (finrank E («over» E A)) d
 have:∀i,Module.Finite K (seed θ L i):=fun i=>(uhh _ i).2
 obtain⟨e,c,hc,h⟩:=ugS hm hs.le
 obtain⟨g,x,hx,r⟩:=ugS hm hs.ge
 obtain⟨a,ha⟩:=size_le hc h (ug4 ι)
 obtain⟨j,hj⟩:=size_le hx r (ug4 ι)
 refine⟨(a+e)⊔j,?_⟩
 intro d hd
 obtain⟨h₁,h₂⟩:=sup_le_iff.mp hd
 have hh:a≤d-e:=fun i=>Nat.le_sub_of_add_le (h₁ i)
 have he:e≤d:=fun i=>(Nat.le_add_left _ _).trans (h₁ i)
 have h₀:steps (ug4 ι) (size (seed θ L) U) (d-e) ≤
   steps (ug4 ι) (size (seed θ L) A) (d-e+e):=ha (d-e) hh
 rw[ht,show d-e+e=d from funext fun i=>Nat.sub_add_cancel (he i)] at h₀
 exact le_antisymm ((hj _ h₂).trans_eq (ht (d+g))) h₀
end
end
end
/- AtlasChange71 -/
section
open Finset Module abk.Geometry
open scoped Classical Pointwise
variable{K E L ι σ τ R S:Type} [Field K][Field E][Field L][Algebra K E][Algebra K L]
 [Algebra E L][IsScalarTower K E L][Fintype ι][CommRing R][CommRing S][Algebra K R]
 [Algebra E S][Algebra K S][IsScalarTower K E S]
variable{A B:Submodule K R}{V:ι→ Submodule K R}
def fyZ(E:Type)[Field E][Algebra K E][Algebra E S][IsScalarTower K E S]
  (π:R →ₐ[K] S)(A:Submodule K R):=
 Submodule.span E (A.map π.toLinearMap:Set S)
variable(E)(π:R →ₐ[K] S)
theorem ugM(A B:Submodule K R):
  fyZ E π (A*B)=fyZ E π A*fyZ E π B:=by
 unfold fyZ
 rw[Submodule.map_mul]
 conv_rhs=>rw[Submodule.span_mul_span,←Submodule.span_span_of_tower K E,
  ←Submodule.span_mul_span,Submodule.span_eq,Submodule.span_eq]
theorem ugN:fyZ E π 1=1:=by
 unfold fyZ
 rw[Submodule.map_one,Submodule.one_eq_span,Submodule.span_span_of_tower,Submodule.one_eq_span]
theorem ugP(A:Submodule K R)(n:ℕ):
  fyZ E π (A^n)=fyZ E π A^n:=by
 induction n with
 | zero=>rw[pow_zero,pow_zero,ugN]
 | succ n ih=>rw[pow_succ,ugM,ih,pow_succ]
theorem ugO(V:ι→ Submodule K R)(d:G ι):
  fyZ E π (d4m V d)=d4m (fun i=>fyZ E π (V i)) d:=by
 suffices ∀t:Finset ι,fyZ E π (∏i∈t,V i^d i) =
   ∏i∈t,(fyZ E π (V i))^d i from this univ
 intro t
 induction t using Finset.induction_on with
 | empty=>rw[prod_empty,prod_empty,ugN]
 | @insert i t hi ih=>rw[prod_insert hi,prod_insert hi,ugM,ugP,ih]
theorem fyF{x:R}(hx:x∈A):π x∈fyZ E π A:=
 Submodule.subset_span (show π x∈A.map π.toLinearMap from Submodule.mem_map_of_mem hx)
instance ugL [Module.Finite K A]:Module.Finite E (fyZ E π A):=by
 obtain⟨s,hs,eq⟩:=Submodule.fg_def.mp (Submodule.FG.of_finite (N:=A.map π.toLinearMap))
 unfold fyZ
 rw[←eq,Submodule.span_span_of_tower]
 exact Module.Finite.iff_fg.mpr (Submodule.fg_span hs)
theorem amg.rSJ(h:amg A):amg (fyZ E π A):=by
 have:=h.2
 exact⟨by simpa only[map_one] using fyF E π h.1,inferInstance⟩
theorem ugQ(s:Set R):
  fyZ E π (Submodule.span K s)=Submodule.span E (π '' s):=by
 rw[fyZ,Submodule.map_span,Submodule.span_span_of_tower];rfl
end
end baw.baA
end
end
end
end
section
/- Products of two-dimensional spaces control many sections in one step. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
noncomputable section
namespace a6D.Sections
section
open Module Submodule Finset
open scoped Classical
variable{K R T ι:Type*} [Field K][CommRing R][IsDomain R][Algebra K R]
variable[CommRing T][Algebra K T]
variable{U V A B:Submodule K R}{s:Finset ι}
private theorem tTV(A:Submodule K R)[Module.Finite K A](f:R →ₗ[K] T):
  finrank K (A.map f)+finrank K (A⊓LinearMap.ker f:Submodule K R)=finrank K A:=by
 have h:=(f.domRestrict A).finrank_range_add_finrank_ker
 rw[LinearMap.range_domRestrict,(A.equivSubtypeMap _).finrank_eq] at h
 have he:(LinearMap.ker (f.domRestrict A)).map A.subtype=A⊓LinearMap.ker f:=by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact⟨y.property,hy⟩
  · rintro ⟨h₁,h₂⟩
    exact⟨⟨x,h₁⟩,h₂,rfl⟩
 rwa[he] at h
theorem step[Module.Finite K V](g:R)(φ:R →ₐ[K] T)
  (hne:g≠0)(h:φ g=0)(f:U≤V)(j:∀x∈U,g*x∈V):
  finrank K U+finrank K (U.map φ.toLinearMap)≤finrank K V:=by
 have hu:U.map (LinearMap.mulLeft K g)≤V⊓LinearMap.ker φ.toLinearMap:=by
  rintro _ ⟨x,hx,rfl⟩
  refine⟨j x hx,?_⟩
  change φ (g*x)=0
  rw[map_mul,h,zero_mul]
 have hf:Function.Injective (LinearMap.mulLeft K g):=fun _ _ e=>mul_left_cancel₀ hne e
 have hr:=(U.equivMapOfInjective (LinearMap.mulLeft K g) hf).finrank_eq
 have hm:=Submodule.finrank_mono hu
 have hl:=Submodule.finrank_mono (Submodule.map_mono (f:=φ.toLinearMap) f)
 have hc:=tTV V φ.toLinearMap
 omega
def two(K:Type*)[Field K][Algebra K R](x:R):Submodule K R:=
 1⊔span K {x}
theorem tT6(x:R):(two K x).FG:=
 (Submodule.fg_of_isUnit isUnit_one).sup (fg_span_singleton x)
theorem product(s:Finset ι)(g:ι→R)(φ:ι→R →ₐ[K] T)
  (hne:∀i∈s,g i≠0)(h:∀i∈s,φ i (g i)=0)
  [Module.Finite K U]:
  let M:=(∏i∈s,two K (g i))*U
  U≤M∧M.FG ∧
   finrank K U + ∑i∈s,finrank K (U.map (φ i).toLinearMap)≤finrank K M:=by
 induction s using Finset.induction_on with
 | empty=>
  dsimp
  rw[one_mul]
  exact⟨le_rfl,FG.of_finite,le_rfl⟩
 | @insert i s hi ih=>
  dsimp
  rw[prod_insert hi,sum_insert hi,mul_assoc]
  let N:=(∏j∈s,two K (g j))*U
  obtain⟨hU,hN,hf⟩:=ih (fun j hj=>hne j (mem_insert_of_mem hj))
   (fun j hj=>h j (mem_insert_of_mem hj))
  have:Module.Finite K N:=Module.Finite.iff_fg.mpr hN
  have hg:(two K (g i)*N).FG:=(tT6 _).mul hN
  have:Module.Finite K ↥(two K (g i)*N):=Module.Finite.iff_fg.mpr hg
  have he:N≤two K (g i)*N:=by
   intro x hx
   have hm:(1:R)∈two K (g i):=Submodule.one_le.mp le_sup_left
   simpa only[one_mul] using Submodule.mul_mem_mul hm hx
  have hin:span K {g i}≤two K (g i):=le_sup_right
  have hp:∀x∈N,g i*x∈two K (g i)*N:=
   fun x hx=>Submodule.mul_mem_mul (hin (mem_span_singleton_self _)) hx
  refine⟨hU.trans he,hg,?_⟩
  rw[add_left_comm,add_comm]
  exact(Nat.add_le_add hf (Submodule.finrank_mono
   (Submodule.map_mono (f:=(φ i).toLinearMap) hU))).trans
    (step (g i) (φ i) (hne i (mem_insert_self ..)) (h i (mem_insert_self ..)) he hp)
end
section
open Module Submodule Finset baw
open scoped Classical
variable{K R T ι:Type*} [Field K][CommRing R][IsDomain R][Algebra K R]
variable[CommRing T][Algebra K T]
variable{U V A B:Submodule K R}{s:Finset ι}
theorem tT0(φ:ι→R →ₐ[K] T)(g:ι→R)(m:ℕ)
  (hne:∀i∈s,g i≠0)(h:∀i∈s,φ i (g i)=0)
  [Module.Finite K U]:
  let M:=(∏i∈s,two K (g i))^m*U
  U≤M∧M.FG ∧
   finrank K U+m * ∑i∈s,finrank K (U.map (φ i).toLinearMap)≤finrank K M:=by
 induction m with
 | zero=>
  dsimp
  rw[pow_zero,one_mul,zero_mul,add_zero]
  exact⟨le_rfl,FG.of_finite,le_rfl⟩
 | succ m ih=>
  dsimp
  rw[pow_succ',mul_assoc,Nat.succ_mul,←add_assoc]
  let N:=(∏i∈s,two K (g i))^m*U
  obtain⟨hu,hN,hg⟩:=ih
  have:Module.Finite K N:=Module.Finite.iff_fg.mpr hN
  obtain⟨hl,hf,hr⟩:=product s g φ (U:=N) hne h
  refine⟨hu.trans hl,hf,(Nat.add_le_add hg ?_).trans hr⟩
  exact Finset.sum_le_sum fun i _=>Submodule.finrank_mono
   (Submodule.map_mono (f:=(φ i).toLinearMap) hu)
theorem tT1(f:Table)(n D k t:ℕ)
  (hf:∀i j,k≤ i→k≤j→delta 1 n f i j=D):
  Coeff (fun j=>f (k+t) j-f k j) n (t*(D:ℤ)):=by
 have eqn (m j:ℕ):
   diff^[m] (fun j=>f (k+t) j-f k j) j=delta 0 m f (k+t) j-delta 0 m f k j:=by
  induction m generalizing j with
  | zero=>rfl
  | succ m ih=>
   rw[Function.iterate_succ_apply',diff,ih,ih,tTX]
   simp only[baw.col]
   omega
 refine⟨k,fun j hj=>(eqn n j).trans ?_⟩
 clear eqn
 induction t with
 | zero=>simp
 | succ t ih=>
  have h:=hf (k+t) j (by omega) hj
  rw[tTW,row] at h
  rw[show k+t.succ=k+t+1 by omega,Nat.cast_succ,add_mul,one_mul]
  omega
def aAd(A B:Submodule K R):Table:=
 fun i j=>finrank K ↥(A^i*B^j)
theorem tT5[Module.Finite K A][Module.Finite K B]
  (φ:ι→R →ₐ[K] T)(g:ι→R)(a b n D k:ℕ)
  (hne:∀i∈s,g i≠0)(h:∀i∈s,φ i (g i)=0)
  (hA:(1:R)∈A)(hab:(∏i∈s,two K (g i))^a≤A^b)
  (hF:∀i j,k≤ i→k≤j→delta 1 n (aAd A B) i j=D)
  (w:ι→ℕ)
  (pad:∀j, ∀i∈s,w i*j^n≤finrank K ((B^j:Submodule K R).map (φ i).toLinearMap)):
  n.factorial*(a * ∑i∈s,w i)≤b*D:=by
 have hh:=tT1 _ _ _ _ b hF
 have hh':=tTY (a * ∑i∈s,w i) n
 suffices hcomp:∀j:ℕ,((a * ∑i∈s,w i:ℕ):ℤ)*j^n ≤
   aAd A B (k+b) j-aAd A B k j by
  exact_mod_cast hh'.compare hh ⟨0,fun j _=>hcomp j⟩
 intro j
 let U:=A^k*B^j
 have hA':A.FG:=FG.of_finite
 have hB':B.FG:=FG.of_finite
 have:Module.Finite K U:=Module.Finite.iff_fg.mpr ((hA'.pow k).mul (hB'.pow j))
 have:Module.Finite K ↥(A^(k+b)*B^j):=
  Module.Finite.iff_fg.mpr ((hA'.pow (k+b)).mul (hB'.pow j))
 have ha:(1:R)∈A^k:=by
  simpa only[one_pow] using A.pow_mem_pow hA k
 have he:B^j≤U:=by
  intro x hx
  simpa only[one_mul] using Submodule.mul_mem_mul ha hx
 have hp:(∏i∈s,two K (g i))^a*U≤A^(k+b)*B^j:=by
  rw[Nat.add_comm k,pow_add,mul_assoc]
  exact Submodule.mul_le.mpr fun _ hx _ hy=>Submodule.mul_mem_mul (hab hx) hy
 have hw:(∑i∈s,w i)*j^n≤ ∑i∈s,finrank K (U.map (φ i).toLinearMap):=by
  rw[Finset.sum_mul]
  exact Finset.sum_le_sum fun i hi=>(pad j i hi).trans
   (Submodule.finrank_mono (Submodule.map_mono (f:=(φ i).toLinearMap) he))
 have hv:=(tT0 φ g a (U:=U) hne h).2.2.trans (Submodule.finrank_mono hp)
 have hq:=(Nat.add_le_add_left (Nat.mul_le_mul_left a hw) (finrank K U)).trans hv
 rw[←Nat.mul_assoc,Nat.add_comm] at hq
 unfold aAd
 apply le_sub_iff_add_le.mpr
 exact_mod_cast hq
end
section
open Module Finset MvPolynomial baw
open scoped Classical
universe uK
variable{σ τ K L:Type uK}{ι:Type*} [Field K][Field L][Algebra K L]
variable[Fintype τ]
variable{B V:Submodule K (MvPolynomial σ K)}
variable(ord:MonomialOrder τ)(ψ:MvPolynomial τ K →ₐ[K] L)
/-- A coordinate section retains the squarefree padding in all remaining variables. -/
theorem tTZ(E:τ ↪ σ)(φ:MvPolynomial σ K →ₐ[K] MvPolynomial τ K)
  (h : ∀ j : τ, φ («X» (E j)) = «X» j) (hv : enlarge V ≤ B) :
  enlarge (V.map φ.toLinearMap)≤B.map φ.toLinearMap:=by
 have hs:φ.comp (rename E)=AlgHom.id _ _:=by
  ext j
  simp[h]
 apply fyN
 rintro _ ⟨p,hp,rfl⟩ e he
 have he' (j:σ):(e.embDomain E) j≤1:=by
  by_cases hj:j∈Set.range E
  · obtain⟨u,rfl⟩:=hj
    rw[Finsupp.embDomain_apply_self];exact he u
  · rw[Finsupp.embDomain_of_notMem_range _ _ _ hj];exact Nat.zero_le _
 refine⟨_,hv (dOn hp he'),?_⟩
 change φ (p*monomial (e.embDomain E) 1)=φ p*monomial e 1
 rw[map_mul,Finsupp.embDomain_eq_mapDomain,←rename_monomial]
 exact congrArg (fun f=>φ p*f) (DFunLike.congr_fun hs (monomial e 1))
include ord ψ in
theorem tT3[Module.Finite K V][Module.Finite K B]
  (hi:Function.Injective ψ)(E:τ ↪ σ)
  (φ:MvPolynomial σ K →ₐ[K] MvPolynomial τ K)
  (h : ∀ j : τ, φ («X» (E j)) = «X» j) (hv : enlarge V ≤ B) (q : ℕ) :
  finrank K (V.map φ.toLinearMap)*q^Fintype.card τ ≤
   finrank K ((B^q:Submodule K (MvPolynomial σ K)).map φ.toLinearMap):=by
 rw[Submodule.map_pow,←tT2 hi]
 refine tT4 ord hi (one_ne_zero:(1:L)≠0) _ ?_ q
 intro p hp e he
 rw[one_mul]
 exact Submodule.mem_map_of_mem (tTZ E φ h hv (dOn hp he))
include ord ψ in
theorem tTT{s:Finset ι}
  {A:Submodule K (MvPolynomial σ K)} [Module.Finite K A][Module.Finite K B]
  [Module.Finite K V]{d:ℕ→ℕ}{a b:ℕ}
  (hi:Function.Injective ψ)(E:ι→τ ↪ σ)
  (φ:ι→MvPolynomial σ K →ₐ[K] MvPolynomial τ K)
  (h : ∀ i ∈ s, ∀ j : τ, φ i («X» (E i j)) = «X» j) (hv : enlarge V ≤ B)
  (g:ι→MvPolynomial σ K)(hne:∀i∈s,g i≠0)
  (hz:∀i∈s,φ i (g i)=0)
  (hA:(1:MvPolynomial σ K)∈A)(hab:(∏i∈s,two K (g i))^a≤A^b)
  (hm:baw.baA.aeH A B ⊥ (Fintype.card τ+1) d):
  (Fintype.card τ).factorial*(a * ∑i∈s,finrank K (V.map (φ i).toLinearMap)) ≤
   b*d (Fintype.card τ):=by
 obtain⟨k,hk⟩:=hm 1 (Fintype.card τ) (Nat.add_comm ..)
 have he:baw.baA.a9o A B ⊥ = aAd A B:=by
  funext i j
  rw[baw.baA.a9o,baw.baA.ifo]
  rfl
 rw[he] at hk
 exact tT5 φ g a b _ _ k hne hz hA hab hk _
  (fun j i h'=>tT3 ord ψ hi (E i) (φ i) (h i h') hv j)
end
end a6D.Sections
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasScalar71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace baw.baA
section
open Finset Module abk.Geometry
open scoped Classical Pointwise
variable{K E L ι σ τ R S:Type} [Field K][Field E][Field L][Algebra K E][Algebra K L]
 [Algebra E L][IsScalarTower K E L][Fintype ι][CommRing R][CommRing S][Algebra K R]
 [Algebra E S][Algebra K S][IsScalarTower K E S]
variable{A B:Submodule K R}{V:ι→ Submodule K R}
section
variable(E)(π:R →ₐ[K] S)
theorem ssH(ψ:R →ₐ[K] L)(A:Submodule K R)[Module.Finite K A]:
  col (RingHom.ker ψ) A=finrank K (A.map ψ.toLinearMap):=by
 have he:LinearMap.ker ψ.toLinearMap=(RingHom.ker ψ).restrictScalars K:=by
  ext x;rfl
 have hi:=dUF A ψ.toLinearMap
 rw[he] at hi
 rw[ucz];omega
theorem uhG(δ:S →ₐ[E] L)(A:Submodule K R):
  (fyZ E π A).map δ.toLinearMap =
   «over» E (A.map (((δ.restrictScalars K).comp π).toLinearMap)) := by
 rw [fyZ,Submodule.map_span,«over»]
 congr 1
 ext x
 constructor
 · rintro ⟨_,⟨a,ha,rfl⟩,rfl⟩;exact⟨a,ha,rfl⟩
 · rintro ⟨a,ha,rfl⟩;exact⟨π a,⟨a,ha,rfl⟩,rfl⟩
def j4Q(K:Type)[Field K]{R:Type} [CommRing R][Algebra K R](x:R):=
 Submodule.span K ({1,x}:Set R)
theorem m6V(x:R):amg (j4Q K x):=by
 exact⟨Submodule.subset_span (by simp),Module.Finite.iff_fg.mpr (Submodule.fg_span (by simp))⟩
variable{θ:MvPolynomial ι K →ₐ[K] E}{z:ι→R}
theorem uhO(ψ:R →ₐ[K] L)
  (h:∀i,ψ (z i)=algebraMap E L (θ (MvPolynomial.X i)))(i:ι):
  (j4Q K (z i)).map ψ.toLinearMap=seed θ L i:=by
 rw[j4Q,seed,ug2,Submodule.map_span,Submodule.map_span]
 simp only[Set.image_insert_eq,Set.image_singleton,AlgHom.toLinearMap_apply,map_one,h]
 rfl
theorem uhI[Infinite K](hm:ufi θ)(ψ:R →ₐ[K] L)
  (h:∀i,ψ (z i)=algebraMap E L (θ (MvPolynomial.X i)))
  (A:Submodule K R)[Module.Finite K A]:
  c6V (fun d=>aIu ((ug4 ι).map (fun i=>j4Q K (z i))) (col (RingHom.ker ψ))
    (ag9 (fun i=>j4Q K (z i)) A d) =
   finrank E («over» E (A.map ψ.toLinearMap))) := by
 let V:=fun i=>j4Q K (z i)
 have:∀i,Module.Finite K (V i):=fun i=>(m6V (K:=K) (z i)).2
 have he:(fun d=>col (RingHom.ker ψ) (ag9 V A d)) =
   size (seed θ L) (A.map ψ.toLinearMap):=by
  funext d
  rw[ssH ψ,size,ag9,ag9,Submodule.map_mul,uha]
  have hv:(fun i=>(V i).map ψ.toLinearMap)=seed θ L:=funext (uhO E ψ h)
  rw[hv]
 have hh:=uhg hm (A.map ψ.toLinearMap)
 rw[←he,udT] at hh
 exact hh
end
/- AtlasEval71 -/
section
variable{θ:MvPolynomial ι K →ₐ[K] E}{z:ι→R}
def mWy(K:Type)[Field K]{ι R:Type} [Fintype ι][CommRing R][Algebra K R]
  (z:ι→R):=(ug4 ι).map (fun i=>j4Q K (z i))
theorem uhs(z:ι→R):hEW (mWy K z):=by
 intro D hD
 obtain⟨i,_,rfl⟩:=List.mem_map.mp hD
 exact m6V _
theorem uhq(z:ι→R):
  (mWy K z).length=Fintype.card ι:=by
 simp[mWy,ug4]
variable[Infinite K] (E)(π:R →ₐ[K] S)(δ:S →ₐ[E] L)
theorem uhE(hm:ufi θ)
  (hz:∀i,π (z i)=algebraMap E S (θ (MvPolynomial.X i)))
  (l:List (Submodule K R))(hl:hEW l)
  (A:Submodule K R)[Module.Finite K A]:
  c6V (fun d=>aIu (mWy K z ++ l) (col (RingHom.ker ((δ.restrictScalars K).comp π)))
   (ag9 (fun i=>j4Q K (z i)) A d) =
   aIu (l.map (fyZ E π)) (col (RingHom.ker δ)) (fyZ E π A)):=by
 induction l generalizing A with
 | nil=>
  have hh:∀i,((δ.restrictScalars K).comp π) (z i) =
    algebraMap E L (θ (MvPolynomial.X i)):=by
   intro i;change δ (π (z i))=_;rw[hz,AlgHom.commutes]
  simp only[List.append_nil,List.map_nil,aIu]
  rw[ssH δ,uhG]
  exact uhI E hm _ hh A
 | cons B l ih=>
  have hB:=hl B (List.mem_cons_self ..)
  have:=hB.2
  have:Module.Finite K (A*B):=
   Module.Finite.iff_fg.mpr ((Submodule.FG.of_finite (N:=A)).mul Submodule.FG.of_finite)
  have hl':hEW l:=fun _ h=>hl _ (List.mem_cons_of_mem B h)
  apply((ih hl' (A*B)).both (ih hl' A)).mp
  intro d h
  rw[udO,udP,List.map_cons,udP,
   show ag9 (fun i=>j4Q K (z i)) A d*B =
   ag9 (fun i=>j4Q K (z i)) (A*B) d from mul_assoc _ _ _,←ugM,
   ←udO,h.1,h.2]
variable{κ:Type} [Fintype κ]
theorem uhA(U:κ→ Submodule K R)(V:ι→ Submodule K R)(a:G κ)(b:G ι):
  d4m (Sum.elim U V) (Sum.elim a b)=ag9 V (d4m U a) b:=by
 rw[d4m,Fintype.prod_sum_type,ag9,d4m,d4m,mul_comm]
 rfl
theorem Valid.join{U:κ→ Submodule K R}(hu:Valid U)
  (hv:∀i,amg (V i)):Valid (Sum.elim U V):=by
 refine⟨by rintro (i|i);exact hu.1 _;exact hv _,hu.2.inc ?_⟩
 have he:(fun _:κ ⊕ ι=>(1:ℕ))=Sum.elim (fun _=>1) (fun _=>1):=by
  funext x;cases x<;>rfl
 rw[product,product,he,uhA,ag9,mul_comm]
 exact le_prod (ud2 (fun i=>(hv i).1))
end
end
section
open Finset Module MvPolynomial abk.Geometry
open scoped Classical
variable{K E L ι σ τ:Type} [Field K][Field E][Field L][Algebra K E][Algebra K L]
 [Algebra E L][IsScalarTower K E L][Fintype ι][Finite σ][Finite τ]
/- AtlasProjection71 -/
section
local notation "R" => MvPolynomial σ K
local notation "S" => MvPolynomial τ E
variable{A B:Submodule K (MvPolynomial σ K)}
variable{l:List (Submodule K (MvPolynomial σ K))}
variable{θ:MvPolynomial ι K →ₐ[K] E}{z:ι→MvPolynomial σ K}
variable{π:MvPolynomial σ K →ₐ[K] MvPolynomial τ E}
variable{I:Ideal (MvPolynomial σ K)}{J:Ideal (MvPolynomial τ E)}
theorem uhp (hl : hEW l) (h : ∀ i, ∃ j, π («X» j) = «X» i) :
  Valid (fun i=>fyZ E π (canon l i)):=by
 have h₀:=fun i=>((sso hl).1 i).rSJ E π
 have h₁:=fun i=>(h₀ i).1
 refine⟨h₀,ifg (ud2 h₁) (fun i=>ud1 h₁ none ?_)⟩
 obtain⟨j,hj⟩:=h i
 rw[←hj]
 exact fyF E π (show «X» j ∈ restrictTotalDegree σ K 1 by simp [mem_restrictTotalDegree])
variable[Infinite K]
theorem uhF(hm:ufi θ)(δ:S →ₐ[E] L)
  (hz : ∀ i, π (z i) = algebraMap E S (θ («X» i))) (h : ∀ i, ∃ j, π («X» j) = «X» i)
  (hl:hEW l)(hd:dim (RingHom.ker ((δ.restrictScalars K).comp π)) ≤
    (mWy K z ++ l).length)
  (he:dim (RingHom.ker δ)≤l.length):
  symbol (RingHom.ker ((δ.restrictScalars K).comp π)) (mWy K z ++ l) =
   symbol (RingHom.ker δ) (l.map (fyZ E π)):=by
 have:Infinite E:=Infinite.of_injective _ (algebraMap K E).injective
 let U:=canon l
 let W:=fun i=>j4Q K (z i)
 have hu:=sso hl
 have hv:=hu.join (V:=W) (fun i=>m6V _)
 have h₁:∀A∈mWy K z ++ l, ∃i,Sum.elim U W i=A:=by
  intro A hA
  rcases List.mem_append.mp hA with hA|hA
  · obtain⟨i,_,rfl⟩:=List.mem_map.mp hA
    exact⟨.inr i,rfl⟩
  · obtain⟨i,hi⟩:=ssn hA
    exact⟨.inl i,hi⟩
 have h₂:∀B∈l.map (fyZ E π), ∃i,fyZ E π (U i)=B:=by
  intro B hB
  obtain⟨A,hA,rfl⟩:=List.mem_map.mp hB
  obtain⟨i,hi⟩:=ssn hA
  exact⟨i,congrArg (fyZ E π) hi⟩
 obtain⟨k,hk⟩:=c6V.uniform (sxv hv h₁ hd)
 obtain⟨r,hr⟩:=c6V.uniform (sxv (uhp hl h) h₂
  (I:=RingHom.ker δ) (by simpa using he))
 let d:G (Option (Fin l.length)):=fun _=>k+r
 have hD:amg (d4m U d):=by
  have:∀i,Module.Finite K (U i):=fun i=>(hu.1 i).2
  exact⟨udV (fun i=>(hu.1 i).1) _,ucH _ _⟩
 have:=hD.2
 obtain⟨s,hs⟩:=(uhE E π δ hm hz l hl (d4m U d)).uniform
 let e:G ι:=fun _=>k+s
 have h₃:=hk (Sum.elim d e) (by
  rintro (i|i)
  · exact Nat.le_add_right _ _
  · exact Nat.le_add_right _ _)
 have h₄:=hr d (fun _=>Nat.le_add_left _ _)
 have h₅:=hs e (fun _=>Nat.le_add_left _ _)
 rw[uhA] at h₃
 rw[ugO] at h₅
 exact h₃.symm.trans (h₅.trans h₄)
end
/- AtlasTranscendence71 -/
section
local notation "RkPoly" => MvPolynomial σ K
local notation "S" => MvPolynomial τ E
variable{A B:Submodule K (MvPolynomial σ K)}
variable{l:List (Submodule K (MvPolynomial σ K))}
variable{θ:MvPolynomial ι K →ₐ[K] E}{z:ι→MvPolynomial σ K}
variable{π:MvPolynomial σ K →ₐ[K] MvPolynomial τ E}
variable{I:Ideal (MvPolynomial σ K)}{J:Ideal (MvPolynomial τ E)}
open Algebra
open scoped nonZeroDivisors
theorem rPr(h:I.IsPrime):
  trdeg K (RkPoly ⧸ I)=(dim I:Cardinal):=by
 let Q:=RkPoly ⧸ I
 have:IsDomain Q:=Ideal.Quotient.isDomain I
 obtain⟨d,g,hg,hfin⟩:=exists_finite_inj_algHom_of_fg K Q
 have hd:dim I=d:=by
  simpa[dim,Nat.card_fin] using
   natDegree_affineHilbertPolynomial_eq_card_of_finite_of_injective g hfin hg
 let N:=MvPolynomial (Fin d) K
 let:Algebra N Q:=g.toRingHom.toAlgebra
 let:IsScalarTower K N Q:=IsScalarTower.of_algebraMap_eq fun a=>(g.commutes a).symm
 let:FaithfulSMul N Q:=(faithfulSMul_iff_algebraMap_injective N Q).mpr hg
 let:Module.Finite N Q:=hfin
 let:Algebra.IsAlgebraic N Q:=Algebra.IsAlgebraic.of_finite N Q
 rw[hd]
 simpa[N,trdeg_eq_zero (R:=N) (A:=Q),Cardinal.mk_fin] using (trdeg_add_eq (A:=Q) K N).symm
theorem uhH(K D:Type)[Field K][CommRing D][IsDomain D][Algebra K D]:
  trdeg K (FractionRing D)=trdeg K D:=by
 let:Algebra.IsAlgebraic D (FractionRing D):=IsLocalization.isAlgebraic _ D⁰
 rw[←trdeg_add_eq K D (A:=FractionRing D),
  trdeg_eq_zero (R:=D) (A:=FractionRing D),add_zero]
theorem uhz(K ι:Type)[Field K][Fintype ι]:
  trdeg K (FractionRing (MvPolynomial ι K))=(Fintype.card ι:Cardinal):=by
 rw[uhH]
 simp
theorem uhD(hj:J.IsPrime)(π:RkPoly →ₐ[K] S)(he:trdeg K E=(Fintype.card ι:Cardinal)):
  dim (J.comap π)≤Fintype.card ι+dim J:=by
 let ψ:=((Ideal.Quotient.mkₐ E J).restrictScalars K).comp π
 let f:=Ideal.Quotient.liftₐ (J.comap π) ψ
  (fun x hx=>Ideal.Quotient.eq_zero_iff_mem.mpr hx)
 have hf:Function.Injective f:=by
  apply(injective_iff_map_eq_zero f).mpr
  intro x hx
  obtain⟨a,rfl⟩:=Ideal.Quotient.mk_surjective x
  change Ideal.Quotient.mk J (π a)=0 at hx
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  exact(Ideal.Quotient.eq_zero_iff_mem.mp hx:π a∈J)
 have ht:=trdeg_le_of_injective f hf
 rw[rPr (hj.comap π),←trdeg_add_eq K E (A:=S ⧸ J),
  rPr hj,he] at ht
 exact_mod_cast ht
variable[Infinite K]
theorem uhC(hm:ufi θ)
  (hz : ∀ i, π (z i) = algebraMap E S (θ («X» i))) (h : ∀ i, ∃ j, π («X» j) = «X» i)
  (hj:J.IsPrime)(hl:hEW l)
  (hd:dim (J.comap π)≤(mWy K z ++ l).length)
  (he:dim J≤l.length):
  mixed (J.comap π) (mWy K z ++ l)=mixed J (l.map (fyZ E π)):=by
 let D:=S ⧸ J
 let F:=FractionRing D
 let δ:S →ₐ[E] F:=(IsScalarTower.toAlgHom E D F).comp (Ideal.Quotient.mkₐ E J)
 have hk:RingHom.ker δ=J:=by
  ext a
  change algebraMap D F (Ideal.Quotient.mk J a)=0↔a∈J
  rw[map_eq_zero_iff _ (IsFractionRing.injective D F),Ideal.Quotient.eq_zero_iff_mem]
 have hp:RingHom.ker ((δ.restrictScalars K).comp π)=J.comap π:=by
  exact congrArg (fun W:Ideal S=>W.comap π) hk
 have hh:=uhF hm δ hz h hl (by rwa[hp]) (by rwa[hk])
 rw[hp,hk] at hh
 rw[mixed,mixed,hh]
theorem uhy (h : ∀ i, ∃ j, π («X» j) = «X» i) :
  ifa (fyZ E π (standard σ K)):=by
 have hA:=(ptD σ K).rSJ E π
 apply ifg hA.1
 intro i
 obtain⟨j,hj⟩:=h i
 rw[←hj]
 exact fyF E π (show «X» j ∈ restrictTotalDegree σ K 1 by simp [mem_restrictTotalDegree])
theorem uhB(hm:ufi θ)
  (hz : ∀ i, π (z i) = algebraMap E S (θ («X» i))) (h : ∀ i, ∃ j, π («X» j) = «X» i)
  (hj:J.IsPrime)(he:Algebra.trdeg K E=(Fintype.card ι:Cardinal)):
  dim (J.comap π)=Fintype.card ι+dim J:=by
 have hu:=uhD hj π he
 refine eq_of_le_of_not_lt hu ?_
 intro hh
 let A:=standard σ K
 let l:=List.replicate (dim J) A
 have hl:hEW l:=hEW.replicate (ptD σ K) _
 have hd:dim (J.comap π)<(mWy K z ++ l).length:=by
  rw[List.length_append,uhq,List.length_replicate];exact hh
 have hc:=uhC hm hz h hj hl hd.le (by simp[l])
 have:Infinite E:=Infinite.of_injective _ (algebraMap K E).injective
 have hp:=pta hj.ne_top ((ptD σ K).rSJ E π) (uhy h)
 have hf:hEW (mWy K z ++ l):=fun D hd=>
  (List.mem_append.mp hd).elim (uhs z D) (hl D)
 rw[udL hf hd,List.map_replicate] at hc
 exact(ne_of_gt hp) hc.symm
end
end
section
open Finset Module abk.Geometry MvPolynomial
/- AtlasParameter71 -/
section
open scoped Classical nonZeroDivisors
variable{K ι σ τ:Type} [Field K]
variable(e:(τ ⊕ ι) ≃ σ)
variable{I:Ideal (MvPolynomial σ K)}
variable{l:List (Submodule K (MvPolynomial σ K))}
abbrev Param(K ι:Type) [Field K]:=FractionRing (MvPolynomial ι K)
abbrev anV(K ι:Type) [Field K]:=
 IsScalarTower.toAlgHom K (MvPolynomial ι K) (Param K ι)
def uhK(K:Type)[Field K]:=
 (renameEquiv K e.symm).trans (sumAlgEquiv K τ ι)
def dIt(K:Type)[Field K]:MvPolynomial σ K →ₐ[K] MvPolynomial τ (Param K ι):=
 (mapAlgHom (anV K ι)).comp (uhK e K).toAlgHom
def swV (K : Type) [Field K] (i : ι) : MvPolynomial σ K := «X» (e (.inr i))
def independent(I:Ideal (MvPolynomial σ K)):Prop:=
 I.comap (aeval (R:=K) (swV e K))= ⊥
theorem uhM(K:Type)[Field K](i:τ):
  uhK e K («X» (e (.inl i))) = «X» i := by
 simp only[uhK,AlgEquiv.trans_apply,renameEquiv_apply,rename_X,
  Equiv.symm_apply_apply,sumAlgEquiv_X_inl]
theorem uhN(K:Type)[Field K](i:ι):
  uhK e K (swV e K i) = C («X» i) := by
 simp only[swV,uhK,AlgEquiv.trans_apply,renameEquiv_apply,rename_X,
  Equiv.symm_apply_apply,sumAlgEquiv_X_inr]
theorem uhL(f:MvPolynomial ι K):
  uhK e K (aeval (R:=K) (swV e K) f)=C f:=by
 induction f using MvPolynomial.induction_on with
 | C c=>
  rw[aeval_C,AlgEquiv.commutes,MvPolynomial.algebraMap_apply,algebraMap_eq]
 | add p q hp hq=>rw[map_add,map_add,hp,hq,map_add]
 | mul_X p i hp=>rw[map_mul,map_mul,hp,aeval_X,uhN,map_mul]
theorem tTz(K:Type)[Field K](i:τ):
  dIt e K («X» (e (.inl i))) = «X» i := by
 simp[dIt,uhM]
theorem tTA(K:Type)[Field K](i:ι):
  dIt e K (swV e K i) = algebraMap (Param K ι) _ (anV K ι («X» i)) := by
 simp[dIt,uhN,algebraMap_eq]
theorem fyV(K:Type)[Field K]:Function.Injective (dIt e K):=
 (MvPolynomial.map_injective (anV K ι).toRingHom
  (IsFractionRing.injective _ _)).comp (uhK e K).injective
attribute [local instance] MvPolynomial.algebraMvPolynomial
theorem hFc(hp:I.IsPrime)(hi:independent e I):
  (I.map (dIt e K)).IsPrime∧(I.map (dIt e K)).comap (dIt e K)=I:=by
 let M:=(MvPolynomial ι K)⁰.map (C (σ:=τ))
 let f:=uhK e K
 let g:=algebraMap (MvPolynomial τ (MvPolynomial ι K)) (MvPolynomial τ (Param K ι))
 have hf:=I.comap_map_of_bijective f f.bijective
 have hP:(I.map f).IsPrime:=Ideal.map_isPrime_of_equiv f
 have hm:Disjoint (M:Set (MvPolynomial τ (MvPolynomial ι K))) ↑(I.map f):=by
  apply Set.disjoint_left.mpr
  rintro _ ⟨a,ha,rfl⟩ ha'
  have hx:aeval (R:=K) (swV e K) a∈I:=by
   rw[←hf,Ideal.mem_comap]
   rw[show f _=_ from uhL e a]
   exact ha'
  have h₀:a∈I.comap (aeval (R:=K) (swV e K)):=hx
  rw[show _=_ from hi,Ideal.mem_bot] at h₀
  exact(mem_nonZeroDivisors_iff_ne_zero.mp ha) h₀
 have hs:=IsLocalization.isPrime_of_isPrime_disjoint M (MvPolynomial τ (Param K ι)) _ hP hm
 have ht:=IsLocalization.under_map_of_isPrime_disjoint M (MvPolynomial τ (Param K ι)) hP hm
 change (I.map (g.comp f.toRingEquiv.toRingHom)).IsPrime ∧
  (I.map (g.comp f.toRingEquiv.toRingHom)).comap (g.comp f.toRingEquiv.toRingHom)=I
 rw[←Ideal.map_map,←Ideal.comap_comap]
 refine⟨hs,?_⟩
 exact(congrArg (fun P=>Ideal.comap f P) ht).trans hf
theorem uhw(x:MvPolynomial τ (Param K ι)):
  ∃a b,dIt e K a=x*dIt e K b∧IsUnit (dIt e K b):=by
 let M:=(MvPolynomial ι K)⁰.map (C (σ:=τ))
 obtain⟨⟨a,b⟩,h⟩:=IsLocalization.surj M x
 let f:=uhK e K
 let g:=algebraMap (MvPolynomial τ (MvPolynomial ι K)) (MvPolynomial τ (Param K ι))
 refine⟨f.symm a,f.symm b,?_⟩
 change g (f (f.symm a))=x*g (f (f.symm b))∧IsUnit (g (f (f.symm b)))
 rw[f.apply_symm_apply,f.apply_symm_apply]
 exact⟨h.symm,IsLocalization.map_units _ b⟩
variable[Infinite K][Finite σ][Finite τ][Fintype ι]
theorem hE9(hp:I.IsPrime)(hi:independent e I):
  dim I=Fintype.card ι+dim (I.map (dIt e K)):=by
 obtain⟨hj,hc⟩:=hFc e hp hi
 have h:=uhB (tTS K ι) (tTA e K)
  (fun i=>⟨e (.inl i),tTz e K i⟩) hj (uhz K ι)
 rwa[hc] at h
theorem uhx(hp:I.IsPrime)(hi:independent e I)(hl:hEW l)
  (hd:dim I≤Fintype.card ι+l.length):
  mixed I (mWy K (swV e K) ++ l) =
  mixed (I.map (dIt e K)) (l.map (fyZ (Param K ι) (dIt e K))):=by
 obtain⟨hj,hc⟩:=hFc e hp hi
 have hx:=hE9 e hp hi
 have h:=uhC (tTS K ι) (tTA e K)
  (fun i=>⟨e (.inl i),tTz e K i⟩) hj hl
  (by rw[hc,List.length_append,uhq];exact hd) (by omega)
 rwa[hc] at h
end
/- AtlasSeed71 -/
section
open scoped Classical
variable{K ι σ τ:Type} [Field K]
variable{I:Ideal (MvPolynomial σ K)}
variable{l:List (Submodule K (MvPolynomial σ K))}
theorem mGP(e:(τ ⊕ ι) ≃ σ)(K:Type)[Field K]:
  aeval (R:=K) (swV e K)=rename (fun i=>e (.inr i)):=by
 ext i
 rw[aeval_X,rename_X];rfl
theorem ssD{F:Type} [CommRing F][IsDomain F][Algebra K F][IsAlgClosed K]
  {x:F}(ha:IsAlgebraic K x):∃a:K,x=algebraMap K F a:=by
 have hi:=ha.isIntegral
 have hq:(minpoly K x).leadingCoeff=1:=minpoly.monic hi
 have h:=IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible hi)
 have ht:=minpoly.aeval K x
 rw[Polynomial.eq_X_add_C_of_degree_eq_one h,hq,Polynomial.C_1,one_mul,Polynomial.aeval_add,
  Polynomial.aeval_X,Polynomial.aeval_C,add_eq_zero_iff_eq_neg] at ht
 exact⟨_,ht.trans (map_neg _ _).symm⟩
theorem sw4[IsAlgClosed K](e:(τ ⊕ Fin 1) ≃ σ)(hp:I.IsPrime)
  (hn:∀a:K,swV e K 0-C a∉I):independent e I:=by
 let φ:=Ideal.Quotient.mkₐ K I
 have ht:AlgebraicIndependent K (fun i=>φ (swV e K i)):=by
  rw[algebraicIndependent_singleton_iff 0]
  intro ha
  obtain⟨a,he⟩:=ssD ha
  apply hn a
  rw[←Ideal.Quotient.eq_zero_iff_mem,map_sub,sub_eq_zero]
  exact he
 have he:φ.comp (aeval (R:=K) (swV e K)) =
   aeval (R:=K) (fun i=>φ (swV e K i)):=by
  ext i
  rw[AlgHom.comp_apply,aeval_X,aeval_X]
 refine bot_unique (fun f hf=>Ideal.mem_bot.mpr (ht ?_))
 rw[map_zero,←he,AlgHom.comp_apply]
 exact Ideal.Quotient.eq_zero_iff_mem.mpr hf
theorem uhJ[Fintype ι](E:(Fin 3 ⊕ ι) ≃ σ)(K:Type)[Field K](i:ι):
  ba8 E K 0 0 (dVs i) = j4Q K («X» (rqv E i) : MvPolynomial σ K) := by
 let _:=Fintype.ofEquiv (Fin 3 ⊕ ι) E
 have he:box E 0 0 (dVs i)=ugX (dVs (rqv E i)):=by
  ext a
  constructor
  · rintro ⟨hd,_,ha⟩ j
    obtain⟨k,rfl⟩:=E.surjective j
    cases k with
    | inl k=>
     change a (rqG E k)≤_
     have:k=0∨k=1∨k=2:=by omega
     rcases this with rfl|rfl|rfl<;>omega
    | inr k=>simpa[dVs,rqv] using ha k
  · intro h
    have h₁:∀k,a (rqG E k)=0:=fun k=>Nat.eq_zero_of_le_zero
     (by simpa[rqG,rqv,dVs] using h (rqG E k))
    refine⟨by simp[h₁],by simp[h₁],fun k=> ?_⟩
    simpa[dVs,rqv] using h (rqv E k)
 rw[ba8,he]
 exact ug2 K _
theorem uht{R:Type} [CommRing R][Algebra K R](f:Fin 1→R):
  mWy K f=[j4Q K (f 0)]:=by
 have h:ug4 (Fin 1)=[0]:=by
  unfold ug4
  rw[show(univ:Finset (Fin 1))={0} by decide]
  simp
 rw[mWy,h];rfl
theorem uhr{R:Type} [CommRing R][Algebra K R](f:Fin 2→R):
  (mWy K f).Perm [j4Q K (f 0),j4Q K (f 1)]:=by
 have h:(ug4 (Fin 2)).Perm [0,1]:=by
  unfold ug4
  rw[show(univ:Finset (Fin 2))=[0,1].toFinset by decide]
  exact List.toFinset_toList (by decide)
 exact h.map (fun i=>j4Q K (f i))
end
end
end baw.baA
end
/- AtlasGeo71 -/
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Geo
open baw baw.baA abk.Geometry MvPolynomial
open scoped Classical
variable{P:Ideal R}{l:List System}
theorem rOM:S=j4Q Ω (MvPolynomial.X 3:R):=by
 have he:(![1,0]:Fin 2→ℕ)=dVs 0:=by funext i;fin_cases i<;>simp[dVs]
 rw[S,he,uhJ];rfl
theorem ps9:T=j4Q Ω (MvPolynomial.X 4:R):=by
 have he:(![0,1]:Fin 2→ℕ)=dVs 1:=by funext i;fin_cases i<;>simp[dVs]
 rw[T,he,uhJ];rfl
theorem uhv:(mWy Ω (swV slots Ω)).Perm [S,T]:=by
 rw[rOM,ps9]
 exact uhr (K:=Ω) (swV slots Ω)
theorem rTd:mWy Ω (swV fza Ω)=[S]:=by
 rw[uht,rOM]
 rfl
theorem uhu:mWy Ω (swV fAI Ω)=[T]:=by
 rw[uht,ps9]
 rfl
theorem hFg(hi:lWr P= ⊥):independent slots P:=by
 rw[independent,mGP]
 exact hi
theorem rSQ(hp:P.IsPrime)(hi:gdy P 3):independent fza P:=
 sw4 fza hp hi
theorem rY1(hp:P.IsPrime)(hi:gdy P 4):independent fAI P:=
 sw4 fAI hp hi
theorem hFi(hp:P.IsPrime)(hi:lWr P= ⊥)(hl:hEW l)
  (hd:dim P≤2+l.length):
  mixed P (S :: T :: l)=mixed (P.map (dIt slots Ω))
   (l.map (fyZ (Generic 2) (dIt slots Ω))):=by
 have hx:dim P≤Fintype.card (Fin 2)+l.length:=by simpa using hd
 rw[←uhx slots hp (hFg hi) hl hx]
 apply ptn ((hl.cons (fyC slots _ _ _ _)).cons (fyC slots _ _ _ _))
  (by simp;omega)
 exact uhv.symm.append_right _
theorem rSS(hp:P.IsPrime)(hi:gdy P 3)(hl:hEW l)
  (hd:dim P≤1+l.length):
  mixed P (S :: l)=mixed (P.map (dIt fza Ω))
   (l.map (fyZ (Generic 1) (dIt fza Ω))):=by
 have hx:dim P≤Fintype.card (Fin 1)+l.length:=by simpa using hd
 have he:=uhx fza hp (rSQ hp hi) hl hx
 rw[rTd] at he
 exact he
theorem sro(hp:P.IsPrime)(hi:gdy P 4)(hl:hEW l)
  (hd:dim P≤1+l.length):
  mixed P (T :: l)=mixed (P.map (dIt fAI Ω))
   (l.map (fyZ (Generic 1) (dIt fAI Ω))):=by
 have hx:dim P≤Fintype.card (Fin 1)+l.length:=by simpa using hd
 have he:=uhx fAI hp (rY1 hp hi) hl hx
 rw[uhu] at he
 exact he
end ahk.Geo
end
end
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasRestrict71 -/
section
set_option maxHeartbeats 1250000
section
set_option maxRecDepth 12000
noncomputable section
namespace baw.baA
section
open Finset MvPolynomial abk.Geometry Module
open scoped Classical
variable{σ τ ι K:Type} [Field K][Fintype τ][Fintype ι]
variable(e:(τ ⊕ ι) ≃ σ)
variable{A:ι→ℕ}{F:Set (σ →₀ ℕ)}{H:Set (τ →₀ ℕ)}
variable{V:Submodule K (MvPolynomial σ K)}{f:MvPolynomial σ K}
def keep(d:σ →₀ ℕ):τ →₀ ℕ:=
 Finsupp.equivFunOnFinite.symm fun j=>d (e (.inl j))
def unx(d:σ →₀ ℕ):ι →₀ ℕ:=
 Finsupp.equivFunOnFinite.symm fun j=>d (e (.inr j))
@[simp] theorem unm (d:σ →₀ ℕ) (j:τ):keep e d j=d (e (.inl j)):=rfl
@[simp] theorem uny (d:σ →₀ ℕ) (j:ι):unx e d j=d (e (.inr j)):=rfl
theorem ung(d:σ →₀ ℕ)(c:K):
  dIt e K (monomial d c) =
  monomial (keep e d) (anV K ι (monomial (unx e d) c)):=by
 induction d using Finsupp.induction with
 | zero=>
  rw[show keep e 0=0 by ext;simp,show unx e 0=0 by ext;simp]
  simp only[monomial_zero',←algebraMap_eq,AlgHom.commutes]
  rfl
 | single_add i n d _ _ ih=>
  obtain⟨j,rfl⟩:=e.surjective i
  rw[add_comm,monomial_add_single,map_mul,map_pow,ih]
  cases j with
  | inl j=>
   rw[tTz,←monomial_add_single]
   have h₁:keep e (d+Finsupp.single (e (.inl j)) n) =
     keep e d+Finsupp.single j n:=by ext i;simp[Finsupp.single_apply]
   have he:unx e (d+Finsupp.single (e (.inl j)) n)=unx e d:=by
    ext i;simp
   rw[he,h₁]
  | inr j=>
   have he:keep e (d+Finsupp.single (e (.inr j)) n)=keep e d:=by
    ext i;simp
   have ht:unx e (d+Finsupp.single (e (.inr j)) n) =
     unx e d+Finsupp.single j n:=by
    ext i;simp[Finsupp.single_apply]
   rw[he,ht,monomial_add_single,map_mul,map_pow]
   rw[show MvPolynomial.X (e (.inr j))=swV e K j from rfl,tTA,algebraMap_eq,
    ←map_pow,mul_comm,C_mul_monomial,mul_comm]
theorem und(h:∀d∈F,keep e d∈H)(hv:V≤restrictSupport K F):
  fyZ (Param K ι) (dIt e K) V≤restrictSupport (Param K ι) H:=by
 apply Submodule.span_le.mpr
 rintro _ ⟨f,hf,rfl⟩
 simp only[AlgHom.toLinearMap_apply]
 rw[as_sum f,map_sum]
 apply Submodule.sum_mem
 intro d hd
 rw[ung]
 apply(mem_restrictSupport_iff _).mpr
 intro a ha
 have he:=mem_support_iff.mp ha
 rw[coeff_monomial] at he
 split at he
 · subst a
   exact h d ((mem_restrictSupport_iff _).mp (hv hf) hd)
 · contradiction
theorem unh(h:∀d∈F,unx e d∈ugX A)
  (hf:f∈restrictSupport K F)(a:τ →₀ ℕ):
  (dIt e K f).coeff a∈(aqf K A).map (anV K ι).toLinearMap:=by
 rw[as_sum f,map_sum,coeff_sum]
 apply Submodule.sum_mem
 intro d hd
 rw[ung,coeff_monomial]
 split
 · refine Submodule.mem_map_of_mem ?_
   apply(mem_restrictSupport_iff _).mpr
   intro b hb
   change b∈(monomial (unx e d) (f.coeff d)).support at hb
   have he:=mem_support_iff.mp hb
   rw[coeff_monomial] at he
   split at he
   · subst b
     exact h d ((mem_restrictSupport_iff _).mp hf hd)
   · contradiction
 · exact Submodule.zero_mem _
theorem unf(h:∀a∈H, ∃d∈F,keep e d=a∧unx e d=0):
  restrictSupport (Param K ι) H≤fyZ (Param K ι) (dIt e K) (restrictSupport K F):=by
 intro f hf
 rw[as_sum f]
 apply Submodule.sum_mem
 intro a ha
 obtain⟨d,hd,rfl,h₀⟩:=h _ ((mem_restrictSupport_iff _).mp hf ha)
 have hx:monomial d 1∈restrictSupport K F:=by
  rw[mem_restrictSupport_iff]
  simpa[support_monomial] using hd
 have hu:=fyF (Param K ι) (dIt e K) hx
 rw[ung,h₀,monomial_zero',map_one,map_one] at hu
 simpa only[smul_monomial,smul_eq_mul,mul_one] using
  Submodule.smul_mem _ (f.coeff (keep e d)) hu
end
section
open Finset MvPolynomial abk.Geometry
open scoped Classical
/- AtlasWOrd71 -/
section
variable{σ K L:Type} [Field K][Field L][Algebra K L]
variable{x:σ→K}{w:σ→ℕ}{d:σ →₀ ℕ}{f g:MvPolynomial σ K}{s t:ℕ}
def dZ2(w:σ→ℕ)(x:σ→K)(f:MvPolynomial σ K)(t:ℕ):=
 ∀d∈(around x f).support,t≤Finsupp.weight w d
theorem f2n(x:σ→K)(f:MvPolynomial σ K):
  (around x f).coeff 0=aeval x f:=by
 change (constantCoeff.comp (around x).toRingHom) f=(aeval x).toRingHom f
 congr 1
 ext<;>simp[around]
theorem umL(x:σ→K)(i:σ)(f:MvPolynomial σ K):
  around x (pderiv i f)=pderiv i (around x f):=by
 induction f using MvPolynomial.induction_on with
 | C c=>simp[around]
 | add p q hp hq=>rw[map_add,map_add,hp,hq,map_add,map_add]
 | mul_X p j hp=>
  rw[pderiv_mul,map_add,map_mul,map_mul,hp,map_mul,pderiv_mul]
  by_cases h:j=i
  · subst j;simp[around]
  · simp[around,pderiv_X_of_ne h]
theorem rqz{i:σ}(h:d∈(pderiv i f).support):
  d+Finsupp.single i 1∈f.support:=by
 rw[mem_support_iff,coeff_pderiv] at h
 exact mem_support_iff.mpr (left_ne_zero_of_mul h)
theorem unL{i:σ}(h:d∈f.support)(hp:0<d i)
  (hc:(d i:K)≠0):d-Finsupp.single i 1∈(pderiv i f).support:=by
 have hi:Finsupp.single i 1≤d:=Finsupp.single_le_iff.mpr hp
 rw[mem_support_iff,coeff_pderiv,tsub_add_cancel_of_le hi,←Nat.cast_add_one]
 rw[Finsupp.tsub_apply,Finsupp.single_eq_same,Nat.sub_add_cancel hp]
 exact mul_ne_zero (mem_support_iff.mp h) hc
theorem dZ2.lower(h:dZ2 w x f t)(hs:s≤t):dZ2 w x f s:=
 fun d hd=>hs.trans (h d hd)
theorem dZ2.partial(h:dZ2 w x f t)(i:σ):
  dZ2 w x (pderiv i f) (t-w i):=by
 intro d hd
 rw[umL] at hd
 have hh:=h _ (rqz hd)
 rw[map_add,Finsupp.weight_single,one_smul] at hh
 omega
theorem dZ2.mul(h:dZ2 w x f t)(h':dZ2 w x g s):
  dZ2 w x (f*g) (t+s):=by
 intro d hd
 rw[map_mul] at hd
 obtain⟨a,ha,b,hb,rfl⟩:=Finset.mem_add.mp (support_mul _ _ hd)
 rw[map_add]
 exact Nat.add_le_add (h a ha) (h' b hb)
theorem dZ2.acv(h:dZ2 w x f t)(ht:0<t):aeval x f=0:=by
 by_contra hn
 rw[←f2n] at hn
 have hu:=h _ (mem_support_iff.mpr hn)
 rw[map_zero] at hu;omega
end
/- AtlasExtended71 -/
section
variable{σ K L:Type} [Field K][Field L]
variable{x:σ→K}{w:σ→ℕ}{d:σ →₀ ℕ}{f g:MvPolynomial σ K}{s t:ℕ}
theorem dZ2.add(h:dZ2 w x f t)(h':dZ2 w x g t):dZ2 w x (f+g) t:=by
 intro d hd
 rw[map_add] at hd
 exact(Finset.mem_union.mp (support_add hd)).elim (h d) (h' d)
theorem dZ2.zero(w:σ→ℕ)(x:σ→K)(t:ℕ):dZ2 w x 0 t:=by
 intro d hd
 simp at hd
theorem dZ2.smul(h:dZ2 w x f t)(c:K):dZ2 w x (c•f) t:=by
 rw[←C_mul']
 exact dZ2.mul (t:=0) (fun _ _=>Nat.zero_le _) h |>.lower (by omega)
theorem umK(φ:K →+* L)(x:σ→K)(f:MvPolynomial σ K):
  around (φ ∘ x) (MvPolynomial.map φ f)=MvPolynomial.map φ (around x f):=by
 induction f using MvPolynomial.induction_on with
 | C c=>simp[around]
 | add p q hp hq=>simp only[map_add,hp,hq]
 | mul_X p j hp=>
  rw[map_mul,map_mul,map_mul,map_mul,hp]
  simp[around]
theorem dZ2.map(h:dZ2 w x f t)(φ:K →+* L):
  dZ2 w (φ ∘ x) (MvPolynomial.map φ f) t:=by
 intro d hd
 rw[umK] at hd
 exact h d (support_map_subset _ _ hd)
theorem dZ2.raise{v:σ→ℕ}(h:dZ2 w x f t)
  (a:ℕ)(hv:∀j,a*w j≤v j):dZ2 v x f (a*t):=by
 intro d hd
 refine(Nat.mul_le_mul_left a (h d hd)).trans ?_
 simp only[Finsupp.weight_apply,Finsupp.sum,smul_eq_mul,Finset.mul_sum]
 exact sum_le_sum fun j _=>by rw[mul_left_comm];exact Nat.mul_le_mul_left _ (hv j)
theorem umP{ι:Type}(e:(Fin 3 ⊕ ι) ≃ σ){D m:ℕ}{A:ι→ℕ}
  (h:f∈ba8 e K D m A)(j:σ):
  pderiv j f∈ba8 e K D m A:=by
 apply(mem_restrictSupport_iff _).mpr
 intro d hd
 obtain⟨ha,hb,hc⟩:=(mem_restrictSupport_iff K).mp h (rqz hd)
 simp only[Finsupp.add_apply] at ha hb hc
 exact⟨by omega,by omega,fun i=>(Nat.le_add_right _ _).trans (hc i)⟩
theorem kd4(L:Type)[Field L][Algebra K L](ord:MonomialOrder σ)
  (V:Submodule K (MvPolynomial σ K))(W:Submodule L (MvPolynomial σ L))
  [Module.Finite K V][Module.Finite L W]
  (h:∀f∈V,MvPolynomial.map (algebraMap K L) f∈W):
  Module.finrank K V≤Module.finrank L W:=by
 obtain⟨T,p,hT,hp⟩:=ue1 ord V
 let q:=fun i=>MvPolynomial.map (algebraMap K L) (p i)
 have hn:∀i,q i≠0:=fun i=>(map_ne_zero_iff _
  (MvPolynomial.map_injective _ (algebraMap K L).injective)).mpr (hp i).2.1
 have hd:∀i,ord.degree (q i)=i.val:=by
  intro i
  rw[←(hp i).2.2]
  simp only[q,MonomialOrder.degree,support_map_of_injective _ (algebraMap K L).injective]
 have li:=ueB ord q hn (by
  intro a b hab;simp only[hd] at hab;exact Subtype.ext hab)
 refine hT.trans ?_
 simpa only[Fintype.card_coe] using!
  (li.codRestrict W (fun i=>h _ (hp i).1)).fintype_card_le_finrank
end
/- AtlasNet71 -/
section
variable{σ K L:Type} [Field K][Field L][Algebra K L]
local notation "R" => MvPolynomial σ K
variable{w:σ→ℕ}{d:σ →₀ ℕ}{f g:MvPolynomial σ K}{s t:ℕ}
variable{I J:Ideal (MvPolynomial σ K)}{δ:MvPolynomial σ K →ₐ[K] L}
structure Net(K σ:Type) [Field K] where
 w:σ→ℕ
 T:ℕ
 V:ℕ→ Submodule K (MvPolynomial σ K)
 initial:1∈V 0
 mke:Antitone V
 derive:∀t f,f∈V t→ ∀i,pderiv i f∈V (t-w i)
 bound:∀i,0<w i
variable(N:Net K σ)
def Net.umN(I:Ideal R)(t:ℕ):= ∃f∈N.V t,f∉I
def Net.top(I:Ideal R):=Nat.findGreatest (N.umN I) N.T
theorem Net.umO(hi:I≠ ⊤):N.umN I (N.top I):=
 Nat.findGreatest_spec (Nat.zero_le _) ⟨1,N.initial,fun h=>hi (Ideal.eq_top_iff_one _ |>.mpr h)⟩
theorem Net.top_le(I:Ideal R):N.top I≤N.T:=Nat.findGreatest_le _
theorem Net.acv(ht:t≤N.T)(hi:N.top I<t)(hf:f∈N.V t):f∈I:=
 Classical.byContradiction fun hn=>Nat.findGreatest_is_greatest hi ht ⟨f,hf,hn⟩
theorem Net.anti(h:I≤J):N.top J≤N.top I:=
 Nat.findGreatest_mono_left (fun _ ⟨f,hf,hn⟩=>⟨f,hf,fun hi=>hn (h hi)⟩) _
def umM (δ : R →ₐ[K] L) := fun j => δ («X» j)
def original(L:Type)[Field L][Algebra K L]:=MvPolynomial.map (σ:=σ) (algebraMap K L)
theorem image_eval(δ:R →ₐ[K] L)(f:R):
  aeval (umM δ) (original L f)=δ f:=by
 induction f using MvPolynomial.induction_on with
 | C c=>simp[original]
 | add p q hp hq=>simp only[map_add,hp,hq]
 | mul_X p j hp=>rw[map_mul,map_mul,hp,map_mul];simp[original,umM]
def Net.Valid(p:ℕ):= ∀i,N.T≤p*N.w i
theorem Net.order[Finite σ](δ:R →ₐ[K] L){p:ℕ} [CharP L p](ha:N.Valid p)
  (ht:t≤N.T)(hf:f∈N.V t):
  dZ2 N.w (umM δ) (original L f) (t-N.top (RingHom.ker δ)):=by
 let _:=Fintype.ofFinite σ
 induction t using Nat.strong_induction_on generalizing f with
 | ind t ih=>
  intro d hd
  by_contra! he
  by_cases hz:d=0
  · rw[hz,mem_support_iff,f2n,image_eval] at hd
    rw[hz,map_zero] at he
    exact hd (N.acv ht (by omega:N.top (RingHom.ker δ)<t) hf)
  obtain⟨i,hi⟩:=Finsupp.support_nonempty_iff.mpr hz
  have hp:=Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
  have h₁:d i*N.w i≤Finsupp.weight N.w d:=by
   rw[Finsupp.weight_eq_sum]
   exact single_le_sum (f:=fun j=>d j•N.w j) (fun _ _=>Nat.zero_le _) (mem_univ i)
  have hc:(d i:L)≠0:=by
   intro hm
   have h₂:=Nat.mul_le_mul_right (N.w i) (Nat.le_of_dvd hp ((CharP.cast_eq_zero_iff L p _).mp hm))
   have:=ha i;omega
  have hx:=unL hd hp hc
  rw[←umL,original,pderiv_map] at hx
  have hv:=N.bound i
  have hi':=ih (t-N.w i) (by omega) (by omega) (N.derive t f hf i) _ hx
  have:=Finsupp.weight_sub_single_add (w:=N.w) (Finsupp.mem_support_iff.mp hi)
  omega
end
/- AtlasBottom71 -/
section
variable{σ K L:Type} [Field K][Field L]
variable{x:σ→K}{w:σ→ℕ}{d:σ →₀ ℕ}{f g:MvPolynomial σ K}{s t:ℕ}
lemma unl{F σ:Type*} [Field F](φ:(σ →₀ ℕ)→ℕ)
  (hφ:∀a b,φ (a+b)=φ a+φ b){f g:MvPolynomial σ F}(hf:f≠0)(hg:g≠0):
  (f*g).support.inf' (support_nonempty.mpr (mul_ne_zero hf hg)) φ=f.support.inf' (support_nonempty.mpr hf) φ+g.support.inf' (support_nonempty.mpr hg) φ:=by
 classical
 refine le_antisymm ?_ ?_
 swap
 · rw[Finset.le_inf'_iff]
   intro m hm
   obtain⟨a,ha,b,hb,rfl⟩:=Finset.mem_add.mp (MvPolynomial.support_mul f g hm)
   rw[hφ]
   exact Nat.add_le_add (Finset.inf'_le _ ha) (Finset.inf'_le _ hb)
 · let Mf:=f.support.inf' (support_nonempty.mpr hf) φ
   let Mg:=g.support.inf' (support_nonempty.mpr hg) φ
   let fTop:MvPolynomial σ F:= ∑a∈f.support.filter (fun a=>φ a=Mf),MvPolynomial.monomial a (f.coeff a)
   let gTop:MvPolynomial σ F:= ∑b∈g.support.filter (fun b=>φ b=Mg),MvPolynomial.monomial b (g.coeff b)
   have hfTop_c:∀a,fTop.coeff a=if φ a=Mf then f.coeff a else 0:=fun a=>by
    dsimp only[fTop];rw[MvPolynomial.coeff_sum];simp_rw [MvPolynomial.coeff_monomial]
    rw[Finset.sum_ite_eq']
    simp only[Finset.mem_filter]
    by_cases h1:φ a=Mf
    · rw[ite_eq_left h1]
      by_cases ha:a∈f.support
      · rw[ite_eq_left ⟨ha,h1⟩]
      · rw[ite_eq_right (fun h=>ha h.1),MvPolynomial.notMem_support_iff.mp ha]
    · rw[ite_eq_right h1,ite_eq_right (fun h=>h1 h.2)]
   have hgTop_c:∀b,gTop.coeff b=if φ b=Mg then g.coeff b else 0:=fun b=>by
    dsimp only[gTop];rw[MvPolynomial.coeff_sum];simp_rw [MvPolynomial.coeff_monomial]
    rw[Finset.sum_ite_eq']
    simp only[Finset.mem_filter]
    by_cases h1:φ b=Mg
    · rw[ite_eq_left h1]
      by_cases hb:b∈g.support
      · rw[ite_eq_left ⟨hb,h1⟩]
      · rw[ite_eq_right (fun h=>hb h.1),MvPolynomial.notMem_support_iff.mp hb]
    · rw[ite_eq_right h1,ite_eq_right (fun h=>h1 h.2)]
   have hfTop_ne:fTop≠0:=by
    obtain⟨a0,ha0,hmax⟩:=Finset.exists_mem_eq_inf' (MvPolynomial.support_nonempty.mpr hf) φ
    intro h0
    have hc:=congrArg (fun p:MvPolynomial σ F=>p.coeff a0) h0
    rw[hfTop_c,AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply,
     ite_eq_left (hmax.symm)] at hc
    exact MvPolynomial.mem_support_iff.mp ha0 hc
   have hgTop_ne:gTop≠0:=by
    obtain⟨b0,hb0,hmax⟩:=Finset.exists_mem_eq_inf' (MvPolynomial.support_nonempty.mpr hg) φ
    intro h0
    have hc:=congrArg (fun p:MvPolynomial σ F=>p.coeff b0) h0
    rw[hgTop_c,AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply,
     ite_eq_left (hmax.symm)] at hc
    exact MvPolynomial.mem_support_iff.mp hb0 hc
   obtain⟨m,hm⟩:=MvPolynomial.support_nonempty.mpr (mul_ne_zero hfTop_ne hgTop_ne)
   obtain⟨a1,ha1,b1,hb1,rfl⟩:=Finset.mem_add.mp (MvPolynomial.support_mul fTop gTop hm)
   have hfa1:φ a1=Mf:=by
    by_contra hne;have:=MvPolynomial.mem_support_iff.mp ha1;rw[hfTop_c,ite_eq_right hne] at this;exact this rfl
   have hgb1:φ b1=Mg:=by
    by_contra hne;have:=MvPolynomial.mem_support_iff.mp hb1;rw[hgTop_c,ite_eq_right hne] at this;exact this rfl
   have hcoeff_eq:(f*g).coeff (a1+b1)=(fTop*gTop).coeff (a1+b1):=by
    rw[MvPolynomial.coeff_mul,MvPolynomial.coeff_mul]
    refine Finset.sum_congr rfl fun xy hxy=> ?_
    rw[hfTop_c,hgTop_c]
    by_cases ha:xy.1∈f.support
    · by_cases hb:xy.2∈g.support
      · have hleA:Mf≤φ xy.1:=Finset.inf'_le _ ha
        have hleB:Mg≤φ xy.2:=Finset.inf'_le _ hb
        have hsum:φ xy.1+φ xy.2=Mf+Mg:=by
         rw[←hφ,Finset.mem_antidiagonal.mp hxy,hφ,hfa1,hgb1]
        rw[ite_eq_left (by omega),ite_eq_left (by omega)]
      · rw[MvPolynomial.notMem_support_iff.mp hb];split_ifs<;>simp
    · rw[MvPolynomial.notMem_support_iff.mp ha];split_ifs<;>simp
   have hm_fg:a1+b1∈(f*g).support:=by
    rw[MvPolynomial.mem_support_iff,hcoeff_eq];exact MvPolynomial.mem_support_iff.mp hm
   apply(Finset.inf'_le φ hm_fg).trans_eq
   rw[hφ,hfa1,hgb1]
def f2u(w:σ→ℕ)(f:MvPolynomial σ K):=
 if h:f≠0 then f.support.inf' (support_nonempty.mpr h) (Finsupp.weight w) else 0
theorem f2v(w:σ→ℕ)(hf:f≠0)(hg:g≠0):
  f2u w (f*g)=f2u w f+f2u w g:=by
 rw[f2u,dite_eq_left (mul_ne_zero hf hg),f2u,dite_eq_left hf,f2u,dite_eq_left hg]
 exact unl _ (map_add _) hf hg
theorem unp(hf:f≠0):
  t≤f2u w f↔ ∀d∈f.support,t≤Finsupp.weight w d:=by
 rw[f2u,dite_eq_left hf,Finset.le_inf'_iff]
theorem f2o(x:σ→K):Function.Injective (around x):=by
 have h:(around (-x)).comp (around x)=AlgHom.id _ _:=by
  ext i
  simp[around]
 exact Function.LeftInverse.injective (g:=around (-x))
  (fun f=>DFunLike.congr_fun h f)
theorem dZ2.f2s(hf:f≠0):
  dZ2 w x f t↔t≤f2u w (around x f):=
 (unp ((map_ne_zero_iff _ (f2o x)).mpr hf)).symm
end
end
end baw.baA
end
end
noncomputable section
namespace baw
open abk.Geometry MvPolynomial Finset Module
open scoped Classical
section
variable{σ k ξ F R:Type*} [Field k][Field F][CommRing R]
local notation "A" => MvPolynomial σ k
local notation "S" => MvPolynomial ξ F
local notation "D" => afE (0 : ξ → F)
variable{I J P:Ideal (MvPolynomial σ k)}
variable{π:R →+* MvPolynomial σ k}{ρ:R →+* MvPolynomial ξ F}
variable{g:MvPolynomial σ k}{a b:R}
/- AtlasCharts71 -/
section
theorem uns{u:S}(hu:u∉D 1){J:Ideal S}{m:ℕ}(hm:D (m+1)≤J)
  {x:S}(hx:x*u∈J):x∈J:=by
 let y:S:=C ((aeval (0:ξ→F) u)⁻¹)
 have hy:1-u*y∈D 1:=by
  rw[afF] at hu ⊢
  dsimp only[y]
  rw[map_sub,map_one,map_mul,aeval_C]
  change 1-aeval (0:ξ→F) u*(aeval (0:ξ→F) u)⁻¹=0
  rw[mul_inv_cancel₀ hu,sub_self]
 have hz:=hm (aoJ (0:ξ→F) (m+1) (Ideal.pow_mem_pow hy (m+1)))
 have hv (i:ℕ) (hi:x*(1-u*y)^i∈J):x∈J:=by
  induction i with
  | zero=>simpa using hi
  | succ i ih=>
   apply ih
   have h:=J.add_mem hi (J.mul_mem_right (y*(1-u*y)^i) hx)
   convert h using 1
   ring
 exact hv (m+1) (J.mul_mem_left _ hz)
def Represents(π:R →+* A)(ρ:R →+* S)(g:A)(a b:R):=
 π a=g*π b∧ρ b∉D 1
structure umJ(π:R →+* A) (ρ:R →+* S) (P:Ideal A):Prop where
 cover:∀g, ∃a b,Represents π ρ g a b
 fCz:∀x,π x∈P↔ρ x∈D 1
def umY(π:R →+* A)(ρ:R →+* S)(I:Ideal A):=
 Ideal.map ρ (I.comap π)
def lCn(π:R →+* A)(ρ:R →+* S)(g:A)(t:ℕ):=
 ∃a b,Represents π ρ g a b∧ρ a∈D t
theorem lZs{x:R}(h:π x∈I):ρ x∈umY π ρ I:=
 Ideal.mem_map_of_mem ρ (show x∈I.comap π from h)
theorem um0(I:Ideal A)(h:Represents π ρ g a b):
  umY π ρ (I.colon {g})≤(umY π ρ I).colon {ρ a}:=by
 apply Ideal.map_le_iff_le_comap.mpr
 intro x hx
 change π x∈I.colon {g} at hx
 apply Submodule.mem_colon_singleton.mpr
 change ρ x*ρ a∈umY π ρ I
 rw[←map_mul]
 apply lZs
 rw[map_mul,h.1,←mul_assoc]
 exact I.mul_mem_right _ (Submodule.mem_colon_singleton.mp hx)
theorem um1(c:umJ π ρ P)(I:Ideal A)(h:Represents π ρ g a b)(m:ℕ):
  umY π ρ (I⊔Ideal.span {g})≤umY π ρ I⊔Ideal.span {ρ a}⊔D (m+1):=by
 apply Ideal.map_le_iff_le_comap.mpr
 intro x hx
 change π x∈I⊔Ideal.span {g} at hx
 obtain⟨y,hy,z,hz,he⟩:=Submodule.mem_sup.mp hx
 obtain⟨u,rfl⟩:=Ideal.mem_span_singleton.mp hz
 obtain⟨v,w,hw⟩:=c.cover u
 have hm:π (x*b*w-v*a)∈I:=by
  rw[map_sub,map_mul,map_mul,map_mul,←he,hw.1,h.1]
  convert I.mul_mem_right (π b*π w) hy using 1
  ring
 apply uns h.2 (m:=m) le_sup_right
 apply uns hw.2 (m:=m) le_sup_right
 apply Ideal.mem_sup_left
 have hs:ρ (x*b*w-v*a)∈umY π ρ I:=lZs hm
 rw[map_sub,map_mul,map_mul,map_mul] at hs
 exact(sub_add_cancel _ _:ρ x*ρ b*ρ w-ρ v*ρ a+ρ v*ρ a=_ ) ▸
  (Submodule.add_mem_sup hs (Ideal.mem_span_singleton.mpr ⟨ρ v,mul_comm _ _⟩))
end
/- AtlasTesting71 -/
section
variable[Finite ξ]
theorem um6(c:umJ π ρ P)(I:Ideal A){t:ℕ}(hg:lCn π ρ g t)(m:ℕ):
  amX (umY π ρ I) 0 (m+t) ≤
   amX (umY π ρ (I⊔Ideal.span {g})) 0 (m+t) +
   amX (umY π ρ (I.colon {g})) 0 m:=by
 obtain⟨a,b,h,hg⟩:=hg
 refine(a4q _ _ _ 0 m t (um0 I h) hg).trans (Nat.add_le_add ?_ le_rfl)
 have he:umY π ρ (I⊔Ideal.span {g})⊔D (m+t+1) ≤
   umY π ρ I⊔Ideal.span {ρ a}⊔D (m+t+1):=
  sup_le (um1 c I h _) le_sup_right
 exact LinearMap.finrank_le_finrank_of_surjective
  (f:=(Ideal.Quotient.factorₐ F he).toLinearMap) (Ideal.Quotient.factor_surjective he)
omit [Finite ξ] in
theorem um7(c:umJ π ρ P)(g:A):lCn π ρ g 0:=by
 obtain⟨a,b,h⟩:=c.cover g
 exact⟨a,b,h,by rw[uek,pow_zero,Ideal.one_eq_top];trivial⟩
omit [Finite ξ] in
theorem um4(c:umJ π ρ P)(hg:g∈P):lCn π ρ g 1:=by
 obtain⟨a,b,h⟩:=c.cover g
 refine⟨a,b,h,(c.fCz a).mp ?_⟩
 rw[h.1]
 exact P.mul_mem_right _ hg
omit [Finite ξ] in
theorem um3(c:umJ π ρ P)(hp:P.IsPrime)(h:¬ I≤P):
  tangent (umY π ρ I)= ⊤ := by
 obtain⟨g,hg,hn⟩:=IsConcreteLE.not_le_iff_exists.mp h
 obtain⟨a,b,h⟩:=c.cover g
 have ha:ρ a∉D 1:=by
  rw[←c.fCz,h.1]
  exact fun he=>((c.fCz b).not.mpr h.2) ((hp.mem_or_mem he).resolve_left hn)
 apply(Ideal.eq_top_iff_one _).mpr
 intro i
 rw[←uek]
 apply uns ha (m:=i) le_sup_right
 apply Ideal.mem_sup_left
 apply Ideal.mul_mem_left
 apply lZs
 rw[h.1]
 exact I.mul_mem_right _ hg
variable[Finite σ]
def umJ.test(c:umJ π ρ P)(hp:P.IsPrime)(d:ℕ)
  (hd:dim (tangent (umY π ρ P))≤dim P+d):hJd σ k where
 center:=P
 prime:=hp
 extra:=d
 rank:=fun I=>amX (umY π ρ I) 0
 poly:=fun I=>affineHilbertPolynomial (tangent (umY π ρ I))
 formula:=fun _=>udF _
 base:=hd
 off:=fun _ h=>by rw[um3 c hp h,affineHilbertPolynomial_top]
 split:=fun I g m=>um6 c I (um7 c g) m
 order:=lCn π ρ
 first:=fun _ h=>um4 c h
 cut:=by
  intro I g t ho m
  refine(um6 c I ho m).trans (Nat.add_le_add le_rfl ?_)
  have he:umY π ρ I⊔D (m+1)≤umY π ρ (I.colon {g})⊔D (m+1):=
   sup_le_sup (Ideal.map_mono (Ideal.comap_mono Ideal.le_colon)) le_rfl
  exact LinearMap.finrank_le_finrank_of_surjective
   (f:=(Ideal.Quotient.factorₐ F he).toLinearMap) (Ideal.Quotient.factor_surjective he)
end
end
/- AtlasTransverse71 -/
section
variable{σ k:Type*} [Field k]
local notation "R" => MvPolynomial σ k
local notation "M" => idealOfVars σ k
variable{I J:Ideal (MvPolynomial σ k)}{f g:MvPolynomial σ k}{n:ℕ}
theorem unv(d:σ →₀ ℕ)(a:k){i:σ}
  (h : «X» i ^ n ∈ I) (hd : n ≤ d i) :
  monomial d a∈I:=by
 have he:Finsupp.single i n≤d:=Finsupp.single_le_iff.mpr hd
 have hm:=I.mul_mem_left (monomial (d-Finsupp.single i n) a) h
 rwa[ X_pow_eq_monomial,monomial_mul_monomial,mul_one,tsub_add_cancel_of_le he] at hm
theorem unF (I : Ideal R) (w : σ → ℕ) (h : ∀ i, «X» i ^ w i ∈ I)
  [Fintype σ]:finrank k (R ⧸ I)≤ ∏i,w i:=by
 let s:={d:σ →₀ ℕ | ∀i,d i<w i}
 let r:s→ ∀i,Fin (w i):=fun d i=>⟨_,d.property i⟩
 have hr:Function.Injective r:=fun _ _ he=>
  Subtype.ext (Finsupp.ext fun i=>congrArg Fin.val (congrFun he i))
 let _:=Fintype.ofInjective r hr
 let V:=restrictSupport k s
 let a:=(Ideal.Quotient.mkₐ k I).toLinearMap.domRestrict V
 have ha:Function.Surjective a:=by
  intro y
  obtain⟨p,rfl⟩:=Ideal.Quotient.mk_surjective y
  induction p using MvPolynomial.induction_on' with
  | monomial u b=>
   by_cases he:u∈s
   · exact⟨⟨monomial u b,(monomial_mem_restrictSupport k).mpr (.inl he)⟩,rfl⟩
   change ¬ ∀i,u i<w i at he
   obtain⟨i,hi⟩:=not_forall.mp he
   exact⟨0,by rw[map_zero,Ideal.Quotient.eq_zero_iff_mem.mpr
    (unv u b (h i) (le_of_not_gt hi))]⟩
  | add p q hp hq=>
   obtain⟨u,hu⟩:=hp
   obtain⟨v,hv⟩:=hq
   exact⟨u+v,by rw[map_add,hu,hv,map_add]⟩
 have:Module.Finite k V:=Module.Finite.of_basis (basisRestrictSupport k s)
 refine(LinearMap.finrank_le_finrank_of_surjective ha).trans ?_
 unfold V
 rw[finrank_eq_card_basis (basisRestrictSupport k s)]
 simpa using Fintype.card_le_of_injective r hr
theorem unu(I:Ideal R)(i:σ):
  amX I 0 0 = amX (I ⊔ Ideal.span {«X» i}) 0 0 := by
 have hi : «X» i ∈ afE (0 : σ → k) 1 := afF.mpr (by simp)
 have ha : Ideal.span {«X» i} ≤ afE (0 : σ → k) 1 :=
  Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hi)
 rw[amX,amX,sup_assoc,sup_eq_right.mpr ha]
def via (I : Ideal R) (s : Finset σ) := I ⊔ Ideal.span («X» '' (s : Set σ))
variable[Finite σ]
theorem unt(I:Ideal R)(s:Finset σ){C₀:ℕ}
  (h:∀n,amX (via I s) 0 n≤C₀):
  ∀n,amX I 0 n≤C₀*(n+s.card).choose s.card:=by
 induction s using Finset.induction_on generalizing I with
 | empty=>simpa[via] using h
 | @insert i s hi ih=>
  have he : via I (insert i s) = via (I ⊔ Ideal.span {«X» i}) s := by
   simp[via,Ideal.span_insert,sup_assoc]
  rw[he] at h
  have ht:=ih _ h
  rw[card_insert_of_notMem hi]
  intro n
  induction n with
  | zero=>
   rw[unu I i]
   simpa using ht 0
  | succ n hn=>
   have hg : «X» i ∈ afE (0 : σ → k) 1 := afF.mpr (by simp)
   apply(a4q I I _ 0 n 1 Ideal.le_colon hg).trans
   rw[←Nat.add_assoc,Nat.choose_succ_succ (n+1+s.card) s.card,mul_add,
    show n+1+s.card=n+(s.card+1) by omega]
   exact Nat.add_le_add (by simpa only[show n+1+s.card=n+(s.card+1) by omega] using ht (n+1)) hn
omit [Finite σ] in
theorem unr{B:Ideal R}(h:B≤I⊔M*B)(m:ℕ):
  B≤I⊔M^m:=by
 induction m with
 | zero=>rw[pow_zero,Ideal.one_eq_top,sup_top_eq];exact le_top
 | succ n ih=>
  refine h.trans (sup_le le_sup_left ((mul_le_mul_right ih M).trans ?_))
  rw[Ideal.mul_sup,pow_succ']
  exact sup_le_sup (Ideal.mul_le_right) le_rfl
def unM(k:Type*)[Field k](w:σ→ℕ):=
 Ideal.span (Set.range (fun i : σ => («X» i : R)^w i))
omit [Finite σ] in
theorem acs{w:σ→ℕ}(I:Ideal R)(s:Finset σ)
  (h:unM k w≤via I s⊔M*unM k w)[Fintype σ]:
  ∀n,amX I 0 n≤(∏i,if i∈s then 1 else w i)*(n+s.card).choose s.card:=by
 apply unt
 intro n
 unfold amX
 rw[uek]
 apply unF
 intro i
 by_cases hi:i∈s
 · simp only[hi,ite_true,pow_one]
   exact Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.subset_span ⟨i,hi,rfl⟩))
 · simp only[hi,ite_false]
   exact unr h (n+1) (Ideal.subset_span ⟨i,rfl⟩)
open Filter
theorem unq(I:Ideal R){d b:ℕ}
  (h:∀n,amX I 0 n≤b*(n+d).choose d):
  dim (tangent I)≤d∧lwM I d≤b:=by
 let Q:=(⊥ : Ideal (MvPolynomial (Fin d) k))
 let F:=Polynomial.C (b:ℚ)*affineHilbertPolynomial Q
 have he:∀ᶠ m:ℕ in atTop,(affineHilbertPolynomial (tangent I)).eval (m:ℚ)≤F.eval (m:ℚ):=by
  filter_upwards [udF I,eventually_eval_affineHilbertPolynomial Q] with m hm hx
  rw[hm,show F=_*_ from rfl,Polynomial.eval_mul,Polynomial.eval_C,hx]
  simpa only[Q,affineHilbertFunction_bot,Nat.card_fin,Nat.cast_mul] using
   (Nat.cast_le (α:=ℚ)).mpr (h m)
 have hq:dim Q=d:=by simp[dim,Q]
 have hf:F.natDegree≤d:=(Polynomial.natDegree_C_mul_le _ _).trans hq.le
 have hi:=(Polynomial.natDegree_le_of_eventually_eval_natCast_le
  (eventually_eval_affineHilbertPolynomial_nonneg _) he).1.trans hf
 refine⟨hi,?_⟩
 have hc:=Polynomial.coeff_le_of_natDegree_le_of_eventually_eval_natCast_le hi hf he
 unfold lwM cost
 have hu:cost Q d=1:=by
  have hh:=t9h Q
  rw[hq] at hh
  exact hh.trans affineDegree_bot
 unfold cost at hu
 unfold F at hc
 rw[Polynomial.coeff_C_mul] at hc
 exact(mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg d.factorial)).trans
  (by rw[mul_left_comm,hu,mul_one])
end
end baw
end
section
set_option maxRecDepth 12000
noncomputable section
namespace baw.baA
section
open Finset MvPolynomial abk.Geometry
open scoped Classical
variable{σ K L:Type} [Field K][Field L][Algebra K L]
local notation "A" => MvPolynomial σ K
variable{w:σ→ℕ}{d:σ →₀ ℕ}{f g:MvPolynomial σ K}{s t:ℕ}
variable{I J:Ideal (MvPolynomial σ K)}{δ:MvPolynomial σ K →ₐ[K] L}
/- AtlasSpread71 -/
section
variable[Fintype σ]
def asC(w:σ→ℕ)(d:σ →₀ ℕ):σ →₀ ℕ:=
 Finsupp.equivFunOnFinite.symm fun i=>d i*w i
@[simp] theorem uni (w:σ→ℕ) (d:σ →₀ ℕ) (i:σ):asC w d i=d i*w i:=rfl
theorem unk(hw:∀i,0<w i):Function.Injective (asC w):=by
 intro a b h
 ext i
 exact Nat.eq_of_mul_eq_mul_right (hw i) (congrArg (fun d:σ →₀ ℕ=>d i) h)
theorem unj(w:σ→ℕ)(d:σ →₀ ℕ):
  (asC w d).degree=Finsupp.weight w d:=by
 simp[Finsupp.degree_eq_sum,Finsupp.weight_eq_sum]
def aNp(w:σ→ℕ)(K:Type)[Field K]:=
 aeval (R:=K) (fun i => («X» i : MvPolynomial σ K)^w i)
theorem unI(w:σ→ℕ)(c:K)(d:σ →₀ ℕ):
  aNp w K (monomial d c)=monomial (asC w d) c:=by
 induction d using Finsupp.induction with
 | zero=>
  rw[show asC w 0=0 by ext;simp,monomial_zero']
  exact AlgHom.commutes _ _
 | single_add i n d _ _ ih=>
  have he:asC w (Finsupp.single i n+d)=asC w d+Finsupp.single i (w i*n):=by
   ext j
   by_cases h:j=i
   · subst j;simp;ring
   · simp[h,Ne.symm h]
  rw[he,add_comm (Finsupp.single i n),monomial_add_single,monomial_add_single,
   map_mul,map_pow,ih,show aNp w K («X» i) = «X» i ^ w i from aeval_X _ _,pow_mul]
theorem unJ(hw:∀i,0<w i)(f:A)(d:σ →₀ ℕ):
  (aNp w K f).coeff (asC w d)=f.coeff d:=by
 conv=>lhs;rw[as_sum f,map_sum,coeff_sum]
 simp_rw [unI,coeff_monomial,(unk hw).eq_iff]
 rw[sum_ite_eq']
 split
 · rfl
 · exact(notMem_support_iff.mp (by assumption)).symm
theorem unK(hw:∀i,0<w i)(f:A)(t:ℕ):
  aNp w K f∈afE 0 t↔ ∀d∈f.support,t≤Finsupp.weight w d:=by
 rw[uek,mem_pow_idealOfVars_iff]
 constructor
 · intro h d hd
   rw[←unj]
   exact h _ (mem_support_iff.mpr (by rwa[unJ hw,←mem_support_iff]))
 · intro h d hd
   rw[as_sum f,map_sum] at hd
   obtain⟨a,ha,hn⟩:=mem_biUnion.mp (support_sum hd)
   rw[unI,mem_support_iff,coeff_monomial] at hn
   split at hn
   · subst d;rw[unj];exact h a ha
   · contradiction
end
/- AtlasAtPoint71 -/
section
local notation "Germ" => MvPolynomial σ L
variable{a b:MvPolynomial σ K}
def um9(δ:A →ₐ[K] L):A →+* Germ:=
 (around (umM δ)).toRingHom.comp (original L)
def branch(δ:A →ₐ[K] L)(w:σ→ℕ):A →+* Germ:=
 (aNp w L).toRingHom.comp (um9 δ)
def dUP(δ:A →ₐ[K] L)(w:σ→ℕ)(f:A):=
 f2u w (um9 δ f)
theorem una(δ:A →ₐ[K] L):Function.Injective (um9 δ):=
 (f2o _).comp (MvPolynomial.map_injective _ (algebraMap K L).injective)
theorem unb(δ:A →ₐ[K] L)(f:A):
  (um9 δ f).coeff 0=δ f:=
 (f2n _ _).trans (image_eval δ f)
theorem umR(δ:A →ₐ[K] L)(w:σ→ℕ)(j:σ):
  branch δ w («X» j) = C (δ («X» j)) + «X» j ^ w j := by
 simp[branch,um9,aNp,original,around,umM]
theorem umQ(δ:A →ₐ[K] L)(w:σ→ℕ)(a:K):
  branch δ w (C a)=C (algebraMap K L a):=by
 simp[branch,um9,aNp,original,around,umM]
theorem umU(δ:A →ₐ[K] L)(hw:∀i,0<w i)(f:A):
  aeval (0:σ→ L) (branch δ w f)=δ f:=by
 induction f using MvPolynomial.induction_on with
 | C a=>rw[umQ,aeval_C];exact(δ.commutes a).symm
 | add f g hf hg=>rw[map_add,map_add,hf,hg,map_add]
 | mul_X f i hf=>
  rw[map_mul,map_mul,hf,umR,map_add,map_pow,aeval_X,Pi.zero_apply,
   zero_pow (hw i).ne',add_zero,aeval_C,map_mul];rfl
theorem umV(hw:∀i,0<w i):
  branch δ w f∈afE 0 1↔δ f=0:=by
 rw[afF,umU δ hw]
theorem unA(δ:A →ₐ[K] L)(w:σ→ℕ)(hf:f≠0)(hg:g≠0):
  dUP δ w (f*g)=dUP δ w f+dUP δ w g:=by
 unfold dUP
 rw[map_mul,f2v w ((map_ne_zero_iff _ (una δ)).mpr hf)
  ((map_ne_zero_iff _ (una δ)).mpr hg)]
theorem bb8(hf:f≠0):
  t≤dUP δ w f↔dZ2 w (umM δ) (original L f) t:=
 (dZ2.f2s ((map_ne_zero_iff (original L) (MvPolynomial.map_injective _
  (algebraMap K L).injective)).mpr hf)).symm
theorem unB(w:σ→ℕ)(h:δ f≠0):dUP δ w f=0:=by
 have h₀:f≠0:=fun he=>h (by simp[he])
 exact Nat.eq_zero_of_not_pos fun ht=>h ((image_eval δ f).symm.trans
  (((bb8 (δ:=δ) (w:=w) h₀).mp le_rfl).acv ht))
variable[Fintype σ]
theorem umX(hw:∀i,0<w i):
  branch δ w f∈afE 0 t↔dZ2 w (umM δ) (original L f) t:=
 unK hw _ _
theorem umS(hw:∀i,0<w i)(hf:f≠0):
  branch δ w f∈afE 0 t↔t≤dUP δ w f:=
 (umX hw).trans (bb8 hf).symm
theorem gdB(hw:∀i,0<w i)(hf:f≠0):
  0<dUP δ w f↔δ f=0:=
 ((umS (t:=1) hw hf).symm.trans (umV hw))
end
end
section
open Finset MvPolynomial abk.Geometry Module
open scoped Classical
/- AtlasProjectBound71 -/
section
variable{σ τ ι K:Type} [Field K][Fintype τ][Fintype ι]
variable(e:(τ ⊕ ι) ≃ σ)
variable{A:ι→ℕ}{F:Set (σ →₀ ℕ)}{H:Set (τ →₀ ℕ)}
variable{V:Submodule K (MvPolynomial σ K)}{f:MvPolynomial σ K}
theorem t9m(ord:MonomialOrder τ)[Module.Finite K V]
  (h:∀d∈F,unx e d∈ugX A)(hv:V≤restrictSupport K F):
  finrank K V≤finrank (Param K ι) (fyZ (Param K ι) (dIt e K) V) *
   ∏i,(A i+1):=by
 let E:=Param K ι
 let π:=dIt e K
 let W:=fyZ (Param K ι) π V
 let S:=ue2 ord W
 choose f hf hn he using fun j:S=>show ∃p∈W,p≠0∧ord.degree p=j.val from j.property
 have:Module.Finite (Param K ι) W:=ugL _ _
 have li:LinearIndependent (Param K ι) (fun i=>(⟨f i,hf i⟩:W)):=(ueB ord f hn (by
  intro a b hab;simp only[he] at hab;exact Subtype.ext hab)).codRestrict W hf
 have hfin:Finite S:=li.finite
 let _:=Fintype.ofFinite S
 let D:=(aqf K A).map (anV K ι).toLinearMap
 have:Module.Finite K (aqf K A):=(kcL K A).2
 have hD:finrank K D≤ ∏i,(A i+1):=by
  rw[←ug1 K]
  exact Submodule.finrank_map_le _ _
 let r:V →ₗ[K] (S→D):=
  { toFun:=fun p j=>⟨(π p.val).coeff j.val,unh e h (hv p.property) _⟩
    map_add':=by intro p q;funext j;apply Subtype.ext;simp
    map_smul':=by intro c p;funext j;apply Subtype.ext;simp }
 have hr:Function.Injective r:=by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro p hp
  apply Subtype.ext
  change p.val=0
  by_contra hn'
  have hm:=(map_ne_zero_iff π (fyV e K)).mpr hn'
  have hs:ord.degree (π p.val)∈S:=⟨_,fyF (Param K ι) π p.property,hm,rfl⟩
  exact ord.coeff_degree_ne_zero_iff.mpr hm
   (congrArg Subtype.val (congrFun hp ⟨_,hs⟩))
 have hu:=LinearMap.finrank_le_finrank_of_injective hr
 simpa only[finrank_pi_fintype,sum_const,card_univ,smul_eq_mul] using!
  (show finrank K V≤Fintype.card S*finrank K D from by
    simpa[finrank_pi_fintype] using hu).trans (Nat.mul_le_mul li.fintype_card_le_finrank hD)
end
/- AtlasAligned71 -/
section
variable{σ τ ι κ ν K:Type} [Field K][Fintype τ][Fintype κ][Fintype ν][Fintype ι]
variable{E:(Fin 3 ⊕ ι) ≃ σ}{F:(Fin 3 ⊕ κ) ≃ τ}{e:(τ ⊕ ν) ≃ σ}
variable{j:(κ ⊕ ν) ≃ ι}{A:ι→ℕ}{D w:ℕ}
variable{V:Submodule K (MvPolynomial σ K)}
structure Aligned(E:(Fin 3 ⊕ ι) ≃ σ) (F:(Fin 3 ⊕ κ) ≃ τ)
  (e:(τ ⊕ ν) ≃ σ)(j:(κ ⊕ ν) ≃ ι):Prop where
 jet:∀i,e (.inl (rqG F i))=rqG E i
 seed:∀i,e (.inl (rqv F i))=rqv E (j (.inl i))
 param:∀i,e (.inr i)=rqv E (j (.inr i))
def adu(j:(κ ⊕ ν) ≃ ι)(A:ι→ℕ):=fun i=>A (j (.inl i))
def gone(j:(κ ⊕ ν) ≃ ι)(A:ι→ℕ):=fun i=>A (j (.inr i))
theorem Aligned.unn(h:Aligned E F e j)(d:σ →₀ ℕ)(hd:d∈box E D w A):
  keep e d∈box F D w (adu j A):=by
 simp only[box,Set.mem_setOf_eq,unm,h.jet,h.seed,adu]
 exact⟨hd.1,hd.2.1,fun _=>hd.2.2 _⟩
theorem Aligned.unz(h:Aligned E F e j)(d:σ →₀ ℕ)(hd:d∈box E D w A):
  unx e d∈ugX (gone j A):=by
 intro i
 rw[uny,h.param]
 exact hd.2.2 _
theorem Aligned.fto(h:Aligned E F e j)(hv:V≤ba8 E K D w A):
  fyZ (Param K ν) (dIt e K) V≤ba8 F (Param K ν) D w (adu j A):=
 und e h.unn hv
theorem Aligned.hHY(h:Aligned E F e j)(K:Type)[Field K](D w:ℕ)(A:ι→ℕ):
  fyZ (Param K ν) (dIt e K) (ba8 E K D w A) =
  ba8 F (Param K ν) D w (adu j A):=by
 refine le_antisymm (h.fto le_rfl) (unf e ?_)
 intro a ha
 let _:=Fintype.ofEquiv (τ ⊕ ν) e
 let d:σ →₀ ℕ:=Finsupp.equivFunOnFinite.symm fun x=>
  Sum.elim (fun k=>a k) (fun _=>0) (e.symm x)
 have hl (k:τ):d (e (.inl k))=a k:=by
  change Sum.elim _ _ (e.symm _)=_
  simp
 have hr (k:ν):d (e (.inr k))=0:=by
  change Sum.elim _ _ (e.symm _)=_
  simp
 refine⟨d,?_,Finsupp.ext hl,Finsupp.ext hr⟩
 refine⟨?_,?_,?_⟩
 · simp only[←h.jet,hl];exact ha.1
 · simp only[←h.jet,hl];exact ha.2.1
 · intro i
   obtain⟨k,rfl⟩:=j.surjective i
   cases k with
   | inl k=>rw[←h.seed,hl];exact ha.2.2 _
   | inr k=>rw[←h.param,hr];exact Nat.zero_le _
theorem Aligned.rank(h:Aligned E F e j)(ord:MonomialOrder τ)
  [Module.Finite K V](hv:V≤ba8 E K D w A):
  finrank K V≤(∏i,(gone j A i+1)) *
   finrank (Param K ν) (fyZ (Param K ν) (dIt e K) V):=by
 rw[mul_comm]
 exact t9m e ord h.unz hv
theorem rqp(j:(κ ⊕ ν) ≃ ι)(A:ι→ℕ):
  (∏i,(A i+1))=(∏i,(gone j A i+1)) * ∏i,(adu j A i+1):=by
 rw[←Equiv.prod_comp j (fun i=>A i+1),Fintype.prod_sum_type,mul_comm]
 rfl
end
/- AtlasData71 -/
section
variable{σ ι K:Type} [Field K][Fintype σ][Fintype ι]
variable{E:(Fin 3 ⊕ ι) ≃ σ}{A:ι→ℕ}{d:ℕ→ℕ}{n:ℕ}{R:ℚ}
variable{V:Submodule K (MvPolynomial σ K)}
def ratio(d:ℕ→ℕ)(i:ℕ):ℚ:=d i/(d 0:ℚ)
structure fyv(E:(Fin 3 ⊕ ι) ≃ σ) (A:ι→ℕ) (V:Submodule K (MvPolynomial σ K))
  (n:ℕ)(R:ℚ)(d:ℕ→ℕ):Prop where
 size:Fintype.card σ=n
 aaS:2≤n
 volume:d 0=n.factorial*(14448^2*73576*∏i,(A i+1))
 d3a:aCN (fy4 E K A) (enlarge V) ⊥ n d
 second:kCm (fy4 E K A) (n-2)
 sub:enlarge V≤fy4 E K A
 pos:enlarge V≠ ⊥
 step:∀i,i+1≤n→ ratio d (i+1)≤ratio d i
 kCz:∀i,i+2≤n→ ratio d i*ratio d (i+2)≤ratio d (i+1)^2
 bound:R≤ratio d n
variable[Infinite K]
theorem fyJ(ord:MonomialOrder σ)(hcard:Fintype.card σ=n)
  (hv:V≤ba8 E K 88021 28892 A)(hn:V≠ ⊥)
  (hr:R≤6*(finrank K V:ℚ)/(92151602049024*∏i,((A i:ℚ)+1))):
  ∃d,fyv E A V n R d:=by
 subst n
 let φ:=anV K σ
 have m:ufi φ:=tTS K σ
 let G:=m9r E ord m hv hn
 have H:=uhe E m hv G rfl
 have hh:2≤Fintype.card σ:=by
  rw[←Fintype.card_congr E,Fintype.card_sum,Fintype.card_fin];omega
 have hs:enlarge V≤fy4 E K A:=
  fyB E hv Dp Dp (fun _=>le_rfl)
 have:=H.good.2
 have:=H.finite
 have:Module.Finite K (aB9 E φ A):=by
  unfold aB9
  infer_instance
 have:Module.Finite K (aDU φ (enlarge V) G.c):=by unfold aDU;infer_instance
 refine⟨G.p.d,rfl,hh,G.volume,H,uhf E m G (by omega),hs,?_,
  G.p.step,G.p.ufC,hr.trans G.bound⟩
 intro h
 have h₁:=G.p.sys.ufE
 simp[aDU,h] at h₁
omit [Infinite K] in
theorem fyv.unit(p:fyv E A V n R d):ratio d 0=1:=
 div_self (by exact_mod_cast (p.d3a.positive 0 (Nat.zero_le _)).ne')
omit [Infinite K] in
def fyv.three(p:fyv E A V 3 R d):ahk.Residual3 R where
 r₁:=ratio d 1
 r₂:=ratio d 2
 r₃:=ratio d 3
 bound:=(p.step 0 Dp).trans_eq p.unit
 step₂:=p.step 1 Dp
 step₃:=p.step 2 Dp
 rank:=p.bound
 hodge₁:=by simpa only[p.unit,one_mul] using p.kCz 0 Dp
 hodge₂:=p.kCz 1 Dp
omit [Infinite K] in
def fyv.four(p:fyv E A V 4 R d):ahk.j3K R where
 r₁:=ratio d 1
 r₂:=ratio d 2
 r₃:=ratio d 3
 r₄:=ratio d 4
 bound:=(p.step 0 Dp).trans_eq p.unit
 step₂:=p.step 1 Dp
 step₃:=p.step 2 Dp
 step₄:=p.step 3 Dp
 rank:=p.bound.trans (p.step 3 Dp)
 rank₄:=p.bound
 hodge₁:=by simpa only[p.unit,one_mul] using p.kCz 0 Dp
 hodge₂:=p.kCz 1 Dp
 hodge₃:=p.kCz 2 Dp
end
/- AtlasFrame71 -/
section
variable{σ τ ι κ ν K:Type} [Field K][Fintype τ][Fintype κ][Fintype ν][Fintype ι]
variable{E:(Fin 3 ⊕ ι) ≃ σ}{F:(Fin 3 ⊕ κ) ≃ τ}{e:(τ ⊕ ν) ≃ σ}
variable{j:(κ ⊕ ν) ≃ ι}{A:ι→ℕ}{D w:ℕ}
variable{V:Submodule K (MvPolynomial σ K)}
variable[Fintype σ][Infinite K]{n:ℕ}{R:ℚ}
theorem Aligned.data(h:Aligned E F e j)(ord:MonomialOrder τ)
  (hcard:Fintype.card τ=n)[Module.Finite K V]
  (hv:V≤ba8 E K 88021 28892 A)(hp:0<R)
  (hr:R≤6*(finrank K V:ℚ)/(92151602049024*∏i,((A i:ℚ)+1))):
  ∃d,fyv F (adu j A) (fyZ (Param K ν) (dIt e K) V) n R d:=by
 have:Infinite (Param K ν):=Infinite.of_injective _ (algebraMap K (Param K ν)).injective
 let W:=fyZ (Param K ν) (dIt e K) V
 have hc:=h.rank ord hv
 let b:= ∏i,(gone j A i+1)
 have hb:0<(b:ℚ):=by exact_mod_cast (show 0<b from Finset.prod_pos fun i _=>Nat.succ_pos _)
 have he:(∏i,((A i:ℚ)+1))=(b:ℚ) * ∏i,((adu j A i:ℚ)+1):=by
  exact_mod_cast rqp j A
 rw[he] at hr
 have hq:(finrank K V:ℚ)≤(b:ℚ)*finrank (Param K ν) W:=by exact_mod_cast hc
 have hw:R≤6*(finrank (Param K ν) W:ℚ) /
   (92151602049024 * ∏i,((adu j A i:ℚ)+1)):=by
  refine hr.trans ?_
  rw[mul_left_comm (92151602049024:ℚ),div_mul_eq_div_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply(div_le_iff₀ hb).mpr
  linarith only[hq]
 refine fyJ ord hcard (h.fto hv) ?_ hw
 intro hz
 change W= ⊥ at hz
 rw[hz,finrank_bot,Nat.cast_zero,mul_zero,zero_div] at hw
 exact not_lt_of_ge hw hp
end
end
section
open Finset MvPolynomial abk.Geometry
open scoped Classical
variable{σ K L τ F:Type} [Field K][Field L][Algebra K L][Field F][Algebra K F]
local notation "A" => MvPolynomial σ K
local notation "B" => MvPolynomial τ F
local notation "Germ" => MvPolynomial σ L
variable{w:σ→ℕ}{s t:ℕ}
variable{f g:MvPolynomial σ K}{x y:MvPolynomial τ F}
variable{I:Ideal (MvPolynomial σ K)}{J:Ideal (MvPolynomial τ F)}
variable{δ:MvPolynomial σ K →ₐ[K] L}{π:MvPolynomial σ K →ₐ[K] MvPolynomial τ F}
variable{ρ:MvPolynomial σ K →+* MvPolynomial σ L}
/- AtlasPass71 -/
section
theorem unH(ha:ρ f∉afE 0 1)(hb:ρ g∉afE 0 1):ρ (f*g)∉afE 0 1:=by
 rw[afF] at ha hb ⊢
 rw[map_mul,map_mul]
 exact mul_ne_zero ha hb
def unC(π:A →+* B)(ρ:A →+* Germ)(hc:umJ π ρ J)(t:ℕ):Ideal B where
 carrier:={x | lCn π ρ x t}
 zero_mem':=⟨0,1,⟨by simp,by rw[afF];simp⟩,by simp⟩
 add_mem':=by
  rintro x y ⟨a,b,⟨hx,hb⟩,ha⟩ ⟨c,d,⟨hy,hd⟩,he⟩
  refine⟨a*d+c*b,b*d,⟨?_,unH hb hd⟩,?_⟩
  · rw[map_add,map_mul,map_mul,hx,hy,map_mul];ring
  · rw[map_add,map_mul,map_mul]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ ha) (Ideal.mul_mem_right _ _ he)
 smul_mem':=by
  rintro y x ⟨a,b,⟨hx,hb⟩,ha⟩
  obtain⟨c,d,hy,hd⟩:=hc.cover y
  refine⟨c*a,d*b,⟨?_,unH hd hb⟩,?_⟩
  · rw[smul_eq_mul,map_mul,map_mul,hx,hy];ring
  · rw[map_mul]
    exact Ideal.mul_mem_left _ _ ha
theorem um2(π:A →+* B)(h:ρ f∈afE 0 t):lCn π ρ (π f) t:=
 ⟨f,1,⟨by simp,by rw[afF];simp⟩,h⟩
theorem um5(hc:umJ π.toRingHom ρ J){V:Submodule K A}
  (hv:∀f∈V,ρ f∈afE 0 t):
  hull (enlarge (fyZ F π V))≤unC π.toRingHom ρ hc t:=by
 let S:=unC π.toRingHom ρ hc t
 have h:fyZ F π V≤S.restrictScalars F:=by
  apply Submodule.span_le.mpr
  rintro _ ⟨f,hf,rfl⟩
  exact um2 π.toRingHom (hv f hf)
 apply Ideal.span_le.mpr
 exact show enlarge (fyZ F π V)≤S.restrictScalars F from
  fyN (fun f hf e _=>S.mul_mem_right _ (h hf))
theorem umZ(hc:umJ π.toRingHom ρ J)(hp:J.IsPrime)
  (h:x∈unC π.toRingHom ρ hc t)(ht:0<t):x∈J:=by
 obtain⟨a,b,⟨ha,hb⟩,hx⟩:=h
 have hu:=(hc.fCz a).mpr (show ρ a∈afE 0 1 from by
  rw[uek] at hx ⊢
  exact Ideal.pow_le_pow_right ht hx)
 rw[ha] at hu
 exact(hp.mem_or_mem hu).resolve_right ((hc.fCz b).not.mpr hb)
def Restriction(π:A →ₐ[K] B):Prop:=
 Function.Injective π∧ ∀x, ∃a b,π a=x*π b∧IsUnit (π b)
theorem restricted{ι:Type}(e:(τ ⊕ ι) ≃ σ)(K:Type)[Field K]:
  Restriction (dIt e K):=⟨fyV e K,uhw e⟩
theorem pwJ(σ K:Type)[Field K]:
  Restriction (AlgHom.id K (MvPolynomial σ K)):=
 ⟨fun _ _ h=>h,fun x=>⟨x,1,by simp⟩⟩
theorem Restriction.aeX(h:Restriction π)(hw:∀i,0<w i)(hj:J.IsPrime)
  (hδ:RingHom.ker δ=J.comap π):
  umJ π.toRingHom (branch δ w) J:=by
 have hx (x:A):π.toRingHom x∈J↔branch δ w x∈afE 0 1:=by
  rw[umV hw,←RingHom.mem_ker,hδ]
  rfl
 refine⟨fun x=> ?_,hx⟩
 obtain⟨a,b,ha,hb⟩:=h.2 x
 exact⟨a,b,ha,(hx b).not.mp (fun he=>hj.ne_top (Ideal.eq_top_of_isUnit_mem _ he hb))⟩
end
section
variable[Fintype σ]{N:Net K σ}
/- AtlasSight71 -/
section
theorem unD(hπ:Restriction π)(hw:∀i,0<w i)
  (hc:umJ π.toRingHom (branch δ w) J)(hf:f≠0)
  (h:lCn π.toRingHom (branch δ w) (π f*x) t):
  lCn π.toRingHom (branch δ w) x (t-dUP δ w f):=by
 obtain⟨a,b,hx⟩:=hc.cover x
 refine⟨a,b,hx,?_⟩
 by_cases ha:a=0
 · simp[ha]
 obtain⟨c,d,⟨h₁,h₂⟩,h₃⟩:=h
 have hd:δ d≠0:=(umV hw).not.mp h₂
 have hd':d≠0:=by rintro rfl;exact hd (map_zero _)
 have he:a*f*d=c*b:=by
  apply hπ.1
  simp only[AlgHom.toRingHom_eq_coe,RingHom.coe_coe] at hx h₁
  have hx':π a=x*π b:=hx.1
  rw[map_mul,map_mul,map_mul,hx',h₁]
  ring
 have hm:branch δ w (a*f*d)∈afE 0 t:=by
  rw[he,map_mul];exact Ideal.mul_mem_right _ _ h₃
 rw[umS hw (mul_ne_zero (mul_ne_zero ha hf) hd'),
  unA _ _ (mul_ne_zero ha hf) hd',unA _ _ ha hf,unB _ hd] at hm
 rw[umS hw ha];omega
theorem Net.umW(N:Net K σ)(hc:umJ π.toRingHom (branch δ N.w) J)
  {p:ℕ} [CharP L p](ha:N.Valid p)(ht:t≤N.T):
  hull (enlarge (fyZ F π (N.V t))) ≤
   unC π.toRingHom (branch δ N.w) hc (t-N.top (RingHom.ker δ)):=
 um5 hc fun _ hf=>(umX N.bound).mpr (N.order δ ha ht hf)
theorem Net.umT(N:Net K σ)(hπ:Restriction π)
  (hc:umJ π.toRingHom (branch δ N.w) J)
  {p:ℕ} [CharP L p](ha:N.Valid p)(ht:t≤N.T)(hf:f≠0)
  (he:π f=x*y):
  hull (aqm (enlarge (fyZ F π (N.V t))) x) ≤
   unC π.toRingHom (branch δ N.w) hc (t-N.top (RingHom.ker δ)-dUP δ N.w f):=by
 apply Ideal.span_le.mpr
 intro g hg
 apply unD hπ N.bound hc hf
 rw[he,mul_right_comm]
 exact Ideal.mul_mem_right _ _ (N.umW hc ha ht (Ideal.subset_span
  (show x*g∈enlarge (fyZ F π (N.V t)) from hg)))
theorem Net.azp(N:Net K σ)(hj:J.IsPrime)(ha:N.top (J.comap π)<t)
  (ht:t≤N.T):hull (enlarge (fyZ F π (N.V t)))≤J:=by
 have h:fyZ F π (N.V t)≤J.restrictScalars F:=by
  apply Submodule.span_le.mpr
  rintro _ ⟨f,hf,rfl⟩
  exact N.acv ht ha hf
 exact Ideal.span_le.mpr (show enlarge (fyZ F π (N.V t))≤J.restrictScalars F from
  fyN (fun _ hf _ _=>J.mul_mem_right _ (h hf)))
theorem Net.witness(N:Net K σ)(hj:J.IsPrime)(ha:t≤N.top (J.comap π)):
  ∃f∈N.V t,π f∉J:=by
 obtain⟨f,hf,hx⟩:=N.umO (hj.comap π).ne_top
 exact⟨f,N.mke ha hf,hx⟩
end
/- AtlasRegularPoint71 -/
section
variable{p:ℕ} [Fact p.Prime][CharP K p][IsAlgClosed K]
omit [Fintype σ] [Fact p.Prime] [CharP K p] [IsAlgClosed K] in
theorem kfc{i:σ}(h:pderiv i f≠0):
  (pderiv i f).totalDegree<f.totalDegree:=by
 obtain⟨d,hd,he⟩:=(pderiv i f).support.exists_mem_eq_sup (support_nonempty.mpr h)
  (fun a=>Finsupp.degree a)
 have hv:(d+Finsupp.single i 1).degree≤f.totalDegree:=
  Finset.le_sup (f:=fun a=>Finsupp.degree a) (rqz hd)
 change (pderiv i f).totalDegree=d.degree at he
 rw[he]
 rw[map_add,Finsupp.degree_single] at hv
 exact hv
theorem unc(h:∀i,pderiv i f=0):∃g:A,g^p=f:=by
 have hp:=(Fact.out:Nat.Prime p)
 have hex (a:σ →₀ ℕ) (ha:a∈f.support):∃g:A,g^p=monomial a (f.coeff a):=by
  have hd (i:σ):p∣a i:=by
   by_cases h₀:a i=0
   · rw[h₀];exact dvd_zero _
   apply(CharP.cast_eq_zero_iff K p _).mp
   by_contra hc
   have hh:=unL ha (Nat.pos_of_ne_zero h₀) hc
   simp[h] at hh
  obtain⟨c,hc⟩:=IsAlgClosed.exists_pow_nat_eq (f.coeff a) hp.pos
  let b:σ →₀ ℕ:=Finsupp.equivFunOnFinite.symm fun i=>a i/p
  have hb:p•b=a:=by
   ext i;rw[Finsupp.smul_apply,smul_eq_mul];exact Nat.mul_div_cancel' (hd i)
  exact⟨monomial b c,by rw[monomial_pow,hb,hc]⟩
 choose! g hg using hex
 refine⟨∑d∈f.support,g d,?_⟩
 rw[sum_pow_char]
 conv=>rhs;rw[as_sum f]
 exact sum_congr rfl hg
theorem unG(p:ℕ)[Fact p.Prime][CharP K p](hi:I.IsPrime)(hn:I≠ ⊥):
  ∃f∈I, ∃j,pderiv j f∉I:=by
 have hex:∃n, ∃f∈I,f≠0∧f.totalDegree=n:=by
  obtain⟨f,hf,h⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hn
  exact⟨_,f,hf,h,rfl⟩
 obtain⟨f,hf,h₀,hv⟩:=Nat.find_spec hex
 have hm (g:A) (hg:g∈I) (hn:g≠0):f.totalDegree≤g.totalDegree:=by
  rw[hv];exact Nat.find_min' hex ⟨g,hg,hn,rfl⟩
 refine⟨f,hf,?_⟩
 by_contra! hs
 have hu (i:σ):pderiv i f=0:=by
  by_contra ht
  exact(kfc ht).not_ge (hm _ (hs i) ht)
 obtain⟨g,rfl⟩:=unc (p:=p) hu
 have hg:g≠0:=by rintro rfl;exact h₀ (zero_pow (Fact.out:Nat.Prime p).ne_zero)
 have hx:=hi.mem_of_pow_mem _ hf
 have h₁:g.totalDegree≠0:=by
  intro h
  have he:=totalDegree_eq_zero_iff_eq_C.mp h
  have hc:g.coeff 0≠0:=fun hc=>hg (by rw[he,hc,map_zero])
  exact hi.ne_top (Ideal.eq_top_of_isUnit_mem _ hx (by rw[he];exact hc.isUnit.map C))
 have hpow:(g^p).totalDegree=p*g.totalDegree:=
  f2E (w:=fun a=>a.degree) (fun a b=>map_add _ _ _) hg p
 apply(hm _ hx hg).not_gt
 rw[hpow]
 simpa using Nat.mul_lt_mul_of_pos_right (Fact.out:Nat.Prime p).one_lt (Nat.pos_of_ne_zero h₁)
omit [Fintype σ] [Fact p.Prime] [CharP K p] [IsAlgClosed K] in
theorem unE(v:τ→σ){i:σ}(h:∀j,v j≠i)(f:MvPolynomial τ K):
  pderiv i (rename v f)=0:=by
 induction f using MvPolynomial.induction_on with
 | C c=>simp
 | add p q hp hq=>rw[map_add,map_add,hp,hq,add_zero]
 | mul_X f j hf=>rw[map_mul,rename_X,pderiv_mul,hf,pderiv_X_of_ne (h j)];simp
omit [Fact p.Prime] [CharP K p] [IsAlgClosed K] in
theorem um8[Fintype τ](hi:I.IsPrime)(v:τ→σ)(hd:dim I<Fintype.card τ):
  I.comap (rename v:MvPolynomial τ K →ₐ[K] A)≠ ⊥ := by
 intro h
 let φ:=(Ideal.Quotient.mkₐ K I).comp (rename v)
 have hinj:Function.Injective φ:=by
  apply(injective_iff_map_eq_zero φ).mpr
  intro f hf
  have hg:f∈I.comap (rename v:MvPolynomial τ K →ₐ[K] A):=
   show rename v f∈I from Ideal.Quotient.eq_zero_iff_mem.mp hf
  exact Ideal.mem_bot.mp (h ▸ hg)
 have hu:=trdeg_le_of_injective φ hinj
 rw[rPr hi] at hu
 exact(show ¬ (Fintype.card τ:Cardinal.{0})≤(dim I:Cardinal.{0}) by
  exact_mod_cast hd.not_ge) (by simpa using hu)
theorem unw(p:ℕ)[Fact p.Prime][CharP K p]
  (hi:I.IsPrime)(s:Finset σ)(hd:dim I<s.card):
  ∃f∈I, ∃j∈s,pderiv j f∉I∧ ∀i∉s,pderiv i f=0:=by
 let v:=fun i:s=>i.val
 have hh:=um8 hi v (by simpa using hd)
 obtain⟨f,hf,j,hj⟩:=unG (p:=p) (hi.comap _) hh
 refine⟨rename v f,hf,v j,j.property,?_,fun i h=>unE (i:=i) v (fun k he=>h (he ▸ (show v k∈s from k.property))) f⟩
 rw[pderiv_rename (show Function.Injective v from Subtype.val_injective)]
 exact hj
end
end
end
end baw.baA
end
end
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasSupport71 -/
noncomputable section
namespace baw.baA
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
section
open Finset MvPolynomial abk.Geometry Module
open scoped Classical
variable{σ τ ι K:Type} [Field K][Fintype τ][Fintype ι]
variable(e:(τ ⊕ ι) ≃ σ)
variable{A:ι→ℕ}{F:Set (σ →₀ ℕ)}{H:Set (τ →₀ ℕ)}
variable{V:Submodule K (MvPolynomial σ K)}{f:MvPolynomial σ K}
theorem unR{a b:σ →₀ ℕ}(h:keep e a=keep e b)(g:unx e a=unx e b):
  a=b:=by
 ext j
 obtain⟨i,rfl⟩:=e.surjective j
 cases i with
 | inl i=>exact DFunLike.congr_fun h i
 | inr i=>exact DFunLike.congr_fun g i
theorem unV(f:MvPolynomial σ K)(a:τ →₀ ℕ):
  (dIt e K f).coeff a=anV K ι
   (∑d∈f.support,if keep e d=a then monomial (unx e d) (f.coeff d) else 0):=by
 rw[map_sum]
 conv=>lhs;rw[as_sum f,map_sum,coeff_sum]
 apply sum_congr rfl
 intro d hd
 rw[ung,coeff_monomial]
 by_cases he:keep e d=a
 · simp[he]
 · simp[he,Ne.symm he]
theorem unZ (f : MvPolynomial σ K) :
    (dIt e K f).support = f.support.image (keep e) := by
  ext a
  rw [MvPolynomial.mem_support_iff,unV,map_ne_zero_iff _ (show Function.Injective (anV K ι)
    from IsFractionRing.injective _ _),Finset.mem_image]
  constructor
  · intro h
    by_contra! he
    apply h
    exact sum_eq_zero fun d hd => if_neg (he _ hd)
  rintro ⟨d,hd,rfl⟩ h
  have hz := congrArg (fun g : MvPolynomial ι K => g.coeff (unx e d)) h
  rw [coeff_sum,AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply,sum_eq_single_of_mem d hd,if_pos rfl,coeff_monomial,if_pos rfl] at hz
  · exact mem_support_iff.mp hd hz
  intro a ha hne
  split
  next he => rw [coeff_monomial];split
             · next h' => exact (hne (unR e he (by first | exact h' | exact h'.symm))).elim
             · rfl
  next => rw [AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply]
theorem uoY(w:(τ →₀ ℕ)→ℕ)(f:MvPolynomial σ K):
  wt w (dIt e K f)=wt (fun d=>w (keep e d)) f:=by
 rw[wt,unZ,Finset.sup_image]
 rfl
theorem unW(w:(τ →₀ ℕ)→ℕ)
  (h:∀x y,w (x+y)=w x+w y)(i:σ):
  wt w (dIt e K (pderiv i f))≤wt w (dIt e K f):=by
 rw[uoY,uoY]
 refine Finset.sup_le fun d hd=> ?_
 have hh:=Finset.le_sup (f:=fun a=>w (keep e a)) (rqz hd)
 have he:∀x y,keep e (x+y)=keep e x+keep e y:=by
  intros;ext;simp
 rw[he,h] at hh
 exact le_trans (Nat.le_add_right _ _) hh
theorem rp3{κ:Type}(E:(Fin 3 ⊕ κ) ≃ τ)(i:σ)(f:MvPolynomial σ K):
  dIt e K (pderiv i f)∈aDf E (dIt e K f):=
 (ba9 E).mpr ⟨unW _ _ (bcs E) i,
  unW _ _ (bcr E) i,fun j=>unW _ _ (fy8 E j) i⟩
end
section
open Finset MvPolynomial abk.Geometry
open scoped Classical
variable{σ K L τ F:Type} [Field K][Field L][Algebra K L][Field F][Algebra K F]
local notation "A" => MvPolynomial σ K
local notation "B" => MvPolynomial τ F
local notation "Germ" => MvPolynomial σ L
variable{w:σ→ℕ}{s t:ℕ}
variable{f g:MvPolynomial σ K}{x y:MvPolynomial τ F}
variable{I:Ideal (MvPolynomial σ K)}{J:Ideal (MvPolynomial τ F)}
variable{δ:MvPolynomial σ K →ₐ[K] L}{π:MvPolynomial σ K →ₐ[K] MvPolynomial τ F}
variable{ρ:MvPolynomial σ K →+* MvPolynomial σ L}
variable[Fintype σ]{N:Net K σ}
section
local notation "M" => idealOfVars σ L
local notation "XW" => unM L w
/- AtlasSlope71 -/
section
def slope(δ:A →ₐ[K] L)(w:σ→ℕ)(f:A):Germ:=
 ∑ i, C (δ (pderiv i f)) * «X» i ^ w i
theorem uoi(δ:A →ₐ[K] L)(w:σ→ℕ)(f g:A):
  slope δ w (f+g)=slope δ w f+slope δ w g:=by
 simp only[slope,map_add,add_mul,sum_add_distrib]
theorem uok(δ:A →ₐ[K] L)(w:σ→ℕ)(f:A)(j:σ):
  slope δ w (f * «X» j) = C (δ («X» j)) * slope δ w f + C (δ f) * «X» j ^ w j := by
 unfold slope
 simp only[pderiv_mul,map_add,map_mul,add_mul,sum_add_distrib]
 rw[mul_sum]
 have hs : ∑ i, C (δ f) * C (δ (pderiv i («X» j))) * «X» i ^ w i = C (δ f) * «X» j ^ w j := by
  rw[sum_eq_single j]
  · simp
  · intro i _ hi;simp[pderiv_X_of_ne (Ne.symm hi)]
  · simp
 rw[hs]
 congr 1
 apply sum_congr rfl
 intro i hi
 ring
theorem dGc(δ:A →ₐ[K] L)(hw:∀i,0<w i)(f:A):
  branch δ w f-C (δ f)-slope δ w f∈M*XW:=by
 induction f using MvPolynomial.induction_on with
 | C c=>
  rw[umQ,show δ (C c)=algebraMap K L c from δ.commutes _]
  simp[slope]
 | add f g hf hg=>
  rw[map_add,map_add,map_add,uoi]
  convert Ideal.add_mem _ hf hg using 1
  ring
 | mul_X f i hf=>
  have ha:branch δ w f-C (δ f)∈M:=by
   rw[←pow_one M,←uek,afF,map_sub,aeval_C,umU _ hw]
   exact sub_self _
  have hb : («X» i : Germ)^w i ∈ XW := Ideal.subset_span ⟨i,rfl⟩
  have hc:=Ideal.mul_mem_mul ha hb
  rw[map_mul,map_mul,map_mul,uok,umR]
  convert Ideal.add_mem _ (Ideal.mul_mem_left _ (C (δ («X» i))) hf) hc using 1
  ring
theorem un0(δ:A →ₐ[K] L)(hw:∀i,0<w i)(h:δ f=0)(hf:f∈I):
  slope δ w f∈I.map (branch δ w)⊔M*XW:=by
 have hh:=dGc δ hw f
 rw[h,map_zero,sub_zero] at hh
 have ht:branch δ w f∈I.map (branch δ w)⊔M*XW:=
  Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hf)
 simpa using Ideal.sub_mem _ ht (Ideal.mem_sup_right hh)
end
section
variable{Q:Ideal (MvPolynomial σ L)}{i j:σ}{u:Finset σ}
/- AtlasEliminate71 -/
section
def a6K(δ:A →ₐ[K] L)(w:σ→ℕ)(u:Finset σ):=
 ∀Q:Ideal Germ,(RingHom.ker δ).map (branch δ w)≤Q→M*unM L w≤Q →
  (∀i∈u,MvPolynomial.X i^w i∈Q)→unM L w≤Q
omit [Fintype σ] in
theorem uom{a:L}{z:Germ}(ha:a≠0)(hz:C a*z∈Q):z∈Q:=by
 have h:=Q.mul_mem_left (C a⁻¹) hz
 rwa[←mul_assoc,←map_mul,inv_mul_cancel₀ ha,map_one,one_mul] at h
omit [Fintype σ] in
theorem uoq{v:σ→Germ}(hi:i∈u)
  (h: ∑j∈u,v j∈Q)(ht:∀j∈u,j≠i→v j∈Q):v i∈Q:=by
 rw[←add_sum_erase _ _ hi] at h
 have hn: ∑j∈u.erase i,v j∈Q:=
  Ideal.sum_mem _ (fun j hj=>ht j (mem_erase.mp hj).2 (mem_erase.mp hj).1)
 simpa using Q.sub_mem h hn
theorem uoj(hw:∀i,0<w i)(hf:f∈RingHom.ker δ)
  (h:(RingHom.ker δ).map (branch δ w)≤Q)(hm:M*XW≤Q):
  slope δ w f∈Q:=sup_le h hm (un0 δ hw hf hf)
theorem pwM(δ:A →ₐ[K] L)(w:σ→ℕ):
  a6K δ w univ:=by
 intro Q _ _ h
 rw[unM]
 apply Ideal.span_le.mpr
 rintro _ ⟨i,rfl⟩
 exact h _ (mem_univ i)
theorem a6K.remove(S:a6K δ w u)(hw:∀i,0<w i)
  (hf:f∈RingHom.ker δ)(h₁:pderiv i f∉RingHom.ker δ)
  (h₂:∀j∉u,pderiv j f=0):a6K δ w (u.erase i):=by
 intro Q h hm hq
 apply S Q h hm
 intro j hj
 by_cases he:j=i
 · subst j
   refine uom (show δ (pderiv i f)≠0 from h₁)
    (uoq (mem_univ i) (uoj hw hf h hm) ?_)
   intro k _ hk
   by_cases hv:k∈u
   · exact Q.mul_mem_left _ (hq k (mem_erase.mpr ⟨hk,hv⟩))
   · simp[h₂ k hv]
 exact hq _ (mem_erase.mpr ⟨he,hj⟩)
theorem uon(hw:∀i,0<w i)
  (hf:f∈RingHom.ker δ)(h₁:pderiv i f∉RingHom.ker δ):
  a6K δ w (univ.erase i):=
 (pwM δ w).remove hw hf h₁ (by simp)
theorem uol(hw:∀i,0<w i)(hf:f∈RingHom.ker δ)
  (h:(RingHom.ker δ).map (branch δ w)≤Q)(hm:M*XW≤Q)(hne:i≠j)
  (hq:∀k∈(univ.erase i).erase j,MvPolynomial.X k^w k∈Q):
  C (δ (pderiv i f))*MvPolynomial.X i^w i+C (δ (pderiv j f))*MvPolynomial.X j^w j∈Q:=by
 let v:=fun k=>C (δ (pderiv k f))*MvPolynomial.X k^w k
 have hz: ∑k,v k∈Q:=uoj hw hf h hm
 rw[←add_sum_erase _ _ (mem_univ i),←add_sum_erase _ _
  (mem_erase.mpr ⟨hne.symm,mem_univ _⟩),←add_assoc] at hz
 have hn: ∑k∈(univ.erase i).erase j,v k∈Q:=
  Ideal.sum_mem _ (fun k hk=>Q.mul_mem_left _ (hq k hk))
 simpa[v] using Q.sub_mem hz hn
theorem uoo(hw:∀i,0<w i)(hf:f∈RingHom.ker δ)(hg:g∈RingHom.ker δ)
  (hne:i≠j)(amJ:pderiv i f*pderiv j g-pderiv j f*pderiv i g∉RingHom.ker δ):
  a6K δ w ((univ.erase i).erase j):=by
 intro Q h hm hq
 have h₁:=uol hw hf h hm hne hq
 have h₂:=uol hw hg h hm hne hq
 let d:=δ (pderiv i f)*δ (pderiv j g)-δ (pderiv j f)*δ (pderiv i g)
 have hd:d≠0:=by
  rw[RingHom.mem_ker,map_sub,map_mul,map_mul] at amJ
  exact amJ
 rw[unM]
 apply Ideal.span_le.mpr
 rintro _ ⟨k,rfl⟩
 by_cases hi:k=i
 · subst k
   apply uom hd
   dsimp only[d]
   rw[map_sub,map_mul,map_mul]
   convert Q.sub_mem (Q.mul_mem_left (C (δ (pderiv j g))) h₁)
    (Q.mul_mem_left (C (δ (pderiv j f))) h₂) using 1
   ring
 by_cases hj:k=j
 · subst k
   apply uom hd
   dsimp only[d]
   rw[map_sub,map_mul,map_mul]
   convert Q.sub_mem (Q.mul_mem_left (C (δ (pderiv i f))) h₂)
    (Q.mul_mem_left (C (δ (pderiv i g))) h₁) using 1
   ring
 exact hq k (mem_erase.mpr ⟨hj,mem_erase.mpr ⟨hi,mem_univ _⟩⟩)
end
/- AtlasFill71 -/
section
variable{b:ℕ}
def pwF(w:σ→ℕ)(u:Finset σ):= ∏i,if i∈u then 1 else w i
theorem un7(w:σ→ℕ)(hi:i∈u):
  pwF w (u.erase i)=pwF w u*w i:=by
 have h:∀j,(if j∈u.erase i then 1 else w j) =
   (if j∈u then 1 else w j)*(if j=i then w i else 1):=by
  intro j;by_cases he:j=i
  · subst j;simp[hi]
  · simp[he]
 simp only[pwF,h,prod_mul_distrib]
 simp
theorem a6K.limit(h:a6K δ w u)(hw:∀i,0<w i):
  ∀m,amX ((RingHom.ker δ).map (branch δ w)) 0 m ≤
   pwF w u*(m+u.card).choose u.card:=by
 apply acs
 apply h
 · exact le_sup_of_le_left le_sup_left
 · exact le_sup_right
 · intro i hi
   have hn : («X» i : Germ) ∈ via ((RingHom.ker δ).map (branch δ w)) u :=
    Ideal.mem_sup_right (Ideal.subset_span ⟨i,hi,rfl⟩)
   exact Ideal.mem_sup_left (Ideal.pow_mem_of_mem _ hn _ (hw i))
theorem a6K.complete[IsAlgClosed K](p:ℕ)[Fact p.Prime][CharP K p]
  (h:a6K δ w u)(hw:∀i,0<w i)
  (hb:∀i∈u,w i≤b)(hd:dim (RingHom.ker δ)≤u.card):
  ∃v,a6K δ w v∧v.card=dim (RingHom.ker δ) ∧
   pwF w v≤pwF w u*b^(u.card-dim (RingHom.ker δ)):=by
 induction u using Finset.strongInductionOn with
 | _ u ih=>
  rcases hd.eq_or_lt with he|he
  · exact⟨u,h,he.symm,by rw[he,Nat.sub_self,pow_zero,mul_one]⟩
  obtain⟨f,hf,i,hi,h₁,h₂⟩:=unw p (RingHom.ker_isPrime δ) u he
  have hc:=card_erase_of_mem hi
  obtain⟨v,hv,hh,hm⟩:=ih (u.erase i) (erase_ssubset hi) (h.remove hw hf h₁ h₂)
   (fun j hj=>hb j (mem_erase.mp hj).2) (by omega)
  refine⟨v,hv,hh,hm.trans ?_⟩
  rw[un7 w hi,show u.card-dim (RingHom.ker δ) =
   (u.erase i).card-dim (RingHom.ker δ)+1 by omega,pow_succ',←mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (hb i hi))
end
end
end
/- AtlasTerrain71 -/
section
variable[Finite τ]{n b r:ℕ}
omit [Fintype σ] in
theorem uor(σ K:Type)[Field K]:
  tangent (⊥ : Ideal (MvPolynomial σ K))= ⊥ := by
 apply bot_unique
 intro f h
 apply Ideal.mem_bot.mpr
 ext d
 have hm:homogeneousComponent d.degree f ∈
   (⊥ : Ideal (MvPolynomial σ K))⊔idealOfVars σ K^(d.degree+1):=h _
 rw[bot_sup_eq] at hm
 have hh:=(mem_pow_idealOfVars_iff' _ _).mp hm d (by omega)
 rw[coeff_homogeneousComponent,if_pos rfl] at hh
 exact hh
theorem un1(h:Fintype.card σ=n):
  lwM (⊥ : Ideal A) n=1:=by
 rw[lwM,uor,←h,←pwB K σ,t9h,affineDegree_bot]
theorem unQ(hπ:Function.Injective π)(ρ:A →+* Germ):
  umY π.toRingHom ρ ⊥ = ⊥ := by
 have h:Ideal.comap π.toRingHom (⊥ : Ideal B)= ⊥ := by
  ext a
  rw[Ideal.mem_comap,Ideal.mem_bot,Ideal.mem_bot]
  exact map_eq_zero_iff _ hπ
 rw[umY,h,Ideal.map_bot]
theorem uou(hc:umJ π.toRingHom ρ J)(hp:J.IsPrime)
  (hd:dim (tangent (umY π.toRingHom ρ J))≤dim J+r)(I:Ideal B):
  (hc.test hp r hd).mass n I=lwM (umY π.toRingHom ρ I) (n+r):=rfl
theorem uov(hc:umJ π.toRingHom ρ J)(hp:J.IsPrime)
  (hd:dim (tangent (umY π.toRingHom ρ J))≤dim J+r)
  (hπ:Function.Injective π)(h:Fintype.card σ=n+r):
  (hc.test hp r hd).mass n ⊥ = 1:=by
 rw[uou,unQ hπ,un1 h]
end
end
/- AtlasCollect71 -/
section
open Finset abk.Geometry
open scoped Classical
variable{σ k ι:Type} [Field k][Finite σ]
local notation "R" => MvPolynomial σ k
variable{I P:Ideal (MvPolynomial σ k)}
variable{D:Submodule k (MvPolynomial σ k)}
variable{n:ℕ}{S:List (Ideal (MvPolynomial σ k))}
variable{U:Finset ι}{T:ι→hJd σ k}
variable{v b:ι→ℚ}{g:Ideal (MvPolynomial σ k)→ℚ}
theorem m6j(hi:P.IsPrime)(hn:dim P=n)(hg:0≤g P)
  (hd:∀i∈U,dim (T i).center=n)
  (hinj:Set.InjOn (fun i=>(T i).center) U)
  (hc:∀i∈U,v i*(T i).mass n (T i).center≤g (T i).center):
  ∑i∈U,v i*(T i).mass n P≤g P:=by
 by_cases hx:∃i∈U,(T i).center=P
 · obtain⟨i,hi',rfl⟩:=hx
   rw[sum_eq_single_of_mem i hi']
   · exact hc i hi'
   intro j hj hne
   have ha:¬ (T i).center≤(T j).center:=
    fun h=>hne (hinj hj hi' (hJX hi (T j).prime.ne_top h
     (by rw[hd j hj,hn])).symm)
   rw[(T j).away ha,mul_zero]
 push Not at hx
 rw[sum_eq_zero]
 · exact hg
 intro i h
 have ha:¬ P≤(T i).center:=fun ht=>
  hx i h (hJX hi (T i).prime.ne_top ht (by rw[hd i h,hn])).symm
 rw[(T i).away ha,mul_zero]
theorem qq3{m:ι→Ideal R→ℚ}
  (h:∀P∈S, ∑i∈U,v i*m i P≤g P):
  (∑i∈U,v i*(S.map (m i)).sum)≤(S.map g).sum:=by
 induction S with
 | nil=>simp
 | cons P S ih=>
  simp only[List.map_cons,List.sum_cons,mul_add,Finset.sum_add_distrib]
  exact add_le_add (h P (by simp)) (ih (fun Q hQ=>h Q (by simp[hQ])))
theorem nlg
  (hs:∀P∈S,P.IsPrime∧dim P=n)(hg:∀P∈S,0≤g P)
  (hd:∀i∈U,dim (T i).center=n)
  (hinj:Set.InjOn (fun i=>(T i).center) U)
  (hc:∀i∈U,v i*(T i).mass n (T i).center≤g (T i).center):
  (∑i∈U,v i*(S.map ((T i).mass n)).sum)≤(S.map g).sum:=
 qq3 (m:=fun i=>(T i).mass n) fun P hP=>
  m6j (hs P hP).1 (hs P hP).2 (hg P hP) hd hinj hc
variable[Infinite k]
theorem collect(hD:amg D)(hs:∀P∈S,P.IsPrime∧dim P=n)
  (hd:∀i∈U,dim (T i).center=n)
  (hinj:Set.InjOn (fun i=>(T i).center) U)
  (hc:∀i∈U,v i*(T i).mass n (T i).center≤deg (T i).center D)
  (hm:∀i∈U,b i≤v i*(S.map ((T i).mass n)).sum):
  (∑i∈U,b i)≤fee D S:=
 (sum_le_sum hm).trans (nlg (g:=fun P=>deg P D) hs
  (fun P _=>rO6 hD P) hd hinj hc)
end
/- AtlasProbe71 -/
section
open Finset MvPolynomial abk.Geometry
open scoped Classical
variable{σ K L τ F:Type} [Field K][Field L][Algebra K L][Field F][Algebra K F]
local notation "A" => MvPolynomial σ K
local notation "B" => MvPolynomial τ F
local notation "Germ" => MvPolynomial σ L
variable{w:σ→ℕ}{s t:ℕ}
variable{f g:MvPolynomial σ K}{x y:MvPolynomial τ F}
variable{I:Ideal (MvPolynomial σ K)}{J:Ideal (MvPolynomial τ F)}
variable{δ:MvPolynomial σ K →ₐ[K] L}{π:MvPolynomial σ K →ₐ[K] MvPolynomial τ F}
variable{ρ:MvPolynomial σ K →+* MvPolynomial σ L}
variable[Fintype σ]{N:Net K σ}
variable[Finite τ]{n b r:ℕ}
variable{c p:ℕ}{u:Finset σ}
def bb3(P:Ideal A)[P.IsPrime]:A →ₐ[K] FractionRing (A ⧸ P):=
 (IsScalarTower.toAlgHom K (A ⧸ P) _).comp (Ideal.Quotient.mkₐ K P)
theorem bb6(P:Ideal A)[P.IsPrime]:RingHom.ker (bb3 P)=P:=by
 ext f
 rw[RingHom.mem_ker]
 change algebraMap (A ⧸ P) (FractionRing (A ⧸ P)) (Ideal.Quotient.mk P f)=0↔_
 rw[map_eq_zero_iff _ (IsFractionRing.injective _ _),Ideal.Quotient.eq_zero_iff_mem]
theorem un8(δ:A →ₐ[K] L)(w:σ→ℕ)(hf:f≠0){i:σ}
  (hi:pderiv i f≠0):
  dUP δ w f-w i≤dUP δ w (pderiv i f):=by
 rw[bb8 hi,original,←pderiv_map]
 exact((bb8 (δ:=δ) (w:=w) hf).mp le_rfl).partial i
theorem bcd(K L:Type)[Field K][Field L][Algebra K L](p:ℕ)
  [CharP K p]:CharP L p:=by
 refine⟨fun m=> ?_⟩
 rw[←CharP.cast_eq_zero_iff K p m,←map_eq_zero_iff (algebraMap K L)
  (algebraMap K L).injective,map_natCast]
def van(N:Net K σ)(I:Ideal A)(f:A):ℕ:=
 if h:I.IsPrime then dUP (bb3 I) N.w f else 0
theorem bch(N:Net K σ)(hp:I.IsPrime)(f:A):
  van N I f=dUP (bb3 I) N.w f:=dif_pos hp
theorem bci(N:Net K σ)(I:Ideal A)(hf:f≠0)(hg:g≠0):
  van N I (f*g)=van N I f+van N I g:=by
 by_cases hp:I.IsPrime
 · simp only[bch N hp,unA _ _ hf hg]
 · simp[van,hp]
theorem bcj(N:Net K σ)(hp:I.IsPrime)(hf:f≠0):
  0<van N I f↔f∈I:=by
 rw[bch N hp,gdB N.bound hf,←RingHom.mem_ker,bb6]
theorem rqB(N:Net K σ)(hp:I.IsPrime)(hf:f≠0){i:σ}
  (hi:pderiv i f≠0):van N I f-N.w i≤van N I (pderiv i f):=by
 rw[bch N hp,bch N hp]
 exact un8 _ _ hf hi
structure pud(N:Net K σ) (π:A →ₐ[K] B) (J:Ideal B) (n b:ℕ) where
 T:hJd τ F
 center:T.center=J
 initial:T.mass n ⊥ = 1
 bound:T.mass (dim J) J≤b
 direct:∀f≠0,T.order (π f) (van N (J.comap π) f)
 acv:∀x t,T.order x t→0<t→x∈J
 level:∀t≤N.T, ∀x∈enlarge (fyZ F π (N.V t)),T.order x (t-N.top (J.comap π))
 adt:∀t≤N.T, ∀(x y:B) (f:A),π f=x*y→f≠0 →
  ∀g∈aqm (enlarge (fyZ F π (N.V t))) x,
   T.order g (t-N.top (J.comap π)-van N (J.comap π) f)
theorem pwD[IsAlgClosed K][Fact p.Prime][CharP K p]
  (hπ:Restriction π)(hj:J.IsPrime)(ha:N.Valid p)
  (hs:letI:=hj.comap π;a6K (bb3 (J.comap π)) N.w u)
  (hb:∀i∈u,N.w i≤c)(hd:dim (J.comap π)≤u.card)
  (hn:dim J+r=dim (J.comap π))(hn':Fintype.card σ=n+r)
  (hm:pwF N.w u*c^(u.card-dim (J.comap π))≤b):
  Nonempty (pud N π J n b):=by
 letI:=hj.comap π
 let δ:=bb3 (J.comap π)
 have he:RingHom.ker δ=J.comap π:=bb6 _
 have hc:=hπ.aeX N.bound hj he
 obtain⟨v,hv,hvd,hvb⟩:=a6K.complete p hs N.bound hb (by rw[bb6];exact hd)
 have hu:=hv.limit N.bound
 rw[bb6] at hvd hvb
 rw[bb6,hvd,←hn] at hu
 obtain⟨h₁,h₂⟩:=unq _ hu
 have hx:dim (tangent (umY π.toRingHom (branch δ N.w) J))≤dim J+r:=h₁
 letI:=bcd K (FractionRing (A ⧸ J.comap π)) p
 refine⟨hc.test hj r hx,rfl,uov hc hj hx hπ.1 hn',?_,?_,?_,?_,?_⟩
 · rw[uou];exact h₂.trans (Nat.cast_le.mpr (hvb.trans hm))
 · intro f hf
   rw[bch N (hj.comap π)]
   exact um2 π.toRingHom ((umS N.bound hf).mpr le_rfl)
 · intro x t h ht
   exact umZ hc hj h ht
 · intro t ht x hx'
   have hh:=N.umW hc ha ht (Ideal.subset_span hx')
   rw[he] at hh
   exact hh
 · intro t ht x y f he' hf g hg
   rw[bch N (hj.comap π)]
   have hh:=N.umT hπ hc ha ht hf he' (Ideal.subset_span hg)
   rw[he] at hh
   exact hh
end
end baw.baA
end
/- AtlasTariff71 -/
noncomputable section
namespace baw.baA
set_option backward.isDefEq.respectTransparency false
open Module Finset MvPolynomial abk.Geometry
open scoped Classical Pointwise
set_option maxHeartbeats 1250000
set_option maxRecDepth 13000
universe uK
variable{σ ι K:Type uK} [Field K][Fintype σ]
local notation "R" => MvPolynomial σ K
variable{M N:Submodule K (MvPolynomial σ K)}{f g:MvPolynomial σ K}
variable(E:(Fin 3 ⊕ ι) ≃ σ){D w m:ℕ}{A:ι→ℕ}
variable[Fintype ι][Infinite K]{L:Type uK} [Field L][Algebra K L]
variable{φ:MvPolynomial σ K →ₐ[K] L}{n:ℕ}
theorem uod (A : ι → ℕ) (hf : f ≠ 0) (hd : Fintype.card σ = n+1) :
    Coeff (fun i => col (Ideal.span {f}) (fy4 E K A^i)) n
      (symbol (⊥ : Ideal R) (aDf E f :: List.replicate n (fy4 E K A))) := by
  have hd' : dim (⊥ : Ideal R) ≤ n+1 := by rw [pwB,hd]
  have hx := (NZ.bot hf).aFO hd'
  rw [bot_sup_eq] at hx
  have he := (fyD E (D:=88024) (m:=14448) (by decide) (fun i => A i + 1) hf).symbol
    (pwH E K A) (hFj E K A) (fyP E f) hd'
  rw [he]
  exact ifH _ (hFj E K A) (pwH E K A) hx
theorem uoe(A:ι→ℕ)(hf:f≠0)(hd:Fintype.card σ=n+1):
  agx E (fy4 E K A) n (f^2)=2*agx E (fy4 E K A) n f:=by
 have hB:=hFj E K A
 apply le_antisymm
 · have hs:=(uod E A (pow_ne_zero 2 hf) hd).compare
    (swN (uod E A hf hd) 2) (by
     refine⟨0,?_⟩
     intro i _
     have:=(hB.pow i).2
     have hh:=(fyD E (D:=88024) (m:=14448) (by decide)
      (fun i=>A i+1) hf).trim (fyP E f).1 i
     simpa using ugk (A:=(fy4 E K A)^i) f hh 2)
   unfold agx mixed
   exact_mod_cast hs
 rw[two_mul,pow_two]
 exact aE5 E _ hB (by rw[pwB,hd]) hf hf
omit [Infinite K] [Fintype ι] in
theorem shrink(hf:f≠0)(hd:wt (fsQ E) f≤D)(hw:wt (fsP E) f≤w)
  (ha:∀i,wt (fsT E i) f≤A i):
  f*g∈ba8 E K D w A↔g∈ba8 E K (D-wt (fsQ E) f)
   (w-wt (fsP E) f) (fun i=>A i-wt (fsT E i) f):=by
 by_cases hg:g=0
 · simp[hg]
 have he (u:(σ →₀ ℕ)→ℕ) (hu:∀x y,u (x+y)=u x+u y)
   (t:ℕ)(hh:wt u f≤t):wt u (f*g)≤t↔wt u g≤t-wt u f:=by
  unfold wt at *
  rw[bcA _ hu hf hg];omega
 rw[ba9 E,ba9 E,he _ (bcs E) _ hd,he _ (bcr E) _ hw]
 simp only[he _ (fy8 E _) _ (ha _)]
omit [Infinite K] in
theorem uoh(hf:f≠0)(hd:wt (fsQ E) f≤D)(hw:wt (fsP E) f≤w)
  (ha:∀i,wt (fsT E i) f≤A i):
  col (Ideal.span {f}) (ba8 E K D w A)=(finrank K (ba8 E K D w A):ℤ) -
   finrank K (ba8 E K (D-wt (fsQ E) f) (w-wt (fsP E) f)
   (fun i=>A i-wt (fsT E i) f)):=by
 have:=(fyC E K D w A).2
 have:=(fyC E K (D-wt (fsQ E) f) (w-wt (fsP E) f)
  (fun i=>A i-wt (fsT E i) f)).2
 have hh:=ugf (A:=ba8 E K (D-wt (fsQ E) f) (w-wt (fsP E) f)
  (fun i=>A i-wt (fsT E i) f)) (B:=ba8 E K D w A) (NZ.bot hf)
  (fun _=>(shrink E hf hd hw ha).mpr) (by
   simp only[Submodule.restrictScalars_bot,bot_sup_eq]
   exact fun _=>(shrink E hf hd hw ha).mp)
 rwa[bot_sup_eq,ifo,ifo] at hh
omit [Infinite K] in
theorem unO(hd:2*m≤D)(A:ι→ℕ):
  finrank K (ba8 E K D (2*m) A)=(m+1)^2*(D-m+1) * ∏i,(A i+1):=by
 have hp:=ifi E K hd A 1
 rw[pow_one] at hp
 simpa only[one_mul] using hp
def uos(A:ι→ℕ)(x y:ℕ)(z:ι→ℕ)(q:ℕ):ℤ:=
 (q*14448+1:ℤ)^2*(q*73576+1)*(∏i,((q:ℤ)*((A i:ℤ)+1)+1)) -
  ((q:ℤ)*14448+1-y)^2*((q:ℤ)*73576+1-2*x+y)*(∏i,((q:ℤ)*((A i:ℤ)+1)+1-2*z i))
omit [Infinite K] in
theorem uot(A:ι→ℕ)(hf:f≠0):
  ∃k, ∀q≥k,col (Ideal.span {f^2}) (fy4 E K A^q) =
   uos A (wt (fsQ E) f) (wt (fsP E) f) (fun i=>wt (fsT E i) f) q:=by
 let x:=wt (fsQ E) f
 let y:=wt (fsP E) f
 let z:=fun i=>wt (fsT E i) f
 refine⟨2*x+y+2*univ.sup z,?_⟩
 intro q hq
 have hs (i:ι):2*z i≤q*(A i+1):=by
  have hx:z i≤univ.sup z:=Finset.le_sup (f:=z) (mem_univ i)
  rw[Nat.mul_succ];omega
 have hd:2*(q*14448-y)≤q*88024-2*x:=by omega
 have hw:q*28896-2*y=2*(q*14448-y):=by omega
 rw[fy4,hJg E (m:=14448) (by decide)]
 rw[uoh E (pow_ne_zero 2 hf) (by rw[f2E (bcs E) hf];change 2*x≤_;omega)
  (by rw[f2E (bcr E) hf];change 2*y≤_;omega)
  (fun i=>by rw[f2E (fy8 E i) hf];exact hs i)]
 rw[f2E (bcs E) hf,f2E (bcr E) hf,
  show(fun i=>q*(A i+1)-wt (fsT E i) (f^2))=(fun i=>q*(A i+1)-2*z i) by
   funext i;rw[f2E (fy8 E i) hf]]
 change (finrank K (ba8 E K (q*88024) (q*28896) (fun i=>q*(A i+1))):ℤ) -
  finrank K (ba8 E K (q*88024-2*x) (q*28896-2*y) (fun i=>q*(A i+1)-2*z i)) =
  uos A x y z q
 rw[hw,unO E hd,show q*28896=2*(q*14448) by omega,unO E (by omega),
  show q*88024-q*14448=q*73576 by rw[←Nat.mul_sub]]
 have hv:q*14448-y≤q*88024-2*x:=by omega
 have hs':∀i,((q*(A i+1)-2*z i+1:ℕ):ℤ)=(q:ℤ)*((A i:ℤ)+1)+1-2*z i:=by
  intro i;rw[Nat.cast_add,Nat.cast_sub (hs i)];push_cast;ring
 unfold uos
 simp only[Nat.cast_sub hv,Nat.cast_sub (show y≤q*14448 by omega),
  Nat.cast_sub (show 2*x≤q*88024 by omega),Nat.cast_mul,Nat.cast_pow,Nat.cast_prod,
  hs',Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
 ring
end baw.baA
end
section
set_option maxHeartbeats 1250000
/- AtlasMarginal71 -/
section
set_option maxRecDepth 12000
noncomputable section
namespace baw.baA
open Finset Module MvPolynomial
open scoped Classical Pointwise
variable{K E L ι σ:Type} [Field K][Field E][Field L][Algebra K E][Algebra K L]
 [Algebra E L][IsScalarTower K E L][Fintype ι]
variable{A B:Submodule K L}{d e:G ι}
variable{V:ι→ Submodule K L}{θ:MvPolynomial ι K →ₐ[K] E}{x y:L}
def rYD(θ:MvPolynomial ι K →ₐ[K] E):= ∀x:E, ∃p q,θ q≠0∧θ p/θ q=x
theorem aNC.aDU(hm:rYD θ)(hx:aNC (seed θ L) B x)
  (r:E):aNC (seed θ L) B (r•x):=by
 obtain⟨d,c,hc,hc0,hcx⟩:=hx
 obtain⟨a,b,hb,rfl⟩:=hm r
 obtain⟨u,hu⟩:=uhi (L:=L) θ a
 obtain⟨v,hv⟩:=uhi (L:=L) θ b
 have h0:algebraMap E L (θ b)≠0:=(map_ne_zero_iff _ (algebraMap E L).injective).mpr hb
 have ht:=fun i=>(uhh (L:=L) θ i).1
 refine⟨(u⊔v)+d,_,ucw (udX ht (le_sup_right:v≤u⊔v) hv) hc,
  mul_ne_zero h0 hc0,?_⟩
 rw[Algebra.smul_def,map_div₀,mul_mul_mul_comm,mul_div_cancel₀ _ h0]
 exact uc8 (udX ht (le_sup_left:u≤u⊔v) hu) hcx
theorem un6 (hm : rYD θ) (hx : x ∈ «over» E B) :
  aNC (seed θ L) B x:=by
 induction hx using Submodule.span_induction with
 | mem y hy=>exact aNC.base hy
 | zero=>exact aNC.base (B.zero_mem)
 | add _ _ _ _ h₁ h₂=>exact h₁.add h₂
 | smul r _ _ h=>exact h.aDU hm r
theorem un3 (hm : rYD θ) [Module.Finite K A] (h : «over» E A ≤ «over» E B) :
  ∃e, ∃c:L,c≠0∧ ∀x∈A,c*x∈ag9 (seed θ L) B e:=by
 obtain⟨s,hs,eq⟩:=Submodule.fg_def.mp (Submodule.FG.of_finite (N:=A))
 obtain⟨e,c,_,hc,hh⟩:=t9J s hs (fun x hx=>
  un6 hm (h (rYJ E (show x∈A from eq ▸ Submodule.subset_span hx))))
 have hi:A≤(ag9 (seed θ L) B e).comap (LinearMap.mulLeft K c):=by
  rw[←eq]
  exact Submodule.span_le.mpr (fun _ hx=>hh _ hx)
 exact⟨e,c,hc,fun _ hx=>hi hx⟩
variable{κ:Type} [Fintype κ]{U:κ→ Submodule K (MvPolynomial ι K)}
variable{l:List κ}{a b:ℤ}
def pull(θ:MvPolynomial ι K →ₐ[K] E)(L:Type)[Field L][Algebra K L]
  [Algebra E L][IsScalarTower K E L](U:κ→ Submodule K (MvPolynomial ι K)):=
 fun i=>(U i).map (rYG θ L).toLinearMap
theorem uof (hm : rYD θ) (hu : Valid U) [Module.Finite K A] (h : «over» E A ≤ «over» E B) :
  ∃e, ∃c:L,c≠0∧ ∀x∈A,c*x∈ag9 (pull θ L U) B e:=by
 obtain⟨e,c,hc,hh⟩:=un3 hm h
 obtain⟨k,hk⟩:=hu.2 _ (kcL K e).2
 rw[product_pow] at hk
 refine⟨fun _=>k,c,hc,fun x hx=> ?_⟩
 have hv:=hh x hx
 rw[ag9,uhj] at hv
 have ht:=Submodule.map_mono (f:=(rYG θ L).toLinearMap) hk
 rw[uha] at ht
 exact(mul_le_mul_left ht B) hv
theorem un4[Infinite K](hm:rYD θ)(hu:Valid U)[Module.Finite K A]
  [Module.Finite K B] (h : «over» E A ≤ «over» E B)
  (ha:c6V (fun d=>steps l (size (pull θ L U) A) d=a))
  (hb:c6V (fun d=>steps l (size (pull θ L U) B) d=b)):a≤b:=by
 have:∀i,Module.Finite K (pull θ L U i):=by
  intro i;have:=(hu.1 i).2;unfold pull;infer_instance
 obtain⟨e,c,hc,ht⟩:=uof hm hu h
 obtain⟨r,hr⟩:=hb
 obtain⟨d,⟨hh,ht'⟩,hu'⟩:=((ha.both (size_le hc ht l)).both
  (show c6V (fun d=>r≤d) from ⟨r,fun _ h=>h⟩)).use
 rw[hh,hr (d+e) (fun i=>(hu' i).trans (Nat.le_add_right _ _))] at ht'
 exact ht'
omit [Fintype κ] in
theorem uop(l:List κ)(f:G κ→ℤ)(a:ℤ)(d:G κ):
  steps l (fun t=>a*f t) d=a*steps l f d:=by
 induction l generalizing f with
 | nil=>rfl
 | cons i l ih=>
  rw[steps,steps,show step i (fun t=>a*f t)=fun t=>a*step i f t from by
   funext t;rw[step,step,mul_sub],ih]
theorem uog(hu:Valid U){γ:Type} [Fintype γ]{y:γ→ L}
  (hy:LinearIndependent E y)(θ:MvPolynomial ι K →ₐ[K] E):
  size (pull θ L U) (Submodule.span K (Set.range y)) =
   fun d=>(Fintype.card γ:ℤ)*col (RingHom.ker θ) (d4m U d):=by
 funext d
 have:∀i,Module.Finite K (U i):=fun i=>(hu.1 i).2
 have:=ucH U d
 let M:=(d4m U d).map θ.toLinearMap
 have he:d4m (pull θ L U) d=M.map (IsScalarTower.toAlgHom K E L).toLinearMap:=by
  unfold M pull
  rw[←uha,←Submodule.map_comp];rfl
 have:Module.Finite K M:=by unfold M;infer_instance
 rw[size,ag9,he,uhm M hy,ssH θ,Nat.cast_mul]
theorem un5[Infinite K](hm:rYD θ)(hu:Valid U)[Module.Finite K A]
  (ha:c6V (fun d=>steps l (size (pull θ L U) A) d=a))
  (hb:c6V (fun d=>steps l (fun d=>col (RingHom.ker θ) (d4m U d)) d=b)):
  a = (finrank E («over» E A):ℤ) * b := by
 let v := Module.finBasis E («over» E A)
 let y:=fun i=>(v i).val
 let B:=Submodule.span K (Set.range y)
 have hB:Module.Finite K B:=Module.Finite.iff_fg.mpr (Submodule.fg_span (Set.finite_range _))
 have hs : «over» E B = «over» E A := by
  unfold B
  rw [«over»,Submodule.span_span_of_tower]
  exact ugI («over» E A) v
 have hy:LinearIndependent E y:=v.linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr
  («over» E A).injective_subtype)
 have hh:c6V (fun d=>steps l (size (pull θ L U) B) d =
   (finrank E («over» E A):ℤ) * b) := by
  refine hb.mp (fun d hd=> ?_)
  unfold B
  rw[uog hu hy,Fintype.card_fin,uop,hd]
 exact le_antisymm (un4 hm hu hs.ge ha hh) (un4 hm hu hs.le hh ha)
end baw.baA
end
end
section
set_option maxRecDepth 11000
noncomputable section
namespace baw.baA
open Module Finset MvPolynomial abk.Geometry
open scoped Classical Pointwise
/- AtlasHorizontal71 -/
section
variable{K E L ι σ κ:Type} [Field K][Field E][Field L][Algebra K E][Algebra K L]
 [Algebra E L][IsScalarTower K E L][Fintype ι][Fintype κ][Finite σ]
local notation "R" => MvPolynomial ι K
local notation "S" => MvPolynomial σ K
variable{A:Submodule K (MvPolynomial ι K)}{U:κ→ Submodule K (MvPolynomial ι K)}
variable{l:List (Submodule K (MvPolynomial ι K))}
variable{θ:MvPolynomial ι K →ₐ[K] E}{δ:MvPolynomial σ K →ₐ[K] L}
variable{π:MvPolynomial ι K →ₐ[K] MvPolynomial σ K}
variable{I:Ideal (MvPolynomial ι K)}{J:Ideal (MvPolynomial σ K)}
def carry(π:R →ₐ[K] S)(A:Submodule K R):=A.map π.toLinearMap
theorem rOX(π:R →ₐ[K] S)(h:amg A):amg (carry π A):=by
 have:=h.2
 exact⟨⟨1,h.1,map_one π⟩,by unfold carry;infer_instance⟩
theorem unT(π:R →ₐ[K] S)(h:Valid U):
  Valid (extend (carry π ∘ U) (standard σ K)):=by
 have h₀:∀i,amg (extend (carry π ∘ U) (standard σ K) i):=by
  rintro (_|i)
  · exact ptD _ _
  · exact rOX π (h.1 i)
 exact⟨h₀,(ptC σ K).inc (ud1 (fun i=>(h₀ i).1) none)⟩
theorem unP(h:δ.comp π=rYG θ L)(hu:Valid U)
  (B:Submodule K S)[Module.Finite K B]:
  (fun d=>col (RingHom.ker δ) (ag9 (carry π ∘ U) B d)) =
   size (pull θ L U) (B.map δ.toLinearMap):=by
 funext d
 have:∀i,Module.Finite K ((carry π ∘ U) i):=fun i=>(rOX π (hu.1 i)).2
 rw[ssH δ,size,ag9,ag9,Submodule.map_mul,uha]
 have he:(fun i=>((carry π ∘ U) i).map δ.toLinearMap)=pull θ L U:=by
  funext i;rw[Function.comp_apply,carry,←Submodule.map_comp,pull,←h];rfl
 rw[he]
variable[Infinite K]
theorem unX(h:δ.comp π=rYG θ L)(hu:Valid U)
  (t:List κ)(hd:dim (RingHom.ker δ)≤t.length):
  ∃k:ℕ, ∀m≥k,c6V (fun d=>steps t
   (size (pull θ L U) ((standard σ K^m:Submodule K S).map δ.toLinearMap)) d =
    symbol (RingHom.ker δ) (t.map (carry π ∘ U))):=by
 have hv:∀D∈t.map (carry π ∘ U), ∃i,extend (carry π ∘ U) (standard σ K) i=D:=by
  intro D hD;obtain⟨i,_,rfl⟩:=List.mem_map.mp hD;exact⟨some i,rfl⟩
 obtain⟨k,hk⟩:=c6V.uniform (sxv (unT π hu) hv
  (I:=RingHom.ker δ) (by simpa using hd))
 refine⟨k,fun m hm=> ?_⟩
 have:=((ptD σ K).pow m).2
 rw[←unP h hu,udT]
 refine⟨fun _=>k,fun d hd'=> ?_⟩
 let e:G (Option κ):=fun o=>o.elim m d
 have hh:=hk e (by rintro (_|i);exact hm;exact hd' i)
 rw[udW] at hh
 exact hh
def rYH(E:Type)[Field E][Algebra E L](δ:S →ₐ[K] L)(m:ℕ):=
 finrank E («over» E ((standard σ K ^ m : Submodule K S).map δ.toLinearMap))
theorem unU(E:Type)[Field E][Algebra K E][Algebra E L]
  [IsScalarTower K E L](δ:S →ₐ[K] L)(m:ℕ):
  0<rYH E δ m:=by
 have:=((ptD σ K).pow m).2
 have h : (1:L) ∈ «over» E ((standard σ K ^ m : Submodule K S).map δ.toLinearMap) :=
  rYJ E ⟨1,((ptD σ K).pow m).1,map_one δ⟩
 have hh : Nontrivial («over» E ((standard σ K ^ m : Submodule K S).map δ.toLinearMap)) :=
  ⟨⟨⟨1,h⟩,0,fun he=>one_ne_zero (congrArg Subtype.val he)⟩⟩
 exact Module.finrank_pos
theorem horizontal(hm:rYD θ)(h:δ.comp π=rYG θ L)
  (hl:hEW l)(hd:dim (RingHom.ker δ)≤l.length)
  (hq:dim (RingHom.ker θ)≤l.length):
  ∃k:ℕ, ∀m≥k,mixed (RingHom.ker δ) (l.map (carry π)) =
   (rYH E δ m:ℚ)*mixed (RingHom.ker θ) l:=by
 let U:=canon l
 have hu:=sso hl
 obtain⟨t,ht⟩:=udI (W:=U) (t:=l) (fun _ h=>ssn h)
 have hd':dim (RingHom.ker δ)≤t.length:=hd.trans_eq ((congrArg List.length ht.symm).trans (List.length_map U))
 obtain⟨k,hk⟩:=unX h hu t hd'
 have hb:c6V (fun d=>steps t (fun d=>col (RingHom.ker θ) (d4m U d)) d =
   symbol (RingHom.ker θ) l):=by
  rw[udS,ht]
  exact sxv hu (fun _ h=>ssn h) hq
 refine⟨k,fun m hm'=> ?_⟩
 have:=((ptD σ K).pow m).2
 have hh:=un5 hm hu (hk m hm') hb
 rw[←List.map_map,ht] at hh
 unfold mixed rYH
 rw[hh,Int.cast_mul,Int.cast_natCast]
theorem uoc(hm:rYD θ)(h:δ.comp π=rYG θ L)
  (hd:dim (RingHom.ker δ)=dim (RingHom.ker θ)):
  ∃d:ℕ,0<d∧ ∀l:List (Submodule K R),hEW l →
   dim (RingHom.ker θ)≤l.length →
   mixed (RingHom.ker δ) (l.map (carry π))=(d:ℚ)*mixed (RingHom.ker θ) l:=by
 let I:=RingHom.ker θ
 let p:=List.replicate (dim I) (standard ι K)
 have hp:hEW p:=hEW.replicate (ptD _ _) _
 have hq:dim (RingHom.ker θ)≤p.length:=(List.length_replicate ..).ge
 have hpos:0<mixed I p:=pta (RingHom.ker_isPrime θ).ne_top
  (ptD _ _) (ptC _ _)
 obtain⟨r,hr⟩:=horizontal hm h hp (hd.le.trans hq) hq
 refine⟨rYH E δ r,unU _ _ _,?_⟩
 intro l hl hd'
 obtain⟨s,hs⟩:=horizontal hm h hl (hd.le.trans hd') hd'
 have he:=(hr (r+s) (by omega)).symm.trans (hr r le_rfl)
 rw[hs (r+s) (by omega),mul_right_cancel₀ hpos.ne' he]
end
/- AtlasCarried71 -/
section
variable{K E L ι σ κ:Type} [Field K][Field E][Field L][Algebra K E][Algebra K L]
 [Algebra E L][IsScalarTower K E L][Fintype ι][Fintype κ][Fintype σ]
local notation "R" => MvPolynomial ι K
local notation "S" => MvPolynomial σ K
variable{A:Submodule K (MvPolynomial ι K)}{U:κ→ Submodule K (MvPolynomial ι K)}
variable{l:List (Submodule K (MvPolynomial ι K))}
variable{θ:MvPolynomial ι K →ₐ[K] E}{δ:MvPolynomial σ K →ₐ[K] L}
variable{π:MvPolynomial ι K →ₐ[K] MvPolynomial σ K}
variable{I:Ideal (MvPolynomial ι K)}{J:Ideal (MvPolynomial σ K)}
open scoped nonZeroDivisors
theorem rYI(I:Ideal R)[I.IsPrime]:rYD (bb3 I):=by
 intro x
 obtain⟨u,v,hv,hu⟩:=IsFractionRing.div_surjective (R ⧸ I) x
 obtain⟨a,rfl⟩:=Ideal.Quotient.mk_surjective u
 obtain⟨b,rfl⟩:=Ideal.Quotient.mk_surjective v
 exact⟨a,b,(map_ne_zero_iff (algebraMap (R ⧸ I) (FractionRing (R ⧸ I)))
  (IsFractionRing.injective _ _)).mpr
  (mem_nonZeroDivisors_iff_ne_zero.mp hv),hu⟩
theorem rPp[Infinite K](hj:J.IsPrime)
  (π:R →ₐ[K] S)(hd:dim J=dim (J.comap π)):
  ∃d:ℕ,0<d∧ ∀l:List (Submodule K R),hEW l →
   dim (J.comap π)≤l.length →
   mixed J (l.map (carry π))=(d:ℚ)*mixed (J.comap π) l:=by
 let I:=J.comap π
 let:I.IsPrime:=hj.comap π
 let L:=FractionRing (S ⧸ J)
 let E:=FractionRing (R ⧸ I)
 let ψ:=(bb3 J).comp π
 have he:RingHom.ker ψ=I:=congrArg (fun Q:Ideal S=>Q.comap π) (bb6 J)
 let g:=Ideal.Quotient.liftₐ I ψ (fun x hx=>show x∈RingHom.ker ψ by rw[he];exact hx)
 have hg:Function.Injective g:=by
  apply(injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain⟨a,rfl⟩:=Ideal.Quotient.mk_surjective x
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (by rw[←he];exact hx)
 let u:E →ₐ[K] L:=IsFractionRing.liftAlgHom hg
 let:Algebra E L:=u.toRingHom.toAlgebra
 let:IsScalarTower K E L:=IsScalarTower.of_algebraMap_eq fun x=>(u.commutes x).symm
 have h:(bb3 J).comp π=rYG (bb3 I) L:=by
  apply AlgHom.ext
  intro x
  change ψ x=u (algebraMap (R ⧸ I) E (Ideal.Quotient.mk I x))
  rw[show u=IsFractionRing.liftAlgHom hg from rfl,IsFractionRing.liftAlgHom_apply,
   IsFractionRing.lift_algebraMap]
  rfl
 have hh:=uoc (rYI I) h (by rw[bb6,bb6];exact hd)
 rw[bb6,bb6] at hh
 exact hh
end
end baw.baA
end
end
section
set_option maxRecDepth 12000
noncomputable section
namespace baw.baA
section
open Finset Module MvPolynomial abk.Geometry
open scoped Classical Pointwise
variable{K:Type} [Field K]
local notation "P4" => MvPolynomial (Fin 4) K
local notation "D4" => G (Fin 4)
variable{d e:G (Fin 4)}{a:Fin 4 →₀ ℕ}{f g:MvPolynomial (Fin 4) K}
/- AtlasTrap71 -/
section
def a5y(d:D4):={x:Fin 4 →₀ ℕ |
  x 0+x 1≤d 0+d 1∧x 1≤d 1∧x 2≤d 2∧x 3≤d 3}
def uoy(K:Type)[Field K](d:D4):=restrictSupport K (a5y d)
def uoC(d:D4):=
 Σ j:Fin (d 1+1),Fin (d 0+d 1-j.val+1)×Fin (d 2+1)×Fin (d 3+1)
instance uoK (d:D4):Fintype (uoC d):=by unfold uoC;infer_instance
def uoB(d:D4):a5y d ≃ uoC d where
 toFun:=fun ⟨x,hx⟩=>⟨⟨x 1,Nat.lt_succ_iff.mpr hx.2.1⟩,
  ⟨x 0,Nat.lt_succ_iff.mpr (Nat.le_sub_of_add_le hx.1)⟩,
  ⟨x 2,Nat.lt_succ_iff.mpr hx.2.2.1⟩,⟨x 3,Nat.lt_succ_iff.mpr hx.2.2.2⟩⟩
 invFun:=fun ⟨⟨j,hj⟩,⟨i,hi⟩,⟨a,ha⟩,⟨b,hb⟩⟩=>
  ⟨Finsupp.equivFunOnFinite.symm ![i,j,a,b],by
   change i+j≤d 0+d 1∧j≤d 1∧a≤d 2∧b≤d 3
   change i<d 0+d 1-j+1 at hi
   omega⟩
 left_inv:=fun x=>Subtype.ext (by ext i;fin_cases i<;>rfl)
 right_inv:=by rintro ⟨⟨j,hj⟩,⟨i,hi⟩,⟨a,ha⟩,⟨b,hb⟩⟩;rfl
theorem uoL(K:Type)[Field K](d:D4):amg (uoy K d):=by
 let:=Fintype.ofEquiv _ (uoB d).symm
 exact⟨by simp[uoy,mem_restrictSupport_iff,a5y],
  Module.Finite.of_basis (basisRestrictSupport K _)⟩
theorem uoT(u v:ℕ):
  2*(∑i∈range (v+1),(u+v-i+1))=(v+1)*(2*u+v+2):=by
 have ht:(∑i∈range (v+1),(u+v-i+1)) + ∑i∈range (v+1),i=(v+1)*(u+v+1):=by
  rw[←sum_add_distrib]
  exact(sum_congr rfl (g:=fun _=>u+v+1)
   (fun i hi=>by have:=mem_range.mp hi;omega)).trans (by simp)
 have hx:=Finset.sum_range_id_mul_two (v+1)
 rw[Nat.add_sub_cancel] at hx
 nlinarith
theorem uoO(K:Type)[Field K](d:D4):
  2*finrank K (uoy K d)=(d 1+1)*(2*d 0+d 1+2)*(d 2+1)*(d 3+1):=by
 let:=Fintype.ofEquiv _ (uoB d).symm
 rw[uoy,finrank_eq_card_basis (basisRestrictSupport K _),Fintype.card_congr (uoB d)]
 change 2*Fintype.card (Σ j:Fin (d 1+1),Fin (d 0+d 1-j.val+1)×Fin (d 2+1) ×
  Fin (d 3+1))=_
 rw[Fintype.card_sigma]
 simp only[Fintype.card_prod,Fintype.card_fin]
 rw[←sum_mul,←Finset.sum_range (fun i=>d 0+d 1-i+1),←mul_assoc,uoT]
 ring
theorem uoG(K:Type)[Field K](d e:D4):
  uoy K (d+e)=uoy K d*uoy K e:=by
 have he:a5y (d+e)=a5y d+a5y e:=by
  ext x
  simp only[a5y,Set.mem_ofPred_eq,Pi.add_apply,Set.mem_add]
  constructor
  · intro hx
    let j:=min (x 1) (d 1)
    let i:=min (x 0) (d 0+d 1-j)
    let y:Fin 4 →₀ ℕ:=Finsupp.equivFunOnFinite.symm
     ![i,j,min (x 2) (d 2),min (x 3) (d 3)]
    have hy:y≤x:=by
     intro t;fin_cases t<;>exact min_le_left _ _
    refine⟨y,?_,x-y,?_,add_tsub_cancel_of_le hy⟩
    · change i+j≤d 0+d 1∧j≤d 1∧min (x 2) (d 2)≤d 2∧min (x 3) (d 3)≤d 3
      unfold i j;omega
    · change x 0-i+(x 1-j)≤e 0+e 1∧x 1-j≤e 1∧x 2-min (x 2) (d 2)≤e 2 ∧
       x 3-min (x 3) (d 3)≤e 3
      unfold i j;omega
  · rintro ⟨u,hu,v,hv,rfl⟩
    simp only[Finsupp.add_apply];omega
 rw[uoy,he,restrictSupport_add];rfl
theorem uoX(K:Type)[Field K]:uoy K (0:D4)=1:=by
 have he:a5y (0:D4)=0:=by
  ext x
  constructor
  · intro h
    change x 0+x 1≤0+0∧x 1≤0∧x 2≤0∧x 3≤0 at h
    change x=0
    ext i;rw[Finsupp.zero_apply];fin_cases i
    · change x 0=0;omega
    · change x 1=0;omega
    · change x 2=0;omega
    · change x 3=0;omega
  · rintro rfl;exact⟨le_rfl,le_rfl,le_rfl,le_rfl⟩
 rw[uoy,he]
 simp
def uoA(K:Type)[Field K](i:Fin 4):=uoy K (dVs i)
theorem uoN(K:Type)[Field K](d:D4):
  d4m (uoA K) d=uoy K d:=by
 have hh (s:Finset (Fin 4)):
   d4m (uoA K) (∑i∈s,d i•dVs i)=uoy K (∑i∈s,d i•dVs i):=by
  induction s using Finset.induction_on with
  | empty=>rw[sum_empty,uc0,uoX]
  | @insert i s hi ih=>
   rw[sum_insert hi,ucY,uoG,ih]
   congr 1
   generalize d i=a
   induction a with
   | zero=>rw[zero_smul,uc0,uoX]
   | succ a ih=>rw[succ_nsmul,ucY,uoG,ih,ucZ];rfl
 simpa only[sa9] using hh univ
theorem uoW(K:Type)[Field K]:Valid (uoA K):=by
 have hh:∀i,amg (uoA K i):=fun _=>uoL _ _
 refine⟨hh,ifg (ud2 fun i=>(hh i).1) ?_⟩
 intro i
 rw[product,uoN,MvPolynomial.X]
 apply(monomial_mem_restrictSupport K).mpr
 left
 fin_cases i<;>simp[a5y]
end
/- AtlasTrapRank71 -/
section
def uoE(i:Fin 4)(a:Fin 4 →₀ ℕ):=if i=0 then a 0+a 1 else a i
def uow(f:P4)(i:Fin 4):=wt (uoE i) f
theorem uoF(i:Fin 4)(a b:Fin 4 →₀ ℕ):
  uoE i (a+b)=uoE i a+uoE i b:=by
 unfold uoE;split<;>simp only[Finsupp.add_apply]<;>omega
theorem uox(hf:f≠0)(hg:g≠0)(i:Fin 4):
  uow (f*g) i=uow f i+uow g i:=bcA _ (uoF i) hf hg
theorem uoM:f∈uoy K d↔uow f 0≤d 0+d 1∧uow f 1≤d 1 ∧
  uow f 2≤d 2∧uow f 3≤d 3:=by
 rw[uoy,mem_restrictSupport_iff]
 have h (a:Fin 4 →₀ ℕ):a∈a5y d↔uoE 0 a≤d 0+d 1 ∧
   uoE 1 a≤d 1∧uoE 2 a≤d 2∧uoE 3 a≤d 3:=by
  simp[uoE,a5y]
 constructor
 · intro hx
   exact⟨Finset.sup_le fun a ha=>((h a).mp (hx ha)).1,
    Finset.sup_le fun a ha=>((h a).mp (hx ha)).2.1,
    Finset.sup_le fun a ha=>((h a).mp (hx ha)).2.2.1,
    Finset.sup_le fun a ha=>((h a).mp (hx ha)).2.2.2⟩
 · rintro ⟨h₁,h₂,h₃,h₄⟩ a ha
   exact(h a).mpr ⟨(le_sup (f:=uoE 0) ha).trans h₁,
    (le_sup (f:=uoE 1) ha).trans h₂,
    (le_sup (f:=uoE 2) ha).trans h₃,(le_sup (f:=uoE 3) ha).trans h₄⟩
def un2(f:P4)(d:D4):D4:=
 ![d 0-uow f 0+uow f 1,d 1-uow f 1,d 2-uow f 2,d 3-uow f 3]
theorem uoV(hf:f≠0)(hd:uow f≤d):
  f*g∈uoy K d↔g∈uoy K (un2 f d):=by
 by_cases hg:g=0
 · simp[hg]
 have h₀:uow f 0≤d 0:=hd 0
 have h₁:uow f 1≤d 1:=hd 1
 have h₂:uow f 2≤d 2:=hd 2
 have h₃:uow f 3≤d 3:=hd 3
 rw[uoM,uoM]
 simp only[uox hf hg,show un2 f d 0=d 0-uow f 0+uow f 1 from rfl,
  show un2 f d 1=d 1-uow f 1 from rfl,
  show un2 f d 2=d 2-uow f 2 from rfl,
  show un2 f d 3=d 3-uow f 3 from rfl]
 omega
theorem uoH(hf:f≠0)(hd:uow f≤d):
  col (Ideal.span {f}) (uoy K d)=(finrank K (uoy K d):ℤ) -
   finrank K (uoy K (un2 f d)):=by
 have:=(uoL K d).2
 have:=(uoL K (un2 f d)).2
 have hh:=ugf (A:=uoy K (un2 f d)) (B:=uoy K d) (NZ.bot hf)
  (fun _=>(uoV hf hd).mpr) (by
   simp only[Submodule.restrictScalars_bot,bot_sup_eq]
   exact fun _=>(uoV hf hd).mp)
 rwa[bot_sup_eq,ifo,ifo] at hh
def uoD(d:D4):ℤ:=
 ((d 1:ℤ)+1)*(2*(d 0:ℤ)+d 1+2)*(d 2+1)*(d 3+1)
def uoz(e d:D4):ℤ:=
 uoD d-((d 1:ℤ)-e 1+1)*(2*((d 0:ℤ)-e 0+e 1)+(d 1-e 1:ℤ)+2)*
  ((d 2:ℤ)-e 2+1)*((d 3:ℤ)-e 3+1)
theorem uoJ(K:Type)[Field K](d:D4):
  2*(finrank K (uoy K d):ℤ)=uoD d:=by
 unfold uoD
 exact_mod_cast uoO K d
theorem uoI(hf:f≠0)(hd:uow f≤d):
  2*col (Ideal.span {f}) (d4m (uoA K) d)=uoz (uow f) d:=by
 rw[uoN,uoH hf hd,mul_sub,uoJ,uoJ,uoz]
 congr 1
 unfold uoD
 rw[show un2 f d 0=d 0-uow f 0+uow f 1 from rfl,
  show un2 f d 1=d 1-uow f 1 from rfl,
  show un2 f d 2=d 2-uow f 2 from rfl,
  show un2 f d 3=d 3-uow f 3 from rfl,
  Nat.cast_add,Nat.cast_sub (hd 0),Nat.cast_sub (hd 1),
  Nat.cast_sub (hd 2),Nat.cast_sub (hd 3)]
end
/- AtlasTrapSteps71 -/
section
theorem uoU[Infinite K](l:List (Fin 4))(hf:f≠0)(hl:l.length=3)
  (k:ℕ)(h:∀d,steps l (uoz (uow f)) d=2*k):
  mixed (Ideal.span {f}) (l.map (uoA K))=k:=by
 have hh:dim (Ideal.span {f})≤3:=by
  have ht:=(NZ.bot hf).aFO (n:=3) (by rw[pwB,Fintype.card_fin])
  rwa[bot_sup_eq] at ht
 unfold mixed
 suffices symbol (Ideal.span {f}) (l.map (uoA K))=k by rw[this,Int.cast_natCast]
 refine ueg (uoW K) (fun D hD=> ?_) (by simpa[hl] using hh) ?_
 · obtain⟨i,_,rfl⟩:=List.mem_map.mp hD;exact⟨i,rfl⟩
 refine⟨uow f,fun d hd=> ?_⟩
 have he:=udh (f:=fun x=>(2:ℤ)*col (Ideal.span {f}) (d4m (uoA K) x))
  (g:=uoz (uow f)) l (fun _ hx=>uoI hf hx) d hd
 rw[uop,udS,h] at he
 exact mul_left_cancel₀ (by norm_num:(2:ℤ)≠0) he
theorem uoQ(e d:D4):steps [0,2,3] (uoz e) d=2*e 1:=by
 simp[steps,step,uoz,uoD,dVs]
 ring
theorem uoP(e d:D4):steps [1,2,3] (uoz e) d=2*e 0:=by
 simp[steps,step,uoz,uoD,dVs]
 ring
theorem uoS(e d:D4):steps [1,1,2] (uoz e) d=2*e 3:=by
 simp[steps,step,uoz,uoD,dVs]
 ring
theorem uoR(e d:D4):steps [1,1,3] (uoz e) d=2*e 2:=by
 simp[steps,step,uoz,uoD,dVs]
 ring
end
end
/- AtlasGeomBase71 -/
section
open Module MvPolynomial Finset abk.Geometry
open scoped Classical
variable{σ τ K L ι:Type} [Field K][Field L][Algebra K L]
local notation "A" => MvPolynomial σ K
local notation "B" => MvPolynomial σ L
variable{I:Ideal (MvPolynomial σ K)}{b:Basis ι K L}
variable{x:σ→K}{s:Finset ι}{a:ι→MvPolynomial σ K}
theorem expand(b:Basis ι K L)(f:B):
  ∃s:Finset ι, ∃a:ι→ A,f= ∑i∈s,C (b i)*original L (a i):=by
 let s:=f.support.biUnion fun d=>(b.repr (f.coeff d)).support
 let a:=fun i=> ∑d∈f.support,monomial d ((b.repr (f.coeff d)) i)
 refine⟨s,a,?_⟩
 simp only[a,map_sum,Finset.mul_sum]
 rw[sum_comm]
 conv=>lhs;rw[as_sum f]
 refine sum_congr rfl fun d hd=> ?_
 have he:(∑i∈s,(b.repr (f.coeff d)) i•b i)=f.coeff d:=by
  refine(Finset.sum_subset (show(b.repr (f.coeff d)).support⊆s from
   fun _ hi=>mem_biUnion.mpr ⟨d,hd,hi⟩) ?_).symm.trans (b.linearCombination_repr _)
  intro i _ hi
  rw[Finsupp.notMem_support_iff.mp hi,zero_smul]
 conv=>lhs;rw[←he,map_sum]
 refine sum_congr rfl fun i _=> ?_
 rw[original,map_monomial,C_mul_monomial,Algebra.smul_def,mul_comm]
def ascend(L:Type)[Field L][Algebra K L](x:σ→K):=
 fun i=>algebraMap K L (x i)
theorem unN(L:Type)[Field L][Algebra K L](x:σ→K)(g:A):
  aeval (ascend L x) (original L g)=algebraMap K L (aeval x g):=by
 induction g using MvPolynomial.induction_on with
 | C c=>simp[original]
 | add f g hf hg=>simp only[map_add,hf,hg]
 | mul_X f i hf=>rw[map_mul,map_mul,hf,map_mul,map_mul];simp[original,ascend]
theorem unS:
  aeval (ascend L x) (∑i∈s,C (b i)*original L (a i))=0↔
   ∀i∈s,aeval x (a i)=0:=by
 have he:aeval (ascend L x) (∑i∈s,C (b i)*original L (a i)) =
   ∑i∈s,aeval x (a i)•b i:=by
  rw[map_sum]
  apply sum_congr rfl
  intro i hi
  rw[map_mul,unN,aeval_C,Algebra.smul_def,mul_comm]
  rfl
 rw[he]
 exact⟨fun h=>linearIndependent_iff'.mp b.linearIndependent s (fun i=>aeval x (a i)) h,
  fun h=>sum_eq_zero fun i hi=>by rw[h i hi,zero_smul]⟩
def un9(L:Type)[Field L][Algebra K L](I:Ideal A):Ideal (MvPolynomial σ L):=
 Ideal.map (original L) I
theorem uob(h:(∑i∈s,C (b i)*original L (a i))∈un9 L I)
  (hx:x∈zeroLocus K I):∀i∈s,aeval x (a i)=0:=by
 have he:un9 L I≤RingHom.ker (aeval (ascend L x):B →ₐ[L] L):=by
  apply Ideal.map_le_iff_le_comap.mpr
  intro g hg
  rw[Ideal.mem_comap,RingHom.mem_ker,unN,hx g hg,map_zero]
 exact unS.mp (he h)
variable[Finite σ][IsAlgClosed K]
theorem unY(hp:I.IsPrime):
  (∑i∈s,C (b i)*original L (a i))∈un9 L I↔ ∀i∈s,a i∈I:=by
 constructor
 · intro h i hi
   rw[←IsPrime.vanishingIdeal_zeroLocus (K:=K) I]
   exact fun x hx=>uob h hx i hi
 intro h
 exact Ideal.sum_mem _ fun i hi=>Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (h i hi))
theorem uoa(L:Type)[Field L][Algebra K L](hp:I.IsPrime):
  (un9 L I).IsPrime:=by
 let b:=Module.Free.chooseBasis K L
 have hv:∀x∈zeroLocus K I,un9 L I≤RingHom.ker
   (aeval (ascend L x):MvPolynomial σ L →ₐ[L] L):=by
  intro x hx
  apply Ideal.map_le_iff_le_comap.mpr
  intro g hg
  rw[Ideal.mem_comap,RingHom.mem_ker,unN,hx g hg,map_zero]
 refine⟨?_,?_⟩
 · intro he
   apply hp.ne_top
   rw[←IsPrime.vanishingIdeal_zeroLocus (K:=K) I]
   apply(Ideal.eq_top_iff_one _).mpr
   intro x hx
   have h₁:=hv x hx (show(1:MvPolynomial σ L)∈un9 L I by rw[he];exact Submodule.mem_top)
   rw[RingHom.mem_ker,map_one] at h₁
   exact(one_ne_zero h₁).elim
 intro f g h
 obtain⟨s,a,rfl⟩:=expand b f
 obtain⟨t,c,rfl⟩:=expand b g
 rw[unY hp,unY hp]
 by_contra! he
 obtain⟨⟨i,hi,ha⟩,⟨j,hj,hc⟩⟩:=he
 have ht:a i*c j∈I:=by
  rw[←IsPrime.vanishingIdeal_zeroLocus (K:=K) I]
  intro x hx
  have hh:=hv x hx h
  rw[RingHom.mem_ker,map_mul,mul_eq_zero,unS,unS] at hh
  rw[map_mul,mul_eq_zero]
  exact hh.imp (fun t=>t i hi) (fun t=>t j hj)
 exact(hp.mem_or_mem ht).elim ha hc
end
end baw.baA
end
end
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
noncomputable section
namespace a6D.Sections
open Module Finset MvPolynomial baw baw.baA
open scoped Classical Pointwise
universe u
variable{σ ν K:Type u}{ι:Type*} [Field K]
variable(E:(Fin 3 ⊕ ν) ≃ σ)
def multiplicity(s:Finset ι)(j:ι→σ)(x:σ):ℕ:=
 (s.filter fun i=>j i=x).card
def l4y(s:Finset ι)(j:ι→σ):σ →₀ ℕ:=
 ∑i∈s,Finsupp.single (j i) 1
theorem tSX(s:Finset ι)(j:ι→σ)(x:σ):
  l4y s j x=multiplicity s j x:=by
 simp[l4y,Finsupp.finsetSum_apply,Finsupp.single_apply,multiplicity]
private theorem tSY(j:σ)(c:K):
  two K (factor j c)≤ba8 E K (fsQ E (Finsupp.single j 1))
   (fsP E (Finsupp.single j 1)) (fun x=>fsT E x (Finsupp.single j 1)):=by
 let B:=ba8 E K (fsQ E (Finsupp.single j 1))
  (fsP E (Finsupp.single j 1)) (fun x=>fsT E x (Finsupp.single j 1))
 have h:(1:Submodule K (MvPolynomial σ K))≤B:=Submodule.one_le.mpr (ifk E)
 have hx : «X» j ∈ B := (monomial_mem_restrictSupport K).mpr
  (.inl ⟨le_rfl,le_rfl,fun _=>le_rfl⟩)
 have hc:C c∈B:=h (Submodule.mem_one.mpr ⟨c,rfl⟩)
 exact sup_le h ((Submodule.span_singleton_le_iff_mem _ _).mpr (B.sub_mem hx hc))
theorem tSZ[Fintype σ](s:Finset ι)(j:ι→σ)(c:ι→K):
  (∏i∈s,two K (factor (j i) (c i))) ≤
   ba8 E K (fsQ E (l4y s j)) (fsP E (l4y s j))
    (fun x=>fsT E x (l4y s j)):=by
 induction s using Finset.induction_on with
 | empty=>
  rw[prod_empty]
  exact Submodule.one_le.mpr (ifk E)
 | @insert i s hi ih=>
  have he:l4y (insert i s) j=Finsupp.single (j i) 1+l4y s j:=by
   rw[l4y,sum_insert hi,l4y]
  rw[prod_insert hi,he,bcs,bcr]
  simp only[fy8]
  exact Submodule.mul_le.mpr fun _ hx _ hy=>tSW E (tSY E (j i) (c i) hx) (ih hy)
/-- A capacity inequality for each of the two jet weights and each seed
coordinate guarantees the required power inclusion. -/
theorem balanced[Fintype σ](A:ν→ℕ)(s:Finset ι)(j:ι→σ)(c:ι→K)
  {a b:ℕ}
  (hj:a*(multiplicity s j (rqG E 0)+multiplicity s j (rqG E 1) +
   multiplicity s j (rqG E 2))≤b*88024)
  (hw:a*(multiplicity s j (rqG E 1)+2*multiplicity s j (rqG E 2))≤b*28896)
  (hs:∀x,a*multiplicity s j (rqv E x)≤b*(A x+1)):
  (∏i∈s,two K (factor (j i) (c i)))^a≤(fy4 E K A)^b:=by
 rw[fy4,hJg E (m:=14448) (D:=88024) (by decide)]
 have hl:=pow_le_pow_left' (tSZ E s j c) a
 intro p hp
 have h:=dJ7 E (hl hp)
 simp only[fsQ,fsP,fsT,tSX] at h
 exact hJf E hj hw hs h
theorem rpK[Fintype σ](A:ν→ℕ)(s:Finset ι)(j:ι→σ)(c:ι→K)
  (hx:multiplicity s j (rqG E 0)=88)
  (hy:multiplicity s j (rqG E 1)=43)
  (hz:multiplicity s j (rqG E 2)=0)
  (hs:∀x,69200*multiplicity s j (rqv E x)≤103*(A x+1)):
  (∏i∈s,two K (factor (j i) (c i)))^(69200:ℕ)≤(fy4 E K A)^(103:ℕ):=by
 have hj:69200*(multiplicity s j (rqG E 0)+multiplicity s j (rqG E 1) +
   multiplicity s j (rqG E 2))≤103*88024:=by rw[hx,hy,hz];decide
 have hw:69200*(multiplicity s j (rqG E 1) +
   2*multiplicity s j (rqG E 2))≤103*28896:=by rw[hy,hz];decide
 have hh:=balanced E A s j c (a:=69200) (b:=103) hj hw hs
 exact hh
end a6D.Sections
end
end
section
noncomputable section
set_option Elab.async false
set_option linter.all false
/- Adapted from eylonyogev’s 71.00 proof for the 178276 agreement threshold. -/
set_option linter.unusedSectionVars false
/- RangeGeometry71 -/
section
/- Adapted from the earlier KoalaBear short-range proof. Use all of E for both pole blocks. -/
section Z7000FarGeo1
set_option autoImplicit true
section Merged_R6960MainGeometry
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
namespace fAU.uWo
open Finset Polynomial
open K1 (I K)
open a6C (L Shape Jet gbv lF7)
open dZW (dZ0 dZR l4p l4u kbG d0b)
open dHs (dJB toJet lFC)
open lEQ (lE5 Active dual lFU lEI)
open lNK (lNZ)
open mHq (mHT)
open uWn (mJa uXj)
open mI1 (mI9)
open uWm (dQK aK5 ahw)
open uWp (Model Family word uWt uYO uWJ uYS uXc)
open mIX (Native)
open mI2 (gff)
open mrB (mrA msa msC msD)
open scoped Classical
def uXa(i:Fin 17):Shape:=(dQK i).shape
def agW(i:Fin 17):ℕ:=(aK5 i+11)/11
def uX9(i:Fin 17):Shape:=mHT (agW i) mJa.shape
def d3a(i:Fin 17):mnl.aCN:=⟨aK5 i,dQK i,⟨uX9 i,0,0⟩⟩
def uWU(i:ℕ):Shape:=
 if hi:i+1<17 then mrw.aDf (d3a ⟨i+1,hi⟩) else uYO
theorem uWV(i:ℕ):(uWU i).J≤(uWU i).B:=by
 unfold uWU
 split
 · exact Nat.le_add_left _ _
 · decide
def uXw:List (Fin 17):=[1,2,4,5,3,6,9,8,7,10]
def uXv(k:Fin 4):List (Fin 17)→(Fin 3→ℕ)→(Fin 3→ℕ)→ℕ
 | [],cap,old=>
   msC cap old (uX9 0) k +
    lNL.lO9 (cap 2) (cap 0) k
 | i::adu,cap,old=>
   let s:=uXa i
   msC cap old s k+uXv k adu
    (fun j=>min (cap j) (msa s j/(aK5 i+1)))
    (fun j=>max (old j) (msD s k j))
def uXq(k:Fin 4):ℕ:=
 uXv k uXw (msa (uXa 0)) (fun _=>0)
theorem uXu(k:Fin 4):uXq k<K1.p:=by
 fin_cases k<;>decide+kernel
theorem uXb(i:Fin 17):mrA (uXa i).B (uXa i).J:=by
 fin_cases i<;>exact⟨by decide,by decide,by decide,by decide+kernel⟩
theorem uYa(i:Fin 17):mrA (uX9 i).B (uX9 i).J:=by
 fin_cases i<;>exact⟨by decide,by decide,by decide,by decide+kernel⟩
theorem uXe(i:Fin 17):(uXa i).U<K1.p:=
 (uWm.uYK i).2.2.2.1
theorem uYb(i:Fin 17):(uX9 i).U<K1.p:=by
 fin_cases i<;>decide+kernel
theorem uYC{i:Fin 17}(hi:0< i.val):0<aK5 i:=by
 have checks (j:Fin 17):(j.val=0)∨0<aK5 j:=by
  fin_cases j<;>decide+kernel
 exact(checks i).resolve_left (by omega)
structure Rows{u deleted} {M:Model u deleted} {Γ} (F:Family M Γ)
  {D:dZ0 M.E.natDegree}(Crt:dZR D) where
 source:Fin 17→Jet
 out:gff source uXa agW
  (l4p Crt (word M) mJa.shape (uXj M.E.natDegree)) mJa.shape
 adO:∀i γ,γ∈Γ→ gbv out.exception (M.label γ) (F.scalar γ)≠0 →
  Native (RingHom.ker (lFC (M.label γ) (F.scalar γ))) (aK5 i+1) (out.free i) ∧
  Native (RingHom.ker (lFC (M.label γ) (F.scalar γ))) (aK5 i+1) (out.helper^agW i)
 uW3:∀i,lEI (out.free i) (uXa i)
 uW7:∀i,lEI (out.helper^agW i) (uX9 i)
theorem rows{u deleted}{M:Model u deleted} {Γ}(F:Family M Γ)
  {D:dZ0 M.E.natDegree}(Crt:dZR D)
  (lo:5589≤M.E.natDegree)(hi:M.E.natDegree≤11372)
  (noPole:∀j i,(D.block j).eval (d0b i)≠0)
  (residues:∀γ∈Γ,kbG D (M.label γ) (F.scalar γ)):
  Nonempty (Rows F Crt):=by
 choose P inside nz using uWm.uXd Crt (word M) lo (by omega)
 obtain⟨out⟩:=mI2.mJn P uXa agW _ _ nz
  (fun i=>l4u Crt (word M) (inside i))
  (uWn.uXk Crt (word M) lo (by omega))
  (fun Q hQ=>l4u Crt (word M) hQ)
  (fun _ _ g h cop=>uWn.uXl Crt (word M) lo (by omega)
   g.1 h.1 cop g.2.1 h.2.1 g.2.2.1 h.2.2.1 g.2.2.2 h.2.2.2)
 refine⟨⟨P,out,?_,?_,?_⟩⟩
 · intro i γ mem regular
   have fit:aK5 i+1≤agW i*11:=by
    change aK5 i+1≤((aK5 i+11)/11)*11
    omega
   refine out.mI5 i _ (RingHom.ker_isPrime _) ?_ (aK5 i+1) 11 fit ?_ ?_
   · intro van
     apply regular
     simpa only[dHs.lFp] using RingHom.mem_ker.mp van
   · exact uWJ F Crt noPole residues (inside i) (uWm.uWW lo (by omega) i) γ mem
   · intro H hm
     have wh:=uWn.uXm lo (by omega)
     have width:uXj M.E.natDegree+2*M.E.natDegree*10< mJa.shape.m*178276:=
      mIz.mIC mJa 178276 _ 10 wh
     exact uWJ F Crt noPole residues hm width γ mem
 · intro i
   exact Classical.choice (mep.proof _ _ (out.mI8 i) (out.mI7 i))
 · intro i
   exact Classical.choice (mep.proof _ _ (pow_ne_zero _ out.mJd) (out.mJg i))
def Rows.marks{u deleted}{M:Model u deleted} {Γ}{F:Family M Γ}
  {D:dZ0 M.E.natDegree}{Crt:dZR D}(R:Rows F Crt):Finset K:=
 Γ.filter (fun γ=>gbv R.out.exception (M.label γ) (F.scalar γ)≠0)
def Rows.family{u deleted}{M:Model u deleted} {Γ}{F:Family M Γ}
  {D:dZ0 M.E.natDegree}{Crt:dZR D}(R:Rows F Crt):Family M R.marks:=
 ⟨F.scalar,fun γ hγ=>F.aqL γ (mem_filter.mp hγ).1,F.distinct.mono (filter_subset _ _)⟩
theorem Rows.uXX{u deleted}{M:Model u deleted} {Γ}{F:Family M Γ}
  {D:dZ0 M.E.natDegree}{Crt:dZR D}(R:Rows F Crt)
  (i:Fin 17)(γ:K)(mem:γ∈R.marks):
  Native (RingHom.ker (lFC (M.label γ) (R.family.scalar γ))) (aK5 i+1) (R.out.free i) ∧
  Native (RingHom.ker (lFC (M.label γ) (R.family.scalar γ))) (aK5 i+1) (R.out.helper^agW i):=
 R.adO i γ (mem_filter.mp mem).1 (mem_filter.mp mem).2
theorem Rows.uXy{u deleted}{M:Model u deleted} {Γ}{F:Family M Γ}
  {D:dZ0 M.E.natDegree}{Crt:dZR D}(R:Rows F Crt)
  (i:Fin 17)(j:Fin 2)(a:ℕ)(ha:a≤aK5 i)(γ:K)(mem:γ∈R.marks):
  gbv (lF7 j a (R.out.free i)) (M.label γ) (R.family.scalar γ)=0:=
 mI9 (R.uXX i γ mem).1 j a ha (ha.trans_lt (uXc i))
def Rows.Passes{u deleted}{M:Model u deleted} {Γ}{F:Family M Γ}
  {D:dZ0 M.E.natDegree}{Crt:dZR D}(R:Rows F Crt)
  (i:Fin 17)(J:Ideal dJB):Prop:=
 lFU J (R.out.free i) (aK5 i+1) ∧
 lFU J (R.out.helper^agW i) (aK5 i+1)∧lNZ (R.out.free i) (R.out.helper^agW i) J
theorem Rows.uW0{u deleted}{M:Model u deleted} {Γ}{F:Family M Γ}
  {D:dZ0 M.E.natDegree}{Crt:dZR D}(R:Rows F Crt)
  (i:Fin 17){J:Ideal dJB}(active:Active J)(dualJ:dual J)(fail:¬R.Passes i J):
  ∃C:Jet,(lE5 C (uXa i)∨lE5 C (uX9 i))∧toJet C∉J ∧
   ∀γ∈R.marks,uWt R.family J γ→ gbv C (M.label γ) (R.family.scalar γ)=0:=by
 rcases mI3.mJl active dualJ (uXc i) (R.out.mI7 i) (R.out.mJg i)
  (pow_ne_zero _ R.out.mJd) (uYa i).msH with as3 | ⟨C,cap,proper,zero⟩
 · exact(fail as3).elim
 · refine⟨C,cap,proper,?_⟩
   intro γ hγ on
   obtain⟨free,agu⟩:=R.uXX i γ hγ
   exact zero _ _ on free agu
end fAU.uWo
end
end Merged_R6960MainGeometry
section Merged_R6960MainGeometryIntro
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
namespace fAU.uWo
open Finset Polynomial
open K1 (K)
open a6C (Shape Jet Seeds FX gbv lFz lF7 atX)
open dZW (dZ0 dZR)
open dHs (dJB lEV ODE lFu)
open lEQ (lE5 Active dual ajh lEI lFx mass lF2 bgb lFW lEU)
open lNL (lO9 lPd lOQ)
open lER (lET lFa lFH lFI lFJ lFK)
open mrB (msa msC msD)
open mrC (mrJ mry msk msq msr mss
 weightedDegree mtw avy mtc collect ms9 ms0 ms1 mtd
 mrK msB aha)
open uWp (Model Family uWt uhR uYS)
open uWm (aK5)
open mrC (msE mtx)
open mlV (mnd)
open scoped Classical BigOperators
private theorem uXx
  {P Q:Jet}(hQ:Q≠0)(hnc:lET P Q)
  (hQc:lE5 Q (uX9 0))(d5e:Fin 17→Jet)
  (rows:∀i,d5e i≠0∧lE5 (d5e i) (uXa i)):
  ∀(is:List (Fin 17)),
  ∀(D:Finset Jet) (cap:Fin 3→ℕ),mry P D→(∀j,msq D j≤cap j) →
  ∃S:Finset (Ideal dJB),mrJ S ∧
   (∀k old,mass S k≤uXv k is cap old+weightedDegree old D) ∧
   ∀z R,(∀i∈is, ∀j a,a≤aK5 i →
    gbv (lF7 j a (d5e i)) z R=0) →
    gbv Q z R=0→(∃f∈D,gbv f z R=0)→ ∃I∈S,lEV I z R:=by
 classical
 intro is
 induction is with
 | nil=>
  intro D cap hD hcap
  let t:=uX9 0
  have gt:=uYa 0
  obtain⟨S,hG,hS,hC⟩:=collect D
   (fun f k=>mss t k f+lO9 (msk f 2) (msk f 0) k)
   (fun f z R=>gbv f z R=0∧gbv Q z R=0)
   (mtx hD hnc hQc gt.jb gt.small hQ)
  refine⟨S,hG, ?_, ?_⟩
  · intro k old
    have hstep:=mtw (Finset.empty_subset D) cap old t k hcap
    simp only[Finset.sdiff_empty,weightedDegree,msq,Finset.sum_empty,
     mul_zero,Finset.sum_const_zero,Nat.add_zero] at hstep
    have hsum:=Nat.add_le_add hstep (avy D cap hcap k)
    calc
     _≤ ∑f∈D,(mss t k f +
       lO9 (msk f 2) (msk f 0) k):=hS k
     _≤(weightedDegree old D+msC cap old t k) +
       lO9 (cap 2) (cap 0) k:=by
      rw[Finset.sum_add_distrib]
      exact hsum
     _=_:=by
      simp only[uXv]
      ac_rfl
  · intro z R _ hq ⟨f,hf,hz⟩
    exact hC f hf z R ⟨hz,hq⟩
 | cons i is ih=>
  intro D cap hD hcap
  let s:=uXa i
  let r:=aK5 i
  let T:=D.filter fun f=> ∀j a,a≤r→f∣lF7 j a (d5e i)
  have hT:T⊆D:=Finset.filter_subset _ _
  have gt:=uXb i
  obtain⟨hrow,hc⟩:=rows i
  have hTcap (j:Fin 3):
    msq T j≤ min (cap j) (msa s j/(r+1)):=
   le_min ((msr hT j).trans (hcap j))
    (mtd (hD.mono hT) hrow hc (uXe i) r
     (fun f hf=>(Finset.mem_filter.mp hf).2) j)
  obtain⟨laterCover,hLaterGeom,hLaterCap,hLater⟩:=
   ih T _ (hD.mono hT) hTcap
  obtain⟨discard,hDiscardGeom,hDiscardCap,hDiscard⟩:=
   collect (D \ T) (fun f k=>mss s k f)
    (fun f z R=>gbv f z R=0 ∧
     ∀j a,a≤r→ gbv (lF7 j a (d5e i)) z R=0) (by
    intro f hf
    obtain⟨hfD,hfT⟩:=Finset.mem_sdiff.mp hf
    have hn:¬ ∀j a,a≤r→f∣lF7 j a (d5e i):=
     fun hall=>hfT (Finset.mem_filter.mpr ⟨hfD,hall⟩)
    push Not at hn
    obtain⟨j,a,ha,hd⟩:=hn
    have hirr:=(hD.factors f hfD).1
    obtain⟨S,hG,hF,hC⟩:=ms9 (msE hirr hd)
     (ms0 hirr.ne_zero) gt.jb (ms1 f) (mrD.proof s (d5e i) hc j a)
    exact⟨S,hG,fun k=>(hF k).trans_eq (mtc f s gt.jb k),
     fun z R hr=>hC z R hr.1 (hr.2 j a ha)⟩)
  refine⟨discard ∪ laterCover, ?_, ?_, ?_⟩
  · intro I hI
    exact(Finset.mem_union.mp hI).elim (hDiscardGeom I) (hLaterGeom I)
  · intro k old
    let w:=fun j=>max (old j) (msD s k j)
    let newCap:=fun j=>min (cap j) (msa s j/(r+1))
    have hstep:=mtw hT cap old s k hcap
    calc
     _≤ mass discard k+mass laterCover k:=bgb (fun I=>lF2 I k) _ _
     _≤(∑f∈D \ T,mss s k f) +
       (uXv k is newCap w+weightedDegree w T):=
      Nat.add_le_add (hDiscardCap k) (hLaterCap k w)
     _=uXv k is newCap w +
       ((∑f∈D \ T,mss s k f)+weightedDegree w T):=by ac_rfl
     _≤uXv k is newCap w+(weightedDegree old D+msC cap old s k):=
      Nat.add_le_add_left hstep _
     _=_:=by
      change _=(msC cap old s k+uXv k is newCap w)+weightedDegree old D
      ac_rfl
  · intro z R hder hq ⟨f,hf,hz⟩
    by_cases h:f∈T
    · obtain⟨I,hI,hMark⟩:=hLater z R
       (fun l hl=>hder l (List.mem_cons_of_mem _ hl)) hq ⟨f,h,hz⟩
      exact⟨I,Finset.mem_union_right _ hI,hMark⟩
    · obtain⟨I,hI,hMark⟩:=hDiscard f (Finset.mem_sdiff.mpr ⟨hf,h⟩) z R
       ⟨hz,hder i (List.mem_cons_self ..)⟩
      exact⟨I,Finset.mem_union_left _ hI,hMark⟩
def Rows.uW6{u deleted}{M:Model u deleted} {Γ}{F:Family M Γ}
  {D:dZ0 M.E.natDegree}{Crt:dZR D}(R:Rows F Crt)(G:ODE):Finset K:=
 R.marks.filter (fun γ=>lFu G (R.family.scalar γ)=0)
def Rows.uW5{u deleted}{M:Model u deleted} {Γ}{F:Family M Γ}
  {D:dZ0 M.E.natDegree}{Crt:dZR D}(R:Rows F Crt):Finset K:=
 (univ:Finset (Fin 17)).biUnion (fun i=>
  R.uW6 (R.uW3 i).equation ∪ R.uW6 (R.uW7 i).equation)
theorem Rows.uX7{u deleted}{M:Model u deleted} {Γ}{F:Family M Γ}
  {D:dZ0 M.E.natDegree}{Crt:dZR D}(R:Rows F Crt)
  {γ:K}(aqL:γ∈R.marks)(i:Fin 17)
  (root:lFu (R.uW3 i).equation (R.family.scalar γ)=0):γ∈R.uW5:=
 mem_biUnion.mpr ⟨i,mem_univ _,mem_union_left _ (mem_filter.mpr ⟨aqL,root⟩)⟩
theorem Rows.uX8{u deleted}{M:Model u deleted} {Γ}{F:Family M Γ}
  {D:dZ0 M.E.natDegree}{Crt:dZR D}(R:Rows F Crt)
  {γ:K}(aqL:γ∈R.marks)(i:Fin 17)
  (root:lFu (R.uW7 i).equation (R.family.scalar γ)=0):γ∈R.uW5:=
 mem_biUnion.mpr ⟨i,mem_univ _,mem_union_right _ (mem_filter.mpr ⟨aqL,root⟩)⟩
def Rows.Clean{u deleted}{M:Model u deleted} {Γ}{F:Family M Γ}
  {D:dZ0 M.E.natDegree}{Crt:dZR D}(R:Rows F Crt)(J:Ideal dJB):Prop:=
 ∀i, ¬ lFx (R.uW3 i).equation J∧ ¬ lFx (R.uW7 i).equation J
private theorem Rows.uW9{u deleted}{M:Model u deleted} {Γ}{F:Family M Γ}
  {D:dZ0 M.E.natDegree}{Crt:dZR D}(R:Rows F Crt)
  {J:Ideal dJB}{γ:K}(aqL:γ∈R.marks)(on:uWt R.family J γ)
  (bad:¬R.Clean J):γ∈R.uW5:=by
 by_contra absent
 apply bad
 intro i
 constructor
 · intro h
   apply absent (R.uX7 aqL i ?_)
   simpa only[lEQ.fBA] using RingHom.mem_ker.mp (on h)
 · intro h
   apply absent (R.uX8 aqL i ?_)
   simpa only[lEQ.fBA] using RingHom.mem_ker.mp (on h)
private theorem Rows.sections{u deleted}{M:Model u deleted} {Γ}{F:Family M Γ}
  {D:dZ0 M.E.natDegree}{Crt:dZR D}(R:Rows F Crt):
  ∃S:Finset (Ideal dJB),mrJ S∧ajh S uXq ∧
   ∃content:Seeds,content≠0∧content.totalDegree≤(uXa 0).U ∧
   ∀γ∈R.marks,γ∈R.uW5∨lFz (M.label γ) content=0∨ ∃J∈S,uWt R.family J γ:=by
 obtain⟨a⟩:=aha (R.out.mI8 0) (R.out.mI7 0) (R.uW3 0)
 obtain⟨A,hA,hcap,hroot⟩:=msB a
 obtain⟨S,geom,fit,cover⟩:=uXx (pow_ne_zero _ R.out.mJd)
  (R.out.mJk 0) (R.out.mJg 0) R.out.free
  (fun i=>⟨R.out.mI8 i,R.out.mI7 i⟩) uXw A _ hA hcap
 refine⟨S,geom,?_,a.content,a.mr0,a.mrZ,?_⟩
 · intro k
   simpa only[uXq,weightedDegree,zero_mul,Finset.sum_const_zero,Nat.add_zero] using fit k (fun _=>0)
 · intro γ hγ
   obtain⟨p,q⟩:=R.uXX 0 γ hγ
   rcases a.covers _ _ (uYS p) with hs | hf | hp
   · exact Or.inr (Or.inl hs)
   · exact Or.inl (R.uX7 hγ 0 hf)
   · exact Or.inr (Or.inr (cover _ _ (fun i _ j r hr=>R.uXy i j r hr γ hγ)
      (uYS q) (hroot _ _ hp)))
structure Initial{u deleted} {M:Model u deleted} {Γ} {F:Family M Γ}
  {D:dZ0 M.E.natDegree}{Crt:dZR D}(R:Rows F Crt) where
 seed:lFa
 uYH:seed.curve.totalDegree≤uXq 2
 uYJ:seed.points.card≤uXq 3
 uYi:Finset FX
 uYh:uYi.card≤uXq 0
 content:Seeds
 mr0:content≠0
 uWM:content.totalDegree≤(uXa 0).U
 uYq:Finset (Ideal dJB)
 parents:Finset (Ideal dJB)
 fits:ajh (uYq∪parents) uXq
 disjoint:Disjoint uYq parents
 uYw:∀J∈uYq,Active J∧ ¬dual J
 uYk:∀J∈parents,Active J∧dual J∧J.height=2∧R.Clean J
 covers:∀γ∈R.marks,γ∈R.uW5∨lFz (M.label γ) content=0 ∨
  seed.Covers (M.label γ)∨atX (R.family.scalar γ)∈uYi ∨
   (∃J∈uYq,uWt R.family J γ)∨ ∃J∈parents,uWt R.family J γ
theorem Rows.uXt{u deleted}{M:Model u deleted} {Γ}{F:Family M Γ}
  {D:dZ0 M.E.natDegree}{Crt:dZR D}(R:Rows F Crt):
  Nonempty (Initial R):=by
 obtain⟨S,geom,fit,content,cn,cc,cover⟩:=R.sections
 let noSeeds:=S.filter (fun J=>lF2 J 0=0)
 let constY:=S.filter (fun J=>0<lF2 J 0 ∧
  ¬Function.Injective ((Ideal.Quotient.mk J).comp lFW))
 let active:=S.filter (fun J=>0<lF2 J 0 ∧
  Function.Injective ((Ideal.Quotient.mk J).comp lFW))
 let rank:=active.filter (fun J=>R.Clean J∧ ¬dual J)
 let parents:=active.filter (fun J=>R.Clean J∧dual J)
 have geomActive (J:Ideal dJB) (mem:J∈active):Active J∧J.height=2:=by
  obtain⟨hin,seedPos,ord⟩:=mem_filter.mp mem
  obtain⟨prime,dim,height,finite⟩:=geom J hin
  have small (k:Fin 4):=(lOQ hin k).trans_lt ((fit k).trans_lt (uXu k))
  exact⟨⟨prime,dim,finite.dGM,finite.ordinate,finite.mixed,finite.jets,
   ⟨seedPos,small 0⟩,small 2,small 3,ord⟩,height⟩
 have seed_exists (J:Ideal dJB) (mem:J∈noSeeds):
   ∃C:lFa,C.curve.totalDegree≤lF2 J 2∧C.points.card≤lF2 J 3 ∧
    ∀z T,lEV J z T→ C.Covers z:=by
  obtain⟨hin,zero⟩:=mem_filter.mp mem
  obtain⟨prime,dim,_,finite⟩:=geom J hin
  exact mnd J prime dim finite zero
 let dLu (J:Ideal dJB):lFa:=
  if mem:J∈noSeeds then Classical.choose (seed_exists J mem) else ⟨1,one_ne_zero,∅⟩
 have seed_spec (J:Ideal dJB) (mem:J∈noSeeds):
   (dLu J).curve.totalDegree≤lF2 J 2 ∧
    (dLu J).points.card≤lF2 J 3 ∧
    ∀z T,lEV J z T→(dLu J).Covers z:=by
  simpa only[dLu,dite_eq_left mem] using Classical.choose_spec (seed_exists J mem)
 let onY (J:Ideal dJB):=
  (R.marks.filter (uWt R.family J)).image fun γ=>atX (R.family.scalar γ)
 have dI6 (J:Ideal dJB) (mem:J∈constY):(onY J).card≤lF2 J 0:=by
  obtain⟨hin,seedPos,ord⟩:=mem_filter.mp mem
  apply le_trans (b:=1) _ seedPos
  apply card_le_one.mpr
  intro y hy z hz
  obtain⟨γ,hγ,rfl⟩:=mem_image.mp hy
  obtain⟨δ,hδ,rfl⟩:=mem_image.mp hz
  exact lPd (geom J hin).1 ord (mem_filter.mp hγ).2 (mem_filter.mp hδ).2
 refine⟨⟨lFH noSeeds dLu,?_,?_,constY.biUnion onY,?_,content,cn,cc,
  rank,parents,?_,?_,?_,?_,?_⟩⟩
 · exact(lFJ _ _).trans ((sum_le_sum fun J mem=>(seed_spec J mem).1).trans
    ((lEQ.lFQ (filter_subset _ _) 2).trans (fit 2)))
 · exact(lFK _ _).trans ((sum_le_sum fun J mem=>(seed_spec J mem).2.1).trans
    ((lEQ.lFQ (filter_subset _ _) 3).trans (fit 3)))
 · exact card_biUnion_le.trans ((sum_le_sum dI6).trans
    ((lEQ.lFQ (filter_subset _ _) 0).trans (fit 0)))
 · apply lEQ.lFt _ fit
   exact union_subset ((filter_subset _ _).trans (filter_subset _ _))
    ((filter_subset _ _).trans (filter_subset _ _))
 · exact disjoint_left.mpr fun _ a b=>(mem_filter.mp a).2.2 (mem_filter.mp b).2.2
 · intro J mem
   exact⟨(geomActive J (mem_filter.mp mem).1).1,(mem_filter.mp mem).2.2⟩
 · intro J mem
   obtain⟨hin,c,d⟩:=mem_filter.mp mem
   obtain⟨act,ht⟩:=geomActive J hin
   exact⟨act,d,ht,c⟩
 · intro γ hγ
   rcases cover γ hγ with fixed | seed | ⟨J,hin,on⟩
   · exact Or.inl fixed
   · exact Or.inr (Or.inl seed)
   · by_cases z:lF2 J 0=0
     · have mem:J∈noSeeds:=mem_filter.mpr ⟨hin,z⟩
       exact Or.inr (Or.inr (Or.inl (lFI mem ((seed_spec J mem).2.2 _ _ on))))
     · by_cases ord:Function.Injective ((Ideal.Quotient.mk J).comp lFW)
       · have mem:J∈active:=mem_filter.mpr ⟨hin,Nat.pos_of_ne_zero z,ord⟩
         by_cases clean:R.Clean J
         · by_cases d:dual J
           · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨J,mem_filter.mpr ⟨mem,clean,d⟩,on⟩))))
           · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨J,mem_filter.mpr ⟨mem,clean,d⟩,on⟩))))
         · exact Or.inl (R.uW9 hγ on clean)
       · have mem:J∈constY:=mem_filter.mpr ⟨hin,Nat.pos_of_ne_zero z,ord⟩
         exact Or.inr (Or.inr (Or.inr (Or.inl (mem_biUnion.mpr ⟨J,mem,
          mem_image.mpr ⟨γ,mem_filter.mpr ⟨hγ,on⟩,rfl⟩⟩))))
theorem Initial.uYy{u deleted}{M:Model u deleted} {Γ}{F:Family M Γ}
  {D:dZ0 M.E.natDegree}{Crt:dZR D}{R:Rows F Crt}(ini:Initial R):
  ∃E:ODE,lEU E (mass ini.uYq 2) (mass ini.uYq 1) ∧
   ∀γ∈R.marks,(∃J∈ini.uYq,uWt R.family J γ)→lFu E (R.family.scalar γ)=0:=by
 obtain⟨E,bio,roots⟩:=mrB.mta ini.uYq ini.uYw le_rfl le_rfl
 refine⟨E,bio,?_⟩
 rintro γ _ ⟨J,hJ,on⟩
 simpa only[lEQ.fBA] using RingHom.mem_ker.mp (on (roots J hJ))
end fAU.uWo
end
end Merged_R6960MainGeometryIntro
section Merged_R6960MainGeometryProcess
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
namespace fAU.uWo
open Finset Polynomial
open K1 (K)
open a6C (Shape Jet gbv)
open dZW (dZ0 dZR kbG l4p l4u d0b)
open dHs (dJB toJet)
open lEQ (lE5 Active dual mass lFQ lF2 lEF weight dot
 lFk lFL lFM lGh)
open lER (hEX Parent)
open mlU.Bridge (mnh mm6)
open mrB (kBv msM msN ms4)
open uWp (Model Family uWt uWu uWy uWz word uYO uYN
 uWJ uYS uXc)
open uWm (aK5)
open mrw (msj)
open fAU.uWp (gds)
open scoped Classical BigOperators
def Initial.kept{u deleted}{M:Model u deleted} {Γ}{F:Family M Γ}
  {D:dZ0 M.E.natDegree}{Crt:dZR D}{R:Rows F Crt}(ini:Initial R)
  (n:ℕ):Finset (Ideal dJB):=
 ini.parents.filter (fun J=>∀i:Fin 17,0< i.val→i.val≤n→R.Passes i J)
theorem Initial.uXF{u deleted}{M:Model u deleted} {Γ}{F:Family M Γ}
  {D:dZ0 M.E.natDegree}{Crt:dZR D}{R:Rows F Crt}(ini:Initial R):
  ini.kept 0=ini.parents:=by
 ext J
 constructor
 · exact fun h=>(mem_filter.mp h).1
 · intro h
   apply mem_filter.mpr
   refine⟨h,fun i pos zero=>?_⟩
   omega
theorem Initial.uXD{u deleted}{M:Model u deleted} {Γ}{F:Family M Γ}
  {D:dZ0 M.E.natDegree}{Crt:dZR D}{R:Rows F Crt}(ini:Initial R):
  Antitone ini.kept:=by
 intro m n le J mem
 obtain⟨p,pass⟩:=mem_filter.mp mem
 exact mem_filter.mpr ⟨p,fun i hi hm=>pass i hi (hm.trans le)⟩
theorem Initial.uXE{u deleted}{M:Model u deleted} {Γ}{F:Family M Γ}
  {D:dZ0 M.E.natDegree}{Crt:dZR D}{R:Rows F Crt}(ini:Initial R)
  {n:ℕ}{J:Ideal dJB}(mem:J∈ini.kept n):
  Active J∧dual J∧J.height=2∧R.Clean J:=
 ini.uYk J (mem_filter.mp mem).1
def Initial.final{u deleted}{M:Model u deleted} {Γ}{F:Family M Γ}
  {D:dZ0 M.E.natDegree}{Crt:dZR D}{R:Rows F Crt}(ini:Initial R):
  Finset (Ideal dJB):=
 (ini.kept 16).filter (uWz Crt (word M))
def Initial.akE{u deleted}{M:Model u deleted} {Γ}{F:Family M Γ}
  {D:dZ0 M.E.natDegree}{Crt:dZR D}{R:Rows F Crt}(ini:Initial R)
  (n:ℕ):Finset (Ideal dJB):=if n<17 then ini.kept n else ini.final
def Initial.aJx{u deleted}{M:Model u deleted} {Γ}{F:Family M Γ}
  {D:dZ0 M.E.natDegree}{Crt:dZR D}{R:Rows F Crt}(ini:Initial R)
  (n:ℕ):Finset (Ideal dJB):=ini.akE n \ ini.akE (n+1)
theorem Initial.uXH{u deleted}{M:Model u deleted} {Γ}{F:Family M Γ}
  {D:dZ0 M.E.natDegree}{Crt:dZR D}{R:Rows F Crt}(ini:Initial R):
  ini.akE 0=ini.parents:=by
 rw[Initial.akE,ite_eq_left (by decide:0<17),ini.uXF]
theorem Initial.uYc{u deleted}{M:Model u deleted} {Γ}{F:Family M Γ}
  {D:dZ0 M.E.natDegree}{Crt:dZR D}{R:Rows F Crt}(ini:Initial R)
  {i:ℕ}(hi:i<17):ini.akE (i+1)⊆ini.akE i:=by
 by_cases hn:i+1<17
 · simp only[Initial.akE,ite_eq_left hi,ite_eq_left hn]
   exact ini.uXD (Nat.le_succ _)
 · have eq:i=16:=by omega
   subst i
   exact filter_subset _ _
theorem Initial.uYL{u deleted}{M:Model u deleted} {Γ}{F:Family M Γ}
  {D:dZ0 M.E.natDegree}{Crt:dZR D}{R:Rows F Crt}(ini:Initial R)
  (i:Fin 17)(hi:0< i.val){n:ℕ}(step:i.val≤n)(k:Fin 4):
  msM (ini.kept n) k≤ms4 (uXa i) (uX9 i) (aK5 i) true k:=by
 have s:=uXb i
 have t:=uYa i
 apply mrE.proof (uXa i) (uX9 i) (aK5 i) true (R.out.free i)
  (R.out.helper^agW i) (uYC hi) (uXc i) s.small t.small
  (uXe i) (uYb i) s.jb t.jb (R.out.mI8 i)
  (pow_ne_zero _ R.out.mJd) (R.out.mI7 i) (R.out.mJg i)
  (R.out.mJk i) (R.uW3 i) (R.uW7 i)
 · intro _ J mem
   exact(ini.uXE mem).2.1
 · intro J mem
   have geom:=ini.uXE mem
   have pass:=(mem_filter.mp mem).2 i hi step
   have clean:=geom.2.2.2 i
   exact⟨geom.1,pass.2.2,clean.1,clean.2,pass.1,pass.2.1⟩
theorem Initial.uX5 {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : dZ0 M.E.natDegree} {Crt : dZR D} {R : Rows F Crt} (ini : Initial R)
    (noPole : ∀ j i,(D.block j).eval (d0b i)≠0)
    (residues : ∀ γ∈Γ,kbG D (M.label γ) (F.scalar γ))
    {i : ℕ} {J : Ideal dJB} (hi : i<17) (mem : J∈ini.aJx i) :
    ∃ C : Jet,lE5 C (uWU i) ∧ toJet C∉J ∧
      ∀ γ∈R.marks,uWt R.family J γ → gbv C (M.label γ) (R.family.scalar γ)=0 := by
  obtain ⟨prev,aJx⟩ := mem_sdiff.mp mem
  rw [Initial.akE,ite_eq_left hi] at prev
  by_cases hn : i+1<17
  · let j : Fin 17 := ⟨i+1,hn⟩
    have hf : ¬R.Passes j J := by
      intro p
      apply aJx
      rw [Initial.akE,ite_eq_left hn]
      apply mem_filter.mpr
      refine ⟨(mem_filter.mp prev).1,?_⟩
      intro z hz ht
      by_cases auP : z.val=i+1
      · exact (Fin.ext auP : z=j) ▸ p
      · exact (mem_filter.mp prev).2 z hz (by omega)
    have geom := ini.uXE prev
    obtain ⟨C,cap,proper,zero⟩ := R.uW0 j geom.1 geom.2.1 hf
    refine ⟨C,?_,proper,zero⟩
    rw [uWU,dite_eq_left hn]
    exact msj (s:=d3a j) (uXb j).jb (uYa j).jb cap
  · have eq : i=16 := by omega
    subst i
    have hf : ¬ uWz Crt (word M) J := fun p =>
      aJx (mem_filter.mpr ⟨prev,p⟩)
    obtain ⟨s,C,sm,inside,cap,proper⟩ := uWp.uYP Crt (word M) hf
    refine ⟨C,cap,proper,?_⟩
    intro γ hγ _
    apply uYS (r:=0)
    exact uWJ R.family Crt noPole
      (fun δ hd=>residues δ (mem_filter.mp hd).1) inside
      (by simpa only [Nat.mul_zero,Nat.add_zero] using Nat.sub_lt (Nat.mul_pos sm (by decide : 0<178276)) (by decide : 0<1)) γ hγ
theorem Initial.uWT{u deleted}{M:Model u deleted} {Γ}{F:Family M Γ}
  {D:dZ0 M.E.natDegree}{Crt:dZR D}{R:Rows F Crt}(ini:Initial R)
  (noPole:∀j i,(D.block j).eval (d0b i)≠0)
  (residues:∀γ∈Γ,kbG D (M.label γ) (F.scalar γ))
  {i:ℕ}(hi:i<17):
  ∃C:lEF,(∀fee,C.cost fee≤dot (weight (uWU i) fee) (mass (ini.aJx i))) ∧
   ∀γ∈R.marks,(∃J∈ini.aJx i,uWt R.family J γ)→γ∈C.direct∨ ∃Q∈C.avr,uWt R.family Q γ:=by
 have oneCut (J:Ideal dJB) (mem:J∈ini.aJx i):
   ∃C:lEF,(∀fee,C.cost fee≤dot (weight (uWU i) fee) (lF2 J)) ∧
    ∀γ∈R.marks,uWt R.family J γ→γ∈C.direct∨ ∃Q∈C.avr,uWt R.family Q γ:=by
  obtain⟨P,cap,proper,zero⟩:=ini.uX5 noPole residues hi mem
  have prev:=(mem_sdiff.mp mem).1
  rw[Initial.akE,ite_eq_left hi] at prev
  let sub:=R.marks.filter (uWt R.family J)
  let G:Family M sub:=
   ⟨R.family.scalar,fun γ hγ=>R.family.aqL γ (mem_filter.mp hγ).1,
    R.family.distinct.mono (filter_subset _ _)⟩
  obtain⟨C,cost,cover⟩:=gds G (uWU i) (uWV i)
   (ini.uXE prev).1 cap proper
   (fun γ hγ=>zero γ (mem_filter.mp hγ).1 (mem_filter.mp hγ).2)
  exact⟨C,cost,fun γ hγ on=>cover γ (mem_filter.mpr ⟨hγ,on⟩) on⟩
 let C (J:Ideal dJB):lEF:=
  if mem:J∈ini.aJx i then Classical.choose (oneCut J mem) else lFk
 have spec (J:Ideal dJB) (mem:J∈ini.aJx i):
   (∀fee,(C J).cost fee≤dot (weight (uWU i) fee) (lF2 J)) ∧
    ∀γ∈R.marks,uWt R.family J γ→γ∈(C J).direct∨ ∃Q∈(C J).avr,uWt R.family Q γ:=by
  simpa only[C,dite_eq_left mem] using Classical.choose_spec (oneCut J mem)
 refine⟨lFL (ini.aJx i) C,?_,?_⟩
 · intro fee
   exact(lFM _ _ _).trans ((sum_le_sum fun J mem=>(spec J mem).1 fee).trans_eq (lGh _ _))
 · rintro γ hγ ⟨J,mem,on⟩
   rcases (spec J mem).2 γ hγ on with point | ⟨Q,hQ,hmark⟩
   · exact Or.inl (mem_biUnion.mpr ⟨J,mem,point⟩)
   · exact Or.inr ⟨Q,mem_biUnion.mpr ⟨J,mem,hQ⟩,hmark⟩
theorem Initial.uYD{u deleted}{M:Model u deleted} {Γ}{F:Family M Γ}
  {D:dZ0 M.E.natDegree}{Crt:dZR D}{R:Rows F Crt}(ini:Initial R)
  {J:Ideal dJB}(mem:J∈ini.parents):
  J∈ini.final∨ ∃i<17,J∈ini.aJx i:=by
 by_cases h:∃i<17,J∈ini.aJx i
 · exact Or.inr h
 · have alive:∀n≤17,J∈ini.akE n:=by
    intro n hn
    induction n with
    | zero=>exact ini.uXH.symm ▸ mem
    | succ n ih=>
     by_contra absent
     exact h ⟨n,by omega,mem_sdiff.mpr ⟨ih (by omega),absent⟩⟩
   exact Or.inl (by simpa[Initial.akE] using alive 17 le_rfl)
theorem Initial.uYR{u deleted}{M:Model u deleted} {Γ}{F:Family M Γ}
  {D:dZ0 M.E.natDegree}{Crt:dZR D}{R:Rows F Crt}(ini:Initial R):
  ∃S:Finset hEX,(∀q∈S,Parent q∧uWy Crt (word M) q) ∧
   (∀q∈S,∃J∈ini.final,q.asIdeal=J.comap dHs.toJet) ∧
   ∀γ∈R.marks,(∃J∈ini.final,uWt R.family J γ)→ ∃q∈S,uWu F q γ:=by
 let geom (J:ini.final):=ini.uXE (mem_filter.mp J.property).1
 let agK (J:ini.final):=mnh J.val (geom J).1.prime
 let S:=ini.final.attach.image agK
 refine⟨S,?_,?_,?_⟩
 · intro q hq
   obtain⟨J,_,rfl⟩:=mem_image.mp hq
   have hJ:=geom J
   exact⟨mm6 hJ.1 hJ.2.2.1 hJ.2.1,(mem_filter.mp J.property).2⟩
 · intro q hq
   obtain⟨J,_,rfl⟩:=mem_image.mp hq
   exact⟨J.val,J.property,rfl⟩
 · rintro γ _ ⟨J,hJ,on⟩
   let q:ini.final:=⟨J,hJ⟩
   refine⟨agK q,mem_image.mpr ⟨q,mem_attach _ _,rfl⟩,?_⟩
   intro P mem
   rw[←dHs.lFp]
   exact RingHom.mem_ker.mp (on mem)
theorem Initial.uYQ{u deleted}{M:Model u deleted} {Γ}{F:Family M Γ}
  {D:dZ0 M.E.natDegree}{Crt:dZR D}{R:Rows F Crt}(ini:Initial R):
  ∃S:Finset hEX,(∀q∈S,Parent q∧uWy Crt (word M) q) ∧
   ∀γ∈R.marks,(∃J∈ini.final,uWt R.family J γ)→ ∃q∈S,uWu F q γ:=by
 obtain⟨S,geom,_,marks⟩:=ini.uYR
 exact⟨S,geom,marks⟩
end fAU.uWo
end
end Merged_R6960MainGeometryProcess
section Merged_R6960MainGeometryBills
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
namespace fAU.uWo
open Finset Polynomial
open K1 (K)
open a6C (Jet atX lFz)
open dZW (dZ0 dZR kbG d0b)
open dHs (dJB)
open lEQ (mass lFQ weight dot lEF lFk)
open mrB (kBv msM msN msc ms4 mty mrO)
open uWp (Model Family uWt uhR uWB uW1 uW8)
open uWm (aK5)
open scoped Classical BigOperators
def uXr:kBv:=fun k=>uXq k
private def uXn:List kBv:=
 [![6256,69615,328497,1663319],
![(8545:ℚ)/2,(253297:ℚ)/4,282878,1580308],
![(20057:ℚ)/9,31897,226250,819025],
![(13715:ℚ)/32,(212323:ℚ)/32,(557968:ℚ)/9,(2990968:ℚ)/9],
![(13715:ℚ)/32,(212323:ℚ)/32,(557968:ℚ)/9,(2990968:ℚ)/9],
![(13715:ℚ)/32,(212323:ℚ)/32,(557968:ℚ)/9,(2990968:ℚ)/9],
![(34803:ℚ)/121,(518075:ℚ)/121,48312,(849623:ℚ)/4],
![(34803:ℚ)/121,(518075:ℚ)/121,48312,(849623:ℚ)/4],
![(34803:ℚ)/121,(518075:ℚ)/121,48312,(849623:ℚ)/4],
![(34803:ℚ)/121,(518075:ℚ)/121,48312,(849623:ℚ)/4],
![(167295:ℚ)/676,(518075:ℚ)/121,(1221268:ℚ)/27,(849623:ℚ)/4],
![(167295:ℚ)/676,(518075:ℚ)/121,(9779024:ℚ)/225,(1157571:ℚ)/8],
![(230982:ℚ)/961,(3560886:ℚ)/961,(3986412:ℚ)/121,(1157571:ℚ)/8],
![(105151:ℚ)/600,(3560886:ℚ)/961,(3986412:ℚ)/121,(1157571:ℚ)/8],
![(425180:ℚ)/2601,(3560886:ℚ)/961,(3986412:ℚ)/121,(1157571:ℚ)/8],
![(425180:ℚ)/2601,(3560886:ℚ)/961,(3986412:ℚ)/121,(1157571:ℚ)/8],
![(425180:ℚ)/2601,(17681495:ℚ)/5202,(39481020:ℚ)/1369,(1157571:ℚ)/8]]
def history(i:ℕ):kBv:=uXn.getD i uXr
theorem uXp(k:Fin 4):history 0 k=uXr k:=by
 fin_cases k<;>decide+kernel
theorem uXo(i:Fin 16)(k:Fin 4):
  let j:Fin 17:=⟨i.val+1,by have:=i.isLt;omega⟩
  history (i.val+1) k =
   min (history i.val k) (ms4 (uXa j) (uX9 j) (aK5 j) true k):=by
 fin_cases i<;>fin_cases k<;>decide+kernel
theorem Initial.uWD{u deleted}{M:Model u deleted} {Γ}{F:Family M Γ}
  {D:dZ0 M.E.natDegree}{Crt:dZR D}{R:Rows F Crt}(ini:Initial R)
  (n:ℕ)(k:Fin 4):msM (ini.kept n) k≤uXr k:=by
 exact(Nat.cast_le (α:=ℚ)).mpr ((lFQ
  ((filter_subset _ _).trans subset_union_right) k).trans (ini.fits k))
theorem Initial.uWE{u deleted}{M:Model u deleted} {Γ}{F:Family M Γ}
  {D:dZ0 M.E.natDegree}{Crt:dZR D}{R:Rows F Crt}(ini:Initial R)
  {i:ℕ}(hi:i<17)(k:Fin 4):msM (ini.kept i) k≤history i k:=by
 induction i with
 | zero=>rw[uXp];exact ini.uWD _ _
 | succ i ih=>
  have hl:i<16:=by omega
  have hstep:=uXo ⟨i,hl⟩ k
  dsimp only at hstep
  rw[hstep]
  exact le_min ((msN (ini.uXD (Nat.le_succ i)) k).trans (ih (by omega)))
   (ini.uYL ⟨i+1,hi⟩ (Nat.succ_pos _) le_rfl k)
theorem Initial.uWF{u deleted}{M:Model u deleted} {Γ}{F:Family M Γ}
  {D:dZ0 M.E.natDegree}{Crt:dZR D}{R:Rows F Crt}(ini:Initial R)
  {i:ℕ}(hi:i<17)(k:Fin 4):msM (ini.akE i) k≤history i k:=by
 rw[Initial.akE,ite_eq_left hi]
 exact ini.uWE hi k
theorem Initial.uXG{u deleted}{M:Model u deleted} {Γ}{F:Family M Γ}
  {D:dZ0 M.E.natDegree}{Crt:dZR D}{R:Rows F Crt}(ini:Initial R)
  {i:ℕ}(hi:i<17)(k:Fin 4):msM (ini.akE i) k≤uXr k:=by
 rw[Initial.akE,ite_eq_left hi]
 exact ini.uWD _ k
def d49(fee:Fin 3)(i:ℕ):kBv:=fun k=>weight (uWU i) fee k
def uYE:ℚ:=mty 17 (d49 0) history
def uYl:ℚ:=mty 17 (d49 2) (fun _=>uXr)
def uXs:ℕ:=(K1.p+1)*uXq 2+uXq 3
def uWK:ℕ:=(K1.p+1)*(uXa 0).U
def uW4:ℕ:=
 ∑i:Fin 17,(uW1 (uXa i).B (uXa i).J+uW1 (uX9 i).B (uX9 i).J)
theorem uYI:uYE<(K1.p:ℚ) :=Kq
theorem Initial.uYf{u deleted}{M:Model u deleted} {Γ}{F:Family M Γ}
  {D:dZ0 M.E.natDegree}{Crt:dZR D}{R:Rows F Crt}(ini:Initial R):
  (R.marks.filter (fun γ=>atX (R.family.scalar γ)∈ini.uYi)).card≤uXq 0:=by
 apply(card_le_card_of_injOn (fun γ=>atX (R.family.scalar γ))
  (fun _ hγ=>(mem_filter.mp hγ).2) ?_).trans ini.uYh
 intro γ hγ δ hδ eq
 exact R.family.distinct (mem_filter.mp hγ).1 (mem_filter.mp hδ).1
  (lER.lF0 eq)
theorem Initial.lF9{u deleted}{M:Model u deleted} {Γ}{F:Family M Γ}
  {D:dZ0 M.E.natDegree}{Crt:dZR D}{R:Rows F Crt}(ini:Initial R):
  (R.marks.filter (fun γ=>ini.seed.Covers (M.label γ))).card≤uXs:=by
 have bound:=lER.lF9
  (T:=R.marks.filter (fun γ=>ini.seed.Covers (M.label γ))) (uhR M).injOn ini.seed
  (ini.uYH.trans_lt (uXu 2)) (fun _ hγ=>(mem_filter.mp hγ).2)
 exact bound.trans (Nat.add_le_add (Nat.mul_le_mul_left _ ini.uYH) ini.uYJ)
theorem Initial.uWN{u deleted}{M:Model u deleted} {Γ}{F:Family M Γ}
  {D:dZ0 M.E.natDegree}{Crt:dZR D}{R:Rows F Crt}(ini:Initial R):
  (R.marks.filter (fun γ=>lFz (M.label γ) ini.content=0)).card≤uWK:=by
 let C:lER.lFa:=⟨ini.content,ini.mr0,∅⟩
 have bound:=lER.lF9
  (T:=R.marks.filter (fun γ=>lFz (M.label γ) ini.content=0)) (uhR M).injOn C
  (ini.uWM.trans_lt (uXe 0)) (fun _ hγ=>Or.inl (mem_filter.mp hγ).2)
 exact(by simpa only[C,card_empty,Nat.add_zero] using bound:
  (R.marks.filter (fun γ=>lFz (M.label γ) ini.content=0)).card≤(K1.p+1)*ini.content.totalDegree)
  |>.trans (Nat.mul_le_mul_left _ ini.uWM)
theorem Rows.uW8{u deleted}{M:Model u deleted} {Γ}{F:Family M Γ}
  {D:dZ0 M.E.natDegree}{Crt:dZR D}(R:Rows F Crt)(hi:M.E.natDegree≤11372):
  R.uW5.card≤uW4:=by
 calc
  _≤ ∑i:Fin 17,(R.uW6 (R.uW3 i).equation ∪ R.uW6 (R.uW7 i).equation).card:=
   card_biUnion_le
  _≤_:=sum_le_sum fun i _=>(card_union_le _ _).trans (Nat.add_le_add
   (uWp.uW8 R.family hi (uXb i) _ (R.uW3 i).lFl (filter_subset _ _)
    (fun _ hm=>(mem_filter.mp hm).2))
   (uWp.uW8 R.family hi (uYa i) _ (R.uW7 i).lFl (filter_subset _ _)
    (fun _ hm=>(mem_filter.mp hm).2)))
structure uWl{u deleted} {M:Model u deleted} {Γ} {F:Family M Γ}
  {D:dZ0 M.E.natDegree}{Crt:dZR D}{R:Rows F Crt}(ini:Initial R) where
 cover:ℕ→lEF
 cost:∀i<17,∀fee,(cover i).cost fee≤dot (weight (uWU i) fee) (mass (ini.aJx i))
 covers:∀i<17,∀γ∈R.marks,(∃J∈ini.aJx i,uWt R.family J γ) →
  γ∈(cover i).direct∨ ∃Q∈(cover i).avr,uWt R.family Q γ
theorem Initial.uWS{u deleted}{M:Model u deleted} {Γ}{F:Family M Γ}
  {D:dZ0 M.E.natDegree}{Crt:dZR D}{R:Rows F Crt}(ini:Initial R)
  (noPole:∀j i,(D.block j).eval (d0b i)≠0)
  (residues:∀γ∈Γ,kbG D (M.label γ) (F.scalar γ)):Nonempty (uWl ini):=by
 have pick (i:ℕ):∃C:lEF,i<17 →
   (∀fee,C.cost fee≤dot (weight (uWU i) fee) (mass (ini.aJx i))) ∧
   ∀γ∈R.marks,(∃J∈ini.aJx i,uWt R.family J γ)→γ∈C.direct∨ ∃Q∈C.avr,uWt R.family Q γ:=by
  by_cases hi:i<17
  · obtain⟨C,cap,cover⟩:=ini.uWT noPole residues hi
    exact⟨C,fun _=>⟨cap,cover⟩⟩
  · exact⟨lFk,fun h=>(hi h).elim⟩
 choose C hC using pick
 exact⟨⟨C,fun i h=>(hC i h).1,fun i h=>(hC i h).2⟩⟩
theorem uWl.uWO{u deleted}{M:Model u deleted} {Γ}{F:Family M Γ}
  {D:dZ0 M.E.natDegree}{Crt:dZR D}{R:Rows F Crt}{ini:Initial R}
  (C:uWl ini){i:ℕ}(hi:i<17)(fee:Fin 3):
  ((C.cover i).cost fee:ℚ)≤msc (d49 fee i) (msM (ini.aJx i)):=by
 have bound:=(Nat.cast_le (α:=ℚ)).mpr (C.cost i hi fee)
 simpa only[d49,msc,dot,msM,Nat.cast_sum,Nat.cast_mul] using bound
theorem uWl.uYG{u deleted}{M:Model u deleted} {Γ}{F:Family M Γ}
  {D:dZ0 M.E.natDegree}{Crt:dZR D}{R:Rows F Crt}{ini:Initial R}
  (C:uWl ini):(∑i∈range 17,((C.cover i).cost 0:ℚ))≤uYE:=
 (sum_le_sum fun _ h=>C.uWO (mem_range.mp h) 0).trans
  (mrO 17 _ _ ini.akE ini.aJx (fun _ hi=>ini.uYc hi) (fun _ _=>subset_rfl)
   (fun _ hi=>ini.uWF hi))
def uWl.uYm{u deleted}{M:Model u deleted} {Γ}{F:Family M Γ}
  {D:dZ0 M.E.natDegree}{Crt:dZR D}{R:Rows F Crt}{ini:Initial R}
  (C:uWl ini):Finset K:=(range 17).biUnion fun i=>(C.cover i).direct
theorem uWl.uYn{u deleted}{M:Model u deleted} {Γ}{F:Family M Γ}
  {D:dZ0 M.E.natDegree}{Crt:dZR D}{R:Rows F Crt}{ini:Initial R}
  (C:uWl ini):(C.uYm.card:ℚ)≤uYl:=by
 calc
  _≤ ∑i∈range 17,((C.cover i).cost 2:ℚ):=by
   exact_mod_cast (show C.uYm.card≤ ∑i∈range 17,(C.cover i).direct.card from card_biUnion_le)
  _≤ ∑i∈range 17,msc (d49 2 i) (msM (ini.aJx i)):=
   sum_le_sum fun i h=>C.uWO (mem_range.mp h) 2
  _≤_:=mrO 17 _ _ ini.akE ini.aJx (fun _ hi=>ini.uYc hi) (fun _ _=>subset_rfl)
   (fun _ hi=>ini.uXG hi)
private def Initial.uXz{u deleted}{M:Model u deleted} {Γ}{F:Family M Γ}
  {D:dZ0 M.E.natDegree}{Crt:dZR D}{R:Rows F Crt}(ini:Initial R):
  ℕ→Finset (Ideal dJB)
 | 0=>ini.uYq∪ini.parents
 | i+1=>ini.akE i
private def Initial.uXA{u deleted}{M:Model u deleted} {Γ}{F:Family M Γ}
  {D:dZ0 M.E.natDegree}{Crt:dZR D}{R:Rows F Crt}(ini:Initial R):
  ℕ→Finset (Ideal dJB)
 | 0=>ini.uYq
 | i+1=>ini.aJx i
theorem Initial.uXC{u deleted}{M:Model u deleted} {Γ}{F:Family M Γ}
  {D:dZ0 M.E.natDegree}{Crt:dZR D}{R:Rows F Crt}(ini:Initial R)
  (rank:kBv)(cut:ℕ→kBv):
  msc rank (msM ini.uYq)+(∑i∈range 17,msc (cut i) (msM (ini.aJx i))) +
   msc (mrB.running (uWB rank cut) 18) (msM ini.final) ≤
   mty 18 (uWB rank cut) (uWB (uXr) (history)):=by
 have aav:=mrB.mrP 18 (uWB rank cut) (uWB (uXr) (history))
  ini.uXz ini.uXA ?_ ?_ ?_
 · rw[show 18=17+1 by decide,sum_range_succ'] at aav
   have final:ini.uXz 18=ini.final:=by simp[Initial.uXz,Initial.akE]
   simpa only[uWB,Initial.uXA,final,add_comm] using aav
 · intro i hi
   cases i with
   | zero=>simpa only[Initial.uXz,ini.uXH] using
     (subset_union_right:ini.parents⊆ ini.uYq∪ini.parents)
   | succ i=>exact ini.uYc (by omega)
 · intro i hi
   cases i with
   | zero=>
    intro J mem
    apply mem_sdiff.mpr
    refine⟨mem_union_left _ mem,?_⟩
    rw[Initial.uXz,ini.uXH]
    exact fun h=>(disjoint_left.mp ini.disjoint) mem h
   | succ i=>exact subset_rfl
 · intro i hi k
   cases i with
   | zero=>exact(Nat.cast_le (α:=ℚ)).mpr (ini.fits k)
   | succ i=>exact ini.uWF (by omega) k
theorem Initial.uXB{u deleted}{M:Model u deleted} {Γ}{F:Family M Γ}
  {D:dZ0 M.E.natDegree}{Crt:dZR D}{R:Rows F Crt}(ini:Initial R)
  (rank:kBv)(cut:ℕ→kBv):
  msc rank (msM ini.uYq)+(∑i∈range 17,msc (cut i) (msM (ini.aJx i))) ≤
   mty 18 (uWB rank cut) (uWB uXr history):=
 (le_add_of_nonneg_right (mrB.mst 18 (uWB rank cut) ini.final)).trans
  (ini.uXC rank cut)
end fAU.uWo
end
end Merged_R6960MainGeometryBills
section Merged_R6960MainGeometryInvoice
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
namespace fAU.uWo
open Finset
open K1 (p)
open mrB (kBv msc mty)
open uWp (uWv uWB lambda mu tau)
open fAU.uWp (uXf uXi)
open scoped Classical BigOperators
def uWY:List ℕ:=
 [97587674,97587674,97587674,97587674,97587674,97587674,130451360,130451360,129133644,86967573,130451360,86967573,57923378,94698021,146945168,94698021,200279402]
def uXh:List ℕ:=
 [4365060,4365060,4365060,4365060,4365060,4365060,3205942,3205942,3237031,4915775,3205942,4915775,7493827,4496296,2816808,4496296,2009182]
def uWX(i:ℕ):ℕ:=uWY.getD i 0
def uXg(i:ℕ):ℕ:=uXh.getD i 0
private theorem uX2(v:ℕ→kBv)(T:List kBv)
  (h0:∀k,T.getD 0 (fun _=>0) k=0)
  (hstep:∀i:ℕ,i+1<T.length→ ∀k,
   max (T.getD i (fun _=>0) k) (v i k)=T.getD (i+1) (fun _=>0) k):
  ∀i<T.length, ∀k,mrB.running v i k=T.getD i (fun _=>0) k:=by
 intro i
 induction i with
 | zero=>intro _ k;exact(h0 k).symm
 | succ i ih=>
  intro hi k
  change max (mrB.running v i k) (v i k)=T.getD (i+1) (fun _=>0) k
  rw[ih (by omega) k]
  exact hstep i hi k
private theorem uX4(n:ℕ)(v hist:ℕ→kBv)(R:List kBv)
  (hR:∀i≤n, ∀k,mrB.running v i k=R.getD i (fun _=>0) k):
  mty n v hist =
   ∑i∈range n,msc (fun k=>R.getD (i+1) (fun _=>0) k-R.getD i (fun _=>0) k) (hist i):=by
 unfold mty
 refine sum_congr rfl fun i hi=> ?_
 have hlt:i<n:=mem_range.mp hi
 unfold msc
 refine sum_congr rfl fun k _=> ?_
 dsimp only
 rw[hR (i+1) (by omega) k,hR i (by omega) k]
private def uXU:List kBv:=[![0,0,0,0],
![7376,319,89,0],
![7376,319,89,0],
![7376,319,89,0],
![7376,319,89,0],
![7376,319,89,0],
![7376,319,89,0],
![14752,638,178,0],
![14752,638,178,0],
![14752,638,178,0],
![22128,957,267,0],
![22128,957,267,0],
![22128,957,267,0],
![50934,1914,534,0],
![271272,3190,890,0],
![271272,3190,890,0],
![271272,3190,890,0],
![550000,3190,890,0]]
private theorem uXW(k:Fin 4):uXU.getD 0 (fun _=>0) k=0:=by
 fin_cases k<;>decide+kernel
private theorem uXV(i:Fin 17)(k:Fin 4):
  max (uXU.getD i.val (fun _=>0) k) (d49 0 i.val k) =
   uXU.getD (i.val+1) (fun _=>0) k:=by
 fin_cases i<;>fin_cases k<;>decide+kernel
private def uXT:ℚ:=(7048904777991778613:ℚ)/30244688100
private theorem uX3:uYE=uXT:=by
 have hlen:uXU.length=18:=rfl
 have hR:∀i≤17, ∀k,mrB.running (d49 0) i k=uXU.getD i (fun _=>0) k:=
  fun i hi k=>uX2 _ uXU uXW
   (fun j hj=>uXV ⟨j,by omega⟩) i (by omega) k
 change mty 17 (d49 0) history=uXT
 rw[uX4 17 _ _ uXU hR]
 decide+kernel
private theorem uWH(i:Fin 17):
  p+1≤81*uWX i.val ∧
   min uYE (msc (d49 0 i.val) (history i.val))≤(uWX i.val:ℚ) ∧
   uXf (uWX i.val) (uXg i.val)=true:=by
 rw[uX3]
 fin_cases i<;>decide+kernel
theorem uYz{i:ℕ}(hi:i<17):
  uWv (uWX i) (uXg i) ∧
   min uYE (msc (d49 0 i) (history i))≤uWX i:=by
 obtain⟨base,degree,height⟩:=uWH ⟨i,hi⟩
 have hbase:((p+1:ℕ):ℚ)/81≤(uWX i:ℚ):=by
  rw[div_le_iff₀ (by norm_num:(0:ℚ)<81)]
  have hq:((p+1:ℕ):ℚ)≤((81*uWX i:ℕ):ℚ):=by exact_mod_cast base
  push_cast at hq ⊢;linarith
 exact⟨⟨hbase,Nat.cast_nonneg _,fun g hp hg=>uXi _ _ height g hp hg⟩,degree⟩
def uYp:ℕ:=uXq 2+2
def uYr:ℕ:=uXq 1+1
def pivot:ℚ:=min 70000 (tau*uYp)
def uYu:kBv:=
 ![0,4*lambda*uYp*tau+mu-4*lambda*pivot,4*lambda*uYr*(1-tau)+uYp,0]
def uYt:ℚ:=uYu 1+2*uYu 2+2*lambda*pivot^2+1
def uXK(i:ℕ):kBv:=
 fun k=>(uWX i:ℚ)*d49 0 i k+(uXg i:ℚ)*d49 1 i k
def uXI:ℚ:=
 mty 18 (uWB uYu uXK) (uWB uXr history)+uYE+uYt
def uXM:ℕ:=uXI.ceil.toNat+uYl.ceil.toNat+uXs+uXq 0+
 uW4+uWK
private def uXN:List kBv:=[![0,0,0,0],
![0,(uYu 1),(uYu 2),0],
![719806683424,(uYu 1),(uYu 2),388490340],
![719806683424,(uYu 1),(uYu 2),388490340],
![719806683424,(uYu 1),(uYu 2),388490340],
![719806683424,(uYu 1),(uYu 2),388490340],
![719806683424,(uYu 1),(uYu 2),388490340],
![719806683424,(uYu 1),(uYu 2),388490340],
![1924418462720,130522024064,(uYu 2),570657676],
![1924418462720,130522024064,(uYu 2),570657676],
![1924418462720,130522024064,(uYu 2),576191518],
![1924418462720,192004236561,(uYu 2),1312511925],
![1924418462720,192004236561,(uYu 2),1312511925],
![1924418462720,192004236561,(uYu 2),1312511925],
![2950269335052,492555929910,30931083852,4001703618],
![25688921552712,1521805895502,84281238690,4001703618],
![25688921552712,1521805895502,84281238690,4001703618],
![25688921552712,1521805895502,84281238690,4001703618],
![110153671100000,1653214823274,132785243526,4001703618]]
private def uXQ:List kBv:=[![0,0,0,0],
![0,0,7376,408],
![0,0,7376,408],
![0,0,7376,408],
![0,0,7376,408],
![0,0,7376,408],
![0,0,7376,408],
![0,0,14752,816],
![0,0,14752,816],
![0,0,14752,816],
![0,0,22128,1224],
![0,0,22128,1224],
![0,0,22128,1224],
![0,0,50934,2448],
![0,0,271272,4080],
![0,0,271272,4080],
![0,0,271272,4080],
![0,0,550000,4080]]
private theorem uXP(k:Fin 4):uXN.getD 0 (fun _=>0) k=0:=by
 fin_cases k<;>decide+kernel
private theorem uXO(i:Fin 18)(k:Fin 4):
  max (uXN.getD i.val (fun _=>0) k) (uWB uYu uXK i.val k) =
   uXN.getD (i.val+1) (fun _=>0) k:=by
 fin_cases i<;>fin_cases k<;>decide+kernel
private theorem uXS(k:Fin 4):uXQ.getD 0 (fun _=>0) k=0:=by
 fin_cases k<;>decide+kernel
private theorem uXR(i:Fin 17)(k:Fin 4):
  max (uXQ.getD i.val (fun _=>0) k) (d49 2 i.val k) =
   uXQ.getD (i.val+1) (fun _=>0) k:=by
 fin_cases i<;>fin_cases k<;>decide+kernel
private theorem uXZ:
  uXI =
   (∑i∈range 18,
    msc (fun k=>uXN.getD (i+1) (fun _=>0) k-uXN.getD i (fun _=>0) k)
     (uWB uXr history i))+uXT+uYt:=by
 unfold uXI
 have hlen:uXN.length=19:=rfl
 have hR:∀i≤18, ∀k,
   mrB.running (uWB uYu uXK) i k=uXN.getD i (fun _=>0) k:=
  fun i hi k=>uX2 _ uXN uXP
   (fun j hj=>uXO ⟨j,by omega⟩) i (by omega) k
 rw[uX4 18 _ _ uXN hR,uX3]
private theorem uX0:
  uYl =
   ∑i∈range 17,
    msc (fun k=>uXQ.getD (i+1) (fun _=>0) k-uXQ.getD i (fun _=>0) k)
     uXr:=by
 unfold uYl
 have hlen:uXQ.length=18:=rfl
 have hR:∀i≤17, ∀k,mrB.running (d49 2) i k=uXQ.getD i (fun _=>0) k:=
  fun i hi k=>uX2 _ uXQ uXS
   (fun j hj=>uXR ⟨j,by omega⟩) i (by omega) k
 exact uX4 17 _ _ uXQ hR
theorem uXY:uXM≤53000000000000000:=by
 unfold uXM
 rw[uXZ,uX0]
 decide+kernel
theorem uYx:uYp<p∧0≤uYu 1∧0≤uYu 2 :=Kq
end fAU.uWo
end
end Merged_R6960MainGeometryInvoice
end Z7000FarGeo1
section Z6969Source2537
set_option autoImplicit true
section Merged_R6960MainGeometryFee
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
namespace fAU.uWo
open Finset Polynomial
open K1 (K p)
open a6C (Jet gbv atX lFz)
open dZW (dZ0 dZR kbG d0b)
open dHs (dJB ODE)
open lEQ (mass lFQ lEU)
open lER (hEX Parent)
open mrB (mrA kBv msM msc msd msN msh)
open mrx (msv)
open uWp (Model Family uWt uWu uWy word uWP uX6
 uWR uYA uW1 lambda mu tau)
open fAU.uWp (uW2)
open scoped Classical BigOperators
def Initial.uYs{u deleted}{M:Model u deleted} {Γ}{F:Family M Γ}
  {D:dZ0 M.E.natDegree}{Crt:dZR D}{R:Rows F Crt}(ini:Initial R):Finset K:=
 R.marks.filter (fun γ=>∃J∈ini.uYq,uWt R.family J γ)
theorem Initial.uYv{u deleted}{M:Model u deleted} {Γ}{F:Family M Γ}
  {D:dZ0 M.E.natDegree}{Crt:dZR D}{R:Rows F Crt}(ini:Initial R)(hi:M.E.natDegree≤11372):
  (ini.uYs.card:ℚ)≤msc uYu (msM ini.uYq)+uYt:=by
 let S:=ini.uYq
 let B:=max 2 (mass S 2)
 let J:=max 1 (min (mass S 1) B)
 obtain⟨E,bio,roots⟩:=ini.uYy
 have mass_cap (k:Fin 4):mass S k≤uXq k:=
  (lFQ (subset_union_left:S⊆ini.uYq∪ini.parents) k).trans (ini.fits k)
 have hBm:B≤mass S 2+2:=max_le (by omega) (by omega)
 have hJm:J≤mass S 1+1:=max_le (by omega) ((min_le_left _ _).trans (by omega))
 have hB:B≤uYp:=hBm.trans (Nat.add_le_add_right (mass_cap 2) 2)
 have hJ:J≤uYr:=hJm.trans (Nat.add_le_add_right (mass_cap 1) 1)
 have hB2:2≤B:=le_max_left _ _
 have hJ1:1≤J:=le_max_left _ _
 have hJB:J≤B:=max_le (by omega) (min_le_right _ _)
 have degree:E.natDegree≤B:=by
  have top:E.coeff E.natDegree≠0:=by
   rw[Polynomial.coeff_natDegree]
   exact Polynomial.leadingCoeff_ne_zero.mpr bio.1
  have hn:(E.coeff E.natDegree).coeff (E.coeff E.natDegree).natDegree≠0:=by
   rw[Polynomial.coeff_natDegree]
   exact Polynomial.leadingCoeff_ne_zero.mpr top
  exact(Nat.le_add_left _ _).trans ((bio.2.2 _ _ hn).trans (le_max_right _ _))
 have ocaps:lEU E B J:=⟨bio.1,(le_min bio.2.1 degree).trans (le_max_right _ _),
  fun j i hz=>(bio.2.2 j i hz).trans (le_max_right _ _)⟩
 obtain⟨small,cJ,cB⟩:=uYx
 have guard:mrA B J:=⟨hB2,hJ1,hJB,hB.trans_lt small⟩
 have count:ini.uYs.card≤uW1 B J:=
  uWp.uW8 R.family hi guard E ocaps (filter_subset _ _)
   (fun γ mem=>roots γ (mem_filter.mp mem).1 (mem_filter.mp mem).2)
 have lin:=msv lambda mu tau pivot Kq Kq
  Kq Kq hJB hB hJ
 have fee:(uW1 B J:ℚ) ≤
   uYu 1*J+uYu 2*B+2*lambda*pivot^2+1:=by
  rw[uW2]
  exact lin
 have hJq:(J:ℚ)≤(mass S 1:ℚ)+1:=by exact_mod_cast hJm
 have hBq:(B:ℚ)≤(mass S 2:ℚ)+2:=by exact_mod_cast hBm
 have hjfee:=mul_le_mul_of_nonneg_left hJq cJ
 have hbfee:=mul_le_mul_of_nonneg_left hBq cB
 have hdot:msc uYu (msM ini.uYq) =
   uYu 1*(mass S 1:ℚ)+uYu 2*(mass S 2:ℚ):=by
  simp[msc,uYu,msM,Fin.sum_univ_succ,S]
 refine(Nat.cast_le.mpr count).trans (fee.trans ?_)
 rw[hdot,uYt]
 linarith only[hjfee,hbfee]
private theorem uWG{a:ℕ}{q:ℚ}(bound:(a:ℚ)≤q):a≤q.ceil.toNat:=by
 have ceil_cast:(q.ceil:ℚ)≤(q.ceil.toNat:ℚ):=by exact_mod_cast Int.self_le_toNat q.ceil
 exact_mod_cast bound.trans (Rat.le_ceil.trans ceil_cast)
theorem uWl.uWQ{u deleted}{M:Model u deleted} {Γ}{F:Family M Γ}
  {D:dZ0 M.E.natDegree}{Crt:dZR D}{R:Rows F Crt}{ini:Initial R}
  (C:uWl ini)(hiM:M.E.natDegree≤11372){i:ℕ}(hi:i<17):
  ((uWP R.family (C.cover i)).card:ℚ)≤
   msc (uXK i) (msM (ini.aJx i))+((C.cover i).cost 0:ℚ):=by
 have global:((C.cover i).cost 0:ℚ)≤uYE:=
  (single_le_sum (fun j _=>Nat.cast_nonneg (α:=ℚ) ((C.cover j).cost 0))
   (mem_range.mpr hi)).trans C.uYG
 have jXL:((C.cover i).cost 0:ℚ)≤ msc (d49 0 i) (history i):=
  (C.uWO hi 0).trans (msd (fun _=>Nat.cast_nonneg _)
   (fun k=>(msN sdiff_subset k).trans (ini.uWF hi k)))
 have prime:(C.cover i).cost 0<p:=by exact_mod_cast global.trans_lt uYI
 obtain⟨ok,degree⟩:=uYz hi
 have count:=uYA R.family (uWR R.family hiM) ok (C.cover i)
  global ((min_le_min le_rfl jXL).trans degree) prime
 calc
  _≤(uWX i:ℚ)*((C.cover i).cost 0:ℚ) +
     (uXg i:ℚ)*((C.cover i).cost 1:ℚ)+((C.cover i).cost 0:ℚ):=count
  _≤(uWX i:ℚ)*msc (d49 0 i) (msM (ini.aJx i)) +
     (uXg i:ℚ)*msc (d49 1 i) (msM (ini.aJx i)) +
     ((C.cover i).cost 0:ℚ):=
   add_le_add (add_le_add (mul_le_mul_of_nonneg_left (C.uWO hi 0) (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_left (C.uWO hi 1) (Nat.cast_nonneg _))) le_rfl
  _=_:=by rw[msh];rfl
def uWl.uXJ{u deleted}{M:Model u deleted} {Γ}{F:Family M Γ}
  {D:dZ0 M.E.natDegree}{Crt:dZR D}{R:Rows F Crt}{ini:Initial R}(C:uWl ini):
  Finset K:=ini.uYs ∪ (range 17).biUnion (fun i=>uWP R.family (C.cover i))
theorem uWl.uXL{u deleted}{M:Model u deleted} {Γ}{F:Family M Γ}
  {D:dZ0 M.E.natDegree}{Crt:dZR D}{R:Rows F Crt}{ini:Initial R}
  (C:uWl ini)(hi:M.E.natDegree≤11372):C.uXJ.card≤(uXI).ceil.toNat:=by
 apply uWG
 have cum:(C.uXJ.card:ℚ)≤(ini.uYs.card:ℚ) +
   ∑i∈range 17,((uWP R.family (C.cover i)).card:ℚ):=by
  exact_mod_cast (show C.uXJ.card≤ ini.uYs.card +
   ∑i∈range 17,(uWP R.family (C.cover i)).card from
    (card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
 have sum_cuts:=sum_le_sum (fun _ mem=>C.uWQ hi (mem_range.mp mem))
  (s:=range 17)
 rw[sum_add_distrib] at sum_cuts
 have both:=add_le_add (ini.uYv hi) sum_cuts
 have joint:=ini.uXB uYu uXK
 have seed:=C.uYG
 have total:=cum.trans both
 unfold uXI
 linarith only[total,joint,seed]
def Initial.uYF{u deleted}{M:Model u deleted} {Γ}{F:Family M Γ}
  {D:dZ0 M.E.natDegree}{Crt:dZR D}{R:Rows F Crt}(ini:Initial R):Finset K:=
 R.marks.filter (fun γ=>ini.seed.Covers (M.label γ))
def Initial.uYg{u deleted}{M:Model u deleted} {Γ}{F:Family M Γ}
  {D:dZ0 M.E.natDegree}{Crt:dZR D}{R:Rows F Crt}(ini:Initial R):Finset K:=
 R.marks.filter (fun γ=>atX (R.family.scalar γ)∈ini.uYi)
def Initial.uWL{u deleted}{M:Model u deleted} {Γ}{F:Family M Γ}
  {D:dZ0 M.E.natDegree}{Crt:dZR D}{R:Rows F Crt}(ini:Initial R):Finset K:=
 R.marks.filter (fun γ=>lFz (M.label γ) ini.content=0)
def uWl.aKV{u deleted}{M:Model u deleted} {Γ}{F:Family M Γ}
  {D:dZ0 M.E.natDegree}{Crt:dZR D}{R:Rows F Crt}{ini:Initial R}
  (C:uWl ini):Finset K:=
 (C.uXJ ∪ C.uYm) ∪ (ini.uYF ∪ ini.uYg) ∪ (R.uW5 ∪ ini.uWL)
theorem uWl.uYj{u deleted}{M:Model u deleted} {Γ}{F:Family M Γ}
  {D:dZ0 M.E.natDegree}{Crt:dZR D}{R:Rows F Crt}{ini:Initial R}
  (C:uWl ini)(hi:M.E.natDegree≤11372):C.aKV.card≤uXM:=by
 have ae1:=card_union_le
  ((C.uXJ ∪ C.uYm) ∪ (ini.uYF ∪ ini.uYg)) (R.uW5 ∪ ini.uWL)
 have left:=card_union_le (C.uXJ ∪ C.uYm) (ini.uYF ∪ ini.uYg)
 have cuts:=card_union_le C.uXJ C.uYm
 have low:=card_union_le ini.uYF ini.uYg
 have fixed:=card_union_le R.uW5 ini.uWL
 have ajE:=C.uXL hi
 have points:=uWG C.uYn
 have dGM:ini.uYF.card≤uXs:=ini.lF9
 have uYi:ini.uYg.card≤uXq 0:=ini.uYf
 have content:ini.uWL.card≤uWK:=ini.uWN
 have fixedCard:=R.uW8 hi
 unfold uXM uWl.aKV
 omega
theorem Rows.uX1{u deleted}{M:Model u deleted} {Γ}{F:Family M Γ}
  {D:dZ0 M.E.natDegree}{Crt:dZR D}(R:Rows F Crt)
  (hi:M.E.natDegree≤11372)(noPole:∀j i,(D.block j).eval (d0b i)≠0)
  (residues:∀γ∈Γ,kbG D (M.label γ) (F.scalar γ)):
  ∃(aKV:Finset K) (S:Finset hEX),
   aKV.card≤53000000000000000∧(∀q∈S,Parent q∧uWy Crt (word M) q) ∧
   ∀γ∈R.marks,γ∈aKV∨ ∃q∈S,uWu F q γ:=by
 obtain⟨ini⟩:=R.uXt
 obtain⟨C⟩:=ini.uWS noPole residues
 obtain⟨S,geom,agK⟩:=ini.uYQ
 refine⟨C.aKV,S,(C.uYj hi).trans uXY,geom,?_⟩
 intro γ hγ
 rcases ini.covers γ hγ with fixed | content | seed | ord | rank | ⟨J,mem,on⟩
 · exact Or.inl (mem_union_right _ (mem_union_left _ fixed))
 · exact Or.inl (mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hγ,content⟩)))
 · exact Or.inl (mem_union_left _ (mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hγ,seed⟩))))
 · exact Or.inl (mem_union_left _ (mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hγ,ord⟩))))
 · exact Or.inl (mem_union_left _ (mem_union_left _ (mem_union_left _
    (mem_union_left _ (mem_filter.mpr ⟨hγ,rank⟩)))))
 · rcases ini.uYD mem with final | ⟨i,hi,aJx⟩
   · exact Or.inr (agK γ hγ ⟨J,final,on⟩)
   · rcases C.covers i hi γ hγ ⟨J,aJx,on⟩ with point | ⟨Q,hQ,hmark⟩
     · have aqL:γ∈C.uYm:=mem_biUnion.mpr ⟨i,mem_range.mpr hi,point⟩
       exact Or.inl (mem_union_left _ (mem_union_left _ (mem_union_right _ aqL)))
     · have aqL:γ∈(range 17).biUnion (fun i=>uWP R.family (C.cover i)):=
        mem_biUnion.mpr ⟨i,mem_range.mpr hi,uX6 (F:=R.family) hγ hQ hmark⟩
       exact Or.inl (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ aqL))))
end fAU.uWo
end
end Merged_R6960MainGeometryFee
section Merged_R6960MainGeometryUnion
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000
namespace fAU.uWo
open Finset
open K1 (K)
open a6C (gbv)
open dZW (dZ0 dZR kbG d0b)
open lER (hEX Parent lE2)
open uWp (Model Family uWu uWy word uWZ)
open scoped Classical
def uYo:ℕ:=94000000000000000
theorem Rows.uWI{u deleted}{M:Model u deleted} {Γ}{F:Family M Γ}
  {D:dZ0 M.E.natDegree}{Crt:dZR D}(R:Rows F Crt)
  (lo:5589≤M.E.natDegree)(hi:M.E.natDegree≤11372)
  (noPole:∀j i,(D.block j).eval (d0b i)≠0)
  (residues:∀γ∈Γ,kbG D (M.label γ) (F.scalar γ)):
  ∃(aKV:Finset K) (S:Finset hEX),aKV.card≤uYo ∧
   (∀q∈S,Parent q∧uWy Crt (word M) q) ∧
   ∀γ∈Γ,γ∈aKV∨ ∃q∈S,uWu F q γ:=by
 obtain⟨main,left,fee,passing,cover⟩:=R.uX1 hi noPole residues
 rcases R.out.kind with unit | common
 · refine⟨main,left,fee.trans Kq,passing,?_⟩
   intro γ hγ
   apply cover
   exact mem_filter.mpr ⟨hγ,by simp[unit,gbv]⟩
 · obtain⟨uYB,right,cost,retains,rescue_cover⟩:=
    uWZ F Crt lo hi noPole residues common
   refine⟨main∪uYB,left∪right,
    (card_union_le _ _).trans ((Nat.add_le_add fee cost).trans Kq),?_,?_⟩
   · intro q hq
     exact(mem_union.mp hq).elim (passing q) (retains q)
   · intro γ hγ
     let lift (paid':Finset K) (S':Finset hEX)
       (hp:paid'⊆main∪uYB)(hs:S'⊆left∪right)
       (on:γ∈paid'∨ ∃q∈S',uWu F q γ):
       γ∈main∪uYB∨ ∃q∈left∪right,uWu F q γ:=by
      rcases on with aqL | ⟨q,hq,hmark⟩
      · exact Or.inl (hp aqL)
      · exact Or.inr ⟨q,hs hq,hmark⟩
     by_cases e:gbv R.out.exception (M.label γ) (F.scalar γ)=0
     · exact lift uYB right subset_union_right subset_union_right (rescue_cover γ hγ e)
     · exact lift main left subset_union_left subset_union_left
        (cover γ (mem_filter.mpr ⟨hγ,e⟩))
theorem uWI{u deleted}{M:Model u deleted} {Γ}(F:Family M Γ)
  {D:dZ0 M.E.natDegree}(Crt:dZR D)
  (lo:5589≤M.E.natDegree)(hi:M.E.natDegree≤11372)
  (noPole:∀j i,(D.block j).eval (d0b i)≠0)
  (residues:∀γ∈Γ,kbG D (M.label γ) (F.scalar γ)):
  ∃(aKV:Finset K) (S:Finset hEX),aKV.card≤uYo ∧
   (∀q∈S,Parent q∧uWy Crt (word M) q) ∧
   (S.Nonempty→ ∃f,lE2 S f) ∧
   ∀γ∈Γ,γ∈aKV∨ ∃q∈S,uWu F q γ:=by
 obtain⟨R⟩:=rows F Crt lo hi noPole residues
 obtain⟨aKV,S,fee,geom,cover⟩:=R.uWI lo hi noPole residues
 exact⟨aKV,S,fee,geom,fun hs=>lYm.proof S hs (fun q hq=>(geom q hq).1),cover⟩
end fAU.uWo
end
end Merged_R6960MainGeometryUnion
end Z6969Source2537
section Z7000FarGeo2
set_option autoImplicit true
namespace uWw.uWs
open Polynomial Finset
open K1 (K)
open a6C (Equation L lFe gbv)
open dZW (dZ0 dZR d0b kbG)
open lER (hEX Parent lE2)
open mnX (moj mqc mp5 mqp)
open mnY (swap)
open fAU
open uWp (Model Family uWy uYO word)
open uWr (uYM witness uWA positive)
open scoped Polynomial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
private theorem aPM{h:ℕ}{D:dZ0 h}(Crt:dZR D)(w:K1.I→L)
  (lo:5589≤h)(hi:h≤11372){S:Finset hEX}
  (parents:∀q∈S,Parent q∧uWy Crt w q)
  {f:Equation}(product:lE2 S f)(e:ℕ)
  (ep:0<e)(en:e≤f.natDegree)(U d:Fin 2→ℕ)
  (box:U 0+U 1≤uYO.U)
  (aaK:mp5 h uYM.mnE uYM.mnI U <
   mqc 178276 h uYO e U d)
  (slots:∀r,mqp U (moj f) r≤mqp U d r):False:=by
 have width:uYO.B*(131071-h)≤uYO.m*178276:=
  (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left lo 131071)).trans Kq
 exact(not_le_of_gt aaK) (mnX.mHI (h:=h) (by omega) (by omega)
  (lt_of_le_of_lt hi (by decide)) Crt w 178276 uYO U d (by decide) (by decide)
  box uWA.moment.2 width uWA.nodes.le uWA.moment.1 ep
  (fun q hq=>(parents q hq).1) (fun q hq=>(parents q hq).2.original)
  product.primitive.ne_zero en product slots)
private theorem uWC(i:Fin 75):(witness i.val).U 0+(witness i.val).U 1≤uYO.U:=by
 fin_cases i<;>decide+kernel
private theorem uYe(i:Fin 75):(witness i.val).order 0=0:=by
 fin_cases i<;>decide+kernel
theorem degrees{h:ℕ}{D:dZ0 h}(Crt:dZR D)(w:K1.I→L)
  (lo:5589≤h)(hi:h≤11372){S:Finset hEX}
  (parents:∀q∈S,Parent q∧uWy Crt w q){f:Equation}(product:lE2 S f):
  f.natDegree<74∧ ∀j:Fin 2,moj f j<(witness f.natDegree).order 1:=by
 have rule (i:Fin 75) (ip:0< i.val) (e:i.val≤f.natDegree):
   ¬(∀r,mqp (witness i.val).U (moj f) r≤
    mqp (witness i.val).U (witness i.val).order r):=
  aPM Crt w lo hi parents product i.val ip e _ _ (uWC i) (positive lo (by omega) i ip)
 have rev (i:Fin 75) (ip:0< i.val) (e:i.val≤f.natDegree):
   ¬(∀r,mqp (swap (witness i.val).U) (moj f) r≤
    mqp (swap (witness i.val).U) (swap (witness i.val).order) r):=by
  apply aPM Crt w lo hi parents product i.val ip e
  · simpa[Nat.add_comm] using uWC i
  · rw[mnY.moM,mnY.mo1]
    exact positive lo (by omega) i ip
 have grade:f.natDegree<74:=by
  by_contra! big
  apply rule 74 (by decide) (by simpa using big)
  intro r
  change (_+1-r*moj f 0)*(_+1-r*moj f 1)≤(_+1-r*0)*(_+1-r*0)
  simp only[Nat.mul_zero,Nat.sub_zero]
  exact Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
 refine⟨grade,?_⟩
 let i:Fin 75:=⟨f.natDegree,by omega⟩
 let t:=witness f.natDegree
 have ip:0< i.val:=product.positive
 have z0:t.order 0=0:=uYe i
 intro j
 by_contra! bad
 fin_cases j
 · apply rev i ip le_rfl
   intro r
   apply Nat.mul_le_mul (Nat.sub_le_sub_left (Nat.mul_le_mul_left r bad) _)
   change _≤_+1-r*t.order 0
   rw[z0,Nat.mul_zero,Nat.sub_zero];exact Nat.sub_le _ _
 · apply rule i ip le_rfl
   intro r
   apply Nat.mul_le_mul _ (Nat.sub_le_sub_left (Nat.mul_le_mul_left r bad) _)
   change _≤_+1-r*t.order 0
   rw[z0,Nat.mul_zero,Nat.sub_zero];exact Nat.sub_le _ _
theorem count{u deleted}(M:P1.lGq 11372 u deleted){Γ:Finset K}(F:P1.lGn 178276 M Γ)
  (lo:5589≤M.E.natDegree)(hi:M.E.natDegree≤11372):
  Γ.card≤250000000000000000:=by
 classical
 have hlo:5589≤M.E.natDegree:=by omega
 have hhi:M.E.natDegree≤11372:=by omega
 obtain⟨D,⟨Crt⟩,regular,residues⟩:=uWx.uYd M F
 obtain⟨aKV,S,fee,geom,prod,cover⟩:=uWo.uWI F Crt hlo hhi regular residues
 by_cases qs6:S.Nonempty
 · obtain⟨f,project⟩:=prod qs6
   obtain⟨grade,ga6⟩:=degrees Crt (word M) hlo hhi geom project
   let T:=Γ\aKV
   have sub:T⊆Γ:=sdiff_subset
   have words:mEc.Word 178276 142443 M.word F.scalar T:=by
    refine⟨F.distinct.mono sub,?_,?_⟩
    · intro γ hγ
      rcases (F.aqL γ (sub hγ)).ggZ with zero|degree
      · simp[zero]
      · change ((F.scalar γ).natDegree:ℤ)≤131071+M.gfZ at degree
        unfold P1.lGq.gfZ at degree
        omega
    · intro γ hγ
      let aqL:=F.aqL γ (sub hγ)
      exact⟨aqL.bad.support,aqL.bad.lGs,aqL.gg0⟩
   have nVe:=uWq.count words M.label (uWp.uhR M) f
    project.positive grade project.separable ga6 (by
     intro γ hγ
     obtain⟨mem,out⟩:=mem_sdiff.mp hγ
     obtain⟨q,hq,on⟩:=(cover γ mem).resolve_left out
     simpa only[gbv,eval₂_C,coe_eval₂RingHom,lFe] using on _ (project.afN q hq))
   have sizes:=card_sdiff_add_card_inter Γ aKV
   have left:(Γ∩aKV).card≤aKV.card:=card_le_card inter_subset_right
   change T.card+(Γ∩aKV).card=Γ.card at sizes
   have final:=Nat.add_le_add nVe (left.trans fee)
   rw[sizes] at final
   exact final.trans Kq
 · have contain:Γ⊆aKV:=by
    intro γ hγ
    exact(cover γ hγ).resolve_right (fun ⟨q,hq,_⟩=>qs6 ⟨q,hq⟩)
   exact(card_le_card contain).trans (fee.trans Kq)
end uWw.uWs
end Z7000FarGeo2
end
namespace abk.a5m.Orbit.j4h
open abk.Protocol
open scoped Classical
theorem aCw{r:I→K}{g F:a5j}{t:Finset K}
  {B V:Polynomial K}{a:ℕ}{w:K}(h:Chord r g t B V F a w)
  (ht:250000000000000001≤t.card)
  (hm:∀z∈t,178276≤(marks r (g z)).card)
  (hb:B.natDegree+a≤11372):B.natDegree≤5588:=by
 obtain⟨u,M,U,_,he,_⟩:=mVV.family h hb hm
 by_contra! hwide
 have hc:=uWw.uWs.count M U (by omega) (by omega)
 omega
end abk.a5m.Orbit.j4h
end
end
section
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 3000000
set_option maxRecDepth 26000
namespace ieH.Protocol
open ProximityPrize.Benchmark
theorem npe
  (hl:CJ0.ieM 178276 9999999999999999)
  (hm:ieJ 264980728111395088):
  ProtocolClaim 7120 191 597:=
 ieQ (by decide+kernel) hl hm
end ieH.Protocol
/- MereSlope71 -/
noncomputable section
namespace abk.a5m.Orbit
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Geometry MvPolynomial Finset ProximityPrize.Benchmark abk.Protocol
open a6J.a6M (p σ dN5)
open scoped Classical
open cfN
variable{u:dNw}{f g:a5j}{s t:Finset K}
variable{w:K}{J:Finset I}
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000
namespace j4h
local instance (priority:=high) mereDecidableI20:DecidableEq I:=Classical.typeDecidableEq _
theorem nph(hf:ieH.a5m.Family u f s)
  (hsize:264980728111395089≤ s.card):
  ∃S⊆s, ∃P Q R,aAx u f S P Q R ∧
   ∃U⊆S,264940000000000000≤U.card∧ ∀z∈U,Clear P Q z:=by
 obtain⟨s',hs',P,Q,R,hm,h₁⟩:=npf hf (by omega)
 obtain⟨t,ht,ht',hc⟩:=dNR h₁ hm
 obtain⟨w,hw⟩:=card_pos.mp (lt_of_lt_of_le (by decide) ht')
 let T:Tower u f s' t P Q R w:=
  ⟨h₁,ht,le_trans (by decide) ht',hc,hw,fun z hz=>
   (lJz h₁ (ht hz) (hc z hz) (fun c=>divide h₁ (ht hz) (hc z hz) c w)).some⟩
 obtain⟨T'⟩:=descend T
 obtain⟨C₁⟩:=conductor T'
 obtain⟨G,H⟩:=Kernel.minimum C₁
 obtain⟨D,hD⟩:=G.basis
 obtain⟨r,g,hp,he,hh⟩:=G.dNQ hD
 have hch:=G.bGl H hD hp he
 let J:=univ.filter fun i:I=>defect u P Q R i≠0
 have hJ (i:I) (h:defect u P Q R i≠0):i∈J:=mem_filter.mpr ⟨mem_univ _,h⟩
 have ho (z:K) (hz:z∈t):zeros u f z⊆univ \ J:=by
  intro i hi
  exact mem_sdiff.mpr ⟨mem_univ _,fun h=>(mem_filter.mp h).2 (h₁.aAN z (ht hz) i hi)⟩
 obtain⟨hj,hb⟩:=joint hch ht' (fun z hz=>hf.mass z (hs' (ht hz))) hh ho
 have amP:=G.lNm D
 have hj':J.card+dOk P Q≤33699:=by
  rw[lMI h₁]
  omega
 have h:Family u f s:=
  ⟨hf.deg,fun z hz=>(show 176547≤178276 by decide).trans (hf.mass z hz),hf.bad⟩
 obtain⟨S,hS,hcard,hmark⟩:=dNr.dOb h₁ h (by omega) hJ hj'
 obtain⟨U,hU,ad3,hgood⟩:=dNr.dNB G S
 refine⟨S,hS,P,Q,R,hmark,U,hU,?_,hgood⟩
 have h₀:J.card+(degreeOf 0 P-G.B.natDegree)≤14643:=by omega
 rw[show 1+p*1=2130706434 by decide+kernel] at hcard ad3
 omega
end j4h
theorem npg(h:ieH.a5m.Family u f s)
  (hsize:264980728111395089≤ s.card):
  ∃r g t B V F a w,Chord r g t B V F a w∧264940000000000000≤t.card ∧
   ∀z∈t,178276≤(marks r (g z)).card:=by
 obtain⟨s',hs',P,Q,R,h₁,t,ht,ht',hc⟩:=j4h.nph h hsize
 obtain⟨w,hw⟩:=card_pos.mp (lt_of_lt_of_le (by decide) ht')
 let T:Tower u f s' t P Q R w:=
  ⟨h₁,ht,le_trans (by decide) ht',hc,hw,fun z hz=>
   (lJz h₁ (ht hz) (hc z hz) (fun c=>divide h₁ (ht hz) (hc z hz) c w)).some⟩
 obtain⟨T'⟩:=descend T
 obtain⟨C₁⟩:=conductor T'
 obtain⟨G,H⟩:=Kernel.minimum C₁
 obtain⟨D,hD⟩:=G.basis
 obtain⟨r,g,hp,he,hh⟩:=G.dNQ hD
 refine⟨_,_,_,_,_,_,_,_,G.bGl H hD hp he,ht',fun z hz=> ?_⟩
 exact(h.mass z (hs' (ht hz))).trans (card_le_card (hh z hz))
end abk.a5m.Orbit
end
section Reduction7101
/- Reduction of the 71.11 target to a scalar estimate and the remaining chord range. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace abk.a5m.Orbit
open Finset ProximityPrize.Benchmark abk.Protocol
open a6J.a6M (p)
open scoped Classical
open cfN abk.Polar Chord
namespace j4h
def npc:Prop:=
 ∀(r:I→K) (g:a5j) (t:Finset K) (B V:Polynomial K) (F:a5j)
  (a:ℕ)(w:K),Chord r g t B V F a w→264940000000000000≤t.card →
  (∀z∈t,178276≤(marks r (g z)).card) →
  a<B.natDegree→B.natDegree+a≤11372→False
theorem kvb(hl:CJ0.ieM 178276 9999999999999999)
  (hc:npc):ProtocolClaim 7120 191 597:=by
 apply ieH.Protocol.npe hl
 intro u s hs
 by_contra! hcard
 obtain⟨f,hf⟩:=ieH.a5m.npd u s hs
 obtain⟨r,g,t,B,V,F,a,w,h,ht,hm⟩:=npg hf hcard
 exact hc r g t B V F a w h ht hm (positive hl h (by omega) hm) (upper h (by omega) hm)
end j4h
end abk.a5m.Orbit
end
end Reduction7101
end
section
set_option Elab.async false
set_option linter.all false
/- Restriction retains the chord anchor. -/
set_option autoImplicit false
namespace jYK
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open scoped Classical
variable{r:I→K}{g:a5j}{t:Finset K}{B V:Polynomial K}
 {F:a5j}{a:ℕ}{w:K}
theorem restrict{n:ℕ}(h:Chord r g t B V F a w)
  (hn:132973481616967378≤n)(ht:n≤t.card):
  ∃s⊆t,n=s.card∧Chord r g s B V F a w:=by
 have hu:n-1≤(t.erase w).card:=by
  rw[Finset.card_erase_of_mem h.anchor]
  omega
 obtain⟨u,hus,he⟩:=Finset.exists_subset_card_eq hu
 have hw:w∉u:=fun m=>(Finset.mem_erase.mp (hus m)).1 rfl
 have hsub:insert w u⊆t:=
  Finset.insert_subset h.anchor (Finset.Subset.trans hus (Finset.erase_subset w t))
 have heq:n=(insert w u).card:=by
  rw[Finset.card_insert_of_notMem hw,he]
  omega
 refine⟨_,hsub,heq, ?_⟩
 exact {
  inj:=fun _ hx _ hy=>h.inj (hsub hx) (hsub hy)
  degree:=fun z hz=>h.degree z (hsub hz)
  mass:=fun z hz=>h.mass z (hsub hz)
  aaS:=heq ▸ hn
  prime:=h.prime
  fixed:=fun z hz=>h.fixed z (hsub hz)
  anchor:=Finset.mem_insert_self _ _
  zero:=h.zero
  nonzero:=h.nonzero
  agI:=h.agI
  sep:=h.sep
  width:=h.width
  cap:=h.cap
  agx:=h.agx
  slope:=h.slope
  affine:=h.affine
  safe:=fun z hz=>h.safe z (hsub hz)
  height:=fun z hz=>h.height z (hsub hz)
  clean:=fun z hz=>h.clean z (hsub hz)
  ku7:=fun z hz y hy=>h.ku7 z (hsub hz) y (hsub hy)
  residue:=fun z hz=>h.residue z (hsub hz)
 }
theorem ku8{n l u:ℕ}(proof:jYJ n l u)
  (hn:132973481616967378≤n)
  (h:Chord r g t B V F a w)(ht:n≤t.card)
  (mass:∀z∈t,178276≤(marks r (g z)).card)
  (lo:a+l≤B.natDegree)(hi:B.natDegree≤a+u):False:=by
 obtain⟨s,hs,eq,small⟩:=restrict h hn ht
 exact proof small eq (fun z hz=>mass z (hs hz)) lo hi
end jYK
namespace ieH
section
open ProximityPrize.Benchmark abk.a5m.Orbit.j4h
/-- Restrict each part of the argument independently, keeping the anchor. -/
theorem kva(h₀:ℕ)
  (hl:CJ0.ieM 178276 9999999999999999)
  (lower:jYK.jYJ 264940000000000000 1 h₀)
  (upper:jYK.jYJ 264940000000000000 (h₀+1) 5588):
  ProtocolClaim 7120 191 597:=by
 apply kvb hl
 intro r g t B V F a w h ht hm lo hi
 have hb:=aCw h (by omega) hm hi
 by_cases cut:B.natDegree≤a+h₀
 · exact jYK.ku8 lower (by decide) h (by omega) hm (by omega) cut
 exact jYK.ku8 upper (by decide) h (by omega) hm (by omega) (by omega)
end
section
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
def ku6(l u:ℕ)(above:Bool):Prop:=
 ∀{r:I→K} {g:a5j} {t:Finset K} {B V:Polynomial K}
  {F:a5j}{a:ℕ}{w:K},Chord r g t B V F a w →
  264940000000000000=t.card →
  (∀z∈t,178276≤(marks r (g z)).card) →
  a+l≤B.natDegree→B.natDegree≤a+5588 →
  (if above then u<B.natDegree+a else B.natDegree+a≤u)→False
theorem ku9(hl:CJ0.ieM 178276 9999999999999999)
  (lower:jYK.jYJ 264940000000000000 1 890)
  (middle:ku6 891 1144 false)
  (upper:ku6 891 1144 true):
  ProtocolClaim 7120 191 597:=by
 refine kva 890 hl lower ?_
 intro r g t B V F a w c n h lo hi
 by_cases k:B.natDegree+a≤1144
 · exact middle c n h lo hi (by simpa using k)
 exact upper c n h lo hi (by simpa using lt_of_not_ge k)
end
end ieH
end
