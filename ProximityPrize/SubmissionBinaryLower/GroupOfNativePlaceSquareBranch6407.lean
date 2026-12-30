import ProximityPrize.SubmissionBinaryLower.TripleGate46
import ProximityPrize.SubmissionBinaryLower.GroupOfNativePlaceBetaSource6407
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubY ucP udk ubY.Mt
open ubY.Ra
open uee ucB ubl uea
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxRecDepth 5000
set_option maxHeartbeats 1700000
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
local notation (priority := high) "X" => Polynomial.X
section
private theorem Lg (P:K[X]):
  hasseDeriv 2 P.derivative=hasseDeriv 3 P:=by
 have e:=LinearMap.congr_fun (hasseDeriv_comp (R:=K) 2 1) P
 simp only[LinearMap.comp_apply,LinearMap.smul_apply,hasseDeriv_one] at e
 change _=3 • _ at e
 have h:((3:ℕ):K[X])=1:=by
  have two:(2:K[X])=0:=CharP.cast_eq_zero _ 2
  norm_cast at two ⊢
 simpa only [nsmul_eq_mul,h,one_mul] using e
private theorem Kj (P:K[X]) (hd:P.derivative=0)
  (AM1:hasseDeriv 2 P=0):∃ U:K[X],P=U^4:=by
 obtain ⟨Q,hq⟩:=(uiP P).mp hd
 rw[hq,ulk] at AM1
 obtain ⟨U,hu⟩:=(uiP Q).mp (sq_eq_zero_iff.mp AM1)
 exact ⟨U,by rw[hq,hu,<-pow_mul]⟩
private theorem L5 (a κ J:K[X]):
  L κ (a^3*J)=a*op a κ J:=by
 unfold L op
 rw[show a^3=a^2*a by ring]
 simp only[unR,ulk,derivative_mul,uc9,zero_mul,zero_add]
 ring
theorem Jqk (P M κ:K[X]) (μ:K) (μn:μ≠0)
  (md:M.derivative=C μ) (kd:κ.derivative=0)
  (mh:hasseDeriv 2 M=κ*M.derivative) (flat:L κ P=0):
  ∃ A B:K[X],P=A^4+M*B^4:=by
 have p3:hasseDeriv 3 P=0:=by
  have e:=congrArg Polynomial.derivative flat
  rw[L,derivative_add,Mwp,derivative_mul,kd,
   uby.ukK,derivative_zero,zero_mul,mul_zero,
   add_zero,add_zero] at e
  exact e
 let Q:=C μ⁻¹*P.derivative
 have qd:Q.derivative=0:=by
  simp[Q,derivative_mul,uby.ukK]
 have CZ0:hasseDeriv 2 Q=0:=by
  simp[Q,unR,hasseDeriv_C,Lg,p3]
 obtain ⟨B,b⟩:=Kj Q qd CZ0
 have pd:P.derivative=M.derivative*B^4:=by
  rw[md,<-b]
  unfold Q
  rw[<-mul_assoc,<-map_mul,mul_inv_cancel₀ μn,map_one,one_mul]
 have A9Z:hasseDeriv 2 P=hasseDeriv 2 M*B^4:=by
  rw[mh,mul_assoc,<-pd]
  unfold L at flat
  exact eq_neg_of_add_eq_zero_left flat |>.trans (CharTwo.neg_eq _)
 let J:=P-M*B^4
 have jd:J.derivative=0:=by
  simp only[J,derivative_sub,derivative_mul,ufG,mul_zero,add_zero,
   <-pd,sub_self]
 have BLa:hasseDeriv 2 J=0:=by
  simp only[J,map_sub,unR,ufG,uku,mul_zero,add_zero,
   <-A9Z,sub_self]
 obtain ⟨A,hA⟩:=Kj J jd BLa
 exact ⟨A,B,by exact sub_eq_iff_eq_add.mp hA⟩
theorem Mr6 {D:Mt} (S:Ra D)
  (κ:K[X]) (kd:κ.natDegree<=0) (mh:hasseDeriv 2 LY=κ*LY.derivative)
  (gate:op (D.gj 2) κ (LY*(D.gj 1*S.R^2+D.gj 0*(S.p.comp (X^2))^2))=0):
  ∃ R T:E,(D.f1.map KT).eval (iV S)/KT (D.gj 2)=
   (KT LY)^3*R^4+(KT LY)^4*T^4:=by
 let a:=D.gj 2
 let b:=D.gj 1
 let c:=D.gj 0
 let δ:=S.p.comp (X^2)
 let M:=LY
 let H:=δ^4*c+δ^2*S.R^2*b+S.R^4*a
 have hg:op a κ (M*H)=0:=by
  have e:M*H=δ^2*(M*(b*S.R^2+c*δ^2))+S.R^4*(a*M):=by
   dsimp only[H]
   ring
  rw[e,op_add,ukk _ _ _ _ (uc9 _) (by
   rw[ulk,show δ.derivative=0 from uif _,zero_pow (by decide)]),
   ukk _ _ _ _ (ufG _) (uku _),Cyi _ _ _ mh]
  change op a κ (M*(b*S.R^2+c*δ^2))=0 at gate
  rw[gate,mul_zero,mul_zero,add_zero]
 obtain ⟨md,μn,_⟩:=ue4
 obtain ⟨A,B,parts⟩:=Jqk (a^3*(M*H)) M κ _ μn md
  (derivative_of_natDegree_zero (Nat.eq_zero_of_le_zero kd)) mh (by rw[L5,hg,mul_zero])
 have nz (p:K[X]) (hp:p≠0):KT p≠0:=
  fun h=>hp ((IsFractionRing.injective K[X] E) (h.trans (map_zero KT).symm))
 have an:KT a≠0:=nz _ D.ucc
 have dn:KT δ≠0:=nz _ (fun h=>S.hp ((uhb _).mp h))
 have mn:KT M≠0:=nz _ (fun h=>μn (C_eq_zero.mp (by
  change LY=0 at h
  rw[<-md,h,derivative_zero])))
 refine ⟨KT A/(KT a*KT M*KT δ),
  KT B/(KT a*KT M*KT δ),?_⟩
 have e:=congrArg KT parts
 simp only[map_mul,map_pow,map_add] at e
 rw[(unF S).1]
 simp only[Uu,eval_add,eval_mul,eval_C,eval_pow,eval_X]
 change (KT a*(KT S.R/KT δ)^4+
   KT b*(KT S.R/KT δ)^2+KT c)/KT a=_
 calc
  _=(KT a^3*(KT M*KT H))/
    (KT a^4*KT M*KT δ^4):=by
   simp only[H,map_add,map_mul,map_pow]
   field_simp
   ring
  _=_:=by
   rw[e]
   field_simp
   dsimp only[M]
   ring
private theorem LP {D:Mt} (S:Ra D):
  (ueL S).card=S.n2U+S.n3U:=by
 classical
 let s:=(Finset.univ:Finset BinaryIRSProfile.Index).filter fun i=>D.k i=2/\S.BLZ i
 let t:=(Finset.univ:Finset BinaryIRSProfile.Index).filter fun i=>3<=D.k i/\S.BLZ i
 have dis:Disjoint s t:=by
  apply Finset.disjoint_left.mpr
  intro i hs ht
  have a:=((Finset.mem_filter.mp hs).2).1
  have b:=((Finset.mem_filter.mp ht).2).1
  omega
 have e:ueL S=s ∪ t:=by
  ext i
  simp only[ueL,DzL,Finset.mem_union,s,t,Finset.mem_filter,
   Finset.mem_univ,true_and]
  constructor
  .rintro ⟨hu,hi⟩
   by_cases AM1:D.k i=2
   .exact Or.inl ⟨AM1,hu⟩
   .exact Or.inr ⟨by omega,hu⟩
  .rintro (⟨hi,hu⟩ | ⟨hi,hu⟩)<;>exact ⟨hu,by omega⟩
 rw[e,Finset.card_union_of_disjoint dis]
 have Imq:s.card=S.n2U:=by
  unfold n2U
  apply congrArg Finset.card
  ext i
  simp only[s,Finset.mem_filter]
 have Im0:t.card=S.n3U:=by
  unfold n3U
  apply congrArg Finset.card
  ext i
  simp only[t,Finset.mem_filter]
 rw[Imq,Im0]
theorem SSd {D:Mt} (S:Ra D)
  (gate:7*D.Mg+2097152+8<8*(D.n2+2*D.n3)+3*D.n3+23*wY):
  2*(D.gj 2).natDegree+
   (LY*(D.gj 1*S.R^2+D.gj 0*(S.p.comp (X^2))^2)).natDegree<4*(ueL S).card+3*D.n3:=by
 classical
 let δ:=S.p.comp (X^2)
 let e:=max δ.natDegree (S.R.natDegree-wY)
 have lo:=D.ARc
 have pd:=S.JsQ
 have rd:=Ms5 S
 have Ln:δ.natDegree+S.Q2.natDegree<=2*D.Mg-6*wY:=by
  simpa only [δ,ujX] using pd
 have L8:(S.R.natDegree-wY)+S.Q2.natDegree<=2*D.Mg-6*wY+1:=by
  omega
 have eb:e+S.Q2.natDegree<=2*D.Mg-6*wY+1:=by
  change max δ.natDegree (S.R.natDegree-wY)+S.Q2.natDegree<=_
  rw[<-max_add_add_right]
  exact max_le (Ln.trans (Nat.le_succ _)) L8
 have eq:=S.H9y
 have qlo:4*(D.n2+2*D.n3)<=S.Q2.natDegree+2*(ueL S).card:=by
  rw[LP S]
  omega
 have a:=D.uh3 2
 have b:=D.uh3 1
 have c:=D.uh3 0
 norm_num at a b c
 have dR:S.R.natDegree<=wY+e:=by
  have h:S.R.natDegree-wY<=e:=le_max_right _ _
  omega
 have Lq:δ.natDegree<=e:=le_max_left _ _
 have Ctu:(D.gj 1*S.R^2).natDegree<=D.Mg+1-wY+2*e:=by
  exact natDegree_mul_le.trans (by rw[natDegree_pow];omega)
 have D86:(D.gj 0*δ^2).natDegree<=D.Mg+1-wY+2*e:=by
  exact natDegree_mul_le.trans (by rw[natDegree_pow];omega)
 have dH:(LY*(D.gj 1*S.R^2+D.gj 0*δ^2)).natDegree<=2097152+(D.Mg+1-wY+2*e):=by
  refine natDegree_mul_le.trans ?_
  rw[udu]
  exact Nat.add_le_add_left ((natDegree_add_le _ _).trans (max_le Ctu D86)) _
 change 2*(D.gj 2).natDegree+(LY*(D.gj 1*S.R^2+D.gj 0*δ^2)).natDegree<_
 omega
end
section
def uwT (D:Mt):Prop:=
 294264*1000000<=1000000*((D.Mg:ℤ)-5242874)+2378381*(D.n0:ℤ)+1189100*(D.n1:ℤ)-
   1098466*(D.n3:ℤ)-78933*((uby.Px (D.gj 2)).natDegree:ℤ)
def u1W {D:Mt} (S:Ra D):Prop:=
 ∃ κ:K[X],κ.natDegree<=0/\hasseDeriv 2 LY=κ*LY.derivative/\
  op (D.gj 2) κ (LY*(D.gj 1*S.R^2+D.gj 0*(S.p.comp (X^2))^2))=0
def u9a (D:Mt):Prop:=
 C (LY.coeff 1)*(D.gj 2*D.gj 1)=LY*(D.gj 2*D.gj 1).derivative
def utS (D:Mt):Prop:=
 ∀ S:Ra D,u1W S\/(S.P0≠0/\¬ u9a D/\D.gj 1≠0/\¬ u1W S)
theorem SF3 {D:Mt} (S:Ra D)
  (gate:utS D) (A3R:S.P0=0\/u9a D):
  u1W S:=by
 rcases gate S with h|⟨pn,ns,_⟩
 .exact h
 .exact False.elim (A3R.elim pn ns)
theorem Jpk {D:Mt} (S:Ra D)
  (gate:utS D) (A3R:S.P0=0\/u9a D):
  ∃ R T:E,(D.f1.map KT).eval (iV S)/KT (D.gj 2)=
   (KT LY)^3*R^4+(KT LY)^4*T^4:=by
 obtain ⟨κ,kd,mh,kill⟩:=SF3 S gate A3R
 exact Mr6 S κ kd mh kill
end
end ProximityPrize.SubmissionBinaryLower.ubQ
namespace ProximityPrize.SubmissionBinaryLower.ubQ
section
open Polynomial udk
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
private theorem LR {F:Type*} [Field F] [CharP F 2]
  (a b c p q M v R T d γ:F[X])
  (pd:p^2=(a*c).derivative) (qd:q^2=(a*b).derivative) (md:M.derivative=γ^4)
  (clear:a*v^4+b*v^2*d^2+c*d^4=a*M^3*R^4+a*M^4*T^4):
  q*v*d+p*d^2=a*M*(γ*R)^2:=by
 have e:=congrArg (fun U:F[X]=>(a*U).derivative) clear
 have lhs:a*(a*v^4+b*v^2*d^2+c*d^4)=(a*v^2)^2+(a*b)*(v*d)^2+(a*c)*d^4:=by ring
 have rhs:a*(a*M^3*R^4+a*M^4*T^4)=(a^2*(M^2*M))*R^4+(a*M^2*T^2)^2:=by ring
 change (a*(a*v^4+b*v^2*d^2+c*d^4)).derivative=
  (a*(a*M^3*R^4+a*M^4*T^4)).derivative at e
 rw[lhs,rhs] at e
 simp only[derivative_add,derivative_mul (f:=a*b),derivative_mul (f:=a*c),
  derivative_mul (f:=a^2*(M^2*M)),derivative_mul (f:=a^2),derivative_mul (f:=M^2),
  uc9,ufG,zero_mul,mul_zero,zero_add,add_zero,
  md,<-pd,<-qd] at e
 have sq:(q*v*d+p*d^2)^2=(a*M*(γ*R)^2)^2:=by
  rw[add_pow_char _ _ 2]
  linear_combination e
 exact (sq_eq_sq_iff_eq_or_eq_neg.mp sq).elim id (fun h=>h.trans (CharTwo.neg_eq _))
open ubY ubY.Mt ucB ucP
open ueD ubl ucn
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
local notation (priority := high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
theorem u0r {D:Mt} (S:Ra D)
  (p q:K[X]) (pd:p^2=(D.gj 2*D.gj 0).derivative) (qd:q^2=(D.gj 2*D.gj 1).derivative)
  (R T:E) (normal:(D.f1.map KT).eval (iV S)/KT (D.gj 2)=
   (KT LY)^3*R^4+(KT LY)^4*T^4):
  ∃ γ:K,γ^4=LY.coeff 1/\
   KT q*iV S+KT p=
    KT LY*KT (D.gj 2)*(KT (C γ)*R)^2:=by
 let a:=D.gj 2
 let b:=D.gj 1
 let c:=D.gj 0
 let δ:=S.p.comp (X^2)
 obtain ⟨Nr,Dr,drn,hr⟩:=IsFractionRing.div_surjective K[X] R
 obtain ⟨Nt,Dt,dtn,ht⟩:=IsFractionRing.div_surjective K[X] T
 let d:=δ*Dr*Dt
 let v:=S.R*Dr*Dt
 let r:=Nr*δ*Dt
 let t:=Nt*δ*Dr
 have nz (f:K[X]) (fn:f≠0):KT f≠0:=
  fun h=>fn ((IsFractionRing.injective K[X] E) (by simpa using h))
 have F1a:δ≠0:=fun h=>S.hp ((uhb _).mp h)
 have F1Y:=nonZeroDivisors.ne_zero drn
 have F1Z:=nonZeroDivisors.ne_zero dtn
 have dn:d≠0:=mul_ne_zero (mul_ne_zero F1a F1Y) F1Z
 have dn':=nz d dn
 have S8M:=nz δ F1a
 have PfW:=nz Dr F1Y
 have PfX:=nz Dt F1Z
 have an':=nz a D.ucc
 have hv:iV S=KT v/KT d:=by
  change KT S.R/KT δ=_
  simp only[d,v,map_mul]
  field_simp
 have hR:R=KT r/KT d:=by
  rw[<-hr]
  simp only[d,r,map_mul]
  field_simp
 have hT:T=KT t/KT d:=by
  rw[<-ht]
  simp only[d,t,map_mul]
  field_simp
 have HXL:a*v^4+b*v^2*d^2+c*d^4=a*LY^3*r^4+a*LY^4*t^4:=by
  apply IsFractionRing.injective K[X] E
  simp only[map_add,map_mul,map_pow]
  rw[(unF S).1,hv,hR,hT] at normal
  simp only[Uu,eval_add,eval_mul,eval_pow,eval_X,eval_C] at normal
  change (KT a*(KT v/KT d)^4+KT b*(KT v/KT d)^2+
   KT c)/KT a=_ at normal
  field_simp at normal
  linear_combination normal
 let γ:=(Dzn K).symm ((Dzn K).symm (LY.coeff 1))
 have gamma:γ^4=LY.coeff 1:=by
  rw[show (4:ℕ)=2*2 by decide,pow_mul]
  dsimp only[γ]
  rw[G2c,G2c]
 have md:LY.derivative=(C γ)^4:=by
  rw[ue4.1,<-map_pow,gamma]
 have e:=LR a b c p q LY v r t d (C γ) pd qd md HXL
 have e':=congrArg KT e
 simp only[map_add,map_mul,map_pow] at e'
 refine ⟨γ,gamma,?_⟩
 rw[hv,hR]
 field_simp
 linear_combination e'
theorem SSH {D:Mt} (S:Ra D)
  (p0:S.P0=0) (gate:utS D)
  (p q r:K[X]) (pd:p^2=(D.gj 2*D.gj 0).derivative)
  (qd:q^2=(D.gj 2*D.gj 1).derivative) (rd:r^2=(D.gj 1*D.gj 0).derivative):
  ∃ T AUp:E,T≠0/\AUp≠0/\AUp=KT (D.gj 2)*T^2/\
   (KT p)^2+KT q*KT r=(KT LY)^2*AUp^2:=by
 obtain ⟨R,T,normal⟩:=Jpk S gate (Or.inl p0)
 obtain ⟨γ,_,form⟩:=u0r S p q pd qd R T normal
 let δ:=S.p.comp (X^2)
 let U:=KT (C γ)*R
 let AUp:=KT (D.gj 2)*U^2
 have nz (f:K[X]) (hn:f≠0):KT f≠0:=
  fun z=>hn ((IsFractionRing.injective K[X] E) (by simpa using z))
 have dn:=nz δ (fun z=>S.hp ((uhb _).mp z))
 have Mn:KT LY≠0:=nz _ (fun h=>by
  have d:=(ue4.1)
  have hc:=ue4.2.1
  rw[h,derivative_zero,coeff_zero,C_0] at d
  exact hc (by rw[h,coeff_zero]))
 have pp:(KT p)^2=KT (D.gj 2*D.gj 0).derivative:=by rw[<-map_pow,pd]
 have qq:(KT q)^2=KT (D.gj 2*D.gj 1).derivative:=by rw[<-map_pow,qd]
 have rr:(KT r)^2=KT (D.gj 1*D.gj 0).derivative:=by rw[<-map_pow,rd]
 have BIi:KT r=KT q*(iV S)^2:=by
  let s:=(KT r+KT q*(iV S)^2)/(KT LY)^2
  have e:=ICY S (KT q) (KT r) (KT LY) s Mn qq rr rfl
  rw[p0,zero_comp,map_zero] at e
  have zs:=sq_eq_zero_iff.mp ((mul_eq_zero.mp e).resolve_left (mul_ne_zero (pow_ne_zero 3 dn)
   (pow_ne_zero 4 Mn)))
  have h:KT r+KT q*(iV S)^2=0:=
   (div_eq_zero_iff.mp zs).resolve_right (pow_ne_zero 2 Mn)
  exact (eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _)
 have det:(KT p)^2+KT q*KT r=(KT LY)^2*AUp^2:=by
  have K8:KT q*iV S+KT p=KT LY*AUp:=by
   dsimp only[AUp,U]
   rw[<-mul_assoc]
   exact form
  calc
   _=(KT q*iV S+KT p)^2:=by rw[BIi,add_pow_char _ _ 2,mul_pow];ring
   _=_:=by rw[K8,mul_pow]
 have k4:=u4q S (KT p) (KT q) (KT r) (KT LY) (AUp^2)
  pp qq rr det.symm
 have qn:=nz (S.Q2.comp (X^2)) (fun z=>S.ut9 ((uhb _).mp z))
 have kn:AUp≠0:=by
  intro h
  simp only[h,zero_pow (by decide:2≠0),mul_zero] at k4
  exact mul_ne_zero (pow_ne_zero 2 dn) qn k4.symm
 have Un:U≠0:=fun h=>kn (by simp[AUp,h])
 exact ⟨U,AUp,Un,kn,rfl,det⟩
end
section
set_option maxHeartbeats 1700000
variable {F:Type*} [Field F] [CharP F 2]
theorem SfH (a b c p q r v M f O R T lam:F)
  (an:a≠0) (K2:M≠0) (prod:a*b=M*f) (qSq:q^2=lam*f+M*O^2)
  (BIi:r=q*v^2) (wr:a*r^2+b*p^2+c*q^2=0)
  (norm:(q*v+p)^2=lam*M^2*a^2*R^4)
  (form:(a*v^4+b*v^2+c)/a=M^3*R^4+M^4*T^4):T^4*q^2=R^4*O^2:=by
 let hv:=a*v^4+b*v^2+c
 have hq:hv*q^2=b*(q*v+p)^2:=by
  rw[BIi,mul_pow,<-pow_mul] at wr
  unfold hv
  rw[add_pow_char _ _ 2,mul_pow]
  linear_combination wr-CharTwo.two_eq_zero (R:=F)*b*p^2
 have h:hv=(M^3*R^4+M^4*T^4)*a:=(div_eq_iff an).mp form
 have hp:b*(lam*M^2*a^2*R^4)=a*lam*f*M^3*R^4:=by
  linear_combination (lam*M^2*a*R^4)*prod
 rw[norm,hp,h] at hq
 have k:a*M^4*(T^4*q^2-R^4*O^2)=0:=by
  linear_combination hq-a*M^3*R^4*qSq-CharTwo.two_eq_zero (R:=F)*a*M^4*R^4*O^2
 exact sub_eq_zero.mp ((mul_eq_zero.mp k).resolve_left (mul_ne_zero an (pow_ne_zero 4 K2)))
theorem RjQ (a b c q v M Mn O d e R T:F)
  (an:a≠0) (qn:q≠0) (dn:d≠0) (en:e≠0) (on:O≠0)
  (qT:T^4*q^2=R^4*O^2) (ratio:q/O=(d/e)^4)
  (form:(a*v^4+b*v^2+c)/a=M^3*R^4+M^4*T^4)
  (source:Mn=M*e^8+d^8):
  T=R*e^2/d^2/\c=a*v^4+b*v^2+a*M^3*Mn*R^4/d^8:=by
 let hv:=a*v^4+b*v^2+c
 have h:hv=(M^3*R^4+M^4*T^4)*a:=(div_eq_iff an).mp form
 have qE:q*e^4=O*d^4:=by
  rw[div_pow] at ratio
  field_simp at ratio
  linear_combination ratio
 have Lo:q^2*e^8=O^2*d^8:=by
  have e:=congrArg (fun z:F=>z^2) qE
  simpa only [mul_pow,<-pow_mul] using e
 have t4:(T*d^2)^4=(R*e^2)^4:=by
  apply mul_right_cancel₀ (pow_ne_zero 2 qn)
  linear_combination d^8*qT-R^4*Lo
 have inj2 {u z:F} (eq:u^2=z^2):u=z:=
  (sq_eq_sq_iff_eq_or_eq_neg.mp eq).elim id (fun h=>h.trans (CharTwo.neg_eq _))
 have te:T=R*e^2/d^2:=by
  apply (eq_div_iff (pow_ne_zero 2 dn)).mpr
  rw[show (4:ℕ)=2*2 by decide,pow_mul,pow_mul] at t4
  exact inj2 (inj2 t4)
 refine ⟨te,?_⟩
 have h':hv=a*M^3*Mn*R^4/d^8:=by
  rw[h,te,source]
  field_simp
  ring
 dsimp only[hv] at h'
 linear_combination h' -CharTwo.two_eq_zero (R:=F)*(a*v^4+b*v^2)
end
end ProximityPrize.SubmissionBinaryLower.ubQ
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ
section
open Polynomial ubY ubY.Mt ucP uef
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
local notation "K" => BinaryIRSProfile.Field
local notation (priority := high) "X" => Polynomial.X
variable {L:Type*} [Field L]
end
section
open Polynomial ubY ubY.Mt ucP
open udk ucB ueD ujA
open ubl ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxRecDepth 5000
set_option maxHeartbeats 1700000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation (priority := high) "X" => Polynomial.X
theorem GAI {D:Mt} (S:Ra D)
  (zero:S.P0=0) (q r M:E) (Mn:M≠0)
  (q2:q^2=KT (D.gj 2*D.gj 1).derivative)
  (r2:r^2=KT (D.gj 1*D.gj 0).derivative):r=q*(iV S)^2:=by
 let δ:=S.p.comp (X^2)
 have dn:KT δ≠0:=by
  intro H
  have d:δ=0:=(IsFractionRing.injective K[X] E) (by simpa using H)
  exact S.hp ((uhb _).mp d)
 have e:=ICY S q r M ((r+q*(iV S)^2)/M^2) Mn q2 r2 rfl
 rw[zero,zero_comp,map_zero] at e
 have L9:=sq_eq_zero_iff.mp ((mul_eq_zero.mp e).resolve_left
  (mul_ne_zero (pow_ne_zero 3 dn) (pow_ne_zero 4 Mn)))
 have h:=(div_eq_zero_iff.mp L9).resolve_right (pow_ne_zero 2 Mn)
 exact (eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _)
theorem urZ {D:Mt} (p q r AKn:K[X])
  (p2:p^2=(D.gj 2*D.gj 0).derivative) (q2:q^2=(D.gj 2*D.gj 1).derivative)
  (r2:r^2=(D.gj 1*D.gj 0).derivative):
  let h:=D.f1.eval AKn
  (p+q*AKn)^2=(D.gj 2*h).derivative/\(r+q*AKn^2)^2=(D.gj 1*h).derivative:=by
 dsimp only
 let a:=D.gj 2
 let b:=D.gj 1
 let c:=D.gj 0
 have form:D.f1.eval AKn=a*AKn^4+b*AKn^2+c:=by
  rw[D.umE,Fin.sum_univ_three]
  simp[eval_add,eval_mul,eval_C,eval_pow,eval_X,a,b,c]
  ring
 change p^2=(a*c).derivative at p2
 change q^2=(a*b).derivative at q2
 change r^2=(b*c).derivative at r2
 constructor
 .rw[form,add_pow_char _ _ 2,mul_pow,p2,q2]
  have e:a*(a*AKn^4+b*AKn^2+c)=(a*AKn^2)^2+(a*b)*AKn^2+a*c:=by ring
  rw[e,derivative_add,derivative_add,uc9,derivative_mul (f:=a*b),
   uc9,mul_zero,add_zero,zero_add]
  ring
 .rw[form,add_pow_char _ _ 2,mul_pow,r2,q2]
  have e:b*(a*AKn^4+b*AKn^2+c)=(a*b)*AKn^4+(b*AKn)^2+b*c:=by ring
  rw[e,derivative_add,derivative_add,uc9,derivative_mul (f:=a*b),
   ufG,mul_zero,add_zero,add_zero,<-pow_mul AKn]
  ring
theorem Jpn {D:Mt} (S:Ra D)
  (i:I) (small:D.k i<=4) (p q r AKn:K[X]) (flat:AKn.derivative=0)
  (lift:(X-C (BinaryIRSProfile.domain i))^8∣AKn-C (D.y i))
  (un:S.R+(S.p.comp (X^2))*AKn≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative) (q2:q^2=(D.gj 2*D.gj 1).derivative)
  (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (pn:p+q*AKn≠0) (rn:r+q*AKn^2≠0):
  let x:=BinaryIRSProfile.domain i
  let LL:=(p+q*AKn).rootMultiplicity x
  let BSt:=(r+q*AKn^2).rootMultiplicity x
  let K9:=ord x (iV S+KT AKn)
  let a:=((D.gj 2).rootMultiplicity x:ℤ)
  let b:=((D.gj 1).rootMultiplicity x:ℤ)
  let c:=((D.f1.eval AKn).rootMultiplicity x:ℤ)
  let k:=(D.k i:ℤ)
  min (a+2*k) (c+max 0 (2*k-4))<=2*(LL:ℤ)+K9/\
   min (b+2*k) (c+max 0 (2*k-2))<=2*(BSt:ℤ)+K9:=by
 dsimp only
 let x:=BinaryIRSProfile.domain i
 let δ:=S.p.comp (X^2)
 let U:=S.R+δ*AKn
 have dn:δ≠0:=fun z=>S.hp ((uhb _).mp z)
 have dmap:KT δ≠0:=fun z=>dn ((IsFractionRing.injective K[X] E) (by simpa using z))
 have V:iV S+KT AKn=KT U/KT δ:=by
  change KT S.R/KT δ+KT AKn=_
  simp only[U,map_add,map_mul]
  field_simp
 obtain ⟨hc,hb,ha⟩:=u0q S i small AKn flat lift
 obtain ⟨pSq,rSq⟩:=urZ p q r AKn p2 q2 r2
 have LC:=uw6 x (D.gj 2) (D.f1.eval AKn) U δ (p+q*AKn)
  (2*D.k i-4) (2*D.k i) un dn pn pSq ha hc
 have LI:=uw6 x (D.gj 1) (D.f1.eval AKn) U δ (r+q*AKn^2)
  (2*D.k i-2) (2*D.k i) un dn rn rSq hb hc
 rw[V]
 dsimp only[x,KT] at LC LI ⊢
 constructor<;>omega
end
end ProximityPrize.SubmissionBinaryLower.ubQ
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubY ubY.Mt ucB
open ucP ueD ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxRecDepth 5200
set_option maxHeartbeats 2000000
local notation (priority := high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
theorem MsJ {D:Mt} (S:Ra D) (p0:S.P0=0)
  (gate:utS D)
  (p q r:K[X])
  (pd:p^2=(D.gj 2*D.gj 0).derivative) (qd:q^2=(D.gj 2*D.gj 1).derivative)
  (rd:r^2=(D.gj 1*D.gj 0).derivative):
  ∃ R T AUp:E,R≠0/\AUp≠0/\
   (KT p)^2+KT q*KT r=(KT LY)^2*AUp^2/\
   (∃ gamma:K,gamma^4=LY.coeff 1/\AUp=KT (D.gj 2)*(KT (C gamma)*R)^2)/\
   (KT (D.gj 2)*(iV S)^4+KT (D.gj 1)*(iV S)^2+KT (D.gj 0))/
    KT (D.gj 2)=(KT LY)^3*R^4+(KT LY)^4*T^4/\
   T^4*(KT q)^2=R^4*(ABB (udN D))^2:=by
 let a:=KT (D.gj 2)
 let b:=KT (D.gj 1)
 let c:=KT (D.gj 0)
 let M:=KT LY
 let f:=udN D
 let O:=ABB f
 let v:=iV S
 let lam:=KT (C (LY.coeff 1))
 have nz (P:K[X]) (Pn:P≠0):KT P≠0:=
  fun z=>Pn ((IsFractionRing.injective K[X] E) (by simpa using z))
 have an:a≠0:=nz _ D.ucc
 have K2:M≠0:=nz _ (fun z=>by
  have h:=udu
  rw[z,natDegree_zero] at h
  omega)
 obtain ⟨R,T,form⟩:=Jpk S gate (Or.inl p0)
 obtain ⟨gamma,Civ,line⟩:=u0r S p q pd qd R T form
 let AUp:=a*(KT (C gamma)*R)^2
 have DQZ:KT q*v+KT p=M*AUp:=by
  dsimp only[M,AUp,a,v]
  rw[<-mul_assoc]
  exact line
 have Qd:(KT q)^2=KT (D.gj 2*D.gj 1).derivative:=by rw[<-map_pow,qd]
 have Pd:(KT p)^2=KT (D.gj 2*D.gj 0).derivative:=by rw[<-map_pow,pd]
 have Rd:(KT r)^2=KT (D.gj 1*D.gj 0).derivative:=by rw[<-map_pow,rd]
 have BIi:KT r=KT q*v^2:=GAI S p0 (KT q) (KT r) M K2 Qd Rd
 have det:(KT p)^2+KT q*KT r=M^2*AUp^2:=by
  calc
   _=(KT q*v+KT p)^2:=by rw[BIi,add_pow_char _ _ 2];ring
   _=_:=by rw[DQZ,mul_pow]
 have kn:AUp≠0:=by
  have h:=u4q S (KT p) (KT q) (KT r) M (AUp^2) Pd Qd Rd det.symm
  have dd:KT (S.p.comp (X^2))≠0:=nz _ (fun z=>S.hp ((uhb _).mp z))
  have CZ0:KT (S.Q2.comp (X^2))≠0:=nz _ (fun z=>S.ut9 ((uhb _).mp z))
  intro z
  simp only[z,zero_pow (by decide:2≠0),mul_zero] at h
  exact mul_ne_zero (pow_ne_zero 2 dd) CZ0 h.symm
 have Rn:R≠0:=fun h=>kn (by simp[AUp,h])
 have K3:a*b=M*f:=by
  have mn:KT LY≠0:=K2
  unfold a b M f udN
  rw[map_mul]
  field_simp[mn]
 have EaY:(KT q)^2=lam*f+M*O^2:=by
  rw[Qd,<-ufU,map_mul]
  change Ou (a*b)=_
  rw[K3,ugO,ufU]
  unfold M lam
  rw[ue4.1]
  rfl
 have wr:a*(KT r)^2+b*(KT p)^2+c*(KT q)^2=0:=by
  simpa only [a,b,c,map_add,map_mul,map_pow,map_zero] using congrArg KT
   (IDB (D.gj 2) (D.gj 1) (D.gj 0) p q r pd qd rd)
 have norm:(KT q*v+KT p)^2=lam*M^2*a^2*R^4:=by
  have g:(KT (C gamma))^4=lam:=by rw[<-map_pow,<-map_pow,Civ]
  calc
   _=M^2*a^2*(KT (C gamma))^4*R^4:=by rw[DQZ];unfold AUp;ring
   _=_:=by rw[g];ring
 have K8:(a*v^4+b*v^2+c)/a=M^3*R^4+M^4*T^4:=by
  rw[(unF S).1] at form
  simpa only [Uu,eval_add,eval_mul,eval_X,eval_C,eval_pow] using form
 exact ⟨R,T,AUp,Rn,kn,det,⟨gamma,Civ,rfl⟩,K8,
  SfH a b c (KT p) (KT q) (KT r) v M f O R T lam
   an K2 K3 EaY BIi wr norm K8⟩
theorem SSK {D:Mt} (S:Ra D) (p0:S.P0=0)
  (gate:utS D)
  (p q r d e Mn:K[X]) (qn:q≠0) (dn:d≠0) (en:e≠0)
  (pd:p^2=(D.gj 2*D.gj 0).derivative) (qd:q^2=(D.gj 2*D.gj 1).derivative)
  (rd:r^2=(D.gj 1*D.gj 0).derivative) (source:Mn=LY*e^8+d^8)
  (L6:ABB (udN D)≠0)
  (ratio:KT q/ABB (udN D)=(KT d/KT e)^4):
  ∃ R T AUp:E,R≠0/\AUp≠0/\T=R*(KT e)^2/(KT d)^2/\
   (KT p)^2+KT q*KT r=(KT LY)^2*AUp^2/\
   (∃ gamma:K,gamma^4=LY.coeff 1/\AUp=KT (D.gj 2)*(KT (C gamma)*R)^2)/\
   KT (D.gj 0)=KT (D.gj 2)*(iV S)^4+KT (D.gj 1)*(iV S)^2+
    KT (D.gj 2)*(KT LY)^3*KT Mn*R^4/(KT d)^8:=by
 have nz (P:K[X]) (Pn:P≠0):KT P≠0:=
  fun z=>Pn ((IsFractionRing.injective K[X] E) (by simpa using z))
 obtain ⟨R,T,AUp,Rn,kn,det,shape,form,ADp⟩:=MsJ S p0 gate p q r pd qd rd
 have src:KT Mn=KT LY*(KT e)^8+(KT d)^8:=by
  simpa only [map_add,map_mul,map_pow] using congrArg KT source
 obtain ⟨Tf,constant⟩:=RjQ (KT (D.gj 2)) (KT (D.gj 1))
  (KT (D.gj 0)) (KT q) (iV S) (KT LY) (KT Mn)
  (ABB (udN D)) (KT d) (KT e) R T
  (nz _ D.ucc) (nz _ qn) (nz _ dn) (nz _ en) L6 ADp ratio form src
 exact ⟨R,T,AUp,Rn,kn,Tf,det,shape,constant⟩
structure A0x {D:Mt} (S:Ra D) (p q r:K[X]) where
 FpF:ABB (udN D)≠0
 Dzt:E
 TGQ:Dzt^2=KT q/ABB (udN D)
 TF7:Ou Dzt=0
 d:K[X]
 e:K[X]
 source:K[X]
 By2:d≠0
 Csv:e≠0
 coprime:IsCoprime d e
 TF8:Dzt=(KT d/KT e)^2
 DD1:source=LY*e^8+d^8
 EpV:source.derivative=C (LY.coeff 1)*e^8
 LEI:Squarefree source
 GUU:d.natDegree=262144+e.natDegree
 FkQ:8*e.natDegree+1<=source.natDegree
 FkG:KT q=(ABB (udN D)/(KT e)^4)*(KT d)^4
 GRR:KT (C (LY.coeff 1))*udN D=
  (ABB (udN D)/(KT e)^4)^2*KT source
 IZa:(q.natDegree:ℤ)=1048576+
  Mb (ABB (udN D)/(KT e)^4)+4*e.natDegree
 R:E
 T:E
 AUp:E
 A3X:R≠0
 B40:AUp≠0
 TGh:T=R*(KT e)^2/(KT d)^2
 oA:(KT p)^2+KT q*KT r=(KT LY)^2*AUp^2
 FEN:∃ gamma:K,gamma^4=LY.coeff 1/\AUp=KT (D.gj 2)*(KT (C gamma)*R)^2
 BIi:KT r=KT q*(iV S)^2
 FkS:KT (D.gj 0)=KT (D.gj 2)*(iV S)^4+KT (D.gj 1)*(iV S)^2+
  KT (D.gj 2)*(KT LY)^3*KT source*R^4/(KT d)^8
theorem A0x.degree_rootK {D:Mt} {S:Ra D} {p q r:K[X]}
  (data:A0x S p q r):
  Mb data.AUp=((D.gj 2).natDegree:ℤ)+2*Mb data.R:=by
 obtain ⟨gamma,gc,shape⟩:=data.FEN
 have gn:gamma≠0:=fun h=>ue4.2.1 (by rw[<-gc,h,zero_pow (by decide)])
 have nz (P:K[X]) (hn:P≠0):KT P≠0:=
  fun z=>hn ((IsFractionRing.injective K[X] E) (by simpa using z))
 have g:=nz _ (C_ne_zero.mpr gn)
 rw[shape,uc8 (nz _ D.ucc) (pow_ne_zero 2 (mul_ne_zero g data.A3X)),
  udA (mul_ne_zero g data.A3X),uc8 g data.A3X,
  AAJ,AAJ,natDegree_C,Nat.cast_zero,zero_add,Nat.cast_ofNat]
theorem A0x.degree_coefficient_source {D:Mt} {S:Ra D} {p q r:K[X]}
  (data:A0x S p q r) (bn:D.gj 1≠0):
  ((D.gj 2).natDegree:ℤ)+(D.gj 1).natDegree-2097152=
   2*Mb (ABB (udN D)/(KT data.e)^4)+data.source.natDegree:=by
 let f₁:=ABB (udN D)/(KT data.e)^4
 have nz (P:K[X]) (hn:P≠0):KT P≠0:=
  fun z=>hn ((IsFractionRing.injective K[X] E) (by simpa using z))
 have Mn:KT LY≠0:=nz _ (fun h=>by have n:=udu;rw[h,natDegree_zero] at n;omega)
 have ln:LY.coeff 1≠0:=ue4.2.1
 have sn:data.source≠0:=by
  intro z
  have d:=data.EpV
  rw[z,derivative_zero] at d
  exact mul_ne_zero (C_ne_zero.mpr ln) (pow_ne_zero 8 data.Csv) d.symm
 have ab:=mul_ne_zero D.ucc bn
 have fn:udN D≠0:=div_ne_zero (nz _ ab) Mn
 have DQN:f₁≠0:=div_ne_zero data.FpF (pow_ne_zero 4 (nz _ data.Csv))
 have e:=congrArg Mb data.GRR
 change Mb (KT (C (LY.coeff 1))*udN D)=
  Mb (f₁^2*KT data.source) at e
 rw[uc8 (nz _ (C_ne_zero.mpr ln)) fn,uc8 (pow_ne_zero 2 DQN) (nz _ sn),
  udA DQN,AAJ,AAJ,natDegree_C,Nat.cast_zero,zero_add] at e
 unfold udN at e
 rw[ufz (nz _ ab) Mn,AAJ,AAJ,natDegree_mul D.ucc bn,
  udu] at e
 change _=2*Mb f₁+data.source.natDegree
 norm_num only [Nat.cast_add,Nat.cast_ofNat] at e
 exact e
theorem SS2 {D:Mt} (S:Ra D) {p q r:K[X]}
  (AUp:E) (kn:AUp≠0)
  (det:(KT p)^2+KT q*KT r=(KT LY)^2*AUp^2)
  (p2:p^2=(D.gj 2*D.gj 0).derivative) (q2:q^2=(D.gj 2*D.gj 1).derivative)
  (r2:r^2=(D.gj 1*D.gj 0).derivative):
  2*Mb AUp+2*2097152=((S.p.comp (X^2)).natDegree:ℤ)+S.Q2.natDegree:=by
 have nz (P:K[X]) (hn:P≠0):KT P≠0:=
  fun z=>hn ((IsFractionRing.injective K[X] E) (by simpa using z))
 have Mn:KT LY≠0:=nz _ (fun h=>by have n:=udu;rw[h,natDegree_zero] at n;omega)
 have dn:KT (S.p.comp (X^2))≠0:=nz _ (fun z=>S.hp ((uhb _).mp z))
 have qn:KT (S.Q2.comp (X^2))≠0:=nz _ (fun z=>S.ut9 ((uhb _).mp z))
 have k:=u4q S (KT p) (KT q) (KT r) (KT LY) (AUp^2)
  (by rw[<-map_pow,p2]) (by rw[<-map_pow,q2]) (by rw[<-map_pow,r2]) det.symm
 have d:=congrArg Mb k
 rw[uc8 (pow_ne_zero 4 Mn) (pow_ne_zero 2 (pow_ne_zero 2 kn)),
  udA Mn,udA (pow_ne_zero 2 kn),udA kn,
  uc8 (pow_ne_zero 2 dn) qn,udA dn,AAJ,
  AAJ,AAJ,udu,ujX S.p,
  ujX S.Q2] at d
 rw[ujX S.p]
 norm_num only [Nat.cast_ofNat,Nat.cast_mul] at d
 omega
theorem A0x.uBkw {D:Mt} {S:Ra D} {p q r:K[X]}
  (data:A0x S p q r)
  (p2:p^2=(D.gj 2*D.gj 0).derivative) (q2:q^2=(D.gj 2*D.gj 1).derivative)
  (r2:r^2=(D.gj 1*D.gj 0).derivative):
  2*Mb data.AUp+2*2097152=((S.p.comp (X^2)).natDegree:ℤ)+S.Q2.natDegree:=
 SS2 S data.AUp data.B40 data.oA p2 q2 r2
theorem SST {D:Mt} (S:Ra D)
  (p0:S.P0=0) (bn:D.gj 1≠0)
  (K6:utS D)
  (K4:D.Mg+1-5*wY+2*(D.n0+D.n1)<531403)
  (p q r:K[X]) (pd:p^2=(D.gj 2*D.gj 0).derivative) (qd:q^2=(D.gj 2*D.gj 1).derivative)
  (rd:r^2=(D.gj 1*D.gj 0).derivative):
  (∃ u:E,udN D=u^2) \/
   Ou (KT q*ABB (udN D))≠0 \/
   (∃ L:E,L^2=KT q/ABB (udN D)/\Ou L≠0) \/
   Nonempty (A0x S p q r):=by
 by_cases h:Ou (udN D)=0
 .exact Or.inl ((uh9 _).mp h)
 have On:ABB (udN D)≠0:=fun z=>h (by simp[Ou,z])
 by_cases K5:Ou (KT q*ABB (udN D))=0
 .obtain ⟨L,ratio⟩:=JqU (KT q) (ABB (udN D)) On K5
  by_cases flat:Ou L=0
  .obtain ⟨d,e,src,dn,en,WU,ratioForm,srcForm,FIG,srcSF,dd,sd,qf,ff,degreeq⟩:=
    SSL bn K4 q qd h L ratio flat
   have K7:KT q/ABB (udN D)=(KT d/KT e)^4:=by
    rw[<-ratio,ratioForm,<-pow_mul]
   have qn:q≠0:=fun z=>G3N bn K4 (by rw[<-qd,z,zero_pow (by decide)])
   obtain ⟨R,T,AUp,Rn,Kn,TForm,det,D27,ceq⟩:=SSK S p0 K6
    p q r d e src qn dn en pd qd rd srcForm On K7
   have Mne:KT LY≠0:=fun z=>by
    have e:=IsFractionRing.injective K[X] E (show KT LY=KT 0 by simpa using z)
    have h:=udu
    rw[e,natDegree_zero] at h
    omega
   have Qd:(KT q)^2=KT (D.gj 2*D.gj 1).derivative:=by rw[<-map_pow,qd]
   have Rd:(KT r)^2=KT (D.gj 1*D.gj 0).derivative:=by rw[<-map_pow,rd]
   have BIi:=GAI S p0 (KT q) (KT r) (KT LY) Mne Qd Rd
   exact Or.inr (Or.inr (Or.inr ⟨⟨On,L,ratio,flat,d,e,src,dn,en,WU,ratioForm,srcForm,
    FIG,srcSF,dd,sd,qf,ff,degreeq,R,T,AUp,Rn,Kn,TForm,det,D27,BIi,ceq⟩⟩))
  .exact Or.inr (Or.inr (Or.inl ⟨L,ratio,flat⟩))
 .exact Or.inr (Or.inl K5)
theorem SSU {D:Mt} (S:Ra D)
  (p0:S.P0=0) (bn:D.gj 1≠0)
  (K6:utS D)
  (K4:D.Mg+1-5*wY+2*(D.n0+D.n1)<531403)
  (p q r:K[X]) (pd:p^2=(D.gj 2*D.gj 0).derivative) (qd:q^2=(D.gj 2*D.gj 1).derivative)
  (rd:r^2=(D.gj 1*D.gj 0).derivative):
  (∃ u:E,udN D=u^2) \/
   (∃ L:E,L^2=KT q/ABB (udN D)/\Ou L≠0) \/
   Nonempty (A0x S p q r):=by
 by_cases flatF:Ou (udN D)=0
 .exact Or.inl ((uh9 _).mp flatF)
 let O:=ABB (udN D)
 have On:O≠0:=fun z=>flatF (by change O^2=0;rw[z,zero_pow (by decide)])
 obtain ⟨R,T,_,Rn,_,_,_,_,ADp⟩:=MsJ S p0 K6 p q r pd qd rd
 change T^4*(KT q)^2=R^4*O^2 at ADp
 have Tn:T≠0:=by
  intro z
  rw[z,zero_pow (by decide),zero_mul] at ADp
  exact mul_ne_zero (pow_ne_zero 4 Rn) (pow_ne_zero 2 On) ADp.symm
 let L:=R/T
 have ratio:L^2=KT q/O:=by
  have sq:(L^2)^2=(KT q/O)^2:=by
   unfold L
   rw[<-pow_mul,div_pow,div_pow]
   field_simp
   linear_combination -ADp
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp sq).elim id (fun h=>h.trans (CharTwo.neg_eq _))
 by_cases flatL:Ou L=0
 .right;right
  have L7:=(div_eq_iff On).mp ratio.symm
  have prod:KT q*O=(L*O)^2:=by rw[L7,mul_pow];ring
  have K5:=(uh9 _).mpr ⟨L*O,prod⟩
  rcases SST S p0 bn K6 K4 p q r pd qd rd with
   sq | KG | ⟨L',K7,FnW⟩ | data
  .exact (flatF ((uh9 _).mpr sq)).elim
  .exact (KG K5).elim
  .change L'^2=KT q/O at K7
   have s:=K7.trans ratio.symm
   have e:=(sq_eq_sq_iff_eq_or_eq_neg.mp s).elim id (fun h=>h.trans (CharTwo.neg_eq _))
   exact (FnW (e.symm ▸ flatL)).elim
  .exact data
 .exact Or.inr (Or.inl ⟨L,ratio,flatL⟩)
end ProximityPrize.SubmissionBinaryLower.ubQ
end
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubY ubY.Mt
open ucB ucP ueD ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxRecDepth 5200
set_option maxHeartbeats 1800000
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
local notation (priority := high) "X" => Polynomial.X
theorem SSW {D:Mt} (S:Ra D) (p0:S.P0=0)
  (gate:utS D)
  (p q r:K[X]) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative) (q2:q^2=(D.gj 2*D.gj 1).derivative)
  (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (flat:Ou (udN D)=0):
  ∃ R AUp:E,R≠0/\AUp≠0/\
   (KT q)^2=KT (C (LY.coeff 1))*udN D/\
   (D.f1.map KT).eval (iV S)/KT (D.gj 2)=(KT LY)^3*R^4/\
   KT r=KT q*(iV S)^2/\
   (KT p)^2+KT q*KT r=(KT LY)^2*AUp^2/\
   (∃ gamma:K,gamma^4=LY.coeff 1/\AUp=KT (D.gj 2)*(KT (C gamma)*R)^2):=by
 let a:=KT (D.gj 2)
 let b:=KT (D.gj 1)
 let c:=KT (D.gj 0)
 let M:=KT LY
 let f:=udN D
 let v:=iV S
 let lam:=KT (C (LY.coeff 1))
 have nz (P:K[X]) (Pn:P≠0):KT P≠0:=
  fun z=>Pn ((IsFractionRing.injective K[X] E) (by simpa using z))
 have an:a≠0:=nz _ D.ucc
 have Mn:KT LY≠0:=nz _ (fun z=>by
  have h:=udu
  rw[z,natDegree_zero] at h
  omega)
 have Qn:=nz _ qn
 obtain ⟨U,AUp,Un,kn,rootForm,det⟩:=SSH S p0 gate p q r p2 q2 r2
 let gamma:=((frobeniusEquiv K 2).symm^[2]) (LY.coeff 1)
 have Civ:gamma^4=LY.coeff 1:=iterate_frobeniusEquiv_symm_pow_p_pow K 2 _ 2
 have gn:gamma≠0:=fun z=>ue4.2.1 (by rw[<-Civ,z,zero_pow (by decide)])
 have gg:=nz _ (C_ne_zero.mpr gn)
 let R:=U/KT (C gamma)
 have UR:U=KT (C gamma)*R:=by unfold R;rw[mul_comm,div_mul_cancel₀ U gg]
 have Rn:R≠0:=div_ne_zero Un gg
 have shape:AUp=a*(KT (C gamma)*R)^2:=by rw[<-UR];exact rootForm
 have Qd:(KT q)^2=KT (D.gj 2*D.gj 1).derivative:=by rw[<-map_pow,q2]
 have Rd:(KT r)^2=KT (D.gj 1*D.gj 0).derivative:=by rw[<-map_pow,r2]
 have BIi:KT r=KT q*v^2:=GAI S p0 (KT q) (KT r) M Mn Qd Rd
 have DQZ:KT q*v+KT p=M*AUp:=by
  have eq:(KT q*v+KT p)^2=(M*AUp)^2:=by
   rw[add_pow_char _ _ 2,mul_pow,mul_pow]
   rw[BIi] at det
   change KT p^2+KT q*(KT q*v^2)=M^2*AUp^2 at det
   linear_combination det
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp eq).elim id (fun h=>h.trans (CharTwo.neg_eq _))
 have K3:a*b=M*f:=by
  unfold a b M f udN
  rw[map_mul]
  field_simp[Mn]
 have EaY:(KT q)^2=lam*f:=by
  rw[Qd,<-ufU,map_mul]
  change Ou (a*b)=_
  rw[K3,ugO]
  change Ou (KT LY)*f+M*Ou (udN D)=_
  rw[ufU,ue4.1,flat,mul_zero,add_zero]
 have wr:a*(KT r)^2+b*(KT p)^2+c*(KT q)^2=0:=by
  simpa only [a,b,c,map_add,map_mul,map_pow,map_zero] using congrArg KT
   (IDB (D.gj 2) (D.gj 1) (D.gj 0) p q r p2 q2 r2)
 have norm:(KT q*v+KT p)^2=lam*M^2*a^2*R^4:=by
  have g:(KT (C gamma))^4=lam:=by rw[<-map_pow,<-map_pow,Civ]
  calc
   _=M^2*a^2*(KT (C gamma))^4*R^4:=by rw[DQZ,shape];ring
   _=_:=by rw[g];ring
 have e:(a*v^4+b*v^2+c)*(KT q)^2=b*(KT q*v+KT p)^2:=by
  rw[BIi,mul_pow,<-pow_mul] at wr
  rw[add_pow_char _ _ 2,mul_pow]
  linear_combination wr-CharTwo.two_eq_zero (R:=E)*b*(KT p)^2
 have eq:a*v^4+b*v^2+c=a*M^3*R^4:=by
  apply mul_right_cancel₀ (pow_ne_zero 2 Qn)
  rw[e,norm,EaY]
  linear_combination (a*lam*M^2*R^4)*K3
 refine ⟨R,AUp,Rn,kn,EaY,?_,BIi,det,⟨gamma,Civ,shape⟩⟩
 rw[(unF S).1]
 simp only[Uu,eval_add,eval_mul,eval_X,eval_C,eval_pow]
 change (a*v^4+b*v^2+c)/a=M^3*R^4
 rw[eq]
 field_simp[an]
