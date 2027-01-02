import ProximityPrize.SubmissionBinaryLower.TripleGate46
import ProximityPrize.SubmissionBinaryLower.GroupOfNativePlaceBetaSource6407
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial lY Hv VE lY.kA
open lY.pX
open uee Fl ubl uea
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxRecDepth 5000
set_option maxHeartbeats 1700000
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
local notation (priority:=high) "X" => Polynomial.X
section
private lemma lW3(P:K[X]):
  hasseDeriv 2 P.derivative=hasseDeriv 3 P:=by
 have e:=LinearMap.congr_fun (hasseDeriv_comp (R:=K) 2 1) P
 simp only[LinearMap.comp_apply,LinearMap.smul_apply,hasseDeriv_one] at e
 change _=3 • _ at e
 have h:((3:ℕ):K[X])=1:=by
  have a:(2:K[X])=0:=CharP.cast_eq_zero _ 2
  norm_cast at a ⊢
 simpa only[nsmul_eq_mul,h,one_mul] using e
private lemma hKN(P:K[X])(b:P.derivative=0)
  (a:hasseDeriv 2 P=0): ∃ U:K[X],P=U^4:=by
 obtain⟨Q,hq⟩:=(uiP P).mp b
 rw[hq,ulk] at a
 obtain⟨U,hu⟩:=(uiP Q).mp (sq_eq_zero_iff.mp a)
 exact⟨U,by rw[hq,hu,<- pow_mul]⟩
private lemma iuJ(a κ J:K[X]):
  L κ (a^3*J)=a*op a κ J:=by
 unfold L op
 rw[show a^3=a^2*a by ring]
 simp only[unR,ulk,derivative_mul,RA,zero_mul,zero_add]
 ring
lemma fuN(P M κ:K[X])(μ:K)(μn:μ≠0)
  (k:M.derivative=C μ)(j:κ.derivative=0)
  (l:hasseDeriv 2 M=κ*M.derivative)(a:L κ P=0):
  ∃ A B:K[X],P=A^4+M*B^4:=by
 have m:hasseDeriv 3 P=0:=by
  have e:=congrArg Polynomial.derivative a
  rw[L,derivative_add,hIw,derivative_mul,j,
   sY.ukK,derivative_zero,zero_mul,mul_zero,
   add_zero,add_zero] at e
  exact e
 let Q:=C μ⁻¹*P.derivative
 have n:Q.derivative=0:=by
  simp[Q,derivative_mul,sY.ukK]
 have f:hasseDeriv 2 Q=0:=by
  simp[Q,unR,hasseDeriv_C,lW3,m]
 obtain⟨B,b⟩:=hKN Q n f
 have g:P.derivative=M.derivative*B^4:=by
  rw[k,<- b]
  unfold Q
  rw[<- mul_assoc,<- map_mul,mul_inv_cancel₀ μn,map_one,one_mul]
 have d:hasseDeriv 2 P=hasseDeriv 2 M*B^4:=by
  rw[l,mul_assoc,<- g]
  unfold L at a
  exact eq_neg_of_add_eq_zero_left a |>.trans (CharTwo.neg_eq _)
 let J:=P-M*B^4
 have h:J.derivative=0:=by
  simp only[J,derivative_sub,derivative_mul,ufG,mul_zero,add_zero,
   <- g,sub_self]
 have c:hasseDeriv 2 J=0:=by
  simp only[J,map_sub,unR,ufG,uku,mul_zero,add_zero,
   <- d,sub_self]
 obtain⟨A,hA⟩:=hKN J h c
 exact⟨A,B,by exact sub_eq_iff_eq_add.mp hA⟩
lemma hBZ{D:kA}(S:pX D)
  (κ:K[X])(k:κ.natDegree<=0)(g:hasseDeriv 2 jF=κ*jF.derivative)
  (d:op (D.gj 2) κ (jF*(D.gj 1*S.R^2+D.gj 0*(S.p.comp (X^2))^2))=0):
  ∃ R T:E,(D.f1.map ji).eval (Ec S)/ji (D.gj 2) =
   (ji jF)^3*R^4+(ji jF)^4*T^4:=by
 let a:=D.gj 2
 let b:=D.gj 1
 let c:=D.gj 0
 let δ:=S.p.comp (X^2)
 let M:=jF
 let H:=δ^4*c+δ^2*S.R^2*b+S.R^4*a
 have j:op a κ (M*H)=0:=by
  have e:M*H=δ^2*(M*(b*S.R^2+c*δ^2))+S.R^4*(a*M):=by
   dsimp only[H]
   ring
  rw[e,op_add,ukk _ _ _ _ (RA _) (by
   rw[ulk,show δ.derivative=0 from uif _,zero_pow (by decide)]),
   ukk _ _ _ _ (ufG _) (uku _),a6w _ _ _ g]
  change op a κ (M*(b*S.R^2+c*δ^2))=0 at d
  rw[d,mul_zero,mul_zero,add_zero]
 obtain⟨md,μn,_⟩:=ue4
 obtain⟨A,B,parts⟩:=fuN (a^3*(M*H)) M κ _ μn md
  (derivative_of_natDegree_zero (Nat.eq_zero_of_le_zero k)) g (by rw[iuJ,j,mul_zero])
 have f (p:K[X])(hp:p≠0):ji p≠0:=
  fun h=>hp ((IsFractionRing.injective K[X] E) (h.trans (map_zero ji).symm))
 have l:ji a≠0:=f _ D.GV
 have m:ji δ≠0:=f _ (fun h=>S.hp ((uhb _).mp h))
 have n:ji M≠0:=f _ (fun h=>μn (C_eq_zero.mp (by
  change jF=0 at h
  rw[<- md,h,derivative_zero])))
 refine⟨ji A/(ji a*ji M*ji δ),
  ji B/(ji a*ji M*ji δ), ?_⟩
 have e:=congrArg ji parts
 simp only[map_mul,map_pow,map_add] at e
 rw[(unF S).1]
 simp only[quartic,eval_add,eval_mul,eval_C,eval_pow,eval_X]
 change (ji a*(ji S.R/ji δ)^4 +
   ji b*(ji S.R/ji δ)^2+ji c)/ji a=_
 calc
  _=(ji a^3*(ji M*ji H)) /
    (ji a^4*ji M*ji δ^4):=by
   simp only[H,map_add,map_mul,map_pow]
   field_simp
   ring
  _=_:=by
   rw[e]
   field_simp
   dsimp only[M]
   ring
private lemma lkC{D:kA}(S:pX D):
  (ueL S).card=S.n2U+S.n3U:=by
 classical
 let s:=(Finset.univ:Finset BinaryIRSProfile.Index).filter fun i=>D.k i=2/\S.arQ i
 let t:=(Finset.univ:Finset BinaryIRSProfile.Index).filter fun i=>3<=D.k i/\S.arQ i
 have g:Disjoint s t:=by
  apply Finset.disjoint_left.mpr
  intro i h j
  have a:=((Finset.mem_filter.mp h).2).1
  have b:=((Finset.mem_filter.mp j).2).1
  omega
 have e:ueL S=s∪t:=by
  ext i
  simp only[ueL,brW,Finset.mem_union,s,t,Finset.mem_filter,
   Finset.mem_univ,true_and]
  constructor
  ·rintro⟨hu,hi⟩
   by_cases f:D.k i=2
   ·exact Or.inl ⟨f,hu⟩
   ·exact Or.inr ⟨by omega,hu⟩
  ·rintro(⟨hi,hu⟩ | ⟨hi,hu⟩)<;>exact⟨hu,by omega⟩
 rw[e,Finset.card_union_of_disjoint g]
 have c:s.card=S.n2U:=by
  unfold n2U
  apply congrArg Finset.card
  ext i
  simp only[s,Finset.mem_filter]
 have d:t.card=S.n3U:=by
  unfold n3U
  apply congrArg Finset.card
  ext i
  simp only[t,Finset.mem_filter]
 rw[c,d]
lemma l5G{D:kA}(S:pX D)
  (f:7*D.W_F+2097152+8<8*(D.n2+2*D.n3)+3*D.n3+23*wY):
  2*(D.gj 2).natDegree +
   (jF*(D.gj 1*S.R^2+D.gj 0*(S.p.comp (X^2))^2)).natDegree<4*(ueL S).card+3*D.n3:=by
 classical
 let δ:=S.p.comp (X^2)
 let e:=max δ.natDegree (S.R.natDegree-wY)
 have q:=D.hWF_lo
 have r:=S.fwE
 have u:=hEi S
 have k:δ.natDegree+S.Q2.natDegree<=2*D.W_F-6*wY:=by
  simpa only[δ,ujX] using r
 have d:(S.R.natDegree-wY)+S.Q2.natDegree<=2*D.W_F-6*wY+1:=by
  omega
 have o:e+S.Q2.natDegree<=2*D.W_F-6*wY+1:=by
  change max δ.natDegree (S.R.natDegree-wY)+S.Q2.natDegree<=_
  rw[<- max_add_add_right]
  exact max_le (k.trans (Nat.le_succ _)) d
 have t:=S.edf
 have l:4*(D.n2+2*D.n3)<=S.Q2.natDegree+2*(ueL S).card:=by
  rw[lkC S]
  omega
 have a:=D.uh3 2
 have b:=D.uh3 1
 have c:=D.uh3 0
 norm_num at a b c
 have s:S.R.natDegree<=wY+e:=by
  have h:S.R.natDegree-wY<=e:=le_max_right _ _
  omega
 have m:δ.natDegree<=e:=le_max_left _ _
 have g:(D.gj 1*S.R^2).natDegree<=D.W_F+1-wY+2*e:=by
  exact natDegree_mul_le.trans (by rw[natDegree_pow];omega)
 have j:(D.gj 0*δ^2).natDegree<=D.W_F+1-wY+2*e:=by
  exact natDegree_mul_le.trans (by rw[natDegree_pow];omega)
 have n:(jF*(D.gj 1*S.R^2+D.gj 0*δ^2)).natDegree<=2097152+(D.W_F+1-wY+2*e):=by
  refine natDegree_mul_le.trans ?_
  rw[UZ]
  exact Nat.add_le_add_left ((natDegree_add_le _ _).trans (max_le g j)) _
 change 2*(D.gj 2).natDegree+(jF*(D.gj 1*S.R^2+D.gj 0*δ^2)).natDegree<_
 clear*-q o l a n f
 omega
end
section
def uwT(D:kA):Prop:=
 295279*1000000<=1000000*((D.W_F:ℤ)-5242874)+2378381*(D.n0:ℤ)+1189100*(D.n1:ℤ)-
  1098466*(D.n3:ℤ)-78933*((sY.denominator (D.gj 2)).natDegree:ℤ)
def u1W{D:kA}(S:pX D):Prop:=
 ∃ κ:K[X],κ.natDegree<=0/\hasseDeriv 2 jF=κ*jF.derivative /\
  op (D.gj 2) κ (jF*(D.gj 1*S.R^2+D.gj 0*(S.p.comp (X^2))^2))=0
def u9a(D:kA):Prop:=
 C (jF.coeff 1)*(D.gj 2*D.gj 1)=jF*(D.gj 2*D.gj 1).derivative
def utS(D:kA):Prop:=
 ∀ S:pX D,u1W S\/(S.P0≠0/\¬ u9a D/\D.gj 1≠0/\¬ u1W S)
lemma lRj{D:kA}(S:pX D)
  (b:utS D)(a:S.P0=0\/u9a D):
  u1W S:=by
 rcases b S with h|⟨d,c,_⟩
 ·exact h
 ·exact False.elim (a.elim d c)
lemma ft8{D:kA}(S:pX D)
  (b:utS D)(a:S.P0=0\/u9a D):
  ∃ R T:E,(D.f1.map ji).eval (Ec S)/ji (D.gj 2) =
   (ji jF)^3*R^4+(ji jF)^4*T^4:=by
 obtain⟨κ,kd,mh,kill⟩:=lRj S b a
 exact hBZ S κ kd mh kill
end
end ProximityPrize.SubmissionBinaryLower.ubQ
namespace ProximityPrize.SubmissionBinaryLower.ubQ
section
open Polynomial VE
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
private lemma lpO{F:Type*} [Field F] [CharP F 2]
  (a b c p q M v R T d γ:F[X])
  (l:p^2=(a*c).derivative)(m:q^2=(a*b).derivative)(k:M.derivative=γ^4)
  (clear:a*v^4+b*v^2*d^2+c*d^4=a*M^3*R^4+a*M^4*T^4):
  q*v*d+p*d^2=a*M*(γ*R)^2:=by
 have e:=congrArg (fun U:F[X]=>(a*U).derivative) clear
 have g:a*(a*v^4+b*v^2*d^2+c*d^4)=(a*v^2)^2+(a*b)*(v*d)^2+(a*c)*d^4:=by ring
 have j:a*(a*M^3*R^4+a*M^4*T^4)=(a^2*(M^2*M))*R^4+(a*M^2*T^2)^2:=by ring
 change (a*(a*v^4+b*v^2*d^2+c*d^4)).derivative =
  (a*(a*M^3*R^4+a*M^4*T^4)).derivative at e
 rw[g,j] at e
 simp only[derivative_add,derivative_mul (f:=a*b),derivative_mul (f:=a*c),
  derivative_mul (f:=a^2*(M^2*M)),derivative_mul (f:=a^2),derivative_mul (f:=M^2),
  RA,ufG,zero_mul,mul_zero,zero_add,add_zero,
  k,<- l,<- m] at e
 have n:(q*v*d+p*d^2)^2=(a*M*(γ*R)^2)^2:=by
  rw[add_pow_char _ _ 2]
  linear_combination e
 exact(sq_eq_sq_iff_eq_or_eq_neg.mp n).elim id (fun h=>h.trans (CharTwo.neg_eq _))
open lY lY.kA Fl Hv
open ueD ubl NQ
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
local notation (priority:=high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
lemma u0r{D:kA}(S:pX D)
  (p q:K[X])(J:p^2=(D.gj 2*D.gj 0).derivative)(L:q^2=(D.gj 2*D.gj 1).derivative)
  (R T:E)(g:(D.f1.map ji).eval (Ec S)/ji (D.gj 2)=
   (ji jF)^3*R^4+(ji jF)^4*T^4):
  ∃ γ:K,γ^4=jF.coeff 1 /\
   ji q*Ec S+ji p=
    ji jF*ji (D.gj 2)*(ji (C γ)*R)^2:=by
 let a:=D.gj 2
 let b:=D.gj 1
 let c:=D.gj 0
 let δ:=S.p.comp (X^2)
 obtain⟨Nr,Dr,drn,hr⟩:=IsFractionRing.div_surjective K[X] R
 obtain⟨Nt,Dt,dtn,ht⟩:=IsFractionRing.div_surjective K[X] T
 let d:=δ*Dr*Dt
 let v:=S.R*Dr*Dt
 let r:=Nr*δ*Dt
 let t:=Nt*δ*Dr
 have o (f:K[X])(fn:f≠0):ji f≠0:=(_root_.map_ne_zero_iff ji (IsFractionRing.injective K[X] E)).mpr fn
 have n:δ≠0:=fun h=>S.hp ((uhb _).mp h)
 have l:=nonZeroDivisors.ne_zero drn
 have m:=nonZeroDivisors.ne_zero dtn
 have A:d≠0:=mul_ne_zero (mul_ne_zero n l) m
 have B:=o d A
 have δn':=o δ n
 have s:=o Dr l
 have u:=o Dt m
 have z:=o a D.GV
 have y:Ec S=ji v/ji d:=by
  change ji S.R/ji δ=_
  simp only[d,v,map_mul]
  field_simp
 have x:R=ji r/ji d:=by
  rw[<- hr]
  simp only[d,r,map_mul]
  field_simp
 have G:T=ji t/ji d:=by
  rw[<- ht]
  simp only[d,t,map_mul]
  field_simp
 have k:a*v^4+b*v^2*d^2+c*d^4=a*jF^3*r^4+a*jF^4*t^4:=by
  apply IsFractionRing.injective K[X] E
  simp only[map_add,map_mul,map_pow]
  rw[(unF S).1,y,x,G] at g
  simp only[quartic,eval_add,eval_mul,eval_pow,eval_X,eval_C] at g
  change (ji a*(ji v/ji d)^4+ji b*(ji v/ji d)^2+
   ji c)/ji a=_ at g
  field_simp at g
  linear_combination g
 let γ:=(byZ K).symm ((byZ K).symm (jF.coeff 1))
 have j:γ^4=jF.coeff 1:=by
  rw[show (4:ℕ)=2*2 by decide,pow_mul]
  dsimp only[γ]
  rw[dik,dik]
 have H:jF.derivative=(C γ)^4:=by
  rw[ue4.1,<- map_pow,j]
 have e:=lpO a b c p q jF v r t d (C γ) J L H k
 have w:=congrArg ji e
 simp only[map_add,map_mul,map_pow] at w
 refine⟨γ,j,?_⟩
 rw[y,x]
 field_simp
 linear_combination w
lemma l5e{D:kA}(S:pX D)
  (p0:S.P0=0)(g:utS D)
  (p q r:K[X])(o:p^2=(D.gj 2*D.gj 0).derivative)
  (t:q^2=(D.gj 2*D.gj 1).derivative)(B:r^2=(D.gj 1*D.gj 0).derivative):
  ∃ T rootK:E,T≠0/\rootK≠0/\rootK=ji (D.gj 2)*T^2 /\
   (ji p)^2+ji q*ji r=(ji jF)^2*rootK^2:=by
 obtain⟨R,T,normal⟩:=ft8 S g (Or.inl p0)
 obtain⟨γ,_,form⟩:=u0r S p q o t R T normal
 let δ:=S.p.comp (X^2)
 let U:=ji (C γ)*R
 let rootK:=ji (D.gj 2)*U^2
 have k (f:K[X])(hn:f≠0):ji f≠0:=(_root_.map_ne_zero_iff ji (IsFractionRing.injective K[X] E)).mpr hn
 have l:=k δ (fun z=>S.hp ((uhb _).mp z))
 have j:ji jF≠0:=k _ (fun h=>by
  have d:=(ue4.1)
  have x:=ue4.2.1
  rw[h,derivative_zero,coeff_zero,C_0] at d
  exact x (by rw[h,coeff_zero]))
 have y:(ji p)^2=ji (D.gj 2*D.gj 0).derivative:=by rw[<- map_pow,o]
 have u:(ji q)^2=ji (D.gj 2*D.gj 1).derivative:=by rw[<- map_pow,t]
 have v:(ji r)^2=ji (D.gj 1*D.gj 0).derivative:=by rw[<- map_pow,B]
 have a:ji r=ji q*(Ec S)^2:=by
  let s:=(ji r+ji q*(Ec S)^2)/(ji jF)^2
  have e:=egI S (ji q) (ji r) (ji jF) s j u v rfl
  rw[p0,zero_comp,map_zero] at e
  have G:=sq_eq_zero_iff.mp ((mul_eq_zero.mp e).resolve_left (mul_ne_zero (pow_ne_zero 3 l)
   (pow_ne_zero 4 j)))
  have h:ji r+ji q*(Ec S)^2=0:=
   (div_eq_zero_iff.mp G).resolve_right (pow_ne_zero 2 j)
  exact(eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _)
 have c:(ji p)^2+ji q*ji r=(ji jF)^2*rootK^2:=by
  have b:ji q*Ec S+ji p=ji jF*rootK:=by
   dsimp only[rootK,U]
   rw[<- mul_assoc]
   exact form
  calc
   _=(ji q*Ec S+ji p)^2:=by rw[a,add_pow_char _ _ 2,mul_pow];ring
   _=_:=by rw[b,mul_pow]
 have m:=u4q S (ji p) (ji q) (ji r) (ji jF) (rootK^2)
  y u v c.symm
 have A:=k (S.Q2.comp (X^2)) (fun z=>S.ut9 ((uhb _).mp z))
 have n:rootK≠0:=by
  intro h
  simp only[h,zero_pow (by decide:2≠0),mul_zero] at m
  exact mul_ne_zero (pow_ne_zero 2 l) A m.symm
 have w:U≠0:=fun h=>n (by simp[rootK,h])
 exact⟨U,rootK,w,n,rfl,c⟩
end
section
set_option maxHeartbeats 1700000
variable {F:Type*} [Field F] [CharP F 2]
lemma mgb(a b c p q r v M f O R T lam:F)
  (n:a≠0)(e:M≠0)(j:a*b=M*f)(m:q^2=lam*f+M*O^2)
  (d:r=q*v^2)(s:a*r^2+b*p^2+c*q^2=0)
  (norm:(q*v+p)^2=lam*M^2*a^2*R^4)
  (g:(a*v^4+b*v^2+c)/a=M^3*R^4+M^4*T^4):T^4*q^2=R^4*O^2:=by
 let l:=a*v^4+b*v^2+c
 have o:l*q^2=b*(q*v+p)^2:=by
  rw[d,mul_pow,<- pow_mul] at s
  unfold l
  rw[add_pow_char _ _ 2,mul_pow]
  linear_combination s-CharTwo.two_eq_zero (R:=F)*b*p^2
 have h:l=(M^3*R^4+M^4*T^4)*a:=(div_eq_iff n).mp g
 have t:b*(lam*M^2*a^2*R^4)=a*lam*f*M^3*R^4:=by
  linear_combination (lam*M^2*a*R^4)*j
 rw[norm,t,h] at o
 have k:a*M^4*(T^4*q^2-R^4*O^2)=0:=by
  linear_combination o-a*M^3*R^4*m-CharTwo.two_eq_zero (R:=F)*a*M^4*R^4*O^2
 exact sub_eq_zero.mp ((mul_eq_zero.mp k).resolve_left (mul_ne_zero n (pow_ne_zero 4 e)))
lemma liZ(a b c q v M k O d e R T:F)
  (r:a≠0)(x:q≠0)(s:d≠0)(y:e≠0)(on:O≠0)
  (w:T^4*q^2=R^4*O^2)(f:q/O=(d/e)^4)
  (j:(a*v^4+b*v^2+c)/a=M^3*R^4+M^4*T^4)
  (source:k=M*e^8+d^8):
  T=R*e^2/d^2/\c=a*v^4+b*v^2+a*M^3*k*R^4/d^8:=by
 let l:=a*v^4+b*v^2+c
 have h:l=(M^3*R^4+M^4*T^4)*a:=(div_eq_iff r).mp j
 have t:q*e^4=O*d^4:=by
  rw[div_pow] at f
  field_simp at f
  linear_combination f
 have m:q^2*e^8=O^2*d^8:=by
  have e:=congrArg (fun z:F=>z^2) t
  simpa only[mul_pow,<- pow_mul] using e
 have o:(T*d^2)^4=(R*e^2)^4:=by
  apply mul_right_cancel₀ (pow_ne_zero 2 x)
  linear_combination d^8*w-R^4*m
 have g {u z:F}(eq:u^2=z^2):u=z:=
  (sq_eq_sq_iff_eq_or_eq_neg.mp eq).elim id (fun h=>h.trans (CharTwo.neg_eq _))
 have p:T=R*e^2/d^2:=by
  apply(eq_div_iff (pow_ne_zero 2 s)).mpr
  rw[show (4:ℕ)=2*2 by decide,pow_mul,pow_mul] at o
  exact g (g o)
 refine⟨p,?_⟩
 have n:l=a*M^3*k*R^4/d^8:=by
  rw[h,p,source]
  field_simp
  ring
 dsimp only[l] at n
 linear_combination n-CharTwo.two_eq_zero (R:=F)*(a*v^4+b*v^2)
end
end ProximityPrize.SubmissionBinaryLower.ubQ
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ
section
open Polynomial lY lY.kA Hv uef
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
local notation "K" => BinaryIRSProfile.Field
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type*} [Field L]
end
section
open Polynomial lY lY.kA Hv
open VE Fl ueD ujA
open ubl ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxRecDepth 5000
set_option maxHeartbeats 1700000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation (priority:=high) "X" => Polynomial.X
lemma cLO{D:kA}(S:pX D)
  (zero:S.P0=0)(q r M:E)(b:M≠0)
  (f:q^2=ji (D.gj 2*D.gj 1).derivative)
  (g:r^2=ji (D.gj 1*D.gj 0).derivative):r=q*(Ec S)^2:=by
 let δ:=S.p.comp (X^2)
 have c:ji δ≠0:=by
  intro H
  have d:δ=0:=(IsFractionRing.injective K[X] E) (H.trans (map_zero ji).symm)
  exact S.hp ((uhb _).mp d)
 have e:=egI S q r M ((r+q*(Ec S)^2)/M^2) b f g rfl
 rw[zero,zero_comp,map_zero] at e
 have a:=sq_eq_zero_iff.mp ((mul_eq_zero.mp e).resolve_left
  (mul_ne_zero (pow_ne_zero 3 c) (pow_ne_zero 4 b)))
 have h:=(div_eq_zero_iff.mp a).resolve_right (pow_ne_zero 2 b)
 exact(eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _)
lemma urZ{D:kA}(p q r d:K[X])
  (p2:p^2=(D.gj 2*D.gj 0).derivative)(j:q^2=(D.gj 2*D.gj 1).derivative)
  (k:r^2=(D.gj 1*D.gj 0).derivative):
  let h:=D.f1.eval d
  (p+q*d)^2=(D.gj 2*h).derivative/\(r+q*d^2)^2=(D.gj 1*h).derivative:=by
 dsimp only
 let a:=D.gj 2
 let b:=D.gj 1
 let c:=D.gj 0
 have g:D.f1.eval d=a*d^4+b*d^2+c:=by
  rw[D.umE,Fin.sum_univ_three]
  simp[eval_add,eval_mul,eval_C,eval_pow,eval_X,a,b,c]
  ring
 change p^2=(a*c).derivative at p2
 change q^2=(a*b).derivative at j
 change r^2=(b*c).derivative at k
 constructor
 ·rw[g,add_pow_char _ _ 2,mul_pow,p2,j]
  have e:a*(a*d^4+b*d^2+c)=(a*d^2)^2+(a*b)*d^2+a*c:=by ring
  rw[e,derivative_add,derivative_add,RA,derivative_mul (f:=a*b),
   RA,mul_zero,add_zero,zero_add]
  ring
 ·rw[g,add_pow_char _ _ 2,mul_pow,k,j]
  have e:b*(a*d^4+b*d^2+c)=(a*b)*d^4+(b*d)^2+b*c:=by ring
  rw[e,derivative_add,derivative_add,RA,derivative_mul (f:=a*b),
   ufG,mul_zero,add_zero,add_zero,<- pow_mul d]
  ring
lemma fuc{D:kA}(S:pX D)
  (i:I)(f:D.k i<=4)(p q r d:K[X])(g:d.derivative=0)
  (h:(X-C (BinaryIRSProfile.domain i))^8∣d-C (D.y i))
  (t:S.R+(S.p.comp (X^2))*d≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)(v:q^2=(D.gj 2*D.gj 1).derivative)
  (w:r^2=(D.gj 1*D.gj 0).derivative)
  (u:p+q*d≠0)(A:r+q*d^2≠0):
  let x:=BinaryIRSProfile.domain i
  let m:=(p+q*d).rootMultiplicity x
  let n:=(r+q*d^2).rootMultiplicity x
  let e:=ord x (Ec S+ji d)
  let a:=((D.gj 2).rootMultiplicity x:ℤ)
  let b:=((D.gj 1).rootMultiplicity x:ℤ)
  let c:=((D.f1.eval d).rootMultiplicity x:ℤ)
  let k:=(D.k i:ℤ)
  min (a+2*k) (c+max 0 (2*k-4))<=2*(m:ℤ)+e /\
   min (b+2*k) (c+max 0 (2*k-2))<=2*(n:ℤ)+e:=by
 dsimp only
 let x:=BinaryIRSProfile.domain i
 let δ:=S.p.comp (X^2)
 let U:=S.R+δ*d
 have o:δ≠0:=fun z=>S.hp ((uhb _).mp z)
 have s:ji δ≠0:=(_root_.map_ne_zero_iff ji (IsFractionRing.injective K[X] E)).mpr o
 have V:Ec S+ji d=ji U/ji δ:=by
  change ji S.R/ji δ+ji d=_
  simp only[U,map_add,map_mul]
  field_simp
 obtain⟨hc,hb,ha⟩:=u0q S i f d g h
 obtain⟨pSq,rSq⟩:=urZ p q r d p2 v w
 have j:=uw6 x (D.gj 2) (D.f1.eval d) U δ (p+q*d)
  (2*D.k i-4) (2*D.k i) t o u pSq ha hc
 have l:=uw6 x (D.gj 1) (D.f1.eval d) U δ (r+q*d^2)
  (2*D.k i-2) (2*D.k i) t o A rSq hb hc
 rw[V]
 dsimp only[x,ji] at j l ⊢
 constructor<;>omega
end
end ProximityPrize.SubmissionBinaryLower.ubQ
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial lY lY.kA Fl
open Hv ueD ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxRecDepth 5200
set_option maxHeartbeats 2000000
local notation (priority:=high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
lemma hCi{D:kA}(S:pX D)(p0:S.P0=0)
  (s:utS D)
  (p q r:K[X])
  (y:p^2=(D.gj 2*D.gj 0).derivative)(A:q^2=(D.gj 2*D.gj 1).derivative)
  (H:r^2=(D.gj 1*D.gj 0).derivative):
  ∃ R T rootK:E,R≠0/\rootK≠0 /\
   (ji p)^2+ji q*ji r=(ji jF)^2*rootK^2 /\
   (∃ gamma:K,gamma^4=jF.coeff 1/\rootK=ji (D.gj 2)*(ji (C gamma)*R)^2) /\
   (ji (D.gj 2)*(Ec S)^4+ji (D.gj 1)*(Ec S)^2+ji (D.gj 0)) /
    ji (D.gj 2)=(ji jF)^3*R^4+(ji jF)^4*T^4 /\
   T^4*(ji q)^2=R^4*(Hj (St D))^2:=by
 let a:=ji (D.gj 2)
 let b:=ji (D.gj 1)
 let c:=ji (D.gj 0)
 let M:=ji jF
 let f:=St D
 let O:=Hj f
 let v:=Ec S
 let k:=ji (C (jF.coeff 1))
 have w (P:K[X])(Pn:P≠0):ji P≠0:=(_root_.map_ne_zero_iff ji (IsFractionRing.injective K[X] E)).mpr Pn
 have N:a≠0:=w _ D.GV
 have d:M≠0:=w _ (fun z=>by
  have h:=UZ
  rw[z,natDegree_zero] at h
  omega)
 obtain⟨R,T,form⟩:=ft8 S s (Or.inl p0)
 obtain⟨gamma,gamma4,line⟩:=u0r S p q y A R T form
 let rootK:=a*(ji (C gamma)*R)^2
 have l:ji q*v+ji p=M*rootK:=by
  dsimp only[M,rootK,a,v]
  rw[<- mul_assoc]
  exact line
 have x:(ji q)^2=ji (D.gj 2*D.gj 1).derivative:=by rw[<- map_pow,A]
 have J:(ji p)^2=ji (D.gj 2*D.gj 0).derivative:=by rw[<- map_pow,y]
 have B:(ji r)^2=ji (D.gj 1*D.gj 0).derivative:=by rw[<- map_pow,H]
 have e:ji r=ji q*v^2:=cLO S p0 (ji q) (ji r) M d x B
 have o:(ji p)^2+ji q*ji r=M^2*rootK^2:=by
  calc
   _=(ji q*v+ji p)^2:=by rw[e,add_pow_char _ _ 2];ring
   _=_:=by rw[l,mul_pow]
 have G:rootK≠0:=by
  have h:=u4q S (ji p) (ji q) (ji r) M (rootK^2) J x B o.symm
  have Q:ji (S.p.comp (X^2))≠0:=w _ (fun z=>S.hp ((uhb _).mp z))
  have u:ji (S.Q2.comp (X^2))≠0:=w _ (fun z=>S.ut9 ((uhb _).mp z))
  intro z
  simp only[z,zero_pow (by decide:2≠0),mul_zero] at h
  exact mul_ne_zero (pow_ne_zero 2 Q) u h.symm
 have L:R≠0:=fun h=>G (by simp[rootK,h])
 have m:a*b=M*f:=by
  have U:ji jF≠0:=d
  unfold a b M f St
  rw[map_mul]
  field_simp[U]
 have n:(ji q)^2=k*f+M*O^2:=by
  rw[x,<- ufU,map_mul]
  change rationalDerivative (a*b)=_
  rw[m,TA,ufU]
  unfold M k
  rw[ue4.1]
  rfl
 have V:a*(ji r)^2+b*(ji p)^2+c*(ji q)^2=0:=by
  simpa only[a,b,c,map_add,map_mul,map_pow,map_zero] using congrArg ji
   (uAWM (D.gj 2) (D.gj 1) (D.gj 0) p q r y A H)
 have t:(ji q*v+ji p)^2=k*M^2*a^2*R^4:=by
  have g:(ji (C gamma))^4=k:=by rw[<- map_pow,<- map_pow,gamma4]
  calc
   _=M^2*a^2*(ji (C gamma))^4*R^4:=by rw[l];unfold rootK;ring
   _=_:=by rw[g];ring
 have j:(a*v^4+b*v^2+c)/a=M^3*R^4+M^4*T^4:=by
  rw[(unF S).1] at form
  simpa only[quartic,eval_add,eval_mul,eval_X,eval_C,eval_pow] using form
 exact⟨R,T,rootK,L,G,o,⟨gamma,gamma4,rfl⟩,j,
  mgb a b c (ji p) (ji q) (ji r) v M f O R T k
   N d m n e V t j⟩
lemma l5h{D:kA}(S:pX D)(p0:S.P0=0)
  (c:utS D)
  (p q r d e f:K[X])(n:q≠0)(j:d≠0)(k:e≠0)
  (l:p^2=(D.gj 2*D.gj 0).derivative)(m:q^2=(D.gj 2*D.gj 1).derivative)
  (o:r^2=(D.gj 1*D.gj 0).derivative)(source:f=jF*e^8+d^8)
  (a:Hj (St D)≠0)
  (b:ji q/Hj (St D)=(ji d/ji e)^4):
  ∃ R T rootK:E,R≠0/\rootK≠0/\T=R*(ji e)^2/(ji d)^2 /\
   (ji p)^2+ji q*ji r=(ji jF)^2*rootK^2 /\
   (∃ gamma:K,gamma^4=jF.coeff 1/\rootK=ji (D.gj 2)*(ji (C gamma)*R)^2) /\
   ji (D.gj 0)=ji (D.gj 2)*(Ec S)^4+ji (D.gj 1)*(Ec S)^2+
    ji (D.gj 2)*(ji jF)^3*ji f*R^4/(ji d)^8:=by
 have g (P:K[X])(Pn:P≠0):ji P≠0:=(_root_.map_ne_zero_iff ji (IsFractionRing.injective K[X] E)).mpr Pn
 obtain⟨R,T,rootK,Rn,kn,det,shape,form,OU⟩:=hCi S p0 c p q r l m o
 have h:ji f=ji jF*(ji e)^8+(ji d)^8:=by
  simpa only[map_add,map_mul,map_pow] using congrArg ji source
 obtain⟨Tf,constant⟩:=liZ (ji (D.gj 2)) (ji (D.gj 1))
  (ji (D.gj 0)) (ji q) (Ec S) (ji jF) (ji f)
  (Hj (St D)) (ji d) (ji e) R T
  (g _ D.GV) (g _ n) (g _ j) (g _ k) a OU b form h
 exact⟨R,T,rootK,Rn,kn,Tf,det,shape,constant⟩
structure alJ {D:kA}(S:pX D)(p q r:K[X]) where
 odd_ne:Hj (St D)≠0
 ratioRoot:E
 ratio_sq:ratioRoot^2=ji q/Hj (St D)
 ratio_flat:rationalDerivative ratioRoot=0
 d:K[X]
 e:K[X]
 source:K[X]
 d_ne:d≠0
 e_ne:e≠0
 coprime:IsCoprime d e
 ratio_form:ratioRoot=(ji d/ji e)^2
 source_form:source=jF*e^8+d^8
 source_derivative:source.derivative=C (jF.coeff 1)*e^8
 source_squarefree:Squarefree source
 degree_d:d.natDegree=262144+e.natDegree
 degree_source:8*e.natDegree+1<=source.natDegree
 wronskian_form:ji q=(Hj (St D)/(ji e)^4)*(ji d)^4
 coefficient_form:ji (C (jF.coeff 1))*St D=
  (Hj (St D)/(ji e)^4)^2*ji source
 degree_wronskian:(q.natDegree:ℤ)=1048576+
  jO (Hj (St D)/(ji e)^4)+4*e.natDegree
 R:E
 T:E
 rootK:E
 am0:R≠0
 rootK_ne:rootK≠0
 T_form:T=R*(ji e)^2/(ji d)^2
 determinant:(ji p)^2+ji q*ji r=(ji jF)^2*rootK^2
 rootK_form: ∃ gamma:K,gamma^4=jF.coeff 1/\rootK=ji (D.gj 2)*(ji (C gamma)*R)^2
 centre:ji r=ji q*(Ec S)^2
 quartic_value:ji (D.gj 0)=ji (D.gj 2)*(Ec S)^4+ji (D.gj 1)*(Ec S)^2+
  ji (D.gj 2)*(ji jF)^3*ji source*R^4/(ji d)^8
lemma alJ.iof{D:kA}{S:pX D}{p q r:K[X]}
  (data:alJ S p q r):
  jO data.rootK=((D.gj 2).natDegree:ℤ)+2*jO data.R:=by
 obtain⟨gamma,gc,shape⟩:=data.rootK_form
 have b:gamma≠0:=fun h=>ue4.2.1 (by rw[<-gc,h,zero_pow (by decide)])
 have a (P:K[X])(hn:P≠0):ji P≠0:=(_root_.map_ne_zero_iff ji (IsFractionRing.injective K[X] E)).mpr hn
 have g:=a _ (C_ne_zero.mpr b)
 rw[shape,EU (a _ D.GV) (pow_ne_zero 2 (mul_ne_zero g data.am0)),
  El (mul_ne_zero g data.am0),EU g data.am0,
  spatialDegree_algebraMap,spatialDegree_algebraMap,natDegree_C,Nat.cast_zero,zero_add,Nat.cast_ofNat]
lemma alJ.ek3{D:kA}{S:pX D}{p q r:K[X]}
  (data:alJ S p q r)(j:D.gj 1≠0):
  ((D.gj 2).natDegree:ℤ)+(D.gj 1).natDegree-2097152=
   2*jO (Hj (St D)/(ji data.e)^4)+data.source.natDegree:=by
 let a:=Hj (St D)/(ji data.e)^4
 have c (P:K[X])(hn:P≠0):ji P≠0:=(_root_.map_ne_zero_iff ji (IsFractionRing.injective K[X] E)).mpr hn
 have f:ji jF≠0:=c _ (fun h=>by have n:=UZ;rw[h,natDegree_zero] at n;omega)
 have k:jF.coeff 1≠0:=ue4.2.1
 have m:data.source≠0:=by
  intro z
  have d:=data.source_derivative
  rw[z,derivative_zero] at d
  exact mul_ne_zero (C_ne_zero.mpr k) (pow_ne_zero 8 data.e_ne) d.symm
 have g:=mul_ne_zero D.GV j
 have l:St D≠0:=div_ne_zero (c _ g) f
 have b:a≠0:=div_ne_zero data.odd_ne (pow_ne_zero 4 (c _ data.e_ne))
 have e:=congrArg jO data.coefficient_form
 change jO (ji (C (jF.coeff 1))*St D)=
  jO (a^2*ji data.source) at e
 rw[EU (c _ (C_ne_zero.mpr k)) l,EU (pow_ne_zero 2 b) (c _ m),
  El b,spatialDegree_algebraMap,spatialDegree_algebraMap,natDegree_C,Nat.cast_zero,zero_add] at e
 unfold St at e
 rw[ufz (c _ g) f,spatialDegree_algebraMap,spatialDegree_algebraMap,natDegree_mul D.GV j,
  UZ] at e
 change _=2*jO a+data.source.natDegree
 norm_num only[Nat.cast_add,Nat.cast_ofNat] at e
 exact e
lemma l56{D:kA}(S:pX D){p q r:K[X]}
  (a:E)(c:a≠0)
  (b:(ji p)^2+ji q*ji r=(ji jF)^2*a^2)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)(j:q^2=(D.gj 2*D.gj 1).derivative)
  (m:r^2=(D.gj 1*D.gj 0).derivative):
  2*jO a+2*2097152=((S.p.comp (X^2)).natDegree:ℤ)+S.Q2.natDegree:=by
 have e (P:K[X])(hn:P≠0):ji P≠0:=(_root_.map_ne_zero_iff ji (IsFractionRing.injective K[X] E)).mpr hn
 have f:ji jF≠0:=e _ (fun h=>by have n:=UZ;rw[h,natDegree_zero] at n;omega)
 have g:ji (S.p.comp (X^2))≠0:=e _ (fun z=>S.hp ((uhb _).mp z))
 have l:ji (S.Q2.comp (X^2))≠0:=e _ (fun z=>S.ut9 ((uhb _).mp z))
 have k:=u4q S (ji p) (ji q) (ji r) (ji jF) (a^2)
  (by rw[<-map_pow,p2]) (by rw[<-map_pow,j]) (by rw[<-map_pow,m]) b.symm
 have d:=congrArg jO k
 rw[EU (pow_ne_zero 4 f) (pow_ne_zero 2 (pow_ne_zero 2 c)),
  El f,El (pow_ne_zero 2 c),El c,
  EU (pow_ne_zero 2 g) l,El g,spatialDegree_algebraMap,
  spatialDegree_algebraMap,spatialDegree_algebraMap,UZ,ujX S.p,
  ujX S.Q2] at d
 rw[ujX S.p]
 norm_num only[Nat.cast_ofNat,Nat.cast_mul] at d
 omega
lemma alJ.lu0{D:kA}{S:pX D}{p q r:K[X]}
  (data:alJ S p q r)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)(a:q^2=(D.gj 2*D.gj 1).derivative)
  (b:r^2=(D.gj 1*D.gj 0).derivative):
  2*jO data.rootK+2*2097152=((S.p.comp (X^2)).natDegree:ℤ)+S.Q2.natDegree:=
 l56 S data.rootK data.rootK_ne data.determinant p2 a b
lemma l5v{D:kA}(S:pX D)
  (p0:S.P0=0)(n:D.gj 1≠0)
  (c:utS D)
  (a:D.W_F+1-5*wY+2*(D.n0+D.n1)<537681)
  (p q r:K[X])(v:p^2=(D.gj 2*D.gj 0).derivative)(k:q^2=(D.gj 2*D.gj 1).derivative)
  (o:r^2=(D.gj 1*D.gj 0).derivative):
  (∃ u:E,St D=u^2) \/
   rationalDerivative (ji q*Hj (St D))≠0 \/
   (∃ L:E,L^2=ji q/Hj (St D)/\rationalDerivative L≠0) \/
   Nonempty (alJ S p q r):=by
 by_cases h:rationalDerivative (St D)=0
 ·exact Or.inl ((uh9 _).mp h)
 have m:Hj (St D)≠0:=fun z=>h (by simp[rationalDerivative,z])
 by_cases b:rationalDerivative (ji q*Hj (St D))=0
 ·obtain⟨L,ratio⟩:=fuF (ji q) (Hj (St D)) m b
  by_cases f:rationalDerivative L=0
  ·obtain⟨d,e,src,dn,en,XA,ratioForm,srcForm,srcDer,srcSF,dd,sd,qf,ff,degreeq⟩:=
    l5i n a q k h L ratio f
   have j:ji q/Hj (St D)=(ji d/ji e)^4:=by
    rw[<- ratio,ratioForm,<- pow_mul]
   have w:q≠0:=fun z=>djc n a (by rw[<- k,z,zero_pow (by decide)])
   obtain⟨R,T,rootK,Rn,Kn,TForm,det,kForm,ceq⟩:=l5h S p0 c
    p q r d e src w dn en v k o srcForm m j
   have l:ji jF≠0:=fun z=>by
    have e:=IsFractionRing.injective K[X] E (z.trans (map_zero ji).symm)
    have h:=UZ
    rw[e,natDegree_zero] at h
    omega
   have s:(ji q)^2=ji (D.gj 2*D.gj 1).derivative:=by rw[<- map_pow,k]
   have t:(ji r)^2=ji (D.gj 1*D.gj 0).derivative:=by rw[<- map_pow,o]
   have g:=cLO S p0 (ji q) (ji r) (ji jF) l s t
   exact Or.inr (Or.inr (Or.inr ⟨⟨m,L,ratio,f,d,e,src,dn,en,XA,ratioForm,srcForm,
    srcDer,srcSF,dd,sd,qf,ff,degreeq,R,T,rootK,Rn,Kn,TForm,det,kForm,g,ceq⟩⟩))
  ·exact Or.inr (Or.inr (Or.inl ⟨L,ratio,f⟩))
 ·exact Or.inr (Or.inl b)
lemma l5w{D:kA}(S:pX D)
  (p0:S.P0=0)(v:D.gj 1≠0)
  (a:utS D)
  (d:D.W_F+1-5*wY+2*(D.n0+D.n1)<537681)
  (p q r:K[X])(n:p^2=(D.gj 2*D.gj 0).derivative)(o:q^2=(D.gj 2*D.gj 1).derivative)
  (t:r^2=(D.gj 1*D.gj 0).derivative):
  (∃ u:E,St D=u^2) \/
   (∃ L:E,L^2=ji q/Hj (St D)/\rationalDerivative L≠0) \/
   Nonempty (alJ S p q r):=by
 by_cases b:rationalDerivative (St D)=0
 ·exact Or.inl ((uh9 _).mp b)
 let O:=Hj (St D)
 have m:O≠0:=fun z=>b (by change O^2=0;rw[z,zero_pow (by decide)])
 obtain⟨R,T,_,Rn,_,_,_,_,OU⟩:=hCi S p0 a p q r n o t
 change T^4*(ji q)^2=R^4*O^2 at OU
 have w:T≠0:=by
  intro z
  rw[z,zero_pow (by decide),zero_mul] at OU
  exact mul_ne_zero (pow_ne_zero 4 Rn) (pow_ne_zero 2 m) OU.symm
 let L:=R/T
 have c:L^2=ji q/O:=by
  have l:(L^2)^2=(ji q/O)^2:=by
   unfold L
   rw[<-pow_mul,div_pow,div_pow]
   field_simp
   linear_combination -OU
  exact(sq_eq_sq_iff_eq_or_eq_neg.mp l).elim id (fun h=>h.trans (CharTwo.neg_eq _))
 by_cases g:rationalDerivative L=0
 ·right;right
  have j:=(div_eq_iff m).mp c.symm
  have k:ji q*O=(L*O)^2:=by rw[j,mul_pow];ring
  have f:=(uh9 _).mpr ⟨L*O,k⟩
  rcases l5v S p0 v a d p q r n o t with
   l | jR | ⟨L',ratio',nonflat⟩ | data
  ·exact(b ((uh9 _).mpr l)).elim
  ·exact(jR f).elim
  ·change L'^2=ji q/O at ratio'
   have s:=ratio'.trans c.symm
   have e:=(sq_eq_sq_iff_eq_or_eq_neg.mp s).elim id (fun h=>h.trans (CharTwo.neg_eq _))
   exact(nonflat (e.symm ▸ g)).elim
  ·exact data
 ·exact Or.inr (Or.inl ⟨L,c,g⟩)
end ProximityPrize.SubmissionBinaryLower.ubQ
end
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial lY lY.kA
open Fl Hv ueD ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxRecDepth 5200
set_option maxHeartbeats 1800000
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
local notation (priority:=high) "X" => Polynomial.X
lemma l5y{D:kA}(S:pX D)(p0:S.P0=0)
  (t:utS D)
  (p q r:K[X])(W:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)(y:q^2=(D.gj 2*D.gj 1).derivative)
  (A:r^2=(D.gj 1*D.gj 0).derivative)
  (s:rationalDerivative (St D)=0):
  ∃ R rootK:E,R≠0/\rootK≠0 /\
   (ji q)^2=ji (C (jF.coeff 1))*St D /\
   (D.f1.map ji).eval (Ec S)/ji (D.gj 2)=(ji jF)^3*R^4 /\
   ji r=ji q*(Ec S)^2 /\
   (ji p)^2+ji q*ji r=(ji jF)^2*rootK^2 /\
   (∃ gamma:K,gamma^4=jF.coeff 1/\rootK=ji (D.gj 2)*(ji (C gamma)*R)^2):=by
 let a:=ji (D.gj 2)
 let b:=ji (D.gj 1)
 let c:=ji (D.gj 0)
 let M:=ji jF
 let f:=St D
 let v:=Ec S
 let n:=ji (C (jF.coeff 1))
 have w (P:K[X])(Pn:P≠0):ji P≠0:=(_root_.map_ne_zero_iff ji (IsFractionRing.injective K[X] E)).mpr Pn
 have T:a≠0:=w _ D.GV
 have B:ji jF≠0:=w _ (fun z=>by
  have h:=UZ
  rw[z,natDegree_zero] at h
  omega)
 have L:=w _ W
 obtain⟨U,rootK,Un,kn,rootForm,det⟩:=l5e S p0 t p q r p2 y A
 let gamma:=((frobeniusEquiv K 2).symm^[2]) (jF.coeff 1)
 have j:gamma^4=jF.coeff 1:=iterate_frobeniusEquiv_symm_pow_p_pow K 2 _ 2
 have V:gamma≠0:=fun z=>ue4.2.1 (by rw[<-j,z,zero_pow (by decide)])
 have H:=w _ (C_ne_zero.mpr V)
 let R:=U/ji (C gamma)
 have Q:U=ji (C gamma)*R:=by unfold R;rw[mul_comm,div_mul_cancel₀ U H]
 have O:R≠0:=div_ne_zero Un H
 have m:rootK=a*(ji (C gamma)*R)^2:=by rw[<-Q];exact rootForm
 have G:(ji q)^2=ji (D.gj 2*D.gj 1).derivative:=by rw[<-map_pow,y]
 have N:(ji r)^2=ji (D.gj 1*D.gj 0).derivative:=by rw[<-map_pow,A]
 have d:ji r=ji q*v^2:=cLO S p0 (ji q) (ji r) M B G N
 have o:ji q*v+ji p=M*rootK:=by
  have x:(ji q*v+ji p)^2=(M*rootK)^2:=by
   rw[add_pow_char _ _ 2,mul_pow,mul_pow]
   rw[d] at det
   change ji p^2+ji q*(ji q*v^2)=M^2*rootK^2 at det
   linear_combination det
  exact(sq_eq_sq_iff_eq_or_eq_neg.mp x).elim id (fun h=>h.trans (CharTwo.neg_eq _))
 have k:a*b=M*f:=by
  unfold a b M f St
  rw[map_mul]
  field_simp[B]
 have l:(ji q)^2=n*f:=by
  rw[G,<-ufU,map_mul]
  change rationalDerivative (a*b)=_
  rw[k,TA]
  change rationalDerivative (ji jF)*f+M*rationalDerivative (St D)=_
  rw[ufU,ue4.1,s,mul_zero,add_zero]
 have J:a*(ji r)^2+b*(ji p)^2+c*(ji q)^2=0:=by
  simpa only[a,b,c,map_add,map_mul,map_pow,map_zero] using congrArg ji
   (uAWM (D.gj 2) (D.gj 1) (D.gj 0) p q r p2 y A)
 have u:(ji q*v+ji p)^2=n*M^2*a^2*R^4:=by
  have g:(ji (C gamma))^4=n:=by rw[<-map_pow,<-map_pow,j]
  calc
   _=M^2*a^2*(ji (C gamma))^4*R^4:=by rw[o,m];ring
   _=_:=by rw[g];ring
 have e:(a*v^4+b*v^2+c)*(ji q)^2=b*(ji q*v+ji p)^2:=by
  rw[d,mul_pow,<-pow_mul] at J
  rw[add_pow_char _ _ 2,mul_pow]
  linear_combination J-CharTwo.two_eq_zero (R:=E)*b*(ji p)^2
 have x:a*v^4+b*v^2+c=a*M^3*R^4:=by
  apply mul_right_cancel₀ (pow_ne_zero 2 L)
  rw[e,u,l]
  linear_combination (a*n*M^2*R^4)*k
 refine⟨R,rootK,O,kn,l,?_,d,det,⟨gamma,j,m⟩⟩
 rw[(unF S).1]
 simp only[quartic,eval_add,eval_mul,eval_X,eval_C,eval_pow]
 change (a*v^4+b*v^2+c)/a=M^3*R^4
 rw[x]
 field_simp[T]
