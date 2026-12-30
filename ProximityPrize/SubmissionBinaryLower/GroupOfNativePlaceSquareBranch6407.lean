import ProximityPrize.SubmissionBinaryLower.TripleGate46
import ProximityPrize.SubmissionBinaryLower.GroupOfNativePlaceBetaSource6407
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubY ucP udk ubY.ubN
open ubY.ubh
open uee ucB ubl uea
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxRecDepth 5000
set_option maxHeartbeats 1700000
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
local notation (priority := high) "X" => Polynomial.X
section
private lemma uCNU (P:K[X]):
  hasseDeriv 2 P.derivative=hasseDeriv 3 P:=by
 have e:=LinearMap.congr_fun (hasseDeriv_comp (R:=K) 2 1) P;simp only[LinearMap.comp_apply,LinearMap.smul_apply,hasseDeriv_one] at e;change _=3 • _ at e
 have h:((3:ℕ):K[X])=1:=by
  have a:(2:K[X])=0:=CharP.cast_eq_zero _ 2;norm_cast at a ⊢
 simpa only[nsmul_eq_mul,h,one_mul] using e
private lemma uAvu (P:K[X])(b:P.derivative=0)(a:hasseDeriv 2 P=0): ∃ U:K[X],P=U^4:=by obtain ⟨Q,hq⟩:=(uiP P).mp b;rw[hq,ulk] at a;obtain ⟨U,hu⟩:=(uiP Q).mp (sq_eq_zero_iff.mp a);exact ⟨U,by rw[hq,hu,<- pow_mul]⟩
private lemma L_mul_cube (a κ J:K[X]):
  L κ (a^3*J)=a*op a κ J:=by unfold L op;rw[show a^3=a^2*a by ring];simp only[unR,ulk,derivative_mul,uc9,zero_mul,zero_add];ring
lemma uAkO (P M κ:K[X])(μ:K)(μn:μ≠0)(i:M.derivative=C μ)(h:κ.derivative=0)(j:hasseDeriv 2 M=κ*M.derivative)(a:L κ P=0):
  ∃ A B:K[X],P=A^4+M*B^4:=by
 have k:hasseDeriv 3 P=0:=by
  have e:=congrArg Polynomial.derivative a
  rw[L,derivative_add,uAtF,derivative_mul,h,
   uby.ukK,derivative_zero,zero_mul,mul_zero,
   add_zero,add_zero] at e
  exact e
 let Q:=C μ⁻¹*P.derivative
 have l:Q.derivative=0:=by
  simp[Q,derivative_mul,uby.ukK]
 have f:hasseDeriv 2 Q=0:=by
  simp[Q,unR,hasseDeriv_C,uCNU,k]
 obtain ⟨B,b⟩:=uAvu Q l f
 have c:P.derivative=M.derivative*B^4:=by
  rw[i,<- b];unfold Q;rw[<- mul_assoc,<- map_mul,mul_inv_cancel₀ μn,map_one,one_mul]
 have d:hasseDeriv 2 P=hasseDeriv 2 M*B^4:=by
  rw[j,mul_assoc,<- c];unfold L at a;exact eq_neg_of_add_eq_zero_left a |>.trans (CharTwo.neg_eq _)
 let J:=P-M*B^4
 have g:J.derivative=0:=by
  simp only[J,derivative_sub,derivative_mul,ufG,mul_zero,add_zero,
   <- c,sub_self]
 have j₂:hasseDeriv 2 J=0:=by
  simp only[J,map_sub,unR,ufG,uku,mul_zero,add_zero,
   <- d,sub_self]
 obtain ⟨A,hA⟩:=uAvu J g j₂;exact ⟨A,B,by exact sub_eq_iff_eq_add.mp hA⟩
lemma uA9i {D:ubN}(S:ubh D)(κ:K[X])(j:κ.natDegree<=0)(g:hasseDeriv 2 Ndom=κ*Ndom.derivative)(f:op (D.gj 2) κ (Ndom*(D.gj 1*S.R^2+D.gj 0*(S.p.comp (X^2))^2))=0):
  ∃ R T:E,(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2) =
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4:=by
 let a:=D.gj 2
 let b:=D.gj 1
 let c:=D.gj 0
 let δ:=S.p.comp (X^2)
 let M:=Ndom
 let H:=δ^4*c+δ^2*S.R^2*b+S.R^4*a
 have i:op a κ (M*H)=0:=by
  have e:M*H=δ^2*(M*(b*S.R^2+c*δ^2))+S.R^4*(a*M):=by
   dsimp only[H]
   ring
  rw[e,op_add,ukk _ _ _ _ (uc9 _) (by
   rw[ulk,show δ.derivative=0 from uif _,zero_pow (by decide)]),
   ukk _ _ _ _ (ufG _) (uku _),op_aM _ _ _ g]
  change op a κ (M*(b*S.R^2+c*δ^2))=0 at f
  rw[f,mul_zero,mul_zero,add_zero]
 obtain ⟨md,μn,_⟩:=ue4
 obtain ⟨A,B,parts⟩:=uAkO (a^3*(M*H)) M κ _ μn md
  (derivative_of_natDegree_zero (Nat.eq_zero_of_le_zero j)) g (by rw[L_mul_cube,i,mul_zero])
 have d (p:K[X]) (hp:p≠0):planeMap p≠0:=
  fun h=> hp ((IsFractionRing.injective K[X] E) (h.trans (map_zero planeMap).symm))
 have an:planeMap a≠0:=d _ D.ucc
 have k:planeMap δ≠0:=d _ (fun h=> S.hp ((uhb _).mp h))
 have l:planeMap M≠0:=d _ (fun h=> μn (C_eq_zero.mp (by
  change Ndom=0 at h
  rw[<- md,h,derivative_zero])))
 refine ⟨planeMap A/(planeMap a*planeMap M*planeMap δ),
  planeMap B/(planeMap a*planeMap M*planeMap δ),?_⟩
 have e:=congrArg planeMap parts
 simp only[map_mul,map_pow,map_add] at e
 rw[(unF S).1]
 simp only[quartic,eval_add,eval_mul,eval_C,eval_pow,eval_X]
 change (planeMap a*(planeMap S.R/planeMap δ)^4 +
   planeMap b*(planeMap S.R/planeMap δ)^2+planeMap c)/planeMap a=_
 calc
  _=(planeMap a^3*(planeMap M*planeMap H)) /
    (planeMap a^4*planeMap M*planeMap δ^4):=by
   simp only[H,map_add,map_mul,map_pow]
   field_simp
   ring
  _=_:=by
   rw[e]
   field_simp
   dsimp only[M]
   ring
private lemma uBXU {D:ubN}(S:ubh D):
  (ueL S).card=S.n2U+S.n3U:=by
 classical
 let s:=(Finset.univ:Finset BinaryIRSProfile.Index).filter fun i=> D.k i=2/\S.isU0 i
 let t:=(Finset.univ:Finset BinaryIRSProfile.Index).filter fun i=> 3<=D.k i/\S.isU0 i
 have g:Disjoint s t:=by
  apply Finset.disjoint_left.mpr;intro i hs ht;have a:=((Finset.mem_filter.mp hs).2).1;have b:=((Finset.mem_filter.mp ht).2).1;omega
 have e:ueL S=s ∪ t:=by
  ext i
  simp only[ueL,planeIndices,Finset.mem_union,s,t,Finset.mem_filter,
   Finset.mem_univ,true_and]
  constructor
  .rintro ⟨hu,hi⟩
   by_cases f:D.k i=2
   .exact Or.inl ⟨f,hu⟩
   .exact Or.inr ⟨by omega,hu⟩
  .rintro (⟨hi,hu⟩ | ⟨hi,hu⟩)<;>exact ⟨hu,by omega⟩
 rw[e,Finset.card_union_of_disjoint g]
 have c:s.card=S.n2U:=by
  unfold n2U;apply congrArg Finset.card;ext i;simp only[s,Finset.mem_filter]
 have d:t.card=S.n3U:=by
  unfold n3U;apply congrArg Finset.card;ext i;simp only[t,Finset.mem_filter]
 rw[c,d]
lemma uCaD {D:ubN}(S:ubh D)(l:7*D.W_F+2097152+8<8*(D.n2+2*D.n3)+3*D.n3+23*wY):
  2*(D.gj 2).natDegree +
   (Ndom*(D.gj 1*S.R^2+D.gj 0*(S.p.comp (X^2))^2)).natDegree<4*(ueL S).card+3*D.n3:=by
 classical
 let δ:=S.p.comp (X^2);let e:=max δ.natDegree (S.R.natDegree-wY);have s:=D.hWF_lo;have j:=S.uAnA;have rd:=uAoi S
 have i:δ.natDegree+S.Q2.natDegree<=2*D.W_F-6*wY:=by
  simpa only[δ,ujX] using j
 have d:(S.R.natDegree-wY)+S.Q2.natDegree<=2*D.W_F-6*wY+1:=by
  omega
 have q:e+S.Q2.natDegree<=2*D.W_F-6*wY+1:=by
  change max δ.natDegree (S.R.natDegree-wY)+S.Q2.natDegree<=_;rw[<- max_add_add_right];exact max_le (i.trans (Nat.le_succ _)) d
 have r:=S.uARA
 have m:4*(D.n2+2*D.n3)<=S.Q2.natDegree+2*(ueL S).card:=by
  rw[uBXU S];omega
 have a:=D.uh3 2;have b:=D.uh3 1;have c:=D.uh3 0;norm_num at a b c
 have o:S.R.natDegree<=wY+e:=by
  have h:S.R.natDegree-wY<=e:=le_max_right _ _;omega
 have k:δ.natDegree<=e:=le_max_left _ _
 have f:(D.gj 1*S.R^2).natDegree<=D.W_F+1-wY+2*e:=by
  exact natDegree_mul_le.trans (by rw[natDegree_pow];omega)
 have g:(D.gj 0*δ^2).natDegree<=D.W_F+1-wY+2*e:=by
  exact natDegree_mul_le.trans (by rw[natDegree_pow];omega)
 have n:(Ndom*(D.gj 1*S.R^2+D.gj 0*δ^2)).natDegree<=2097152+(D.W_F+1-wY+2*e):=by
  refine natDegree_mul_le.trans ?_;rw[udu];exact Nat.add_le_add_left ((natDegree_add_le _ _).trans (max_le f g)) _
 change 2*(D.gj 2).natDegree+(Ndom*(D.gj 1*S.R^2+D.gj 0*δ^2)).natDegree<_;omega
end
section
def uwT (D:ubN):Prop:=
 294297*1000000<=1000000*((D.W_F:ℤ)-5242874)+2378381*(D.n0:ℤ)+1189100*(D.n1:ℤ)-
   1098466*(D.n3:ℤ)-78933*((uby.denominator (D.gj 2)).natDegree:ℤ)
def u1W {D:ubN}(S:ubh D):Prop:=
 ∃ κ:K[X],κ.natDegree<=0/\hasseDeriv 2 Ndom=κ*Ndom.derivative /\
  op (D.gj 2) κ (Ndom*(D.gj 1*S.R^2+D.gj 0*(S.p.comp (X^2))^2))=0
def u9a (D:ubN):Prop:=
 C (Ndom.coeff 1)*(D.gj 2*D.gj 1)=Ndom*(D.gj 2*D.gj 1).derivative
def utS (D:ubN):Prop:=
 ∀ S:ubh D,u1W S\/(S.P0≠0/\¬ u9a D/\D.gj 1≠0/\¬ u1W S)
lemma uCGc {D:ubN}(S:ubh D)(b:utS D)(a:S.P0=0\/u9a D):
  u1W S:=by rcases b S with h|⟨pn,ns,_⟩;{exact h};{exact False.elim (a.elim pn ns)}
lemma uAir {D:ubN}(S:ubh D)(b:utS D)(a:S.P0=0\/u9a D):
  ∃ R T:E,(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2) =
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4:=by obtain ⟨κ,kd,mh,kill⟩:=uCGc S b a;exact uA9i S κ kd mh kill
end
end ProximityPrize.SubmissionBinaryLower.ubQ
namespace ProximityPrize.SubmissionBinaryLower.ubQ
section
open Polynomial udk
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
private lemma uBdo {F:Type*} [Field F] [CharP F 2](a b c p q M v R T d γ:F[X])(l:p^2=(a*c).derivative)(m:q^2=(a*b).derivative)(k:M.derivative=γ^4)(g:a*v^4+b*v^2*d^2+c*d^4=a*M^3*R^4+a*M^4*T^4):
  q*v*d+p*d^2=a*M*(γ*R)^2:=by
 have e:=congrArg (fun U:F[X]=> (a*U).derivative) g
 have i:a*(a*v^4+b*v^2*d^2+c*d^4)=(a*v^2)^2+(a*b)*(v*d)^2+(a*c)*d^4:=by ring
 have j:a*(a*M^3*R^4+a*M^4*T^4)=(a^2*(M^2*M))*R^4+(a*M^2*T^2)^2:=by ring
 change (a*(a*v^4+b*v^2*d^2+c*d^4)).derivative =
  (a*(a*M^3*R^4+a*M^4*T^4)).derivative at e
 rw[i,j] at e
 simp only[derivative_add,derivative_mul (f:=a*b),derivative_mul (f:=a*c),
  derivative_mul (f:=a^2*(M^2*M)),derivative_mul (f:=a^2),derivative_mul (f:=M^2),
  uc9,ufG,zero_mul,mul_zero,zero_add,add_zero,
  k,<- l,<- m] at e
 have n:(q*v*d+p*d^2)^2=(a*M*(γ*R)^2)^2:=by
  rw[add_pow_char _ _ 2];linear_combination e
 exact (sq_eq_sq_iff_eq_or_eq_neg.mp n).elim id (fun h=> h.trans (CharTwo.neg_eq _))
open ubY ubY.ubN ucB ucP
open ueD ubl ucn
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
local notation (priority := high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
lemma u0r {D:ubN}(S:ubh D)(p q:K[X])(y:p^2=(D.gj 2*D.gj 0).derivative)(z:q^2=(D.gj 2*D.gj 1).derivative)(R T:E)(g:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4):
  ∃ γ:K,γ^4=Ndom.coeff 1 /\
   planeMap q*planeValue S+planeMap p=
    planeMap Ndom*planeMap (D.gj 2)*(planeMap (C γ)*R)^2:=by
 let a:=D.gj 2;let b:=D.gj 1;let c:=D.gj 0;let δ:=S.p.comp (X^2);obtain ⟨Nr,Dr,drn,hr⟩:=IsFractionRing.div_surjective K[X] R;obtain ⟨Nt,Dt,dtn,ht⟩:=IsFractionRing.div_surjective K[X] T;let d:=δ*Dr*Dt;let v:=S.R*Dr*Dt;let r:=Nr*δ*Dt;let t:=Nt*δ*Dr
 have i (f:K[X]) (fn:f≠0):planeMap f≠0:=
  fun h=> fn ((IsFractionRing.injective K[X] E) (by simpa using h))
 have l:δ≠0:=fun h=> S.hp ((uhb _).mp h)
 have j:=nonZeroDivisors.ne_zero drn;have k:=nonZeroDivisors.ne_zero dtn;have dn:d≠0:=mul_ne_zero (mul_ne_zero l j) k;have ad:=i d dn;have δn':=i δ l;have aa:=i Dr j;have ab:=i Dt k;have ac:=i a D.ucc
 have o:planeValue S=planeMap v/planeMap d:=by
  change planeMap S.R/planeMap δ=_;simp only[d,v,map_mul];field_simp
 have n:R=planeMap r/planeMap d:=by
  rw[<- hr];simp only[d,r,map_mul];field_simp
 have w:T=planeMap t/planeMap d:=by
  rw[<- ht];simp only[d,t,map_mul];field_simp
 have s:a*v^4+b*v^2*d^2+c*d^4=a*Ndom^3*r^4+a*Ndom^4*t^4:=by
  apply IsFractionRing.injective K[X] E;simp only[map_add,map_mul,map_pow];rw[(unF S).1,o,n,w] at g;simp only[quartic,eval_add,eval_mul,eval_pow,eval_X,eval_C] at g
  change (planeMap a*(planeMap v/planeMap d)^4+planeMap b*(planeMap v/planeMap d)^2+
   planeMap c)/planeMap a=_ at g
  field_simp at g;linear_combination g
 let γ:=(frobEquiv K).symm ((frobEquiv K).symm (Ndom.coeff 1))
 have gamma:γ^4=Ndom.coeff 1:=by
  rw[show (4:ℕ)=2*2 by decide,pow_mul]
  dsimp only[γ];rw[uAFI,uAFI]
 have x:Ndom.derivative=(C γ)^4:=by
  rw[ue4.1,<- map_pow,gamma]
 have e:=uBdo a b c p q Ndom v r t d (C γ) y z x s;have m:=congrArg planeMap e;simp only[map_add,map_mul,map_pow] at m;refine ⟨γ,gamma,?_⟩;rw[o,n];field_simp;linear_combination m
lemma uCZj {D:ubN}(S:ubh D)(p0:S.P0=0)(v:utS D)(p q r:K[X])(k:p^2=(D.gj 2*D.gj 0).derivative)(l:q^2=(D.gj 2*D.gj 1).derivative)(rd:r^2=(D.gj 1*D.gj 0).derivative):
  ∃ T rootK:E,T≠0/\rootK≠0/\rootK=planeMap (D.gj 2)*T^2 /\
   (planeMap p)^2+planeMap q*planeMap r=(planeMap Ndom)^2*rootK^2:=by
 obtain ⟨R,T,normal⟩:=uAir S v (Or.inl p0)
 obtain ⟨γ,_,form⟩:=u0r S p q k l R T normal
 let δ:=S.p.comp (X^2)
 let U:=planeMap (C γ)*R
 let rootK:=planeMap (D.gj 2)*U^2
 have b (f:K[X]) (hn:f≠0):planeMap f≠0:=
  fun z=> hn ((IsFractionRing.injective K[X] E) (by simpa using z))
 have g:=b δ (fun z=> S.hp ((uhb _).mp z))
 have a:planeMap Ndom≠0:=b _ (fun h=> by
  have d:=(ue4.1)
  have x:=ue4.2.1
  rw[h,derivative_zero,coeff_zero,C_0] at d
  exact x (by rw[h,coeff_zero]))
 have y:(planeMap p)^2=planeMap (D.gj 2*D.gj 0).derivative:=by rw[<- map_pow,k]
 have m:(planeMap q)^2=planeMap (D.gj 2*D.gj 1).derivative:=by rw[<- map_pow,l]
 have n:(planeMap r)^2=planeMap (D.gj 1*D.gj 0).derivative:=by rw[<- map_pow,rd]
 have o:planeMap r=planeMap q*(planeValue S)^2:=by
  let s:=(planeMap r+planeMap q*(planeValue S)^2)/(planeMap Ndom)^2
  have e:=uAVL S (planeMap q) (planeMap r) (planeMap Ndom) s a m n rfl
  rw[p0,zero_comp,map_zero] at e
  have zs:=sq_eq_zero_iff.mp ((mul_eq_zero.mp e).resolve_left (mul_ne_zero (pow_ne_zero 3 g)
   (pow_ne_zero 4 a)))
  have h:planeMap r+planeMap q*(planeValue S)^2=0:=
   (div_eq_zero_iff.mp zs).resolve_right (pow_ne_zero 2 a)
  exact (eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _)
 have c:(planeMap p)^2+planeMap q*planeMap r=(planeMap Ndom)^2*rootK^2:=by
  have t:planeMap q*planeValue S+planeMap p=planeMap Ndom*rootK:=by
   dsimp only[rootK,U]
   rw[<- mul_assoc]
   exact form
  calc
   _=(planeMap q*planeValue S+planeMap p)^2:=by rw[o,add_pow_char _ _ 2,mul_pow];ring
   _=_:=by rw[t,mul_pow]
 have i:=u4q S (planeMap p) (planeMap q) (planeMap r) (planeMap Ndom) (rootK^2)
  y m n c.symm
 have qn:=b (S.Q2.comp (X^2)) (fun z=> S.ut9 ((uhb _).mp z))
 have j:rootK≠0:=by
  intro h
  simp only[h,zero_pow (by decide:2≠0),mul_zero] at i
  exact mul_ne_zero (pow_ne_zero 2 g) qn i.symm
 have w:U≠0:=fun h=> j (by simp[rootK,h])
 exact ⟨U,rootK,w,j,rfl,c⟩
end
section
set_option maxHeartbeats 1700000
variable {F:Type*} [Field F] [CharP F 2]
lemma uD2E (a b c p q r v M f O R T lam:F)(e:a≠0)(j:M≠0)(m:a*b=M*f)(n:q^2=lam*f+M*O^2)(i:r=q*v^2)(wr:a*r^2+b*p^2+c*q^2=0)(norm:(q*v+p)^2=lam*M^2*a^2*R^4)(l:(a*v^4+b*v^2+c)/a=M^3*R^4+M^4*T^4):T^4*q^2=R^4*O^2:=by
 let d:=a*v^4+b*v^2+c
 have g:d*q^2=b*(q*v+p)^2:=by
  rw[i,mul_pow,<- pow_mul] at wr;unfold d;rw[add_pow_char _ _ 2,mul_pow];linear_combination wr-CharTwo.two_eq_zero (R:=F)*b*p^2
 have h:d=(M^3*R^4+M^4*T^4)*a:=(div_eq_iff e).mp l
 have o:b*(lam*M^2*a^2*R^4)=a*lam*f*M^3*R^4:=by
  linear_combination (lam*M^2*a*R^4)*m
 rw[norm,o,h] at g
 have k:a*M^4*(T^4*q^2-R^4*O^2)=0:=by
  linear_combination g-a*M^3*R^4*n-CharTwo.two_eq_zero (R:=F)*a*M^4*R^4*O^2
 exact sub_eq_zero.mp ((mul_eq_zero.mp k).resolve_left (mul_ne_zero e (pow_ne_zero 4 j)))
lemma uBVH (a b c q v M g O d e R T:F)(p:a≠0)(w:q≠0)(r:d≠0)(x:e≠0)(on:O≠0)(t:T^4*q^2=R^4*O^2)(f:q/O=(d/e)^4)(n:(a*v^4+b*v^2+c)/a=M^3*R^4+M^4*T^4)(source:g=M*e^8+d^8):
  T=R*e^2/d^2/\c=a*v^4+b*v^2+a*M^3*g*R^4/d^8:=by
 let i:=a*v^4+b*v^2+c;have h:i=(M^3*R^4+M^4*T^4)*a:=(div_eq_iff p).mp n
 have s:q*e^4=O*d^4:=by
  rw[div_pow] at f;field_simp at f;linear_combination f
 have o:q^2*e^8=O^2*d^8:=by
  have e:=congrArg (fun z:F=> z^2) s
  simpa only[mul_pow,<- pow_mul] using e
 have l:(T*d^2)^4=(R*e^2)^4:=by
  apply mul_right_cancel₀ (pow_ne_zero 2 w);linear_combination d^8*t-R^4*o
 have j {u z:F} (eq:u^2=z^2):u=z:=
  (sq_eq_sq_iff_eq_or_eq_neg.mp eq).elim id (fun h=> h.trans (CharTwo.neg_eq _))
 have m:T=R*e^2/d^2:=by
  apply (eq_div_iff (pow_ne_zero 2 r)).mpr;rw[show (4:ℕ)=2*2 by decide,pow_mul,pow_mul] at l
  exact j (j l)
 refine ⟨m,?_⟩
 have k:i=a*M^3*g*R^4/d^8:=by
  rw[h,m,source];field_simp;ring
 dsimp only[i] at k;linear_combination k - CharTwo.two_eq_zero (R:=F)*(a*v^4+b*v^2)
end
end ProximityPrize.SubmissionBinaryLower.ubQ
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ
section
open Polynomial ubY ubY.ubN ucP uef
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
local notation "K" => BinaryIRSProfile.Field
local notation (priority := high) "X" => Polynomial.X
variable {L:Type*} [Field L]
end
section
open Polynomial ubY ubY.ubN ucP
open udk ucB ueD ujA
open ubl ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxRecDepth 5000
set_option maxHeartbeats 1700000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation (priority := high) "X" => Polynomial.X
lemma uABO {D:ubN}(S:ubh D)(c:S.P0=0)(q r M:E)(a:M≠0)(g:q^2=planeMap (D.gj 2*D.gj 1).derivative)(i:r^2=planeMap (D.gj 1*D.gj 0).derivative):r=q*(planeValue S)^2:=by
 let δ:=S.p.comp (X^2)
 have f:planeMap δ≠0:=by
  intro H;have d:δ=0:=(IsFractionRing.injective K[X] E) (by simpa using H)
  exact S.hp ((uhb _).mp d)
 have e:=uAVL S q r M ((r+q*(planeValue S)^2)/M^2) a g i rfl;rw[c,zero_comp,map_zero] at e
 have b:=sq_eq_zero_iff.mp ((mul_eq_zero.mp e).resolve_left
  (mul_ne_zero (pow_ne_zero 3 f) (pow_ne_zero 4 a)))
 have h:=(div_eq_zero_iff.mp b).resolve_right (pow_ne_zero 2 a);exact (eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _)
lemma urZ {D:ubN}(p q r d:K[X])(p2:p^2=(D.gj 2*D.gj 0).derivative)(g:q^2=(D.gj 2*D.gj 1).derivative)(j:r^2=(D.gj 1*D.gj 0).derivative):
  let h:=D.f1.eval d
  (p+q*d)^2=(D.gj 2*h).derivative/\(r+q*d^2)^2=(D.gj 1*h).derivative:=by
 dsimp only;let a:=D.gj 2;let b:=D.gj 1;let c:=D.gj 0
 have i:D.f1.eval d=a*d^4+b*d^2+c:=by
  rw[D.umE,Fin.sum_univ_three];simp[eval_add,eval_mul,eval_C,eval_pow,eval_X,a,b,c];ring
 change p^2=(a*c).derivative at p2;change q^2=(a*b).derivative at g;change r^2=(b*c).derivative at j;constructor
 .rw[i,add_pow_char _ _ 2,mul_pow,p2,g]
  have e:a*(a*d^4+b*d^2+c)=(a*d^2)^2+(a*b)*d^2+a*c:=by ring
  rw[e,derivative_add,derivative_add,uc9,derivative_mul (f:=a*b),
   uc9,mul_zero,add_zero,zero_add]
  ring
 .rw[i,add_pow_char _ _ 2,mul_pow,j,g]
  have e:b*(a*d^4+b*d^2+c)=(a*b)*d^4+(b*d)^2+b*c:=by ring
  rw[e,derivative_add,derivative_add,uc9,derivative_mul (f:=a*b),
   ufG,mul_zero,add_zero,add_zero,<- pow_mul d]
  ring
lemma uAiw {D:ubN}(S:ubh D)(i:I)(g:D.k i<=4)(p q r d:K[X])(h:d.derivative=0)(j:(X-C (BinaryIRSProfile.domain i))^8∣d-C (D.y i))(un:S.R+(S.p.comp (X^2))*d≠0)(p2:p^2=(D.gj 2*D.gj 0).derivative)(t:q^2=(D.gj 2*D.gj 1).derivative)(v:r^2=(D.gj 1*D.gj 0).derivative)(s:p+q*d≠0)(w:r+q*d^2≠0):
  let x:=BinaryIRSProfile.domain i;let n:=(p+q*d).rootMultiplicity x;let o:=(r+q*d^2).rootMultiplicity x;let f:=ord x (planeValue S+planeMap d);let a:=((D.gj 2).rootMultiplicity x:ℤ);let b:=((D.gj 1).rootMultiplicity x:ℤ);let c:=((D.f1.eval d).rootMultiplicity x:ℤ);let k:=(D.k i:ℤ)
  min (a+2*k) (c+max 0 (2*k-4))<=2*(n:ℤ)+f /\
   min (b+2*k) (c+max 0 (2*k-2))<=2*(o:ℤ)+f:=by
 dsimp only;let x:=BinaryIRSProfile.domain i;let δ:=S.p.comp (X^2);let U:=S.R+δ*d;have e:δ≠0:=fun z=> S.hp ((uhb _).mp z)
 have aa:planeMap δ≠0:=fun z=> e ((IsFractionRing.injective K[X] E) (by simpa using z))
 have V:planeValue S+planeMap d=planeMap U/planeMap δ:=by
  change planeMap S.R/planeMap δ+planeMap d=_;simp only[U,map_add,map_mul];field_simp
 obtain ⟨hc,hb,ha⟩:=u0q S i g d h j;obtain ⟨pSq,rSq⟩:=urZ p q r d p2 t v
 have l:=uw6 x (D.gj 2) (D.f1.eval d) U δ (p+q*d)
  (2*D.k i-4) (2*D.k i) un e s pSq ha hc
 have m:=uw6 x (D.gj 1) (D.f1.eval d) U δ (r+q*d^2)
  (2*D.k i-2) (2*D.k i) un e w rSq hb hc
 rw[V];dsimp only[x,planeMap] at l m ⊢;constructor<;>omega
end
end ProximityPrize.SubmissionBinaryLower.ubQ
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubY ubY.ubN ucB
open ucP ueD ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxRecDepth 5200
set_option maxHeartbeats 2000000
local notation (priority := high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
lemma uA9y {D:ubN}(S:ubh D)(p0:S.P0=0)(aa:utS D)(p q r:K[X])(j:p^2=(D.gj 2*D.gj 0).derivative)(k:q^2=(D.gj 2*D.gj 1).derivative)(x:r^2=(D.gj 1*D.gj 0).derivative):
  ∃ R T rootK:E,R≠0/\rootK≠0 /\
   (planeMap p)^2+planeMap q*planeMap r=(planeMap Ndom)^2*rootK^2 /\
   (∃ gamma:K,gamma^4=Ndom.coeff 1/\rootK=planeMap (D.gj 2)*(planeMap (C gamma)*R)^2) /\
   (planeMap (D.gj 2)*(planeValue S)^4+planeMap (D.gj 1)*(planeValue S)^2+planeMap (D.gj 0)) /
    planeMap (D.gj 2)=(planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4 /\
   T^4*(planeMap q)^2=R^4*(rationalOdd (udN D))^2:=by
 let a:=planeMap (D.gj 2)
 let b:=planeMap (D.gj 1)
 let c:=planeMap (D.gj 0)
 let M:=planeMap Ndom
 let f:=udN D
 let O:=rationalOdd f
 let v:=planeValue S
 let lam:=planeMap (C (Ndom.coeff 1))
 have d (P:K[X]) (Pn:P≠0):planeMap P≠0:=
  fun z=> Pn ((IsFractionRing.injective K[X] E) (by simpa using z))
 have an:a≠0:=d _ D.ucc
 have e:M≠0:=d _ (fun z=> by
  have h:=udu
  rw[z,natDegree_zero] at h
  omega)
 obtain ⟨R,T,form⟩:=uAir S aa (Or.inl p0)
 obtain ⟨gamma,gamma4,line⟩:=u0r S p q j k R T form
 let rootK:=a*(planeMap (C gamma)*R)^2
 have n:planeMap q*v+planeMap p=M*rootK:=by
  dsimp only[M,rootK,a,v]
  rw[<- mul_assoc]
  exact line
 have i:(planeMap q)^2=planeMap (D.gj 2*D.gj 1).derivative:=by rw[<- map_pow,k]
 have Pd:(planeMap p)^2=planeMap (D.gj 2*D.gj 0).derivative:=by rw[<- map_pow,j]
 have t:(planeMap r)^2=planeMap (D.gj 1*D.gj 0).derivative:=by rw[<- map_pow,x]
 have l:planeMap r=planeMap q*v^2:=uABO S p0 (planeMap q) (planeMap r) M e i t
 have s:(planeMap p)^2+planeMap q*planeMap r=M^2*rootK^2:=by
  calc
   _=(planeMap q*v+planeMap p)^2:=by rw[l,add_pow_char _ _ 2];ring
   _=_:=by rw[n,mul_pow]
 have w:rootK≠0:=by
  have h:=u4q S (planeMap p) (planeMap q) (planeMap r) M (rootK^2) Pd i t s.symm
  have dd:planeMap (S.p.comp (X^2))≠0:=d _ (fun z=> S.hp ((uhb _).mp z))
  have ab:planeMap (S.Q2.comp (X^2))≠0:=d _ (fun z=> S.ut9 ((uhb _).mp z))
  intro z
  simp only[z,zero_pow (by decide:2≠0),mul_zero] at h
  exact mul_ne_zero (pow_ne_zero 2 dd) ab h.symm
 have Rn:R≠0:=fun h=> w (by simp[rootK,h])
 have o:a*b=M*f:=by
  have mn:planeMap Ndom≠0:=e
  unfold a b M f udN
  rw[map_mul]
  field_simp[mn]
 have y:(planeMap q)^2=lam*f+M*O^2:=by
  rw[i,<- ufU,map_mul]
  change rationalDerivative (a*b)=_
  rw[o,ugO,ufU]
  unfold M lam
  rw[ue4.1]
  rfl
 have wr:a*(planeMap r)^2+b*(planeMap p)^2+c*(planeMap q)^2=0:=by
  simpa only[a,b,c,map_add,map_mul,map_pow,map_zero] using congrArg planeMap
   (uAWM (D.gj 2) (D.gj 1) (D.gj 0) p q r j k x)
 have norm:(planeMap q*v+planeMap p)^2=lam*M^2*a^2*R^4:=by
  have g:(planeMap (C gamma))^4=lam:=by rw[<- map_pow,<- map_pow,gamma4]
  calc
   _=M^2*a^2*(planeMap (C gamma))^4*R^4:=by rw[n];unfold rootK;ring
   _=_:=by rw[g];ring
 have m:(a*v^4+b*v^2+c)/a=M^3*R^4+M^4*T^4:=by
  rw[(unF S).1] at form
  simpa only[quartic,eval_add,eval_mul,eval_X,eval_C,eval_pow] using form
 exact ⟨R,T,rootK,Rn,w,s,⟨gamma,gamma4,rfl⟩,m,
  uD2E a b c (planeMap p) (planeMap q) (planeMap r) v M f O R T lam
   an e o y l wr norm m⟩
lemma uCZn {D:ubN}(S:ubh D)(p0:S.P0=0)(g:utS D)(p q r d e a:K[X])(m:q≠0)(i:d≠0)(j:e≠0)(k:p^2=(D.gj 2*D.gj 0).derivative)(l:q^2=(D.gj 2*D.gj 1).derivative)(n:r^2=(D.gj 1*D.gj 0).derivative)(source:a=Ndom*e^8+d^8)(c:rationalOdd (udN D)≠0)(f:planeMap q/rationalOdd (udN D)=(planeMap d/planeMap e)^4):
  ∃ R T rootK:E,R≠0/\rootK≠0/\T=R*(planeMap e)^2/(planeMap d)^2 /\
   (planeMap p)^2+planeMap q*planeMap r=(planeMap Ndom)^2*rootK^2 /\
   (∃ gamma:K,gamma^4=Ndom.coeff 1/\rootK=planeMap (D.gj 2)*(planeMap (C gamma)*R)^2) /\
   planeMap (D.gj 0)=planeMap (D.gj 2)*(planeValue S)^4+planeMap (D.gj 1)*(planeValue S)^2+
    planeMap (D.gj 2)*(planeMap Ndom)^3*planeMap a*R^4/(planeMap d)^8:=by
 have b (P:K[X]) (Pn:P≠0):planeMap P≠0:=
  fun z=> Pn ((IsFractionRing.injective K[X] E) (by simpa using z))
 obtain ⟨R,T,rootK,Rn,kn,det,shape,form,companion⟩:=uA9y S p0 g p q r k l n
 have h:planeMap a=planeMap Ndom*(planeMap e)^8+(planeMap d)^8:=by
  simpa only[map_add,map_mul,map_pow] using congrArg planeMap source
 obtain ⟨Tf,constant⟩:=uBVH (planeMap (D.gj 2)) (planeMap (D.gj 1))
  (planeMap (D.gj 0)) (planeMap q) (planeValue S) (planeMap Ndom) (planeMap a)
  (rationalOdd (udN D)) (planeMap d) (planeMap e) R T
  (b _ D.ucc) (b _ m) (b _ i) (b _ j) c companion f form h
 exact ⟨R,T,rootK,Rn,kn,Tf,det,shape,constant⟩
structure NativeFlatBetaData {D:ubN} (S:ubh D) (p q r:K[X]) where
 odd_ne:rationalOdd (udN D)≠0
 ratioRoot:E
 ratio_sq:ratioRoot^2=planeMap q/rationalOdd (udN D)
 ratio_flat:rationalDerivative ratioRoot=0
 d:K[X]
 e:K[X]
 source:K[X]
 d_ne:d≠0
 e_ne:e≠0
 coprime:IsCoprime d e
 ratio_form:ratioRoot=(planeMap d/planeMap e)^2
 source_form:source=Ndom*e^8+d^8
 source_derivative:source.derivative=C (Ndom.coeff 1)*e^8
 source_squarefree:Squarefree source
 degree_d:d.natDegree=262144+e.natDegree
 degree_source:8*e.natDegree+1<= source.natDegree
 wronskian_form:planeMap q=(rationalOdd (udN D)/(planeMap e)^4)*(planeMap d)^4
 coefficient_form:planeMap (C (Ndom.coeff 1))*udN D=
  (rationalOdd (udN D)/(planeMap e)^4)^2*planeMap source
 degree_wronskian:(q.natDegree:ℤ)=1048576+
  spatialDegree (rationalOdd (udN D)/(planeMap e)^4)+4*e.natDegree
 R:E
 T:E
 rootK:E
 R_ne:R≠0
 rootK_ne:rootK≠0
 T_form:T=R*(planeMap e)^2/(planeMap d)^2
 determinant:(planeMap p)^2+planeMap q*planeMap r=(planeMap Ndom)^2*rootK^2
 rootK_form: ∃ gamma:K,gamma^4=Ndom.coeff 1/\rootK=planeMap (D.gj 2)*(planeMap (C gamma)*R)^2
 centre:planeMap r=planeMap q*(planeValue S)^2
 quartic_value:planeMap (D.gj 0)=planeMap (D.gj 2)*(planeValue S)^4+planeMap (D.gj 1)*(planeValue S)^2+
  planeMap (D.gj 2)*(planeMap Ndom)^3*planeMap source*R^4/(planeMap d)^8
lemma NativeFlatBetaData.degree_rootK {D:ubN} {S:ubh D} {p q r:K[X]}(data:NativeFlatBetaData S p q r):
  spatialDegree data.rootK=((D.gj 2).natDegree:ℤ)+2*spatialDegree data.R:=by
 obtain ⟨gamma,gc,shape⟩:=data.rootK_form;have b:gamma≠0:=fun h=> ue4.2.1 (by rw[<-gc,h,zero_pow (by decide)])
 have a (P:K[X]) (hn:P≠0):planeMap P≠0:=
  fun z=> hn ((IsFractionRing.injective K[X] E) (by simpa using z))
 have g:=a _ (C_ne_zero.mpr b)
 rw[shape,uc8 (a _ D.ucc) (pow_ne_zero 2 (mul_ne_zero g data.R_ne)),
  udA (mul_ne_zero g data.R_ne),uc8 g data.R_ne,
  spatialDegree_algebraMap,spatialDegree_algebraMap,natDegree_C,Nat.cast_zero,zero_add,Nat.cast_ofNat]
lemma NativeFlatBetaData.degree_coefficient_source {D:ubN} {S:ubh D} {p q r:K[X]}(data:NativeFlatBetaData S p q r)(i:D.gj 1≠0):
  ((D.gj 2).natDegree:ℤ)+(D.gj 1).natDegree-2097152=
   2*spatialDegree (rationalOdd (udN D)/(planeMap data.e)^4)+data.source.natDegree:=by
 let b:=rationalOdd (udN D)/(planeMap data.e)^4
 have a (P:K[X]) (hn:P≠0):planeMap P≠0:=
  fun z=> hn ((IsFractionRing.injective K[X] E) (by simpa using z))
 have f:planeMap Ndom≠0:=a _ (fun h=> by have n:=udu;rw[h,natDegree_zero] at n;omega)
 have j:Ndom.coeff 1≠0:=ue4.2.1
 have l:data.source≠0:=by
  intro z;have d:=data.source_derivative;rw[z,derivative_zero] at d;exact mul_ne_zero (C_ne_zero.mpr j) (pow_ne_zero 8 data.e_ne) d.symm
 have g:=mul_ne_zero D.ucc i;have k:udN D≠0:=div_ne_zero (a _ g) f;have c:b≠0:=div_ne_zero data.odd_ne (pow_ne_zero 4 (a _ data.e_ne));have e:=congrArg spatialDegree data.coefficient_form
 change spatialDegree (planeMap (C (Ndom.coeff 1))*udN D)=
  spatialDegree (b^2*planeMap data.source) at e
 rw[uc8 (a _ (C_ne_zero.mpr j)) k,uc8 (pow_ne_zero 2 c) (a _ l),
  udA c,spatialDegree_algebraMap,spatialDegree_algebraMap,natDegree_C,Nat.cast_zero,zero_add] at e
 unfold udN at e
 rw[ufz (a _ g) f,spatialDegree_algebraMap,spatialDegree_algebraMap,natDegree_mul D.ucc i,
  udu] at e
 change _=2*spatialDegree b+data.source.natDegree;norm_num only[Nat.cast_add,Nat.cast_ofNat] at e;exact e
lemma uCae {D:ubN}(S:ubh D) {p q r:K[X]}(a:E)(b:a≠0)(g:(planeMap p)^2+planeMap q*planeMap r=(planeMap Ndom)^2*a^2)(p2:p^2=(D.gj 2*D.gj 0).derivative)(i:q^2=(D.gj 2*D.gj 1).derivative)(l:r^2=(D.gj 1*D.gj 0).derivative):
  2*spatialDegree a+2*2097152=((S.p.comp (X^2)).natDegree:ℤ)+S.Q2.natDegree:=by
 have c (P:K[X]) (hn:P≠0):planeMap P≠0:=
  fun z=> hn ((IsFractionRing.injective K[X] E) (by simpa using z))
 have e:planeMap Ndom≠0:=c _ (fun h=> by have n:=udu;rw[h,natDegree_zero] at n;omega)
 have f:planeMap (S.p.comp (X^2))≠0:=c _ (fun z=> S.hp ((uhb _).mp z))
 have j:planeMap (S.Q2.comp (X^2))≠0:=c _ (fun z=> S.ut9 ((uhb _).mp z))
 have k:=u4q S (planeMap p) (planeMap q) (planeMap r) (planeMap Ndom) (a^2)
  (by rw[<-map_pow,p2]) (by rw[<-map_pow,i]) (by rw[<-map_pow,l]) g.symm
 have d:=congrArg spatialDegree k
 rw[uc8 (pow_ne_zero 4 e) (pow_ne_zero 2 (pow_ne_zero 2 b)),
  udA e,udA (pow_ne_zero 2 b),udA b,
  uc8 (pow_ne_zero 2 f) j,udA f,spatialDegree_algebraMap,
  spatialDegree_algebraMap,spatialDegree_algebraMap,udu,ujX S.p,
  ujX S.Q2] at d
 rw[ujX S.p];norm_num only[Nat.cast_ofNat,Nat.cast_mul] at d;omega
lemma NativeFlatBetaData.uBkw {D:ubN} {S:ubh D} {p q r:K[X]}(data:NativeFlatBetaData S p q r)(p2:p^2=(D.gj 2*D.gj 0).derivative)(a:q^2=(D.gj 2*D.gj 1).derivative)(b:r^2=(D.gj 1*D.gj 0).derivative):
  2*spatialDegree data.rootK+2*2097152=((S.p.comp (X^2)).natDegree:ℤ)+S.Q2.natDegree:=
 uCae S data.rootK data.rootK_ne data.determinant p2 a b
lemma uCa1 {D:ubN}(S:ubh D)(p0:S.P0=0)(g:D.gj 1≠0)(j:utS D)(c:D.W_F+1-5*wY+2*(D.n0+D.n1)<531402)(p q r:K[X])(s:p^2=(D.gj 2*D.gj 0).derivative)(a:q^2=(D.gj 2*D.gj 1).derivative)(i:r^2=(D.gj 1*D.gj 0).derivative):
  (∃ u:E,udN D=u^2) \/
   rationalDerivative (planeMap q*rationalOdd (udN D))≠0 \/
   (∃ L:E,L^2=planeMap q/rationalOdd (udN D)/\rationalDerivative L≠0) \/
   Nonempty (NativeFlatBetaData S p q r):=by
 by_cases h:rationalDerivative (udN D)=0
 .exact Or.inl ((uh9 _).mp h)
 have b:rationalOdd (udN D)≠0:=fun z=> h (by simp[rationalDerivative,z])
 by_cases f:rationalDerivative (planeMap q*rationalOdd (udN D))=0
 .obtain ⟨L,ratio⟩:=uAk4 (planeMap q) (rationalOdd (udN D)) b f
  by_cases flat:rationalDerivative L=0
  .obtain ⟨d,e,src,dn,en,cop,ratioForm,srcForm,srcDer,srcSF,dd,sd,qf,ff,degreeq⟩:=
    uCZo g c q a h L ratio flat
   have l:planeMap q/rationalOdd (udN D)=(planeMap d/planeMap e)^4:=by
    rw[<- ratio,ratioForm,<- pow_mul]
   have t:q≠0:=fun z=> uAGj g c (by rw[<- a,z,zero_pow (by decide)])
   obtain ⟨R,T,rootK,Rn,Kn,TForm,det,kForm,ceq⟩:=uCZn S p0 j
    p q r d e src t dn en s a i srcForm b l
   have m:planeMap Ndom≠0:=fun z=> by
    have e:=IsFractionRing.injective K[X] E (show planeMap Ndom=planeMap 0 by simpa using z)
    have h:=udu;rw[e,natDegree_zero] at h;omega
   have n:(planeMap q)^2=planeMap (D.gj 2*D.gj 1).derivative:=by rw[<- map_pow,a]
   have o:(planeMap r)^2=planeMap (D.gj 1*D.gj 0).derivative:=by rw[<- map_pow,i]
   have k:=uABO S p0 (planeMap q) (planeMap r) (planeMap Ndom) m n o
   exact Or.inr (Or.inr (Or.inr ⟨⟨b,L,ratio,flat,d,e,src,dn,en,cop,ratioForm,srcForm,
    srcDer,srcSF,dd,sd,qf,ff,degreeq,R,T,rootK,Rn,Kn,TForm,det,kForm,k,ceq⟩⟩))
  .exact Or.inr (Or.inr (Or.inl ⟨L,ratio,flat⟩))
 .exact Or.inr (Or.inl f)
lemma uCa2 {D:ubN}(S:ubh D)(p0:S.P0=0)(o:D.gj 1≠0)(c:utS D)(k:D.W_F+1-5*wY+2*(D.n0+D.n1)<531402)(p q r:K[X])(g:p^2=(D.gj 2*D.gj 0).derivative)(i:q^2=(D.gj 2*D.gj 1).derivative)(j:r^2=(D.gj 1*D.gj 0).derivative):
  (∃ u:E,udN D=u^2) \/
   (∃ L:E,L^2=planeMap q/rationalOdd (udN D)/\rationalDerivative L≠0) \/
   Nonempty (NativeFlatBetaData S p q r):=by
 by_cases a:rationalDerivative (udN D)=0
 .exact Or.inl ((uh9 _).mp a)
 let O:=rationalOdd (udN D);have f:O≠0:=fun z=> a (by change O^2=0;rw[z,zero_pow (by decide)])
 obtain ⟨R,T,_,Rn,_,_,_,_,companion⟩:=uA9y S p0 c p q r g i j;change T^4*(planeMap q)^2=R^4*O^2 at companion
 have t:T≠0:=by
  intro z;rw[z,zero_pow (by decide),zero_mul] at companion
  exact mul_ne_zero (pow_ne_zero 4 Rn) (pow_ne_zero 2 f) companion.symm
 let L:=R/T
 have ratio:L^2=planeMap q/O:=by
  have b:(L^2)^2=(planeMap q/O)^2:=by
   unfold L;rw[<-pow_mul,div_pow,div_pow];field_simp;linear_combination -companion
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp b).elim id (fun h=> h.trans (CharTwo.neg_eq _))
 by_cases d:rationalDerivative L=0
 .right;right
  have m:=(div_eq_iff f).mp ratio.symm;have n:planeMap q*O=(L*O)^2:=by rw[m,mul_pow];ring
  have l:=(uh9 _).mpr ⟨L*O,n⟩
  rcases uCa1 S p0 o c k p q r g i j with
   b | bad | ⟨L',ratio',nonflat⟩ | data
  .exact (a ((uh9 _).mpr b)).elim
  .exact (bad l).elim
  .change L'^2=planeMap q/O at ratio'
   have s:=ratio'.trans ratio.symm;have e:=(sq_eq_sq_iff_eq_or_eq_neg.mp s).elim id (fun h=> h.trans (CharTwo.neg_eq _))
   exact (nonflat (e.symm ▸ d)).elim
  .exact data
 .exact Or.inr (Or.inl ⟨L,ratio,d⟩)
end ProximityPrize.SubmissionBinaryLower.ubQ
end
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubY ubY.ubN
open ucB ucP ueD ubl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxRecDepth 5200
set_option maxHeartbeats 1800000
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
local notation (priority := high) "X" => Polynomial.X
lemma uCa4 {D:ubN}(S:ubh D)(p0:S.P0=0)(ab:utS D)(p q r:K[X])(qn:q≠0)(p2:p^2=(D.gj 2*D.gj 0).derivative)(l:q^2=(D.gj 2*D.gj 1).derivative)(m:r^2=(D.gj 1*D.gj 0).derivative)(aa:rationalDerivative (udN D)=0):
  ∃ R rootK:E,R≠0/\rootK≠0 /\
   (planeMap q)^2=planeMap (C (Ndom.coeff 1))*udN D /\
   (D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2)=(planeMap Ndom)^3*R^4 /\
   planeMap r=planeMap q*(planeValue S)^2 /\
   (planeMap p)^2+planeMap q*planeMap r=(planeMap Ndom)^2*rootK^2 /\
   (∃ gamma:K,gamma^4=Ndom.coeff 1/\rootK=planeMap (D.gj 2)*(planeMap (C gamma)*R)^2):=by
 let a:=planeMap (D.gj 2)
 let b:=planeMap (D.gj 1)
 let c:=planeMap (D.gj 0)
 let M:=planeMap Ndom
 let f:=udN D
 let v:=planeValue S
 let lam:=planeMap (C (Ndom.coeff 1))
 have d (P:K[X]) (Pn:P≠0):planeMap P≠0:=
  fun z=> Pn ((IsFractionRing.injective K[X] E) (by simpa using z))
 have an:a≠0:=d _ D.ucc
 have t:planeMap Ndom≠0:=d _ (fun z=> by
  have h:=udu
  rw[z,natDegree_zero] at h
  omega)
 have Qn:=d _ qn
 obtain ⟨U,rootK,Un,kn,rootForm,det⟩:=uCZj S p0 ab p q r p2 l m
 let gamma:=((frobeniusEquiv K 2).symm^[2]) (Ndom.coeff 1)
 have j:gamma^4=Ndom.coeff 1:=iterate_frobeniusEquiv_symm_pow_p_pow K 2 _ 2
 have gn:gamma≠0:=fun z=> ue4.2.1 (by rw[<-j,z,zero_pow (by decide)])
 have x:=d _ (C_ne_zero.mpr gn)
 let R:=U/planeMap (C gamma)
 have UR:U=planeMap (C gamma)*R:=by unfold R;rw[mul_comm,div_mul_cancel₀ U x]
 have Rn:R≠0:=div_ne_zero Un x
 have s:rootK=a*(planeMap (C gamma)*R)^2:=by rw[<-UR];exact rootForm
 have w:(planeMap q)^2=planeMap (D.gj 2*D.gj 1).derivative:=by rw[<-map_pow,l]
 have Rd:(planeMap r)^2=planeMap (D.gj 1*D.gj 0).derivative:=by rw[<-map_pow,m]
 have i:planeMap r=planeMap q*v^2:=uABO S p0 (planeMap q) (planeMap r) M t w Rd
 have y:planeMap q*v+planeMap p=M*rootK:=by
  have k:(planeMap q*v+planeMap p)^2=(M*rootK)^2:=by
   rw[add_pow_char _ _ 2,mul_pow,mul_pow]
   rw[i] at det
   change planeMap p^2+planeMap q*(planeMap q*v^2)=M^2*rootK^2 at det
   linear_combination det
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp k).elim id (fun h=> h.trans (CharTwo.neg_eq _))
 have n:a*b=M*f:=by
  unfold a b M f udN
  rw[map_mul]
  field_simp[t]
 have o:(planeMap q)^2=lam*f:=by
  rw[w,<-ufU,map_mul]
  change rationalDerivative (a*b)=_
  rw[n,ugO]
  change rationalDerivative (planeMap Ndom)*f+M*rationalDerivative (udN D)=_
  rw[ufU,ue4.1,aa,mul_zero,add_zero]
 have wr:a*(planeMap r)^2+b*(planeMap p)^2+c*(planeMap q)^2=0:=by
  simpa only[a,b,c,map_add,map_mul,map_pow,map_zero] using congrArg planeMap
   (uAWM (D.gj 2) (D.gj 1) (D.gj 0) p q r p2 l m)
 have norm:(planeMap q*v+planeMap p)^2=lam*M^2*a^2*R^4:=by
  have g:(planeMap (C gamma))^4=lam:=by rw[<-map_pow,<-map_pow,j]
  calc
   _=M^2*a^2*(planeMap (C gamma))^4*R^4:=by rw[y,s];ring
   _=_:=by rw[g];ring
 have e:(a*v^4+b*v^2+c)*(planeMap q)^2=b*(planeMap q*v+planeMap p)^2:=by
  rw[i,mul_pow,<-pow_mul] at wr
  rw[add_pow_char _ _ 2,mul_pow]
  linear_combination wr-CharTwo.two_eq_zero (R:=E)*b*(planeMap p)^2
 have k:a*v^4+b*v^2+c=a*M^3*R^4:=by
  apply mul_right_cancel₀ (pow_ne_zero 2 Qn)
  rw[e,norm,o]
  linear_combination (a*lam*M^2*R^4)*n
 refine ⟨R,rootK,Rn,kn,o,?_,i,det,⟨gamma,j,s⟩⟩
 rw[(unF S).1]
 simp only[quartic,eval_add,eval_mul,eval_X,eval_C,eval_pow]
 change (a*v^4+b*v^2+c)/a=M^3*R^4
 rw[k]
 field_simp[an]
