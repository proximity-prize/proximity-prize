import ProximityPrize.SubmissionBinaryLower.FourthClosure73
import ProximityPrize.SubmissionBinaryLower.FourthResidual64
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthDrop47
set_option Elab.async false
set_option linter.all false
section UnitGroupOfFourthPanel47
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
set_option maxRecDepth 8500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:Mt}
section
noncomputable def low (D:Mt):Finset I:=Finset.univ.filter (fun i=>D.k i<2)
noncomputable def off (S:Ra D):Finset I:=
 Finset.univ.filter (fun i=>2<=D.k i/\i ∉ DzL S)
noncomputable def loc (A:Finset I):K[X]:=∏ i∈A,(X-C (BinaryIRSProfile.domain i))
theorem udS (A:Finset I):loc A≠0:=
 Finset.prod_ne_zero_iff.mpr fun _ _=>X_sub_C_ne_zero _
theorem AXZ (A:Finset I):(loc A).natDegree=A.card:=by
 unfold loc
 rw[natDegree_prod _ _ (fun i _=>X_sub_C_ne_zero (BinaryIRSProfile.domain i))]
 simp
private theorem L7 {J:Type*} [Fintype J] [DecidableEq J] (k:J->ℕ):
  (Finset.univ.filter fun i=>k i<2).card=
   (Finset.univ.filter fun i=>k i=0).card+(Finset.univ.filter fun i=>k i=1).card:=by
 let s:=Finset.univ.filter fun i=>k i=0
 let t:=Finset.univ.filter fun i=>k i=1
 have he:(Finset.univ.filter fun i=>k i<2)=s ∪ t:=by ext i;simp[s,t];omega
 have hd:Disjoint s t:=by
  refine Finset.disjoint_left.mpr ?_
  intro i hi hj
  have:=(Finset.mem_filter.mp hi).2
  have:=(Finset.mem_filter.mp hj).2
  omega
 rw[he];exact Finset.card_union_of_disjoint hd
theorem Bjm (D:Mt):(low D).card=D.n0+D.n1:=by
 unfold low Mt.n0 Mt.n1
 exact L7 D.k
theorem C6C (S:Ra D):
  LY=loc (low D)*loc (off S)*loc (ueL S):=by
 have hd:Disjoint (low D) (off S):=by
  refine Finset.disjoint_left.mpr ?_
  intro i hi hj
  exact not_lt.mpr (Finset.mem_filter.mp hj).2.1 (Finset.mem_filter.mp hi).2
 have hf:Disjoint (low D ∪ off S) (ueL S):=by
  refine Finset.disjoint_left.mpr ?_
  intro i hi hj
  obtain ⟨hm,hk⟩:=Finset.mem_filter.mp hj
  rcases Finset.mem_union.mp hi with a|a
  .exact not_lt.mpr hk (Finset.mem_filter.mp a).2
  .exact (Finset.mem_filter.mp a).2.2 hm
 have he:(Finset.univ:Finset I)=(low D ∪ off S) ∪ ueL S:=by
  ext i
  by_cases h:i∈DzL S<;>by_cases q:2<=D.k i<;>
   simp[ueL,low,off,h,q]<;>omega
 unfold LY loc
 rw[he,Finset.prod_union hf,Finset.prod_union hd]
theorem EHS (S:Ra D):
  (low D).card+(off S).card+(ueL S).card=2097152:=by
 have h:=udu
 rw[C6C S,natDegree_mul (mul_ne_zero (udS _) (udS _)) (udS _),
  natDegree_mul (udS _) (udS _),AXZ,AXZ,AXZ] at h
 exact h
theorem umV {P:K[X]} (A:Finset I) (k:ℕ)
  (div:∀ i∈A,(X-C (BinaryIRSProfile.domain i))^k∣P):(loc A)^k∣P:=by
 unfold loc
 rw[<-Finset.prod_pow]
 apply Finset.prod_dvd_of_coprime
 .intro i _ j _ hij
  apply IsCoprime.pow
  let x:=BinaryIRSProfile.domain i
  let y:=BinaryIRSProfile.domain j
  have hn:y-x≠0:=sub_ne_zero.mpr (fun h=>hij (BinaryIRSProfile.domain.injective h.symm))
  refine ⟨C (y-x)⁻¹,-C (y-x)⁻¹,?_⟩
  change C (y-x)⁻¹*(X-C x)+ -C (y-x)⁻¹*(X-C y)=1
  calc
   _=C (y-x)⁻¹*C (y-x):=by rw[map_sub];ring
   _=1:=by rw[<-map_mul,inv_mul_cancel₀ hn,map_one]
 .exact div
theorem BYm (i:I) (A:Finset I) (hi:i∈A):
  X-C (BinaryIRSProfile.domain i)∣loc A:=
 Finset.dvd_prod_of_mem _ hi
theorem LKK (D:Mt):
  ∃ m:K[X],D.gj 1*(loc (low D))^2=LY*m:=by
 have eq:LY=loc Finset.univ:=rfl
 rw[eq]
 change loc Finset.univ∣D.gj 1*(loc (low D))^2
 rw[<-pow_one (loc Finset.univ)]
 apply umV
 intro i _
 rw[pow_one]
 by_cases hi:D.k i<2
 .exact dvd_mul_of_dvd_right (dvd_pow (BYm i _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)) (by decide)) _
 .apply dvd_mul_of_dvd_left
  simpa only [pow_one] using (pow_dvd_pow (X-C (BinaryIRSProfile.domain i)) (by omega:1<=2*D.k i-3)).trans
   (ujA.ul2 (D:=D) i)
end
section
theorem DoB (D:Mt) (i:I):
  (X-C (BinaryIRSProfile.domain i))^(2*D.k i-1)∣
   D.gj 2*(C (D.y i))^4+D.gj 1*(C (D.y i))^2+D.gj 0:=by
 set x:=BinaryIRSProfile.domain i
 set y:=D.y i
 have Itq:D.f1.eval (C y)=D.gj 2*(C y)^4+D.gj 1*(C y)^2+D.gj 0:=by
  rw[D.umE,Fin.sum_univ_three]
  simp[eval_add,eval_mul,eval_C,eval_pow,eval_X]
  ring
 have shift:(D.f1.eval (C y)).comp (C x+X)=(VZ x y D.f1).coeff 0:=by
  rw[coeff_zero_eq_eval_zero]
  unfold VZ
  rw[eval_comp,eval_add,eval_C,eval_X,add_zero]
  have e:=(Polynomial.eval_map_apply (f:=compRingHom (C x+X)) (p:=D.f1) (C y)).symm
  simpa only [coe_compRingHom,C_comp] using e
 rw[<-Itq]
 apply uum _ x _
 intro j hj
 rw[shift]
 exact (D.unm i).2 j 0 (by omega)
private theorem GAL (a b c δ R M κ:K[X]) (x y:K)
  (hκ:hasseDeriv 2 M=κ*M.derivative) (flat:δ.derivative=0)
  (dom:M.eval x=0) (ADK:(X-C x)∣a) (mid:(X-C x)^2∣b)
  (root:(X-C x)^4∣a*(C y)^4+b*(C y)^2+c):
  (X-C x)^3∣op a κ (M*(b*R^2+c*δ^2))/\
  (R.eval x=δ.eval x*y->(X-C x)^7∣op a κ (M*(b*R^2+c*δ^2))):=by
 let ℓ:=X-C x
 have ln:ℓ≠0:=X_sub_C_ne_zero _
 have D8r:ℓ∣b:=(dvd_pow_self _ (by decide:(2:ℕ)≠0)).trans mid
 have low:ℓ∣c:=by
  have d:=dvd_sub ((dvd_pow_self ℓ (by decide:(4:ℕ)≠0)).trans root)
   (dvd_add (dvd_mul_of_dvd_left ADK ((C y)^4)) (dvd_mul_of_dvd_left D8r ((C y)^2)))
  rwa [add_sub_cancel_left] at d
 obtain ⟨A,ha⟩:∃ A,a=ℓ*A:=ADK
 obtain ⟨B,hb⟩:∃ B,b=ℓ*B:=D8r
 obtain ⟨G,hc⟩:∃ G,c=ℓ*G:=low
 have mb:ℓ∣B:=by
  rw[hb,pow_two] at mid
  exact (mul_dvd_mul_iff_left ln).mp mid
 have rc:ℓ^3∣A*(C y)^4+B*(C y)^2+G:=by
  apply (mul_dvd_mul_iff_left ln).mp
  rw[mul_add,mul_add,<-mul_assoc,<-mul_assoc ℓ B,<-ha,<-hb,<-hc,<-pow_succ']
  exact root
 rw[ha,hb,hc,show M*(ℓ*B*R^2+ℓ*G*δ^2)=ℓ*(M*(B*R^2+G*δ^2)) by ring,
  ujV.u0w]
 refine ⟨dvd_mul_right _ _,fun on=>?_⟩
 rw[show (7:ℕ)=3+4 by decide,pow_add]
 exact mul_dvd_mul dvd_rfl (u42 A B G δ R M κ hκ flat x y dom on
  (dvd_iff_isRoot.mp mb) rc)
private theorem Jsg {J:Type*} [Fintype J] [DecidableEq J] (G:Finset J) (k:J->ℕ):
  (∑ i,((if i∈G then 4 else 0)+(if 3<=k i then 3 else 0)))=
   4*G.card+3*(Finset.univ.filter fun i=>3<=k i).card:=by
 have ge:Finset.univ.filter (fun i=>i∈G)=G:=by ext;simp
 rw[Finset.sum_add_distrib,<-Finset.sum_filter,<-Finset.sum_filter,ge,
  Finset.sum_const,Finset.sum_const,smul_eq_mul,smul_eq_mul]
 ring
noncomputable def BMH (S:Ra D) (κ:K[X]):K[X]:=
 op (D.gj 2) κ (LY*(D.gj 1*S.R^2+D.gj 0*(S.p.comp (X^2))^2))
theorem Myk (S:Ra D) (κ:K[X])
  (hκ:hasseDeriv 2 LY=κ*LY.derivative)
  (i:I) (three:3<=D.k i):
  (X-C (BinaryIRSProfile.domain i))^((if i∈ueL S then 4 else 0)+3)∣BMH S κ:=by
 let a:=D.gj 2
 let b:=D.gj 1
 let c:=D.gj 0
 let δ:=S.p.comp (X^2)
 let G:=ueL S
 have rb:=DoB D i
 have md:=ujA.ul2 (D:=D) i
 have ad:(X-C (BinaryIRSProfile.domain i))∣a:=by
  simpa only [pow_one] using (pow_dvd_pow _ (by omega:1<=2*D.k i-5)).trans (D.utB i)
 have dd:=GAL a b c δ S.R LY κ (BinaryIRSProfile.domain i) (D.y i) hκ
  (uif _) (ujw i) ad
  ((pow_dvd_pow _ (by omega:2<=2*D.k i-3)).trans md)
  ((pow_dvd_pow _ (by omega:4<=2*D.k i-1)).trans rb)
 by_cases good:i∈G
 .simp only[if_pos (show i∈ueL S from good)]
  exact dd.2 (uvu S (Finset.mem_filter.mp good).1)
 .simp only[if_neg (show i∉ueL S from good)]
  exact dd.1
theorem My8 (S:Ra D) (κ:K[X])
  (hκ:hasseDeriv 2 LY=κ*LY.derivative)
  (pn:BMH S κ≠0):∃ E:K[X],E≠0/\
   BMH S κ=loc (ueL S)^4*E/\3*D.n3<=E.natDegree:=by
 let a:=D.gj 2
 let b:=D.gj 1
 let c:=D.gj 0
 let δ:=S.p.comp (X^2)
 let G:=ueL S
 let H:=LY*(b*S.R^2+c*δ^2)
 let P:=op a κ H
 let w (i:I):=(if i∈G then 4 else 0)+(if 3<=D.k i then 3 else 0)
 have dv (i:I) (_:i∈(Finset.univ:Finset I)):
   (X-C (BinaryIRSProfile.domain i))^(w i)∣P:=by
  have rb:=DoB D i
  have md:=ujA.ul2 (D:=D) i
  by_cases three:3<=D.k i
  .have ad:(X-C (BinaryIRSProfile.domain i))∣a:=by
    simpa only [pow_one] using (pow_dvd_pow _ (by omega:1<=2*D.k i-5)).trans (D.utB i)
   have dd:=GAL a b c δ S.R LY κ (BinaryIRSProfile.domain i) (D.y i) hκ
    (uif _) (ujw i) ad
    ((pow_dvd_pow _ (by omega:2<=2*D.k i-3)).trans md)
    ((pow_dvd_pow _ (by omega:4<=2*D.k i-1)).trans rb)
   by_cases good:i∈G
   .simp only[w,if_pos good,if_pos three]
    exact dd.2 (uvu S (Finset.mem_filter.mp good).1)
   .simp only[w,if_neg good,if_pos three]
    exact dd.1
  by_cases good:i∈G
  .obtain ⟨on,high⟩:=Finset.mem_filter.mp good
   have bd:(X-C (BinaryIRSProfile.domain i))∣b:=by
    simpa only [pow_one] using (pow_dvd_pow _ (by omega:1<=2*D.k i-3)).trans md
   simp only[w,if_pos good,if_neg three]
   exact u42 a b c δ S.R LY κ hκ (uif _)
    (BinaryIRSProfile.domain i) (D.y i) (ujw i) (uvu S on)
    (dvd_iff_isRoot.mp bd) ((pow_dvd_pow _ (by omega:3<=2*D.k i-1)).trans rb)
  .simp[w,good,three]
 have low:=utE Finset.univ BinaryIRSProfile.domain
  BinaryIRSProfile.domain.injective P pn w dv
 have eq:∑ i,w i=4*G.card+3*D.n3:=by
  unfold Mt.n3
  exact Jsg G D.k
 rw[eq] at low
 have Hrm:(loc G)^4∣P:=by
  apply umV
  intro i hi
  have d:=dv i (Finset.mem_univ _)
  have h:4<=w i:=by simp[w,hi]
  exact (pow_dvd_pow _ h).trans d
 obtain ⟨E,he⟩:=Hrm
 have en:E≠0:=by
  intro hh
  apply pn
  change P=0
  rw[he,hh,mul_zero]
 refine ⟨E,en,he,?_⟩
 rw[he,natDegree_mul (pow_ne_zero _ (udS _)) en,natDegree_pow,AXZ] at low
 exact Nat.le_of_add_le_add_left low
end
section
private theorem LL {D:Mt} (S:Ra D):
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
noncomputable def cost (D:Mt):ℕ:=D.Mg+1-5*wY
noncomputable def delta (S:Ra D):=S.p.comp (X^2)
noncomputable def A9D (S:Ra D):ℕ:=
 S.R.natDegree-(delta S).natDegree-wY
theorem uiH (S:Ra D):delta S≠0:=
 fun h=>S.hp ((uhb _).mp h)
theorem Aiy (D:Mt):
  (D.gj 2).natDegree<=cost D/\(D.gj 1).natDegree<=cost D+2*wY/\
  (D.gj 0).natDegree<=cost D+4*wY:=by
 have a:=D.uh3 2
 have b:=D.uh3 1
 have c:=D.uh3 0
 norm_num at a b c
 unfold cost
 omega
theorem HTK (S:Ra D):
  (delta S).natDegree+A9D S+S.Q2.natDegree+1<=4*wY+2*cost D:=by
 have lo:=D.ARc
 have pd:=S.JsQ
 have rd:=Ms5 S
 unfold cost A9D delta
 rw[ujX]
 lia
theorem RhP (S:Ra D):
  4*(D.n2+2*D.n3)<=S.Q2.natDegree+2*(ueL S).card:=by
 rw[LL]
 have eq:=S.H9y
 omega
theorem M4O (S:Ra D) (κ E:K[X]) (kd:κ.natDegree<=0)
  (en:E≠0) (he:BMH S κ=loc (ueL S)^4*E) (eh:3*D.n3<=E.natDegree)
  (sh:1000*cost D+1278*(D.n0+D.n1)<=317876000+1210*D.n3):
  CdY (cost D) (loc (low D)).natDegree D.n3 (delta S).natDegree
   (loc (off S)).natDegree (A9D S) E.natDegree/\
  (E.natDegree:ℤ)<=2*((D.gj 2).natDegree:ℤ)+cost D-2097156+
   2*((delta S).natDegree+2*(((loc (low D)).natDegree:ℤ)+(loc (off S)).natDegree)+A9D S):=by
 have ns:=D.BMA
 have ls:=EHS S
 rw[Bjm] at ls
 have ql:=RhP S
 have sd:=HTK S
 have af:=Aiy D
 let e:=(delta S).natDegree+A9D S
 have dr:S.R.natDegree<=wY+e:=by unfold e A9D;omega
 have dd:(delta S).natDegree<=e:=Nat.le_add_right _ _
 have tp:(D.gj 1*S.R^2).natDegree<=4*wY+cost D+2*e:=by
  refine natDegree_mul_le.trans ?_
  rw[natDegree_pow];omega
 have tq:(D.gj 0*(delta S)^2).natDegree<=4*wY+cost D+2*e:=by
  refine natDegree_mul_le.trans ?_
  rw[natDegree_pow];omega
 let J:=LY*(D.gj 1*S.R^2+D.gj 0*(delta S)^2)
 have dj:J.natDegree<=2097152+(4*wY+cost D+2*e):=by
  apply natDegree_mul_le.trans
  rw[udu]
  exact Nat.add_le_add_left ((natDegree_add_le _ _).trans (max_le tp tq)) _
 have od:=EqB (D.gj 2) κ J (D.gj 2).natDegree J.natDegree le_rfl kd le_rfl
 change (BMH S κ).natDegree<=_ at od
 rw[he,natDegree_mul (pow_ne_zero _ (udS _)) en,natDegree_pow,AXZ] at od
 rw[AXZ,AXZ,Bjm]
 norm_num[ubl.N] at ns
 norm_num[wY] at sd dj
 unfold e at dj
 exact ⟨⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩,by omega⟩
end
section
theorem OuP (S:Ra D) (p q r:K[X])
  (pn:S.P0=0) (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative):
  ∃ P:K[X],P≠0/\P^2=p^2+q*r/\P^4=(delta S)^2*(S.Q2.comp (X^2))/\
   r*(delta S)^2=q*S.R^2/\q*S.R=delta S*(P+p):=by
 obtain ⟨ab,ac,bc⟩:=uuj S
 have pq:=p2.trans ac
 have qq:=q2.trans ab
 have rq:=r2.trans bc
 have z:r*(delta S)^2=q*S.R^2:=by
  have eq:=ICo S
  rw[pn,zero_comp] at eq
  have v:=congrArg (fun x=>delta S*x) eq
  change delta S*0=delta S*((delta S)^4*S.M10.comp (X^2)+S.R^4*S.M21.comp (X^2)) at v
  have vv:(r*(delta S)^2+q*S.R^2)^2=0:=by
   rw[add_pow_char _ _ 2,mul_pow,mul_pow,rq,qq]
   unfold delta at*
   linear_combination -v
  exact (eq_neg_of_add_eq_zero_left (sq_eq_zero_iff.mp vv)).trans (CharTwo.neg_eq _)
 have dn:=uiH S
 have div:delta S∣q*S.R:=by
  apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:2≠0)).mp
  use q*r
  calc
   _=q*(q*S.R^2):=by ring
   _=_:=by rw[<-z];ring
 obtain ⟨U,hu⟩:=div
 have uu:U^2=q*r:=by
  apply mul_left_cancel₀ (pow_ne_zero 2 dn)
  rw[<-mul_pow,<-hu]
  calc
   _=q*(q*S.R^2):=by ring
   _=_:=by rw[<-z];ring
 let P:=U+p
 have dp:P^2=p^2+q*r:=by rw[show P=U+p from rfl,add_pow_char _ _ 2,uu,add_comm]
 have L5:P^4=(delta S)^2*S.Q2.comp (X^2):=by
  rw[show (4:ℕ)=2*2 from rfl,pow_mul,dp,add_pow_char _ _ 2,mul_pow,pq,qq,rq,Mrz]
  unfold delta;ring
 have v0:P≠0:=by
  intro hp
  have v:(delta S)^2*S.Q2.comp (X^2)≠0:=
   mul_ne_zero (pow_ne_zero 2 dn) (fun h=>S.ut9 ((uhb _).mp h))
  exact v (by rw[<-L5,hp,zero_pow (by decide)])
 refine ⟨P,v0,dp,L5,z,?_⟩
 rw[hu,show P+p=U from by unfold P;rw[add_assoc,CharTwo.add_self_eq_zero,add_zero]]
noncomputable def BvE (a b c δ R:K[X]):K[X]:=a*R^4+b*δ^2*R^2+c*δ^4
theorem OoW (a b c δ R p q r P:K[X]) (p2:p^2=(a*c).derivative)
  (q2:q^2=(a*b).derivative) (r2:r^2=(b*c).derivative)
  (z:r*δ^2=q*R^2) (dp:P^2=p^2+q*r):
  q^2*BvE a b c δ R=b*δ^4*P^2:=by
 have syz:a*r^2+c*q^2=b*p^2:=by
  rw[p2,q2,r2,derivative_mul,derivative_mul,derivative_mul]
  linear_combination (b.derivative*a*c)*CharTwo.two_eq_zero (R:=K[X])
 unfold BvE
 rw[dp]
 calc
  _=a*(q*R^2)^2+b*δ^2*q*(q*R^2)+c*q^2*δ^4:=by ring
  _=(a*r^2+c*q^2)*δ^4+b*δ^4*q*r:=by rw[<-z];ring
  _=_:=by rw[syz];ring
end
section
theorem LHX (S:Ra D):
  (loc (off S)*loc (ueL S))^4*(loc (off S))^4∣S.Q2.comp (X^2):=by
 let G:=ueL S
 let O:=off S
 let w (i:I):=(if i∈O then 8 else 0)+(if i∈G then 4 else 0)
 have he:(∏ i:I,(X-C (BinaryIRSProfile.domain i))^w i)=
   (loc O*loc G)^4*(loc O)^4:=by
  have Gzt:Finset.univ.filter (fun i=>i∈O)=O:=by ext;simp
  have FRX:Finset.univ.filter (fun i=>i∈G)=G:=by ext;simp
  simp only[w,pow_add,Finset.prod_mul_distrib]
  have pi (x:K[X]) (h:Prop) [Decidable h] (k:ℕ):
    x^(if h then k else 0)=(if h then x^k else 1):=by split<;>simp
  simp only[pi]
  rw[<-Finset.prod_filter,<-Finset.prod_filter,Gzt,FRX,Finset.prod_pow,Finset.prod_pow]
  unfold loc;ring
 rw[<-he]
 apply Finset.prod_dvd_of_coprime
 .intro i _ j _ hij
  apply IsCoprime.pow
  let x:=BinaryIRSProfile.domain i
  let y:=BinaryIRSProfile.domain j
  have hn:y-x≠0:=sub_ne_zero.mpr (fun h=>hij (BinaryIRSProfile.domain.injective h.symm))
  refine ⟨C (y-x)⁻¹,-C (y-x)⁻¹,?_⟩
  change C (y-x)⁻¹*(X-C x)+ -C (y-x)⁻¹*(X-C y)=1
  calc
   _=C (y-x)⁻¹*C (y-x):=by rw[map_sub];ring
   _=1:=by rw[<-map_mul,inv_mul_cancel₀ hn,map_one]
 intro i _
 by_cases out:i∈O
 .obtain ⟨hi,hn⟩:=(Finset.mem_filter.mp out).2
  have ng:i∉G:=fun h=>hn (Finset.mem_filter.mp h).1
  have no:¬S.BLZ i:=fun h=>hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  have d:=(u03 _ _ _).mpr (S.IDC i no)
  apply (pow_dvd_pow _ _).trans d
  simp[w,out,ng]
  split_ifs<;>omega
 by_cases inn:i∈G
 .have hi:=(Finset.mem_filter.mp inn).2
  have d:=(u03 _ _ _).mpr (S.Jqn i)
  apply (pow_dvd_pow _ _).trans d
  simp[w,out,inn]
  split_ifs<;>omega
 simp[w,out,inn]
theorem OkC (S:Ra D) (P:K[X]) (np:P≠0)
  (dp:P^4=(delta S)^2*(S.Q2.comp (X^2))):
  ∃ B:K[X],B≠0/\P=loc (off S)*loc (ueL S)*B/\
   delta S*(loc (off S))^2∣B^2/\
   2*B.natDegree+5+A9D S<=2*cost D+2*(loc (low D)).natDegree:=by
 let G:=loc (ueL S)
 let O:=loc (off S)
 have L6:O*G≠0:=mul_ne_zero (udS _) (udS _)
 obtain ⟨Zq,hz⟩:=LHX S
 rw[hz] at dp
 have div:O*G∣P:=by
  apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:4≠0)).mp
  rw[dp];exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
 obtain ⟨B,hb⟩:=div
 have bn:B≠0:=right_ne_zero_of_mul (hb ▸ np:O*G*B≠0)
 refine ⟨B,bn,hb,?_,?_⟩
 .apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:2≠0)).mp
  use Zq
  apply mul_left_cancel₀ (pow_ne_zero 4 L6)
  change (O*G)^4*(B^2)^2=(O*G)^4*((delta S*O^2)^2*Zq)
  calc
   _=P^4:=by rw[hb];ring
   _=_:=by rw[dp];unfold O G;ring
 .rw[<-hz] at dp
  have n:(delta S)^2*(S.Q2.comp (X^2))≠0:=dp ▸ pow_ne_zero 4 np
  have dg:=congrArg natDegree dp
  rw[natDegree_pow,natDegree_mul (left_ne_zero_of_mul n) (right_ne_zero_of_mul n),
   natDegree_pow,ujX,hb,natDegree_mul L6 bn] at dg
  unfold O G at dg
  rw[natDegree_mul (udS _) (udS _),AXZ,AXZ] at dg
  have sf:=HTK S
  norm_num[wY] at sf
  have ls:=EHS S
  rw[AXZ];omega
end
section
theorem SOp (S:Ra D):
  (loc (ueL S))^4*(loc (off S))^2∣S.P0.comp (X^2):=by
 let G:=ueL S
 let O:=off S
 let w (i:I):=(if i∈O then 2 else 0)+(if i∈G then 4 else 0)
 have he:(∏ i:I,(X-C (BinaryIRSProfile.domain i))^w i)=
   (loc G)^4*(loc O)^2:=by
  have Gzt:Finset.univ.filter (fun i=>i∈O)=O:=by ext;simp
  have FRX:Finset.univ.filter (fun i=>i∈G)=G:=by ext;simp
  simp only[w,pow_add,Finset.prod_mul_distrib]
  have pi (x:K[X]) (h:Prop) [Decidable h] (k:ℕ):
    x^(if h then k else 0)=(if h then x^k else 1):=by split<;>simp
  simp only[pi]
  rw[<-Finset.prod_filter,<-Finset.prod_filter,Gzt,FRX,Finset.prod_pow,Finset.prod_pow]
  unfold loc;ring
 rw[<-he]
 apply Finset.prod_dvd_of_coprime
 .intro i _ j _ hij
  apply IsCoprime.pow
  let x:=BinaryIRSProfile.domain i
  let y:=BinaryIRSProfile.domain j
  have hn:y-x≠0:=sub_ne_zero.mpr (fun h=>hij (BinaryIRSProfile.domain.injective h.symm))
  refine ⟨C (y-x)⁻¹,-C (y-x)⁻¹,?_⟩
  change C (y-x)⁻¹*(X-C x)+ -C (y-x)⁻¹*(X-C y)=1
  calc
   _=C (y-x)⁻¹*C (y-x):=by rw[map_sub];ring
   _=1:=by rw[<-map_mul,inv_mul_cancel₀ hn,map_one]
 intro i _
 by_cases out:i∈O
 .obtain ⟨hi,hn⟩:=(Finset.mem_filter.mp out).2
  have ng:i∉G:=fun h=>hn (Finset.mem_filter.mp h).1
  have no:¬S.BLZ i:=fun h=>hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  have d:=(u03 _ _ _).mpr (S.R9z i no)
  apply (pow_dvd_pow _ _).trans d
  simp[w,out,ng]
  split_ifs<;>omega
 by_cases inn:i∈G
 .have hi:=(Finset.mem_filter.mp inn).2
  have d:=(u03 _ _ _).mpr (S.R9y i (Finset.mem_filter.mp (Finset.mem_filter.mp inn).1).2)
  apply (pow_dvd_pow _ _).trans d
  simp[w,out,inn]
  split_ifs<;>omega
 simp[w,out,inn]
theorem M5l (S:Ra D) (p q r:K[X])
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative)
  (r2:r^2=(D.gj 1*D.gj 0).derivative):
  ∃ C0:K[X],C0≠0/\p^2+q*r=delta S*loc (ueL S)^2*loc (off S)^4*C0/\
   C0.natDegree+(delta S).natDegree+2*(loc (off S)).natDegree+A9D S+5<=
     2*cost D+2*(loc (low D)).natDegree:=by
 obtain ⟨ab,ac,bc⟩:=uuj S
 have hh:(p^2+q*r)^2=(delta S)^2*S.Q2.comp (X^2):=by
  rw[add_pow_char _ _ 2,mul_pow,p2,q2,r2,ab,ac,bc]
  unfold delta Ra.Q2
  rw[add_comp,mul_comp,pow_comp]
  ring
 have dn:=uiH S
 have Qn:S.Q2.comp (X^2)≠0:=mt (uhb _).mp S.ut9
 have kn:p^2+q*r≠0:=by
  intro h
  rw[h,zero_pow (by decide:2≠0)] at hh
  exact mul_ne_zero (pow_ne_zero _ dn) Qn hh.symm
 obtain ⟨B,hb⟩:=LHX S
 have div:delta S*loc (ueL S)^2*loc (off S)^4∣p^2+q*r:=by
  apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:2≠0)).mp
  use B
  rw[hh,hb]
  ring
 obtain ⟨C0,hc⟩:=div
 have cn:=right_ne_zero_of_mul (hc ▸ kn:delta S*loc (ueL S)^2*loc (off S)^4*C0≠0)
 refine ⟨C0,cn,hc,?_⟩
 have h:=congrArg natDegree hh
 have g:=udS (ueL S)
 have o:=udS (off S)
 rw[hc,natDegree_pow,natDegree_mul (mul_ne_zero (mul_ne_zero dn (pow_ne_zero _ g)) (pow_ne_zero _ o)) cn,
  natDegree_mul (mul_ne_zero dn (pow_ne_zero _ g)) (pow_ne_zero _ o),
  natDegree_mul dn (pow_ne_zero _ g),natDegree_pow,natDegree_pow,
  natDegree_mul (pow_ne_zero _ dn) Qn,natDegree_pow,ujX,AXZ,AXZ] at h
 have ls:=EHS S
 have sf:=HTK S
 norm_num[wY] at sf
 rw[AXZ,AXZ];omega
theorem SeH (S:Ra D) (q:K[X]) (q2:q^2=(D.gj 2*D.gj 1).derivative):
  (q^2*S.R).natDegree<=(delta S).natDegree+3*wY+2*cost D:=by
 have h1:=uk2 S 1
 have h2:=uk2 S 2
 rw[derivative_mul] at h1 h2
 have eq:q^2*S.R=delta S*(D.gj 2*(D.Pj 1).comp (X^2)+D.gj 1*(D.Pj 2).comp (X^2)):=by
  rw[q2,derivative_mul];unfold delta
  linear_combination D.gj 2*h1+D.gj 1*h2-CharTwo.two_eq_zero (R:=K[X])*D.gj 2*D.gj 1*S.R.derivative
 rw[eq]
 have aa:=Aiy D
 have lo:=D.ARc
 have a1:=D.ulA 1
 have a2:=D.ulA 2
 norm_num at a1 a2
 apply natDegree_mul_le.trans
 rw[add_assoc]
 refine Nat.add_le_add le_rfl ?_
 apply (natDegree_add_le _ _).trans
 apply max_le<;>apply natDegree_mul_le.trans<;>rw[ujX]<;>unfold cost at*<;>omega
theorem SyK (S:Ra D) (q r Δ:K[X]) (p0:S.P0≠0)
  (dd:Δ^2=delta S) (q2:q^2=(D.gj 2*D.gj 1).derivative)
  (r2:r^2=(D.gj 1*D.gj 0).derivative):
  ∃ Z0:K[X],Z0≠0/\r*(delta S)^2+q*S.R^2=Δ*loc (ueL S)^2*loc (off S)*Z0/\
   2*Z0.natDegree+2097158<=2*cost D+3*((delta S).natDegree+A9D S)+
    4*(loc (low D)).natDegree+2*(loc (off S)).natDegree:=by
 obtain ⟨ab,ac,bc⟩:=uuj S
 have hh:(r*(delta S)^2+q*S.R^2)^2=delta S*S.P0.comp (X^2):=by
  rw[add_pow_char _ _ 2,mul_pow,mul_pow,q2,r2,ab,bc,ICo]
  unfold delta;ring
 have dn:=uiH S
 have K6:Δ≠0:=by
  intro h;apply dn
  rw[<-dd,h,zero_pow (by decide:2≠0)]
 have pn:S.P0.comp (X^2)≠0:=mt (uhb _).mp p0
 have an:r*(delta S)^2+q*S.R^2≠0:=by
  intro h
  rw[h,zero_pow (by decide:2≠0)] at hh
  exact mul_ne_zero dn pn hh.symm
 obtain ⟨B,hb⟩:=SOp S
 have div:Δ*loc (ueL S)^2*loc (off S)∣r*(delta S)^2+q*S.R^2:=by
  apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:2≠0)).mp
  use B
  rw[hh,hb,<-dd]
  ring
 obtain ⟨Z0,hz⟩:=div
 have zn:=right_ne_zero_of_mul (hz ▸ an:Δ*loc (ueL S)^2*loc (off S)*Z0≠0)
 refine ⟨Z0,zn,hz,?_⟩
 have a1:2*(r*(delta S)^2).natDegree<=6*wY+2*cost D+4*(delta S).natDegree:=by
  have d:=natDegree_mul_le (p:=r) (q:=(delta S)^2)
  rw[natDegree_pow] at d
  have e:(r^2).natDegree<=(D.gj 1).natDegree+(D.gj 0).natDegree:=by
   rw[r2]
   exact (natDegree_derivative_le _).trans ((Nat.sub_le _ 1).trans natDegree_mul_le)
  rw[natDegree_pow] at e
  have aa:=Aiy D
  omega
 have a2:2*(q*S.R^2).natDegree<=6*wY+2*cost D+4*(delta S).natDegree+3*A9D S:=by
  have eq:(q*S.R^2)^2=(q^2*S.R)*S.R^3:=by ring
  have d:=natDegree_mul_le (p:=q^2*S.R) (q:=S.R^3)
  rw[<-eq,natDegree_pow,natDegree_pow] at d
  have c:=SeH S q q2
  unfold A9D
  omega
 have h:=natDegree_add_le (r*(delta S)^2) (q*S.R^2)
 have g:=udS (ueL S)
 have o:=udS (off S)
 rw[hz,natDegree_mul (mul_ne_zero (mul_ne_zero K6 (pow_ne_zero _ g)) o) zn,
  natDegree_mul (mul_ne_zero K6 (pow_ne_zero _ g)) o,
  natDegree_mul K6 (pow_ne_zero _ g),natDegree_pow,AXZ,AXZ] at h
 have d2:=congrArg natDegree dd
 rw[natDegree_pow] at d2
 have ls:=EHS S
 norm_num[wY] at a1 a2
 rw[AXZ,AXZ];omega
end
section
private theorem LC (a κ J:K[X]):
  L κ (a^3*J)=a*op a κ J:=by
 unfold L op
 rw[show a^3=a^2*a by ring]
 simp only[unR,ulk,derivative_mul,uc9,zero_mul,zero_add]
 ring
theorem LVa (κ M f g:K[X]) (mh:hasseDeriv 2 M=κ*M.derivative):
  L κ (f^2+M*g^2)=f.derivative^2+M*g.derivative^2:=by
 unfold L
 simp only[map_add,unR,ulk,derivative_mul,uc9,mh,
  zero_mul,mul_zero,zero_add,add_zero]
 linear_combination κ*M.derivative*g^2*CharTwo.two_eq_zero (R:=K[X])
theorem Msq (κ M a b c δ R Q:K[X]) (μ:K)
  (mh:hasseDeriv 2 M=κ*M.derivative) (dd:δ.derivative=0):
  L κ (C μ*a^3*M*BvE a b c δ R*Q^4)=
   C μ*Q^4*δ^2*a*op a κ (M*(b*R^2+c*δ^2)):=by
 rw[show C μ*a^3*M*BvE a b c δ R*Q^4=a^3*((C μ*Q^4)*(M*BvE a b c δ R)) by ring,
  LC,ukk _ _ _ _ (by simp[derivative_mul,ufG]) (by
   simp[unR,hasseDeriv_C,uku]),
  show M*BvE a b c δ R=δ^2*(M*(b*R^2+c*δ^2))+R^4*(a*M) by unfold BvE;ring,
  op_add,ukk _ _ _ _ (uc9 _) (by rw[ulk,dd];simp),
  ukk _ _ _ _ (ufG _) (uku _),Cyi _ _ _ mh]
 ring
theorem Mq6 (M a b q m lo:K[X]) (μ:K) (md:M.derivative=C μ)
  (mm:b*lo^2=M*m) (q2:q^2=(a*b).derivative):
  ∃ g:K[X],g^2=(a*m).derivative/\(q*lo)^2=C μ*a*m+M*g^2:=by
 obtain ⟨g,hg⟩:=(uiP _).mp (ukK (a*m))
 refine ⟨g,hg.symm,?_⟩
 have eq:=congrArg derivative (show a*b*lo^2=M*(a*m) by rw[mul_assoc,mm];ring)
 rw[derivative_mul,uc9,mul_zero,add_zero,<-q2,derivative_mul,md,hg] at eq
 rw[mul_pow,eq,mul_assoc (C μ)]
theorem STh (a M m Q g G O lo δ B b c R:K[X]) (μ:K)
  (sm:M=lo*O*G) (qq:Q^2=C μ*a*m+M*g^2)
  (ff:Q^2*BvE a b c δ R=M*m*δ^4*(O*G*B)^2):
  C μ*a^3*M*BvE a b c δ R*Q^4=
  ((δ*O*G*Q)^2*(a*lo*B))^2+M*((δ*O*G)^2*(a*lo*B*g*Q))^2:=by
 have qt:C μ*a*m=Q^2+M*g^2:=by rw[qq,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 calc
  _=C μ*a^3*M*Q^2*(Q^2*BvE a b c δ R):=by ring
  _=(C μ*a*m)*a^2*M^2*δ^4*(O*G*B)^2*Q^2:=by rw[ff];ring
  _=_:=by rw[qt,sm];ring
noncomputable def EZi (δ O a lo B:K[X]):K[X]:=δ*O^2*(a*lo*B).derivative
noncomputable def Frw (δ O a lo B g Q:K[X]):K[X]:=δ*O^2*(a*lo*B*g*Q).derivative
theorem SLF (κ M a b c δ R Q E G O lo B g m:K[X]) (μ:K)
  (mh:hasseDeriv 2 M=κ*M.derivative) (dd:δ.derivative=0)
  (dn:δ≠0) (gn:G≠0) (sm:M=lo*O*G) (qq:Q^2=C μ*a*m+M*g^2)
  (ff:Q^2*BvE a b c δ R=M*m*δ^4*(O*G*B)^2)
  (oe:op a κ (M*(b*R^2+c*δ^2))=G^4*E):
  C μ*a*E*Q^4=Q^4*(EZi δ O a lo B)^2+M*(Frw δ O a lo B g Q)^2:=by
 have v:=congrArg (L κ) (STh a M m Q g G O lo δ B b c R μ sm qq ff)
 rw[Msq _ _ _ _ _ _ _ _ _ mh dd,oe,LVa _ _ _ _ mh,
  derivative_mul,uc9,zero_mul,zero_add] at v
 have fp (x y:K[X]):(x^2*y).derivative=x^2*y.derivative:=by
  rw[derivative_mul,uc9,zero_mul,zero_add]
 rw[fp] at v
 apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 dn) (pow_ne_zero 4 gn))
 unfold EZi Frw
 linear_combination v
theorem OeP (δ O a lo B:K[X]) (dd:δ.derivative=0):
  (EZi δ O a lo B).derivative=0:=by
 unfold EZi
 rw[derivative_mul,ukK,derivative_mul,dd,uc9]
 simp
theorem LIj (M a Q H Jy E:K[X]) (μ:K) (mn:μ≠0)
  (md:M.derivative=C μ) (qn:Q≠0)
  (eq:C μ*a*E*Q^4=Q^4*H^2+M*Jy^2) (yd:Jy.derivative=0):
  ∃ J:K[X],Jy=Q^2*J/\J^2=(a*E).derivative/\
   J.derivative=0/\C μ*a*E=H^2+M*J^2:=by
 have cn:C μ≠0:=C_ne_zero.mpr mn
 have e:(Q^2)^2*(a*E).derivative=Jy^2:=by
  rw[mul_assoc (C μ) a E] at eq
  have d:=congrArg derivative eq
  simp only[map_add,derivative_mul,derivative_C,uc9,ufG,
   md,zero_mul,mul_zero,add_zero,zero_add] at d
  apply mul_left_cancel₀ cn
  rw[derivative_mul]
  linear_combination d
 have div:=(UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:2≠0)).mp
  (show (Q^2)^2∣Jy^2 from ⟨_,e.symm⟩)
 obtain ⟨J,hj⟩:=div
 rw[hj,mul_pow] at e
 rw[hj,derivative_mul,uc9,zero_mul,zero_add] at yd
 refine ⟨J,hj,(mul_left_cancel₀ (pow_ne_zero 2 (pow_ne_zero 2 qn)) e).symm,
  (mul_eq_zero.mp yd).resolve_left (pow_ne_zero 2 qn),?_⟩
 apply mul_right_cancel₀ (pow_ne_zero 4 qn)
 rw[eq,hj]
 ring
end
section
attribute [local irreducible] LY
theorem O3E (a b c δ R p q r:K[X]) (p2:p^2=(a*c).derivative)
  (q2:q^2=(a*b).derivative) (r2:r^2=(b*c).derivative):
  q^2*BvE a b c δ R=a*(r*δ^2+q*R^2)^2+b*δ^2*(p*δ+q*R)^2:=by
 have syz:a*r^2+c*q^2=b*p^2:=by
  rw[p2,q2,r2,derivative_mul,derivative_mul,derivative_mul]
  linear_combination (b.derivative*a*c)*CharTwo.two_eq_zero (R:=K[X])
 unfold BvE
 rw[add_pow_char _ _ 2,add_pow_char _ _ 2]
 linear_combination δ^4*syz-a*r^2*δ^4*CharTwo.two_eq_zero (R:=K[X])
theorem Om2 (S:Ra D) (q Δ:K[X])
  (dd:Δ^2=delta S) (q2:q^2=(D.gj 2*D.gj 1).derivative):Δ∣q:=by
 apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:2≠0)).mp
 rw[dd,q2,(uuj S).1]
 exact dvd_mul_right _ _
theorem LXg (A:Finset I) (P:K[X]) (h:loc A∣P^2):loc A∣P:=by
 rw[<-pow_one (loc A)]
 apply umV
 intro i hi
 rw[pow_one]
 have v:=dvd_iff_isRoot.mp ((BYm i A hi).trans h)
 rw[IsRoot,eval_pow] at v
 exact dvd_iff_isRoot.mpr (sq_eq_zero_iff.mp v)
theorem M5k (Δ δ G p q q1 r R C0 Z0:K[X]) (A:Finset I)
  (dn:Δ≠0) (gn:G≠0) (dd:Δ^2=δ) (dq:q=Δ*q1)
  (kz:p^2+q*r=δ*G^2*loc A^4*C0)
  (az:r*δ^2+q*R^2=Δ*G^2*loc A*Z0):
  ∃ B:K[X],p*δ+q*R=Δ*G*loc A*B/\loc A*B^2=q1*Z0+δ^2*loc A^3*C0:=by
 have t:(p*δ+q*R)^2=(Δ*G)^2*(loc A*(q1*Z0+δ^2*loc A^3*C0)):=by
  calc
   _=q*(r*δ^2+q*R^2)+δ^2*(p^2+q*r):=by
    rw[add_pow_char _ _ 2]
    linear_combination -q*r*δ^2*CharTwo.two_eq_zero (R:=K[X])
   _=_:=by rw[az,kz,dq,<-dd];ring
 have div:Δ*G∣p*δ+q*R:=
  (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:2≠0)).mp ⟨_,t⟩
 obtain ⟨V,hv⟩:=div
 rw[hv,mul_pow] at t
 have tv:=mul_left_cancel₀ (pow_ne_zero 2 (mul_ne_zero dn gn)) t
 obtain ⟨B,hb⟩:=LXg A V ⟨_,tv⟩
 refine ⟨B,by rw[hv,hb];ring,?_⟩
 apply mul_left_cancel₀ (udS A)
 rw[<-tv,hb];ring
theorem SyL (Δ δ G p q q1 r R C0 Z0:K[X]) (A:Finset I)
  (dn:Δ≠0) (gn:G≠0) (dd:Δ^2=δ) (dq:q=Δ*q1)
  (kz:p^2+q*r=δ*G^2*loc A^4*C0)
  (az:r*δ^2+q*R^2=Δ*G^2*loc A*Z0) (O L:K[X]) (ho:O=loc A):
  (q*L*Δ*L*O*Z0).derivative=δ^3*L^2*O^4*C0.derivative:=by
 obtain ⟨B,_,eq⟩:=M5k Δ δ G p q q1 r R C0 Z0 A dn gn dd dq kz az
 have hv:q*L*Δ*L*O*Z0=(Δ*L*O*B)^2+(Δ^3*L*O^2)^2*C0:=by
  rw[dq,ho]
  rw[<-dd] at eq
  linear_combination -Δ^2*L^2*loc A*eq-Δ^6*L^2*loc A^4*C0*CharTwo.two_eq_zero (R:=K[X])
 rw[hv,map_add,uc9,derivative_mul,uc9,<-dd]
 ring
end
section
theorem S7X (M a b c δ R q Q q1 G O lo B g m Δ C0 Z0:K[X]) (μ γ:K)
  (mg:γ^2=μ) (dd:Δ^2=δ) (sm:M=lo*O*G) (mm:b*lo^2=M*m)
  (ql:Q=q*lo) (qd:q=Δ*q1) (qq:Q^2=C μ*a*m+M*g^2)
  (zz:O*B^2=q1*Z0+δ^2*O^3*C0)
  (ff:q^2*BvE a b c δ R=a*(Δ*G^2*O*Z0)^2+b*δ^2*(Δ*G*O*B)^2):
  C μ*a^3*M*BvE a b c δ R*Q^4=
  (G^2*δ*(Q*O)^2*(a*Δ*lo*B))^2+
  M*(G^2*δ*(C γ*a^2*lo^2*(O^2*B^2+δ^2*O^4*C0)+(a*g*O^2*Δ*lo*B*Q)))^2:=by
 have qt:C μ*a*m=Q^2+M*g^2:=by rw[qq,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have z:O^2*B^2+δ^2*O^4*C0=O*q1*Z0:=by
  have d:q1*Z0=O*B^2+δ^2*O^3*C0:=by rw[zz,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  linear_combination -O*d
 have eq:Q^2*BvE a b c δ R=
   lo^2*a*(Δ*G^2*O*Z0)^2+M*m*δ^2*(Δ*G*O*B)^2:=by
  rw[ql,mul_pow,<-mm]
  linear_combination lo^2*ff
 have hγ:(C γ)^2=C μ:=by rw[<-map_pow,mg]
 have hq:Q=Δ*q1*lo:=by rw[ql,qd]
 have split:C μ*a^4*lo^2*(Δ*G^2*O*Z0)^2*Q^2=
    (G^2*δ)^2*(C γ*a^2*lo^2*(O*q1*Z0))^2:=by
  rw[hq,<-dd]
  linear_combination -((G^2*Δ^2)^2*(a^2*lo^2*(O*q1*Z0))^2)*hγ
 rw[z,mul_pow (G^2*δ),add_pow_char _ _ 2]
 calc
  _=C μ*a^3*M*Q^2*(Q^2*BvE a b c δ R):=by ring
  _=M*(C μ*a^4*lo^2*(Δ*G^2*O*Z0)^2*Q^2)+
   (C μ*a*m)*a^2*M^2*Q^2*δ^2*(Δ*G*O*B)^2:=by rw[eq];ring
  _=_:=by rw[split,qt,sm];ring
theorem S7W (κ M a b c δ R q Q q1 E G O lo B g m Δ C0 Z0:K[X]) (μ γ:K)
  (mn:μ≠0) (md:M.derivative=C μ) (mh:hasseDeriv 2 M=κ*M.derivative)
  (mg:γ^2=μ) (dd:Δ^2=δ) (dn:δ≠0) (gn:G≠0) (qn:Q≠0) (sm:M=lo*O*G)
  (mm:b*lo^2=M*m) (ql:Q=q*lo) (qd:q=Δ*q1) (qq:Q^2=C μ*a*m+M*g^2)
  (zz:O*B^2=q1*Z0+δ^2*O^3*C0)
  (ff:q^2*BvE a b c δ R=a*(Δ*G^2*O*Z0)^2+b*δ^2*(Δ*G*O*B)^2)
  (oe:op a κ (M*(b*R^2+c*δ^2))=G^4*E):
  ∃ J:K[X],C γ*a^2*δ^2*lo^2*O^4*C0.derivative+(a*g*O^2*Δ*lo*B*Q).derivative=Q^2*J/\
   J^2=(a*E).derivative/\J.derivative=0/\
   C μ*a*E=(O^2*(a*Δ*lo*B).derivative)^2+M*J^2:=by
 let V:=C γ*a^2*lo^2*(O^2*B^2+δ^2*O^4*C0)+(a*g*O^2*Δ*lo*B*Q)
 have vd:V.derivative=C γ*a^2*δ^2*lo^2*O^4*C0.derivative+(a*g*O^2*Δ*lo*B*Q).derivative:=by
  unfold V
  rw[map_add,derivative_mul,map_add]
  have h:(C γ*a^2*lo^2).derivative=0:=by simp[derivative_mul,uc9]
  have h':(O^2*B^2).derivative=0:=by simp[derivative_mul,uc9]
  rw[h,h',derivative_mul,
   show (δ^2*O^4).derivative=0 by simp[derivative_mul,uc9,ufG]]
  ring
 rw[<-vd]
 refine LIj _ _ _ _ _ _ _ mn md qn ?_ (ukK V)
 have v:=congrArg (L κ) (S7X M a b c δ R q Q q1 G O lo B g m Δ C0 Z0 μ γ
  mg dd sm mm ql qd qq zz ff)
 have dd':δ.derivative=0:=by rw[<-dd,uc9]
 have fp (x:K[X]):(G^2*δ*x).derivative=G^2*δ*x.derivative:=by
  rw[derivative_mul,derivative_mul,uc9,dd',zero_mul,mul_zero,add_zero,zero_mul,zero_add]
 have fp2 (x:K[X]):(G^2*δ*(Q*O)^2*x).derivative=G^2*δ*(Q*O)^2*x.derivative:=by
  rw[derivative_mul,fp,uc9,mul_zero,zero_mul,zero_add]
 rw[Msq _ _ _ _ _ _ _ _ _ mh dd',oe,LVa _ _ _ _ mh,fp2,fp] at v
 apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 dn) (pow_ne_zero 4 gn))
 unfold V
 linear_combination v
end
section
attribute [local irreducible] LY
section
structure Yx {D:Mt} (S:Ra D) where
 G1u:upf D
 μ:K
 γ:K
 κ:K[X]
 E:K[X]
 B:K[X]
 p:K[X]
 q:K[X]
 r:K[X]
 m:K[X]
 g:K[X]
 J:K[X]
 Δ:K[X]
 q1:K[X]
 C0:K[X]
 Z0:K[X]
 mn:μ≠0
 mg:γ^2=μ
 md:LY.derivative=C μ
 mh:hasseDeriv 2 LY=κ*LY.derivative
 kd:κ.natDegree<=0
 en:E≠0
 oe:BMH S κ=loc (ueL S)^4*E
 q2:q^2=(D.gj 2*D.gj 1).derivative
 p2:p^2=(D.gj 2*D.gj 0).derivative
 r2:r^2=(D.gj 1*D.gj 0).derivative
 p0:S.P0≠0
 qn:q≠0
 m0:m≠0
 mm:D.gj 1*loc (low D)^2=LY*m
 gg:g^2=(D.gj 2*m).derivative
 qq:(q*loc (low D))^2=C μ*D.gj 2*m+LY*g^2
 dd:Δ^2=delta S
 dn:Δ≠0
 qd:q=Δ*q1
 cn:C0≠0
 ck:p^2+q*r=delta S*loc (ueL S)^2*loc (off S)^4*C0
 cd:C0.natDegree+(delta S).natDegree+2*(loc (off S)).natDegree+A9D S+5<=
     2*cost D+2*(loc (low D)).natDegree
 zn:Z0≠0
 za:r*(delta S)^2+q*S.R^2=Δ*loc (ueL S)^2*loc (off S)*Z0
 zd:2*Z0.natDegree+2097158<=2*cost D+3*((delta S).natDegree+A9D S)+
    4*(loc (low D)).natDegree+2*(loc (off S)).natDegree
 by0:p*delta S+q*S.R=Δ*loc (ueL S)*loc (off S)*B
 bz:loc (off S)*B^2=q1*Z0+(delta S)^2*loc (off S)^3*C0
 jq:C γ*(D.gj 2)^2*(delta S)^2*loc (low D)^2*loc (off S)^4*C0.derivative+
   (D.gj 2*g*loc (off S)^2*Δ*loc (low D)*B*(q*loc (low D))).derivative=(q*loc (low D))^2*J
 js:J^2=(D.gj 2*E).derivative
 jd:J.derivative=0
 hj:C μ*D.gj 2*E=(loc (off S)^2*(D.gj 2*Δ*loc (low D)*B).derivative)^2+LY*J^2
 Kw:CdY (cost D) (loc (low D)).natDegree D.n3 (delta S).natDegree
   (loc (off S)).natDegree (A9D S) E.natDegree
 A2o:(E.natDegree:ℤ)<=2*((D.gj 2).natDegree:ℤ)+cost D-2097156+
   2*((delta S).natDegree+2*(((loc (low D)).natDegree:ℤ)+(loc (off S)).natDegree)+A9D S)
 Dne:1000*(cost D:ℤ)+1266*((loc (low D)).natDegree:ℤ)<=318269000+1186*D.n3
 AM3:1000*(cost D:ℤ)+1275*((loc (low D)).natDegree:ℤ)<=317986000+1200*D.n3
namespace Yx
variable {S:Ra D} (f:Yx S)
noncomputable def H:=loc (off S)^2*(D.gj 2*f.Δ*loc (low D)*f.B).derivative
noncomputable def Q:=f.q*loc (low D)
noncomputable def K0:=(f.g*f.Q).derivative
noncomputable def P:=f.g*f.H+f.Q*f.J
noncomputable def «Y»:=f.Δ*loc (low D)*loc (off S)*f.Z0
noncomputable def L0:=(f.g*f.Y).derivative
end Yx
end
namespace Yx
variable {S:Ra D} (f:Yx S)
theorem nQ:f.Q≠0:=mul_ne_zero f.qn (udS _)
theorem Qsq:f.Q^2=C f.μ*D.gj 2*f.m+LY*f.g^2:=f.qq
theorem Hsq:C f.μ*D.gj 2*f.E=f.H^2+LY*f.J^2:=f.hj
theorem O8S:f.H.derivative=0:=by
 rw[H,derivative_mul,uc9,ukK]
 ring
theorem PQ:f.Q*f.P=D.gj 2*loc (off S)^2*f.Δ*loc (low D)*f.B*f.K0+
   C f.γ*(D.gj 2)^2*(delta S)^2*loc (low D)^2*loc (off S)^4*f.C0.derivative:=by
 let W:=D.gj 2*f.Δ*loc (low D)*f.B
 have v:=f.jq
 rw[show D.gj 2*f.g*loc (off S)^2*f.Δ*loc (low D)*f.B*(f.q*loc (low D))=
   loc (off S)^2*(W*(f.g*f.Q)) by unfold W Q;ring,
  derivative_mul,uc9,zero_mul,zero_add,derivative_mul] at v
 change _+loc (off S)^2*(W.derivative*(f.g*f.Q)+W*f.K0)=f.Q^2*f.J at v
 have u:f.H=loc (off S)^2*W.derivative:=rfl
 rw[P,u]
 unfold W at v ⊢
 linear_combination -v+loc (off S)^2*(D.gj 2*f.Δ*loc (low D)*f.B).derivative*
  (f.g*f.Q)*CharTwo.two_eq_zero (R:=K[X])
theorem YQ:(f.Q*f.Y).derivative=(delta S)^3*loc (low D)^2*loc (off S)^4*f.C0.derivative:=by
 rw[show f.Q*f.Y=f.q*loc (low D)*f.Δ*loc (low D)*loc (off S)*f.Z0 by unfold Q «Y»;ring]
 exact SyL _ _ _ _ _ _ _ _ _ _ _ f.dn (udS _) f.dd f.qd f.ck f.za _ _ rfl
theorem YK:f.K0*f.Y+f.Q*f.L0=f.g*(f.Q*f.Y).derivative:=by
 rw[K0,L0,derivative_mul,derivative_mul,derivative_mul]
 linear_combination f.g.derivative*f.Q*f.Y*CharTwo.two_eq_zero (R:=K[X])
theorem Psq:f.P^2=C f.μ*(D.gj 2)^2*(f.m*f.E).derivative:=by
 rw[P,add_pow_char _ _ 2,mul_pow,mul_pow,f.Qsq]
 have z:f.g^2*f.E+f.m*f.J^2=D.gj 2*(f.m*f.E).derivative:=by
  rw[f.gg,f.js,derivative_mul,derivative_mul,derivative_mul]
  linear_combination (D.gj 2).derivative*f.m*f.E*CharTwo.two_eq_zero (R:=K[X])
 linear_combination -f.g^2*f.Hsq+C f.μ*D.gj 2*z
end Yx
end
section
structure Frame {D:Mt} (S:Ra D) where
 μ:K
 κ:K[X]
 E:K[X]
 P:K[X]
 B:K[X]
 p:K[X]
 q:K[X]
 r:K[X]
 mn:μ≠0
 md:LY.derivative=C μ
 mh:hasseDeriv 2 LY=κ*LY.derivative
 kd:κ.natDegree<=0
 en:E≠0
 oe:BMH S κ=loc (ueL S)^4*E
 q2:q^2=(D.gj 2*D.gj 1).derivative
 p2:p^2=(D.gj 2*D.gj 0).derivative
 r2:r^2=(D.gj 1*D.gj 0).derivative
 pn:P≠0
 pz:P^2=p^2+q*r
 rz:r*(delta S)^2=q*S.R^2
 qz:q*S.R=delta S*(P+p)
 bn:B≠0
 pe:P=loc (off S)*loc (ueL S)*B
 bd:delta S*(loc (off S))^2∣B^2
 bh:2*B.natDegree+5+A9D S<=2*cost D+2*(loc (low D)).natDegree
 Kw:CdY (cost D) (loc (low D)).natDegree D.n3 (delta S).natDegree
   (loc (off S)).natDegree (A9D S) E.natDegree
 A2o:(E.natDegree:ℤ)<=2*((D.gj 2).natDegree:ℤ)+cost D-2097156+
   2*((delta S).natDegree+2*(((loc (low D)).natDegree:ℤ)+(loc (off S)).natDegree)+A9D S)
 Dne:1000*(cost D:ℤ)+1266*((loc (low D)).natDegree:ℤ)<=318269000+1186*D.n3
theorem SF4 (S:Ra D) (p q r κ:K[X])
  (p0:S.P0=0) (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (sh:1000*cost D+1278*(D.n0+D.n1)<=317876000+1210*D.n3)
  (DJ6:1000*cost D+1266*(D.n0+D.n1)<=318269000+1186*D.n3)
  (mh:hasseDeriv 2 LY=κ*LY.derivative) (kd:κ.natDegree<=0)
  (ne:BMH S κ≠0):Nonempty (Frame S):=by
 obtain ⟨md,mn,_⟩:=ue4
 obtain ⟨E,en,oe,eh⟩:=My8 S κ mh ne
 obtain ⟨Kw,A2o⟩:=M4O S κ E kd en oe eh sh
 obtain ⟨P,pn,pz,dp,rz,qz⟩:=OuP S p q r p0 p2 q2 r2
 obtain ⟨B,bn,pe,bd,bh⟩:=OkC S P pn dp
 exact ⟨⟨_,κ,E,P,B,p,q,r,mn,md,mh,kd,en,oe,q2,p2,r2,pn,pz,rz,qz,bn,pe,bd,bh,Kw,A2o,by rw[AXZ,Bjm];exact_mod_cast DJ6⟩⟩
namespace Frame
variable {S:Ra D} (f:Frame S)
noncomputable def H:=EZi (delta S) (loc (off S)) (D.gj 2) (loc (low D)) f.B
noncomputable def Q:=f.q*loc (low D)
noncomputable def Yj (g:K[X]):=
 Frw (delta S) (loc (off S)) (D.gj 2) (loc (low D)) f.B g f.Q
theorem hdiv:delta S*(loc (off S))^2∣f.H:=dvd_mul_right _ _
theorem Dbo:f.H.derivative=0:=
 OeP _ _ _ _ _ (uif _)
theorem Gfi (g:K[X]):(f.Yj g).derivative=0:=by
 unfold Yj Frw
 rw[derivative_mul,ukK,derivative_mul,uc9]
 unfold delta
 simp[uif]
theorem Pbd:2*f.P.natDegree+5+A9D S<=2*cost D+2*2097152:=by
 have b:=f.bh
 rw[AXZ] at b
 rw[f.pe,natDegree_mul (mul_ne_zero (udS _) (udS _)) f.bn,
  natDegree_mul (udS _) (udS _),AXZ,AXZ]
 have h:=EHS S
 omega
end Frame
end
section
theorem LI4 (a b c δ R:K[X]) (t T:ℕ)
  (an:a≠0) (db:b.natDegree<=t+2*wY) (dc:c.natDegree<=t+4*wY)
  (dr:R.natDegree=δ.natDegree+wY+T) (ZU:t<a.natDegree+2*T):
  (BvE a b c δ R).natDegree=a.natDegree+4*R.natDegree:=by
 have rn:R≠0:=by
  intro rn
  rw[rn,natDegree_zero] at dr
  norm_num[wY] at dr;omega
 have dh:(a*R^4).natDegree=a.natDegree+4*R.natDegree:=by
  rw[natDegree_mul an (pow_ne_zero _ rn),natDegree_pow]
 have dl:(b*δ^2*R^2).natDegree<(a*R^4).natDegree:=by
  refine natDegree_mul_le.trans_lt ?_
  have d:=natDegree_mul_le (p:=b) (q:=δ^2)
  rw[natDegree_pow] at d
  rw[natDegree_pow]
  omega
 have dl2:(c*δ^4).natDegree<(a*R^4).natDegree:=by
  refine natDegree_mul_le.trans_lt ?_
  rw[natDegree_pow]
  omega
 unfold BvE
 rw[natDegree_add_eq_left_of_natDegree_lt (by rwa [natDegree_add_eq_left_of_natDegree_lt dl]),
  natDegree_add_eq_left_of_natDegree_lt dl,dh]
namespace Frame
variable {S:Ra D} (f:Frame S)
theorem S7n (j:I) (hj:3<=D.k j):
  X-C (BinaryIRSProfile.domain j)∣f.B:=by
 let L:=X-C (BinaryIRSProfile.domain j)
 let y:=C (D.y j)
 let a:=D.gj 2
 let b:=D.gj 1
 let c:=D.gj 0
 have ad:L∣a:=by
  rw[<-pow_one L]
  exact (pow_dvd_pow _ (by omega:1<=2*D.k j-5)).trans (D.utB j)
 have bd:L^3∣b:=(pow_dvd_pow _ (by omega:3<=2*D.k j-3)).trans
  (ujA.ul2 (D:=D) j)
 have ab:L^4∣a*b:=by
  rw[show L^4=L*L^3 by ring]
  exact mul_dvd_mul ad bd
 have M5:L^4∣a*(a*y^4+b*y^2+c):=
  dvd_mul_of_dvd_right ((pow_dvd_pow _ (by omega:4<=2*D.k j-1)).trans (DoB D j)) _
 have der (u:K[X]) (hu:L^4∣u):L^4∣u.derivative:=by
  obtain ⟨r,hr⟩:=hu
  rw[hr,derivative_mul,ufG,zero_mul,zero_add]
  exact dvd_mul_right _ _
 have qd:L^2∣f.q:=by
  apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:2≠0)).mp
  rw[<-pow_mul,f.q2]
  exact der _ ab
 have pd:L^2∣f.p:=by
  apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:2≠0)).mp
  rw[<-pow_mul,f.p2]
  change L^4∣(a*c).derivative
  have h:=der _ M5
  rw[show a*(a*y^4+b*y^2+c)=(a*y^2)^2+a*b*y^2+a*c by ring,
    derivative_add,derivative_add,uc9,zero_add,derivative_mul (f:=a*b),
    uc9,mul_zero,add_zero] at h
  exact (dvd_add_right (dvd_mul_of_dvd_left (der _ ab) (y^2))).mp h
 have pp:L^2∣delta S*f.P:=by
  rw[show delta S*f.P=f.q*S.R-delta S*f.p by rw[f.qz];ring]
  exact dvd_sub (dvd_mul_of_dvd_left qd _) (dvd_mul_of_dvd_right pd _)
 have bb:L^2∣LY*(delta S*f.B):=by
  convert dvd_mul_of_dvd_right pp (loc (low D)) using 1
  rw[C6C S,f.pe]
  ring
 have db:L∣(LY*(delta S*f.B)).derivative:=by
  obtain ⟨r,hr⟩:=bb
  rw[hr,derivative_mul,uc9,zero_mul,zero_add]
  exact (dvd_pow_self _ (by decide:2≠0)).trans (dvd_mul_right _ _)
 have nd:L∣LY:=BYm j Finset.univ (Finset.mem_univ j)
 rw[derivative_mul,f.md] at db
 have d:L∣delta S*f.B:=(show IsUnit (C f.μ) from isUnit_C.mpr (isUnit_iff_ne_zero.mpr f.mn)).dvd_mul_left.mp
  ((dvd_add_left (dvd_mul_of_dvd_left nd _)).mp db)
 have pr:Prime L:=(irreducible_X_sub_C _).prime
 rcases pr.dvd_or_dvd d with h|h
 .exact pr.dvd_of_dvd_pow (h.trans ((dvd_mul_right _ _).trans f.bd))
 exact h
theorem O1i:
  delta S*(loc (off S))^2*(loc (Finset.univ.filter (fun j:I=>3<=D.k j)))^2∣f.H:=by
 let U:=Finset.univ.filter (fun j:I=>3<=D.k j)
 have a:loc U∣D.gj 2:=by
  rw[<-pow_one (loc U)]
  apply umV
  intro j hj
  have:=(Finset.mem_filter.mp hj).2
  exact (pow_dvd_pow _ (by omega:1<=2*D.k j-5)).trans (D.utB j)
 have b:loc U∣f.B:=by
  rw[<-pow_one (loc U)]
  apply umV
  intro j hj
  rw[pow_one];exact f.S7n j (Finset.mem_filter.mp hj).2
 have d:(loc U)^2∣D.gj 2*loc (low D)*f.B:=by
  rw[sq]
  exact mul_dvd_mul (dvd_mul_of_dvd_left a _) b
 unfold H EZi
 apply mul_dvd_mul_left
 obtain ⟨q,e⟩:=d
 rw[e,derivative_mul,uc9,zero_mul,zero_add]
 exact dvd_mul_right _ _
theorem Oix (AFX:upf D) (hh:C f.μ*D.gj 2*f.E=f.H^2):
  0<A9D S/\cost D<(D.gj 2).natDegree+2*A9D S/\
  3*2097152+2*cost D<2*(D.gj 2).natDegree+4*wY+5*A9D S+5:=by
 have nz:C f.μ*D.gj 2*f.E≠0:=
  mul_ne_zero (mul_ne_zero (C_ne_zero.mpr f.mn) D.ucc) f.en
 have hn:f.H≠0:=by intro h;rw[h,zero_pow (by decide)] at hh;exact nz hh
 have h3:(loc (Finset.univ.filter (fun j:I=>3<=D.k j))).natDegree=D.n3:=by
  unfold Mt.n3
  exact AXZ (Finset.univ.filter (fun j:I=>3<=D.k j))
 have hd:=natDegree_le_of_dvd f.O1i hn
 rw[natDegree_mul (mul_ne_zero (uiH _) (pow_ne_zero _ (udS _))) (pow_ne_zero _ (udS _)),
  natDegree_mul (uiH _) (pow_ne_zero 2 (udS _)),natDegree_pow,natDegree_pow,
  h3] at hd
 have hh':=congrArg natDegree hh
 rw[natDegree_mul (mul_ne_zero (C_ne_zero.mpr f.mn) D.ucc) f.en,natDegree_mul
  (C_ne_zero.mpr f.mn) D.ucc,natDegree_C,natDegree_pow] at hh'
 have dd:=natDegree_le_of_dvd
   (M5F _ _ _ _ D.ucc f.mn hh) f.en
 have fc:1000*(cost D:ℤ)+1177*((loc (low D)).natDegree:ℤ)<=
   292500000+1094*(D.n3:ℤ)+83*f.E.natDegree:=by
  unfold upf at AFX
  have K3:cost D=D.Mg-5242874:=by
   unfold cost
   rw[show 5*wY=5242875 by decide]
   omega
  rw[AXZ,Bjm,K3]
  clear * - AFX dd
  omega
 have r:=f.Kw.SfF f.Dne (a:=((D.gj 2).natDegree:ℤ)) (h:=(f.H.natDegree:ℤ)) fc
  (by exact_mod_cast (Aiy D).1) f.A2o (by omega) (by omega)
 norm_num[wY]
 omega
theorem OeY (AFX:upf D) (hh:C f.μ*D.gj 2*f.E=f.H^2)
  (ff:C f.μ*D.gj 2*BvE (D.gj 2) (D.gj 1) (D.gj 0) (delta S) S.R=
   LY*(delta S)^4*f.P^2):False:=by
 obtain ⟨tover,ZU,contra⟩:=f.Oix AFX hh
 have dr:S.R.natDegree=(delta S).natDegree+wY+A9D S:=by unfold A9D at*;omega
 have dg:=LI4 _ _ _ _ _ (cost D) (A9D S) D.ucc (Aiy D).2.1 (Aiy D).2.2 dr ZU
 let Fp:=BvE (D.gj 2) (D.gj 1) (D.gj 0) (delta S) S.R
 have fn:Fp≠0:=by
  intro h;change Fp.natDegree=_ at dg
  rw[h,natDegree_zero] at dg;omega
 have nn:LY≠0:=by
  intro h
  have:=udu;rw[h,natDegree_zero] at this;omega
 have eq:=congrArg natDegree ff
 rw[natDegree_mul (mul_ne_zero (C_ne_zero.mpr f.mn) D.ucc) fn,
   natDegree_mul (C_ne_zero.mpr f.mn) D.ucc,natDegree_C,
   natDegree_mul (mul_ne_zero nn (pow_ne_zero 4 (uiH S))) (pow_ne_zero 2 f.pn),
   natDegree_mul nn (pow_ne_zero 4 (uiH S)),udu,natDegree_pow,natDegree_pow] at eq
 have ub:=f.Pbd
 unfold Fp at eq
 omega
end Frame
end
section
structure Panel {S:Ra D} (f:Frame S) where
 m:K[X]
 g:K[X]
 J:K[X]
 qn:f.q≠0
 mn:m≠0
 gn:g≠0
 mm:D.gj 1*loc (low D)^2=LY*m
 gg:g^2=(D.gj 2*m).derivative
 qq:f.Q^2=C f.μ*D.gj 2*m+LY*g^2
 ff:f.Q^2*BvE (D.gj 2) (D.gj 1) (D.gj 0) (delta S) S.R=LY*m*(delta S)^4*f.P^2
 jy:f.Yj g=f.Q^2*J
 js:J^2=(D.gj 2*f.E).derivative
 jd:J.derivative=0
 hj:C f.μ*D.gj 2*f.E=f.H^2+LY*J^2
namespace Frame
variable {S:Ra D} (f:Frame S)
theorem SVy (AFX:upf D) (b1:D.gj 1≠0) (qn:f.q≠0):Nonempty (Panel f):=by
 obtain ⟨m,mm⟩:=LKK D
 have mn:m≠0:=by
  intro mz
  rw[mz,mul_zero] at mm
  exact mul_ne_zero b1 (pow_ne_zero 2 (udS _)) mm
 obtain ⟨g,gg,qq⟩:=Mq6 LY _ _ f.q m _ _ f.md mm f.q2
 have ff:f.Q^2*BvE (D.gj 2) (D.gj 1) (D.gj 0) (delta S) S.R=LY*m*(delta S)^4*f.P^2:=by
  rw[<-mm,Q,mul_pow]
  have eq:=OoW _ _ _ _ _ f.p _ _ _ f.p2 f.q2 f.r2 f.rz f.pz
  linear_combination loc (low D)^2*eq
 have id:C f.μ*D.gj 2*f.E*f.Q^4=f.Q^4*f.H^2+LY*(f.Yj g)^2:=
  SLF _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f.mh (uif _)
   (uiH S) (udS _) (C6C S) qq (by rw[<-f.pe];exact ff) f.oe
 obtain ⟨J,jy,js,jd,hj⟩:=LIj _ _ _ _ _ _ _ f.mn f.md
  (mul_ne_zero qn (udS _)) id (f.Gfi g)
 have gn:g≠0:=by
  intro gz
  have jz:J=0:=by
   have yz:f.Yj g=0:=by simp[gz,Yj,Frw]
   rw[jy] at yz
   exact (mul_eq_zero.mp yz).resolve_left (pow_ne_zero 2 (mul_ne_zero qn (udS _)))
  rw[jz,zero_pow (by decide),mul_zero,add_zero] at hj
  apply f.OeY AFX hj
  apply mul_right_cancel₀ mn
  change f.Q^2=_ at qq
  rw[gz,zero_pow (by decide),mul_zero,add_zero] at qq
  rw[qq] at ff
  linear_combination ff
 exact ⟨⟨m,g,J,qn,mn,gn,mm,gg,qq,ff,jy,js,jd,hj⟩⟩
end Frame
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
end UnitGroupOfFourthPanel47
section UnitGroupOfFourthWr47
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.Mt
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.Ra uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:Mt}
section
theorem ARA:LY≠0:=by
 intro h;have n:=udu;rw[h,natDegree_zero] at n;omega
theorem u2j (p q:K[X]):
  (p*q).derivative.natDegree<=p.natDegree+q.natDegree:=
 (natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans natDegree_mul_le)
namespace Panel
variable {S:Ra D} {f:Frame S} (p:Panel f)
include p
theorem nQ:f.Q≠0:=mul_ne_zero p.qn (udS _)
theorem D2q:p.m.natDegree+2<=cost D+2*(loc (low D)).natDegree:=by
 have d:=congrArg natDegree p.mm
 have h:=(Aiy D).2.1
 norm_num[wY] at h
 have v:=natDegree_mul_le (p:=D.gj 1) (q:=(loc (low D))^2)
 rw[natDegree_pow] at v
 rw[natDegree_mul ARA p.mn,udu] at d
 omega
theorem Frt:f.Q.natDegree=1048576+p.g.natDegree:=by
 have ad:=(Aiy D).1
 have md:=p.D2q
 have Cfp:cost D+(loc (low D)).natDegree<1000000:=by
  have e:=f.Kw
  rcases e with ⟨_,_,_,_,_,_,_,_,_,_⟩
  omega
 have e:=congrArg natDegree p.qq
 have q:(C f.μ*D.gj 2*p.m).natDegree<(LY*p.g^2).natDegree:=by
  rw[natDegree_mul ARA (pow_ne_zero _ p.gn),udu,natDegree_pow]
  refine natDegree_mul_le.trans_lt ?_
  have d:=natDegree_mul_le (p:=C f.μ) (q:=D.gj 2)
  rw[natDegree_C] at d
  omega
 rw[natDegree_pow,natDegree_add_eq_right_of_natDegree_lt q,
   natDegree_mul ARA (pow_ne_zero _ p.gn),udu,natDegree_pow] at e
 omega
theorem HeO:p.g.natDegree+2*A9D S<=cost D+(loc (low D)).natDegree:=by
 by_cases z:A9D S=0
 .have v:=u2j (D.gj 2) p.m
  rw[<-p.gg,natDegree_pow] at v
  have a:=(Aiy D).1
  have b:=p.D2q
  omega
 have rn:S.R≠0:=by intro rn;apply z;unfold A9D;rw[rn,natDegree_zero];omega
 have rz:=congrArg natDegree f.rz
 rw[natDegree_mul p.qn (pow_ne_zero _ rn),natDegree_pow] at rz
 have d:=natDegree_mul_le (p:=f.r) (q:=(delta S)^2)
 rw[natDegree_pow] at d
 have r:=u2j (D.gj 1) (D.gj 0)
 rw[<-f.r2,natDegree_pow] at r
 have a:=Aiy D
 have dg:=p.Frt
 rw[Frame.Q,natDegree_mul p.qn (udS _)] at dg
 unfold A9D at*
 norm_num[wY] at*
 omega
theorem LV0:2*(A9D S:ℤ)<=cost D+((loc (low D)).natDegree:ℤ):=by
 have h:=p.HeO
 omega
theorem O8l (jn:p.J≠0):p.J.natDegree+1048576<=(delta S).natDegree+2*((loc (low D)).natDegree+(loc (off S)).natDegree)+2*cost D:=by
 have e:=congrArg natDegree p.jy
 rw[natDegree_mul (pow_ne_zero 2 p.nQ) jn,natDegree_pow] at e
 have h:=u2j (D.gj 2*loc (low D)*f.B*p.g) f.Q
 have l:=natDegree_mul_le (p:=D.gj 2) (q:=loc (low D))
 have l₁:=natDegree_mul_le (p:=D.gj 2*loc (low D)) (q:=f.B)
 have l₂:=natDegree_mul_le (p:=D.gj 2*loc (low D)*f.B) (q:=p.g)
 have a:=(Aiy D).1
 have b:=f.bh
 have w:=p.Frt
 have v:(f.Yj p.g).natDegree<=(delta S).natDegree+2*(loc (off S)).natDegree+
   (D.gj 2*loc (low D)*f.B*p.g*f.Q).derivative.natDegree:=by
  unfold Frame.Yj Frw
  refine natDegree_mul_le.trans ?_
  rw[natDegree_mul (uiH _) (pow_ne_zero 2 (udS _)),natDegree_pow]
 omega
end Panel
end
section
attribute [local irreducible] LY
namespace Yx
variable {S:Ra D} (f:Yx S)
section
include f
theorem D2q:f.m.natDegree+2<=cost D+2*(loc (low D)).natDegree:=by
 have d:=congrArg natDegree f.mm
 have h:=(Aiy D).2.1
 norm_num[wY] at h
 have v:=natDegree_mul_le (p:=D.gj 1) (q:=(loc (low D))^2)
 rw[natDegree_pow] at v
 rw[natDegree_mul ARA f.m0,udu] at d
 omega
theorem Frt (gn:f.g≠0):f.Q.natDegree=1048576+f.g.natDegree:=by
 have ad:=(Aiy D).1
 have md:=f.D2q
 have Cfp:cost D+(loc (low D)).natDegree<1000000:=by
  have e:=f.Kw
  rcases e with ⟨_,_,_,_,_,_,_,_,_,_⟩
  omega
 have e:=congrArg natDegree f.Qsq
 have q:(C f.μ*D.gj 2*f.m).natDegree<(LY*f.g^2).natDegree:=by
  rw[natDegree_mul ARA (pow_ne_zero _ gn),udu,natDegree_pow]
  refine natDegree_mul_le.trans_lt ?_
  have d:=natDegree_mul_le (p:=C f.μ) (q:=D.gj 2)
  rw[natDegree_C] at d
  omega
 rw[natDegree_pow,natDegree_add_eq_right_of_natDegree_lt q,
   natDegree_mul ARA (pow_ne_zero _ gn),udu,natDegree_pow] at e
 omega
theorem HeO:f.g.natDegree<=cost D+(loc (low D)).natDegree:=by
 have v:=u2j (D.gj 2) f.m
 rw[<-f.gg,natDegree_pow] at v
 have a:=(Aiy D).1
 have b:=f.D2q
 omega
theorem LdC:f.K0.natDegree<=f.g.natDegree+cost D+(loc (low D)).natDegree:=by
 have main:f.K0^2=hasseDeriv 2 (C f.μ*D.gj 2*f.m*f.g^2)+f.κ*C f.μ*f.g^4:=by
  rw[K0,<-ulk,mul_pow,f.Qsq,
   show f.g^2*(C f.μ*D.gj 2*f.m+LY*f.g^2)=
    C f.μ*D.gj 2*f.m*f.g^2+LY*f.g^4 by ring,
   map_add,unR LY,ufG,uku,f.mh,f.md]
  ring
 have eq:=congrArg natDegree main
 rw[natDegree_pow] at eq
 have v:=natDegree_add_le (hasseDeriv 2 (C f.μ*D.gj 2*f.m*f.g^2)) (f.κ*C f.μ*f.g^4)
 have s:=Polynomial.natDegree_hasseDeriv_le (C f.μ*D.gj 2*f.m*f.g^2) 2
 have s1:=natDegree_mul_le (p:=C f.μ*D.gj 2*f.m) (q:=f.g^2)
 have s2:=natDegree_mul_le (p:=C f.μ*D.gj 2) (q:=f.m)
 have s3:=natDegree_mul_le (p:=C f.μ) (q:=D.gj 2)
 have s4:=natDegree_mul_le (p:=f.κ*C f.μ) (q:=f.g^4)
 have s5:=natDegree_mul_le (p:=f.κ) (q:=C f.μ)
 have kd:=f.kd
 have dg:=f.HeO
 have dm:=f.D2q
 have da:=(Aiy D).1
 rw[natDegree_pow] at s1 s4
 rw[natDegree_C] at s3 s5
 omega
theorem nY:f.Y≠0:=mul_ne_zero (mul_ne_zero (mul_ne_zero f.dn (udS _)) (udS _)) f.zn
theorem mY:f.Y.natDegree+cost D+(loc (low D)).natDegree<1048576:=by
 rw[«Y»,natDegree_mul (mul_ne_zero (mul_ne_zero f.dn (udS _)) (udS _)) f.zn,
  natDegree_mul (mul_ne_zero f.dn (udS _)) (udS _),natDegree_mul f.dn (udS _)]
 have d:=congrArg natDegree f.dd
 rw[natDegree_pow] at d
 have z:=f.zd
 have c:=f.Kw
 rcases c with ⟨_,_,_,_,_,_,_,_,_,_⟩
 omega
theorem O9H (h:f.C0.derivative=0):f.K0=0:=by
 by_cases gz:f.g=0
 .rw[K0,gz,zero_mul,map_zero]
 have r:=f.YK
 rw[f.YQ,h,mul_zero,mul_zero] at r
 have x:f.K0*f.Y=f.Q*f.L0:=by
  linear_combination r-f.Q*f.L0*CharTwo.two_eq_zero (R:=K[X])
 by_contra kn
 have ln:f.L0≠0:=by
  intro w
  rw[w,mul_zero] at x
  exact mul_ne_zero kn f.nY x
 have d:=congrArg natDegree x
 rw[natDegree_mul kn f.nY,natDegree_mul f.nQ ln] at d
 have q:=f.Frt gz
 have k:=f.LdC
 have y:=f.mY
 omega
theorem It0 (h:f.C0.derivative=0):f.P=0:=by
 apply (mul_eq_zero.mp _).resolve_left f.nQ
 rw[f.PQ,h,f.O9H h,mul_zero,mul_zero,zero_add]
end
section
include f
theorem Hn:f.H≠0:=by
 have eq:=f.Hsq
 have nn:=mul_ne_zero (mul_ne_zero (C_ne_zero.mpr f.mn) D.ucc) f.en
 intro h
 rw[h,zero_pow (by decide:(2:ℕ)≠0),zero_add] at eq
 have jn:f.J≠0:=by
  intro w
  rw[w,zero_pow (by decide:(2:ℕ)≠0),mul_zero] at eq
  exact nn eq
 have d:=congrArg natDegree eq
 rw[natDegree_mul (mul_ne_zero (C_ne_zero.mpr f.mn) D.ucc) f.en,
  natDegree_mul (C_ne_zero.mpr f.mn) D.ucc,natDegree_C,
  natDegree_mul ARA (pow_ne_zero _ jn),udu] at d
 have ad:=(Aiy D).1
 have c:=f.Kw
 rcases c with ⟨_,_,_,_,_,_,_,_,_,_⟩
 omega
theorem Jn:f.J≠0:=by
 intro jz
 have hh:=f.Hsq
 rw[jz,zero_pow (by decide:(2:ℕ)≠0),mul_zero,add_zero] at hh
 have dd:=natDegree_le_of_dvd (M5F _ _ _ _ D.ucc f.mn hh) f.en
 have AFX:=f.G1u
 have fc:1000*(cost D:ℤ)+1177*((loc (low D)).natDegree:ℤ)<=
   292500000+1094*(D.n3:ℤ)+83*f.E.natDegree:=by
  unfold upf at AFX
  have K3:cost D=D.Mg-5242874:=by
   unfold cost
   rw[show 5*wY=5242875 by decide]
   omega
  rw[AXZ,Bjm,K3]
  clear * - AFX dd
  omega
 have c:=f.Kw
 linarith only[c.syz,c.raw,c.high,c.v0,c.l0,fc]
theorem O0z (h:f.C0.derivative=0):f.g≠0:=by
 intro gz
 have v:=f.It0 h
 rw[P,gz,zero_mul,zero_add] at v
 exact mul_ne_zero f.nQ f.Jn v
theorem gH (h:f.C0.derivative=0):f.g*f.H=f.Q*f.J:=by
 have v:=f.It0 h
 rw[P] at v
 exact (eq_neg_of_add_eq_zero_left v).trans (CharTwo.neg_eq _)
theorem mJ (h:f.C0.derivative=0):f.m*f.J^2=f.g^2*f.E:=by
 have q:=congrArg (·^2) (f.gH h)
 simp only[mul_pow] at q
 apply mul_left_cancel₀ (mul_ne_zero (C_ne_zero.mpr f.mn) D.ucc)
 linear_combination -q-f.g^2*f.Hsq-f.J^2*f.Qsq-f.J^2*f.g^2*LY*CharTwo.two_eq_zero (R:=K[X])
theorem mH (h:f.C0.derivative=0):f.m*f.H^2=f.Q^2*f.E:=by
 linear_combination -f.m*f.Hsq-f.E*f.Qsq-LY*f.mJ h-LY*f.E*f.g^2*CharTwo.two_eq_zero (R:=K[X])
theorem Pcy (h:f.C0.derivative=0):(f.m*f.E).derivative=0:=by
 apply (mul_eq_zero.mp _).resolve_left (mul_ne_zero (C_ne_zero.mpr f.mn) (pow_ne_zero 2 D.ucc))
 rw[<-f.Psq,f.It0 h,zero_pow (by decide:(2:ℕ)≠0)]
end
section
include f
theorem O3N (gz:f.g=0):f.Q.natDegree<=cost D+(loc (low D)).natDegree:=by
 have v:=congrArg natDegree f.Qsq
 rw[gz,zero_pow (by decide:(2:ℕ)≠0),mul_zero,add_zero,natDegree_pow] at v
 have u:=natDegree_mul_le (p:=C f.μ*D.gj 2) (q:=f.m)
 have w:=natDegree_mul_le (p:=C f.μ) (q:=D.gj 2)
 rw[natDegree_C] at w
 have d:=f.D2q
 have a:=(Aiy D).1
 omega
theorem Op1 (nz:f.C0.derivative≠0):
  3*(delta S).natDegree+2*(loc (low D)).natDegree+4*(loc (off S)).natDegree<=
  f.Q.natDegree+f.Y.natDegree:=by
 have v:=u2j f.Q f.Y
 have d:=pow_ne_zero 3 (uiH S)
 have l:=pow_ne_zero 2 (udS (low D))
 have o:=pow_ne_zero 4 (udS (off S))
 rw[f.YQ,natDegree_mul (mul_ne_zero (mul_ne_zero d l) o) nz,natDegree_mul (mul_ne_zero d l) o,
  natDegree_mul d l,natDegree_pow,natDegree_pow,natDegree_pow] at v
 omega
theorem LY4:
   f.Δ.natDegree+2*(loc (ueL S)).natDegree+(loc (off S)).natDegree+f.Z0.natDegree<=
    max (f.r.natDegree+2*(delta S).natDegree) (f.q.natDegree+2*S.R.natDegree):=by
 have a:=natDegree_add_le (f.r*(delta S)^2) (f.q*S.R^2)
 have g:=pow_ne_zero 2 (udS (ueL S))
 have o:=udS (off S)
 rw[f.za,natDegree_mul (mul_ne_zero (mul_ne_zero f.dn g) o) f.zn,
   natDegree_mul (mul_ne_zero f.dn g) o,natDegree_mul f.dn g,natDegree_pow] at a
 refine a.trans (max_le_max ?_ ?_)
 .have vv:=(natDegree_mul_le (p:=f.r) (q:=(delta S)^2))
  rw[natDegree_pow] at vv
  exact vv
 .have vv:=(natDegree_mul_le (p:=f.q) (q:=S.R^2))
  rw[natDegree_pow] at vv
  exact vv
theorem gn:f.g≠0:=by
 intro gz
 have nz:f.C0.derivative≠0:=fun h=>f.O0z h gz
 have q:=f.O3N gz
 have w:=f.Op1 nz
 have y:=f.mY
 have d:=congrArg natDegree f.dd
 rw[natDegree_pow] at d
 have r:=u2j (D.gj 1) (D.gj 0)
 rw[<-f.r2,natDegree_pow] at r
 have a:=(Aiy D).2
 have ll:=f.LY4
 have L:=EHS S
 rw[AXZ,AXZ] at ll
 have s:=f.Kw
 rcases s with ⟨_,_,_,_,_,_,_,_,_,_⟩
 have ql:f.Q.natDegree=f.q.natDegree+(loc (low D)).natDegree:=by
  rw[Q,natDegree_mul f.qn (udS _)]
 simp only[AXZ,A9D,wY] at*
 omega
end
section
theorem Bn:f.B≠0:=by
 intro b
 apply f.Hn
 rw[H,b,mul_zero,derivative_zero,mul_zero]
theorem q1n:f.q1≠0:=by intro z;apply f.qn;rw[f.qd,z,mul_zero]
theorem γn:C f.γ≠0:=by
 apply C_ne_zero.mpr
 intro z;apply f.mn
 rw[<-f.mg,z,zero_pow (by decide:2≠0)]
theorem Pd:D.gj 2∣f.P:=by
 apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:2≠0)).mp
 rw[f.Psq]
 exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
noncomputable def W:=Classical.choose f.Pd
theorem PW:f.P=D.gj 2*f.W:=Classical.choose_spec f.Pd
theorem Wq:
  f.q1*f.W=loc (off S)^2*f.B*f.K0+C f.γ*D.gj 2*f.Δ^3*loc (low D)*loc (off S)^4*f.C0.derivative:=by
 have v:=f.PQ
 rw[Q,f.qd,f.PW,<-f.dd] at v
 apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero D.ucc f.dn) (udS (low D)))
 linear_combination v
noncomputable def V:=
  f.Δ*f.C0*f.K0+C f.γ*D.gj 2*loc (low D)*f.B*f.C0.derivative
theorem X7:
  f.Δ^3*loc (off S)^4*f.V=f.q1*(f.B*f.W+loc (off S)*f.Z0*f.K0):=by
 have u:=f.bz
 rw[<-f.dd] at u
 unfold V
 linear_combination -f.B*f.Wq-loc (off S)*f.K0*u -
  loc (off S)*f.q1*f.Z0*f.K0*CharTwo.two_eq_zero (R:=K[X])
end
end Yx
end
namespace Panel
variable {S:Ra D} {f:Frame S} (p:Panel f)
private theorem L8 {g e m j l t w d c:ℕ} {u:ℤ}
  (vd:2*w<=t+d) (wd:c<=2*g+e) (dd:d<=max c (m+2*j))
  (dm:m+2<=t+2*l) (Kj:(j:ℤ)<=u):
  2*(w:ℤ)<=max ((t:ℤ)+2*(g:ℤ)+e) (2*(t:ℤ)+2*(l:ℤ)+2*u):=by
 omega
noncomputable def wr:=p.g*f.H+f.Q*p.J
theorem Lqb:p.wr^2=C f.μ*D.gj 2*(p.g^2*f.E+p.m*p.J^2):=by
 unfold wr
 rw[add_pow_char _ _ 2,mul_pow,mul_pow,p.qq]
 linear_combination -p.g^2*p.hj
theorem Opu (Dnf:1000*(cost D:ℤ)+1275*((loc (low D)).natDegree:ℤ)<=317986000+1200*(D.n3:ℤ)) (wn:p.wr≠0):
  p.wr.natDegree<(delta S).natDegree+2*(loc (off S)).natDegree+2*D.n3:=by
 have v:=congrArg natDegree p.Lqb
 rw[natDegree_pow] at v
 have vd:2*p.wr.natDegree<=cost D+(p.g^2*f.E+p.m*p.J^2).natDegree:=by
  rw[v]
  apply natDegree_mul_le.trans
  have:=(Aiy D).1
  rw[natDegree_mul (C_ne_zero.mpr f.mn) D.ucc,natDegree_C]
  omega
 have gd:=p.HeO
 have wd:(p.g^2*f.E).natDegree<=2*p.g.natDegree+f.E.natDegree:=by
  rw[natDegree_mul (pow_ne_zero _ p.gn) f.en,natDegree_pow]
 let dj:ℤ:=(delta S).natDegree+2*(((loc (low D)).natDegree:ℤ)+(loc (off S)).natDegree)+
  2*(cost D:ℤ)-1048576
 have key:=f.Kw.OuH Dnf p.LV0 (g:=(p.g.natDegree:ℤ)) (j:=dj) (p:=(p.wr.natDegree:ℤ))
  (by omega) le_rfl
 suffices hh:2*(p.wr.natDegree:ℤ)<=max ((cost D:ℤ)+2*(p.g.natDegree:ℤ)+f.E.natDegree)
   (2*(cost D:ℤ)+2*((loc (low D)).natDegree:ℤ)+2*dj) by
  have:=key hh;omega
 by_cases z:p.J=0
 .rw[z,zero_pow (by decide),mul_zero,add_zero] at vd;omega
 have M8:=p.O8l z
 have dm:=p.D2q
 have dd:=natDegree_add_le (p.g^2*f.E) (p.m*p.J^2)
 rw[natDegree_mul p.mn (pow_ne_zero 2 z),natDegree_pow] at dd
 have Kj:(p.J.natDegree:ℤ)<=dj:=by unfold dj;clear * - M8;omega
 exact L8 vd wd dd dm Kj
theorem SfA (z:p.wr=0):
  f.H≠0/\p.J≠0/\f.Q^2*f.E=p.m*f.H^2:=by
 have eq:p.g*f.H=f.Q*p.J:=
  (eq_neg_of_add_eq_zero_left z).trans (CharTwo.neg_eq _)
 have hn:f.H≠0:=by
  intro hz
  rw[hz,mul_zero] at eq
  have jz:=(mul_eq_zero.mp eq.symm).resolve_left p.nQ
  have ee:=p.hj
  rw[hz,jz,zero_pow (by decide),mul_zero,add_zero] at ee
  exact mul_ne_zero (mul_ne_zero (C_ne_zero.mpr f.mn) D.ucc) f.en ee
 have jn:p.J≠0:=by intro h;rw[h,mul_zero] at eq;exact mul_ne_zero p.gn hn eq
 refine ⟨hn,jn,?_⟩
 have vv:=congrArg (fun x:K[X]=>x^2) eq
 rw[mul_pow,mul_pow] at vv
 apply mul_left_cancel₀ (mul_ne_zero (C_ne_zero.mpr f.mn) D.ucc)
 linear_combination f.Q^2*p.hj+f.H^2*p.qq+LY*vv+(LY*f.Q^2*p.J^2)*CharTwo.two_eq_zero (R:=K[X])
end Panel
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
end UnitGroupOfFourthWr47
section UnitGroupOfFourthTwinEndLoc47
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
set_option maxRecDepth 8500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:Mt}
section
theorem IEK:LY=loc Finset.univ:=rfl
attribute [local irreducible] LY
variable {F:Type*} [Field F] (i:K→+*F) (x:F)
noncomputable def v4 (P:K[X]):ℤ:=mult x (P.map i)
theorem CBC {p:K[X]} (pn:p≠0):p.map i≠0:=
 (Polynomial.map_ne_zero_iff i.injective).mpr pn
theorem vnn (p:K[X]):0<=v4 i x p:=EgH _ _
theorem AEW {p q:K[X]} (pn:p≠0) (qn:q≠0):
  v4 i x (p*q)=v4 i x p+v4 i x q:=by
 unfold v4;rw[Polynomial.map_mul,Bxy x (CBC i pn) (CBC i qn)]
theorem AJp {p:K[X]} (pn:p≠0) (n:ℕ):
  v4 i x (p^n)=n*v4 i x p:=by
 unfold v4;rw[Polynomial.map_pow,DPS x (CBC i pn)]
theorem DFJ (a:K):v4 i x (C a)=0:=by
 unfold v4;rw[Polynomial.map_C,LXm]
theorem BJ3 {p:K[X]} (pn:p≠0):
  0<v4 i x p↔(p.map i).eval x=0:=by
 unfold v4 mult
 rw[Int.natCast_pos,rootMultiplicity_pos (CBC i pn)]
 rfl
theorem CMx (p:K[X]) (a:K):(p.map i).eval (i a)=i (p.eval a):=by
 rw[eval_map,eval₂_at_apply]
theorem EJj {p:K[X]} (u:(p.map i).eval x≠0):v4 i x p=0:=by
 have pn:p≠0:=by intro z;rw[z,Polynomial.map_zero,eval_zero] at u;contradiction
 exact le_antisymm (not_lt.mp (mt (BJ3 i x pn).mp u)) (vnn i x p)
theorem GB3 {p:K[X]} (pn:p≠0):
  1<v4 i x p↔(p.map i).eval x=0/\(p.derivative.map i).eval x=0:=by
 unfold v4 mult
 rw[<-derivative_map]
 change _↔(p.map i).IsRoot x/\((p.map i).derivative).IsRoot x
 rw[<-one_lt_rootMultiplicity_iff_isRoot (CBC i pn)]
 omega
theorem Asa {p q:K[X]} (qn:q≠0) (dv:p∣q):
  v4 i x p<=v4 i x q:=by
 obtain ⟨r,h⟩:=dv
 have nr:p*r≠0:=h ▸ qn
 rw[h,AEW i x (left_ne_zero_of_mul nr) (right_ne_zero_of_mul nr)]
 exact le_add_of_nonneg_right (vnn i x r)
theorem DUa {p q r:K[X]} (pn:p≠0) (qn:q≠0) (rn:r≠0) (e:p=q+r):
  min (v4 i x q) (v4 i x r)<=v4 i x p/\
  (v4 i x q≠v4 i x r->v4 i x p=min (v4 i x q) (v4 i x r)):=
 Mro x (CBC i pn) (CBC i qn) (CBC i rn) (by rw[e,Polynomial.map_add])
def At4 (p:K[X]) (n:ℤ):=p≠0→n<=v4 i x p
theorem a4 (p:K[X]):At4 i x p (v4 i x p):=fun _=>le_rfl
theorem jA (p:K[X]):At4 i x p 0:=fun _=>vnn i x p
namespace At4
variable {i:K→+*F} {x:F} {p q:K[X]} {n m:ℤ}
theorem weaken (h:At4 i x p n) (le:m<=n):At4 i x p m:=
 fun nz=>le.trans (h nz)
theorem mul (h:At4 i x p n) (g:At4 i x q m):At4 i x (p*q) (n+m):=by
 intro nz
 have pn:=left_ne_zero_of_mul nz
 have qn:=right_ne_zero_of_mul nz
 rw[AEW i x pn qn]
 exact add_le_add (h pn) (g qn)
theorem pow (h:At4 i x p n) (k:ℕ):At4 i x (p^k) (k*n):=by
 cases k with
 | zero=>simpa [At4] using jA i x (1:K[X])
 | succ k=>
  intro nz
  have pn:p≠0:=by intro z;simp[z] at nz
  rw[AJp i x pn]
  exact mul_le_mul_of_nonneg_left (h pn) (by positivity)
theorem add (h:At4 i x p n) (g:At4 i x q n):At4 i x (p+q) n:=by
 intro nz
 by_cases pn:p=0
 .rw[pn,zero_add] at nz ⊢;exact g nz
 by_cases qn:q=0
 .rw[qn,add_zero] at nz ⊢;exact h nz
 exact (le_min (h pn) (g qn)).trans (DUa i x nz pn qn rfl).1
theorem deriv (h:At4 i x p n):At4 i x p.derivative (n-1):=by
 intro nz
 have pn:p≠0:=by intro z;simp[z] at nz
 have v:=h pn
 have e:=rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero
  (p.map i) x (by rw[derivative_map];exact CBC i nz)
 rw[derivative_map] at e
 unfold v4 mult at v ⊢
 omega
theorem CHN [CharP F 2] (h:At4 i x p n) (k:ℕ):
  At4 i x (hasseDeriv k p) (n-k):=by
 intro nz
 have pn:p≠0:=by intro z;simp[z] at nz
 have v:=h pn
 let a:=(p.map i).rootMultiplicity x
 have dv:(X-C x)^(a-k)∣(hasseDeriv k p).map i:=by
  obtain ⟨P,eq⟩:=pow_rootMultiplicity_dvd (p.map i) x
  rw[<-hasseDeriv_map,eq]
  exact u0x x P a k
 have b:=(le_rootMultiplicity_iff (CBC i nz)).mpr dv
 unfold a at b
 unfold v4 mult at v ⊢
 omega
end At4
end
section
attribute [local irreducible] LY
variable {F:Type*} [Field F] (i:K→+*F) (x:F)
section
theorem BXR:v4 i x LY<=1:=by
 by_contra! h
 have v:=((GB3 i x ARA).mp h).2
 rw[ue4.1,Polynomial.map_C,eval_C] at v
 exact (_root_.map_ne_zero i).mpr ue4.2.1 v
theorem Bwa {A:Finset I} (h:0<v4 i x (loc A)):
  ∃ j∈A,x=i (BinaryIRSProfile.domain j):=by
 have z:=(BJ3 i x (udS A)).mp h
 rw[loc,Polynomial.map_prod,eval_prod,Finset.prod_eq_zero_iff] at z
 obtain ⟨j,hj,e⟩:=z
 rw[Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,eval_sub,eval_X,eval_C,sub_eq_zero] at e
 exact ⟨j,hj,e⟩
theorem CC7 (S:Ra D):
  v4 i x LY=v4 i x (loc (low D))+v4 i x (loc (off S))+v4 i x (loc (ueL S)):=by
 rw[C6C S,AEW i x (mul_ne_zero (udS _) (udS _)) (udS _),
   AEW i x (udS _) (udS _)]
theorem S8G (S:Ra D) (u:0<v4 i x (loc (off S))):
  v4 i x (loc (off S))=1/\v4 i x (loc (low D))=0/\v4 i x (loc (ueL S))=0/\
  v4 i x LY=1:=by
 have a:=BXR i x
 have b:=CC7 i x S
 have c:=vnn i x (loc (low D))
 have d:=vnn i x (loc (ueL S))
 omega
theorem PfP (S:Ra D):v4 i x (delta S)%2=0:=by
 obtain ⟨a,h⟩:=(uiP _).mp (show (delta S).derivative=0 from uif _)
 have an:a≠0:=by intro z;have v:=uiH S;simp[h,z] at v
 rw[h,AJp i x an]
 norm_num
theorem dR (S:Ra D) (h:0<v4 i x (delta S)):
  (S.R.map i).eval x=0->(S.R.derivative.map i).eval x≠0:=by
 intro r dr
 let e:K[X]→+*F:=(evalRingHom x).comp ((mapRingHom i).comp (compRingHom (X^2)))
 have hp:e S.p=0:=(BJ3 i x (uiH S)).mp h
 have hq:e S.q=0:=by
  change ((S.q.comp (X^2)).map i).eval x=0
  rw[S.GAT,Polynomial.map_pow,eval_pow,r,zero_pow (by decide)]
 have hc:e S.c=0:=by
  rw[Ra.R,ID3] at dr
  exact dr
 have hg:e S.D2=0:=by
  rw[Ra.D2,EuclideanDomain.gcd_eq_gcd_ab]
  simp[hp,hq]
 obtain ⟨u,v,eq⟩:=S.JiL
 have:=congrArg e eq
 simp[hg,hc] at this
theorem D1u (S:Ra D) (h:0<v4 i x (delta S)):
  S.R≠0/\v4 i x S.R<=1:=by
 have z:=dR i x S h
 have n:S.R≠0:=by intro hz;simp[hz] at z
 refine ⟨n,not_lt.mp ?_⟩
 intro b
 exact (GB3 i x n).mp b |>.elim z
theorem LLH (S:Ra D) (u:0<v4 i x (loc (off S))):
  ∃ j:I,x=i (BinaryIRSProfile.domain j)/\2<=D.k j/\S.Cxv j≠0:=by
 obtain ⟨j,hj,eq⟩:=Bwa i x u
 obtain ⟨hk,no⟩:=(Finset.mem_filter.mp hj).2
 exact ⟨j,eq,hk,fun hz=>no (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩)⟩
theorem Oy0 (S:Ra D) (u:0<v4 i x (loc (off S))) (h:0<v4 i x (delta S)):
  v4 i x S.R=0:=by
 obtain ⟨j,eq,_,no⟩:=LLH i x S u
 have d:=(BJ3 i x (uiH S)).mp h
 apply EJj
 intro z
 rw[eq,CMx] at z d
 have dz:=i.injective (d.trans (map_zero i).symm)
 have rz:=i.injective (z.trans (map_zero i).symm)
 rw[delta,eval_comp,eval_pow,eval_X] at dz
 exact no (by rw[Cxv,dz,rz,zero_mul,zero_add])
end
section
variable [CharP F 2]
theorem vop (a κ J:K[X]):
  At4 i x (op a κ J) (2*v4 i x a-2+v4 i x J):=by
 let A:=a4 i x a
 let B:=a4 i x J
 let XP:=jA i x κ
 have t:At4 i x (a*a.derivative+κ*a^2) (2*v4 i x a-1):=
  ((A.mul A.deriv).weaken (by omega)).add ((XP.mul (A.pow 2)).weaken (by omega))
 have s:At4 i x (a*hasseDeriv 2 a+a.derivative^2+κ*a*a.derivative) (2*v4 i x a-2):=
  (((A.mul (A.CHN 2)).weaken (by omega)).add ((A.deriv.pow 2).weaken (by omega))).add
   (((XP.mul A).mul A.deriv).weaken (by omega))
 exact ((((A.pow 2).mul (B.CHN 2)).weaken (by omega)).add
  ((t.mul B.deriv).weaken (by omega))).add (s.mul B)
namespace Frame
variable {S:Ra D} (f:Frame S)
theorem GVZ:
  2*v4 i x (D.gj 2)-2+v4 i x LY-4*(v4 i x LY-v4 i x (loc (off S))-v4 i x (loc (low D)))<=
   v4 i x f.E:=by
 have eq:=f.oe
 have nz:=mul_ne_zero (pow_ne_zero 4 (udS (ueL S))) f.en
 let J:=LY*(D.gj 1*S.R^2+D.gj 0*(S.p.comp (X^2))^2)
 have vn:At4 i x J (v4 i x LY):=by
  intro n
  exact Asa i x n (dvd_mul_right _ _)
 have e:At4 i x (BMH S f.κ) (2*v4 i x (D.gj 2)-2+v4 i x LY):=by
  intro n
  have jn:J≠0:=by
   change op (D.gj 2) f.κ J ≠0 at n
   intro z;simp[z,op] at n
  exact (add_le_add_right (vn jn) _).trans (vop i x (D.gj 2) f.κ J n)
 rw[eq] at e
 have b:=e nz
 rw[AEW i x (pow_ne_zero _ (udS _)) f.en,AJp i x (udS _)] at b
 have L9:=CC7 i x S
 omega
noncomputable def ueZ (D:Mt):=Finset.univ.filter fun j=>3<=D.k j
theorem urk:(loc (ueZ D)).natDegree=D.n3:=by
 unfold ueZ Mt.n3
 exact AXZ (Finset.univ.filter fun j:I=>3<=D.k j)
theorem ukH (h:0<v4 i x (loc (ueZ D))):
  v4 i x LY=1/\v4 i x (loc (ueZ D))=1:=by
 have dvd:loc (ueZ D)∣LY:=by
  rw[IEK]
  exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_univ _)
 have:=Asa i x ARA dvd
 have:=BXR i x
 omega
theorem uhC (UZ:0<v4 i x (loc (ueZ D))) (qn:f.q≠0):
  3<=v4 i x f.E/\1<=v4 i x f.q:=by
 obtain ⟨j,hj,hx⟩:=Bwa i x UZ
 have jk:3<=D.k j:=(Finset.mem_filter.mp hj).2
 let L:=X-C (BinaryIRSProfile.domain j)
 have ln:L≠0:=X_sub_C_ne_zero _
 have lt:0<v4 i x L:=by
  apply (BJ3 i x ln).mpr
  rw[hx,CMx];simp[L]
 have h:=Myk S f.κ f.mh j jk
 rw[f.oe] at h
 have op:=Asa i x (mul_ne_zero (pow_ne_zero 4 (udS _)) f.en) h
 rw[AJp i x ln,AEW i x (pow_ne_zero 4 (udS _)) f.en,AJp i x (udS _)] at op
 constructor
 .have hb:=BXR i x
  have hc:=CC7 i x S
  have hl:=vnn i x (loc (low D))
  have ho:=vnn i x (loc (off S))
  by_cases g:j∈ueL S
  .rw[if_pos g] at op;norm_num at op;omega
  .have ht:v4 i x (loc (ueL S))<=0:=by
    by_contra! hh
    obtain ⟨k,hk,e⟩:=Bwa i x hh
    have kj:k=j:=BinaryIRSProfile.domain.injective (i.injective (e.symm.trans hx))
    exact g (kj ▸ hk)
   rw[if_neg g] at op;norm_num at op;omega
 have bd:L^3∣D.gj 1:=(pow_dvd_pow _ (by omega:3<=2*D.k j-3)).trans
  (ujA.ul2 (D:=D) j)
 have dv:=dvd_mul_of_dvd_right bd (D.gj 2)
 have ab:At4 i x (D.gj 2*D.gj 1) 3:=by
  intro an
  have vv:=Asa i x an dv
  rw[AJp i x ln] at vv
  norm_num at vv;omega
 have dr:=ab.deriv
 rw[<-f.q2] at dr
 have l:=dr (pow_ne_zero 2 qn)
 rw[AJp i x qn] at l;norm_num at l;omega
end Frame
namespace Panel
variable {S:Ra D} {f:Frame S} (p:Panel f)
include p
omit p in
private theorem K9 (UZ:0<v4 i x (loc (Frame.ueZ D)))
    (bn:D.gj 1≠0):1<=v4 i x (D.gj 2)/\3<=v4 i x (D.gj 1):=by
 obtain ⟨j,hj,hx⟩:=Bwa i x UZ
 have jk:3<=D.k j:=(Finset.mem_filter.mp hj).2
 let L:=X-C (BinaryIRSProfile.domain j)
 have ln:L≠0:=X_sub_C_ne_zero _
 have lt:0<v4 i x L:=by
  apply (BJ3 i x ln).mpr
  rw[hx,CMx];simp[L]
 have dv (n:ℕ) (g:K[X]) (d:L^n∣g):At4 i x g (n:ℤ):=by
  intro gn
  have:=Asa i x gn d
  rw[AJp i x ln] at this
  exact (le_mul_of_one_le_right (Int.natCast_nonneg n) lt).trans this
 exact ⟨dv 1 _ ((pow_dvd_pow _ (by omega:1<=2*D.k j-5)).trans
   (D.utB j)) D.ucc,
  dv 3 _ ((pow_dvd_pow _ (by omega:3<=2*D.k j-3)).trans
   (ujA.ul2 (D:=D) j)) bn⟩
theorem M6i (UZ:0<v4 i x (loc (Frame.ueZ D))):
    1<=v4 i x p.g/\ (p.J≠0 ->2<=v4 i x p.J):=by
 have bn:D.gj 1≠0:=left_ne_zero_of_mul (show D.gj 1*loc (low D)^2≠0 by
   rw[p.mm];exact mul_ne_zero ARA p.mn)
 obtain ⟨a,b⟩:=K9 i x UZ bn
 have eq:=congrArg (v4 i x) p.mm
 rw[AEW i x bn (pow_ne_zero _ (udS _)),AJp i x (udS _),
   AEW i x ARA p.mn] at eq
 have n:=(Frame.ukH i x UZ).1
 have l:=vnn i x (loc (low D))
 have m:2<=v4 i x p.m:=by norm_num at eq;omega
 have e:=(Frame.uhC i x f UZ p.qn).1
 constructor
 .have h:=((a4 i x (D.gj 2)).mul (a4 i x p.m)).deriv
  rw[<-p.gg] at h
  have k:=h (pow_ne_zero 2 p.gn)
  rw[AJp i x p.gn] at k
  norm_num at k
  omega
 .intro jn
  have h:=((a4 i x (D.gj 2)).mul (a4 i x f.E)).deriv
  rw[<-p.js] at h
  have k:=h (pow_ne_zero 2 jn)
  rw[AJp i x jn] at k
  norm_num at k
  omega
theorem Opt (wn:p.wr ≠0):
  v4 i x (delta S)+2*v4 i x (loc (off S))+2*v4 i x (loc (Frame.ueZ D))<=
    v4 i x p.wr:=by
 have d:=vnn i x (delta S)
 have o:=vnn i x (loc (off S))
 have b:=vnn i x f.B
 have a:=vnn i x (D.gj 2)
 have l:=vnn i x (loc (low D))
 have g:=vnn i x p.g
 have v:=vnn i x (loc (Frame.ueZ D))
 have bd:=Asa i x (pow_ne_zero 2 f.bn) f.bd
 rw[AEW i x (uiH S) (pow_ne_zero _ (udS _)),AJp i x (udS _),AJp i x f.bn] at bd
 norm_num at bd
 have triple:0<v4 i x (loc (Frame.ueZ D)) ->
    v4 i x (loc (Frame.ueZ D))=1/\ 1<=v4 i x (D.gj 2)/\ 1<=v4 i x p.g:=by
  intro UZ
  have bn:D.gj 1≠0:=left_ne_zero_of_mul (show D.gj 1*loc (low D)^2≠0 by
   rw[p.mm];exact mul_ne_zero ARA p.mn)
  exact ⟨(Frame.ukH i x UZ).2,(K9 i x UZ bn).1,(p.M6i i x UZ).1⟩
 by_cases pos:0<v4 i x (delta S)+2*v4 i x (loc (off S))
 .let base:=v4 i x (delta S)+2*v4 i x (loc (off S))+2*v4 i x (loc (Frame.ueZ D))
  have num:=((a4 i x (D.gj 2)).mul (a4 i x (loc (low D)))).mul (a4 i x f.B)
  have denom:=(a4 i x (delta S)).mul ((a4 i x (loc (off S))).pow 2)
  have hg:At4 i x (p.g*f.H) base:=by
   exact ((a4 i x p.g).mul (denom.mul num.deriv)).weaken (by unfold base;omega)
  have qj:At4 i x (f.Q*p.J) base:=by
   intro nz
   have jn:=right_ne_zero_of_mul nz
   have h:=denom.mul ((num.mul (a4 i x p.g)).mul (a4 i x f.Q)).deriv
   change At4 i x (f.Yj p.g) _ at h
   rw[p.jy] at h
   have z:=h (mul_ne_zero (pow_ne_zero 2 p.nQ) jn)
   rw[AEW i x (pow_ne_zero _ p.nQ) jn,AJp i x p.nQ] at z
   rw[AEW i x p.nQ jn]
   unfold base;omega
  exact (hg.add qj) wn
 by_cases UZ:0<v4 i x (loc (Frame.ueZ D))
 .obtain ⟨vt,va,vg⟩:=triple UZ
  have e:=(Frame.uhC i x f UZ p.qn).1
  have j:At4 i x p.J 2:=(p.M6i i x UZ).2
  have ACX:At4 i x (p.g^2*f.E) 4:=
   (((a4 i x p.g).pow 2).mul (a4 i x f.E)).weaken (by omega)
  have AM1:At4 i x (p.m*p.J^2) 4:=
   ((jA i x p.m).mul (j.pow 2)).weaken (by omega)
  have hh:=((jA i x (C f.μ)).mul (a4 i x (D.gj 2))).mul (ACX.add AM1)
  rw[<-p.Lqb] at hh
  have k:=hh (pow_ne_zero 2 wn)
  rw[AJp i x wn] at k
  omega
 have:=vnn i x p.wr;omega
end Panel
end
section
variable [IsAlgClosed F]
omit [IsAlgClosed F] in
theorem EYZ (P:K[X]):(P.map i).natDegree=P.natDegree:=
 natDegree_map_eq_of_injective i.injective _
omit [IsAlgClosed F] in
theorem A18 (P:K[X]) (s:Finset F):
  (∑ x∈s,v4 i x P)<=(P.natDegree:ℤ):=by
 have b:=Int.ofNat_le.mpr (uj9 (P.map i) s)
 rw[EYZ] at b
 simpa only [v4,mult,Nat.cast_sum] using b
theorem BDw (P:K[X]) (s:Finset F) (ss:(P.map i).roots.toFinset ⊆ s):
  (∑ x∈s,v4 i x P)=(P.natDegree:ℤ):=by
 have b:=congrArg (fun n:ℕ=>(n:ℤ)) (ujo (P.map i) s ss)
 rw[EYZ] at b
 simpa only [v4,mult,Nat.cast_sum] using b
namespace Panel
variable {S:Ra D} {f:Frame S} (p:Panel f)
theorem OwV [CharP F 2] (i:K→+*F) (Dnf:1000*(cost D:ℤ)+1275*((loc (low D)).natDegree:ℤ)<=317986000+1200*(D.n3:ℤ)):p.wr=0:=by
 by_contra wn
 let A:=loc (Frame.ueZ D)
 let s:=(((delta S).map i).roots.toFinset ∪ ((loc (off S)).map i).roots.toFinset) ∪ (A.map i).roots.toFinset
 have h:=Finset.sum_le_sum (s:=s) (fun x _=>p.Opt i x wn)
 simp only[Finset.sum_add_distrib,<-Finset.mul_sum] at h
 rw[BDw i (delta S) s (Finset.subset_union_left.trans Finset.subset_union_left),
   BDw i (loc (off S)) s (Finset.subset_union_right.trans Finset.subset_union_left),
   BDw i A s Finset.subset_union_right] at h
 have ta:A.natDegree=D.n3:=Frame.urk
 have k:=p.Opu Dnf wn
 have w:=A18 i p.wr s
 omega
end Panel
end
end
section
attribute [local irreducible] LY
namespace Yx
variable {S:Ra D} (f:Yx S) {F:Type*} [Field F] (i:K→+*F) (x:F)
theorem vΔ:v4 i x (delta S)=2*v4 i x f.Δ:=by rw[<-f.dd,AJp i x f.dn];norm_num
theorem vR (d:0<v4 i x f.Δ):At4 i x S.R (v4 i x (loc (ueL S))):=by
 intro rn
 have g:v4 i x (loc (ueL S))<=1:=by
  have:=CC7 i x S
  have:=BXR i x
  have:=vnn i x (loc (low D))
  have:=vnn i x (loc (off S))
  omega
 by_cases z:0<v4 i x (loc (ueL S))
 .obtain ⟨j,hj,hx⟩:=Bwa i x z
  have hp:=(Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
  have u:=(BJ3 i x (uiH S)).mp (by rw[f.vΔ];omega)
  rw[hx,CMx] at u
  have du:=i.injective (u.trans (map_zero i).symm)
  rw[delta,eval_comp,eval_pow,eval_X] at du
  rw[Ra.BLZ,Cxv,du,zero_mul,zero_add] at hp
  have r:=(BJ3 i x rn).mpr (by rw[hx,CMx,hp,map_zero])
  omega
 have:=vnn i x S.R
 omega
theorem vk:At4 i x f.K0 (v4 i x f.Δ+v4 i x f.q1-1):=by
 rw[K0,Q,f.qd]
 exact ((jA i x _).mul (((a4 i x _).mul (a4 i x _)).mul (jA i x _))).deriv.weaken (by omega)
theorem vz:
  min (4*v4 i x f.Δ-2*v4 i x (loc (ueL S))) (v4 i x f.q1)<=
   v4 i x f.Z0+v4 i x (loc (off S)):=by
 have h:=vnn i x f.Z0
 have o:=vnn i x (loc (off S))
 have g:=vnn i x (loc (ueL S))
 by_cases d:0<v4 i x f.Δ
 case neg=>omega
 have rw0:f.Δ∣f.r:=by
  apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:2≠0)).mp
  rw[f.dd,f.r2,(uuj S).2.2]
  exact dvd_mul_right _ _
 have M9:At4 i x f.r (v4 i x f.Δ):=fun rn=>Asa i x rn rw0
 let k:=min (4*v4 i x f.Δ-2*v4 i x (loc (ueL S))) (v4 i x f.q1)
 have fz:At4 i x (f.r*(delta S)^2+f.q*S.R^2)
   (v4 i x f.Δ+2*v4 i x (loc (ueL S))+k):=by
  rw[f.qd]
  unfold k
  have:=f.vΔ i x
  exact ((M9.mul ((a4 i x _).pow 2)).weaken (by omega)).add
   ((((a4 i x _).mul (a4 i x _)).mul ((f.vR i x d).pow 2)).weaken (by omega))
 rw[f.za] at fz
 have gn:=pow_ne_zero 2 (udS (ueL S))
 have ii:=fz (mul_ne_zero (mul_ne_zero (mul_ne_zero f.dn gn) (udS _)) f.zn)
 rw[AEW i x (mul_ne_zero (mul_ne_zero f.dn gn) (udS _)) f.zn,
  AEW i x (mul_ne_zero f.dn gn) (udS _),AEW i x f.dn gn,AJp i x (udS _)] at ii
 unfold k at ii
 omega
theorem vb:
  min (v4 i x f.q1+v4 i x f.Z0) (4*v4 i x f.Δ+3*v4 i x (loc (off S)))<=
   v4 i x (loc (off S))+2*v4 i x f.B:=by
 have g:=(DUa i x (mul_ne_zero (udS _) (pow_ne_zero 2 f.Bn))
  (mul_ne_zero f.q1n f.zn)
  (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (uiH S)) (pow_ne_zero 3 (udS _))) f.cn)
  f.bz).1
 rw[AEW i x (udS _) (pow_ne_zero _ f.Bn),AJp i x f.Bn,
  AEW i x f.q1n f.zn,AEW i x (mul_ne_zero (pow_ne_zero _ (uiH S)) (pow_ne_zero _ (udS _))) f.cn,
  AEW i x (pow_ne_zero _ (uiH S)) (pow_ne_zero _ (udS _)),
  AJp i x (uiH S),f.vΔ,AJp i x (udS _)] at g
 have:=vnn i x f.C0
 omega
end Yx
namespace Frame
variable {F:Type*} [Field F] (i:K→+*F) (x:F)
theorem u5U {S:Ra D} (bn:D.gj 1≠0) (j:I) (hj:x=i (BinaryIRSProfile.domain j)) (jk:3<=D.k j):
  At4 i x (S.R+delta S*C (D.y j)) (v4 i x (loc (ueL S)))/\
  At4 i x (D.gj 2*(C (D.y j))^4+D.gj 1*(C (D.y j))^2+D.gj 0) 5/\
  3<=v4 i x (D.gj 1)/\1<=v4 i x (D.gj 2):=by
 let ℓ:=X-C (BinaryIRSProfile.domain j)
 have ln:ℓ≠0:=X_sub_C_ne_zero _
 have lt:0<v4 i x ℓ:=by
  apply (BJ3 i x ln).mpr
  rw[hj,CMx];simp[ℓ]
 have div (n:ℕ) (g:K[X]) (d:ℓ^n∣g):At4 i x g (n:ℤ):=by
  intro gn
  have:=Asa i x gn d
  rw[AJp i x ln] at this
  exact (le_mul_of_one_le_right (Int.natCast_nonneg n) lt).trans this
 refine ⟨?_,div 5 _ ((pow_dvd_pow _ (by omega:5<=2*D.k j-1)).trans (DoB D j)),
   div 3 _ ((pow_dvd_pow _ (by omega:3<=2*D.k j-3)).trans
    (ujA.ul2 (D:=D) j)) bn,
   div 1 _ ((pow_dvd_pow _ (by omega:1<=2*D.k j-5)).trans (D.utB j)) D.ucc⟩
 intro nz
 by_cases hg:0<v4 i x (loc (ueL S))
 case neg=>have:=vnn i x (S.R+delta S*C (D.y j));omega
 obtain ⟨k,hk,hx⟩:=Bwa i x hg
 have kj:k=j:=BinaryIRSProfile.domain.injective (i.injective (hx.symm.trans hj))
 subst k
 have val:=uvu S (Finset.mem_filter.mp hk).1
 have y:0<v4 i x (S.R+delta S*C (D.y j)):=by
  apply (BJ3 i x nz).mpr
  rw[hj,CMx,eval_add,eval_mul,eval_C,val]
  simp[delta,CharTwo.add_self_eq_zero]
 have:=BXR i x
 have:=CC7 i x S
 have:=vnn i x (loc (low D))
 have:=vnn i x (loc (off S))
 omega
end Frame
private theorem Lg {h o d r z b p a e cd v:ℤ} (hg:0<=h) (oo:0<=o) (dd:0<=d)
  (rr:0<=r) (ze:0<=z) (bb:0<=b) (pp:0<=p) (s:h+o<=1)
  (za:min (4*d-2*h) r<=z+o) (ba:min (r+z) (4*d+3*o)<=o+2*b)
  (pn:min (d+(d+r-1)) (a+b+cd)<=p)
  (pv:r+min b (o+z+(d+r-1))<=3*d+4*o+p)
  (dc:r+z<=4*d+3*o+cd+1) (cp:0<=cd) (ap:0<=a) (en:0<=e)
  (DJn:min (2*(2*o+d+b-1)) (h+o)<=a+e)
  (tr:0<v->v=1/\3<=e/\1<=a/\(e=3 ->o=0/\1<=d+b/\d+b<=2/\2<=d+r)):r+4*v<=p+2*o+e:=by
 have ub:r<=p+2*o+1:=by
  by_cases dz:d=0
  .lia
  by_cases q:r<=2*d
  .lia
  lia
 by_cases t:0<v
 .obtain ⟨ht,he,ha,AsB⟩:=tr t
  by_cases eq:e=3
  .obtain ⟨oo1,lo,hi,dq⟩:=AsB eq
   by_cases dz:d=0
   .lia
   lia
  by_cases dz:d=0
  .lia
  by_cases q:r<=2*d<;>lia
 by_cases g:0<e
 .lia
 by_cases dz:d=0
 .lia
 by_cases q:r<=2*d
 .lia
 lia
namespace Yx
variable {S:Ra D}
private theorem Ls (f:Yx S) (y:K):
  op (D.gj 2) f.κ (LY*(D.gj 1*(S.R+delta S*C y)^2+
   (D.gj 2*(C y)^4+D.gj 1*(C y)^2+D.gj 0)*(delta S)^2))=
    loc (ueL S)^4*f.E:=by
 obtain ⟨Δ,hd⟩:=(uiP _).mp
  (show (delta S).derivative=0 from uif _)
 have dd:Δ^2=delta S:=hd.symm
 rw[<-f.oe]
 unfold BMH
 change _=op _ _ (LY*(D.gj 1*S.R^2+D.gj 0*(delta S)^2))
 rw[show LY*(D.gj 1*(S.R+delta S*C y)^2+
     (D.gj 2*(C y)^4+D.gj 1*(C y)^2+D.gj 0)*(delta S)^2)=
    LY*(D.gj 1*S.R^2+D.gj 0*(delta S)^2)+(Δ*C y)^4*(D.gj 2*LY) by
      rw[add_pow_char _ _ 2,<-dd]
      linear_combination LY*D.gj 1*(C y)^2*Δ^4*CharTwo.two_eq_zero (R:=K[X]),
   op_add,ukk _ _ _ _ (ufG _) (uku _),
   Cyi _ _ _ f.mh,mul_zero,add_zero]
variable {S:Ra D} (f:Yx S) {F:Type*} [Field F] (i:K→+*F) (x:F)
theorem M6h (UZ:0<v4 i x (loc (Frame.ueZ D))):
    1<=v4 i x (D.gj 2):=by
 obtain ⟨j,hj,hx⟩:=Bwa i x UZ
 have jk:3<=D.k j:=(Finset.mem_filter.mp hj).2
 let L:=X-C (BinaryIRSProfile.domain j)
 have ad:L∣D.gj 2:=by
  rw[<-pow_one L]
  exact (pow_dvd_pow _ (by omega:1<=2*D.k j-5)).trans (D.utB j)
 have ln:L≠0:=X_sub_C_ne_zero _
 have lt:0<v4 i x L:=by
  apply (BJ3 i x ln).mpr
  rw[hx,CMx];simp[L]
 have h:=Asa i x D.ucc ad
 omega
theorem F8x (UZ:0<v4 i x (loc (Frame.ueZ D))):
 3<=v4 i x f.E:=by
 obtain ⟨j,hj,hx⟩:=Bwa i x UZ
 have jk:3<=D.k j:=(Finset.mem_filter.mp hj).2
 let L:=X-C (BinaryIRSProfile.domain j)
 have ln:L≠0:=X_sub_C_ne_zero _
 have lt:0<v4 i x L:=by
  apply (BJ3 i x ln).mpr
  rw[hx,CMx];simp[L]
 have h:=Myk S f.κ f.mh j jk
 rw[f.oe] at h
 have op:=Asa i x (mul_ne_zero (pow_ne_zero 4 (udS _)) f.en) h
 rw[AJp i x ln,AEW i x (pow_ne_zero 4 (udS _)) f.en,AJp i x (udS _)] at op
 have hb:=BXR i x
 have hc:=CC7 i x S
 have hl:=vnn i x (loc (low D))
 have ho:=vnn i x (loc (off S))
 by_cases g:j∈ueL S
 .rw[if_pos g] at op;norm_num at op;omega
 .have ht:v4 i x (loc (ueL S))<=0:=by
   by_contra! hh
   obtain ⟨k,hk,e⟩:=Bwa i x hh
   have kj:k=j:=BinaryIRSProfile.domain.injective (i.injective (e.symm.trans hx))
   exact g (kj ▸ hk)
  rw[if_neg g] at op;norm_num at op;omega
theorem MDP (nz:f.C0.derivative≠0):
  v4 i x f.q1+v4 i x f.Z0<=4*v4 i x f.Δ+3*v4 i x (loc (off S))+v4 i x f.C0.derivative+1:=by
 have a:At4 i x (f.Q*f.Y)
   (v4 i x f.Δ+v4 i x f.q1+v4 i x (loc (low D))+
    (v4 i x f.Δ+v4 i x (loc (low D))+v4 i x (loc (off S))+v4 i x f.Z0)):=by
  rw[Q,«Y»,f.qd]
  exact (((a4 i x _).mul (a4 i x _)).mul (a4 i x _)).mul
   ((((a4 i x _).mul (a4 i x _)).mul (a4 i x _)).mul (a4 i x _))
 have c:=a.deriv
 rw[f.YQ] at c
 have dn:=pow_ne_zero 3 (uiH S)
 have ln:=pow_ne_zero 2 (udS (low D))
 have onz:=pow_ne_zero 4 (udS (off S))
 have q:=c (mul_ne_zero (mul_ne_zero (mul_ne_zero dn ln) onz) nz)
 rw[AEW i x (mul_ne_zero (mul_ne_zero dn ln) onz) nz,AEW i x (mul_ne_zero dn ln) onz,
    AEW i x dn ln,AJp i x (uiH _),AJp i x (udS _),AJp i x (udS _),f.vΔ] at q
 norm_num at q
 omega
theorem O27:
 min (2*(2*v4 i x (loc (off S))+v4 i x f.Δ+v4 i x f.B-1))
    (v4 i x (loc (ueL S))+v4 i x (loc (off S)))<=v4 i x (D.gj 2)+v4 i x f.E:=by
 have hd:At4 i x f.H (2*v4 i x (loc (off S))+v4 i x f.Δ+v4 i x f.B-1):=by
  rw[H]
  exact (((a4 i x _).pow 2).mul ((((jA i x _).mul (a4 i x _)).mul (jA i x _)).mul (a4 i x _)).deriv).weaken (by omega)
 have h:=hd f.Hn
 have t:=(DUa i x (mul_ne_zero (mul_ne_zero (C_ne_zero.mpr f.mn) D.ucc) f.en)
  (pow_ne_zero 2 f.Hn) (mul_ne_zero ARA (pow_ne_zero 2 f.Jn)) f.Hsq).1
 rw[AEW i x (mul_ne_zero (C_ne_zero.mpr f.mn) D.ucc) f.en,
  AEW i x (C_ne_zero.mpr f.mn) D.ucc,DFJ,AJp i x f.Hn,
  AEW i x ARA (pow_ne_zero _ f.Jn),AJp i x f.Jn] at t
 have:=vnn i x f.J
 have:=CC7 i x S
 have:=vnn i x (loc (low D))
 norm_num at t
 omega
private theorem K4 [CharP F 2] (UZ:0<v4 i x (loc (Frame.ueZ D)))
    (te:v4 i x f.E=3):
    v4 i x (loc (off S))=0/\
    1<=v4 i x f.Δ+v4 i x f.B/\ v4 i x f.Δ+v4 i x f.B<=2/\
    2<=v4 i x f.Δ+v4 i x f.q1:=by
 obtain ⟨nv,tv⟩:=Frame.ukH i x UZ
 have bn:D.gj 1≠0:=left_ne_zero_of_mul (show D.gj 1*loc (low D)^2≠0 by
  rw[f.mm];exact mul_ne_zero ARA f.m0)
 obtain ⟨j,hj,hx⟩:=Bwa i x UZ
 obtain ⟨r,c,b,a⟩:=Frame.u5U (S:=S) i x bn j hx (Finset.mem_filter.mp hj).2
 let P:=LY*(D.gj 1*(S.R+delta S*C (D.y j))^2+
   (D.gj 2*(C (D.y j))^4+D.gj 1*(C (D.y j))^2+D.gj 0)*(delta S)^2)
 have he:op (D.gj 2) f.κ P=loc (ueL S)^4*f.E:=f.Ls (D.y j)
 have hn:op (D.gj 2) f.κ P≠0:=by
  rw[he];exact mul_ne_zero (pow_ne_zero _ (udS _)) f.en
 have jn:P≠0:=by intro z;simp[z,op] at hn
 have va:=vnn i x (loc (low D))
 have vb:=vnn i x (loc (off S))
 have vc:=vnn i x (loc (ueL S))
 have vs:=CC7 i x S
 have vj:4+2*v4 i x (loc (ueL S))<=v4 i x P:=by
  have b2:=(a4 i x (D.gj 1)).mul (r.pow 2)
  have c2:=c.mul ((jA i x (delta S)).pow 2)
  have hv:=((a4 i x LY).mul ((b2.weaken (min_le_left _ _)).add (c2.weaken (min_le_right _ _)))) jn
  unfold P
  norm_num at hv
  omega
 have vo:=vop i x (D.gj 2) f.κ P hn
 have eq:=congrArg (v4 i x) he
 rw[AEW i x (pow_ne_zero _ (udS _)) f.en,AJp i x (udS _)] at eq
 norm_num at eq
 have al:v4 i x (D.gj 2)=1:=by omega
 have ol:v4 i x (loc (off S))=0:=by omega
 have ll:v4 i x (loc (low D))=0:=by omega
 have qq:2<=v4 i x f.Δ+v4 i x f.q1:=by
  have t:=((a4 i x (D.gj 2)).mul (a4 i x (D.gj 1))).deriv
  rw[<-f.q2] at t
  have v:=t (pow_ne_zero 2 f.qn)
  rw[AJp i x f.qn,f.qd,AEW i x f.dn f.q1n] at v
  norm_num at v;omega
 have hd:v4 i x f.H=2:=by
  have t:=(DUa i x (mul_ne_zero (mul_ne_zero (C_ne_zero.mpr f.mn) D.ucc) f.en)
   (pow_ne_zero 2 f.Hn) (mul_ne_zero ARA (pow_ne_zero 2 f.Jn)) f.Hsq).2
  rw[AEW i x (mul_ne_zero (C_ne_zero.mpr f.mn) D.ucc) f.en,
   AEW i x (C_ne_zero.mpr f.mn) D.ucc,DFJ,AJp i x f.Hn,
   AEW i x ARA (pow_ne_zero _ f.Jn),AJp i x f.Jn] at t
  norm_num at t
  omega
 let W:=D.gj 2*f.Δ*loc (low D)*f.B
 have wn:W≠0:=mul_ne_zero (mul_ne_zero (mul_ne_zero D.ucc f.dn) (udS _)) f.Bn
 have wd:W.derivative≠0:=right_ne_zero_of_mul (show loc (off S)^2*W.derivative≠0 from f.Hn)
 have hW:v4 i x W.derivative=2:=by
  change v4 i x (loc (off S)^2*W.derivative)=2 at hd
  rw[AEW i x (pow_ne_zero _ (udS _)) wd,AJp i x (udS _)] at hd
  omega
 have wv:v4 i x W=1+v4 i x f.Δ+v4 i x f.B:=by
  unfold W
  rw[AEW i x (mul_ne_zero (mul_ne_zero D.ucc f.dn) (udS _)) f.Bn,
   AEW i x (mul_ne_zero D.ucc f.dn) (udS _),AEW i x D.ucc f.dn,al,ll]
  omega
 have dlo:=vnn i x f.Δ
 have blo:=vnn i x f.B
 have val:1<v4 i x W:=(GB3 i x wn).mpr
   ⟨(BJ3 i x wn).mp (by omega),(BJ3 i x wd).mp (by omega)⟩
 have deg:=(a4 i x W).deriv wd
 omega
theorem O5u [CharP F 2] (nz:f.C0.derivative≠0) (vn:f.V≠0):
  v4 i x f.q1+4*v4 i x (loc (Frame.ueZ D))<=v4 i x f.V+2*v4 i x (loc (off S))+v4 i x f.E:=by
 have g:=vnn i x (loc (ueL S))
 have o:=vnn i x (loc (off S))
 have r:=vnn i x f.q1
 have b:=vnn i x f.B
 have z:=vnn i x f.Z0
 have p:=vnn i x f.V
 have d:=vnn i x f.Δ
 have s:v4 i x (loc (ueL S))+v4 i x (loc (off S))<=1:=by
  have:=CC7 i x S
  have:=BXR i x
  have:=vnn i x (loc (low D))
  omega
 have pn:min (v4 i x f.Δ+(v4 i x f.Δ+v4 i x f.q1-1))
   (v4 i x (D.gj 2)+v4 i x f.B+v4 i x f.C0.derivative)<=v4 i x f.V:=by
  have c:=((a4 i x f.Δ).mul (jA i x f.C0)).mul (f.vk i x)
  have f0:=((jA i x (C f.γ)).mul (a4 i x (D.gj 2))).mul (jA i x (loc (low D)))
  have h:=(f0.mul (a4 i x f.B)).mul (a4 i x f.C0.derivative)
  exact ((c.weaken (by omega)).add (h.weaken (by omega))) vn
 have pv:v4 i x f.q1+min (v4 i x f.B) (v4 i x (loc (off S))+v4 i x f.Z0+(v4 i x f.Δ+v4 i x f.q1-1))<=
   3*v4 i x f.Δ+4*v4 i x (loc (off S))+v4 i x f.V:=by
  have a:=(a4 i x f.B).mul (jA i x f.W)
  have u:=((a4 i x (loc (off S))).mul (a4 i x f.Z0)).mul (f.vk i x)
  have v:=mul_ne_zero (mul_ne_zero (pow_ne_zero 3 f.dn) (pow_ne_zero 4 (udS (off S)))) vn
  have h:At4 i x (f.Δ^3*loc (off S)^4*f.V)
    (v4 i x f.q1+min (v4 i x f.B) (v4 i x (loc (off S))+v4 i x f.Z0+(v4 i x f.Δ+v4 i x f.q1-1))):=by
   rw[f.X7]
   exact (a4 i x f.q1).mul ((a.weaken (by omega)).add (u.weaken (by omega)))
  have n:=h v
  rw[AEW i x (mul_ne_zero (pow_ne_zero _ f.dn) (pow_ne_zero _ (udS _))) vn,
    AEW i x (pow_ne_zero _ f.dn) (pow_ne_zero _ (udS _)),
    AJp i x f.dn,AJp i x (udS _)] at n
  omega
 exact Lg g o d r z b p s (f.vz i x) (f.vb i x) pn pv (f.MDP i x nz)
   (vnn i x _) (vnn i x _) (vnn i x _) (f.O27 i x)
   (fun UZ=>⟨(Frame.ukH i x UZ).2,f.F8x i x UZ,M6h i x UZ,f.K4 i x UZ⟩)
end Yx
section
namespace Yx
variable {S:Ra D} (f:Yx S)
theorem Rft (nz:f.C0.derivative≠0):
  3*(delta S).natDegree+2*(loc (low D)).natDegree+4*(loc (off S)).natDegree+f.C0.derivative.natDegree<=
  f.Q.natDegree+f.Y.natDegree:=by
 have v:=u2j f.Q f.Y
 have d:=pow_ne_zero 3 (uiH S)
 have l:=pow_ne_zero 2 (udS (low D))
 have o:=pow_ne_zero 4 (udS (off S))
 rw[f.YQ,natDegree_mul (mul_ne_zero (mul_ne_zero d l) o) nz,natDegree_mul (mul_ne_zero d l) o,
  natDegree_mul d l,natDegree_pow,natDegree_pow,natDegree_pow] at v
 omega
theorem Piu:
  f.V.natDegree<=max (f.Δ.natDegree+f.C0.natDegree+f.K0.natDegree)
   (cost D+(loc (low D)).natDegree+f.B.natDegree+f.C0.derivative.natDegree):=by
 unfold V
 apply (natDegree_add_le _ _).trans
 apply max_le_max
 .exact natDegree_mul_le.trans (Nat.add_le_add natDegree_mul_le le_rfl)
 .have d:=(Aiy D).1
  have a:=(natDegree_mul_le (p:=C f.γ) (q:=D.gj 2))
  rw[natDegree_C] at a
  refine natDegree_mul_le.trans (Nat.add_le_add ?_ le_rfl)
  apply natDegree_mul_le.trans
  exact Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add (a.trans (by omega)) le_rfl)) le_rfl
theorem Hrf:
  (loc (off S)).natDegree+2*f.B.natDegree<=
   max (f.q1.natDegree+f.Z0.natDegree) (2*(delta S).natDegree+3*(loc (off S)).natDegree+f.C0.natDegree):=by
 have v:=natDegree_add_le (f.q1*f.Z0) ((delta S)^2*loc (off S)^3*f.C0)
 rw[<-f.bz,natDegree_mul (udS _) (pow_ne_zero _ f.Bn),natDegree_pow] at v
 have d:=pow_ne_zero 2 (uiH S)
 have o:=pow_ne_zero 3 (udS (off S))
 rw[natDegree_mul f.q1n f.zn,natDegree_mul (mul_ne_zero d o) f.cn,natDegree_mul d o,
  natDegree_pow,natDegree_pow] at v
 exact v
end Yx
end
namespace Yx
variable {S:Ra D} (f:Yx S)
section
variable {F:Type*} [Field F] (i:K→+*F) (x:F)
private theorem LP {h o d r z b p a c w v:ℤ}
 (hn:0<=h) (on:0<=o) (dn:0<=d) (rn:0<=r) (zn:0<=z) (bn:0<=b) (pn:0<=p) (wn:0<=w)
 (an:0<=a) (cn:0<=c) (vn:0<=v) (vx:v<=1) (s:h+o<=1)
 (za:min (4*d-2*h) r<=z+o) (ba:min (r+z) (4*d+3*o)<=o+2*b)
 (dc:r+z<=4*d+3*o+c+1)
 (win:a=0 ->0<h+o ->0<r ->1<=w)
 (tr:0<v ->1<=a/\ 2<=w/\ 2<=d+r)
 (first:min (d+(d+r+v-1)) (a+b+c)<=p)
 (next:r+min (b+w) (o+z+(d+r+v-1))<=3*d+4*o+p):
 r+v<=p+2*o:=by
 by_cases UZ:v=1
 .obtain ⟨va,ww,dr⟩:=tr (by lia)
  by_cases dz:d=0
  .lia
  by_cases q:r<=2*d
  .lia
  lia
 by_cases dz:d=0
 .lia
 by_cases q:r<=2*d
 .lia
 lia
theorem M5A:f.W^2=C f.μ*(f.m*f.E).derivative:=by
 apply mul_left_cancel₀ (pow_ne_zero 2 D.ucc)
 rw[<-mul_pow,<-f.PW,f.Psq]
 ring
private theorem Ln (n m:ℤ) (nn:n<=v4 i x f.m)
    (en:2*m<=n+v4 i x f.E-1):At4 i x f.W m:=by
 intro wn
 have d:=((jA i x (C f.μ)).mul (((a4 i x f.m).mul (a4 i x f.E)).deriv))
 rw[<-f.M5A] at d
 have u:=d (pow_ne_zero 2 wn)
 rw[AJp i x wn] at u
 omega
private theorem K2 [CharP F 2] (UZ:0<v4 i x (loc (Frame.ueZ D))):
 1<=v4 i x (D.gj 2)/\ 1<=v4 i x f.g/\ 2<=v4 i x f.Δ+v4 i x f.q1/\ At4 i x f.W 2:=by
 have bn:D.gj 1≠0:=left_ne_zero_of_mul (show D.gj 1*loc (low D)^2≠0 by
   rw[f.mm];exact mul_ne_zero ARA f.m0)
 obtain ⟨j,hj,hx⟩:=Bwa i x UZ
 obtain ⟨_,_,b,a⟩:=Frame.u5U (S:=S) i x bn j hx (Finset.mem_filter.mp hj).2
 have eq:=congrArg (v4 i x) f.mm
 rw[AEW i x bn (pow_ne_zero _ (udS _)),AJp i x (udS _),
  AEW i x ARA f.m0] at eq
 have n:=(Frame.ukH i x UZ).1
 have l:=vnn i x (loc (low D))
 have m:2<=v4 i x f.m:=by omega
 refine ⟨a,?_,?_,f.Ln i x 2 2 m (by have:=f.F8x i x UZ;omega)⟩
 .have h:=((a4 i x (D.gj 2)).mul (a4 i x f.m)).deriv
  rw[<-f.gg] at h
  have k:=h (pow_ne_zero 2 f.gn)
  rw[AJp i x f.gn] at k
  omega
 .have t:=((a4 i x (D.gj 2)).mul (a4 i x (D.gj 1))).deriv
  rw[<-f.q2] at t
  have u:=t (pow_ne_zero 2 f.qn)
  rw[AJp i x f.qn,f.qd,AEW i x f.dn f.q1n] at u
  omega
private theorem LR (ep:0<v4 i x f.E) (aa:v4 i x (D.gj 2)=0)
 (ho:0<v4 i x (loc (ueL S))+v4 i x (loc (off S))) (rr:0<v4 i x f.q1):
 At4 i x f.W 1:=by
 have u:1<=v4 i x LY:=by
  have:=CC7 i x S
  have:=vnn i x (loc (low D))
  omega
 have qq:v4 i x f.Q>=1:=by
  rw[Q,f.qd,AEW i x (mul_ne_zero f.dn f.q1n) (udS _),AEW i x f.dn f.q1n]
  have:=vnn i x f.Δ
  have:=vnn i x (loc (low D))
  omega
 have m:1<=v4 i x f.m:=by
  have eq:C f.μ*D.gj 2*f.m=f.Q^2+LY*f.g^2:=by
   rw[f.Qsq,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have Lw:=((a4 i x f.Q).pow 2).weaken (show (1:ℤ)<=_ by omega)
  have Lx:=((a4 i x LY).mul (jA i x (f.g^2))).weaken (show (1:ℤ)<=_ by omega)
  have hh:=Lw.add Lx
  rw[<-eq] at hh
  have mZ:=hh (mul_ne_zero (mul_ne_zero (C_ne_zero.mpr f.mn) D.ucc) f.m0)
  rw[AEW i x (mul_ne_zero (C_ne_zero.mpr f.mn) D.ucc) f.m0,
    AEW i x (C_ne_zero.mpr f.mn) D.ucc,DFJ] at mZ
  omega
 intro wn
 have d:=((jA i x (C f.μ)).mul (((a4 i x f.m).mul (a4 i x f.E)).deriv))
 rw[<-f.M5A] at d
 have s:=d (pow_ne_zero 2 wn)
 rw[AJp i x wn] at s
 omega
theorem M6J [CharP F 2] (nz:f.C0.derivative≠0) (vn:f.V≠0):
  v4 i x f.q1+v4 i x (loc (Frame.ueZ D))<=v4 i x f.V+2*v4 i x (loc (off S)):=by
 have g:=vnn i x (loc (ueL S))
 have o:=vnn i x (loc (off S))
 have r:=vnn i x f.q1
 have b:=vnn i x f.B
 have z:=vnn i x f.Z0
 have p:=vnn i x f.V
 have d:=vnn i x f.Δ
 have s:v4 i x (loc (ueL S))+v4 i x (loc (off S))<=1:=by
  have:=CC7 i x S
  have:=BXR i x
  have:=vnn i x (loc (low D))
  omega
 let tr:=v4 i x (loc (Frame.ueZ D))
 have tv:0<=tr:=vnn i x (loc (Frame.ueZ D))
 have tx:tr<=1:=by
  by_cases e:0<tr
  .exact le_of_eq (Frame.ukH (D:=D) i x e).2
  omega
 by_cases ep:0<v4 i x f.E
 case neg=>
  have yL:=f.O5u i x nz vn
  change 0<=v4 i x (loc (Frame.ueZ D)) at tv
  clear * - ep tv yL
  omega
 have ex:∃w:ℤ,0<=w/\ At4 i x f.W w/\
   (v4 i x (D.gj 2)=0 ->0<v4 i x (loc (ueL S))+v4 i x (loc (off S)) ->0<v4 i x f.q1 ->1<=w)/\
   (0<tr ->1<=v4 i x (D.gj 2)/\ 2<=w/\ 2<=v4 i x f.Δ+v4 i x f.q1):=by
  by_cases UZ:0<tr
  .have hh:=f.K2 i x UZ
   exact ⟨2,by decide,hh.2.2.2,fun _ _ _=>by decide,fun _=>⟨hh.1,le_rfl,hh.2.2.1⟩⟩
  by_cases ww:1<=v4 i x f.W \/f.W=0
  .exact ⟨1,by decide,fun n=>ww.resolve_right n,fun _ _ _=>le_rfl,fun q=>False.elim (UZ q)⟩
  refine ⟨0,le_rfl,jA i x _,?_,fun q=>False.elim (UZ q)⟩
  intro aa ho rr
  exact False.elim (ww (.inl (f.LR i x ep aa ho rr (fun a=>ww (.inr a)))))
 obtain ⟨w,wn,K5,BmN,triple⟩:=ex
 have vk:At4 i x f.K0 (v4 i x f.Δ+v4 i x f.q1+tr-1):=by
  have gn:tr<=v4 i x f.g:=by
   by_cases UZ:0<tr
   .exact tx.trans (f.K2 i x UZ).2.1
   have:=vnn i x f.g
   omega
  rw[K0,Q,f.qd]
  exact ((a4 i x f.g).mul (((a4 i x f.Δ).mul (a4 i x f.q1)).mul (jA i x (loc (low D))))).deriv.weaken (by clear * - gn;omega)
 have pn:min (v4 i x f.Δ+(v4 i x f.Δ+v4 i x f.q1+tr-1))
   (v4 i x (D.gj 2)+v4 i x f.B+v4 i x f.C0.derivative)<=v4 i x f.V:=by
  have c:=((a4 i x f.Δ).mul (jA i x f.C0)).mul vk
  have f0:=((jA i x (C f.γ)).mul (a4 i x (D.gj 2))).mul (jA i x (loc (low D)))
  have h:=(f0.mul (a4 i x f.B)).mul (a4 i x f.C0.derivative)
  simp only [zero_add,add_zero] at c h
  exact ((c.weaken (min_le_left _ _)).add (h.weaken (min_le_right _ _))) vn
 have pv:v4 i x f.q1+min (v4 i x f.B+w) (v4 i x (loc (off S))+v4 i x f.Z0+(v4 i x f.Δ+v4 i x f.q1+tr-1))<=
   3*v4 i x f.Δ+4*v4 i x (loc (off S))+v4 i x f.V:=by
  have a:=(a4 i x f.B).mul K5
  have u:=((a4 i x (loc (off S))).mul (a4 i x f.Z0)).mul vk
  have v:=mul_ne_zero (mul_ne_zero (pow_ne_zero 3 f.dn) (pow_ne_zero 4 (udS (off S)))) vn
  have h:At4 i x (f.Δ^3*loc (off S)^4*f.V)
    (v4 i x f.q1+min (v4 i x f.B+w) (v4 i x (loc (off S))+v4 i x f.Z0+(v4 i x f.Δ+v4 i x f.q1+tr-1))):=by
   rw[f.X7]
   exact (a4 i x f.q1).mul ((a.weaken (min_le_left _ _)).add (u.weaken (min_le_right _ _)))
  have n:=h v
  rw[AEW i x (mul_ne_zero (pow_ne_zero _ f.dn) (pow_ne_zero _ (udS _))) vn,
    AEW i x (pow_ne_zero _ f.dn) (pow_ne_zero _ (udS _)),
    AJp i x f.dn,AJp i x (udS _)] at n
  clear * - n
  omega
 exact LP g o d r z b p wn (vnn i x (D.gj 2)) (vnn i x f.C0.derivative) tv tx s (f.vz i x) (f.vb i x)
   (f.MDP i x nz) BmN triple pn pv
theorem O8U [CharP F 2] [IsAlgClosed F] (i:K→+*F) (nz:f.C0.derivative≠0) (vn:f.V≠0):
  f.q1.natDegree+D.n3<=f.V.natDegree+2*(loc (off S)).natDegree:=by
 let s:=(f.q1.map i).roots.toFinset ∪ ((loc (Frame.ueZ D)).map i).roots.toFinset
 have h:=Finset.sum_le_sum (s:=s) (fun x _=>f.M6J i x nz vn)
 simp only[Finset.sum_add_distrib,<-Finset.mul_sum] at h
 rw[BDw i f.q1 s Finset.subset_union_left,
   BDw i (loc (Frame.ueZ D)) s Finset.subset_union_right,Frame.urk] at h
 have p:=A18 i f.V s
 have z:=A18 i f.E s
 have o:=A18 i (loc (off S)) s
 omega
private theorem LI {t l v d u T e c z b g q r R k p y h dc:ℕ}
  (Kw:CdY t l v (2*d:ℕ) u T e)
  (cd:c+2*d+2*u+T+5<=2*t+2*l)
  (zd:2*z+2097158<=2*t+3*(2*d+T)+4*l+2*u)
  (qq:q+l=1048576+g) (qr:q=d+r) (rd:R<=2*d+1048575+T)
  (kk:k<=g+t+l)
  (rr:y<=3145725+t) (hh:h+l+u=2097152)
  (za:d+2*h+u+z<=max (y+4*d) (q+2*R))
  (der:dc<=c) (K8:6*d+2*l+4*u+dc<=q+l+(d+l+u+z))
  (bb:u+2*b<=max (r+z) (4*d+3*u+c))
  (vp:p<=max (d+c+k) (t+l+b+dc)):p+2*u+1048581<=r+3*t+4*l:=by
 rcases Kw with ⟨t0,l0,v0,D0,u0,T0,hg,sh,sr,rw⟩
 rcases le_max_iff.mp vp with a|a
 .have hq:=qq
  zify at cd zd hq qr kk a ⊢
  push_cast at D0 sr rw
  linarith only[l0,T0,hg,cd,zd,qr,kk,hq,a]
 rcases le_max_iff.mp za with az|az<;>rcases le_max_iff.mp bb with ab|ab
 all_goals
  zify at cd zd qr rr rd hh der K8 a az ab ⊢
  push_cast at D0 sr rw
  linarith only[l0,T0,hg,cd,zd,qr,rr,rd,der,K8,hh,a,az,ab]
theorem MtF (nz:f.C0.derivative≠0):
  f.V.natDegree+2*(loc (off S)).natDegree+1048581<=f.q1.natDegree+3*cost D+4*(loc (low D)).natDegree:=by
 have qq:f.Q.natDegree=f.q.natDegree+(loc (low D)).natDegree:=by
  rw[Q,natDegree_mul f.qn (udS _)]
 have qr:f.q.natDegree=f.Δ.natDegree+f.q1.natDegree:=by rw[f.qd,natDegree_mul f.dn f.q1n]
 have dd:(delta S).natDegree=2*f.Δ.natDegree:=by rw[<-f.dd,natDegree_pow]
 have h:(loc (ueL S)).natDegree+(loc (low D)).natDegree+
   (loc (off S)).natDegree=2097152:=by rw[AXZ,AXZ,AXZ];have:=EHS S;omega
 have rd:f.r.natDegree<=3145725+cost D:=by
  have r:=u2j (D.gj 1) (D.gj 0)
  rw[<-f.r2,natDegree_pow] at r
  have a:=(Aiy D).2
  norm_num[wY] at a
  omega
 have z:=f.LY4
 have b:=f.Hrf
 have ca:=f.Kw
 have dc:=f.cd
 have dz:=f.zd
 have v:=f.Rft nz
 have y:f.Y.natDegree=f.Δ.natDegree+(loc (low D)).natDegree+(loc (off S)).natDegree+f.Z0.natDegree:=by
  rw[«Y»,natDegree_mul (mul_ne_zero (mul_ne_zero f.dn (udS _)) (udS _)) f.zn,
   natDegree_mul (mul_ne_zero f.dn (udS _)) (udS _),natDegree_mul f.dn (udS _)]
 rw[dd] at z b ca dc dz v
 rw[qq] at v
 have r:S.R.natDegree<=2*f.Δ.natDegree+1048575+A9D S:=by
  unfold A9D;rw[dd];norm_num[wY];clear * - f;omega
 rw[y,show 3*(2*f.Δ.natDegree)=6*f.Δ.natDegree by ring] at v
 rw[show 2*(2*f.Δ.natDegree)=4*f.Δ.natDegree by ring] at z b
 exact LI ca dc dz (qq.symm.trans (f.Frt f.gn)) qr r f.LdC rd h z ((natDegree_derivative_le _).trans (Nat.sub_le _ _)) v b f.Piu
theorem Rhf (nz:f.C0.derivative≠0) (vn:f.V≠0):
 1048581+D.n3<=3*cost D+4*(loc (low D)).natDegree:=by
 have h:=f.O8U (algebraMap K (AlgebraicClosure K)) nz vn
 have g:=f.MtF nz
 omega
open ujA
private theorem Lo {F:Type*} [Field F] (f:Nd F) (x y:F) (j:ℕ):
  ((taylor (C y) f).coeff j).comp (C x+X)=(VZ x y f).coeff j:=by
 let BPm:=compRingHom (C x+X)
 have inside:(X+C (C y):Nd F).map BPm=C (C y)+X:=by
  rw[Polynomial.map_add,Polynomial.map_X,Polynomial.map_C]
  change X+C ((C y).comp (C x+X))=C (C y)+X
  rw[C_comp,add_comm]
 have e:(taylor (C y) f).map BPm=VZ x y f:=by
  rw[taylor_apply,Polynomial.map_comp,inside]
  rfl
 have h:=congrArg (fun p:Nd F=>p.coeff j) e
 rw[coeff_map] at h
 exact h
private theorem u5W (D:Mt) (y:K):
  (taylor (C y) D.f0).coeff 2=(D.Pj 1).comp (X^2)+(D.gj 1).derivative*C y/\
  (taylor (C y) D.f0).coeff 4=(D.Pj 2).comp (X^2)+(D.gj 2).derivative*C y:=by
 have noShift (j:ℕ):(taylor (C y) D.f0).coeff j=(VZ 0 y D.f0).coeff j:=by
  have e:=Lo D.f0 0 y j
  simpa only [map_zero,zero_add,comp_X] using e
 rw[noShift 2,noShift 4,D.uwD,Fin.sum_univ_three]
 constructor<;>
  simp only[Fin.val_zero,Fin.val_one,Fin.val_two,coeff_add,coeff_C_mul_X_pow]<;>
  norm_num[ulj,Mt.AlS,Mt.Bsh,add_comp,mul_comp,C_comp]<;>ring
private theorem Lq [CharP F 2] (UZ:0<v4 i x (loc (Frame.ueZ D)))
 (te:v4 i x f.E=3):v4 i x f.Δ=0:=by
 obtain ⟨oo,_,db,qq⟩:=f.K4 i x UZ te
 have z0:=vnn i x f.Δ
 by_contra nd
 obtain ⟨nr,lr⟩:=D1u i x S (by rw[f.vΔ];omega)
 obtain ⟨j,hj,hx⟩:=Bwa i x UZ
 have jk:3<=D.k j:=(Finset.mem_filter.mp hj).2
 let y:=C (D.y j)
 let A:=(taylor y D.f0).coeff 2
 let B:=(taylor y D.f0).coeff 4
 have AHX:f.q1^2*S.R=D.gj 2*A+D.gj 1*B+f.q^2*y:=by
  have sy (n:Fin 3):(D.gj n).derivative*S.R+D.gj n*S.R.derivative=
      delta S*(D.Pj n).comp (X^2):=by rw[<-derivative_mul];exact uk2 S n
  have e:f.q1^2*S.R=D.gj 2*(D.Pj 1).comp (X^2)+D.gj 1*(D.Pj 2).comp (X^2):=by
   apply mul_left_cancel₀ (uiH S)
   rw[<-mul_assoc,<-f.dd,<-mul_pow,<-f.qd,f.q2,derivative_mul,f.dd]
   linear_combination (D.gj 1)*(sy 2)+(D.gj 2)*(sy 1)-
     D.gj 2*D.gj 1*S.R.derivative*CharTwo.two_eq_zero (R:=K[X])
  unfold A B y
  rw[e,(u5W D (D.y j)).1,(u5W D (D.y j)).2,
   f.q2,derivative_mul]
  linear_combination -(D.gj 2*(D.gj 1).derivative+D.gj 1*(D.gj 2).derivative)*C (D.y j)*CharTwo.two_eq_zero (R:=K[X])
 have bn:D.gj 1≠0:=left_ne_zero_of_mul (show D.gj 1*loc (low D)^2≠0 by
   rw[f.mm];exact mul_ne_zero ARA f.m0)
 obtain ⟨_,_,b,a⟩:=Frame.u5U (S:=S) i x bn j hx jk
 let l:=X-C (BinaryIRSProfile.domain j)
 have ln:l≠0:=X_sub_C_ne_zero _
 have lt:0<v4 i x l:=by
  apply (BJ3 i x ln).mpr
  rw[hx,CMx];simp[l]
 have div (n:ℕ) (g:K[X]) (d:l^n∣g):At4 i x g (n:ℤ):=by
  intro gn
  have:=Asa i x gn d
  rw[AJp i x ln] at this
  exact (le_mul_of_one_le_right (Int.natCast_nonneg n) lt).trans this
 have aa:=div 4 A ((pow_dvd_pow _ (by omega:4<=2*D.k j-2)).trans
  (u7s (D:=D) j 2 (.inr (.inl rfl))))
 have bb:=div 2 B ((pow_dvd_pow _ (by omega:2<=2*D.k j-4)).trans
  (u7s (D:=D) j 4 (.inr (.inr rfl))))
 have val:At4 i x (f.q1^2*S.R) 4:=by
  rw[AHX]
  have l1:At4 i x (D.gj 2*A) 4:=((a4 i x _).mul aa).weaken (by omega)
  have l2:At4 i x (D.gj 1*B) 4:=((a4 i x _).mul bb).weaken (by omega)
  have l3:At4 i x (f.q^2*y) 4:=by
   rw[f.qd]
   exact ((((a4 i x _).mul (a4 i x _)).pow 2).mul (jA i x _)).weaken (by omega)
  exact (l1.add l2).add l3
 have K7:=val (mul_ne_zero (pow_ne_zero 2 f.q1n) nr)
 rw[AEW i x (pow_ne_zero _ f.q1n) nr,AJp i x f.q1n] at K7
 have bound:v4 i x (loc (ueL S))<=1:=by
  have:=BXR i x
  have:=CC7 i x S
  have:=vnn i x (loc (low D))
  omega
 have MN:=f.vz i x
 have vb0:=f.vb i x
 clear * - MN vb0 K7 lr oo db nd z0 bound
 omega
theorem Seb [CharP F 2] (nz:f.C0.derivative≠0) (vn:f.V≠0):
  v4 i x f.q1+5*v4 i x (loc (Frame.ueZ D))<=v4 i x f.V+2*v4 i x (loc (off S))+v4 i x f.E:=by
 have g:=vnn i x (loc (ueL S))
 have o:=vnn i x (loc (off S))
 have r:=vnn i x f.q1
 have b:=vnn i x f.B
 have z:=vnn i x f.Z0
 have p:=vnn i x f.V
 have d:=vnn i x f.Δ
 have s:v4 i x (loc (ueL S))+v4 i x (loc (off S))<=1:=by
  have:=CC7 i x S
  have:=BXR i x
  have:=vnn i x (loc (low D))
  omega
 let tr:=v4 i x (loc (Frame.ueZ D))
 have base:=f.M6J i x nz vn
 by_cases UZ:0<tr
 case neg=>
  have ee:=vnn i x f.E
  change v4 i x f.q1+tr<=v4 i x f.V+2*v4 i x (loc (off S)) at base
  change v4 i x f.q1+5*tr<=v4 i x f.V+2*v4 i x (loc (off S))+v4 i x f.E
  clear * - UZ base ee
  omega
 have MM:=f.F8x i x UZ
 have one:tr=1:=(Frame.ukH i x UZ).2
 by_cases te:v4 i x f.E=3
 case neg=>
  change v4 i x f.q1+tr<=v4 i x f.V+2*v4 i x (loc (off S)) at base
  change v4 i x f.q1+5*tr<=v4 i x f.V+2*v4 i x (loc (off S))+v4 i x f.E
  clear * - one base MM te
  omega
 have dz:=f.Lq i x UZ te
 obtain ⟨oo,_,_,dr⟩:=f.K4 i x UZ te
 have K5:At4 i x f.W 2:=(f.K2 i x UZ).2.2.2
 have vk:At4 i x f.K0 (v4 i x f.q1):=by
  have gn:1<=v4 i x f.g:=(f.K2 i x UZ).2.1
  rw[K0,Q,f.qd]
  exact ((a4 i x f.g).mul (((a4 i x f.Δ).mul (a4 i x f.q1)).mul (jA i x (loc (low D))))).deriv.weaken (by clear * - gn dz;omega)
 have pv:v4 i x f.q1+min (v4 i x f.B+2) (v4 i x (loc (off S))+v4 i x f.Z0+v4 i x f.q1)<=
   3*v4 i x f.Δ+4*v4 i x (loc (off S))+v4 i x f.V:=by
  have a:=(a4 i x f.B).mul K5
  have u:=((a4 i x (loc (off S))).mul (a4 i x f.Z0)).mul vk
  have v:=mul_ne_zero (mul_ne_zero (pow_ne_zero 3 f.dn) (pow_ne_zero 4 (udS (off S)))) vn
  have h:At4 i x (f.Δ^3*loc (off S)^4*f.V)
    (v4 i x f.q1+min (v4 i x f.B+2) (v4 i x (loc (off S))+v4 i x f.Z0+v4 i x f.q1)):=by
   rw[f.X7]
   exact (a4 i x f.q1).mul ((a.weaken (min_le_left _ _)).add (u.weaken (min_le_right _ _)))
  have n:=h v
  rw[AEW i x (mul_ne_zero (pow_ne_zero _ f.dn) (pow_ne_zero _ (udS _))) vn,
    AEW i x (pow_ne_zero _ f.dn) (pow_ne_zero _ (udS _)),
    AJp i x f.dn,AJp i x (udS _)] at n
  clear * - n
  omega
 change v4 i x f.q1+5*tr<=v4 i x f.V+2*v4 i x (loc (off S))+v4 i x f.E
 clear * - one te pv oo dr dz b z
 omega
theorem Rhe [CharP F 2] [IsAlgClosed F] (i:K→+*F) (nz:f.C0.derivative≠0) (vn:f.V≠0):
  f.q1.natDegree+5*D.n3<=f.V.natDegree+2*(loc (off S)).natDegree+f.E.natDegree:=by
 let s:=(f.q1.map i).roots.toFinset ∪ ((loc (Frame.ueZ D)).map i).roots.toFinset
 have h:=Finset.sum_le_sum (s:=s) (fun x _=>f.Seb i x nz vn)
 simp only[Finset.sum_add_distrib,<-Finset.mul_sum] at h
 rw[BDw i f.q1 s Finset.subset_union_left,
   BDw i (loc (Frame.ueZ D)) s Finset.subset_union_right,Frame.urk] at h
 have p:=A18 i f.V s
 have z:=A18 i f.E s
 have o:=A18 i (loc (off S)) s
 omega
theorem Rhg (nz:f.C0.derivative≠0)
 (Yw:1000*(cost D:ℤ)+1266*((loc (low D)).natDegree:ℤ)<=318269000+1186*D.n3):f.V=0:=by
 by_contra vn
 have g:=f.Rhf nz vn
 have sy:=f.Kw.syz
 have hi:=f.Kw.high
 have raw:=f.Kw.raw
 have APy:=f.Rhe (algebraMap K (AlgebraicClosure K)) nz vn
 have upper:=f.MtF nz
 lia
end
theorem Lcu (nz:f.C0.derivative≠0):f.V=0:=f.Rhg nz f.Dne
theorem KC (nz:f.C0.derivative≠0):
  f.Δ*f.C0*f.K0=C f.γ*D.gj 2*loc (low D)*f.B*f.C0.derivative:=
 (eq_neg_of_add_eq_zero_left (show _+_=0 from f.Lcu nz)).trans (CharTwo.neg_eq _)
theorem Kn (nz:f.C0.derivative≠0):f.K0≠0:=by
 intro z
 have v:=f.KC nz
 rw[z,mul_zero] at v
 exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero f.γn D.ucc) (udS _)) f.Bn) nz v.symm
theorem HK (nz:f.C0.derivative≠0):
  C f.γ*f.H=loc (off S)^2*delta S*f.K0:=by
 have eq:delta S*f.C0*f.K0=C f.γ*(D.gj 2*f.Δ*loc (low D)*f.B)*f.C0.derivative:=by
  rw[<-f.dd];linear_combination f.Δ*f.KC nz
 have hd:=congrArg derivative eq
 have kd:f.K0.derivative=0:=ukK _
 have dd:(delta S).derivative=0:=uif _
 rw[derivative_mul,kd,derivative_mul,dd,derivative_mul,ukK,
  derivative_mul,derivative_C] at hd
 apply mul_right_cancel₀ nz
 unfold H
 linear_combination -loc (off S)^2*hd
theorem BW (nz:f.C0.derivative≠0):f.B*f.W=loc (off S)*f.Z0*f.K0:=by
 have v:=f.X7
 rw[f.Lcu nz,mul_zero] at v
 exact (eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp v.symm).resolve_left f.q1n)).trans (CharTwo.neg_eq _)
end Yx
section
theorem LYn (G1u:upf D) (S:Ra D) (p q r κ:K[X])
  (p0:S.P0≠0) (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (mid:D.gj 1≠0) (qn:q≠0)
  (sh:1000*cost D+1278*(D.n0+D.n1)<=317876000+1210*D.n3)
  (Dnf:1000*cost D+1275*(D.n0+D.n1)<=317986000+1200*D.n3)
  (DJ6:1000*cost D+1266*(D.n0+D.n1)<=318269000+1186*D.n3)
  (mh:hasseDeriv 2 LY=κ*LY.derivative) (kd:κ.natDegree<=0)
  (ne:BMH S κ≠0):Nonempty (Yx S):=by
 obtain ⟨md,mn,_⟩:=ue4
 obtain ⟨E,en,oe,eh⟩:=My8 S κ mh ne
 obtain ⟨Kw,A2o⟩:=M4O S κ E kd en oe eh sh
 obtain ⟨Δ,de⟩:=(uiP _).mp (uif S.p)
 have dd:Δ^2=delta S:=de.symm
 have dn:Δ≠0:=by intro z;apply uiH S;rw[<-dd,z,zero_pow (by decide:2≠0)]
 obtain ⟨q1,qd⟩:=Om2 S q Δ dd q2
 obtain ⟨C0,cn,ck,cd⟩:=M5l S p q r p2 q2 r2
 obtain ⟨Z0,zn,za,zd⟩:=SyK S q r Δ p0 dd q2 r2
 obtain ⟨B,by0,bz⟩:=M5k _ _ _ _ _ _ _ _ _ _ _ dn (udS _) dd qd ck za
 obtain ⟨m,mm⟩:=LKK D
 have m0:m≠0:=by intro z;rw[z,mul_zero] at mm;exact mul_ne_zero mid (pow_ne_zero _ (udS _)) mm
 obtain ⟨g,gg,qq⟩:=Mq6 LY _ _ q m _ _ md mm q2
 let μ:=LY.coeff 1
 obtain ⟨γ0,γe⟩:=(uiP (C μ)).mp derivative_C
 let γ:=γ0.eval 0
 have mg:γ^2=μ:=by rw[show γ=γ0.eval 0 from rfl,<-eval_pow,<-γe,eval_C]
 have ff:=O3E _ _ _ (delta S) S.R p q r p2 q2 r2
 rw[by0,za] at ff
 obtain ⟨J,jq,js,jd,hj⟩:=S7W κ LY (D.gj 2) (D.gj 1) (D.gj 0) (delta S) S.R q (q*loc (low D)) q1 E (loc (ueL S)) (loc (off S)) (loc (low D)) B g m Δ C0 Z0 μ γ
  mn md mh mg dd (uiH S) (udS _) (mul_ne_zero qn (udS _))
  (C6C S) mm rfl qd qq bz ff oe
 exact ⟨⟨G1u,μ,γ,κ,E,B,p,q,r,m,g,J,Δ,q1,C0,Z0,mn,mg,md,mh,kd,en,oe,q2,p2,r2,
  p0,qn,m0,mm,gg,qq,dd,dn,qd,cn,ck,cd,zn,za,zd,by0,bz,jq,js,jd,hj,Kw,A2o,by rw[AXZ,Bjm];exact_mod_cast DJ6,by rw[AXZ,Bjm];exact_mod_cast Dnf⟩⟩
end
section
variable {F:Type*} [Field F] (i:K→+*F) (x:F)
section
noncomputable def ph (S:Ra D):=
  BvE (D.gj 2) (D.gj 1) (D.gj 0) (delta S) S.R
theorem PdO (S:Ra D) (j:I) (h:2<=D.k j):
  (ph S).eval (BinaryIRSProfile.domain j)=
    (D.gj 2).eval (BinaryIRSProfile.domain j)*(S.Cxv j)^4:=by
 let z:=BinaryIRSProfile.domain j
 have b:(D.gj 1).eval z=0:=by
  apply dvd_iff_isRoot.mp
  rw[<-pow_one (X-C z)]
  exact (pow_dvd_pow _ (by omega:1<=2*D.k j-3)).trans
   (ujA.ul2 (D:=D) j)
 have f:(D.gj 2*(C (D.y j))^4+D.gj 1*(C (D.y j))^2+D.gj 0).eval z=0:=by
  apply dvd_iff_isRoot.mp
  rw[<-pow_one (X-C z)]
  exact (pow_dvd_pow _ (by omega:1<=2*D.k j-1)).trans (DoB D j)
 simp only[eval_add,eval_mul,eval_pow,eval_C,b,zero_mul,add_zero] at f
 have c:=(eq_neg_of_add_eq_zero_right f).trans (CharTwo.neg_eq _)
 have ue:S.Cxv j=(delta S).eval z*D.y j+S.R.eval z:=by
  rw[Cxv,delta,eval_comp,eval_pow,eval_X]
 apply Eq.trans _ (congrArg (fun y:K=>(D.gj 2).eval z*y^4) ue.symm)
 rw[show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,mul_pow]
 unfold ph BvE
 change _=(D.gj 2).eval z*_
 simp only[eval_add,eval_mul,eval_pow,<-show z=BinaryIRSProfile.domain j from rfl,
  c,b,zero_mul,add_zero,show (2:ℕ)^2=4 from rfl]
 ring
theorem S8H (S:Ra D) (u:0<v4 i x (loc (off S))) (a:v4 i x (D.gj 2)=0):
  v4 i x (ph S)=0:=by
 obtain ⟨j,eq,k,no⟩:=LLH i x S u
 have hz:((D.gj 2).map i).eval x≠0:=by
  intro z;have:=(BJ3 i x D.ucc).mpr z;omega
 apply EJj
 rw[eq,CMx] at hz ⊢
 rw[PdO S j k,map_mul,map_pow]
 exact mul_ne_zero hz (pow_ne_zero _ ((_root_.map_ne_zero i).mpr no))
theorem PfQ (S:Ra D) (fn:ph S≠0) (d:0<v4 i x (delta S))
  (le:v4 i x (D.gj 2)<2*(v4 i x (delta S)-v4 i x S.R)):
  v4 i x (ph S)=v4 i x (D.gj 2)+4*v4 i x S.R:=by
 let w:=v4 i x (D.gj 2)+4*v4 i x S.R
 have r:=(D1u i x S d).1
 let B:=D.gj 1*delta S^2*S.R^2+D.gj 0*delta S^4
 have av:v4 i x (D.gj 2*S.R^4)=w:=by
  rw[AEW i x D.ucc (pow_ne_zero _ r),AJp i x r]
  unfold w;omega
 have bv:At4 i x B (w+1):=by
  have d4:=a4 i x (delta S)
  have r4:=a4 i x S.R
  have MP:=vnn i x (D.gj 2)
  unfold w
  exact ((((jA i x _).mul (d4.pow 2)).mul (r4.pow 2)).weaken (by omega)).add
    (((jA i x _).mul (d4.pow 4)).weaken (by omega))
 have eq:ph S=D.gj 2*S.R^4+B:=add_assoc _ _ _
 by_cases z:B=0
 .rw[eq,z,add_zero];exact av
 have b:=bv z
 have t:=(DUa i x fn (mul_ne_zero D.ucc (pow_ne_zero 4 r)) z eq).2 (by omega)
 exact t.trans ((min_eq_left (by omega)).trans av)
theorem GXE (S:Ra D) (d:0<v4 i x (delta S)):
  v4 i x (D.gj 2)+v4 i x S.R≠1:=by
 have rn:=(D1u i x S d).1
 have n:=mul_ne_zero D.ucc rn
 intro one
 rw[<-AEW i x D.ucc rn] at one
 have g:=(BJ3 i x n).mp (by omega)
 have dg:((D.gj 2*S.R).derivative.map i).eval x=0:=by
  have z:=(BJ3 i x (uiH S)).mp d
  unfold delta at z
  rw[uk2 S 2,Polynomial.map_mul,eval_mul,z,zero_mul]
 have:=(GB3 i x n).mpr ⟨g,dg⟩
 omega
end
section
noncomputable def AYU (D:Mt):=Finset.univ.filter
  (fun j=>2<=D.k j/\(D.gj 2).eval (BinaryIRSProfile.domain j)=0)
noncomputable def uy2 (D:Mt):=
  (AYU D).image (fun j=>i (BinaryIRSProfile.domain j))
theorem u7m (n:v4 i x LY=1) (l:v4 i x (loc (low D))=0)
  (a:1<=v4 i x (D.gj 2)):x∈uy2 i D:=by
 obtain ⟨j,_,eq⟩:=Bwa i x (A:=Finset.univ) (by rw[<-IEK];omega)
 apply Finset.mem_image.mpr
 refine ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,?_⟩,eq.symm⟩
 .by_contra! h
  have d:=BYm j (low D) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  have z:(loc (low D)).eval (BinaryIRSProfile.domain j)=0:=dvd_iff_isRoot.mp d
  have v:=(BJ3 i x (udS (low D))).mpr (by rw[eq,CMx,z,map_zero])
  omega
 .have z:=(BJ3 i x D.ucc).mp (by omega)
  rw[eq,CMx] at z
  exact i.injective (z.trans (map_zero i).symm)
namespace Frame
variable {S:Ra D} {f:Frame S} (p:Panel f)
variable [CharP F 2]
set_option maxHeartbeats 1950000
theorem SUG {κ E:K[X]} (mh:hasseDeriv 2 LY=κ*LY.derivative)
   (oe:BMH S κ=loc (ueL S)^4*E) (y:K):
  op (D.gj 2) κ (LY*(D.gj 1*(S.R+delta S*C y)^2+
   (D.gj 2*(C y)^4+D.gj 1*(C y)^2+D.gj 0)*(delta S)^2))=
    loc (ueL S)^4*E:=by
 obtain ⟨Δ,hd⟩:=(uiP _).mp
  (show (delta S).derivative=0 from uif _)
 have dd:Δ^2=delta S:=hd.symm
 rw[<-oe]
 unfold BMH
 change _=op _ _ (LY*(D.gj 1*S.R^2+D.gj 0*(delta S)^2))
 rw[show LY*(D.gj 1*(S.R+delta S*C y)^2+
     (D.gj 2*(C y)^4+D.gj 1*(C y)^2+D.gj 0)*(delta S)^2)=
    LY*(D.gj 1*S.R^2+D.gj 0*(delta S)^2)+(Δ*C y)^4*(D.gj 2*LY) by
      rw[add_pow_char _ _ 2,<-dd]
      linear_combination LY*D.gj 1*(C y)^2*Δ^4*CharTwo.two_eq_zero (R:=K[X]),
   op_add,ukk _ _ _ _ (ufG _) (uku _),
   Cyi _ _ _ mh,mul_zero,add_zero]
theorem SeM {κ E:K[X]} (mh:hasseDeriv 2 LY=κ*LY.derivative)
   (oe:BMH S κ=loc (ueL S)^4*E) (en:E≠0) (bn:D.gj 1≠0)
   (h:0<v4 i x (loc (ueZ D))):
  1<=v4 i x (D.gj 2)/\3<=v4 i x (D.gj 1)/\
  2*v4 i x (D.gj 2)-1+min (v4 i x (D.gj 1)+2*v4 i x (loc (ueL S)))
   (5+2*v4 i x (delta S))<=4*v4 i x (loc (ueL S))+v4 i x E:=by
 obtain ⟨j,hj,hx⟩:=Bwa i x h
 obtain ⟨r,c,b,a⟩:=u5U (S:=S) i x bn j hx (Finset.mem_filter.mp hj).2
 refine ⟨a,b,?_⟩
 let J:=LY*(D.gj 1*(S.R+delta S*C (D.y j))^2+
   (D.gj 2*(C (D.y j))^4+D.gj 1*(C (D.y j))^2+D.gj 0)*(delta S)^2)
 have he:op (D.gj 2) κ J=loc (ueL S)^4*E:=SUG mh oe (D.y j)
 have hn:op (D.gj 2) κ J ≠0:=by
  rw[he];exact mul_ne_zero (pow_ne_zero _ (udS _)) en
 have jn:J≠0:=by intro z;simp[z,op] at hn
 have b2:=(a4 i x (D.gj 1)).mul (r.pow 2)
 have c2:=c.mul ((a4 i x (delta S)).pow 2)
 have jv:=((a4 i x LY).mul ((b2.weaken (min_le_left _ _)).add (c2.weaken (min_le_right _ _)))) jn
 have ov:=vop i x (D.gj 2) κ J hn
 rw[he,AEW i x (pow_ne_zero _ (udS _)) en,AJp i x (udS _)] at ov
 have:=ukH i x h
 unfold J at ov
 norm_num at jv ov
 omega
include p in
theorem ukR (A B:K[X]) (an:A≠0) (bn:B≠0)
  (eq:C f.μ*D.gj 2*f.E=A^4+LY*B^4)
  (ht:0<v4 i x (loc (ueZ D))):
  v4 i x (loc (ueZ D))=1/\1<=v4 i x B/\3+v4 i x (loc (off S))<=v4 i x f.E/\
   v4 i x LY=1/\1<=v4 i x (D.gj 2)/\ 2*v4 i x (D.gj 2)+2*v4 i x (loc (off S))<=v4 i x f.E:=by
 obtain ⟨av,bv,ov⟩:=SeM i x f.mh f.oe f.en
  (left_ne_zero_of_mul (show D.gj 1*loc (low D)^2≠0 by rw[p.mm];exact mul_ne_zero ARA p.mn)) ht
 obtain ⟨vn,vt⟩:=ukH i x ht
 have l:=vnn i x (loc (low D))
 have o:=vnn i x (loc (off S))
 have g:=vnn i x (loc (ueL S))
 have hs:=CC7 i x S
 have d:=vnn i x (delta S)
 have ta:=DUa i x (mul_ne_zero (mul_ne_zero (C_ne_zero.mpr f.mn) D.ucc) f.en)
  (pow_ne_zero 4 an) (mul_ne_zero ARA (pow_ne_zero 4 bn)) eq
 rw[AJp i x an,AEW i x (mul_ne_zero (C_ne_zero.mpr f.mn) D.ucc) f.en,
   AEW i x (C_ne_zero.mpr f.mn) D.ucc,DFJ,AEW i x ARA (pow_ne_zero _ bn),AJp i x bn] at ta
 norm_num at ta
 omega
end Frame
namespace Panel
variable {S:Ra D} {f:Frame S} (p:Panel f)
include p
theorem Lp9:ph S≠0:=by
 have t:=mul_ne_zero (mul_ne_zero (mul_ne_zero ARA p.mn) (pow_ne_zero 4 (uiH S))) (pow_ne_zero 2 f.pn)
 rw[<-p.ff] at t
 exact right_ne_zero_of_mul t
theorem S8F (rel:f.Q^2*f.E=p.m*f.H^2) (hn:f.H≠0):
  2*v4 i x f.H=v4 i x f.E+3*v4 i x LY+2*(v4 i x f.B-v4 i x (loc (low D)))-
   (v4 i x (ph S)-4*v4 i x (delta S)):=by
 have a:=congrArg (v4 i x) rel
 rw[AEW i x (pow_ne_zero _ p.nQ) f.en,AEW i x p.mn (pow_ne_zero _ hn),
   AJp i x p.nQ,AJp i x hn] at a
 have b:=congrArg (v4 i x) (show f.Q^2*ph S=_ from p.ff)
 rw[AEW i x (pow_ne_zero _ p.nQ) p.Lp9,AJp i x p.nQ,
   AEW i x (mul_ne_zero (mul_ne_zero ARA p.mn) (pow_ne_zero _ (uiH _))) (pow_ne_zero _ f.pn),
   AEW i x (mul_ne_zero ARA p.mn) (pow_ne_zero _ (uiH _)),
   AEW i x ARA p.mn,AJp i x (uiH _),AJp i x f.pn] at b
 have c:=congrArg (v4 i x) f.pe
 rw[AEW i x (mul_ne_zero (udS _) (udS _)) f.bn,AEW i x (udS _) (udS _)] at c
 have d:=CC7 i x S
 omega
end Panel
namespace Frame
variable {S:Ra D} (f:Frame S)
theorem PfI (hn:f.H≠0):
  v4 i x (delta S)+2*(v4 i x (loc (off S))+v4 i x (loc (low D)))+
  v4 i x (D.gj 2)+(v4 i x f.B-v4 i x (loc (low D)))-1<=v4 i x f.H:=by
 have a:=(a4 i x (delta S)).mul ((a4 i x (loc (off S))).pow 2)
 have b:=((a4 i x (D.gj 2)).mul (a4 i x (loc (low D)))).mul (a4 i x f.B)
 have h:=(a.mul b.deriv) hn
 change _<=v4 i x f.H at h
 omega
theorem vh:
  v4 i x (delta S)+2*v4 i x (loc (off S))-2*v4 i x (loc (low D))<=
   2*(v4 i x f.B-v4 i x (loc (low D))):=by
 have h:=Asa i x (pow_ne_zero _ f.bn) f.bd
 rw[AEW i x (uiH _) (pow_ne_zero _ (udS _)),
  AJp i x (udS _),AJp i x f.bn] at h
 omega
end Frame
end
namespace Panel
variable {S:Ra D} {f:Frame S} (p:Panel f)
include p
theorem OtR [CharP F 2] (A B:K[X]) (h:f.H=A^2)
  (hn:f.H≠0) (rel:f.Q^2*f.E=p.m*f.H^2):
  ∃ b r y:ℤ,b+v4 i x (loc (low D))=v4 i x f.B/\ YC (v4 i x (delta S)) b (v4 i x f.E) (v4 i x LY)
   (v4 i x (loc (low D))) (v4 i x (loc (off S))) (v4 i x (D.gj 2)) r
   (v4 i x A) (v4 i x B) y (if x∈uy2 i D then 1 else 0):=by
 have a:A≠0:=by intro z;simp[h,z] at hn
 have ah:=congrArg (v4 i x) h
 rw[AJp i x a] at ah
 refine ⟨v4 i x f.B-v4 i x (loc (low D)),v4 i x S.R,v4 i x (ph S)-4*v4 i x (delta S),by omega,
  vnn i x _,PfP i x S,f.vh i x,vnn i x _,⟨vnn i x _,BXR i x⟩,
  vnn i x _,vnn i x _,?_,vnn i x _,vnn i x _,vnn i x _,vnn i x _,?_,?_,
  fun d=>(D1u i x S d).2,Oy0 i x S,?_,?_,?_,?_,f.GVZ i x,?_,?_⟩
 .rw[CC7 i x S]
  exact le_add_of_nonneg_right (vnn i x _)
 .have:=f.PfI i x hn;omega
 .have:=p.S8F i x rel hn;omega
 .intro d l
  have:=PfQ i x S p.Lp9 d l
  omega
 .intro u d a
  have:=S8H i x S (by omega) a
  omega
 .intro d r
  have:=GXE i x S d
  have h:=vnn i x (D.gj 2)
  omega
 .intro d r
  have:=GXE i x S d
  omega
 .split<;>omega
 .intro n l a
  rw[if_pos (u7m i x n l a)]
theorem SVo (hn:f.H≠0) (rel:f.Q^2*f.E=p.m*f.H^2):
    2*f.H.natDegree+3*A9D S<=2*(delta S).natDegree+
    4*((loc (low D)).natDegree+(loc (off S)).natDegree)+4*cost D:=by
 by_cases ZU:cost D<(D.gj 2).natDegree+2*A9D S
 .have t:=(Aiy D).1
  have dr:S.R.natDegree=(delta S).natDegree+wY+A9D S:=by unfold A9D at*;omega
  have dg:=LI4 _ _ _ _ _ (cost D) (A9D S) D.ucc (Aiy D).2.1 (Aiy D).2.2 dr ZU
  let Fp:=BvE (D.gj 2) (D.gj 1) (D.gj 0) (delta S) S.R
  have fn:Fp≠0:=by
   intro h;change Fp.natDegree=_ at dg
   rw[h,natDegree_zero] at dg;norm_num[wY] at dr;omega
  have ff:f.H^2*Fp=LY*f.E*(delta S)^4*f.P^2:=by
   apply mul_left_cancel₀ p.mn
   unfold Fp
   linear_combination f.E*p.ff-BvE (D.gj 2) (D.gj 1) (D.gj 0) (delta S) S.R*rel
  have eq:=congrArg natDegree ff
  rw[natDegree_mul (pow_ne_zero _ hn) fn,natDegree_pow,
    natDegree_mul (mul_ne_zero (mul_ne_zero ARA f.en) (pow_ne_zero _ (uiH S))) (pow_ne_zero _ f.pn),
    natDegree_mul (mul_ne_zero ARA f.en) (pow_ne_zero _ (uiH S)),
    natDegree_mul ARA f.en,udu,natDegree_pow,natDegree_pow] at eq
  have ub:=f.Pbd
  have ee:=f.A2o
  change Fp.natDegree=_ at dg
  norm_num[wY] at dr
  clear * - t dr dg eq ub ee
  omega
 .have h:=u2j (D.gj 2*loc (low D)) f.B
  have l:=natDegree_mul_le (p:=D.gj 2) (q:=loc (low D))
  have b:=f.bh
  have hb:=natDegree_mul_le (p:=delta S*loc (off S)^2) (q:=(D.gj 2*loc (low D)*f.B).derivative)
  rw[natDegree_mul (uiH _) (pow_ne_zero 2 (udS _)),natDegree_pow] at hb
  unfold Frame.H EZi
  omega
theorem OtK [CharP F 2] [IsAlgClosed F] (i:K→+*F) (Dnf:1000*(cost D:ℤ)+1275*((loc (low D)).natDegree:ℤ)<=317986000+1200*(D.n3:ℤ)) (small:((AYU D).card+2*D.n3<=289412/\ 973615*cost D+1313202*(D.n0+D.n1)+220638*(AYU D).card<=355840449397+878199*D.n3/\
    932403*cost D+1200595*(D.n0+D.n1)+47809*(AYU D).card<=300129502880+1104227*D.n3/\
    943713*cost D+1239727*(D.n0+D.n1)+66033*(AYU D).card<=306962424104+1106729*D.n3)):
  False:=by
 obtain ⟨hn,jn,rel⟩:=p.SfA (p.OwV i Dnf)
 obtain ⟨A,h⟩:=(uiP _).mp f.Dbo
 obtain ⟨B,j⟩:=(uiP _).mp p.jd
 have an:A≠0:=by intro z;simp[h,z] at hn
 have bn:B≠0:=by intro z;simp[j,z] at jn
 have id:=p.hj
 rw[h,j,<-pow_mul,<-pow_mul] at id
 have DJn:=congrArg (Polynomial.map i) id
 simp only[Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_add] at DJn
 refine G4H i ((delta S).map i) ((loc (low D)).map i) ((loc (off S)).map i) (f.E.map i)
  ((D.gj 2).map i) (A.map i) (B.map i) (i f.μ) (uy2 i D)
  (CBC i an) (CBC i bn) (CBC i D.ucc) (CBC i f.en) ((_root_.map_ne_zero i).mpr f.mn)
  DJn (t:=cost D) (v:=D.n3) (T:=A9D S) ?_ ?_ ?_ ?_ ?_
  (f.B.map i) (by simp only[EYZ];have b:=f.bh;omega)
  ((loc (Frame.ueZ D)).map i) (by rw[EYZ,Frame.urk])
  (fun x ht=>Frame.ukR i x p A B an bn id ht)
  (fun z=>p.OtR i z A B h hn rel)
 .simp only[EYZ];exact f.Kw
 .rw[EYZ];exact p.LV0
 .rw[EYZ];exact Int.ofNat_le.mpr (Aiy D).1
 .simp only[EYZ]
  have d:=p.SVo hn rel
  rw[h,natDegree_pow] at d
  omega
 .have Cfp:(uy2 i D).card<=(AYU D).card:=Finset.card_image_le
  rw[EYZ,AXZ,Bjm]
  unfold Jet73.Fts
  omega
end Panel
end
namespace Yx
section
section
variable {S:Ra D} (f:Yx S) {F:Type*} [Field F] (i:K→+*F) (x:F)
include f
theorem GVZ [CharP F 2]:
  2*v4 i x (D.gj 2)-2+v4 i x LY-4*(v4 i x LY-v4 i x (loc (off S))-v4 i x (loc (low D)))<=
   v4 i x f.E:=by
 have eq:=f.oe
 have nz:=mul_ne_zero (pow_ne_zero 4 (udS (ueL S))) f.en
 let J:=LY*(D.gj 1*S.R^2+D.gj 0*(S.p.comp (X^2))^2)
 have vn:At4 i x J (v4 i x LY):=by
  intro n
  exact Asa i x n (dvd_mul_right _ _)
 have e:At4 i x (BMH S f.κ) (2*v4 i x (D.gj 2)-2+v4 i x LY):=by
  intro n
  have jn:J≠0:=by
   change op (D.gj 2) f.κ J ≠0 at n
   intro z;simp[z,op] at n
  exact (add_le_add_right (vn jn) _).trans (vop i x (D.gj 2) f.κ J n)
 rw[eq] at e
 have b:=e nz
 rw[AEW i x (pow_ne_zero _ (udS _)) f.en,AJp i x (udS _)] at b
 have L9:=CC7 i x S
 omega
end
end
end Yx
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
end UnitGroupOfFourthTwinEndLoc47
